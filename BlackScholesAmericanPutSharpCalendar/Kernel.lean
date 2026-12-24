/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The discounted Gaussian transition operator

In the coordinate `x = log s / σ` the stock is a Brownian motion with drift `μ`. The operator
`evo μ r h` maps a function `f` to `x ↦ e^{-r h} E f (x + μ h + √h Z)` with `Z` standard normal.
On measurable functions of at most exponential growth it is monotone and linear, and a semigroup in
`h ≥ 0`. For a jointly continuous family `F a`, with `|F a y|` at most a continuous function of `a` alone,
and continuous `h` and `x`, the value `evo μ r (h a) (F a) (x a)` is continuous in the parameter `a` of a
first-countable space.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- The discounted transition operator of a Brownian motion with drift `μ` over a gap `h`. -/
def evo (μ r h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(r * h)) * ∫ z, f (x + μ * h + √h * z) ∂gaussianReal 0 1

/-- Measurable functions of at most exponential growth. -/
def Adm (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ A a : ℝ, 0 ≤ A ∧ 0 ≤ a ∧ ∀ x, |f x| ≤ A * Real.exp (a * |x|)

lemma integrable_exp_abs (a : ℝ) :
    Integrable (fun z : ℝ => Real.exp (a * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal a).add (integrable_exp_mul_gaussianReal (-a))).mono'
    (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [Pi.add_apply]
  rcases abs_cases z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [Real.exp_pos (-a * z)]
  · rw [show a * -z = -a * z by ring]; linarith [Real.exp_pos (a * z)]

namespace Adm

variable {f g : ℝ → ℝ}

lemma meas (hf : Adm f) : Measurable f := hf.1

lemma of_bound {C : ℝ} (hm : Measurable f) (h : ∀ x, |f x| ≤ C) : Adm f :=
  ⟨hm, C, 0, (abs_nonneg _).trans (h 0), le_rfl, by simpa using h⟩

lemma const (c : ℝ) : Adm fun _ => c := of_bound (C := |c|) measurable_const fun _ => le_rfl

lemma mono (hf : Adm f) (hm : Measurable g) (h : ∀ x, |g x| ≤ |f x|) : Adm g := by
  obtain ⟨_, A, a, hA, ha, hb⟩ := hf
  exact ⟨hm, A, a, hA, ha, fun x => (h x).trans (hb x)⟩

lemma add (hf : Adm f) (hg : Adm g) : Adm fun x => f x + g x := by
  obtain ⟨hfm, A, a, hA, ha, hb⟩ := hf
  obtain ⟨hgm, A', a', hA', ha', hb'⟩ := hg
  refine ⟨hfm.add hgm, A + A', a + a', by positivity, by positivity, fun x => ?_⟩
  have h1 : Real.exp (a * |x|) ≤ Real.exp ((a + a') * |x|) :=
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg x, mul_nonneg ha' (abs_nonneg x)])
  have h2 : Real.exp (a' * |x|) ≤ Real.exp ((a + a') * |x|) :=
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg x, mul_nonneg ha (abs_nonneg x)])
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ A * Real.exp (a * |x|) + A' * Real.exp (a' * |x|) := add_le_add (hb x) (hb' x)
    _ ≤ _ := by nlinarith

lemma mul (hf : Adm f) (hg : Adm g) : Adm fun x => f x * g x := by
  obtain ⟨hfm, A, a, hA, ha, hb⟩ := hf
  obtain ⟨hgm, A', a', hA', ha', hb'⟩ := hg
  refine ⟨hfm.mul hgm, A * A', a + a', by positivity, by positivity, fun x => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add]
  calc |f x| * |g x| ≤ (A * Real.exp (a * |x|)) * (A' * Real.exp (a' * |x|)) :=
        mul_le_mul (hb x) (hb' x) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma const_mul (c : ℝ) (hf : Adm f) : Adm fun x => c * f x := (const c).mul hf

lemma neg (hf : Adm f) : Adm fun x => -f x := hf.mono hf.1.neg fun x => by simp

lemma sub (hf : Adm f) (hg : Adm g) : Adm fun x => f x - g x := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma max (hf : Adm f) (hg : Adm g) : Adm fun x => Max.max (f x) (g x) := by
  have hfa : Adm fun x => |f x| := hf.mono (by have := hf.1; fun_prop) fun x => by simp
  have hga : Adm fun x => |g x| := hg.mono (by have := hg.1; fun_prop) fun x => by simp
  refine (hfa.add hga).mono (hf.1.max hg.1) fun x => ?_
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (f x)) (abs_nonneg (g x)))]
  rcases max_cases (f x) (g x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [abs_nonneg (g x)]
  · linarith [abs_nonneg (f x)]

lemma min (hf : Adm f) (hg : Adm g) : Adm fun x => Min.min (f x) (g x) := by
  have h := (hf.neg.max hg.neg).neg
  simpa [max_neg_neg] using h

lemma exp (p : ℝ) : Adm fun x => Real.exp (p * x) := by
  refine ⟨by fun_prop, 1, |p|, zero_le_one, abs_nonneg _, fun x => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), one_mul, ← abs_mul]
  exact Real.exp_le_exp.2 (le_abs_self _)

lemma id : Adm fun x => x := by
  refine ⟨measurable_id, 1, 1, zero_le_one, zero_le_one, fun x => ?_⟩
  rw [one_mul, one_mul]; linarith [Real.add_one_le_exp |x|]

lemma pow (hf : Adm f) (n : ℕ) : Adm fun x => f x ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma indicator (hf : Adm f) {s : Set ℝ} (hs : MeasurableSet s) : Adm (s.indicator f) := by
  refine hf.mono (hf.1.indicator hs) fun x => ?_
  by_cases h : x ∈ s <;> simp [h]

lemma comp_affine (hf : Adm f) (m s : ℝ) : Adm fun z => f (m + s * z) := by
  obtain ⟨hfm, A, a, hA, ha, hb⟩ := hf
  refine ⟨by fun_prop, A * Real.exp (a * |m|), a * |s|, by positivity, by positivity,
    fun x => (hb _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
  have : |m + s * x| ≤ |m| + |s| * |x| := by rw [← abs_mul]; exact abs_add_le _ _
  nlinarith

lemma integrable (hf : Adm f) : Integrable f (gaussianReal 0 1) := by
  obtain ⟨hfm, A, a, hA, ha, hb⟩ := hf
  exact ((integrable_exp_abs a).const_mul A).mono' hfm.aestronglyMeasurable (ae_of_all _ hb)

lemma integrable_affine (hf : Adm f) (m s : ℝ) :
    Integrable (fun z => f (m + s * z)) (gaussianReal 0 1) := (hf.comp_affine m s).integrable

end Adm

variable {μ r : ℝ} {f g : ℝ → ℝ}

lemma evo_nonneg {h x : ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ evo μ r h f x :=
  mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => hf _)

lemma evo_mono {h x : ℝ} (hf : Adm f) (hg : Adm g) (hfg : ∀ y, f y ≤ g y) :
    evo μ r h f x ≤ evo μ r h g x :=
  mul_le_mul_of_nonneg_left (integral_mono (hf.integrable_affine _ _) (hg.integrable_affine _ _)
    fun _ => hfg _) (Real.exp_pos _).le

/-- Monotonicity when the smaller function is nonnegative and the larger one is admissible. The smaller
one need not be admissible. -/
lemma evo_mono' {h x : ℝ} (hg : Adm g) (hf : ∀ y, 0 ≤ f y) (hfg : ∀ y, f y ≤ g y) :
    evo μ r h f x ≤ evo μ r h g x :=
  mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun _ => hf _)
    (hg.integrable_affine _ _) (ae_of_all _ fun _ => hfg _)) (Real.exp_pos _).le

lemma evo_add {h x : ℝ} (hf : Adm f) (hg : Adm g) :
    evo μ r h (fun y => f y + g y) x = evo μ r h f x + evo μ r h g x := by
  unfold evo
  rw [integral_add (hf.integrable_affine _ _) (hg.integrable_affine _ _), mul_add]

lemma evo_sub {h x : ℝ} (hf : Adm f) (hg : Adm g) :
    evo μ r h (fun y => f y - g y) x = evo μ r h f x - evo μ r h g x := by
  unfold evo
  rw [integral_sub (hf.integrable_affine _ _) (hg.integrable_affine _ _), mul_sub]

lemma evo_const_mul (c h x : ℝ) (f : ℝ → ℝ) :
    evo μ r h (fun y => c * f y) x = c * evo μ r h f x := by
  unfold evo; rw [integral_const_mul]; ring

lemma evo_neg (h x : ℝ) (f : ℝ → ℝ) : evo μ r h (fun y => -f y) x = -evo μ r h f x := by
  unfold evo; rw [integral_neg]; ring

lemma evo_const (c h x : ℝ) : evo μ r h (fun _ => c) x = Real.exp (-(r * h)) * c := by
  simp [evo]

@[simp] lemma evo_zero (x : ℝ) (f : ℝ → ℝ) : evo μ r 0 f x = f x := by simp [evo]

lemma integral_exp_gaussian (a : ℝ) :
    ∫ z, Real.exp (a * z) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) a
  simpa [mgf] using h

lemma evo_exp {h : ℝ} (hh : 0 ≤ h) (p x : ℝ) :
    evo μ r h (fun y => Real.exp (p * y)) x =
      Real.exp ((p ^ 2 / 2 + p * μ - r) * h) * Real.exp (p * x) := by
  unfold evo
  have : (fun z : ℝ => Real.exp (p * (x + μ * h + √h * z))) =
      fun z => Real.exp (p * (x + μ * h)) * Real.exp ((p * √h) * z) := by
    funext z; rw [← Real.exp_add]; ring_nf
  rw [this, integral_const_mul, integral_exp_gaussian, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, mul_pow, Real.sq_sqrt hh]
  ring_nf

lemma abs_evo_le {h x C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    |evo μ r h f x| ≤ Real.exp (-(r * h)) * C := by
  unfold evo
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := C)
    (f := fun z => f (x + μ * h + √h * z)) (ae_of_all _ fun z => hC _)
  simpa using this

lemma measurable_evo (h : ℝ) (hf : Measurable f) : Measurable (evo μ r h f) := by
  unfold evo
  refine Measurable.const_mul ?_ _
  have : StronglyMeasurable (Function.uncurry fun x z : ℝ => f (x + μ * h + √h * z)) := by
    refine Measurable.stronglyMeasurable ?_
    simp only [Function.uncurry_def]; fun_prop
  exact this.integral_prod_right.measurable

lemma Adm.evo (hf : Adm f) (h : ℝ) : Adm (evo μ r h f) := by
  have hm := measurable_evo (μ := μ) (r := r) h hf.1
  obtain ⟨hfm, A, a, hA, ha, hb⟩ := hf
  refine ⟨hm, Real.exp (-(r * h)) * (A * Real.exp (a * |μ * h|) *
    ∫ z, Real.exp (a * √h * |z|) ∂gaussianReal 0 1), a, ?_, ha, fun x => ?_⟩
  · have : 0 ≤ ∫ z, Real.exp (a * √h * |z|) ∂gaussianReal 0 1 :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    positivity
  unfold BlackScholesAmericanPutSharpCalendar.evo
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 : ∀ z, ‖f (x + μ * h + √h * z)‖ ≤
      A * Real.exp (a * |μ * h|) * Real.exp (a * |x|) * Real.exp (a * √h * |z|) := by
    intro z
    refine (hb _).trans ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
    have h2 : |x + μ * h + √h * z| ≤ |x| + |μ * h| + √h * |z| := by
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg h)]
    nlinarith
  have h3 := norm_integral_le_of_norm_le ((integrable_exp_abs (a * √h)).const_mul
    (A * Real.exp (a * |μ * h|) * Real.exp (a * |x|))) (ae_of_all _ h1)
  rw [integral_const_mul, Real.norm_eq_abs] at h3
  linarith

lemma integral_sqrt_gaussian {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ z, f (√s * z) ∂gaussianReal 0 1 = ∫ z, f z ∂gaussianReal 0 (.mk s hs) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) √s
  have h2 : (NNReal.mk (√s ^ 2) (sq_nonneg _) * 1 : ℝ≥0) = (.mk s hs) := by
    ext; simp [Real.sq_sqrt hs]
  rw [mul_zero, h2] at h
  rw [← h, integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- The Gaussian semigroup property, for functions of exponential growth. -/
lemma integral_gaussian_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : Adm f) :
    ∫ z, ∫ w, f (√s * z + √t * w) ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
      ∫ z, f (√(s + t) * z) ∂gaussianReal 0 1 := by
  have hst : 0 ≤ s + t := by positivity
  have hfm := hf.1
  have hsum : gaussianReal 0 (.mk s hs) ∗ gaussianReal 0 (.mk t ht) = gaussianReal 0 (.mk (s + t) hst) := by
    rw [gaussianReal_conv_gaussianReal, add_zero]; rfl
  have hint : Integrable f (gaussianReal 0 (.mk s hs) ∗ gaussianReal 0 (.mk t ht)) := by
    rw [hsum]
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) √(s + t)
    have h2 : (NNReal.mk (√(s + t) ^ 2) (sq_nonneg _) * 1 : ℝ≥0) = (.mk (s + t) hst) := by
      ext; simp [Real.sq_sqrt hst]
    rw [mul_zero, h2] at h
    rw [← h, integrable_map_measure hfm.aestronglyMeasurable (by fun_prop)]
    simpa [Function.comp_def] using hf.integrable_affine 0 √(s + t)
  rw [integral_sqrt_gaussian hst hfm, ← hsum, integral_conv hint]
  have h1 : ∀ x, ∫ w, f (x + √t * w) ∂gaussianReal 0 1 = ∫ w, f (x + w) ∂gaussianReal 0 (.mk t ht) :=
    fun x => integral_sqrt_gaussian ht (f := fun w => f (x + w)) (by fun_prop)
  have h2 : Measurable fun x => ∫ w, f (x + w) ∂gaussianReal 0 (.mk t ht) := by
    have : StronglyMeasurable (Function.uncurry fun x z : ℝ => f (x + z)) := by
      refine Measurable.stronglyMeasurable ?_
      simp only [Function.uncurry_def]; fun_prop
    exact this.integral_prod_right.measurable
  simp only [h1]
  exact integral_sqrt_gaussian hs h2

/-- The semigroup property `evo s (evo t f) = evo (s + t) f`. -/
lemma evo_evo {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : Adm f) (x : ℝ) :
    evo μ r s (evo μ r t f) x = evo μ r (s + t) f x := by
  have h := integral_gaussian_add hs ht (hf.comp_affine (x + μ * (s + t)) 1)
  unfold evo
  rw [integral_const_mul, ← mul_assoc, ← Real.exp_add]
  congr 1
  · ring_nf
  · simp only [one_mul] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun w => ?_))
    ring_nf

/-- Continuity of `a ↦ evo μ r (h a) (F a) (x a)` on a first-countable space, for continuous `h` and
`x` and a jointly continuous family `F` with `|F a y| ≤ b a` for all `y`, where `b` is continuous. -/
lemma continuous_evo {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {F : X → ℝ → ℝ} {h x : X → ℝ} {b : X → ℝ}
    (hF : Continuous (Function.uncurry F)) (hh : Continuous h) (hx : Continuous x)
    (hb : Continuous b) (hbd : ∀ a y, |F a y| ≤ b a) :
    Continuous fun a => evo μ r (h a) (F a) (x a) := by
  unfold evo
  refine Continuous.mul (by fun_prop) ?_
  rw [continuous_iff_continuousAt]
  intro a₀
  refine continuousAt_of_dominated (bound := fun _ => b a₀ + 1) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun a => Continuous.aestronglyMeasurable ?_
    exact hF.comp (by fun_prop : Continuous fun z : ℝ => (a, x a + μ * h a + √(h a) * z))
  · filter_upwards [hb.continuousAt.eventually (gt_mem_nhds (lt_add_one (b a₀)))] with a ha
    exact ae_of_all _ fun z => (hbd a _).trans ha.le
  · refine ae_of_all _ fun z => Continuous.continuousAt ?_
    exact hF.comp (by fun_prop : Continuous fun a => (a, x a + μ * h a + √(h a) * z))

end BlackScholesAmericanPutSharpCalendar
