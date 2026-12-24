/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Topology.Order.MonotoneConvergence
public import BlackScholesAmericanPutSharpCalendar.Dynamic

/-!
# The value function

For `r ≥ 0`, `σ > 0` and `K ≥ 0`, `val r σ K t x` is the limit of `Dyn r σ K n t x` as the number `n` of dates grows. It
dominates the payoff, is nondecreasing in the time to go and jointly continuous. Its discounted
transition over a gap `0 ≤ h ≤ t` is at most `val r σ K t x`.
`exc` is its excess over the intrinsic value `K - e^{σ x}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- The value with time to go `t` when any number of dates is allowed. -/
def val (r σ K t x : ℝ) : ℝ := ⨆ n, Dyn r σ K n (max t 0) x

/-- The excess `v - (K - e^{σ x})` of the value over the intrinsic value. -/
def exc (r σ K t x : ℝ) : ℝ := val r σ K t x - (K - Real.exp (σ * x))

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

lemma evo_le_of_le {h x c : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) (hc : 0 ≤ c) {f : ℝ → ℝ} (hf : Adm f)
    (h1 : ∀ y, f y ≤ c) : 𝓔 h f x ≤ c := by
  refine (evo_mono hf (Adm.const c) h1).trans ?_
  rw [evo_const]
  exact mul_le_of_le_one_left hc (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hr hh]))

lemma evo_add_const_le {h x c : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : Adm f) : 𝓔 h (fun y => f y + c) x ≤ 𝓔 h f x + c := by
  rw [evo_add hf (Adm.const c)]
  linarith [evo_le_of_le (σ := σ) (x := x) hr hh hc (Adm.const c) fun _ => le_rfl]

lemma dyn_le_strike (hr : 0 ≤ r) (hK : 0 ≤ K) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Dyn r σ K n t x ≤ K := by
  induction n generalizing t x with
  | zero => exact max_le (pay_le hK x) (evo_le_of_le hr ht hK (adm_pay hK) (pay_le hK))
  | succ n ih =>
    exact dyn_succ_le hK ht (pay_le hK x) fun h hh hht =>
      evo_le_of_le hr hh hK (adm_dyn hK _ _) fun y => ih (sub_nonneg.2 hht) y

lemma dyn_range_bdd (hr : 0 ≤ r) (hK : 0 ≤ K) (t x : ℝ) :
    BddAbove (range fun n => Dyn r σ K n (max t 0) x) :=
  ⟨K, by rintro _ ⟨n, rfl⟩; exact dyn_le_strike hr hK n (le_max_right _ _) x⟩

lemma dyn_le_val (hr : 0 ≤ r) (hK : 0 ≤ K) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Dyn r σ K n t x ≤ val r σ K t x := by
  have := le_ciSup (dyn_range_bdd (σ := σ) hr hK t x) n
  simp only [max_eq_left ht] at this
  simpa only [val, max_eq_left ht] using this

lemma val_le {t x c : ℝ} (ht : 0 ≤ t) (h : ∀ n, Dyn r σ K n t x ≤ c) : val r σ K t x ≤ c := by
  refine ciSup_le fun n => ?_
  rw [max_eq_left ht]; exact h n

lemma val_max (t x : ℝ) : val r σ K (max t 0) x = val r σ K t x := by simp [val]

lemma val_le_strike (hr : 0 ≤ r) (hK : 0 ≤ K) (t x : ℝ) : val r σ K t x ≤ K :=
  ciSup_le fun n => dyn_le_strike hr hK n (le_max_right _ _) x

lemma pay_le_val (hr : 0 ≤ r) (hK : 0 ≤ K) (t x : ℝ) : pay σ K x ≤ val r σ K t x :=
  (pay_le_dyn 0 _ x).trans (le_ciSup (dyn_range_bdd hr hK t x) 0)

lemma val_nonneg (hr : 0 ≤ r) (hK : 0 ≤ K) (t x : ℝ) : 0 ≤ val r σ K t x :=
  (pay_nonneg x).trans (pay_le_val hr hK t x)

lemma abs_val_le (hr : 0 ≤ r) (hK : 0 ≤ K) (t x : ℝ) : |val r σ K t x| ≤ K := by
  rw [abs_of_nonneg (val_nonneg hr hK t x)]; exact val_le_strike hr hK t x

lemma tendsto_dyn_val (hr : 0 ≤ r) (hK : 0 ≤ K) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Tendsto (fun n => Dyn r σ K n t x) atTop (𝓝 (val r σ K t x)) := by
  have := tendsto_atTop_ciSup (f := fun n => Dyn r σ K n (max t 0) x)
    (monotone_nat_of_le_succ fun n => dyn_le_succ hK n (le_max_right _ _) x)
    (dyn_range_bdd (σ := σ) hr hK t x)
  simp only [max_eq_left ht] at this
  simpa only [val, max_eq_left ht] using this

lemma val_zero (hK : 0 ≤ K) (x : ℝ) : val r σ K 0 x = pay σ K x := by
  simp [val, dyn_zero_time hK]

lemma val_mono (hr : 0 ≤ r) (hK : 0 ≤ K) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    val r σ K s x ≤ val r σ K t x := by
  refine ciSup_le fun n => ?_
  exact (dyn_le_dyn_succ hK n (le_max_right _ _) (max_le_max_right 0 hst) x).trans
    (le_ciSup (dyn_range_bdd hr hK t x) (n + 1))

/-! ### Lipschitz continuity in the price -/

lemma lip_pay (hσ : 0 ≤ σ) (hK : 0 ≤ K) (x y : ℝ) :
    |pay σ K x - pay σ K y| ≤ σ * K * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (le_of_not_ge hxy)
  have hmono : pay σ K y ≤ pay σ K x :=
    max_le_max_right 0 (by linarith [Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hσ)])
  rw [abs_of_nonneg (sub_nonneg.2 hmono), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
  have h4 : 0 ≤ σ * (y - x) := mul_nonneg hσ (sub_nonneg.2 hxy)
  have h5 : Real.exp (σ * x) = Real.exp (σ * y) * Real.exp (-(σ * (y - x))) := by
    rw [← Real.exp_add]; ring_nf
  have h6 := Real.add_one_le_exp (-(σ * (y - x)))
  have h7 := pay_nonneg (σ := σ) (K := K) y
  refine sub_le_iff_le_add.2 (max_le ?_ (by nlinarith [mul_nonneg hK h4]))
  rcases le_total (Real.exp (σ * y)) K with h | h
  · have h3 := le_pay (σ := σ) (K := K) y
    have h8 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (σ * y)).le
    nlinarith
  · have h8 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(σ * (y - x)))).le
    have h9 := mul_le_mul_of_nonneg_left h6 hK
    nlinarith

lemma lip_evo {f : ℝ → ℝ} (hf : Adm f) (hr : 0 ≤ r) {h L : ℝ} (hh : 0 ≤ h)
    (hL : ∀ x y, |f x - f y| ≤ L * |x - y|) (x y : ℝ) :
    |𝓔 h f x - 𝓔 h f y| ≤ L * |x - y| := by
  unfold evo
  rw [← mul_sub, ← integral_sub (hf.integrable_affine _ _) (hf.integrable_affine _ _), abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have h1 := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := L * |x - y|)
    (f := fun z => f (x + drift r σ * h + √h * z) - f (y + drift r σ * h + √h * z))
    (ae_of_all _ fun z => by
      simpa using hL (x + drift r σ * h + √h * z) (y + drift r σ * h + √h * z))
  have h0 : 0 ≤ L * |x - y| := (abs_nonneg _).trans (hL x y)
  simp only [Real.norm_eq_abs, probReal_univ, mul_one] at h1
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hr hh]))).trans h1

lemma lip_dyn (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    |Dyn r σ K n t x - Dyn r σ K n t y| ≤ σ * K * |x - y| := by
  induction n generalizing t x y with
  | zero =>
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (lip_pay hσ hK x y)
      (lip_evo (adm_pay hK) hr ht (lip_pay hσ hK) x y))
  | succ n ih =>
    have key : ∀ x y, Dyn r σ K (n + 1) t x ≤ Dyn r σ K (n + 1) t y + σ * K * |x - y| := by
      intro x y
      refine dyn_succ_le hK ht ?_ fun h hh hht => ?_
      · linarith [(abs_le.1 (lip_pay hσ hK x y)).2, pay_le_dyn (r := r) (σ := σ) (K := K) (n + 1) t y]
      · linarith [(abs_le.1 (lip_evo (r := r) (σ := σ) (adm_dyn hK n (t - h)) hr hh
          (fun x y => ih (sub_nonneg.2 hht) x y) x y)).2,
          evo_dyn_le (r := r) (σ := σ) hK n hh hht y]
    rw [abs_le]
    constructor
    · have := key y x; rw [abs_sub_comm] at this; linarith
    · linarith [key x y]

lemma lip_val (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (t x y : ℝ) :
    |val r σ K t x - val r σ K t y| ≤ σ * K * |x - y| := by
  rw [← val_max t x, ← val_max t y]
  have ht : (0 : ℝ) ≤ max t 0 := le_max_right _ _
  exact le_of_tendsto' ((tendsto_dyn_val hr hK ht x).sub (tendsto_dyn_val hr hK ht y)).abs
    fun n => lip_dyn hr hσ hK n ht x y

lemma continuous_val_right (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (t : ℝ) :
    Continuous (val r σ K t) :=
  (LipschitzWith.of_dist_le_mul (K := .mk (σ * K) (mul_nonneg hσ hK)) fun x y => by
    simpa [Real.dist_eq] using lip_val hr hσ hK t x y).continuous

lemma adm_val (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (t : ℝ) : Adm (val r σ K t) :=
  .of_bound (continuous_val_right hr hσ hK t).measurable (abs_val_le hr hK t)

/-! ### The supermartingale property and the comparison over one short gap -/

/-- The discounted value is a supermartingale. -/
lemma evo_val_le (hr : 0 ≤ r) (hK : 0 ≤ K) {h t : ℝ} (hh : 0 ≤ h) (hht : h ≤ t) (x : ℝ) :
    𝓔 h (val r σ K (t - h)) x ≤ val r σ K t x := by
  have h1 : Tendsto (fun n => 𝓔 h (Dyn r σ K n (t - h)) x) atTop
      (𝓝 (𝓔 h (val r σ K (t - h)) x)) := by
    unfold evo
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun _ => K) ?_
      (integrable_const _) ?_ ?_)
    · exact fun n => ((adm_dyn hK n _).integrable_affine _ _).aestronglyMeasurable
    · refine fun n => ae_of_all _ fun z => ?_
      rw [Real.norm_of_nonneg (dyn_nonneg _ _ _)]
      exact dyn_le_strike hr hK n (sub_nonneg.2 hht) _
    · exact ae_of_all _ fun z => tendsto_dyn_val hr hK (sub_nonneg.2 hht) _
  exact le_of_tendsto' h1 fun n =>
    (evo_dyn_le hK n hh hht x).trans (dyn_le_val hr hK (n + 1) (hh.trans hht) x)

lemma pay_le_evo_pay (hr : 0 ≤ r) (hσ : σ ≠ 0) (hK : 0 ≤ K) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    pay σ K x ≤ 𝓔 h (pay σ K) x + K * r * h := by
  have h0 : 0 ≤ K * r * h := by positivity
  refine max_le ?_ (add_nonneg (evo_nonneg fun y => pay_nonneg y) h0)
  have h1 := le_evo_pay (r := r) hσ hK hh x
  have h2 := Real.add_one_le_exp (-(r * h))
  nlinarith

/-- **Comparison over one gap.** If `v(s) ≤ F + c` with `F` above the payoff and `c ≥ K r δ`, then
over the next `δ` units of time to go the value exceeds the transition of `F` by at most `c`. -/
lemma dyn_le_evo_add (hr : 0 ≤ r) (hσ : σ ≠ 0) (hK : 0 ≤ K) {s δ c : ℝ} (hs : 0 ≤ s)
    {F : ℝ → ℝ} (hF : Adm F) (hpay : ∀ x, pay σ K x ≤ F x) (hv : ∀ x, val r σ K s x ≤ F x + c)
    (hc : K * r * δ ≤ c) (hc0 : 0 ≤ c) (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqδ : q ≤ δ) (x : ℝ) :
    Dyn r σ K n (s + q) x ≤ 𝓔 q F x + c := by
  have hp : ∀ q, 0 ≤ q → q ≤ δ → ∀ x, pay σ K x ≤ 𝓔 q F x + c := by
    intro q hq hqδ x
    have h1 := pay_le_evo_pay (r := r) hr hσ hK hq x
    have h2 := evo_mono (μ := drift r σ) (r := r) (h := q) (x := x) (adm_pay hK) hF hpay
    have h3 : K * r * q ≤ K * r * δ := by gcongr
    linarith
  -- a transition that passes the time to go `s`
  have hcross : ∀ (m : ℕ) (q h : ℝ), 0 ≤ q → q ≤ h → h ≤ s + q → ∀ x,
      𝓔 h (Dyn r σ K m (s + q - h)) x ≤ 𝓔 q F x + c := by
    intro m q h hq hqh hhs x
    have h1 : 𝓔 h (Dyn r σ K m (s + q - h)) x = 𝓔 q (𝓔 (h - q) (Dyn r σ K m (s + q - h))) x := by
      rw [evo_evo hq (sub_nonneg.2 hqh) (adm_dyn hK _ _)]; congr 1; ring
    rw [h1]
    refine (evo_mono ((adm_dyn hK _ _).evo _) (hF.add (Adm.const c)) fun y => ?_).trans
      (evo_add_const_le hr hq hc0 hF)
    refine le_trans ?_ (hv y)
    have h2 := evo_dyn_le (r := r) (σ := σ) (K := K) hK m (sub_nonneg.2 hqh)
      (by linarith : h - q ≤ s) y
    rw [show s - (h - q) = s + q - h by ring] at h2
    exact h2.trans (dyn_le_val hr hK _ hs y)
  induction n generalizing q x with
  | zero =>
    refine max_le (hp q hq hqδ x) ?_
    have h1 := hcross 0 q (s + q) hq (by linarith) le_rfl x
    refine le_trans ?_ h1
    exact evo_mono (adm_pay hK) (adm_dyn hK _ _) fun y => pay_le_dyn _ _ _
  | succ n ih =>
    refine dyn_succ_le hK (by positivity) (hp q hq hqδ x) fun h hh hhs => ?_
    rcases le_total h q with hhq | hqh
    · have h1 : 𝓔 q F x = 𝓔 h (𝓔 (q - h) F) x := by
        rw [evo_evo hh (sub_nonneg.2 hhq) hF]; congr 1; ring
      rw [h1]
      refine (evo_mono (adm_dyn hK _ _) ((hF.evo _).add (Adm.const c)) fun y => ?_).trans
        (evo_add_const_le hr hh hc0 (hF.evo _))
      have := ih (sub_nonneg.2 hhq) (by linarith : q - h ≤ δ) y
      rwa [show s + (q - h) = s + q - h by ring] at this
    · exact hcross n q h hq hqh hhs x

lemma val_le_evo_add (hr : 0 ≤ r) (hσ : σ ≠ 0) (hK : 0 ≤ K) {s δ c : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    {F : ℝ → ℝ} (hF : Adm F) (hpay : ∀ x, pay σ K x ≤ F x) (hv : ∀ x, val r σ K s x ≤ F x + c)
    (hc : K * r * δ ≤ c) (x : ℝ) : val r σ K (s + δ) x ≤ 𝓔 δ F x + c :=
  val_le (by positivity) fun n => dyn_le_evo_add hr hσ hK hs hF hpay hv hc
    (le_trans (by positivity) hc) n hδ le_rfl x

/-- The value loses at most `K r δ` when the holder may not exercise during a gap `δ`. -/
lemma val_add_le (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (x : ℝ) : val r σ K (s + δ) x ≤ 𝓔 δ (val r σ K s) x + K * r * δ :=
  val_le_evo_add hr hσ.ne' hK hs hδ (adm_val hr hσ.le hK s) (pay_le_val hr hK s)
    (fun _ => le_add_of_nonneg_right (by positivity)) le_rfl x

/-! ### Joint continuity -/

/-- The first absolute moment of the standard normal law. -/
def absMom : ℝ := ∫ z, |z| ∂gaussianReal 0 1

lemma adm_abs : Adm fun z => |z| := Adm.id.mono (by fun_prop) fun x => by simp

lemma absMom_nonneg : 0 ≤ absMom := integral_nonneg fun _ => abs_nonneg _

/-- The modulus of continuity of the value in the time to go. -/
def modul (r σ K δ : ℝ) : ℝ := σ * K * (|drift r σ| * δ + √δ * absMom) + K * r * δ

lemma continuous_modul : Continuous (modul r σ K) := by unfold modul; fun_prop

@[simp] lemma modul_zero : modul r σ K 0 = 0 := by simp [modul]

lemma evo_le_add_lip {f : ℝ → ℝ} (hf : Adm f) (hf0 : ∀ y, 0 ≤ f y) (hr : 0 ≤ r) {h L : ℝ}
    (hh : 0 ≤ h) (hL0 : 0 ≤ L) (hL : ∀ x y, |f x - f y| ≤ L * |x - y|) (x : ℝ) :
    𝓔 h f x ≤ f x + L * (|drift r σ| * h + √h * absMom) := by
  have h1 : ∫ z, f (x + drift r σ * h + √h * z) ∂gaussianReal 0 1 ≤
      ∫ z, (f x + L * (|drift r σ| * h)) + (L * √h) * |z| ∂gaussianReal 0 1 := by
    refine integral_mono (hf.integrable_affine _ _)
      ((integrable_const _).add (adm_abs.integrable.const_mul _)) fun z => ?_
    have h2 := (abs_le.1 (hL (x + drift r σ * h + √h * z) x)).2
    have h3 : |x + drift r σ * h + √h * z - x| ≤ |drift r σ| * h + √h * |z| := by
      rw [show x + drift r σ * h + √h * z - x = drift r σ * h + √h * z by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg (Real.sqrt_nonneg h)]
    have h4 := mul_le_mul_of_nonneg_left h3 hL0
    simp only
    linarith
  rw [integral_add (integrable_const _) (adm_abs.integrable.const_mul _), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h5 : 𝓔 h f x ≤ ∫ z, f (x + drift r σ * h + √h * z) ∂gaussianReal 0 1 :=
    mul_le_of_le_one_left (integral_nonneg fun _ => hf0 _)
      (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hr hh]))
  unfold absMom
  linarith

lemma evo_val_le_add (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) {h : ℝ} (hh : 0 ≤ h) (t x : ℝ) :
    𝓔 h (val r σ K t) x ≤ val r σ K t x + σ * K * (|drift r σ| * h + √h * absMom) :=
  evo_le_add_lip (adm_val hr hσ.le hK t) (val_nonneg hr hK t) hr hh (by positivity)
    (lip_val hr hσ.le hK t) x

lemma val_add_le_modul (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (x : ℝ) : val r σ K (s + δ) x ≤ val r σ K s x + modul r σ K δ := by
  have h1 := val_add_le hr hσ hK hs hδ x
  have h2 := evo_val_le_add hr hσ hK hδ s x
  unfold modul; linarith

lemma abs_val_sub_le (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) (s t x : ℝ) :
    |val r σ K s x - val r σ K t x| ≤ modul r σ K |max s 0 - max t 0| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm (max s 0)]; exact this t s (le_of_not_ge hst)
  have h0 : max s 0 ≤ max t 0 := max_le_max_right 0 hst
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (val_mono hr hK hst x)), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 h0)]
  have h := val_add_le_modul hr hσ hK (le_max_right s 0) (sub_nonneg.2 h0) x
  rw [add_sub_cancel, val_max, val_max] at h
  linarith

/-- The value is jointly continuous. -/
lemma continuous_val (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) :
    Continuous fun p : ℝ × ℝ => val r σ K p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun p : ℝ × ℝ => modul r σ K |max p.1 0 - max t 0| + σ * K * |p.2 - x| :=
    (continuous_modul.comp (by fun_prop)).add (by fun_prop)
  have h0 : Tendsto (fun p : ℝ × ℝ => modul r σ K |max p.1 0 - max t 0| + σ * K * |p.2 - x|)
      (𝓝 (t, x)) (𝓝 0) := by
    have := hc.tendsto (t, x)
    simpa using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h0
  rw [Real.dist_eq]
  refine (abs_sub_le _ (val r σ K t p.2) _).trans
    (add_le_add (abs_val_sub_le hr hσ hK _ _ _) (lip_val hr hσ.le hK _ _ _))

/-! ### The excess -/

lemma exc_nonneg (hr : 0 ≤ r) (hK : 0 ≤ K) (t x : ℝ) : 0 ≤ exc r σ K t x :=
  sub_nonneg.2 ((le_pay x).trans (pay_le_val hr hK t x))

lemma exc_mono_time (hr : 0 ≤ r) (hK : 0 ≤ K) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    exc r σ K s x ≤ exc r σ K t x := sub_le_sub_right (val_mono hr hK hst x) _

lemma exc_le (hr : 0 ≤ r) (hK : 0 ≤ K) (t x : ℝ) : exc r σ K t x ≤ Real.exp (σ * x) := by
  have := val_le_strike (σ := σ) hr hK t x
  unfold exc; linarith

lemma continuous_exc (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) :
    Continuous fun p : ℝ × ℝ => exc r σ K p.1 p.2 := by
  unfold exc; exact (continuous_val hr hσ hK).sub (by fun_prop)

lemma adm_exc (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (t : ℝ) : Adm (exc r σ K t) :=
  (adm_val hr hσ hK t).sub ((Adm.const K).sub (Adm.exp σ))

lemma monotone_evo {f : ℝ → ℝ} (hf : Adm f) (hm : Monotone f) (h : ℝ) : Monotone (𝓔 h f) :=
  fun _ _ hxy => mul_le_mul_of_nonneg_left (integral_mono (hf.integrable_affine _ _)
    (hf.integrable_affine _ _) fun _ => hm (by gcongr)) (Real.exp_pos _).le

lemma monotone_pay_add (hσ : 0 ≤ σ) : Monotone fun x => pay σ K x + Real.exp (σ * x) := by
  intro x y hxy
  have h := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hσ)
  simp only [pay]
  rcases max_cases (K - Real.exp (σ * x)) 0 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
  · linarith [le_max_left (K - Real.exp (σ * y)) 0]
  · linarith [le_max_right (K - Real.exp (σ * y)) 0]

lemma monotone_dyn_add (hσ : 0 < σ) (hK : 0 ≤ K) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Monotone fun x => Dyn r σ K n t x + Real.exp (σ * x) := by
  have key : ∀ {f : ℝ → ℝ} {h : ℝ}, Adm f → 0 ≤ h → Monotone (fun x => f x + Real.exp (σ * x)) →
      Monotone fun x => 𝓔 h f x + Real.exp (σ * x) := by
    intro f h hf hh hm x y hxy
    have h1 := monotone_evo (r := r) (σ := σ) (hf.add (Adm.exp σ)) hm h hxy
    rwa [evo_add hf (Adm.exp σ), evo_add hf (Adm.exp σ), evo_stock hσ.ne' hh,
      evo_stock hσ.ne' hh] at h1
  induction n generalizing t with
  | zero =>
    intro x y hxy
    simp only [Dyn]
    rw [← max_add_add_right, ← max_add_add_right]
    exact max_le_max (monotone_pay_add hσ.le hxy) (key (adm_pay hK) ht (monotone_pay_add hσ.le) hxy)
  | succ n ih =>
    intro x y hxy
    simp only
    rw [← le_sub_iff_add_le]
    refine dyn_succ_le hK ht ?_ fun h hh hht => ?_
    · have := monotone_pay_add (K := K) hσ.le hxy
      simp only at this
      linarith [pay_le_dyn (r := r) (σ := σ) (K := K) (n + 1) t y]
    · have := key (adm_dyn hK n (t - h)) hh (ih (sub_nonneg.2 hht)) hxy
      simp only at this
      linarith [evo_dyn_le (r := r) (σ := σ) hK n hh hht y]

lemma monotone_exc (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) (t : ℝ) : Monotone (exc r σ K t) := by
  have ht : (0 : ℝ) ≤ max t 0 := le_max_right _ _
  intro x y hxy
  have h : val r σ K t x + Real.exp (σ * x) ≤ val r σ K t y + Real.exp (σ * y) := by
    rw [← val_max t x, ← val_max t y]
    exact le_of_tendsto_of_tendsto' ((tendsto_dyn_val hr hK ht x).add_const _)
      ((tendsto_dyn_val hr hK ht y).add_const _) fun n => monotone_dyn_add hσ hK n ht hxy
  unfold exc; linarith

end BlackScholesAmericanPutSharpCalendar
