/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Independence.Integration
public import BlackScholesAmericanPutSharpCalendar.Past
public import BlackScholesAmericanPutSharpCalendar.Kernel

/-!
# The Markov property at a deterministic time

For a Brownian motion `B`, an event `E` known at time `p ≤ q` and a bounded continuous function, the
integral over `E` of the function of `B_q` equals the integral over `E` of its Gaussian transition from
`B_p`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma brownian_prob (hB : IsBrownianReal B P) : IsProbabilityMeasure P :=
  hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure

lemma evo_zero_zero (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    evo 0 0 h f x = ∫ z, f (x + √h * z) ∂gaussianReal 0 1 := by
  unfold evo; simp

omit [MeasurableSpace Ω] in
lemma natural_eq_comap (B : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) :
    natural B u = MeasurableSpace.comap (fun ω (v : Iic u) => B v ω) MeasurableSpace.pi := by
  unfold natural MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  rw [iSup_subtype', ← BorelSpace.measurable_eq (α := ℝ)]
  rfl

/-- The Markov property for events of the natural filtration. -/
lemma setIntegral_natural (hB : IsBrownianReal B P) {u q : ℝ≥0} (huq : u ≤ q) {E : Set Ω}
    (hE : MeasurableSet[natural B u] E) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    ∫ ω in E, f (B q ω) ∂P = ∫ ω in E, evo 0 0 ((q : ℝ) - u) f (B u ω) ∂P := by
  classical
  have hP := brownian_prob hB
  have hB' := hB.toIsPreBrownianReal
  have hEn := nullMeasurableSet_natural hB'.aemeasurable hE
  rw [natural_eq_comap] at hE
  obtain ⟨D, hD, rfl⟩ := hE
  set R := fun ω (v : Iic u) => B v ω with hR
  set Y := fun ω => B (u + (q - u)) ω - B u ω with hY
  have huq' : u + (q - u) = q := add_tsub_cancel_of_le huq
  have hYm : AEMeasurable Y P := (hB'.aemeasurable _).sub (hB'.aemeasurable _)
  have hlaw : P.map Y = gaussianReal 0 (q - u) := ((hB'.shift u).hasLaw_eval (q - u)).map_eq
  set W := fun ω => ((R ⁻¹' D).indicator (fun _ => (1 : ℝ)) ω, B u ω) with hW
  have hWm : AEMeasurable W P :=
    (aemeasurable_const.indicator₀ hEn).prodMk (hB'.aemeasurable u)
  have hind : IndepFun W Y P := by
    have h1 := hB'.indepFun_shift u
    have h2 : Measurable fun w : Iic u → ℝ =>
        (D.indicator (fun _ => (1 : ℝ)) w, w ⟨u, le_rfl⟩) :=
      (measurable_const.indicator hD).prodMk (measurable_pi_apply _)
    exact (h1.symm.comp h2 (measurable_pi_apply (q - u)))
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hWm hYm).1 hind
  set G : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.1 * f (p.1.2 + p.2) with hG
  have hGc : Continuous G := by fun_prop
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hint : Integrable G (P.map fun ω => (W ω, Y ω)) := by
    rw [integrable_map_measure hGc.aestronglyMeasurable (hWm.prodMk hYm)]
    refine Integrable.of_bound (C := C)
      (hGc.measurable.comp_aemeasurable (hWm.prodMk hYm)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    simp only [Function.comp_apply, hG, hW, Real.norm_eq_abs, abs_mul]
    by_cases h : ω ∈ R ⁻¹' D
    · rw [indicator_of_mem h, abs_one, one_mul]; exact hC _
    · rw [indicator_of_notMem h, abs_zero, zero_mul]; exact hC0
  have h1 : ∫ ω in R ⁻¹' D, f (B q ω) ∂P = ∫ ω, G (W ω, Y ω) ∂P := by
    rw [← integral_indicator₀ hEn]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hG, hW, hY, huq']
    by_cases h : ω ∈ R ⁻¹' D
    · rw [indicator_of_mem h, indicator_of_mem h, one_mul]; congr 1; ring
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  have h2 : ∫ ω, G (W ω, Y ω) ∂P = ∫ ω, ∫ y, G (W ω, y) ∂(P.map Y) ∂P := by
    rw [← integral_map (hWm.prodMk hYm) hGc.aestronglyMeasurable, hmap,
      integral_prod _ (hmap ▸ hint), integral_map hWm]
    rw [hmap] at hint
    have := (Measure.isProbabilityMeasure_map_iff hYm).2 hP
    exact hint.1.integral_prod_right'
  rw [h1, h2, ← integral_indicator₀ hEn]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hq : ((q - u : ℝ≥0) : ℝ) = (q : ℝ) - u := NNReal.coe_sub huq
  simp only [hG, hW]
  by_cases h : ω ∈ R ⁻¹' D
  · rw [indicator_of_mem h, indicator_of_mem h]
    simp only [one_mul]
    rw [evo_zero_zero, hlaw]
    have h3 := integral_sqrt_gaussian (s := (q : ℝ) - u) (sub_nonneg.2 huq)
      (f := fun y => f (B u ω + y)) (by fun_prop)
    rw [h3]
    congr 2
    exact NNReal.coe_injective (by rw [hq]; rfl)
  · rw [indicator_of_notMem h, indicator_of_notMem h]; simp

/-- The Markov property for events of the augmented filtration. -/
lemma setIntegral_aug (hB : IsBrownianReal B P) {p q : ℝ≥0} (hpq : p ≤ q) {E : Set Ω}
    (hE : MeasurableSet[augFiltration P B p] E) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    ∫ ω in E, f (B q ω) ∂P = ∫ ω in E, evo 0 0 ((q : ℝ) - p) f (B p ω) ∂P := by
  have hP := brownian_prob hB
  have hB' := hB.toIsPreBrownianReal
  rcases hpq.eq_or_lt with rfl | hlt
  · simp
  have hcont : Continuous fun a : ℝ × ℝ => evo 0 0 a.1 f a.2 :=
    continuous_evo (F := fun _ : ℝ × ℝ => f) (by fun_prop) continuous_fst continuous_snd
      (continuous_const (y := C)) fun _ y => hC y
  have hbd : ∀ h x : ℝ, |evo 0 0 h f x| ≤ C := by
    intro h x
    rw [evo_zero_zero]
    have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun z => f (x + √h * z)) (ae_of_all _ fun z => hC _)
    simpa using this
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ≥0, w = fun n : ℕ => p + (q - p) / ((n : ℝ≥0) + 1) := ⟨_, rfl⟩
  have hqp : 0 < q - p := tsub_pos_of_lt hlt
  have hw1 : ∀ n, p < w n := fun n => by
    rw [hw]; exact lt_add_of_pos_right _ (div_pos hqp (by positivity))
  have hw2 : ∀ n, w n ≤ q := fun n => by
    rw [hw]
    calc p + (q - p) / ((n : ℝ≥0) + 1) ≤ p + (q - p) := by
          gcongr; exact div_le_self hqp.le (by simp)
      _ = q := add_tsub_cancel_of_le hpq
  have hw3 : Tendsto w atTop (𝓝 p) := by
    have h0 : Tendsto (fun n : ℕ => (q - p) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      push_cast
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    rw [hw]; simpa using h0.const_add p
  have h1 : ∀ n, ∫ ω in E, f (B q ω) ∂P = ∫ ω in E, evo 0 0 ((q : ℝ) - w n) f (B (w n) ω) ∂P := by
    intro n
    obtain ⟨D, hD, hED⟩ := exists_natural (hw1 n) hE
    rw [setIntegral_congr_set hED, setIntegral_congr_set hED]
    exact setIntegral_natural hB (hw2 n) hD hf hC
  have h2 : Tendsto (fun n => ∫ ω in E, evo 0 0 ((q : ℝ) - w n) f (B (w n) ω) ∂P) atTop
      (𝓝 (∫ ω in E, evo 0 0 ((q : ℝ) - p) f (B p ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun ω => hbd _ _) ?_
    · have : Measurable fun x => evo 0 0 ((q : ℝ) - w n) f x :=
        (hcont.comp (by fun_prop : Continuous fun x : ℝ => ((q : ℝ) - w n, x))).measurable
      exact (this.comp_aemeasurable (hB'.aemeasurable _)).aestronglyMeasurable.restrict
    · refine ae_restrict_of_ae ?_
      filter_upwards [hB.cont] with ω hω
      have h3 : Tendsto (fun n => ((q : ℝ) - w n, B (w n) ω)) atTop
          (𝓝 ((q : ℝ) - p, B p ω)) := by
        refine Tendsto.prodMk_nhds ?_ ((hω.tendsto p).comp hw3)
        exact tendsto_const_nhds.sub ((NNReal.continuous_coe.tendsto p).comp hw3)
      exact (hcont.tendsto _).comp h3
  exact tendsto_nhds_unique (tendsto_const_nhds.congr h1) h2

/-- The Markov property with drift and discount, for the logarithmic price `x₀ + μ t + B_t`. -/
lemma setIntegral_drift (hB : IsBrownianReal B P) (x₀ μ r : ℝ) {p q : ℝ≥0} (hpq : p ≤ q)
    {E : Set Ω} (hE : MeasurableSet[augFiltration P B p] E) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ ω in E, Real.exp (-(r * q)) * f (x₀ + μ * q + B q ω) ∂P =
      ∫ ω in E, Real.exp (-(r * p)) * evo μ r ((q : ℝ) - p) f (x₀ + μ * p + B p ω) ∂P := by
  have h1 := setIntegral_aug hB hpq hE (f := fun b => f (x₀ + μ * q + b)) (by fun_prop)
    fun x => hC _
  rw [integral_const_mul, h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [evo_zero_zero]
  unfold evo
  rw [← mul_assoc, ← Real.exp_add]
  congr 1
  · congr 1; ring
  · refine integral_congr_ae (ae_of_all _ fun z => congrArg f ?_)
    ring

end BlackScholesAmericanPutSharpCalendar
