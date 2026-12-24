/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import BlackScholesAmericanPutSharpCalendar.Defs

/-!
# First facts about the model

Deterministic times are stopping times, the payoff is bounded, and immediate exercise is always
allowed. For `r, σ, K, T > 0` the American value at the strike is strictly larger than the payoff.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

universe u

namespace BlackScholesAmericanPutSharpCalendar

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma putPay_nonneg (K x : ℝ) : 0 ≤ putPay K x := le_max_right _ _

/-- The augmented filtration at time `t`, as a σ-algebra. -/
@[instance_reducible] def augFiltration (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    MeasurableSpace Ω :=
  ⨅ u : ℝ≥0, ⨅ _ : t < u,
    ((⨆ v : ℝ≥0, ⨆ _ : v ≤ u, MeasurableSpace.comap (B v) (borel ℝ)) ⊔
      MeasurableSpace.generateFrom {N : Set Ω | P N = 0})

lemma inFiltration_iff (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (A : Set Ω) :
    InFiltration P B t A ↔ MeasurableSet[augFiltration P B t] A := by
  simp only [InFiltration, MeasurableSpace.measurableSet_iInf]

lemma isStop_const (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (c : ℝ≥0) : IsStop P B fun _ => c :=
  fun t => (inFiltration_iff P B t _).2 (@MeasurableSet.const Ω (augFiltration P B t) (c ≤ t))

lemma knownAt_const (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (c d : ℝ≥0) :
    KnownAt P B (fun _ => c) fun _ => d :=
  fun a t => (inFiltration_iff P B t _).2 (@MeasurableSet.inter Ω (augFiltration P B t) _ _
    (@MeasurableSet.const Ω (augFiltration P B t) (d ≤ a))
    (@MeasurableSet.const Ω (augFiltration P B t) (c ≤ t)))

/-- The past of `B` is known: `B v` is measurable at time `t` for `v ≤ t`. -/
lemma measurable_augFiltration (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) {v t : ℝ≥0} (h : v ≤ t) :
    Measurable[augFiltration P B t] (B v) := by
  intro A hA
  rw [← inFiltration_iff]
  intro u hu
  have h1 : MeasurableSpace.comap (B v) (borel ℝ) ≤
      (⨆ v : ℝ≥0, ⨆ _ : v ≤ u, MeasurableSpace.comap (B v) (borel ℝ)) ⊔
        MeasurableSpace.generateFrom {N : Set Ω | P N = 0} :=
    le_sup_of_le_left (le_iSup₂_of_le v (h.trans hu.le) le_rfl)
  refine h1 _ ⟨A, ?_, rfl⟩
  rwa [← BorelSpace.measurable_eq (α := ℝ)]

omit [MeasurableSpace Ω] in
lemma stock_pos {r σ s : ℝ} (hs : 0 < s) (t : ℝ≥0) (ω : Ω) : 0 < stock B r σ s t ω :=
  mul_pos hs (Real.exp_pos _)

lemma putPay_le {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) : putPay K x ≤ K :=
  max_le (by linarith) hK

lemma gain_nonneg (r σ K s : ℝ) (τ : Ω → ℝ≥0) : 0 ≤ gain P B r σ K s τ :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (putPay_nonneg _ _)

lemma gain_le [IsProbabilityMeasure P] {r σ K s : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hs : 0 < s)
    (τ : Ω → ℝ≥0) : gain P B r σ K s τ ≤ K := by
  have h : gain P B r σ K s τ ≤ ∫ _, K ∂P := by
    refine integral_mono_of_nonneg
      (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (putPay_nonneg _ _))
      (integrable_const _) (ae_of_all _ fun ω => ?_)
    have h1 : Real.exp (-r * (τ ω : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [(τ ω).coe_nonneg, mul_nonneg hr (τ ω).coe_nonneg])
    have h2 := putPay_le hK (stock_pos (B := B) (r := r) (σ := σ) hs (τ ω) ω).le
    exact (mul_le_of_le_one_left (putPay_nonneg _ _) h1).trans h2
  simpa using h

lemma american_bddAbove [IsProbabilityMeasure P] {r σ K s : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hs : 0 < s) (T : ℝ≥0) : BddAbove {v : ℝ | ∃ τ : Ω → ℝ≥0, IsStop P B τ ∧ (∀ ω, τ ω ≤ T) ∧
      v = gain P B r σ K s τ} :=
  ⟨K, by rintro _ ⟨τ, -, -, rfl⟩; exact gain_le hr hK hs τ⟩

lemma gain_le_american [IsProbabilityMeasure P] {r σ K s : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hs : 0 < s) {T : ℝ≥0} {τ : Ω → ℝ≥0} (h : IsStop P B τ) (hT : ∀ ω, τ ω ≤ T) :
    gain P B r σ K s τ ≤ american P B r σ K T s :=
  le_csSup (american_bddAbove hr hK hs T) ⟨τ, h, hT, rfl⟩

lemma american_le [IsProbabilityMeasure P] {r σ K s : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hs : 0 < s) (T : ℝ≥0) : american P B r σ K T s ≤ K :=
  csSup_le ⟨_, fun _ => 0, isStop_const P B 0, fun _ => zero_le, rfl⟩
    (by rintro _ ⟨τ, -, -, rfl⟩; exact gain_le hr hK hs τ)

/-- For a Brownian motion, exercising at time `0` pays `g(s)`. -/
lemma gain_zero (hB : IsBrownianReal B P) (r σ K s : ℝ) :
    gain P B r σ K s (fun _ => 0) = putPay K s := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have h : gain P B r σ K s (fun _ => 0) = ∫ _, putPay K s ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    simp [stock, hω]
  simpa using h

/-- The European put at the strike has positive value. -/
lemma gain_strike_pos (hB : IsBrownianReal B P) (r : ℝ) {σ K : ℝ} {T : ℝ≥0} (hσ : 0 < σ)
    (hK : 0 < K) (hT : 0 < T) : 0 < gain P B r σ K K (fun _ => T) := by
  have hP : IsProbabilityMeasure P :=
    hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hlaw := hB.toIsPreBrownianReal.hasLaw_eval T
  set c : ℝ := -((r - σ ^ 2 / 2) * T) / σ with hc
  have hm : AEMeasurable (B T) P := hlaw.aemeasurable
  have hint : Integrable
      (fun ω => Real.exp (-r * (T : ℝ)) * putPay K (stock B r σ K T ω)) P := by
    refine Integrable.of_bound (C := Real.exp (-r * (T : ℝ)) * K) ?_ (ae_of_all _ fun ω => ?_)
    · have hcont : Continuous fun x : ℝ => Real.exp (-r * (T : ℝ)) *
          max (K - K * Real.exp ((r - σ ^ 2 / 2) * (T : ℝ) + σ * x)) 0 := by fun_prop
      exact (hcont.measurable.comp_aemeasurable hm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (putPay_nonneg _ _))]
      exact mul_le_mul_of_nonneg_left (putPay_le hK.le (stock_pos hK T ω).le) (Real.exp_pos _).le
  unfold gain
  rw [integral_pos_iff_support_of_nonneg
    (fun _ => mul_nonneg (Real.exp_pos _).le (putPay_nonneg _ _)) hint]
  have hsub : B T ⁻¹' Iio c ⊆ Function.support
      (fun ω => Real.exp (-r * (T : ℝ)) * putPay K (stock B r σ K T ω)) := by
    intro ω hω
    have h1 : B T ω < c := hω
    have h2 : (r - σ ^ 2 / 2) * (T : ℝ) + σ * B T ω < 0 := by
      rw [hc, lt_div_iff₀ hσ] at h1; linarith
    have h3 : stock B r σ K T ω < K :=
      mul_lt_of_lt_one_right hK (Real.exp_lt_one_iff.2 h2)
    have h4 : 0 < putPay K (stock B r σ K T ω) := lt_max_of_lt_left (by linarith)
    exact (mul_pos (Real.exp_pos _) h4).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [pos_iff_ne_zero, ← Measure.map_apply_of_aemeasurable hm measurableSet_Iio, hlaw.map_eq]
  intro h0
  have h5 := gaussianReal_absolutelyContinuous' 0 hT.ne' h0
  simp at h5

/-- If `r > 0`, the strike lies in the strict continuation region. -/
lemma strike_mem_waitRegion (hB : IsBrownianReal B P) {r σ K : ℝ} {T : ℝ≥0} (hr : 0 < r)
    (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T) : K ∈ waitRegion P B r σ K T := by
  have hP : IsProbabilityMeasure P :=
    hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  refine ⟨hK, ?_⟩
  have h0 : putPay K K = 0 := by simp [putPay]
  rw [h0]
  exact (gain_strike_pos hB r hσ hK hT).trans_le
    (gain_le_american hr.le hK.le hK (isStop_const P B T) fun _ => le_rfl)

/-- The boundary at expiry is the strike. -/
lemma boundary_expiry (hB : IsBrownianReal B P) (r σ : ℝ) {K : ℝ} (T : ℝ≥0) (hK : 0 < K) :
    boundary P B r σ K T T = K := by
  have ha : ∀ x, american P B r σ K (T - T) x = putPay K x := by
    intro x
    have : {v : ℝ | ∃ τ : Ω → ℝ≥0, IsStop P B τ ∧ (∀ ω, τ ω ≤ T - T) ∧
        v = gain P B r σ K x τ} = {putPay K x} := by
      ext v
      constructor
      · rintro ⟨τ, -, hτ, rfl⟩
        have : τ = fun _ => 0 := funext fun ω => by simpa using hτ ω
        rw [this, gain_zero hB]; rfl
      · rintro rfl
        exact ⟨fun _ => 0, isStop_const P B 0, fun _ => zero_le, (gain_zero hB r σ K x).symm⟩
    unfold american; rw [this, csSup_singleton]
  have : {x : ℝ | 0 < x ∧ american P B r σ K (T - T) x = K - x} = Ioc 0 K := by
    ext x
    simp only [mem_ofPred_eq, ha, putPay, mem_Ioc, max_eq_left_iff, sub_nonneg]
  unfold boundary; rw [this, csSup_Ioc hK]

end BlackScholesAmericanPutSharpCalendar
