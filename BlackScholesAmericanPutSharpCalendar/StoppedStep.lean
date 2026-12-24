/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.MarkovStep

/-!
# The Markov property at a stopping time, with a random later time

Let `B` be a Brownian motion, `τ` a stopping time and `X` a time known at `τ`, with `τ ≤ X ≤ T` on every path
for a deterministic `T`. For a bounded and jointly continuous function of time and logarithmic price, the
discounted function at `X` and its discounted transition from `τ` over the length `X - τ` have the same
integral over every event known at `τ`.
Both times are approximated from above by times on a grid.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Splitting an integral over `A` by the values of a label with finitely many values. -/
lemma setIntegral_label {ι : Type*} [DecidableEq ι] (s : Finset ι) {A : Set Ω}
    (hA : NullMeasurableSet A P) (ℓ : Ω → ι) (hℓ : ∀ ω, ℓ ω ∈ s) (H : ι → Ω → ℝ)
    (hE : ∀ i ∈ s, NullMeasurableSet (A ∩ {ω | ℓ ω = i}) P) (hH : ∀ i ∈ s, Integrable (H i) P) :
    ∫ ω in A, H (ℓ ω) ω ∂P = ∑ i ∈ s, ∫ ω in A ∩ {ω | ℓ ω = i}, H i ω ∂P ∧
      IntegrableOn (fun ω => H (ℓ ω) ω) A P := by
  classical
  have e : A.indicator (fun ω => H (ℓ ω) ω) =
      fun ω => ∑ i ∈ s, (A ∩ {ω | ℓ ω = i}).indicator (H i) ω := by
    funext ω
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h, Finset.sum_eq_single (ℓ ω)]
      · rw [indicator_of_mem (show ω ∈ A ∩ {ω' | ℓ ω' = ℓ ω} from ⟨h, rfl⟩)]
      · intro i _ hi
        exact indicator_of_notMem (fun h' => hi h'.2.symm) _
      · intro h'; exact absurd (hℓ ω) h'
    · rw [indicator_of_notMem h]
      exact (Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h' => h h'.1) _).symm
  have hi : ∀ i ∈ s, Integrable ((A ∩ {ω | ℓ ω = i}).indicator (H i)) P := fun i hi =>
    (integrable_indicator_iff₀ (hE i hi)).2 (hH i hi).integrableOn
  constructor
  · rw [← integral_indicator₀ hA, e, integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i hi => integral_indicator₀ (hE i hi)
  · rw [← integrable_indicator_iff₀ hA, e]
    exact integrable_finsetSum _ hi

/-- The index of the first grid point at or after `s`. -/
def gridUp (N : ℕ) (s : ℝ≥0) : ℕ := ⌈s * ((N : ℝ≥0) + 1)⌉₊

/-- The grid point with index `j`. -/
def gridPt (N j : ℕ) : ℝ≥0 := (j : ℝ≥0) / ((N : ℝ≥0) + 1)

lemma gridUp_le_iff (N j : ℕ) (s : ℝ≥0) : gridUp N s ≤ j ↔ s ≤ gridPt N j := by
  unfold gridUp gridPt
  rw [Nat.ceil_le, le_div_iff₀ (by positivity)]

lemma le_gridPt (N : ℕ) (s : ℝ≥0) : s ≤ gridPt N (gridUp N s) := (gridUp_le_iff _ _ _).1 le_rfl

lemma gridPt_mono (N : ℕ) : Monotone (gridPt N) := fun i j h => by
  unfold gridPt; gcongr

lemma gridUp_mono (N : ℕ) : Monotone (gridUp N) := fun _ t h =>
  (gridUp_le_iff _ _ _).2 (h.trans (le_gridPt N t))

lemma gridPt_le_add (N : ℕ) (s : ℝ≥0) : gridPt N (gridUp N s) ≤ s + 1 / ((N : ℝ≥0) + 1) := by
  unfold gridPt gridUp
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one zero_le).le

lemma tendsto_gridPt (s : ℝ≥0) : Tendsto (fun N => gridPt N (gridUp N s)) atTop (𝓝 s) := by
  have h0 : Tendsto (fun N : ℕ => s + 1 / ((N : ℝ≥0) + 1)) atTop (𝓝 (s + 0)) := by
    refine Tendsto.const_add s ?_
    rw [← NNReal.tendsto_coe]
    push_cast
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun N => le_gridPt N s) fun N => gridPt_le_add N s

/-- The events that fix both grid indices are known at the first grid point. -/
lemma measurableSet_grid {τ X : Ω → ℝ≥0} (hτ : IsStop P B τ) (hX : KnownAt P B τ X) {A : Set Ω}
    (hA : Past P B τ A) (N i j : ℕ) :
    MeasurableSet[augFiltration P B (gridPt N i)]
      (A ∩ {ω | (gridUp N (τ ω), gridUp N (X ω)) = (i, j)}) := by
  have h1 : MeasurableSet[augFiltration P B (gridPt N i)] (A ∩ {ω | τ ω ≤ gridPt N i}) := hA _
  have h2 : ∀ j, MeasurableSet[augFiltration P B (gridPt N i)] ({ω | X ω ≤ gridPt N j} ∩ {ω | τ ω ≤ gridPt N i}) := fun j =>
    (inFiltration_iff _ _ _ _).1 (hX _ _)
  have h3 : ∀ i' ≤ i, MeasurableSet[augFiltration P B (gridPt N i)] {ω | τ ω ≤ gridPt N i'} := fun i' hi =>
    augFiltration_mono (gridPt_mono N hi) _ ((inFiltration_iff _ _ _ _).1 (hτ _))
  have h4 : MeasurableSet[augFiltration P B (gridPt N i)] {ω | gridUp N (τ ω) < i} := by
    rcases i with _ | i
    · simp
    · simp only [Nat.lt_succ_iff, gridUp_le_iff]; exact h3 i (Nat.le_succ i)
  have h5 : MeasurableSet[augFiltration P B (gridPt N i)] ({ω | gridUp N (X ω) < j} ∩ {ω | τ ω ≤ gridPt N i}) := by
    rcases j with _ | j
    · simp
    · simp only [Nat.lt_succ_iff, gridUp_le_iff]; exact h2 j
  have e : A ∩ {ω | (gridUp N (τ ω), gridUp N (X ω)) = (i, j)} =
      ((A ∩ {ω | τ ω ≤ gridPt N i}) \ {ω | gridUp N (τ ω) < i}) ∩
        (({ω | X ω ≤ gridPt N j} ∩ {ω | τ ω ≤ gridPt N i}) \
          ({ω | gridUp N (X ω) < j} ∩ {ω | τ ω ≤ gridPt N i})) := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, Prod.mk.injEq, Set.mem_sdiff, ← gridUp_le_iff]
    constructor
    · rintro ⟨ha, h, h'⟩
      exact ⟨⟨⟨ha, h.le⟩, by omega⟩, ⟨h'.le, h.le⟩, by omega⟩
    · rintro ⟨⟨⟨ha, h⟩, h'⟩, ⟨h'', _⟩, h3⟩
      refine ⟨ha, by omega, ?_⟩
      by_contra hne
      exact h3 ⟨by omega, h⟩
  rw [e]
  exact (h1.diff h4).inter ((h2 j).diff h5)

/-- **The Markov property at a stopping time.** -/
theorem step_integral (hB : IsBrownianReal B P) (x₀ μ r : ℝ) {τ X : Ω → ℝ≥0}
    (hτ : IsStop P B τ) (hX : KnownAt P B τ X) (hle : ∀ ω, τ ω ≤ X ω) {T : ℝ≥0}
    (hT : ∀ ω, X ω ≤ T) {A : Set Ω} (hA : Past P B τ A) {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) {C : ℝ} (hC : ∀ s y, |F s y| ≤ C) :
    ∫ ω in A, Real.exp (-(r * X ω)) * F (X ω) (x₀ + μ * X ω + B (X ω) ω) ∂P =
      ∫ ω in A, Real.exp (-(r * τ ω)) *
        evo μ r ((X ω : ℝ) - τ ω) (F (X ω)) (x₀ + μ * τ ω + B (τ ω) ω) ∂P ∧
    IntegrableOn (fun ω => Real.exp (-(r * τ ω)) *
        evo μ r ((X ω : ℝ) - τ ω) (F (X ω)) (x₀ + μ * τ ω + B (τ ω) ω)) A P := by
  have hP := brownian_prob hB
  have hB' := hB.toIsPreBrownianReal
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hAn := hA.nullMeasurableSet hB'.aemeasurable
  obtain ⟨M, hM⟩ : ∃ M, M = Real.exp (|r| * (T + 1)) := ⟨_, rfl⟩
  have hM0 : 0 < M := hM ▸ Real.exp_pos _
  have hexp : ∀ u : ℝ, 0 ≤ u → u ≤ T + 1 → Real.exp (-(r * u)) ≤ M := by
    intro u hu hu'
    rw [hM]
    refine Real.exp_le_exp.2 ?_
    calc -(r * u) ≤ |r * u| := neg_le_abs _
      _ = |r| * u := by rw [abs_mul, abs_of_nonneg hu]
      _ ≤ _ := by gcongr
  -- the two integrands as functions of the grid points
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : ℝ≥0 → Ω → ℝ, G₁ = fun (q : ℝ≥0) ω =>
    Real.exp (-(r * q)) * F q (x₀ + μ * q + B q ω) := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G₂ : ℝ≥0 → ℝ≥0 → Ω → ℝ, G₂ = fun (p q : ℝ≥0) ω =>
    Real.exp (-(r * p)) * evo μ r ((q : ℝ) - p) (F q) (x₀ + μ * p + B p ω) := ⟨_, rfl⟩
  have hFq : ∀ q : ℝ, Continuous (F q) := fun q =>
    hF.comp (by fun_prop : Continuous fun y : ℝ => (q, y))
  -- joint continuity of the transition
  have hevo : Continuous fun a : ℝ × ℝ × ℝ => evo μ r (a.2.1 - a.1) (F a.2.1) (x₀ + μ * a.1 + a.2.2) :=
    continuous_evo (F := fun a : ℝ × ℝ × ℝ => F a.2.1) (b := fun _ => C)
      (hF.comp (by fun_prop : Continuous fun a : (ℝ × ℝ × ℝ) × ℝ => (a.1.2.1, a.2)))
      (by fun_prop) (by fun_prop) continuous_const fun a y => hC _ _
  have hevob : ∀ p q : ℝ≥0, p ≤ q → (q : ℝ) ≤ T + 1 → ∀ x, |evo μ r ((q : ℝ) - p) (F q) x| ≤ M * C := by
    intro p q hpq hq x
    have hpq' : (p : ℝ) ≤ q := hpq
    have h1 := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun z => F q (x + μ * ((q : ℝ) - p) + √((q : ℝ) - p) * z)) (ae_of_all _ fun z => hC _ _)
    unfold evo
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (hexp _ (by linarith) (by linarith [p.coe_nonneg])) ?_ (abs_nonneg _) hM0.le
    simpa using h1
  have hb₁ : ∀ q : ℝ≥0, (q : ℝ) ≤ T + 1 → ∀ ω, |G₁ q ω| ≤ M * C := by
    intro q hq ω
    rw [hG₁]; simp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hexp _ q.coe_nonneg hq) (hC _ _) (abs_nonneg _) hM0.le
  have hb₂ : ∀ p q : ℝ≥0, p ≤ q → (q : ℝ) ≤ T + 1 → ∀ ω, |G₂ p q ω| ≤ M * (M * C) := by
    intro p q hpq hq ω
    have hpq' : (p : ℝ) ≤ q := hpq
    rw [hG₂]; simp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hexp _ p.coe_nonneg (hpq'.trans hq)) (hevob p q hpq hq _) (abs_nonneg _) hM0.le
  have hm₁ : ∀ q : ℝ≥0, AEMeasurable (G₁ q) P := by
    intro q
    rw [hG₁]
    have h1 : Measurable fun b : ℝ => Real.exp (-(r * q)) * F q (x₀ + μ * q + b) :=
      (continuous_const.mul ((hFq q).comp (by fun_prop))).measurable
    exact h1.comp_aemeasurable (hB'.aemeasurable q)
  have hm₂ : ∀ p q : ℝ≥0, AEMeasurable (G₂ p q) P := by
    intro p q
    rw [hG₂]
    have h1 : Measurable fun b : ℝ => Real.exp (-(r * p)) *
        evo μ r ((q : ℝ) - p) (F q) (x₀ + μ * p + b) :=
      (continuous_const.mul (hevo.comp
        (by fun_prop : Continuous fun b : ℝ => ((p : ℝ), (q : ℝ), b)))).measurable
    exact h1.comp_aemeasurable (hB'.aemeasurable p)
  -- the grid identity
  have hgT : ∀ N ω, ((gridPt N (gridUp N (X ω)) : ℝ≥0) : ℝ) ≤ T + 1 := by
    intro N ω
    have h1 : gridPt N (gridUp N (X ω)) ≤ T + 1 := by
      refine (gridPt_le_add N _).trans (add_le_add (hT ω) ?_)
      rw [div_le_one (by positivity)]; simp
    exact_mod_cast h1
  have hgle : ∀ N ω, gridPt N (gridUp N (τ ω)) ≤ gridPt N (gridUp N (X ω)) := fun N ω =>
    gridPt_mono N (gridUp_mono N (hle ω))
  have key : ∀ N : ℕ,
      ∫ ω in A, G₁ (gridPt N (gridUp N (X ω))) ω ∂P =
        ∫ ω in A, G₂ (gridPt N (gridUp N (τ ω))) (gridPt N (gridUp N (X ω))) ω ∂P ∧
      IntegrableOn (fun ω => G₁ (gridPt N (gridUp N (X ω))) ω) A P ∧
      IntegrableOn (fun ω => G₂ (gridPt N (gridUp N (τ ω))) (gridPt N (gridUp N (X ω))) ω) A P := by
    intro N
    set L := gridUp N T with hL
    -- indices with `i ≤ j ≤ L`
    set s := ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun p : ℕ × ℕ => p.1 ≤ p.2
      with hs
    have hmem : ∀ ω, (gridUp N (τ ω), gridUp N (X ω)) ∈ s := by
      intro ω
      have h1 := gridUp_mono N (hT ω)
      have h2 := gridUp_mono N (hle ω)
      simp only [hs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    have hsT : ∀ p ∈ s, ((gridPt N p.2 : ℝ≥0) : ℝ) ≤ T + 1 := by
      intro p hp
      simp only [hs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have h1 : gridPt N p.2 ≤ T + 1 := by
        refine (gridPt_mono N (show p.2 ≤ L by omega)).trans ((gridPt_le_add N T).trans ?_)
        gcongr
        rw [div_le_one (by positivity)]; simp
      exact_mod_cast h1
    have hsle : ∀ p ∈ s, gridPt N p.1 ≤ gridPt N p.2 := fun p hp => by
      simp only [hs, Finset.mem_filter] at hp
      exact gridPt_mono N hp.2
    have hE : ∀ p ∈ s, MeasurableSet[augFiltration P B (gridPt N p.1)]
        (A ∩ {ω | (gridUp N (τ ω), gridUp N (X ω)) = p}) := fun p _ =>
      measurableSet_grid hτ hX hA N p.1 p.2
    have h1 := setIntegral_label s hAn (fun ω => (gridUp N (τ ω), gridUp N (X ω))) hmem
      (fun p => G₁ (gridPt N p.2)) (fun p hp => nullMeasurableSet_aug hB'.aemeasurable (hE p hp))
      fun p hp => Integrable.of_bound (hm₁ _).aestronglyMeasurable (M * C)
        (ae_of_all _ (hb₁ _ (hsT p hp)))
    have h2 := setIntegral_label s hAn (fun ω => (gridUp N (τ ω), gridUp N (X ω))) hmem
      (fun p => G₂ (gridPt N p.1) (gridPt N p.2))
      (fun p hp => nullMeasurableSet_aug hB'.aemeasurable (hE p hp))
      fun p hp => Integrable.of_bound (hm₂ _ _).aestronglyMeasurable (M * (M * C))
        (ae_of_all _ (hb₂ _ _ (hsle p hp) (hsT p hp)))
    refine ⟨?_, h1.2, h2.2⟩
    rw [h1.1, h2.1]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hG₁, hG₂]
    exact setIntegral_drift hB x₀ μ r (hsle p hp) (hE p hp) (hFq _) (hC _)
  -- the limit
  have hc₁ : ∀ᵐ ω ∂P, Tendsto (fun N => G₁ (gridPt N (gridUp N (X ω))) ω) atTop
      (𝓝 (G₁ (X ω) ω)) := by
    filter_upwards [hB.cont] with ω hω
    have h1 : Continuous fun q : ℝ≥0 => G₁ q ω := by
      rw [hG₁]
      exact (by fun_prop : Continuous fun q : ℝ≥0 => Real.exp (-(r * q))).mul
        (hF.comp (by fun_prop : Continuous fun q : ℝ≥0 => ((q : ℝ), x₀ + μ * q + B q ω)))
    exact (h1.tendsto _).comp (tendsto_gridPt _)
  have hc₂ : ∀ᵐ ω ∂P, Tendsto (fun N => G₂ (gridPt N (gridUp N (τ ω))) (gridPt N (gridUp N (X ω))) ω)
      atTop (𝓝 (G₂ (τ ω) (X ω) ω)) := by
    filter_upwards [hB.cont] with ω hω
    have h1 : Continuous fun a : ℝ≥0 × ℝ≥0 => G₂ a.1 a.2 ω := by
      rw [hG₂]
      exact (by fun_prop : Continuous fun a : ℝ≥0 × ℝ≥0 => Real.exp (-(r * a.1))).mul
        (hevo.comp (by fun_prop :
          Continuous fun a : ℝ≥0 × ℝ≥0 => ((a.1 : ℝ), (a.2 : ℝ), B a.1 ω)))
    exact (h1.tendsto (τ ω, X ω)).comp ((tendsto_gridPt _).prodMk_nhds (tendsto_gridPt _))
  have hl₁ := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ => M * C)
    (fun N => (key N).2.1.aestronglyMeasurable) (integrable_const _)
    (fun N => ae_of_all _ fun ω => hb₁ _ (hgT N ω) ω) (ae_restrict_of_ae hc₁)
  have hl₂ := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ => M * (M * C))
    (fun N => (key N).2.2.aestronglyMeasurable) (integrable_const _)
    (fun N => ae_of_all _ fun ω => hb₂ _ _ (hgle N ω) (hgT N ω) ω) (ae_restrict_of_ae hc₂)
  have hfin := tendsto_nhds_unique (hl₁.congr fun N => (key N).1) hl₂
  constructor
  · rw [hG₁, hG₂] at hfin; exact hfin
  · have h3 : AEStronglyMeasurable (fun ω => G₂ (τ ω) (X ω) ω) (P.restrict A) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun N => (key N).2.2.aestronglyMeasurable)
        (ae_restrict_of_ae hc₂)
    have h4 : Integrable (fun ω => G₂ (τ ω) (X ω) ω) (P.restrict A) := by
      refine Integrable.of_bound h3 (M * (M * C)) (ae_of_all _ fun ω => ?_)
      have : (X ω : ℝ) ≤ T := hT ω
      exact hb₂ _ _ (hle ω) (by linarith) ω
    rw [hG₂] at h4; exact h4

end BlackScholesAmericanPutSharpCalendar
