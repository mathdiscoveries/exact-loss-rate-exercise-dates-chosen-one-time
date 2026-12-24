/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.StoppedStep
public import BlackScholesAmericanPutSharpCalendar.Dynamic

/-!
# Comparison along a schedule

`compare_le` bounds the value of a schedule with an exercise time by functions `V i` that dominate the
payoff where exercise takes place and the transition of the next function where it does not.
`compare_ge` is the reverse bound. `gain_eq` writes the value of an exercise time in the logarithmic
price.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The logarithmic price `x₀ + μ t + B_t`. -/
def logZ (B : ℝ≥0 → Ω → ℝ) (x₀ μ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := x₀ + μ * t + B t ω

lemma exp_neg_le {r T u : ℝ} (hu : 0 ≤ u) (huT : u ≤ T) :
    Real.exp (-(r * u)) ≤ Real.exp (|r| * T) := by
  refine Real.exp_le_exp.2 ?_
  calc -(r * u) ≤ |r * u| := neg_le_abs _
    _ = |r| * u := by rw [abs_mul, abs_of_nonneg hu]
    _ ≤ _ := by gcongr

/-- A discounted bounded continuous function of the state at a bounded stopping time is integrable. -/
lemma integrable_state (hB : IsBrownianReal B P) (x₀ μ r : ℝ) {θ : Ω → ℝ≥0} (hθ : IsStop P B θ)
    {T : ℝ≥0} (hθT : ∀ᵐ ω ∂P, θ ω ≤ T) {ψ : ℝ → ℝ → ℝ} (hψ : Continuous (Function.uncurry ψ)) {C : ℝ}
    (hC : ∀ s y, |ψ s y| ≤ C) :
    Integrable (fun ω => Real.exp (-(r * θ ω)) * ψ (θ ω) (logZ B x₀ μ (θ ω) ω)) P := by
  have hP := brownian_prob hB
  have h1 : Continuous fun a : ℝ≥0 × ℝ => Real.exp (-(r * a.1)) * ψ a.1 (x₀ + μ * a.1 + a.2) :=
    (by fun_prop : Continuous fun a : ℝ≥0 × ℝ => Real.exp (-(r * a.1))).mul
      (hψ.comp (by fun_prop : Continuous fun a : ℝ≥0 × ℝ => ((a.1 : ℝ), x₀ + μ * a.1 + a.2)))
  refine Integrable.of_bound (aemeasurable_state hB hθ h1.measurable).aestronglyMeasurable
    (Real.exp (|r| * T) * C) ?_
  filter_upwards [hθT] with ω hω
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (exp_neg_le (θ ω).coe_nonneg hω) (hC _ _) (abs_nonneg _) (Real.exp_pos _).le

/-- **Upper comparison along a schedule.** The event `A (i + 1)` is that no exercise takes place at
the dates `0, ..., i`. -/
theorem compare_le (hB : IsBrownianReal B P) (x₀ μ r : ℝ) {T : ℝ≥0} {n : ℕ} {τ : ℕ → Ω → ℝ≥0}
    {A : ℕ → Set Ω} {θ : Ω → ℝ≥0} (hτ0 : IsStop P B (τ 0))
    (hknown : ∀ i < n, KnownAt P B (τ i) (τ (i + 1)))
    (hmono : ∀ i < n, ∀ ω, τ i ω ≤ τ (i + 1) ω) (hT : ∀ i ≤ n, ∀ ω, τ i ω ≤ T)
    (hA0 : A 0 = univ) (hA : ∀ i < n, Past P B (τ i) (A (i + 1))) (hsub : ∀ i < n, A (i + 1) ⊆ A i)
    (hθ : IsStop P B θ) (hθT : ∀ᵐ ω ∂P, θ ω ≤ T)
    (hstop : ∀ i < n, ∀ᵐ ω ∂P, ω ∈ A i → ω ∉ A (i + 1) → θ ω = τ i ω)
    (hlast : ∀ᵐ ω ∂P, ω ∈ A n → θ ω = τ n ω)
    {ψ : ℝ → ℝ → ℝ} (hψ : Continuous (Function.uncurry ψ)) {C : ℝ} (hC : ∀ s y, |ψ s y| ≤ C)
    {V : ℕ → ℝ → ℝ → ℝ} (hV : ∀ i, Continuous (Function.uncurry (V i))) {D : ℝ}
    (hD : ∀ i s y, |V i s y| ≤ D)
    (h1 : ∀ i < n, ∀ᵐ ω ∂P, ω ∈ A i → ω ∉ A (i + 1) →
      ψ (τ i ω) (logZ B x₀ μ (τ i ω) ω) ≤ V i (τ i ω) (logZ B x₀ μ (τ i ω) ω))
    (h2 : ∀ i < n, ∀ᵐ ω ∂P, ω ∈ A (i + 1) →
      evo μ r ((τ (i + 1) ω : ℝ) - τ i ω) (V (i + 1) (τ (i + 1) ω)) (logZ B x₀ μ (τ i ω) ω) ≤
        V i (τ i ω) (logZ B x₀ μ (τ i ω) ω))
    (h3 : ∀ᵐ ω ∂P, ω ∈ A n →
      ψ (τ n ω) (logZ B x₀ μ (τ n ω) ω) ≤ V n (τ n ω) (logZ B x₀ μ (τ n ω) ω)) :
    ∫ ω, Real.exp (-(r * θ ω)) * ψ (θ ω) (logZ B x₀ μ (θ ω) ω) ∂P ≤
      ∫ ω, Real.exp (-(r * τ 0 ω)) * V 0 (τ 0 ω) (logZ B x₀ μ (τ 0 ω) ω) ∂P := by
  have hP := brownian_prob hB
  have hstops : ∀ i ≤ n, IsStop P B (τ i) := by
    intro i
    induction i with
    | zero => exact fun _ => hτ0
    | succ i _ => exact fun hi => (hknown i (by omega)).isStop (hmono i (by omega))
  have hAn : ∀ i ≤ n, NullMeasurableSet (A i) P := by
    intro i hi
    rcases i with _ | i
    · rw [hA0]; exact nullMeasurableSet_univ
    · exact (hA i (by omega)).nullMeasurableSet hB.toIsPreBrownianReal.aemeasurable
  obtain ⟨g, hg⟩ : ∃ g : Ω → ℝ, g = fun ω =>
    Real.exp (-(r * θ ω)) * ψ (θ ω) (logZ B x₀ μ (θ ω) ω) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → Ω → ℝ, v = fun i ω =>
    Real.exp (-(r * τ i ω)) * V i (τ i ω) (logZ B x₀ μ (τ i ω) ω) := ⟨_, rfl⟩
  have hgi : Integrable g P := hg ▸ integrable_state hB x₀ μ r hθ hθT hψ hC
  have hvi : ∀ i ≤ n, Integrable (v i) P := fun i hi => hv ▸
    integrable_state hB x₀ μ r (hstops i hi) (ae_of_all _ (hT i hi)) (hV i) (hD i)
  have claim : ∀ j ≤ n, ∫ ω in A (n - j), g ω ∂P ≤ ∫ ω in A (n - j), v (n - j) ω ∂P := by
    intro j
    induction j with
    | zero =>
      intro _
      refine integral_mono_ae hgi.integrableOn (hvi n le_rfl).integrableOn ?_
      refine (ae_restrict_iff'₀ (hAn n le_rfl)).2 ?_
      filter_upwards [hlast, h3] with ω h4 h5 hω
      rw [hg, hv]
      simp only [h4 hω, Nat.sub_zero]
      exact mul_le_mul_of_nonneg_left (h5 hω) (Real.exp_pos _).le
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, i = n - (j + 1) := ⟨_, rfl⟩
      have hi1 : n - j = i + 1 := by omega
      have hin : i < n := by omega
      rw [hi1] at ih
      rw [← hi]
      have e : A i ∩ A (i + 1) = A (i + 1) := inter_eq_right.2 (hsub i hin)
      rw [← integral_inter_add_sdiff₀ (hAn (i + 1) hin) hgi.integrableOn,
        ← integral_inter_add_sdiff₀ (hAn (i + 1) hin) (hvi i hin.le).integrableOn, e]
      refine add_le_add (ih.trans ?_) ?_
      · -- one step of the Markov property
        have h4 := step_integral hB x₀ μ r (hstops i hin.le) (hknown i hin) (hmono i hin)
          (hT (i + 1) hin) (hA i hin) (hV (i + 1)) (hD (i + 1))
        have h5 : ∫ ω in A (i + 1), v (i + 1) ω ∂P = ∫ ω in A (i + 1),
            Real.exp (-(r * τ (i + 1) ω)) * V (i + 1) (τ (i + 1) ω)
              (x₀ + μ * τ (i + 1) ω + B (τ (i + 1) ω) ω) ∂P := by
          rw [hv]; rfl
        rw [h5, h4.1]
        refine integral_mono_ae h4.2 (hvi i hin.le).integrableOn ?_
        refine (ae_restrict_iff'₀ (hAn (i + 1) hin)).2 ?_
        filter_upwards [h2 i hin] with ω h6 hω
        rw [hv]
        exact mul_le_mul_of_nonneg_left (h6 hω) (Real.exp_pos _).le
      · refine integral_mono_ae hgi.integrableOn (hvi i hin.le).integrableOn ?_
        refine (ae_restrict_iff'₀ ((hAn i hin.le).diff (hAn (i + 1) hin))).2 ?_
        filter_upwards [hstop i hin, h1 i hin] with ω h4 h5 hω
        rw [hg, hv]
        simp only [h4 hω.1 hω.2]
        exact mul_le_mul_of_nonneg_left (h5 hω.1 hω.2) (Real.exp_pos _).le
  have h4 := claim n le_rfl
  rw [Nat.sub_self, hA0, setIntegral_univ, setIntegral_univ, hg, hv] at h4
  exact h4

/-- **Lower comparison along a schedule.** -/
theorem compare_ge (hB : IsBrownianReal B P) (x₀ μ r : ℝ) {T : ℝ≥0} {n : ℕ} {τ : ℕ → Ω → ℝ≥0}
    {A : ℕ → Set Ω} {θ : Ω → ℝ≥0} (hτ0 : IsStop P B (τ 0))
    (hknown : ∀ i < n, KnownAt P B (τ i) (τ (i + 1)))
    (hmono : ∀ i < n, ∀ ω, τ i ω ≤ τ (i + 1) ω) (hT : ∀ i ≤ n, ∀ ω, τ i ω ≤ T)
    (hA0 : A 0 = univ) (hA : ∀ i < n, Past P B (τ i) (A (i + 1))) (hsub : ∀ i < n, A (i + 1) ⊆ A i)
    (hθ : IsStop P B θ) (hθT : ∀ᵐ ω ∂P, θ ω ≤ T)
    (hstop : ∀ i < n, ∀ᵐ ω ∂P, ω ∈ A i → ω ∉ A (i + 1) → θ ω = τ i ω)
    (hlast : ∀ᵐ ω ∂P, ω ∈ A n → θ ω = τ n ω)
    {ψ : ℝ → ℝ → ℝ} (hψ : Continuous (Function.uncurry ψ)) {C : ℝ} (hC : ∀ s y, |ψ s y| ≤ C)
    {V : ℕ → ℝ → ℝ → ℝ} (hV : ∀ i, Continuous (Function.uncurry (V i))) {D : ℝ}
    (hD : ∀ i s y, |V i s y| ≤ D)
    (h1 : ∀ i < n, ∀ᵐ ω ∂P, ω ∈ A i → ω ∉ A (i + 1) →
      V i (τ i ω) (logZ B x₀ μ (τ i ω) ω) ≤ ψ (τ i ω) (logZ B x₀ μ (τ i ω) ω))
    (h2 : ∀ i < n, ∀ᵐ ω ∂P, ω ∈ A (i + 1) → V i (τ i ω) (logZ B x₀ μ (τ i ω) ω) ≤
      evo μ r ((τ (i + 1) ω : ℝ) - τ i ω) (V (i + 1) (τ (i + 1) ω)) (logZ B x₀ μ (τ i ω) ω))
    (h3 : ∀ᵐ ω ∂P, ω ∈ A n →
      V n (τ n ω) (logZ B x₀ μ (τ n ω) ω) ≤ ψ (τ n ω) (logZ B x₀ μ (τ n ω) ω)) :
    ∫ ω, Real.exp (-(r * τ 0 ω)) * V 0 (τ 0 ω) (logZ B x₀ μ (τ 0 ω) ω) ∂P ≤
      ∫ ω, Real.exp (-(r * θ ω)) * ψ (θ ω) (logZ B x₀ μ (θ ω) ω) ∂P := by
  have h := compare_le hB x₀ μ r (ψ := fun s y => -ψ s y) (V := fun i s y => -V i s y) hτ0 hknown
    hmono hT hA0 hA hsub hθ hθT hstop hlast hψ.neg (C := C) (fun s y => by simpa using hC s y)
    (fun i => (hV i).neg) (D := D) (fun i s y => by simpa using hD i s y)
    (fun i hi => by filter_upwards [h1 i hi] with ω h ha hb using neg_le_neg (h ha hb))
    (fun i hi => by
      filter_upwards [h2 i hi] with ω h ha
      rw [evo_neg]; exact neg_le_neg (h ha))
    (by filter_upwards [h3] with ω h ha using neg_le_neg (h ha))
  simp only [mul_neg, integral_neg] at h
  exact neg_le_neg_iff.1 h

omit [MeasurableSpace Ω] in
/-- The price in terms of the logarithmic price. -/
lemma stock_eq {r σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (t : ℝ≥0) (ω : Ω) :
    stock B r σ s t ω = Real.exp (σ * logZ B (Real.log s / σ) (drift r σ) t ω) := by
  have e : σ * logZ B (Real.log s / σ) (drift r σ) t ω =
      Real.log s + ((r - σ ^ 2 / 2) * t + σ * B t ω) := by
    unfold logZ drift; field_simp; ring
  rw [e, Real.exp_add, Real.exp_log hs]; rfl

lemma gain_eq {r σ K s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (θ : Ω → ℝ≥0) :
    gain P B r σ K s θ =
      ∫ ω, Real.exp (-(r * θ ω)) * pay σ K (logZ B (Real.log s / σ) (drift r σ) (θ ω) ω) ∂P := by
  unfold gain
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [stock_eq hσ hs, neg_mul]; rfl

/-- The state at time `0`. -/
lemma integral_zero_state (hB : IsBrownianReal B P) (x₀ μ r : ℝ) (f : ℝ → ℝ → ℝ) :
    ∫ ω, Real.exp (-(r * ((0 : ℝ≥0) : ℝ))) * f ((0 : ℝ≥0) : ℝ) (logZ B x₀ μ 0 ω) ∂P = f 0 x₀ := by
  have hP := brownian_prob hB
  have h : ∫ ω, Real.exp (-(r * ((0 : ℝ≥0) : ℝ))) * f ((0 : ℝ≥0) : ℝ) (logZ B x₀ μ 0 ω) ∂P =
      ∫ _, f 0 x₀ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    simp [logZ, hω]
  simpa using h

end BlackScholesAmericanPutSharpCalendar
