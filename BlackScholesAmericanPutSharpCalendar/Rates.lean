/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.RuleValue

/-!
# The exponential rate: both bounds in terms of the starting price
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {r σ K : ℝ} {T : ℝ≥0}

/-- The logarithmic prices of a compact set above the boundary stay away from it. -/
lemma exists_log_bounds {b σ : ℝ} {J : Set ℝ} (hJ : IsCompact J)
    (hsub : ∀ s ∈ J, 0 < s ∧ b < Real.log s / σ) :
    ∃ lo hi : ℝ, b < lo ∧ ∀ s ∈ J, lo ≤ Real.log s / σ ∧ Real.log s / σ ≤ hi := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨b + 1, 0, by linarith, fun s hs => absurd hs (notMem_empty s)⟩
  have hc : ContinuousOn (fun s => Real.log s / σ) J :=
    (Real.continuousOn_log.mono fun s hs => (hsub s hs).1.ne').div_const σ
  obtain ⟨s₁, h1, h2⟩ := hJ.exists_isMinOn hne hc
  obtain ⟨s₂, -, h4⟩ := hJ.exists_isMaxOn hne hc
  exact ⟨_, _, (hsub s₁ h1).2, fun s hs => ⟨h2 hs, h4 hs⟩⟩

/-- **The explicit rule**, with the constants chosen before the probability space. -/
theorem exists_rule (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 / 8 ∧ ∃ ξ : ℕ → ℝ, (∀ n, 0 < ξ n ∧ ξ n < 1) ∧
      ∀ hi : ℝ, ∃ k₀ : ℕ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsBrownianReal B P → ∀ s : ℝ, 0 < s → bd r σ K T < Real.log s / σ → Real.log s / σ ≤ hi →
        ∀ k : ℕ, 2 ≤ k → k₀ ≤ k →
          american P B r σ K T s - gain P B r σ K s (ruleExercise P B r σ K T s ζ ξ k) ≤
            K * Real.exp (-((1 - ε) * √((k : ℝ) / 8))) := by
  obtain ⟨ζ, hζ, hζ', ξ, hξ, β₀, C, hβ, hC, hC0, hstep, hrate⟩ :=
    exists_rule_constants hr hσ hK T.coe_nonneg hε hε'
  refine ⟨ζ, hζ, hζ', ξ, hξ, fun hi => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hrate (hi - bd r σ K T)
  refine ⟨k₀, fun Ω _ P B hB s hs hlo hhi k hk hkk => ?_⟩
  rw [american_eq_val hB hr.le hσ hK hs]
  refine (rule_loss_le hB hr hσ hK hζ.le (fun n => (hξ n).1.le) hβ hC hC0 hstep hs hlo hk).trans ?_
  refine le_trans ((min_le_right _ _).trans ?_) (hk₀ k hkk)
  have := hC (k - 1)
  gcongr
  exact max_le (by linarith) (by linarith)

/-- The upper bound for the least adaptive loss. -/
theorem adaptLoss_upper (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (T : ℝ≥0) (hi : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ s : ℝ, 0 < s → bd r σ K T < Real.log s / σ → Real.log s / σ ≤ hi →
      ∀ k : ℕ, k₀ ≤ k →
        adaptLoss P B r σ K T k s ≤ K * Real.exp (-((1 - ε) * √((k : ℝ) / 8))) := by
  obtain ⟨ζ, hζ, -, ξ, hξ, h⟩ := exists_rule.{u} hr hσ hK T hε hε'
  obtain ⟨k₀, hk₀⟩ := h hi
  refine ⟨max k₀ 2, le_max_right _ _, fun Ω _ P B hB s hs hlo hhi k hk => ?_⟩
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have h1 := rule_policy (T := T) hB hr hσ hK hζ.le (fun n => (hξ n).1.le) s hk2
  exact (adaptLoss_le_loss hB hσ hK hs (by omega) h1.1 h1.2.1).trans
    (hk₀ Ω P B hB s hs hlo hhi k hk2 ((le_max_left _ _).trans hk))

/-- The lower bound for the least adaptive loss. -/
theorem adaptLoss_lower (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T) {lo hi : ℝ}
    (hlo : bd r σ K T < lo) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ s : ℝ, 0 < s → lo ≤ Real.log s / σ → Real.log s / σ ≤ hi →
      ∀ k : ℕ, 1 ≤ k →
        K * Real.exp (-((1 + ε) * √((max k k₀ : ℕ) / 8 : ℝ))) ≤ adaptLoss P B r σ K T k s := by
  obtain ⟨k₀, h⟩ := lossN_lower_rate hr hσ hK (NNReal.coe_pos.2 hT) hlo (hi := hi) hε hε'
  refine ⟨max k₀ 1, le_max_right _ _, fun Ω _ P B hB s hs h1 h2 k hk => ?_⟩
  refine (h (max k (max k₀ 1)) (by omega) _ h1 h2).trans ?_
  exact (lossN_anti hK.le (le_max_left _ _) T.coe_nonneg _).trans
    (lossN_le_adaptLoss hB hr.le hσ hK hs hk)

/-- **The number of dates.** Let `r, σ, K, T > 0` and `0 < δ < 1`. For starting prices in a bounded
interval above the boundary (`lo ≤ log s / σ ≤ hi`) and all large `Λ`, a least loss of at most `K e^{-Λ}` with
`k ≥ 1` dates needs `k ≥ (8 - δ) Λ²`. -/
theorem dates_lower (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T) {lo hi : ℝ}
    (hlo : bd r σ K T < lo) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ s : ℝ, 0 < s → lo ≤ Real.log s / σ → Real.log s / σ ≤ hi →
      ∀ k : ℕ, 1 ≤ k → ∀ Λ : ℝ, Λ₀ ≤ Λ →
        adaptLoss P B r σ K T k s ≤ K * Real.exp (-Λ) → (8 - δ) * Λ ^ 2 ≤ (k : ℝ) := by
  obtain ⟨k₀, hk₀, h⟩ := adaptLoss_lower.{u} hr hσ hK hT hlo (hi := hi) (ε := δ / 32) (by positivity)
    (by linarith)
  refine ⟨(1 + δ / 32) * √((k₀ : ℝ) / 8) + 1, by positivity, fun Ω _ P B hB s hs h1 h2 k hk Λ hΛ hD => ?_⟩
  have h3 := (h Ω P B hB s hs h1 h2 k hk).trans hD
  have h4 := Real.exp_le_exp.1 (le_of_mul_le_mul_left h3 hK)
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rcases le_total k k₀ with hkk | hkk
  · rw [max_eq_right hkk] at h4; linarith
  · rw [max_eq_left hkk] at h4
    have h5 : Λ ≤ (1 + δ / 32) * √((k : ℝ) / 8) := by linarith
    have h6 := pow_le_pow_left₀ hΛ0.le h5 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h6
    have h7 : (8 - δ) * (1 + δ / 32) ^ 2 ≤ 8 := by nlinarith [mul_pos hδ hδ]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc (8 - δ) * Λ ^ 2 ≤ (8 - δ) * ((1 + δ / 32) ^ 2 * ((k : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left h6 (by linarith)
      _ = (8 - δ) * (1 + δ / 32) ^ 2 * (k / 8) := by ring
      _ ≤ 8 * (k / 8) := by gcongr
      _ = k := by ring

end BlackScholesAmericanPutSharpCalendar
