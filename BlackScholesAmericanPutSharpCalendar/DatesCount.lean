/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Rates

/-!
# The number of dates needed for a given accuracy
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {r σ K : ℝ} {T : ℝ≥0}

/-- With enough dates the exponential bound is as small as wanted. -/
lemma exp_le_of_dates {c L : ℝ} (hc : 0 < c) {k : ℕ} (hk : 8 * L ^ 2 / c ^ 2 ≤ k) :
    Real.exp (-(c * √((k : ℝ) / 8))) ≤ Real.exp (-L) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 : L / c ≤ √((k : ℝ) / 8) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, le_div_iff₀ (by norm_num)]
    calc L ^ 2 / c ^ 2 * (8 : ℝ) = 8 * L ^ 2 / c ^ 2 := by ring
      _ ≤ (k : ℝ) := hk
  calc L = c * (L / c) := by field_simp
    _ ≤ _ := by gcongr

/-- The number of dates needed grows like `8 log² (1 / ε)`. -/
theorem dates_uniform (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T)
    {J : Set ℝ} (hJ : IsCompact J) (hsub : ∀ s ∈ J, 0 < s ∧ bd r σ K T < Real.log s / σ) :
    TendstoUniformlyOn
      (fun (ε : ℝ) (s : ℝ) => (datesNeeded P B r σ K T s ε : ℝ) / Real.log (1 / ε) ^ 2)
      (fun _ => 8) (𝓝[>] 0) J := by
  obtain ⟨lo, hi, hlo, hb⟩ := exists_log_bounds hJ hsub
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨a, ha0, ha1, haη⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 48 * a ≤ η / 2 :=
    ⟨min (1 / 2) (η / 96), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 2) (η / 96)]⟩
  obtain ⟨δ, hδ0, hδ1, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < η :=
    ⟨min η 1 / 2, by positivity, by linarith [min_le_right η 1], by
      have := min_le_left η 1
      have : 0 < min η 1 := by positivity
      linarith⟩
  obtain ⟨k₀, hk₀, h1⟩ := adaptLoss_upper.{u} hr hσ hK T hi ha0 (by linarith)
  obtain ⟨Λ₀, hΛ₀, h2⟩ := dates_lower.{u} hr hσ hK hT hlo (hi := hi) hδ0 hδ1
  have hL : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    have : (fun ε : ℝ => Real.log (1 / ε)) = fun ε => -Real.log ε := by
      funext ε; rw [one_div, Real.log_inv]
    rw [this]; exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [hL.eventually (eventually_ge_atTop (max Λ₀ (max (k₀ : ℝ) (2 / η + 1)))),
    self_mem_nhdsWithin] with ε hεL hε s hs
  have hε0 : 0 < ε := hε
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log (1 / ε) := ⟨_, rfl⟩
  rw [← hLdef] at hεL ⊢
  have hL1 : Λ₀ ≤ L := (le_max_left _ _).trans hεL
  have hL2 : (k₀ : ℝ) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hεL
  have hL3 : 2 / η + 1 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hεL
  have hη2 : 0 < 2 / η := by positivity
  have hL0 : 1 ≤ L := by linarith
  have hεe : ε * K = K * Real.exp (-L) := by
    rw [hLdef, one_div, Real.log_inv, neg_neg, Real.exp_log hε0, mul_comm]
  obtain ⟨hs0, hsb⟩ := hsub s hs
  have hc : 0 < 1 - a := by linarith
  have hc2 : 1 ≤ 1 / (1 - a) ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hc.le (by linarith)
  -- an admissible number of dates
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈8 * L ^ 2 / (1 - a) ^ 2⌉₊ := ⟨_, rfl⟩
  have hn1 : 8 * L ^ 2 / (1 - a) ^ 2 ≤ n := hn ▸ Nat.le_ceil _
  have hn2 : (n : ℝ) < 8 * L ^ 2 / (1 - a) ^ 2 + 1 := hn ▸ Nat.ceil_lt_add_one (by positivity)
  have hL28 : L ≤ 8 * L ^ 2 / (1 - a) ^ 2 := by
    calc L ≤ 8 * L ^ 2 * 1 := by nlinarith
      _ ≤ 8 * L ^ 2 * (1 / (1 - a) ^ 2) := by gcongr
      _ = _ := by ring
  have hnk : k₀ ≤ n := by exact_mod_cast hL2.trans (hL28.trans hn1)
  have hmem : n ∈ {k : ℕ | 1 ≤ k ∧ adaptLoss P B r σ K T k s ≤ ε * K} := by
    refine ⟨by omega, (h1 Ω P B hB s hs0 hsb (hb s hs).2 n hnk).trans ?_⟩
    rw [hεe]
    exact mul_le_mul_of_nonneg_left (exp_le_of_dates hc hn1) hK.le
  obtain ⟨N, hN⟩ : ∃ N, N = datesNeeded P B r σ K T s ε := ⟨_, rfl⟩
  have hNn : N ≤ n := hN ▸ Nat.sInf_le hmem
  have hNmem : N ∈ {k : ℕ | 1 ≤ k ∧ adaptLoss P B r σ K T k s ≤ ε * K} := hN ▸ Nat.sInf_mem ⟨n, hmem⟩
  have hN2 := h2 Ω P B hB s hs0 (hb s hs).1 (hb s hs).2 N hNmem.1 L hL1 (hεe ▸ hNmem.2)
  rw [← hN]
  have hLL : 0 < L ^ 2 := by positivity
  have u1 : 8 - δ ≤ N / L ^ 2 := by rw [le_div_iff₀ hLL]; exact hN2
  have u2 : (N : ℝ) / L ^ 2 < 8 + η := by
    have hNn' : (N : ℝ) ≤ n := by exact_mod_cast hNn
    have h3 : 1 / (1 - a) ^ 2 ≤ 1 + 6 * a := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ a * ((1 - 2 * a) * (4 - 3 * a)) :=
        mul_nonneg ha0.le (mul_nonneg (by linarith) (by linarith))
      nlinarith
    have h4 : 2 / η < L ^ 2 := by nlinarith
    have h5 : 1 < η / 2 * L ^ 2 := by
      rw [div_lt_iff₀ hη] at h4; linarith
    rw [div_lt_iff₀ hLL]
    calc (N : ℝ) < 8 * L ^ 2 / (1 - a) ^ 2 + 1 := hNn'.trans_lt hn2
      _ = 8 * L ^ 2 * (1 / (1 - a) ^ 2) + 1 := by ring
      _ ≤ 8 * L ^ 2 * (1 + 6 * a) + 1 := by gcongr
      _ < (8 + η) * L ^ 2 := by nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end BlackScholesAmericanPutSharpCalendar
