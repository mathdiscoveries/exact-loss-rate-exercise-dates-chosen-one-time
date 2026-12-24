/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.LowerRate

/-!
# Estimates for the cut-off heat kernel, and the final comparison of constants
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

lemma heatPhi_sup (μ b : ℝ) {r ε₀ u₀ u T z : ℝ} (hr : 0 ≤ r) (hε₀ : 0 ≤ ε₀) (hu₀ : 0 < u₀)
    (hu : u₀ ≤ u) (huT : u ≤ T + 1) :
    heatPhi μ r ε₀ b u z ≤ 2 * Real.exp (2 * μ ^ 2 * (T + 1)) / u₀ := by
  have hu0 : 0 < u := hu₀.trans_le hu
  refine max_le ?_ (by positivity)
  have e2 := heatV_le μ r hu0 (z - b)
  have e3 : Real.exp (-(r * u)) * (2 * Real.exp (2 * μ ^ 2 * u) / u *
      Real.exp (-((z - b) ^ 2 / (8 * u)))) ≤ 2 * Real.exp (2 * μ ^ 2 * (T + 1)) / u₀ := by
    have f1 : Real.exp (-(r * u)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr hu0.le))
    have f2 : Real.exp (-((z - b) ^ 2 / (8 * u))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have f3 : 2 * Real.exp (2 * μ ^ 2 * u) / u ≤ 2 * Real.exp (2 * μ ^ 2 * (T + 1)) / u₀ := by
      gcongr
    calc _ ≤ 1 * (2 * Real.exp (2 * μ ^ 2 * (T + 1)) / u₀ * 1) := by gcongr
      _ = _ := by ring
  have e4 : 0 ≤ ε₀ * Real.exp (-(r * u)) := by positivity
  linarith

lemma lt_of_heatPhi_pos {μ r ε₀ b u z : ℝ} (hε₀ : 0 < ε₀) (hu : 0 < u)
    (hz : 0 < heatPhi μ r ε₀ b u z) : b < z := by
  by_contra hcon
  push Not at hcon
  have e1 : heatV μ r u (z - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (heatW_nonpos hu.le (by linarith)))
  have e2 : 0 < ε₀ * Real.exp (-(r * u)) := by positivity
  unfold heatPhi at hz
  rw [max_eq_right (by linarith)] at hz
  exact lt_irrefl _ hz

/-- At time `d ^ 7` the cut-off heat kernel started at distance `d ^ 4` vanishes beyond `d ^ 3`. -/
lemma heatPhi_near {μ r ε₀ b₀ z d k : ℝ} (hkd : k * d = 1) (hd0 : 0 < d) (hd2 : d ≤ 1 / 2)
    (hfar : 2 * Real.exp (2 * μ ^ 2) * k ^ 7 * Real.exp (-(k / 32)) ≤ ε₀)
    (hz : 0 < heatPhi μ r ε₀ (b₀ + d ^ 4) (d ^ 7) z) : z - b₀ ≤ d ^ 3 := by
  by_contra hcon
  push Not at hcon
  have hu₀0 : 0 < d ^ 7 := by positivity
  have hu₀1 : d ^ 7 ≤ 1 := pow_le_one₀ hd0.le (by linarith)
  have e1 : d ^ 4 ≤ d ^ 3 / 2 := by
    have e : d ^ 4 = d ^ 3 * d := by ring
    have := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ d ^ 3)
    rw [e]; linarith
  have e2 : d ^ 3 / 2 ≤ z - (b₀ + d ^ 4) := by linarith
  have e3 := heatV_le μ r hu₀0 (z - (b₀ + d ^ 4))
  set Z := z - (b₀ + d ^ 4) with hZ
  have e4 : k / 32 ≤ Z ^ 2 / (8 * d ^ 7) := by
    have f1 : (d ^ 3 / 2) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) f1
    calc k / 32 * (8 * d ^ 7) = (k * d) * d ^ 6 / 4 := by ring
      _ = (d ^ 3 / 2) ^ 2 := by rw [hkd]; ring
  have e5 : 2 * Real.exp (2 * μ ^ 2 * d ^ 7) / d ^ 7 * Real.exp (-(Z ^ 2 / (8 * d ^ 7))) ≤ ε₀ := by
    refine le_trans ?_ hfar
    have f1 : Real.exp (2 * μ ^ 2 * d ^ 7) ≤ Real.exp (2 * μ ^ 2) :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) hu₀1)
    have f2 : Real.exp (-(Z ^ 2 / (8 * d ^ 7))) ≤ Real.exp (-(k / 32)) :=
      Real.exp_le_exp.2 (neg_le_neg e4)
    have f3 : (d ^ 7)⁻¹ = k ^ 7 := by
      rw [← inv_pow, eq_comm]; congr 1; exact eq_inv_of_mul_eq_one_left hkd
    have hk0 : 0 < k := by
      by_contra h; push Not at h; nlinarith
    rw [div_eq_mul_inv, f3]
    gcongr
  have e6 := mul_le_mul_of_nonneg_left e5 (Real.exp_pos (-(r * d ^ 7))).le
  unfold heatPhi at hz
  rw [max_eq_right (by linarith)] at hz
  exact lt_irrefl _ hz

lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e1 : √a ^ 2 = a := Real.sq_sqrt ha
  have e2 : √b ^ 2 = b := Real.sq_sqrt hb
  have e3 : 0 ≤ √a * √b := by positivity
  nlinarith

/-- The final comparison: polynomial factors are absorbed by a small part of the exponential. -/
lemma final_constants {K κ ε c₃ p v₀ E M k d : ℝ} (hK : 0 < K) (hκ : κ = (1 + ε / 2) * (√8)⁻¹)
    (hκ0 : 0 < κ) (hc₃ : 0 < c₃) (hp : 0 < p) (hv₀ : 0 < v₀) (hE : 0 < E) (hM : 0 ≤ M)
    (hk1 : 1 ≤ k) (hkd : k * d = 1) (hd : 0 < d)
    (hfin : k ^ 24 * Real.exp (-(ε / 2 * (√8)⁻¹ * √k)) ≤
      c₃ * p ^ 2 * v₀ / (2 * E * K * (1 + M) * Real.exp (κ * √M))) :
    K * Real.exp (-((1 + ε) * √(k / 8))) ≤
      c₃ * (d ^ 4 * p) ^ 2 / (k + M) * Real.exp (-κ * √(k + M)) * (d ^ 4) ^ 2 * d ^ 7 / E *
        (v₀ / 2) := by
  have hkM : 0 < k + M := by linarith
  set e := Real.exp (κ * √M) with he
  have he0 : 0 < e := Real.exp_pos _
  set x := Real.exp (-(ε / 2 * (√8)⁻¹ * √k)) with hx
  set y := Real.exp (-κ * √k) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hx0 : 0 < x := Real.exp_pos _
  have h1 : Real.exp (-((1 + ε) * √(k / 8))) = y * x := by
    rw [hx, hy, ← Real.exp_add, Real.sqrt_div (by linarith), hκ]; congr 1; ring
  have h2 : y * e⁻¹ ≤ Real.exp (-κ * √(k + M)) := by
    rw [he, ← Real.exp_neg, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (sqrt_add_le' (by linarith : 0 ≤ k) hM) hκ0.le
    linarith
  have h3 : k + M ≤ k * (1 + M) := by nlinarith
  have h4 : k ^ 24 * d ^ 23 = k := by
    calc k ^ 24 * d ^ 23 = (k * d) ^ 23 * k := by ring
      _ = _ := by rw [hkd]; ring
  have h5 : K * x * (k + M) ≤ c₃ * p ^ 2 * v₀ / (2 * E * e) * d ^ 23 := by
    have g1 := mul_le_mul_of_nonneg_right hfin (by positivity : 0 ≤ d ^ 23 * (K * (1 + M)))
    calc K * x * (k + M) ≤ K * x * (k * (1 + M)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = k ^ 24 * d ^ 23 * (x * (K * (1 + M))) := by rw [h4]; ring
      _ = k ^ 24 * x * (d ^ 23 * (K * (1 + M))) := by ring
      _ ≤ _ := g1
      _ = _ := by field_simp
  have h6 : K * x ≤ c₃ * p ^ 2 * v₀ / (2 * E * e) * d ^ 23 / (k + M) := (le_div_iff₀ hkM).2 h5
  rw [h1]
  calc K * (y * x) = K * x * y := by ring
    _ ≤ c₃ * p ^ 2 * v₀ / (2 * E * e) * d ^ 23 / (k + M) * y :=
        mul_le_mul_of_nonneg_right h6 hy0.le
    _ = c₃ * (d ^ 4 * p) ^ 2 / (k + M) * (y * e⁻¹) * (d ^ 4) ^ 2 * d ^ 7 / E * (v₀ / 2) := by
        field_simp
    _ ≤ _ := by gcongr

end BlackScholesAmericanPutSharpCalendar
