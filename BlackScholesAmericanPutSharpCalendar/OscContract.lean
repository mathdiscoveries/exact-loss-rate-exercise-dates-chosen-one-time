/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.OscTest

/-!
# The test function loses an eighth of the variance

For `0 < θ ≤ 1` and small `y > 0` and `v ≥ 0`, one transition over a gap `v y²` keeps at least the fraction
`1 - (1/8 + 3 θ² / 2) v` of the oscillating test function at `y`. This gives the lower bound for every schedule.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- The scalar estimate behind `osc_contract`. -/
lemma osc_scalar {θ Θ m v τ Q ξ₀ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hv : 0 ≤ v) (hvξ : v ≤ ξ₀)
    (hξ₀ : ξ₀ ≤ 1) (hτ' : τ ≤ θ ^ 2 / 64) (hm : |m| ≤ τ * v) (hQ : 0 ≤ Q)
    (hQξ : Q * (7 + mom4) * ξ₀ ≤ θ ^ 2 / 16) :
    (1 - (1 / 8 + θ ^ 2 / 2) * v) * (Real.cos Θ + 1 / 2) ≤
      oscPoly θ (1 / 2) Θ m - θ ^ 2 / 16 * m ^ 2 - Q * m ^ 4 -
        v * (Real.cos Θ * (1 / 8 + θ ^ 2 / 2) + 1 / 2 / 8 + θ ^ 2 / 16 + 6 * Q * m ^ 2) -
          Q * v ^ 2 * mom4 := by
  have hv1 : v ≤ 1 := hvξ.trans hξ₀
  have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
  have hθ0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hτ1 : τ ≤ 1 := by linarith
  have hm0 := abs_nonneg m
  have hmv : |m| ≤ v := hm.trans (mul_le_of_le_one_left hv hτ1)
  have hm2 : m ^ 2 ≤ τ * v := by
    rw [← sq_abs]; nlinarith
  have hm2' : m ^ 2 ≤ v ^ 2 := by rw [← sq_abs m]; gcongr
  have hm2'' : m ^ 2 ≤ 1 := by nlinarith
  have c1 := Real.cos_le_one Θ
  have c1' := Real.neg_one_le_cos Θ
  have c2 := abs_le.1 (Real.abs_sin_le_one Θ)
  -- the linear terms
  have h1 : -(2 * (τ * v)) ≤ Real.cos Θ * (m / 2) - θ * m * Real.sin Θ + 1 / 2 * (m / 2) := by
    have e1 : |Real.cos Θ * (m / 2) - θ * m * Real.sin Θ + 1 / 2 * (m / 2)| ≤ 2 * |m| := by
      have : Real.cos Θ * (m / 2) - θ * m * Real.sin Θ + 1 / 2 * (m / 2) =
          (Real.cos Θ / 2 - θ * Real.sin Θ + 1 / 4) * m := by ring
      rw [this, abs_mul]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hm0 <;> nlinarith
    linarith [(abs_le.1 e1).1]
  -- the quadratic terms in `m`
  have h2 : Real.cos Θ * ((1 / 8 + θ ^ 2 / 2) * m ^ 2) + 1 / 2 * (m ^ 2 / 8) +
      θ ^ 2 / 16 * m ^ 2 ≤ τ * v := by
    have e1 : Real.cos Θ * ((1 / 8 + θ ^ 2 / 2) * m ^ 2) ≤ (1 / 8 + θ ^ 2 / 2) * m ^ 2 :=
      mul_le_of_le_one_left (by positivity) c1
    have e2 : θ ^ 2 * m ^ 2 ≤ m ^ 2 := mul_le_of_le_one_left (sq_nonneg m) hθ2
    linarith
  -- the terms with `Q`
  have h3 : Q * m ^ 4 + v * (6 * Q * m ^ 2) + Q * v ^ 2 * mom4 ≤ θ ^ 2 / 16 * v := by
    have e1 : m ^ 4 ≤ v ^ 2 := by
      calc m ^ 4 = m ^ 2 * m ^ 2 := by ring
        _ ≤ v ^ 2 * 1 := mul_le_mul hm2' hm2'' (sq_nonneg _) (sq_nonneg _)
        _ = _ := mul_one _
    have e2 : v * m ^ 2 ≤ v ^ 2 := by
      calc v * m ^ 2 ≤ 1 * v ^ 2 := mul_le_mul hv1 hm2' (sq_nonneg _) zero_le_one
        _ = _ := one_mul _
    have e3 := mul_le_mul_of_nonneg_left e1 hQ
    have e4 := mul_le_mul_of_nonneg_left e2 hQ
    have e5 : Q * (7 + mom4) * v * v ≤ θ ^ 2 / 16 * v := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hQξ) hv
      have := mom4_nonneg
      gcongr
    calc _ ≤ Q * v ^ 2 + 6 * (Q * v ^ 2) + Q * v ^ 2 * mom4 := by linarith
      _ = Q * (7 + mom4) * v * v := by ring
      _ ≤ _ := e5
  have h4 : τ * v ≤ θ ^ 2 / 64 * v := mul_le_mul_of_nonneg_right hτ' hv
  have h5 : 0 ≤ θ ^ 2 * v := by positivity
  have h6 : oscPoly θ (1 / 2) Θ m = (Real.cos Θ + 1 / 2) +
      (Real.cos Θ * (m / 2) - θ * m * Real.sin Θ + 1 / 2 * (m / 2)) -
      (Real.cos Θ * ((1 / 8 + θ ^ 2 / 2) * m ^ 2) + 1 / 2 * (m ^ 2 / 8)) := by
    unfold oscPoly; ring
  rw [h6]
  have h7 : (1 - (1 / 8 + θ ^ 2 / 2) * v) * (Real.cos Θ + 1 / 2) = (Real.cos Θ + 1 / 2) -
      v * (Real.cos Θ * (1 / 8 + θ ^ 2 / 2)) - v / 16 - θ ^ 2 * v / 4 := by ring
  rw [h7]
  linarith

/-- **The test function loses at most the fraction `(1/8 + 3 θ² / 2) v` over a gap `v y²`.** -/
lemma osc_contract (μ : ℝ) {r θ : ℝ} (hr : 0 ≤ r) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ ξ₀ y₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 ∧ 0 < y₀ ∧ y₀ ≤ 1 ∧ ∀ a y v : ℝ, 0 < a → 0 < y → y ≤ y₀ →
      0 ≤ v → v ≤ ξ₀ →
        (1 - (1 / 8 + 3 * θ ^ 2 / 2) * v) * osc θ a y ≤ evo μ r (v * y ^ 2) (osc θ a) y := by
  obtain ⟨Q, hQ, hmin⟩ := osc_minorant hθ hθ1 (by positivity : 0 < θ ^ 2 / 16)
  set ξ₀ := θ ^ 2 / 16 / (Q * (7 + mom4) + 1) with hξ₀
  have hM := mom4_nonneg
  have hden : 0 < Q * (7 + mom4) + 1 := by positivity
  have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
  have hξ1 : ξ₀ ≤ 1 := by
    rw [hξ₀, div_le_one hden]
    have : 0 ≤ Q * (7 + mom4) := by positivity
    linarith
  have hQξ : Q * (7 + mom4) * ξ₀ ≤ θ ^ 2 / 16 := by
    rw [hξ₀, ← mul_div_assoc, div_le_iff₀ hden]
    have : 0 ≤ θ ^ 2 / 16 := by positivity
    nlinarith
  set y₀ := θ ^ 2 / 64 / (|μ| + r + 1) with hy₀
  have hden2 : 0 < |μ| + r + 1 := by positivity
  have hy0 : 0 < y₀ := by positivity
  have hyle : y₀ * (|μ| + r + 1) = θ ^ 2 / 64 := by rw [hy₀]; field_simp
  have hy₀θ : y₀ ≤ θ ^ 2 / 64 := by
    nlinarith [mul_nonneg hy0.le (abs_nonneg μ), mul_nonneg hy0.le hr]
  refine ⟨ξ₀, y₀, by positivity, hξ1, hy0, by linarith, fun a y v ha hy hyy hv hvξ => ?_⟩
  rcases (osc_nonneg θ a y).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact evo_nonneg fun z => osc_nonneg _ _ _
  obtain ⟨-, hπ, hcos, -, -⟩ := osc_support hθ ha hpos
  set Θ := θ * Real.log (y / a) with hΘ
  have hh : 0 ≤ v * y ^ 2 := by positivity
  have hosc : osc θ a y = √y * (Real.cos Θ + 1 / 2) := by
    unfold osc
    rw [ite_eq_left ⟨hy, hπ⟩, max_eq_left (by linarith)]
  -- the Gaussian integral
  set m := μ * y * v with hm
  have hmle : |m| ≤ |μ| * y * v := by rw [hm, abs_mul, abs_mul, abs_of_pos hy, abs_of_nonneg hv]
  have hs : √(v * y ^ 2) = √v * y := by rw [Real.sqrt_mul hv, Real.sqrt_sq hy.le]
  have harg : ∀ z, y + μ * (v * y ^ 2) + √(v * y ^ 2) * z = y * (1 + (m + √v * z)) := by
    intro z; rw [hs, hm]; ring
  have hI : √y * ((1 - (1 / 8 + θ ^ 2 / 2) * v) * (Real.cos Θ + 1 / 2)) ≤
      ∫ z, osc θ a (y + μ * (v * y ^ 2) + √(v * y ^ 2) * z) ∂gaussianReal 0 1 := by
    have h1 : ∫ z, √y * (oscPoly θ (1 / 2) Θ (m + √v * z) - θ ^ 2 / 16 * (m + √v * z) ^ 2 -
        Q * (m + √v * z) ^ 4) ∂gaussianReal 0 1 ≤
        ∫ z, osc θ a (y + μ * (v * y ^ 2) + √(v * y ^ 2) * z) ∂gaussianReal 0 1 := by
      refine integral_mono ?_ ((adm_osc θ a).integrable_affine _ _) fun z => ?_
      · have hA : Adm fun e : ℝ => oscPoly θ (1 / 2) Θ e - θ ^ 2 / 16 * e ^ 2 - Q * e ^ 4 := by
          have hp : Adm fun e : ℝ => (Real.cos Θ + 1 / 2) +
              (Real.cos Θ / 2 - θ * Real.sin Θ + 1 / 4) * e -
              (Real.cos Θ * (1 / 8 + θ ^ 2 / 2) + 1 / 16) * e ^ 2 :=
            ((Adm.const _).add (Adm.id.const_mul _)).sub ((Adm.id.pow 2).const_mul _)
          have he : (fun e : ℝ => oscPoly θ (1 / 2) Θ e) = fun e : ℝ => (Real.cos Θ + 1 / 2) +
              (Real.cos Θ / 2 - θ * Real.sin Θ + 1 / 4) * e -
              (Real.cos Θ * (1 / 8 + θ ^ 2 / 2) + 1 / 16) * e ^ 2 := by
            funext e; unfold oscPoly; ring
          rw [← he] at hp
          exact (hp.sub ((Adm.id.pow 2).const_mul _)).sub ((Adm.id.pow 4).const_mul _)
        exact (hA.integrable_affine _ _).const_mul _
      · simp only; rw [harg z]; exact hmin a y _ ha hpos
    refine le_trans ?_ h1
    have hv4 : √v ^ 4 = v ^ 2 := by
      have : √v ^ 4 = (√v ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt hv]
    rw [integral_const_mul, integral_oscPoly, Real.sq_sqrt hv, hv4]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine osc_scalar (τ := |μ| * y) hθ hθ1 hv hvξ hξ1 ?_ hmle hQ hQξ
    have := mul_le_mul_of_nonneg_left hyy (abs_nonneg μ)
    nlinarith [mul_nonneg hy0.le hr]
  -- the discount factor
  unfold evo
  have hdis : 1 - θ ^ 2 * v ≤ Real.exp (-(r * (v * y ^ 2))) := by
    have e1 := Real.add_one_le_exp (-(r * (v * y ^ 2)))
    have e2 : r * y ^ 2 ≤ θ ^ 2 := by
      have f1 : r * y ≤ r * y₀ := by gcongr
      have f2 : r * y₀ ≤ θ ^ 2 := by nlinarith [mul_nonneg hy0.le (abs_nonneg μ)]
      have f3 : y ≤ 1 := by linarith
      have f4 : 0 ≤ r * y := by positivity
      nlinarith
    have e3 := mul_le_mul_of_nonneg_right e2 hv
    linarith
  have hv1 : v ≤ 1 := hvξ.trans hξ1
  have hfac : 0 ≤ 1 - (1 / 8 + θ ^ 2 / 2) * v := by nlinarith [sq_nonneg θ]
  have hcos0 : 0 ≤ Real.cos Θ + 1 / 2 := by linarith
  have hX : 0 ≤ √y * ((1 - (1 / 8 + θ ^ 2 / 2) * v) * (Real.cos Θ + 1 / 2)) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hdis hX)
  rw [hosc]
  have h9 : 0 ≤ √y * (Real.cos Θ + 1 / 2) := by positivity
  have h10 : 1 - (1 / 8 + 3 * θ ^ 2 / 2) * v ≤
      (1 - θ ^ 2 * v) * (1 - (1 / 8 + θ ^ 2 / 2) * v) := by
    have : 0 ≤ θ ^ 2 * v * ((1 / 8 + θ ^ 2 / 2) * v) := by positivity
    linarith
  calc _ ≤ (1 - θ ^ 2 * v) * (1 - (1 / 8 + θ ^ 2 / 2) * v) * (√y * (Real.cos Θ + 1 / 2)) :=
        mul_le_mul_of_nonneg_right h10 h9
    _ = _ := by ring

end BlackScholesAmericanPutSharpCalendar
