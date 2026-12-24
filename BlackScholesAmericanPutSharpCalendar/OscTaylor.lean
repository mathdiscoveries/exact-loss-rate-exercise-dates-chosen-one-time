/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import BlackScholesAmericanPutSharpCalendar.Kernel

/-!
# The local expansion of an oscillating square root

Let `y, a > 0`, `0 ≤ c ≤ 1` and `Θ = θ log (y / a)`. Under `y ↦ y (1 + e)` the function
`√y (cos (θ log (y / a)) + c)` becomes `√y` times `√(1 + e) (cos (Θ + θ log (1 + e)) + c)`. For small `e` the
last factor is a quadratic polynomial in `e` up to a cubic error. Its quadratic coefficient is
`-(1/8 + θ² / 2) cos Θ - c / 8`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- Expansion of `(1 + e) ^ s = exp (s log (1 + e))` to second order. -/
lemma exp_mul_log_taylor (s : ℂ) {e : ℝ} (he : |e| ≤ 1 / 2) (hs : 2 * ‖s‖ * |e| ≤ 1) :
    ‖Complex.exp (s * (Real.log (1 + e) : ℝ)) - (1 + s * e + s * (s - 1) / 2 * e ^ 2)‖ ≤
      (8 * ‖s‖ ^ 3 + 2 * ‖s‖ + 3 * ‖s‖ ^ 2) * |e| ^ 3 := by
  set L := Real.log (1 + e) with hL
  have hs0 := norm_nonneg s
  have he0 := abs_nonneg e
  have h1 : |L - e + e ^ 2 / 2| ≤ 2 * |e| ^ 3 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -e) (by rw [abs_neg]; linarith) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, abs_neg, sub_neg_eq_add, ← hL] at h
    have e1 : |e| ^ (2 + 1) / (1 - |e|) ≤ 2 * |e| ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_nonneg (by positivity : 0 ≤ |e| ^ 3) (sub_nonneg.2 he)
      norm_num
      linarith
    refine le_trans (le_of_eq ?_) (h.trans e1)
    congr 1; push_cast; ring
  have h2 : |L - e| ≤ 3 / 2 * |e| ^ 2 := by
    have e1 : L - e = (L - e + e ^ 2 / 2) - e ^ 2 / 2 := by ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ e ^ 2 / 2)]
    have e2 : e ^ 2 = |e| ^ 2 := (sq_abs e).symm
    have : |e| ^ 3 ≤ |e| ^ 2 / 2 := by nlinarith [sq_nonneg |e|]
    linarith
  have h3 : |L| ≤ 2 * |e| := by
    have e1 : L = (L - e) + e := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have h4 : |L ^ 2 - e ^ 2| ≤ 6 * |e| ^ 3 := by
    have e1 : L ^ 2 - e ^ 2 = (L - e) * (L + e) := by ring
    rw [e1, abs_mul]
    have e2 : |L + e| ≤ 3 * |e| := (abs_add_le _ _).trans (by linarith)
    calc |L - e| * |L + e| ≤ (3 / 2 * |e| ^ 2) * (3 * |e|) := by gcongr
      _ ≤ _ := by nlinarith [pow_nonneg he0 3]
  have hw : ‖s * (L : ℂ)‖ ≤ 2 * ‖s‖ * |e| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; nlinarith
  have h5 : ‖Complex.exp (s * L) - (1 + s * L + (s * L) ^ 2 / 2)‖ ≤ 8 * ‖s‖ ^ 3 * |e| ^ 3 := by
    have h := Complex.exp_bound (hw.trans hs) (n := 3) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [pow_zero, Nat.factorial, pow_one] at h
    norm_num at h
    refine h.trans ?_
    have e1 : (‖s‖ * |L|) ^ 3 ≤ (2 * ‖s‖ * |e|) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have e2 : (2 * ‖s‖ * |e|) ^ 3 = 8 * ‖s‖ ^ 3 * |e| ^ 3 := by ring
    have e3 : 0 ≤ (‖s‖ * |L|) ^ 3 := by positivity
    linarith
  have h6 : Complex.exp (s * L) - (1 + s * e + s * (s - 1) / 2 * e ^ 2) =
      (Complex.exp (s * L) - (1 + s * L + (s * L) ^ 2 / 2)) +
        s * ((L - e + e ^ 2 / 2 : ℝ) : ℂ) + s ^ 2 / 2 * ((L ^ 2 - e ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h6]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_div, norm_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_ofNat]
  have h7 : ‖s‖ * |L - e + e ^ 2 / 2| ≤ ‖s‖ * (2 * |e| ^ 3) := by gcongr
  have h8 : ‖s‖ ^ 2 / 2 * |L ^ 2 - e ^ 2| ≤ ‖s‖ ^ 2 / 2 * (6 * |e| ^ 3) := by gcongr
  linarith

/-- The quadratic polynomial of the expansion. -/
def oscPoly (θ c Θ e : ℝ) : ℝ :=
  Real.cos Θ * (1 + e / 2 - (1 / 8 + θ ^ 2 / 2) * e ^ 2) - θ * e * Real.sin Θ +
    c * (1 + e / 2 - e ^ 2 / 8)

/-- The expansion of `√(1 + e) (cos (Θ + θ log (1 + e)) + c)`. -/
lemma osc_taylor (θ : ℝ) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : ∃ C e₁ : ℝ, 0 ≤ C ∧ 0 < e₁ ∧
    e₁ ≤ 1 / 2 ∧ ∀ Θ e : ℝ, |e| ≤ e₁ → |√(1 + e) * (Real.cos (Θ + θ * Real.log (1 + e)) + c) -
      oscPoly θ c Θ e| ≤ C * |e| ^ 3 := by
  set s : ℂ := 1 / 2 + θ * Complex.I with hs
  set D : ℂ → ℝ := fun s => 8 * ‖s‖ ^ 3 + 2 * ‖s‖ + 3 * ‖s‖ ^ 2 with hD
  have hD0 : ∀ s, 0 ≤ D s := fun s => by positivity
  set m := 2 * ‖s‖ + 2 * ‖(1 / 2 : ℂ)‖ + 2 with hm
  have hm0 : 0 < m := by positivity
  refine ⟨D s + D (1 / 2), 1 / m, add_nonneg (hD0 _) (hD0 _), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hm0 two_pos]; linarith [norm_nonneg s, norm_nonneg (1 / 2 : ℂ)]
  intro Θ e he
  have hem : m * |e| ≤ 1 := by rw [le_div_iff₀ hm0] at he; linarith
  have he0 := abs_nonneg e
  have he2 : |e| ≤ 1 / 2 := by nlinarith [norm_nonneg s, norm_nonneg (1 / 2 : ℂ)]
  have he1 : 0 < 1 + e := by linarith [(abs_le.1 he2).1]
  have h1 := exp_mul_log_taylor s he2 (by nlinarith [norm_nonneg (1 / 2 : ℂ)])
  have h2 := exp_mul_log_taylor (1 / 2) he2 (by nlinarith [norm_nonneg s])
  set L := Real.log (1 + e) with hL
  have hsqrt : √(1 + e) = Real.exp (L / 2) := by
    rw [hL, ← Real.log_sqrt he1.le, Real.exp_log (Real.sqrt_pos.2 he1)]
  -- the oscillating part is a real part
  have h3 : √(1 + e) * Real.cos (Θ + θ * L) =
      (Complex.exp (Θ * Complex.I) * Complex.exp (s * L)).re := by
    have e1 : (Θ * Complex.I + s * L : ℂ).re = L / 2 := by rw [hs]; simp; ring
    have e2 : (Θ * Complex.I + s * L : ℂ).im = Θ + θ * L := by rw [hs]; simp
    rw [← Complex.exp_add, Complex.exp_re, hsqrt, e1, e2]
  have h4 : Real.cos Θ * (1 + e / 2 - (1 / 8 + θ ^ 2 / 2) * e ^ 2) - θ * e * Real.sin Θ =
      (Complex.exp (Θ * Complex.I) * (1 + s * e + s * (s - 1) / 2 * e ^ 2)).re := by
    have e1 : s * (s - 1) / 2 = ((-(1 / 8 + θ ^ 2 / 2) : ℝ) : ℂ) := by
      rw [hs]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have e2 : 1 + s * e + s * (s - 1) / 2 * e ^ 2 =
        ((1 + e / 2 - (1 / 8 + θ ^ 2 / 2) * e ^ 2 : ℝ) : ℂ) + ((θ * e : ℝ) : ℂ) * Complex.I := by
      rw [e1, hs]; push_cast; ring
    have e3 : ∀ A B C D : ℝ, (((A : ℂ) + (B : ℂ) * Complex.I) *
        ((C : ℂ) + (D : ℂ) * Complex.I)).re = A * C - B * D := by intros; simp
    rw [e2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, e3]
    ring
  have h5 : |√(1 + e) * Real.cos (Θ + θ * L) - (Real.cos Θ *
      (1 + e / 2 - (1 / 8 + θ ^ 2 / 2) * e ^ 2) - θ * e * Real.sin Θ)| ≤ D s * |e| ^ 3 := by
    rw [h3, h4, ← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h1
  have h6 : |√(1 + e) - (1 + e / 2 - e ^ 2 / 8)| ≤ D (1 / 2) * |e| ^ 3 := by
    have e1 : ((√(1 + e) - (1 + e / 2 - e ^ 2 / 8) : ℝ) : ℂ) = Complex.exp (1 / 2 * L) -
        (1 + 1 / 2 * e + 1 / 2 * (1 / 2 - 1) / 2 * e ^ 2) := by
      rw [hsqrt]; push_cast; ring_nf
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e1]; exact h2
  have h7 : √(1 + e) * (Real.cos (Θ + θ * L) + c) - oscPoly θ c Θ e =
      (√(1 + e) * Real.cos (Θ + θ * L) - (Real.cos Θ *
        (1 + e / 2 - (1 / 8 + θ ^ 2 / 2) * e ^ 2) - θ * e * Real.sin Θ)) +
      c * (√(1 + e) - (1 + e / 2 - e ^ 2 / 8)) := by unfold oscPoly; ring
  rw [h7, add_mul (D s)]
  refine (abs_add_le _ _).trans (add_le_add h5 ?_)
  rw [abs_mul, abs_of_nonneg hc]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans h6

end BlackScholesAmericanPutSharpCalendar
