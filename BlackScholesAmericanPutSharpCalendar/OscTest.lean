/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import BlackScholesAmericanPutSharpCalendar.OscTaylor
public import BlackScholesAmericanPutSharpCalendar.Gauss

/-!
# The oscillating test function

`osc θ a y = √y (cos (θ log (y / a)) + 1/2)^+` on one period, and `0` elsewhere. It has a
quartic minorant around each point of its support.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- The oscillating test function of scale `a`. -/
def osc (θ a y : ℝ) : ℝ :=
  if 0 < y ∧ |θ * Real.log (y / a)| ≤ Real.pi then
    √y * max (Real.cos (θ * Real.log (y / a)) + 1 / 2) 0 else 0

lemma osc_nonneg (θ a y : ℝ) : 0 ≤ osc θ a y := by
  unfold osc; split_ifs <;> positivity

lemma osc_self {θ a : ℝ} (ha : 0 < a) : √a ≤ osc θ a a := by
  have : osc θ a a = √a * (1 + 1 / 2) := by
    unfold osc
    rw [div_self ha.ne']
    simp [ha, Real.pi_pos.le]
    norm_num
  rw [this]; linarith [Real.sqrt_nonneg a]

lemma osc_le (θ a y : ℝ) : osc θ a y ≤ 2 * √y := by
  unfold osc
  split_ifs with h
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (max_le ?_ zero_le_two) (Real.sqrt_nonneg _)
    linarith [Real.cos_le_one (θ * Real.log (y / a))]
  · positivity

/-- The test function lives on `[a e^{-π/θ}, a e^{π/θ}]`. -/
lemma osc_support {θ a y : ℝ} (hθ : 0 < θ) (ha : 0 < a) (h : 0 < osc θ a y) :
    0 < y ∧ |θ * Real.log (y / a)| ≤ Real.pi ∧ -1 / 2 < Real.cos (θ * Real.log (y / a)) ∧
      a * Real.exp (-(Real.pi / θ)) ≤ y ∧ y ≤ a * Real.exp (Real.pi / θ) := by
  unfold osc at h
  split_ifs at h with h1
  · obtain ⟨hy, hπ⟩ := h1
    have h2 : 0 < Real.cos (θ * Real.log (y / a)) + 1 / 2 := by
      by_contra hcon
      push Not at hcon
      rw [max_eq_right hcon, mul_zero] at h
      exact lt_irrefl _ h
    have h3 := abs_le.1 hπ
    have hya : 0 < y / a := div_pos hy ha
    refine ⟨hy, hπ, by linarith, ?_, ?_⟩
    · have : -(Real.pi / θ) ≤ Real.log (y / a) := by
        rw [← neg_div, div_le_iff₀ hθ]; linarith
      rw [Real.le_log_iff_exp_le hya, le_div_iff₀ ha] at this
      linarith
    · have : Real.log (y / a) ≤ Real.pi / θ := by rw [le_div_iff₀ hθ]; linarith
      rw [Real.log_le_iff_le_exp hya, div_le_iff₀ ha] at this
      linarith
  · exact absurd h (lt_irrefl _)

lemma measurable_osc (θ a : ℝ) : Measurable (osc θ a) := by
  have h1 : Measurable fun y : ℝ => θ * Real.log (y / a) := by fun_prop
  have h2 : Measurable fun y : ℝ => |θ * Real.log (y / a)| := continuous_abs.measurable.comp h1
  have h3 : Measurable fun y : ℝ =>
      √y * max (Real.cos (θ * Real.log (y / a)) + 1 / 2) 0 :=
    Real.continuous_sqrt.measurable.mul
      (((Real.continuous_cos.measurable.comp h1).add_const _).max measurable_const)
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le h2 measurable_const)) h3 measurable_const

lemma adm_abs' : Adm fun z => |z| := Adm.id.mono continuous_abs.measurable fun x => by simp

lemma adm_sqrt : Adm fun y => √y := by
  refine ((Adm.const 1).add adm_abs').mono Real.continuous_sqrt.measurable fun y => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg y), abs_of_nonneg (by positivity : 0 ≤ 1 + |y|)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [le_abs_self y, abs_nonneg y]

lemma adm_osc (θ a : ℝ) : Adm (osc θ a) :=
  (adm_sqrt.const_mul 2).mono (measurable_osc θ a) fun y => by
    rw [abs_of_nonneg (osc_nonneg _ _ _), abs_of_nonneg (by positivity)]; exact osc_le θ a y

lemma abs_log_one_add_le {e : ℝ} (he : |e| ≤ 1 / 2) : |Real.log (1 + e)| ≤ 2 * |e| := by
  have h1 := abs_le.1 he
  have h2 : 0 < 1 + e := by linarith
  have h3 := Real.log_le_sub_one_of_pos h2
  have h4 := Real.one_sub_inv_le_log_of_pos h2
  have h5 : -(2 * |e|) ≤ 1 - (1 + e)⁻¹ := by
    have : 1 - (1 + e)⁻¹ = e / (1 + e) := by field_simp; ring
    rw [this, le_div_iff₀ h2]
    rcases abs_cases e with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at * <;> nlinarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self e, abs_nonneg e]

/-- A global quartic minorant of the test function around a point of its support. -/
lemma osc_minorant {θ η : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hη : 0 < η) : ∃ Q : ℝ, 0 ≤ Q ∧
    ∀ a y e : ℝ, 0 < a → 0 < osc θ a y →
      √y * (oscPoly θ (1 / 2) (θ * Real.log (y / a)) e - η * e ^ 2 - Q * e ^ 4) ≤
        osc θ a (y * (1 + e)) := by
  obtain ⟨C, e₁, hC, he₁, he₁', htay⟩ := osc_taylor θ (c := 1 / 2) (by norm_num) (by norm_num)
  set Q' := 3 / 2 * (e₁⁻¹) ^ 4 + 2 * (e₁⁻¹) ^ 3 + (e₁⁻¹) ^ 2 with hQ'
  refine ⟨C ^ 2 / (4 * η) + Q', by positivity, fun a y e ha hy => ?_⟩
  obtain ⟨hy0, hπ, hcos, -, -⟩ := osc_support hθ ha hy
  set Θ := θ * Real.log (y / a) with hΘ
  have hQ0 : 0 ≤ Q' := by positivity
  have hQe : 0 ≤ Q' * e ^ 4 := by positivity
  rcases le_or_gt |e| e₁ with he | he
  · have he2 : |e| ≤ 1 / 2 := he.trans he₁'
    have h1e : 0 < 1 + e := by linarith [(abs_le.1 he2).1]
    have hlog := abs_log_one_add_le he2
    have h1 : θ * Real.log (y * (1 + e) / a) = Θ + θ * Real.log (1 + e) := by
      rw [mul_div_right_comm, Real.log_mul (div_pos hy0 ha).ne' h1e.ne', mul_add]
    have h2 : |Θ + θ * Real.log (1 + e)| ≤ Real.pi := by
      -- since `cos Θ > -1/2` there is room of size `π / 3`
      have e1 : |Θ| < 2 * Real.pi / 3 := by
        by_contra hcon
        push Not at hcon
        have e2 : Real.cos |Θ| ≤ Real.cos (2 * Real.pi / 3) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ hcon
        have e3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
          have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
          rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
        rw [Real.cos_abs, e3] at e2
        linarith
      have e4 : |θ * Real.log (1 + e)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hθ]
        nlinarith [abs_nonneg (Real.log (1 + e))]
      refine (abs_add_le _ _).trans ?_
      linarith [Real.pi_gt_three]
    have h3 : osc θ a (y * (1 + e)) =
        √y * (√(1 + e) * max (Real.cos (Θ + θ * Real.log (1 + e)) + 1 / 2) 0) := by
      unfold osc
      rw [h1, ite_eq_left ⟨by positivity, h2⟩, Real.sqrt_mul hy0.le, mul_assoc]
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h4 := (abs_le.1 (htay Θ e he)).1
    have h5 : √(1 + e) * (Real.cos (Θ + θ * Real.log (1 + e)) + 1 / 2) ≤
        √(1 + e) * max (Real.cos (Θ + θ * Real.log (1 + e)) + 1 / 2) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)
    have h6 : C * |e| ^ 3 ≤ η * e ^ 2 + C ^ 2 / (4 * η) * e ^ 4 := by
      have e1 : 0 ≤ |e| ^ 2 * (2 * η - C * |e|) ^ 2 / (4 * η) := by positivity
      have e2 : |e| ^ 2 * (2 * η - C * |e|) ^ 2 / (4 * η) =
          η * |e| ^ 2 - C * |e| ^ 3 + C ^ 2 / (4 * η) * |e| ^ 4 := by field_simp; ring
      have e3 : |e| ^ 4 = e ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      rw [e2, sq_abs, e3] at e1
      linarith
    rw [add_mul]
    linarith
  · refine le_trans ?_ (osc_nonneg _ _ _)
    refine mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) ?_
    have he0 : 0 < |e| := he₁.trans he
    have h1 : 1 ≤ e₁⁻¹ * |e| := by rw [inv_mul_eq_div, one_le_div he₁]; exact he.le
    have h2 : 3 / 2 + 2 * |e| + e ^ 2 ≤ Q' * e ^ 4 := by
      have e4 : e ^ 4 = |e| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      have e2 : e ^ 2 = |e| ^ 2 := (sq_abs e).symm
      have f1 := one_le_pow₀ h1 (n := 4)
      have f2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n := 3)) he0.le
      have f3 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n := 2)) (sq_nonneg |e|)
      rw [e4, e2, hQ']
      nlinarith
    have h3 : oscPoly θ (1 / 2) Θ e ≤ 3 / 2 + 2 * |e| + e ^ 2 := by
      have c1 := Real.cos_le_one Θ
      have c2 : |Real.sin Θ| ≤ 1 := Real.abs_sin_le_one Θ
      have f1 : Real.cos Θ * (1 + e / 2) ≤ 1 + |e| / 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        have : |1 + e / 2| ≤ 1 + |e| / 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_one, abs_div, abs_two]
        nlinarith [Real.abs_cos_le_one Θ, abs_nonneg (1 + e / 2), abs_nonneg (Real.cos Θ)]
      have f2 : -(θ * e * Real.sin Θ) ≤ |e| := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hθ]
        have : θ * |e| ≤ 1 * |e| := by gcongr
        calc θ * |e| * |Real.sin Θ| ≤ 1 * |e| * 1 := by gcongr
          _ = _ := by ring
      have f3 : -(Real.cos Θ * ((1 / 8 + θ ^ 2 / 2) * e ^ 2)) ≤ e ^ 2 := by
        have g1 : 0 ≤ (1 / 8 + θ ^ 2 / 2) * e ^ 2 := by positivity
        have g2 : (1 / 8 + θ ^ 2 / 2) * e ^ 2 ≤ 1 * e ^ 2 := by gcongr; nlinarith
        nlinarith
      have f4 := le_abs_self e
      unfold oscPoly
      nlinarith [sq_nonneg e]
    have h4 : 0 ≤ η * e ^ 2 := by positivity
    have h5 : 0 ≤ C ^ 2 / (4 * η) * e ^ 4 := by positivity
    rw [add_mul]
    linarith

lemma integral_oscPoly (θ c Θ m s η Q : ℝ) :
    ∫ z, (oscPoly θ c Θ (m + s * z) - η * (m + s * z) ^ 2 - Q * (m + s * z) ^ 4)
      ∂gaussianReal 0 1 = oscPoly θ c Θ m - η * m ^ 2 - Q * m ^ 4 -
        s ^ 2 * (Real.cos Θ * (1 / 8 + θ ^ 2 / 2) + c / 8 + η + 6 * Q * m ^ 2) -
          Q * s ^ 4 * mom4 := by
  have h : ∀ z, oscPoly θ c Θ (m + s * z) - η * (m + s * z) ^ 2 - Q * (m + s * z) ^ 4 =
      (oscPoly θ c Θ m - η * m ^ 2 - Q * m ^ 4) +
      (s * (Real.cos Θ * (1 / 2 - 2 * (1 / 8 + θ ^ 2 / 2) * m) - θ * Real.sin Θ +
        c * (1 / 2 - m / 4) - 2 * η * m - 4 * Q * m ^ 3)) * z +
      (-(s ^ 2 * (Real.cos Θ * (1 / 8 + θ ^ 2 / 2) + c / 8 + η + 6 * Q * m ^ 2))) * z ^ 2 +
      (-(4 * Q * m * s ^ 3)) * z ^ 3 + (-(Q * s ^ 4)) * z ^ 4 := by
    intro z; unfold oscPoly; ring
  simp only [h]
  rw [integral_quartic]; ring

end BlackScholesAmericanPutSharpCalendar
