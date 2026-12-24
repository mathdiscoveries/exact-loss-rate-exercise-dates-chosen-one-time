/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Boundary
public import BlackScholesAmericanPutSharpCalendar.RootMoment

/-!
# One step of the explicit rule

`rootMaj` is a multiple of the square root of the distance to the boundary, cut off at the value.
This file bounds the cost of a gap of the explicit rule. `rule_step` [RuleConst] adds this cost to the
transition estimate of `UpperContract` and gets a bound of the same form with a new constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- The bound `min (v, C e^{β₀ t} √y^+)` for the loss still to come, where `y` is the distance to the
boundary. -/
def rootMaj (r σ K β₀ C t x : ℝ) : ℝ :=
  min (val r σ K t x) (C * Real.exp (β₀ * t) * √(max (x - bd r σ K t) 0))

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

lemma rootMaj_nonneg (hr : 0 ≤ r) (hK : 0 ≤ K) {C : ℝ} (hC : 0 ≤ C) (β₀ t x : ℝ) :
    0 ≤ rootMaj r σ K β₀ C t x := le_min (val_nonneg hr hK t x) (by positivity)

lemma rootMaj_le_val (β₀ C t x : ℝ) : rootMaj r σ K β₀ C t x ≤ val r σ K t x := min_le_left _ _

lemma continuous_rootMaj (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (β₀ C : ℝ) :
    Continuous fun p : ℝ × ℝ => rootMaj r σ K β₀ C p.1 p.2 := by
  have h1 := continuous_val hr.le hσ hK.le
  have h2 := continuous_bd hr hσ hK
  unfold rootMaj
  fun_prop

lemma abs_rootMaj_le (hr : 0 ≤ r) (hK : 0 ≤ K) {C : ℝ} (hC : 0 ≤ C) (β₀ t x : ℝ) :
    |rootMaj r σ K β₀ C t x| ≤ K := by
  rw [abs_of_nonneg (rootMaj_nonneg hr hK hC _ _ _)]
  exact (min_le_left _ _).trans (val_le_strike hr hK t x)

lemma adm_rootMaj (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {C : ℝ} (hC : 0 ≤ C) (β₀ t : ℝ) :
    Adm (rootMaj r σ K β₀ C t) :=
  .of_bound ((continuous_rootMaj hr hσ hK β₀ C).comp
    (by fun_prop : Continuous fun x : ℝ => (t, x))).measurable (abs_rootMaj_le hr.le hK.le hC β₀ t)

lemma rootMaj_of_le (hr : 0 ≤ r) (hK : 0 ≤ K) (β₀ C : ℝ) {t x : ℝ} (hx : x ≤ bd r σ K t) :
    rootMaj r σ K β₀ C t x = 0 := by
  unfold rootMaj
  rw [max_eq_right (sub_nonpos.2 hx)]; simp [val_nonneg hr hK]

lemma rootMaj_zero (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {C : ℝ} (hC : 0 ≤ C) (β₀ x : ℝ) :
    rootMaj r σ K β₀ C 0 x = 0 := by
  rcases le_or_gt x (bd r σ K 0) with hx | hx
  · exact rootMaj_of_le hr.le hK.le β₀ C hx
  · refine le_antisymm ((min_le_left _ _).trans ?_) (rootMaj_nonneg hr.le hK.le hC _ _ _)
    rw [bd_of_nonpos hr hσ hK le_rfl, div_lt_iff₀ hσ, mul_comm] at hx
    have := (Real.log_lt_iff_lt_exp hK).1 hx
    rw [val_zero hK.le]
    exact (max_eq_right (by linarith)).le

/-- The loss from stopping at the last adjustable date. -/
lemma val_sub_pay_le (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {C β₀ t : ℝ} (hβ : 0 ≤ β₀)
    (ht : 0 ≤ t) (hC : K * (σ + σ * Real.exp σ + 1) ≤ C) (x : ℝ) :
    val r σ K t x - pay σ K x ≤ rootMaj r σ K β₀ C t x := by
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  refine le_min (by linarith [pay_nonneg (σ := σ) (K := K) x]) ?_
  rcases le_or_gt x (bd r σ K t) with hx | hx
  · have h1 := (exc_eq_zero_iff hr hσ hK t x).2 hx
    have h2 := le_pay (σ := σ) (K := K) x
    unfold exc at h1
    refine le_trans (by linarith) (by positivity : (0 : ℝ) ≤ _)
  · set y := x - bd r σ K t with hy
    have hy0 : 0 < y := sub_pos.2 hx
    rw [max_eq_left hy0.le]
    have hexp : 1 ≤ Real.exp (β₀ * t) := Real.one_le_exp (by positivity)
    have hCe : C ≤ C * Real.exp (β₀ * t) := le_mul_of_one_le_right hC0 hexp
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hCe (Real.sqrt_nonneg y))
    rcases le_or_gt y 1 with h1 | h1
    · -- near the boundary the excess is Lipschitz
      have hs : y ≤ √y := Real.le_sqrt_of_sq_le (by nlinarith)
      have h2 : exc r σ K t x ≤ K * (σ + σ * Real.exp σ) * y := by
        have e1 := (abs_le.1 (lip_val hr.le hσ.le hK.le t x (bd r σ K t))).2
        rw [← hy, abs_of_pos hy0] at e1
        have e2 := exc_bd hr hσ hK t
        have e3 : Real.exp (σ * bd r σ K t) ≤ K := by
          have := bd_le hr hσ hK t
          rw [le_div_iff₀ hσ, mul_comm] at this
          exact (Real.le_log_iff_exp_le hK).1 this
        have e4 : Real.exp (σ * x) - Real.exp (σ * bd r σ K t) ≤ K * (σ * Real.exp σ) * y := by
          have f1 : Real.exp (σ * x) = Real.exp (σ * bd r σ K t) * Real.exp (σ * y) := by
            rw [← Real.exp_add, hy]; ring_nf
          have f2 : Real.exp (σ * y) - 1 ≤ σ * y * Real.exp σ := by
            have g1 := Real.add_one_le_exp (-(σ * y))
            have g2 : Real.exp (σ * y) * Real.exp (-(σ * y)) = 1 := by
              rw [← Real.exp_add]; simp
            have g3 := mul_le_mul_of_nonneg_left g1 (Real.exp_pos (σ * y)).le
            have g4 : Real.exp (σ * y) ≤ Real.exp σ := Real.exp_le_exp.2 (by nlinarith)
            have g5 : 0 ≤ σ * y := by positivity
            nlinarith
          have f3 : 0 ≤ σ * y * Real.exp σ := by positivity
          rw [f1]
          calc _ = Real.exp (σ * bd r σ K t) * (Real.exp (σ * y) - 1) := by ring
            _ ≤ Real.exp (σ * bd r σ K t) * (σ * y * Real.exp σ) :=
                mul_le_mul_of_nonneg_left f2 (Real.exp_pos _).le
            _ ≤ K * (σ * y * Real.exp σ) := mul_le_mul_of_nonneg_right e3 f3
            _ = _ := by ring
        unfold exc at e2 ⊢
        linarith
      have h3 := le_pay (σ := σ) (K := K) x
      have h4 : exc r σ K t x = val r σ K t x - (K - Real.exp (σ * x)) := rfl
      calc _ ≤ K * (σ + σ * Real.exp σ) * y := by linarith
        _ ≤ C * y := mul_le_mul_of_nonneg_right (by linarith) hy0.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hs hC0
    · have hs : 1 ≤ √y := by rw [Real.one_le_sqrt]; exact h1.le
      have h2 := val_le_strike (σ := σ) hr.le hK.le t x
      have h3 := pay_nonneg (σ := σ) (K := K) x
      have h4 : K ≤ C := le_trans (by nlinarith [show 0 ≤ K * (σ + σ * Real.exp σ) by positivity]) hC
      calc _ ≤ K := by linarith
        _ ≤ C := h4
        _ ≤ _ := le_mul_of_one_le_right hC0 hs

/-- The cost of the gap chosen by the rule. The number `κ` is a small slack. -/
lemma rule_cost_le_slack (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T ζ κ ξ t h x : ℝ} (hζ : 0 < ζ)
    (hκ : 0 < κ) (hκ' : 2 * ζ + κ ≤ 1) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hω : |drift r σ| * √T * √ξ ≤ ζ) (htT : t ≤ T)
    (hh : 0 ≤ h) (hht : h ≤ t) (hx : bd r σ K t < x) (hhξ : h ≤ ξ * (x - bd r σ K t) ^ 2)
    (hbd : bd r σ K (t - h) - bd r σ K t ≤ ζ * (x - bd r σ K t)) :
    cost r σ K t h x ≤
      K * r * (T + 1) * Real.exp (-((1 - 2 * ζ - κ) ^ 2 / (2 * ξ))) * √(x - bd r σ K t) := by
  set y := x - bd r σ K t with hy
  have hy0 : 0 < y := sub_pos.2 hx
  have hT0 : 0 ≤ T := hh.trans (hht.trans htT)
  rcases hh.eq_or_lt with rfl | hh
  · have : cost r σ K t 0 x = 0 := by simp [cost]
    rw [this]; positivity
  have h1 : |drift r σ| * h ≤ ζ * y := by
    have e1 : √h ≤ √T := Real.sqrt_le_sqrt (hht.trans htT)
    have e2 : √h ≤ √ξ * y := by
      rw [← Real.sqrt_sq hy0.le, ← Real.sqrt_mul hξ.le]; exact Real.sqrt_le_sqrt hhξ
    calc |drift r σ| * h = |drift r σ| * (√h * √h) := by rw [Real.mul_self_sqrt hh.le]
      _ ≤ |drift r σ| * (√T * (√ξ * y)) := by gcongr
      _ = |drift r σ| * √T * √ξ * y := by ring
      _ ≤ _ := by gcongr
  have hκy : 0 < κ * y := by positivity
  have hm : 0 ≤ (1 - 2 * ζ - κ) * y := mul_nonneg (by linarith) hy0.le
  refine (cost_le_hitP (a := bd r σ K (t - h) + κ * y / 2) (b := bd r σ K (t - h) + κ * y)
    (q := Real.exp (-(((1 - 2 * ζ - κ) * y) ^ 2 / (2 * h)))) hr.le hσ hK.le hh hht (by linarith)
    ((exc_pos_iff hr hσ hK _ _).2 (by linarith))
    fun u hu huh => hitP_le hu huh.le hh hm (by linarith)).trans ?_
  have h2 : Real.exp (-(((1 - 2 * ζ - κ) * y) ^ 2 / (2 * h))) ≤
      Real.exp (-((1 - 2 * ζ - κ) ^ 2 / (2 * ξ))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hhξ (sq_nonneg (1 - 2 * ζ - κ))
    nlinarith
  have h3 : h ≤ (T + 1) * √y := by
    rcases le_or_gt y 1 with hy1 | hy1
    · have e1 : y ≤ √y := Real.le_sqrt_of_sq_le (by nlinarith)
      have e2 : h ≤ y := by nlinarith
      nlinarith [Real.sqrt_nonneg y]
    · have e1 : 1 ≤ √y := by rw [Real.one_le_sqrt]; exact hy1.le
      nlinarith
  calc _ ≤ K * r * ((T + 1) * √y) * Real.exp (-((1 - 2 * ζ - κ) ^ 2 / (2 * ξ))) := by gcongr
    _ = _ := by ring

/-- The cost of a gap allowed by the rule. -/
lemma rule_cost_le (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T ζ ξ t h x : ℝ} (hζ : 0 < ζ)
    (hζ' : ζ ≤ 1 / 8) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hω : |drift r σ| * √T * √ξ ≤ ζ) (htT : t ≤ T)
    (hh : 0 ≤ h) (hht : h ≤ t) (hx : bd r σ K t < x) (hhξ : h ≤ ξ * (x - bd r σ K t) ^ 2)
    (hbd : bd r σ K (t - h) - bd r σ K t ≤ ζ * (x - bd r σ K t)) :
    cost r σ K t h x ≤
      K * r * (T + 1) * Real.exp (-((1 - 3 * ζ) ^ 2 / (2 * ξ))) * √(x - bd r σ K t) := by
  have h := rule_cost_le_slack hr hσ hK hζ hζ (by linarith) hξ hξ1 hω htT hh hht hx hhξ hbd
  rwa [show 1 - 2 * ζ - ζ = 1 - 3 * ζ by ring] at h

end BlackScholesAmericanPutSharpCalendar
