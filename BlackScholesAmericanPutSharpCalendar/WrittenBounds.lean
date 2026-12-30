/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Main

/-!
# Bounds near the boundary, and the count of dates in its explicit form

Let `r, σ, K > 0`. Above the boundary the excess of the American value over the payoff is at most
`K (e^{σ y} - 1)` at the scaled distance `y`. Before the expiry and at prices below `K`, it is at least a
multiple of `min (y², 1)`. The lower bound for the number of dates is also
given with the explicit constant of the killed exponential `exp (z / 2) cos (π z / (2 m))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {r σ K : ℝ}

/-- The value `Dyn` with a fixed number of further dates is nonincreasing in the logarithmic price. -/
lemma antitone_dyn (hσ : 0 < σ) (hK : 0 ≤ K) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Antitone (Dyn r σ K n t) := by
  have hpay : Antitone (pay σ K) := fun x y hxy =>
    max_le_max (sub_le_sub_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hσ.le)) K) le_rfl
  have key : ∀ {f : ℝ → ℝ} (h : ℝ), Adm f → Antitone f → Antitone (evo (drift r σ) r h f) :=
    fun h hf hm _ _ hxy => mul_le_mul_of_nonneg_left (integral_mono (hf.integrable_affine _ _)
      (hf.integrable_affine _ _) fun _ => hm (by gcongr)) (Real.exp_pos _).le
  induction n generalizing t with
  | zero => exact fun x y hxy => max_le_max (hpay hxy) (key t (adm_pay hK) hpay hxy)
  | succ n ih =>
    exact fun x y hxy => dyn_succ_le hK ht ((hpay hxy).trans (pay_le_dyn _ _ _)) fun h hh hht =>
      (key h (adm_dyn hK n (t - h)) (ih (sub_nonneg.2 hht)) hxy).trans (evo_dyn_le hK n hh hht x)

lemma antitone_val (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) (t : ℝ) : Antitone (val r σ K t) := by
  intro x y hxy
  have ht : (0 : ℝ) ≤ max t 0 := le_max_right _ _
  rw [← val_max t x, ← val_max t y]
  exact le_of_tendsto_of_tendsto' (tendsto_dyn_val hr hK ht y) (tendsto_dyn_val hr hK ht x)
    fun n => antitone_dyn hσ hK n ht hxy

section Model

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- The value and the scaled distance in logarithmic coordinates. -/
lemma excess_eq (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {t : ℝ≥0}
    (ht : t ≤ T) {s : ℝ} (hs : 0 < s) :
    logDist P B r σ K T t s = Real.log s / σ - bd r σ K ((T : ℝ) - t) ∧
    american P B r σ K (T - t) s - putPay K s =
      val r σ K ((T : ℝ) - t) (Real.log s / σ) - pay σ K (Real.log s / σ) ∧
    s = Real.exp (σ * (Real.log s / σ)) := by
  have e : s = Real.exp (σ * (Real.log s / σ)) := by
    rw [show σ * (Real.log s / σ) = Real.log s by field_simp, Real.exp_log hs]
  refine ⟨?_, ?_, e⟩
  · have h := logDist_exp (T := T) hB hr hσ hK t (Real.log s / σ)
    rw [← e, bdAt_eq ht] at h; exact h
  · rw [american_eq_val hB hr.le hσ hK hs, putPay_eq_pay hσ hs, NNReal.coe_sub ht]

/-- **The excess is at most linear in the distance.** For `t ≤ T` and a price at the scaled distance
`y > 0` above the boundary, `V(t, s) - g(s) ≤ min (K, K (e^{σ y} - 1))`. -/
theorem excess_le (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {t : ℝ≥0}
    (ht : t ≤ T) {s : ℝ} (hs : 0 < s) (hy : 0 < logDist P B r σ K T t s) :
    american P B r σ K (T - t) s - putPay K s ≤
      min K (K * (Real.exp (σ * logDist P B r σ K T t s) - 1)) := by
  obtain ⟨h1, h2, -⟩ := excess_eq hB hr hσ hK ht hs
  rw [h1] at hy ⊢
  rw [h2]
  set x := Real.log s / σ
  set u := (T : ℝ) - t
  have h3 := val_le_strike (σ := σ) hr.le hK.le u x
  have h4 := pay_nonneg (σ := σ) (K := K) x
  refine le_min (by linarith) ?_
  have h5 := antitone_val hr.le hσ hK.le u (sub_pos.1 hy).le
  have h6 := exc_bd hr hσ hK u
  have h7 := le_pay (σ := σ) (K := K) x
  have h8 : Real.exp (σ * bd r σ K u) ≤ K := by
    have := bd_le hr hσ hK u
    rw [le_div_iff₀ hσ, mul_comm] at this
    exact (Real.le_log_iff_exp_le hK).1 this
  have h9 : Real.exp (σ * x) = Real.exp (σ * bd r σ K u) * Real.exp (σ * (x - bd r σ K u)) := by
    rw [← Real.exp_add]; ring_nf
  have h10 : 0 ≤ Real.exp (σ * (x - bd r σ K u)) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hσ.le hy.le))
  have h11 := mul_le_mul_of_nonneg_right h8 h10
  unfold exc at h6
  linarith

/-- The excess is at most a constant times the square root of the scaled distance. -/
theorem excess_le_sqrt (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
      ∀ (T t : ℝ≥0), t ≤ T → ∀ s : ℝ, 0 < s → 0 < logDist P B r σ K T t s →
        american P B r σ K (T - t) s - putPay K s ≤ C * √(logDist P B r σ K T t s) := by
  refine ⟨K * (σ + σ * Real.exp σ + 1), by positivity, fun Ω _ P B hB T t ht s hs hy => ?_⟩
  obtain ⟨h1, h2, -⟩ := excess_eq hB hr hσ hK ht hs
  rw [h1] at hy ⊢
  rw [h2]
  have h3 := val_sub_pay_le (β₀ := 0) hr hσ hK le_rfl (sub_nonneg.2 (NNReal.coe_le_coe.2 ht))
    le_rfl (Real.log s / σ)
  refine h3.trans ((min_le_right _ _).trans (le_of_eq ?_))
  rw [max_eq_left hy.le]; simp

/-- **The excess is at least quadratic in the distance.** There is `c > 0`, depending only on the
contract, such that `V(t, s) - g(s) ≥ c min (y², 1)` for all `t < T` and all prices `s < K` at a
scaled distance `y > 0` above the boundary. -/
theorem le_excess (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (T : ℝ≥0) (hT : 0 < T) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
      ∀ t < T, ∀ s : ℝ, 0 < s → s < K → 0 < logDist P B r σ K T t s →
        c * min (logDist P B r σ K T t s ^ 2) 1 ≤ american P B r σ K (T - t) s - putPay K s := by
  set Y := Real.log K / σ - bd r σ K T with hY
  have hY0 : 0 < Y := sub_pos.2 (bd_lt hr hσ hK (NNReal.coe_pos.2 hT))
  refine ⟨growC r σ K Y / 4, div_pos (growC_pos hr hK hY0.le) (by norm_num),
    fun Ω _ P B hB t ht s hs hsK hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := excess_eq hB hr hσ hK ht.le hs
  rw [h1] at hy ⊢
  rw [h2]
  have h4 : putPay K s = K - s := max_eq_left (by linarith)
  rw [putPay_eq_pay hσ hs] at h4
  have h5 : Real.log s / σ ≤ Real.log K / σ :=
    div_le_div_of_nonneg_right (Real.log_le_log hs hsK.le) hσ.le
  set x := Real.log s / σ
  have ht0 : 0 < (T : ℝ) - t := sub_pos.2 (NNReal.coe_lt_coe.2 ht)
  set u := (T : ℝ) - t with hu
  have h6 : bd r σ K T ≤ bd r σ K u := antitone_bd hr hσ hK (by rw [hu]; linarith [t.coe_nonneg])
  set y := x - bd r σ K u with hy'
  have h7 := exc_growth_bd (x := x) hr hσ hK ht0 (by positivity : 0 < y / 2)
    (by rw [hy']; linarith)
  have h8 := growC_anti (σ := σ) hr hK (by positivity : 0 ≤ y / 2)
    (by rw [hy', hY]; linarith : y / 2 ≤ Y)
  have h9 := growC_pos (σ := σ) hr hK hY0.le
  rw [h4]
  have h10 : exc r σ K u x = val r σ K u x - (K - s) := by unfold exc; rw [← h3]
  rw [← h10]
  refine le_trans ?_ h7
  have h11 : min (y ^ 2) 1 ≤ y ^ 2 := min_le_left _ _
  have h12 := mul_le_mul_of_nonneg_left h11 h9.le
  have h13 := mul_le_mul_of_nonneg_right h8 (sq_nonneg (y / 2))
  nlinarith

end Model

/-- **The count of dates with an explicit constant.** Let `r, σ, K, T > 0`, let `J` be compact,
`0 < η < 1 / 4`, `m ≥ 1`, `0 < ω < 1` and `l = 1 / 8 + π² / (8 m²)`. For all large `Λ`, for every Brownian motion
with `J ⊆ waitRegion` and every `s ∈ J`, an adaptive schedule of `k ≥ 1` dates with an exercise time that
loses at most `K e^{-Λ}` has `k ≥ e^{-2 ω} (1 - η) Λ² / l`. -/
theorem dates_ge_explicit (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T : ℝ≥0} (hT : 0 < T)
    {J : Set ℝ} (hJ : IsCompact J) {η m ω : ℝ} (hη : 0 < η) (_hη' : η < 1 / 4) (hm : 1 ≤ m)
    (hω : 0 < ω) (_hω' : ω < 1) :
    ∃ Λ₀ : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → J ⊆ waitRegion P B r σ K T →
      ∀ s ∈ J, ∀ k : ℕ, 1 ≤ k → ∀ Λ : ℝ, Λ₀ ≤ Λ →
      ∀ (τ : Fin k → Ω → ℝ≥0) (θ : Ω → ℝ≥0), Adaptive P B T k τ → IsExercise P B τ θ →
        american P B r σ K T s - gain P B r σ K s θ ≤ K * Real.exp (-Λ) →
        Real.exp (-(2 * ω)) * (1 - η) * Λ ^ 2 / (1 / 8 + Real.pi ^ 2 / (8 * m ^ 2)) ≤ k := by
  have hl : 1 / 8 < 1 / 8 + Real.pi ^ 2 / (8 * m ^ 2) :=
    lt_add_of_pos_right _ (by have := Real.pi_pos; positivity)
  set l := 1 / 8 + Real.pi ^ 2 / (8 * m ^ 2)
  have hl0 : 0 < l := lt_trans (by norm_num) hl
  set q := Real.exp (-(2 * ω)) * (1 - η) / l with hq
  have hq8 : q < 8 := by
    have h1 : Real.exp (-(2 * ω)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hq, div_lt_iff₀ hl0]
    nlinarith [Real.exp_pos (-(2 * ω))]
  obtain ⟨Λ₀, h⟩ := schedule_lower_bound.{u} r σ K T hr hσ hK hT J hJ (min (8 - q) (1 / 2))
    (lt_min (by linarith) (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨Λ₀, fun Ω _ P B hB hJs s hs k hk Λ hΛ τ θ h1 h2 h3 => ?_⟩
  refine le_trans ?_ (h Ω P B hB hJs s hs k hk Λ hΛ τ θ h1 h2 h3)
  have h4 : q ≤ 8 - min (8 - q) (1 / 2) := by linarith [min_le_left (8 - q) (1 / 2)]
  calc _ = q * Λ ^ 2 := by rw [hq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)

/-- The identity behind the cubic upper bound for the square root on `v ≥ -1`. -/
lemma root_poly_identity (v : ℝ) :
    (1 + v / 2 - v ^ 2 / 8 + v ^ 3 / 16) ^ 2 - (1 + v) = v ^ 4 / 256 * (20 - 4 * v + v ^ 2) := by
  ring

/-- For `v ≥ -1`, `√(1 + v) ≤ 1 + v / 2 - v ^ 2 / 8 + v ^ 3 / 16`, and the right side is positive. -/
lemma sqrt_le_cubic {v : ℝ} (hv : -1 ≤ v) :
    0 < 1 + v / 2 - v ^ 2 / 8 + v ^ 3 / 16 ∧
      √(1 + v) ≤ 1 + v / 2 - v ^ 2 / 8 + v ^ 3 / 16 := by
  have h1 : 0 < 1 + v / 2 - v ^ 2 / 8 + v ^ 3 / 16 := by
    have : 1 + v / 2 - v ^ 2 / 8 + v ^ 3 / 16 =
      5 / 16 + (v + 1) * (11 / 16 + (v ^ 2 - 3 * v) / 16) := by ring
    rw [this]
    nlinarith [sq_nonneg (v - 3 / 2)]
  refine ⟨h1, Real.sqrt_le_iff.2 ⟨h1.le, ?_⟩⟩
  have h2 := root_poly_identity v
  have h3 : 0 ≤ v ^ 4 / 256 * (20 - 4 * v + v ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith [sq_nonneg (v - 2)])
  linarith

/-- The exponential `e^{z / 2} cos (π z / (2 m))`, killed at `± m`. -/
def killed (m z : ℝ) : ℝ := Real.exp (z / 2) * Real.cos (Real.pi * z / (2 * m))

/-- `killed m` is an eigenfunction of `(1/2) f'' - (1/2) f'` with the eigenvalue
`-(1 / 8 + π² / (8 m²))`. It equals `1` at `0`, vanishes at `± m`, and lies in `(0, e^{m / 2}]` between
them. -/
theorem killed_spec {m : ℝ} (hm : 0 < m) :
    (∀ z, deriv (deriv (killed m)) z / 2 - deriv (killed m) z / 2 =
      -(1 / 8 + Real.pi ^ 2 / (8 * m ^ 2)) * killed m z) ∧
    killed m 0 = 1 ∧ killed m m = 0 ∧ killed m (-m) = 0 ∧
    ∀ z, -m < z → z < m → 0 < killed m z ∧ killed m z ≤ Real.exp (m / 2) := by
  set a := Real.pi / (2 * m) with ha
  have hf : killed m = fun z => Real.exp (z / 2) * Real.cos (a * z) := by
    funext z; unfold killed; congr 2; rw [ha]; ring
  have he : ∀ z, HasDerivAt (fun z : ℝ => Real.exp (z / 2)) (Real.exp (z / 2) * (1 / 2)) z :=
    fun z => ((hasDerivAt_id z).div_const 2).exp
  have hc : ∀ z, HasDerivAt (fun z : ℝ => Real.cos (a * z)) (-Real.sin (a * z) * a) z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul a).cos
  have hs : ∀ z, HasDerivAt (fun z : ℝ => Real.sin (a * z)) (Real.cos (a * z) * a) z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul a).sin
  have h1 : deriv (killed m) = fun z => Real.exp (z / 2) * (1 / 2) * Real.cos (a * z) +
      Real.exp (z / 2) * (-Real.sin (a * z) * a) := by
    funext z; rw [hf]; exact ((he z).mul (hc z)).deriv
  have h2 : ∀ z, deriv (deriv (killed m)) z = Real.exp (z / 2) * (1 / 2) * (1 / 2) * Real.cos (a * z) +
      Real.exp (z / 2) * (1 / 2) * (-Real.sin (a * z) * a) +
      (Real.exp (z / 2) * (1 / 2) * (-Real.sin (a * z) * a) +
        Real.exp (z / 2) * (-(Real.cos (a * z) * a) * a)) := fun z => by
    rw [h1]
    exact ((((he z).mul_const (1 / 2)).mul (hc z)).add
      ((he z).mul (((hs z).neg).mul_const a))).deriv
  have ham : a * m = Real.pi / 2 := by rw [ha]; field_simp
  have ha0 : 0 < a := div_pos Real.pi_pos (by positivity)
  refine ⟨fun z => ?_, by rw [hf]; simp, ?_, ?_, fun z hz1 hz2 => ?_⟩
  · have e : Real.pi ^ 2 / (8 * m ^ 2) = a ^ 2 / 2 := by rw [ha]; field_simp; ring
    rw [h2 z, h1, e, hf]; ring
  · rw [hf]; simp only [ham, Real.cos_pi_div_two, mul_zero]
  · rw [hf]; simp only [mul_neg, ham, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · rw [hf]
    have h3 : 0 < Real.cos (a * z) := Real.cos_pos_of_mem_Ioo
      ⟨by rw [← ham]; nlinarith, by rw [← ham]; nlinarith⟩
    refine ⟨mul_pos (Real.exp_pos _) h3, ?_⟩
    calc _ ≤ Real.exp (z / 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact Real.exp_le_exp.2 (by linarith)

end BlackScholesAmericanPutSharpCalendar
