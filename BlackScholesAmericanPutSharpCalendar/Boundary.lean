/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import BlackScholesAmericanPutSharpCalendar.Gauss
public import BlackScholesAmericanPutSharpCalendar.CostLower

/-!
# The exercise boundary

Let `r, σ, K > 0`. For each time to go `t` the zero set of the excess is a half-line `(-∞, bd t]`. For
`t > 0` the excess at a bounded distance above `bd t` is at least a multiple of the squared distance, by
a maximum principle. Hence `bd` is finite and continuous.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

/-- The constant in the quadratic growth of the excess. -/
def growC (r σ K L : ℝ) : ℝ := r * K / (2 * (2 * L * |drift r σ| + 1))

lemma growC_pos (hr : 0 < r) (hK : 0 < K) {L : ℝ} (hL : 0 ≤ L) : 0 < growC r σ K L := by
  unfold growC; positivity

lemma evo_quad_le (hr : 0 ≤ r) {h c x y : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) :
    𝓔 h (fun z => c * (z - x) ^ 2) y ≤ c * ((y - x + drift r σ * h) ^ 2 + h) := by
  unfold evo
  have h1 : ∀ z : ℝ, c * (y + drift r σ * h + √h * z - x) ^ 2 =
      c * (y - x + drift r σ * h) ^ 2 + 2 * c * (y - x + drift r σ * h) * √h * z +
        c * h * z ^ 2 := by
    intro z
    have : c * h * z ^ 2 = c * √h ^ 2 * z ^ 2 := by rw [Real.sq_sqrt hh]
    rw [this]; ring
  simp only [h1]
  rw [integral_quad]
  have h2 : 0 ≤ c * (y - x + drift r σ * h) ^ 2 + c * h := by positivity
  refine (mul_le_of_le_one_left h2 (Real.exp_le_one_iff.2
    (by nlinarith [mul_nonneg hr hh]))).trans (le_of_eq (by ring))

/-- At a point where waiting is strictly better, a short gap costs `o(h)`. -/
lemma cost_little_o (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {t y a : ℝ} (ht : 0 < t)
    (hay : a < y) (ha : 0 < exc r σ K t a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), cost r σ K t h y ≤ η * h := by
  set d := (y - a) / 4 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < exc r σ K (t - h) a := by
    have hc : Continuous fun h : ℝ => exc r σ K (t - h) a :=
      (continuous_exc hr.le hσ hK.le).comp (by fun_prop : Continuous fun h : ℝ => (t - h, a))
    have : Tendsto (fun h : ℝ => exc r σ K (t - h) a) (𝓝[>] 0) (𝓝 (exc r σ K (t - 0) a)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [sub_zero] at this
    exact this.eventually (lt_mem_nhds ha)
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ≤ t := by
    filter_upwards [Ioo_mem_nhdsGT ht] with h hh using hh.2.le
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), |drift r σ| * h ≤ d := by
    have hc : Tendsto (fun h : ℝ => |drift r σ| * h) (𝓝[>] 0) (𝓝 (|drift r σ| * 0)) :=
      ((by fun_prop : Continuous fun h : ℝ => |drift r σ| * h).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [mul_zero] at hc
    exact (hc.eventually (gt_mem_nhds hd0)).mono fun _ h => h.le
  have h4 : ∀ᶠ h in 𝓝[>] (0 : ℝ), K * r * Real.exp (-(d ^ 2 / (2 * h))) ≤ η := by
    have hc : Tendsto (fun h : ℝ => K * r * Real.exp (-(d ^ 2 / (2 * h)))) (𝓝[>] 0)
        (𝓝 (K * r * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
      refine tendsto_neg_atTop_atBot.comp ?_
      have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (by positivity : 0 < d ^ 2 / 2)
      refine this.congr fun h => ?_
      rw [div_mul_eq_div_div, div_eq_mul_inv (d ^ 2 / 2)]
    rw [mul_zero] at hc
    exact (hc.eventually (gt_mem_nhds hη)).mono fun _ h => h.le
  filter_upwards [h1, h2, h3, h4, self_mem_nhdsWithin] with h h1 h2 h3 h4 hh
  have hh : 0 < h := hh
  refine (cost_le_hitP (a := a) (b := a + d) (q := Real.exp (-(d ^ 2 / (2 * h)))) hr.le hσ hK.le hh
    h2 (by linarith) h1 fun u hu huh => hitP_le hu huh.le hh hd0.le (by linarith)).trans ?_
  calc _ = K * r * Real.exp (-(d ^ 2 / (2 * h))) * h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 hh.le

/-- **Quadratic growth.** If waiting is strictly better on `(x₀ - L, ∞)`, then the excess at
`x₀ + L` is at least a multiple of `L ^ 2`. -/
lemma exc_growth (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {t x₀ L : ℝ} (ht : 0 < t) (hL : 0 < L)
    (hpos : ∀ x, x₀ - L < x → 0 < exc r σ K t x) :
    growC r σ K L * L ^ 2 ≤ exc r σ K t (x₀ + L) := by
  set c := growC r σ K L with hc
  have hc0 : 0 < c := growC_pos hr hK hL.le
  by_contra hcon
  push Not at hcon
  set ψ : ℝ → ℝ := fun y => exc r σ K t y - c * (y - x₀) ^ 2 with hψ
  have hψc : Continuous ψ := by
    have : Continuous (exc r σ K t) :=
      (continuous_exc hr.le hσ hK.le).comp (by fun_prop : Continuous fun y : ℝ => (t, y))
    fun_prop
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (x₀ - L) (x₀ + L))
    (nonempty_Icc.2 (by linarith)) hψc.continuousOn
  have hx0 : ψ x₀ ≤ ψ y := hmax (mem_Icc.2 ⟨by linarith, by linarith⟩)
  have hψ0 : 0 < ψ x₀ := by simp only [hψ, sub_self]; have := hpos x₀ (by linarith); simpa
  have hyR : y < x₀ + L := by
    refine lt_of_le_of_ne hy.2 fun h => ?_
    rw [h] at hx0
    simp only [hψ, add_sub_cancel_left] at hx0 hψ0
    linarith
  have hyL : x₀ - L < y := by
    refine lt_of_le_of_ne hy.1 fun h => ?_
    rw [← h] at hx0
    simp only [hψ, sub_sub_cancel_left, sub_self] at hx0
    have := monotone_exc hr.le hσ hK.le t (by linarith : x₀ - L ≤ x₀)
    have h2 : 0 < c * (-L) ^ 2 := by rw [neg_sq]; positivity
    rw [zero_pow two_ne_zero, mul_zero, sub_zero] at hx0
    linarith
  set d := x₀ + L - y with hd
  have hd0 : 0 < d := by linarith
  -- pointwise bound for the excess
  have hpt : ∀ p, 0 ≤ p → ∀ z, exc r σ K t z ≤ ψ y + c * (z - x₀) ^ 2 +
      Real.exp (-(p * (x₀ + L))) * Real.exp ((σ + p) * z) := by
    intro p hp z
    have he : 0 ≤ Real.exp (-(p * (x₀ + L))) * Real.exp ((σ + p) * z) := by positivity
    rcases lt_or_ge z (x₀ - L) with h1 | h1
    · have h2 := monotone_exc hr.le hσ hK.le t h1.le
      have h3 : ψ (x₀ - L) ≤ ψ y := hmax (mem_Icc.2 ⟨le_rfl, by linarith⟩)
      simp only [hψ, sub_sub_cancel_left] at h3
      have h4 : c * (-L) ^ 2 ≤ c * (z - x₀) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hc0.le
      simp only [hψ]; linarith
    · rcases le_or_gt z (x₀ + L) with h2 | h2
      · have h3 : ψ z ≤ ψ y := hmax (mem_Icc.2 ⟨h1, h2⟩)
        have h4 : ψ z = exc r σ K t z - c * (z - x₀) ^ 2 := rfl
        linarith
      · have h3 := exc_le (σ := σ) hr.le hK.le t z
        have h4 : Real.exp (σ * z) ≤ Real.exp (-(p * (x₀ + L))) * Real.exp ((σ + p) * z) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left h2.le hp
          linarith
        have h5 : 0 ≤ c * (z - x₀) ^ 2 := by positivity
        linarith
  set η := K * r / 16 with hη
  have hη0 : 0 < η := by positivity
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (K * r ^ 2 / 2 + c * drift r σ ^ 2) * h < K * r / 8 := by
    have hc : Tendsto (fun h : ℝ => (K * r ^ 2 / 2 + c * drift r σ ^ 2) * h) (𝓝[>] 0)
        (𝓝 ((K * r ^ 2 / 2 + c * drift r σ ^ 2) * 0)) :=
      ((by fun_prop : Continuous fun h : ℝ =>
        (K * r ^ 2 / 2 + c * drift r σ ^ 2) * h).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at hc
    exact hc.eventually (gt_mem_nhds (by positivity))
  have hmid : (x₀ - L + y) / 2 < y := by linarith
  obtain ⟨h, hh, h1, h2, h3, h4⟩ := ((eventually_mem_nhdsWithin (s := Ioi 0)).and
    ((cost_little_o hr hσ hK ht hmid (hpos _ (by linarith)) hη0).and
    ((short_error hd0 hη0 σ (x₀ + L) |drift r σ|).and
    (hsmall.and (Ioo_mem_nhdsGT ht))))).exists
  have hh : 0 < h := hh
  have hsx := (short_exponent (μ := drift r σ) (β := x₀ + L) (y := y) hσ hh hr.le hd0
    (by linarith)).trans h2
  set p := (√h)⁻¹ with hp
  have hp0 : 0 ≤ p := by positivity
  -- the transition of the excess
  have hA : Adm fun z => c * (z - x₀) ^ 2 := ((Adm.id.sub (Adm.const x₀)).pow 2).const_mul c
  have hB : Adm fun z => Real.exp (-(p * (x₀ + L))) * Real.exp ((σ + p) * z) :=
    (Adm.exp _).const_mul _
  have h5 := evo_mono (μ := drift r σ) (r := r) (h := h) (x := y) (adm_exc hr.le hσ.le hK.le t)
    (((Adm.const (ψ y)).add hA).add hB) (hpt p hp0)
  rw [evo_add ((Adm.const (ψ y)).add hA) hB, evo_add (Adm.const (ψ y)) hA,
    evo_const_mul (Real.exp _), evo_exp hh.le] at h5
  have h6 : 𝓔 h (fun _ => ψ y) y ≤ ψ y :=
    evo_le_of_le hr.le hh.le (hψ0.le.trans hx0) (Adm.const _) fun _ => le_rfl
  have h7 := evo_quad_le (r := r) (σ := σ) (x := x₀) (y := y) hr.le hh.le hc0.le
  -- the value before and after the gap
  have h8 : 𝓔 h (val r σ K (t - h)) y ≤ 𝓔 h (val r σ K t) y :=
    evo_mono (adm_val hr.le hσ.le hK.le _) (adm_val hr.le hσ.le hK.le _)
      fun z => val_mono hr.le hK.le (by linarith) z
  have h9 : 𝓔 h (val r σ K t) y =
      Real.exp (-(r * h)) * K - Real.exp (σ * y) + 𝓔 h (exc r σ K t) y := by
    have : val r σ K t = fun z => (K - Real.exp (σ * z)) + exc r σ K t z := by
      funext z; unfold exc; ring
    rw [this, evo_add ((Adm.const K).sub (Adm.exp σ)) (adm_exc hr.le hσ.le hK.le t),
      evo_sub (Adm.const K) (Adm.exp σ), evo_const, evo_stock hσ.ne' hh.le]
  have h10 : cost r σ K t h y = val r σ K t y - 𝓔 h (val r σ K (t - h)) y := rfl
  have h11 : exc r σ K t y = val r σ K t y - (K - Real.exp (σ * y)) := rfl
  have h12 : ψ y = exc r σ K t y - c * (y - x₀) ^ 2 := rfl
  have h13 := mul_le_mul_of_nonneg_left (exp_neg_le_quadratic (e := r * h) (by positivity)) hK.le
  -- collect
  have hcL : c * (2 * L * |drift r σ| + 1) = K * r / 2 := by
    rw [hc, growC]; field_simp
  have h14 : (y - x₀) * drift r σ ≤ L * |drift r σ| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have h15 : c * (2 * ((y - x₀) * drift r σ) + 1) * h ≤ K * r / 2 * h := by
    rw [← hcL]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc0.le) hh.le
  have h16 := mul_lt_mul_of_pos_right h3 hh
  have h17 : c * ((y - x₀ + drift r σ * h) ^ 2 + h) = c * (y - x₀) ^ 2 +
      c * (2 * ((y - x₀) * drift r σ) + 1) * h + c * drift r σ ^ 2 * h * h := by ring
  have h18 : K * (1 - r * h + (r * h) ^ 2 / 2) = K - K * r * h + K * r ^ 2 / 2 * h * h := by ring
  have h19 : 0 < K * r * h := by positivity
  rw [h17] at h7
  rw [h18] at h13
  have h20 : η * h = K * r * h / 16 := by rw [hη]; ring
  nlinarith

lemma exc_pos_strike (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {t x : ℝ} (ht : 0 < t)
    (hx : K ≤ Real.exp (σ * x)) : 0 < exc r σ K t x := by
  have h1 : 𝓔 t (pay σ K) x ≤ val r σ K t x := by
    have := evo_val_le (σ := σ) hr.le hK.le ht.le le_rfl x
    refine le_trans ?_ this
    exact evo_mono (adm_pay hK.le) (adm_val hr.le hσ.le hK.le _) fun y => pay_le_val hr.le hK.le _ y
  have h2 : 0 < 𝓔 t (pay σ K) x := by
    have h3 : ∀ y, K / 2 * (Iic (Real.log (K / 2) / σ)).indicator (fun _ => (1 : ℝ)) y ≤
        pay σ K y := by
      intro y
      by_cases hy : y ≤ Real.log (K / 2) / σ
      · rw [indicator_of_mem (mem_Iic.2 hy), mul_one]
        have h4 : σ * y ≤ Real.log (K / 2) := by rw [mul_comm]; exact (le_div_iff₀ hσ).1 hy
        have h5 := Real.exp_le_exp.2 h4
        rw [Real.exp_log (by positivity)] at h5
        have := le_pay (σ := σ) (K := K) y
        linarith
      · rw [indicator_of_notMem (by simpa using hy), mul_zero]; exact pay_nonneg y
    refine lt_of_lt_of_le ?_ (evo_mono ((adm_ind _).const_mul _) (adm_pay hK.le) h3)
    rw [evo_const_mul, evo_ind]
    have := hitP_pos (μ := drift r σ) (c := Real.log (K / 2) / σ) (x := x) ht
    positivity
  unfold exc; linarith

lemma exists_exc_eq_zero (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (t : ℝ) :
    ∃ x, exc r σ K t x = 0 := by
  rcases le_or_gt t 0 with ht | ht
  · refine ⟨Real.log K / σ, ?_⟩
    have h1 : val r σ K t = pay σ K := by
      funext x; rw [← val_max, max_eq_right ht, val_zero hK.le]
    unfold exc
    rw [h1, pay, mul_div_cancel₀ _ hσ.ne', Real.exp_log hK]; simp
  · by_contra hcon
    push Not at hcon
    have hpos : ∀ x, 0 < exc r σ K t x :=
      fun x => lt_of_le_of_ne (exc_nonneg hr.le hK.le t x) (hcon x).symm
    -- let `L` tend to infinity in the growth bound at the point `0`
    have h1 : ∀ L, 0 < L → growC r σ K L * L ^ 2 ≤ 1 := by
      intro L hL
      have := exc_growth (x₀ := -L) hr hσ hK ht hL fun x _ => hpos x
      rw [neg_add_cancel] at this
      refine this.trans ((exc_le hr.le hK.le t 0).trans (by simp))
    set m := |drift r σ| with hm
    have hm0 : 0 ≤ m := abs_nonneg _
    set L := (4 * m + 4) / (r * K) + 1 with hL
    have hrK : 0 < r * K := by positivity
    have hL1 : 1 ≤ L := by rw [hL]; linarith [show 0 ≤ (4 * m + 4) / (r * K) by positivity]
    have hL2 : 4 * m + 4 ≤ r * K * L := by
      rw [hL, mul_add, mul_div_cancel₀ _ hrK.ne']; linarith
    have h2 := h1 L (by linarith)
    rw [growC, div_mul_eq_mul_div, div_le_one (by positivity)] at h2
    nlinarith

/-- The exercise boundary in the coordinate `x`, as a function of the time to go. -/
def bd (r σ K t : ℝ) : ℝ := sSup {x | exc r σ K t x = 0}

lemma exc_zero_le (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {t x : ℝ} (h : exc r σ K t x = 0) :
    x ≤ Real.log K / σ := by
  rw [le_div_iff₀ hσ, mul_comm, Real.le_log_iff_exp_le hK]
  have h1 := pay_le_val (σ := σ) hr.le hK.le t x
  have h2 := pay_nonneg (σ := σ) (K := K) x
  unfold exc at h; linarith

lemma exc_eq_zero_iff (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (t x : ℝ) :
    exc r σ K t x = 0 ↔ x ≤ bd r σ K t := by
  have hbdd : BddAbove {x | exc r σ K t x = 0} := ⟨_, fun x hx => exc_zero_le hr hσ hK hx⟩
  constructor
  · exact fun h => le_csSup hbdd h
  · intro h
    have hcl : IsClosed {x | exc r σ K t x = 0} := isClosed_eq
      ((continuous_exc hr.le hσ hK.le).comp (by fun_prop : Continuous fun y : ℝ => (t, y)))
      continuous_const
    have h1 : exc r σ K t (bd r σ K t) = 0 :=
      hcl.csSup_mem (exists_exc_eq_zero hr hσ hK t) hbdd
    exact exc_eq_zero_of_le hr.le hσ hK.le h1 le_rfl h

lemma exc_pos_iff (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (t x : ℝ) :
    0 < exc r σ K t x ↔ bd r σ K t < x := by
  rw [← not_le (b := bd r σ K t), ← exc_eq_zero_iff hr hσ hK]
  exact (exc_nonneg hr.le hK.le t x).lt_iff_ne'

lemma exc_bd (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (t : ℝ) : exc r σ K t (bd r σ K t) = 0 :=
  (exc_eq_zero_iff hr hσ hK t _).2 le_rfl

lemma bd_le (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (t : ℝ) : bd r σ K t ≤ Real.log K / σ :=
  exc_zero_le hr hσ hK (exc_bd hr hσ hK t)

lemma bd_lt (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    bd r σ K t < Real.log K / σ := by
  rw [← exc_pos_iff hr hσ hK]
  refine exc_pos_strike hr hσ hK ht ?_
  rw [mul_div_cancel₀ _ hσ.ne', Real.exp_log hK]

lemma bd_of_nonpos (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {t : ℝ} (ht : t ≤ 0) :
    bd r σ K t = Real.log K / σ := by
  refine le_antisymm (bd_le hr hσ hK t) ((exc_eq_zero_iff hr hσ hK t _).1 ?_)
  have h1 : val r σ K t = pay σ K := by
    funext x; rw [← val_max, max_eq_right ht, val_zero hK.le]
  unfold exc
  rw [h1, pay, mul_div_cancel₀ _ hσ.ne', Real.exp_log hK]; simp

lemma antitone_bd (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) : Antitone (bd r σ K) :=
  fun _ t hst => (exc_eq_zero_iff hr hσ hK _ _).1
    (exc_eq_zero_of_le hr.le hσ hK.le (exc_bd hr hσ hK t) hst le_rfl)

/-- Quadratic growth above the boundary. -/
lemma exc_growth_bd (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {t L x : ℝ} (ht : 0 < t) (hL : 0 < L)
    (hx : bd r σ K t + 2 * L ≤ x) : growC r σ K L * L ^ 2 ≤ exc r σ K t x := by
  have := exc_growth (x₀ := bd r σ K t + L) hr hσ hK ht hL
    fun x hx => (exc_pos_iff hr hσ hK t x).2 (by linarith)
  exact this.trans (monotone_exc hr.le hσ hK.le t (by linarith))

lemma continuous_bd (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) : Continuous (bd r σ K) := by
  rw [Metric.continuous_iff']
  intro t ε hε
  have hcont : ∀ x, Continuous fun s => exc r σ K s x := fun x =>
    (continuous_exc hr.le hσ hK.le).comp (by fun_prop : Continuous fun s : ℝ => (s, x))
  have h1 : ∀ᶠ s in 𝓝 t, bd r σ K s < bd r σ K t + ε / 2 := by
    have : 0 < exc r σ K t (bd r σ K t + ε / 2) := (exc_pos_iff hr hσ hK _ _).2 (by linarith)
    filter_upwards [(hcont _).continuousAt.eventually (lt_mem_nhds this)] with s hs
    exact (exc_pos_iff hr hσ hK _ _).1 hs
  have h2 : ∀ᶠ s in 𝓝 t, bd r σ K t - ε / 2 < bd r σ K s := by
    have hg : 0 < growC r σ K (ε / 4) * (ε / 4) ^ 2 := by
      have := growC_pos (σ := σ) hr hK (by positivity : 0 ≤ ε / 4)
      positivity
    have h3 := (hcont (bd r σ K t)).continuousAt.eventually
      (gt_mem_nhds (by rw [exc_bd hr hσ hK]; exact hg :
        exc r σ K t (bd r σ K t) < growC r σ K (ε / 4) * (ε / 4) ^ 2))
    filter_upwards [h3] with s hs
    by_contra hcon
    push Not at hcon
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [bd_of_nonpos hr hσ hK hs0] at hcon
      linarith [bd_le hr hσ hK t]
    · have := exc_growth_bd hr hσ hK hs0 (by positivity : 0 < ε / 4)
        (by linarith : bd r σ K s + 2 * (ε / 4) ≤ bd r σ K t)
      linarith
  filter_upwards [h1, h2] with s h1 h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end BlackScholesAmericanPutSharpCalendar
