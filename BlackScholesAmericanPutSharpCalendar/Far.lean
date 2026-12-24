/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.LowerFinal
public import BlackScholesAmericanPutSharpCalendar.Argmax
public import BlackScholesAmericanPutSharpCalendar.CostLower
public import BlackScholesAmericanPutSharpCalendar.Boundary

/-!
# Positivity of the losses and decay far above the boundary
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

lemma lossN_anti (hK : 0 ≤ K) {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    lossN r σ K n t x ≤ lossN r σ K m t x :=
  sub_le_sub_left (dyn_mono hK hmn ht x) _

/-- Finitely many dates always lose something above the boundary. -/
theorem lossN_pos (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T x : ℝ} (hT : 0 < T)
    (hx : bd r σ K T < x) (n : ℕ) : 0 < lossN r σ K n T x := by
  obtain ⟨k₀, h⟩ := lossN_lower_rate hr hσ hK hT hx (hi := x) (ε := 1 / 2) (by norm_num)
    (by norm_num)
  have h1 := h (max n k₀) (le_max_right _ _) x le_rfl le_rfl
  exact lt_of_lt_of_le (by positivity) (h1.trans (lossN_anti hK.le (le_max_left _ _) hT.le x))

/-- One long gap costs a positive amount, at every price. -/
theorem cost_pos (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    0 < cost r σ K T T x := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = drift r σ := ⟨_, rfl⟩
  have hsT : 0 < √(T / 2) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = (|x - (bd r σ K T - 1)| + |μ| * T) / √(T / 2) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have htc := tailC_pos
  have h := hitP_le_cost (t := T) (h := T) (h' := T / 2) (d := 1) (x := x)
    (q := tailC * Real.exp (-((a + 1) ^ 2 / 2))) hr hσ hK (by linarith) (by linarith) le_rfl one_pos
    (exc_bd hr hσ hK T) (by positivity) ?_
  · refine lt_of_lt_of_le ?_ h
    have : 0 < T - T / 2 := by linarith
    positivity
  · intro u hu1 hu2
    have hu0 : 0 < u := by linarith
    refine le_hitP ha0 ?_
    rw [← hμ]
    have h1 : √(T / 2) ≤ √u := Real.sqrt_le_sqrt hu1
    have h2 : |x - (bd r σ K T - 1)| + |μ| * T ≤ a * √u := by
      calc _ = a * √(T / 2) := by rw [ha]; field_simp
        _ ≤ _ := by gcongr
    have h3 : μ * u ≤ |μ| * T :=
      (mul_le_mul_of_nonneg_right (le_abs_self μ) hu0.le).trans (by gcongr)
    linarith [le_abs_self (x - (bd r σ K T - 1))]

/-- For `r > 0` a single date at `T` loses. -/
lemma cont_zero_lt_val (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Cont r σ K 0 T x < val r σ K T x := by
  have h := cost_pos hr hσ hK hT x
  unfold cost at h
  have e : val r σ K (T - T) = pay σ K := by rw [sub_self]; exact funext fun y => val_zero hK.le y
  rw [e] at h
  exact sub_pos.1 h

lemma val_pos (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    0 < val r σ K T x :=
  (evo_nonneg fun y => pay_nonneg y).trans_lt (cont_zero_lt_val hr hσ hK hT x)

/-- The value equals the payoff exactly at or below the boundary. -/
theorem val_eq_pay_iff (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    val r σ K T x = pay σ K x ↔ x ≤ bd r σ K T := by
  rw [← exc_eq_zero_iff hr hσ hK]
  have h1 := le_pay (σ := σ) (K := K) x
  have h2 := pay_le_val (σ := σ) hr.le hK.le T x
  have h3 := val_pos hr hσ hK hT x
  unfold exc
  constructor
  · intro h
    have h4 : 0 < pay σ K x := h ▸ h3
    have h5 : pay σ K x = K - Real.exp (σ * x) := by
      unfold pay at h4 ⊢
      rcases max_cases (K - Real.exp (σ * x)) 0 with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · rw [h] at h4; exact absurd h4 (lt_irrefl _)
    rw [h, h5, sub_self]
  · intro h; linarith

/-- An exponential bound for the value. -/
theorem exists_val_exp_bound (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) :
    ∃ p A : ℝ, 0 < p ∧ ∀ t x, val r σ K t x ≤ A * Real.exp (-p * x) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = drift r σ := ⟨_, rfl⟩
  obtain ⟨p, hp0, hp1, hp2⟩ : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ p * (1 + |μ|) ≤ r := by
    refine ⟨min 1 (r / (1 + |μ|)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ r / (1 + |μ|) * (1 + |μ|) := by gcongr; exact min_le_right _ _
      _ = r := by field_simp
  have hsup : (-p) ^ 2 / 2 + -p * μ - r ≤ 0 := by
    have h1 : -p * μ ≤ p * |μ| := by
      have := neg_abs_le μ; nlinarith
    nlinarith
  obtain ⟨A, hA⟩ : ∃ A, A = K * Real.exp (p * (Real.log K / σ)) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hevo : ∀ h x : ℝ, 0 ≤ h → 𝓔 h (fun y => A * Real.exp (-p * y)) x ≤ A * Real.exp (-p * x) := by
    intro h x hh
    rw [evo_const_mul, evo_exp hh, ← hμ]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le ?_) hA0.le
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hsup hh)
  have hpay : ∀ x, pay σ K x ≤ A * Real.exp (-p * x) := by
    intro x
    refine max_le ?_ (by positivity)
    rcases le_or_gt x (Real.log K / σ) with hx | hx
    · refine le_trans (by linarith [Real.exp_pos (σ * x)] : _ ≤ K) ?_
      rw [hA, mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right hK.le (Real.one_le_exp ?_)
      nlinarith
    · rw [div_lt_iff₀ hσ, mul_comm] at hx
      have := (Real.log_lt_iff_lt_exp hK).1 hx
      exact le_trans (by linarith) (by positivity : 0 ≤ A * Real.exp (-p * x))
  have hadm : Adm fun y => A * Real.exp (-p * y) := (Adm.exp (-p)).const_mul A
  have hdyn : ∀ (n : ℕ) (t x : ℝ), 0 ≤ t → Dyn r σ K n t x ≤ A * Real.exp (-p * x) := by
    intro n
    induction n with
    | zero =>
      intro t x ht
      exact max_le (hpay x) ((evo_mono (adm_pay hK.le) hadm hpay).trans (hevo t x ht))
    | succ n ih =>
      intro t x ht
      rw [dyn_eq_max]
      refine max_le (hpay x) (csSup_le ⟨_, 0, by simp, rfl⟩ ?_)
      rintro _ ⟨q, hq, rfl⟩
      exact (evo_mono (adm_dyn hK.le n _) hadm fun y =>
        ih _ y (mul_nonneg (sub_nonneg.2 hq.2) ht)).trans (hevo _ x (mul_nonneg hq.1 ht))
  exact ⟨p, A, hp0, fun t x => ciSup_le fun n => hdyn n _ x (le_max_right _ _)⟩

theorem tendsto_val_atTop (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (t : ℝ) :
    Tendsto (val r σ K t) atTop (𝓝 0) := by
  obtain ⟨p, A, hp, h⟩ := exists_val_exp_bound hr hσ hK
  have h1 : Tendsto (fun x => A * Real.exp (-p * x)) atTop (𝓝 (A * 0)) := by
    refine Tendsto.const_mul A (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hp)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun x => val_nonneg hr.le hK.le t x) (h t)

end BlackScholesAmericanPutSharpCalendar
