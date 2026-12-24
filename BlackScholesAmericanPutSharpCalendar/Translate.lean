/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Far
public import BlackScholesAmericanPutSharpCalendar.AmericanValue

/-!
# The losses and the boundary in logarithmic coordinates
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {r σ K s : ℝ} {T : ℝ≥0}

lemma putPay_eq_pay (hσ : 0 < σ) (hs : 0 < s) : putPay K s = pay σ K (Real.log s / σ) := by
  have e : σ * (Real.log s / σ) = Real.log s := by field_simp
  unfold pay putPay
  rw [e, Real.exp_log hs]

/-- Immediate exercise is optimal exactly at or below the boundary. -/
lemma american_eq_putPay_iff (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) (hT : 0 < T) :
    american P B r σ K T s = putPay K s ↔ Real.log s / σ ≤ bd r σ K T := by
  rw [american_eq_val hB hr.le hσ hK hs, putPay_eq_pay hσ hs]
  exact val_eq_pay_iff hr hσ hK (NNReal.coe_pos.2 hT) _

lemma putPay_lt_american_iff (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) (hT : 0 < T) :
    putPay K s < american P B r σ K T s ↔ bd r σ K T < Real.log s / σ := by
  rw [← not_le (b := bd r σ K T), ← american_eq_putPay_iff hB hr hσ hK hs hT,
    american_eq_val hB hr.le hσ hK hs, putPay_eq_pay hσ hs]
  exact (pay_le_val hr.le hK.le _ _).lt_iff_ne'

lemma mem_waitRegion_iff (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) : s ∈ waitRegion P B r σ K T ↔ 0 < s ∧ bd r σ K T < Real.log s / σ :=
  and_congr_right fun hs => putPay_lt_american_iff hB hr hσ hK hs hT

/-- The exercise boundary. -/
theorem boundary_eq (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (t : ℝ≥0) :
    boundary P B r σ K T t = Real.exp (σ * bd r σ K (T - t : ℝ≥0)) := by
  have e : {x : ℝ | 0 < x ∧ american P B r σ K (T - t) x = K - x} =
      Ioc 0 (Real.exp (σ * bd r σ K (T - t : ℝ≥0))) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioc]
    refine and_congr_right fun hx => ?_
    rw [american_eq_val hB hr.le hσ hK hx]
    have h1 := exc_eq_zero_iff hr hσ hK ((T - t : ℝ≥0) : ℝ) (Real.log x / σ)
    have e1 : σ * (Real.log x / σ) = Real.log x := by field_simp
    unfold exc at h1
    rw [e1, Real.exp_log hx, sub_eq_zero] at h1
    rw [h1, div_le_iff₀ hσ, mul_comm, Real.log_le_iff_le_exp hx]
  unfold boundary
  rw [e, csSup_Ioc (Real.exp_pos _)]

/-- For `r ≥ 0` the least adaptive loss with `m + 1` dates. -/
lemma adaptLoss_eq (hB : IsBrownianReal B P) (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s)
    (m : ℕ) : adaptLoss P B r σ K T (m + 1) s =
      val r σ K T (Real.log s / σ) - Cont r σ K m T (Real.log s / σ) := by
  unfold adaptLoss
  rw [american_eq_val hB hr hσ hK hs, bestValue_adaptive hB hσ hK hs]

lemma lossN_le_adaptLoss (hB : IsBrownianReal B P) (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    lossN r σ K k T (Real.log s / σ) ≤ adaptLoss P B r σ K T k s := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [adaptLoss_eq hB hr hσ hK hs]
  refine (lossN_anti hK.le (Nat.le_succ m) T.coe_nonneg _).trans ?_
  exact sub_le_sub_left (cont_le_dyn _ _ _) _

/-- Every schedule loses at least `D_k`. -/
lemma adaptLoss_le_loss (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) {τ : Fin k → Ω → ℝ≥0} {θ : Ω → ℝ≥0}
    (hτ : Adaptive P B T k τ) (hθ : IsExercise P B τ θ) :
    adaptLoss P B r σ K T k s ≤ american P B r σ K T s - gain P B r σ K s θ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold adaptLoss
  rw [bestValue_adaptive hB hσ hK hs]
  exact sub_le_sub_left (adaptive_le_cont hB hσ hK hs hτ hθ) _

/-- An exercise time of a schedule is almost surely at most `T`. -/
lemma exercise_le {k : ℕ} (hk : 1 ≤ k) {τ : Fin k → Ω → ℝ≥0} {θ : Ω → ℝ≥0}
    (hτ : Adaptive P B T k τ) (hθ : IsExercise P B τ θ) : ∀ᵐ ω ∂P, θ ω ≤ T := by
  filter_upwards [hθ.2] with ω ⟨i, hi⟩
  rw [hi, ← hτ.last ⟨k - 1, by omega⟩ (by simp only; omega) ω]
  exact hτ.mono _ _ (Fin.le_def.2 (by simp only; omega)) ω

/-- No schedule gains more than the American value, for any real rate. -/
lemma adaptLoss_nonneg (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) {k : ℕ}
    (hk : 1 ≤ k) : 0 ≤ adaptLoss P B r σ K T k s := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨τ, θ, h1, h2, -, h3, h4⟩ := exists_optimal (r := r) hB hσ hK hs T m
  unfold adaptLoss
  rw [bestValue_adaptive hB hσ hK hs, ← h4]
  refine sub_nonneg.2 ?_
  rcases le_total 0 r with hr | hr
  · have hP := brownian_prob hB
    exact gain_le_american hr hK.le hs h2.1 h3
  · rw [american_eq_expiry hB hr hσ hK hs]
    exact gain_le_expiry hB hr hσ hK hs h2.1 (ae_of_all _ h3)

/-! ### Preset schedules -/

/-- The constant schedule: every date is `T`, except that the first may be earlier. -/
lemma preset_two (c : ℝ≥0) (hc : c ≤ T) {k : ℕ} (hk : k = 1 → c = T) :
    Preset P B T k (fun i _ => if i.val = 0 then c else T) := by
  refine ⟨⟨fun i => isStop_const P B _, fun i j hij ω => ?_, fun i hi => ⟨c, fun _ => by simp [hi]⟩,
    fun i j _ => knownAt_const P B _ _, fun i hi ω => ?_⟩, fun i => ⟨_, fun _ => rfl⟩⟩
  · have : i.val ≤ j.val := hij
    split_ifs with h1 h2 <;> first | exact le_rfl | exact hc | omega
  · split_ifs with h1
    · exact hk (by omega)
    · rfl

lemma bestValue_preset_le (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) {k : ℕ}
    (hk : 1 ≤ k) :
    bestValue P B r σ K s (Preset P B T k) ≤ bestValue P B r σ K s (Adaptive P B T k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [bestValue_adaptive hB hσ hK hs]
  refine csSup_le ⟨_, _, fun _ => T, preset_two T le_rfl fun _ => rfl,
    ⟨isStop_const P B T, ae_of_all _ fun _ => ⟨0, by simp⟩⟩, rfl⟩ ?_
  rintro _ ⟨τ, θ, h1, h2, rfl⟩
  exact adaptive_le_cont hB hσ hK hs h1.1 h2

lemma gain_le_bestPreset (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) {k : ℕ}
    (hk : 1 ≤ k) {τ : Fin k → Ω → ℝ≥0} {θ : Ω → ℝ≥0} (h1 : Preset P B T k τ)
    (h2 : IsExercise P B τ θ) :
    gain P B r σ K s θ ≤ bestValue P B r σ K s (Preset P B T k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine le_csSup ⟨Cont r σ K m T (Real.log s / σ), ?_⟩ ⟨τ, θ, h1, h2, rfl⟩
  rintro _ ⟨τ, θ, h1, h2, rfl⟩
  exact adaptive_le_cont hB hσ hK hs h1.1 h2

lemma adaptLoss_le_presetLoss (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s)
    {k : ℕ} (hk : 1 ≤ k) : adaptLoss P B r σ K T k s ≤ presetLoss P B r σ K T k s :=
  sub_le_sub_left (bestValue_preset_le hB hσ hK hs hk) _

/-- For `r ≤ 0` the single date `T` loses nothing. -/
lemma presetLoss_eq_zero_of_nonpos (hB : IsBrownianReal B P) (hr : r ≤ 0) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) : presetLoss P B r σ K T k s = 0 := by
  refine le_antisymm (sub_nonpos.2 ?_)
    ((adaptLoss_nonneg hB hσ hK hs hk).trans (adaptLoss_le_presetLoss hB hσ hK hs hk))
  rw [american_eq_expiry hB hr hσ hK hs]
  exact gain_le_bestPreset hB hσ hK hs hk (preset_two T le_rfl fun _ => rfl)
    ⟨isStop_const P B T, ae_of_all _ fun _ => ⟨⟨0, by omega⟩, by simp⟩⟩

/-- With at least two dates, one of them can be the date `0`. -/
lemma putPay_le_bestPreset (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) {k : ℕ}
    (hk : 2 ≤ k) : putPay K s ≤ bestValue P B r σ K s (Preset P B T k) := by
  rw [← gain_zero hB r σ K s]
  exact gain_le_bestPreset hB hσ hK hs (by omega) (preset_two 0 zero_le fun h => by omega)
    ⟨isStop_const P B 0, ae_of_all _ fun _ => ⟨⟨0, by omega⟩, by simp⟩⟩

lemma presetLoss_le (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) {k : ℕ}
    (hk : 2 ≤ k) : presetLoss P B r σ K T k s ≤ american P B r σ K T s - putPay K s :=
  sub_le_sub_left (putPay_le_bestPreset hB hσ hK hs hk) _

end BlackScholesAmericanPutSharpCalendar
