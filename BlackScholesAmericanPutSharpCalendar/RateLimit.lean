/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Rates
public import BlackScholesAmericanPutSharpCalendar.PresetBounds

/-!
# From two-sided bounds to the limits
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {r σ K : ℝ} {T : ℝ≥0}

/-- The uniform limit on compact sets of starting prices above the boundary. -/
theorem rate_uniform (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T)
    {J : Set ℝ} (hJ : IsCompact J) (hsub : ∀ s ∈ J, 0 < s ∧ bd r σ K T < Real.log s / σ) :
    TendstoUniformlyOn
      (fun (k : ℕ) (s : ℝ) => Real.log (K / adaptLoss P B r σ K T k s) / Real.sqrt (k : ℝ))
      (fun _ => 1 / Real.sqrt 8) atTop J := by
  obtain ⟨lo, hi, hlo, hb⟩ := exists_log_bounds hJ hsub
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη0, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η < ε :=
    ⟨min ε 1 / 2, by positivity, by linarith [min_le_right ε 1], by
      have := min_le_left ε 1
      have : 0 < min ε 1 := by positivity
      linarith⟩
  obtain ⟨k₁, -, h1⟩ := adaptLoss_upper.{u} hr hσ hK T hi hη0 hη1
  obtain ⟨k₂, hk₂, h2⟩ := adaptLoss_lower.{u} hr hσ hK hT hlo (hi := hi) hη0 hη1
  filter_upwards [eventually_ge_atTop (max k₁ k₂)] with k hk s hs
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
  obtain ⟨hs0, hsb⟩ := hsub s hs
  have u1 := h1 Ω P B hB s hs0 hsb (hb s hs).2 k hk1
  have u2 := h2 Ω P B hB s hs0 (hb s hs).1 (hb s hs).2 k (hk₂.trans hk2)
  rw [max_eq_left hk2] at u2
  obtain ⟨D, hD⟩ : ∃ D, D = adaptLoss P B r σ K T k s := ⟨_, rfl⟩
  rw [← hD] at u1 u2 ⊢
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) u2
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk₂.trans hk2
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkpos
  have h8 : (1 : ℝ) ≤ √8 := Real.one_le_sqrt.2 (by norm_num)
  have h80 : 0 < √(8 : ℝ) := by linarith
  have e : √((k : ℝ) / 8) = √k / √8 := Real.sqrt_div hkpos.le 8
  rw [e] at u1 u2
  have l1 : (1 - η) * (√k / √8) ≤ Real.log (K / D) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hD0]
    calc _ ≤ Real.exp ((1 - η) * (√k / √8)) * (K * Real.exp (-((1 - η) * (√k / √8)))) := by gcongr
      _ = K := by rw [mul_left_comm, ← Real.exp_add]; simp
  have l2 : Real.log (K / D) ≤ (1 + η) * (√k / √8) := by
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hD0]
    calc K = Real.exp ((1 + η) * (√k / √8)) * (K * Real.exp (-((1 + η) * (√k / √8)))) := by
          rw [mul_left_comm, ← Real.exp_add]; simp
      _ ≤ _ := by gcongr
  have l3 : (1 - η) / √8 ≤ Real.log (K / D) / √k := by
    rw [le_div_iff₀ hsk]; exact le_trans (le_of_eq (by ring)) l1
  have l4 : Real.log (K / D) / √k ≤ (1 + η) / √8 := by
    rw [div_le_iff₀ hsk]; exact l2.trans (le_of_eq (by ring))
  have l5 : η / √8 ≤ η := div_le_self hη0.le h8
  rw [Real.dist_eq, abs_lt]
  have e1 : (1 - η) / √8 = 1 / √8 - η / √8 := by ring
  have e2 : (1 + η) / √8 = 1 / √8 + η / √8 := by ring
  constructor <;> linarith

/-- For `k ≥ 2` the loss is at most the American value minus the payoff. -/
lemma adaptLoss_le_exercise (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {s : ℝ}
    (hs : 0 < s) {k : ℕ} (hk : 2 ≤ k) : adaptLoss P B r σ K T k s ≤
      val r σ K T (Real.log s / σ) - pay σ K (Real.log s / σ) := by
  have h := (adaptLoss_le_presetLoss (r := r) (T := T) hB hσ hK hs (by omega : 1 ≤ k)).trans
    (presetLoss_le hB hσ hK hs hk)
  rwa [american_eq_val hB hr.le hσ hK hs, putPay_eq_pay hσ hs] at h

/-- For a fixed number `k ≥ 2` of dates the loss tends to `0` as the price decreases to `b(0)`. -/
theorem tendsto_adaptLoss_boundary (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (adaptLoss P B r σ K T k) (𝓝[>] (boundary P B r σ K T 0)) (𝓝 0) := by
  have hb : boundary P B r σ K T 0 = Real.exp (σ * bd r σ K T) := by
    rw [boundary_eq hB hr hσ hK, tsub_zero]
  rw [hb]
  obtain ⟨b, hb'⟩ : ∃ b, b = Real.exp (σ * bd r σ K T) := ⟨_, rfl⟩
  have hb0 : 0 < b := hb' ▸ Real.exp_pos _
  have hlog : Real.log b / σ = bd r σ K T := by rw [hb', Real.log_exp]; field_simp
  rw [← hb']
  have h1 : ContinuousAt (fun s => val r σ K T (Real.log s / σ) - pay σ K (Real.log s / σ)) b := by
    have h2 : Continuous fun x => val r σ K T x - pay σ K x :=
      ((continuous_val hr.le hσ hK.le).comp (by fun_prop : Continuous fun x : ℝ => ((T : ℝ), x))).sub
        continuous_pay
    exact ContinuousAt.comp (g := fun x => val r σ K T x - pay σ K x) h2.continuousAt
      ((Real.continuousAt_log hb0.ne').div_const σ)
  have h3 : Tendsto (fun s => val r σ K T (Real.log s / σ) - pay σ K (Real.log s / σ)) (𝓝[>] b)
      (𝓝 0) := by
    have h4 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi b))
    rwa [hlog, (val_eq_pay_iff hr hσ hK (NNReal.coe_pos.2 hT) _).2 le_rfl, sub_self] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact adaptLoss_nonneg hB hσ hK (hb0.trans hs) (by omega)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact adaptLoss_le_exercise hB hr hσ hK (hb0.trans hs) hk

/-- For a fixed number `k ≥ 2` of dates the loss tends to `0` as the price tends to infinity. -/
theorem tendsto_adaptLoss_atTop (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    {k : ℕ} (hk : 2 ≤ k) : Tendsto (adaptLoss P B r σ K T k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s => val r σ K T (Real.log s / σ)) atTop (𝓝 0) :=
    (tendsto_val_atTop hr hσ hK T).comp (Real.tendsto_log_atTop.atTop_div_const hσ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact adaptLoss_nonneg hB hσ hK hs (by omega)
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have := adaptLoss_le_exercise (T := T) hB hr hσ hK hs hk
    linarith [pay_nonneg (σ := σ) (K := K) (Real.log s / σ)]

/-- The rate is not uniform on the whole region above the boundary. -/
theorem not_rate_uniform (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) : ¬ TendstoUniformlyOn
      (fun (k : ℕ) (s : ℝ) => Real.log (K / adaptLoss P B r σ K T k s) / Real.sqrt (k : ℝ))
      (fun _ => 1 / Real.sqrt 8) atTop (waitRegion P B r σ K T) := by
  intro h
  rw [Metric.tendstoUniformlyOn_iff] at h
  obtain ⟨k, hk, hk2⟩ := ((h 1 one_pos).and (eventually_ge_atTop 2)).exists
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k))
  obtain ⟨c, hc⟩ : ∃ c, c = K * Real.exp (-((1 / √8 + 1) * √k)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have h1 := (tendsto_adaptLoss_atTop (T := T) hB hr hσ hK hk2).eventually (gt_mem_nhds hc0)
  obtain ⟨s, hs1, hs2⟩ := (h1.and (eventually_gt_atTop (Real.exp (σ * bd r σ K T)))).exists
  have hs0 : 0 < s := (Real.exp_pos _).trans hs2
  have hsb : bd r σ K T < Real.log s / σ := by
    rw [lt_div_iff₀ hσ, mul_comm]; exact (Real.lt_log_iff_exp_lt hs0).2 hs2
  have h2 := hk s ((mem_waitRegion_iff hB hr hσ hK hT).2 ⟨hs0, hsb⟩)
  have hD : 0 < adaptLoss P B r σ K T k s :=
    (lossN_pos hr hσ hK (NNReal.coe_pos.2 hT) hsb k).trans_le
      (lossN_le_adaptLoss hB hr.le hσ hK hs0 (by omega))
  rw [Real.dist_eq, abs_lt] at h2
  have h3 : Real.log (K / adaptLoss P B r σ K T k s) < (1 / √8 + 1) * √k := by
    rw [← div_lt_iff₀ hsk]; linarith
  rw [Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hD] at h3
  have h4 : c < adaptLoss P B r σ K T k s := by
    rw [hc, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), mul_comm]; exact h3
  linarith

end BlackScholesAmericanPutSharpCalendar
