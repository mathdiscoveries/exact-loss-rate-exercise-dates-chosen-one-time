/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.DatesCount
public import BlackScholesAmericanPutSharpCalendar.RateLimit

/-!
# The main results

The nine theorems of the package: the exercise boundary, the parts (a) to (g), and the main theorem.
No cited result is assumed.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

universe u

namespace BlackScholesAmericanPutSharpCalendar

/-! ## 4. The results

`IsBrownianReal B P` is Mathlib's standard Brownian motion with almost surely continuous paths. It
forces `P` to be a probability measure. -/

/-- **The exercise boundary.** Let `r > 0` and `σ, K, T > 0`. The boundary satisfies `0 < b(t) < K`
for `t < T` and `b(T) = K`, and is nondecreasing and continuous on `[0, T]`. For `t < T` and
`x > 0`, the American value at time `t` and price `x` equals the payoff if and only if `x ≤ b(t)`.
Hence the strict continuation region at inception is `(b(0), ∞)`. -/
theorem exercise_boundary {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) :
    (∀ t < T, 0 < boundary P B r σ K T t ∧ boundary P B r σ K T t < K) ∧
    boundary P B r σ K T T = K ∧
    MonotoneOn (boundary P B r σ K T) (Iic T) ∧
    ContinuousOn (boundary P B r σ K T) (Iic T) ∧
    (∀ t < T, ∀ x : ℝ, 0 < x →
      (american P B r σ K (T - t) x = putPay K x ↔ x ≤ boundary P B r σ K T t)) ∧
    waitRegion P B r σ K T = Ioi (boundary P B r σ K T 0) := by
  have hb : boundary P B r σ K T = fun t => Real.exp (σ * bdAt r σ K T t) := by
    funext t; exact boundary_eq hB hr hσ hK t
  have hiff : ∀ t < T, ∀ x : ℝ, 0 < x →
      (american P B r σ K (T - t) x = putPay K x ↔ x ≤ boundary P B r σ K T t) := by
    intro t ht x hx
    rw [american_eq_putPay_iff hB hr hσ hK hx (tsub_pos_of_lt ht), boundary_eq hB hr hσ hK,
      div_le_iff₀ hσ, mul_comm, Real.log_le_iff_le_exp hx]
  refine ⟨fun t ht => ⟨?_, ?_⟩, boundary_expiry hB r σ T hK, ?_, ?_, hiff, ?_⟩
  · rw [hb]; exact Real.exp_pos _
  · rw [boundary_eq hB hr hσ hK]
    have h1 := bd_lt hr hσ hK (NNReal.coe_pos.2 (tsub_pos_of_lt ht))
    rw [lt_div_iff₀ hσ, mul_comm] at h1
    exact (Real.lt_log_iff_exp_lt hK).1 h1
  · intro a _ b _ hab
    rw [hb]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (bdAt_mono hr hσ hK hab) hσ.le)
  · rw [hb]
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_bdAt hr hσ hK))).continuousOn
  · ext s
    rw [mem_waitRegion_iff hB hr hσ hK hT, boundary_eq hB hr hσ hK, tsub_zero, mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩
      rw [lt_div_iff₀ hσ, mul_comm] at h2
      exact (Real.lt_log_iff_exp_lt h1).1 h2
    · intro h1
      have h2 : 0 < s := (Real.exp_pos _).trans h1
      refine ⟨h2, ?_⟩
      rw [lt_div_iff₀ hσ, mul_comm]
      exact (Real.lt_log_iff_exp_lt h2).2 h1

/-- **(a) When `k` dates lose nothing.** Let `r` be any real number and `σ, K, T, s > 0`.
For `k = 1` the only schedule is `{T}`, both best values are the European value, and
`D_1 = P_1` vanishes if and only if `r ≤ 0`. For every `k ≥ 1`, `0 ≤ D_k ≤ P_k`. For every `k ≥ 2`,
each of `D_k = 0` and `P_k = 0` holds if and only if `r ≤ 0` or immediate exercise is optimal at
inception. In every other case, that is for `k ≥ 2`, `r > 0` and `A > g(s)`, one has
`0 < D_k ≤ P_k`. -/
theorem zero_loss_classification {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) (s : ℝ) (hs : 0 < s) :
    (∀ τ : Fin 1 → Ω → ℝ≥0, Adaptive P B T 1 τ ↔ ∀ i ω, τ i ω = T) ∧
    adaptLoss P B r σ K T 1 s = american P B r σ K T s - gain P B r σ K s (fun _ => T) ∧
    presetLoss P B r σ K T 1 s = american P B r σ K T s - gain P B r σ K s (fun _ => T) ∧
    (adaptLoss P B r σ K T 1 s = 0 ↔ r ≤ 0) ∧
    (∀ k : ℕ, 1 ≤ k → 0 ≤ adaptLoss P B r σ K T k s ∧
      adaptLoss P B r σ K T k s ≤ presetLoss P B r σ K T k s) ∧
    (∀ k : ℕ, 2 ≤ k →
      (adaptLoss P B r σ K T k s = 0 ↔ r ≤ 0 ∨ american P B r σ K T s = putPay K s) ∧
      (presetLoss P B r σ K T k s = 0 ↔ r ≤ 0 ∨ american P B r σ K T s = putPay K s) ∧
      (0 < r → putPay K s < american P B r σ K T s →
        0 < adaptLoss P B r σ K T k s ∧
        adaptLoss P B r σ K T k s ≤ presetLoss P B r σ K T k s)) := by
  have hP := brownian_prob hB
  have hone : ∀ τ : Fin 1 → Ω → ℝ≥0, Adaptive P B T 1 τ ↔ ∀ i ω, τ i ω = T := by
    intro τ
    refine ⟨fun h i => h.last i (by omega), fun h => ?_⟩
    have e : τ = fun _ _ => T := by funext i ω; exact h i ω
    rw [e]
    have h2 := (preset_two (P := P) (B := B) (T := T) (k := 1) T le_rfl fun _ => rfl).1
    simpa only [ite_self] using h2
  have hpre : Preset P B T 1 = Adaptive P B T 1 := by
    funext τ
    refine propext ⟨fun h => h.1, fun h => ⟨h, fun i => ⟨T, (hone τ).1 h i⟩⟩⟩
  have hbest : bestValue P B r σ K s (Adaptive P B T 1) = gain P B r σ K s fun _ => T := by
    obtain ⟨τ, θ, h1, h2, -, -, h4⟩ := exists_optimal (r := r) hB hσ hK hs T 0
    rw [bestValue_adaptive hB hσ hK hs, ← h4]
    unfold gain
    refine integral_congr_ae ?_
    filter_upwards [h2.2] with ω ⟨i, hi⟩
    rw [hi, (hone τ).1 h1 i ω]
  have hD1 : adaptLoss P B r σ K T 1 s = american P B r σ K T s - gain P B r σ K s fun _ => T := by
    unfold adaptLoss; rw [hbest]
  have hP1 : presetLoss P B r σ K T 1 s = american P B r σ K T s - gain P B r σ K s fun _ => T := by
    unfold presetLoss; rw [hpre, hbest]
  have hord : ∀ k : ℕ, 1 ≤ k → 0 ≤ adaptLoss P B r σ K T k s ∧
      adaptLoss P B r σ K T k s ≤ presetLoss P B r σ K T k s := fun k hk =>
    ⟨adaptLoss_nonneg hB hσ hK hs hk, adaptLoss_le_presetLoss hB hσ hK hs hk⟩
  have hzero : r ≤ 0 → ∀ k : ℕ, 1 ≤ k → presetLoss P B r σ K T k s = 0 := fun hr k hk =>
    presetLoss_eq_zero_of_nonpos hB hr hσ hK hs hk
  have hpos : ∀ k : ℕ, 2 ≤ k → 0 < r → putPay K s < american P B r σ K T s →
      0 < adaptLoss P B r σ K T k s := by
    intro k hk hr hw
    have h1 := (putPay_lt_american_iff hB hr hσ hK hs hT).1 hw
    exact (lossN_pos hr hσ hK (NNReal.coe_pos.2 hT) h1 k).trans_le
      (lossN_le_adaptLoss hB hr.le hσ hK hs (by omega))
  have hle : ∀ k : ℕ, 2 ≤ k → r ≤ 0 ∨ american P B r σ K T s = putPay K s →
      presetLoss P B r σ K T k s = 0 := by
    rintro k hk (hr | he)
    · exact hzero hr k (by omega)
    · have h1 := presetLoss_le (r := r) (T := T) hB hσ hK hs hk
      have h2 := hord k (by omega)
      rw [he, sub_self] at h1
      linarith [h2.1, h2.2]
  have hcase : ¬ (r ≤ 0 ∨ american P B r σ K T s = putPay K s) →
      0 < r ∧ putPay K s < american P B r σ K T s := by
    intro h
    push Not at h
    refine ⟨h.1, lt_of_le_of_ne ?_ (Ne.symm h.2)⟩
    have h1 := gain_le_american (P := P) (B := B) (r := r) (σ := σ) (T := T) h.1.le hK.le hs
      (isStop_const P B 0) fun _ => zero_le
    rwa [gain_zero hB] at h1
  refine ⟨hone, hD1, hP1, ⟨fun h => ?_, fun hr => ?_⟩, hord, fun k hk => ⟨⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, hle k hk⟩, fun hr hw => ⟨hpos k hk hr hw, (hord k (by omega)).2⟩⟩⟩
  · by_contra hr
    push Not at hr
    have h1 := cont_zero_lt_val hr hσ hK (NNReal.coe_pos.2 hT) (Real.log s / σ)
    rw [adaptLoss_eq hB hr.le hσ hK hs (m := 0)] at h
    linarith
  · have h1 := hord 1 le_rfl
    rw [hzero hr 1 le_rfl] at h1
    exact le_antisymm h1.2 h1.1
  · by_contra hcon
    obtain ⟨h1, h2⟩ := hcase hcon
    exact (hpos k hk h1 h2).ne' h
  · have h1 := hord k (by omega)
    rw [hle k hk h] at h1
    exact le_antisymm h1.2 h1.1
  · by_contra hcon
    obtain ⟨h1, h2⟩ := hcase hcon
    have h3 := hpos k hk h1 h2
    linarith [(hord k (by omega)).2]

/-- **(b) An optimal policy exists and is Markov.** For every real `r`, all `σ, K, T, s > 0` and
every `k ≥ 1`, the supremum defining `D_k(s)` over all `k`-date adaptive schedules and all their
exercise times is attained by a Markov policy. -/
theorem markov_policy_optimal {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (τ : Fin k → Ω → ℝ≥0) (θ : Ω → ℝ≥0),
      Adaptive P B T k τ ∧ IsExercise P B τ θ ∧ IsMarkovPolicy B r σ s τ θ ∧
      gain P B r σ K s θ = bestValue P B r σ K s (Adaptive P B T k) ∧
      ∀ (τ' : Fin k → Ω → ℝ≥0) (θ' : Ω → ℝ≥0), Adaptive P B T k τ' → IsExercise P B τ' θ' →
        gain P B r σ K s θ' ≤ gain P B r σ K s θ := by
  have _ := hT
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨τ, θ, h1, h2, h3, -, h4⟩ := exists_optimal (r := r) hB hσ hK hs T m
  refine ⟨τ, θ, h1, h2, h3, ?_, fun τ' θ' h5 h6 => ?_⟩
  · rw [bestValue_adaptive hB hσ hK hs, h4]
  · rw [h4]; exact adaptive_le_cont hB hσ hK hs h5 h6

/-- **(c) The exact rate of the adaptive loss.** Let `r > 0` and `σ, K, T > 0`. On every compact
subset `J` of the strict continuation region, `log (K / D_k(s)) / √k` tends to `1 / √8` as
`k → ∞`, uniformly for `s ∈ J`. The limit is not uniform on the whole region. For each fixed
`k ≥ 2`, `D_k(s) → 0` as `s` decreases to `b(0)` and as `s → ∞`. -/
theorem adaptive_rate {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) :
    (∀ J : Set ℝ, IsCompact J → J ⊆ waitRegion P B r σ K T →
      TendstoUniformlyOn
        (fun (k : ℕ) (s : ℝ) => Real.log (K / adaptLoss P B r σ K T k s) / Real.sqrt (k : ℝ))
        (fun _ => 1 / Real.sqrt 8) atTop J) ∧
    ¬ TendstoUniformlyOn
        (fun (k : ℕ) (s : ℝ) => Real.log (K / adaptLoss P B r σ K T k s) / Real.sqrt (k : ℝ))
        (fun _ => 1 / Real.sqrt 8) atTop (waitRegion P B r σ K T) ∧
    (∀ k : ℕ, 2 ≤ k →
      Tendsto (adaptLoss P B r σ K T k) (𝓝[>] (boundary P B r σ K T 0)) (𝓝 0) ∧
      Tendsto (adaptLoss P B r σ K T k) atTop (𝓝 0)) := by
  refine ⟨fun J hJ hsub => rate_uniform hB hr hσ hK hT hJ fun s hs =>
    (mem_waitRegion_iff hB hr hσ hK hT).1 (hsub hs), not_rate_uniform hB hr hσ hK hT, fun k hk =>
    ⟨tendsto_adaptLoss_boundary hB hr hσ hK hT hk, tendsto_adaptLoss_atTop hB hr hσ hK hk⟩⟩

/-- **(d) The lower bound for every schedule.** Let `r > 0`, `σ, K, T > 0`, `J` compact and
`0 < δ < 1`. There is `Λ₀`, depending only on `r, σ, K, T, J, δ`, with the following property for
every Brownian motion for which `J` lies in the strict continuation region. For all `s ∈ J`,
`k ≥ 1` and `Λ ≥ Λ₀`, if some `k`-date adaptive schedule with some exercise time loses at most
`K e^{-Λ}`, then `k ≥ (8 - δ) Λ ^ 2`. -/
theorem schedule_lower_bound (r σ K : ℝ) (T : ℝ≥0) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) (J : Set ℝ) (hJ : IsCompact J) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ Λ₀ : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → J ⊆ waitRegion P B r σ K T →
      ∀ s ∈ J, ∀ k : ℕ, 1 ≤ k → ∀ Λ : ℝ, Λ₀ ≤ Λ →
      ∀ (τ : Fin k → Ω → ℝ≥0) (θ : Ω → ℝ≥0), Adaptive P B T k τ → IsExercise P B τ θ →
        american P B r σ K T s - gain P B r σ K s θ ≤ K * Real.exp (-Λ) →
        (8 - δ) * Λ ^ 2 ≤ (k : ℝ) := by
  by_cases hsub : ∀ s ∈ J, 0 < s ∧ bd r σ K T < Real.log s / σ
  · obtain ⟨lo, hi, hlo, hb⟩ := exists_log_bounds hJ hsub
    obtain ⟨Λ₀, -, h⟩ := dates_lower.{u} hr hσ hK hT hlo (hi := hi) hδ hδ'
    refine ⟨Λ₀, fun Ω _ P B hB _ s hs k hk Λ hΛ τ θ hτ hθ hloss => ?_⟩
    exact h Ω P B hB s (hsub s hs).1 (hb s hs).1 (hb s hs).2 k hk Λ hΛ
      ((adaptLoss_le_loss hB hσ hK (hsub s hs).1 hk hτ hθ).trans hloss)
  · refine ⟨0, fun Ω _ P B hB hJw => ?_⟩
    exact absurd (fun s hs => (mem_waitRegion_iff hB hr hσ hK hT).1 (hJw hs)) hsub

/-- **(e) An explicit rule attains the rate.** Let `r > 0`, `σ, K, T > 0` and `0 < ε < 1`. There are
`ζ ∈ (0, 1/8]` and a sequence `ξ_n ∈ (0, 1)`, depending only on `r, σ, K, T, ε`, such that for every
compact `J` there is `k₀` with the following property for every Brownian motion for which `J` lies
in the strict continuation region. At each `t < T` and distance `y > 0` the set of allowed gaps has
a largest element, for every parameter `ξ_n`. For every `s ∈ J` and `k ≥ 2` the dates
`τ_1, ..., τ_k` of the rule form an adaptive schedule. The rule exercises at the first of
`τ_1, ..., τ_(k-1)` at which the price is at or below the boundary, and at `τ_(k-1)` if there is
none. This is an exercise time for the schedule, and together they are a Markov policy. For `k ≥ k₀` its loss is at most
`K exp (-(1 - ε) √(k / 8))`. -/
theorem explicit_rule_attains_rate (r σ K : ℝ) (T : ℝ≥0) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 / 8 ∧ ∃ ξ : ℕ → ℝ, (∀ n, 0 < ξ n ∧ ξ n < 1) ∧
      ∀ J : Set ℝ, IsCompact J → ∃ k₀ : ℕ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsBrownianReal B P → J ⊆ waitRegion P B r σ K T →
        (∀ (n : ℕ) (t : ℝ≥0) (y : ℝ), t < T → 0 < y →
          IsGreatest (ruleGaps P B r σ K T ζ (ξ n) t y)
            (sSup (ruleGaps P B r σ K T ζ (ξ n) t y))) ∧
        ∀ s ∈ J, ∀ k : ℕ, 2 ≤ k →
          Adaptive P B T k (fun i ω => ruleDate P B r σ K T s ζ ξ k (i.val + 1) ω) ∧
          IsExercise P B (fun (i : Fin k) ω => ruleDate P B r σ K T s ζ ξ k (i.val + 1) ω)
            (ruleExercise P B r σ K T s ζ ξ k) ∧
          IsMarkovPolicy B r σ s
            (fun (i : Fin k) ω => ruleDate P B r σ K T s ζ ξ k (i.val + 1) ω)
            (ruleExercise P B r σ K T s ζ ξ k) ∧
          (k₀ ≤ k →
            american P B r σ K T s - gain P B r σ K s (ruleExercise P B r σ K T s ζ ξ k) ≤
              K * Real.exp (-((1 - ε) * Real.sqrt ((k : ℝ) / 8)))) := by
  obtain ⟨ζ, hζ, hζ', ξ, hξ, h⟩ := exists_rule.{u} hr hσ hK T hε hε'
  refine ⟨ζ, hζ, hζ', ξ, hξ, fun J hJ => ?_⟩
  by_cases hsub : ∀ s ∈ J, 0 < s ∧ bd r σ K T < Real.log s / σ
  · obtain ⟨lo, hi, -, hb⟩ := exists_log_bounds hJ hsub
    obtain ⟨k₀, hk₀⟩ := h hi
    refine ⟨k₀, fun Ω _ P B hB _ => ⟨fun n t y ht hy =>
      ruleGaps_greatest hB hr hσ hK hζ.le (hξ n).1.le ht.le hy.le, fun s hs k hk => ?_⟩⟩
    obtain ⟨h1, h2, h3⟩ := rule_policy (T := T) hB hr hσ hK hζ.le (fun n => (hξ n).1.le) s hk
    exact ⟨h1, h2, h3, fun hkk =>
      hk₀ Ω P B hB s (hsub s hs).1 (hsub s hs).2 (hb s hs).2 k hk hkk⟩
  · refine ⟨0, fun Ω _ P B hB hJw => ?_⟩
    exact absurd (fun s hs => (mem_waitRegion_iff hB hr hσ hK hT).1 (hJw hs)) hsub

/-- **(f) Dates needed for a given accuracy.** Let `r > 0` and `σ, K, T > 0`. For every `s` in the
strict continuation region and every `0 < ε < 1` some `k ≥ 1` has `D_k(s) ≤ ε K`, so the least such
`k`, `N(ε)`, is finite. On every compact subset of the region, `N(ε) / log² (1 / ε)` tends to `8`
as `ε` decreases to `0`, uniformly in `s`. -/
theorem dates_needed {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) :
    (∀ s ∈ waitRegion P B r σ K T, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ k : ℕ, 1 ≤ k ∧ adaptLoss P B r σ K T k s ≤ ε * K) ∧
    (∀ J : Set ℝ, IsCompact J → J ⊆ waitRegion P B r σ K T →
      TendstoUniformlyOn
        (fun (ε : ℝ) (s : ℝ) => (datesNeeded P B r σ K T s ε : ℝ) / Real.log (1 / ε) ^ 2)
        (fun _ => 8) (𝓝[>] 0) J) := by
  refine ⟨fun s hs ε hε hε' => ?_, fun J hJ hsub => dates_uniform hB hr hσ hK hT hJ fun s hs =>
    (mem_waitRegion_iff hB hr hσ hK hT).1 (hsub hs)⟩
  obtain ⟨hs0, hsb⟩ := (mem_waitRegion_iff hB hr hσ hK hT).1 hs
  obtain ⟨k₀, hk₀, h⟩ := adaptLoss_upper.{u} hr hσ hK T (Real.log s / σ) (ε := 1 / 2) (by norm_num)
    (by norm_num)
  have _ := hε'
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = max k₀ ⌈8 * Real.log (1 / ε) ^ 2 / (1 - 1 / 2 : ℝ) ^ 2⌉₊ := ⟨_, rfl⟩
  have hk1 : k₀ ≤ k := hk ▸ le_max_left _ _
  have hk2 : 8 * Real.log (1 / ε) ^ 2 / (1 - 1 / 2 : ℝ) ^ 2 ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk ▸ le_max_right _ _)
  refine ⟨k, by omega, (h Ω P B hB s hs0 hsb le_rfl k hk1).trans ?_⟩
  have h1 := exp_le_of_dates (by norm_num : (0 : ℝ) < 1 - 1 / 2) hk2
  have e : Real.exp (-Real.log (1 / ε)) = ε := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  rw [e] at h1
  rw [mul_comm ε K]
  exact mul_le_mul_of_nonneg_left h1 hK.le

/-- **(g) Dates fixed in advance.** Let `r > 0` and `σ, K, T, s > 0`. There are positive constants
`c, c', C'`, depending only on `r, σ, K, T, s`, such that for every Brownian motion for which `s`
lies in the strict continuation region, `c / k ≤ P_k(s) ≤ r K T / k` for every `k ≥ 1`. For every
`0 < ε < 1` some `k ≥ 1` has `P_k(s) ≤ ε K`, and the least such `k` lies between `c' / ε` and
`C' / ε`. -/
theorem preset_order (r σ K : ℝ) (T : ℝ≥0) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T)
    (s : ℝ) (hs : 0 < s) :
    ∃ c c' C' : ℝ, 0 < c ∧ 0 < c' ∧ 0 < C' ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsBrownianReal B P → putPay K s < american P B r σ K T s →
        (∀ k : ℕ, 1 ≤ k → c / (k : ℝ) ≤ presetLoss P B r σ K T k s ∧
          presetLoss P B r σ K T k s ≤ r * K * (T : ℝ) / (k : ℝ)) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 →
          (∃ k : ℕ, 1 ≤ k ∧ presetLoss P B r σ K T k s ≤ ε * K) ∧
          c' / ε ≤ (presetDatesNeeded P B r σ K T s ε : ℝ) ∧
          (presetDatesNeeded P B r σ K T s ε : ℝ) ≤ C' / ε) := by
  by_cases hx : bd r σ K T < Real.log s / σ
  swap
  · refine ⟨1, 1, 1, one_pos, one_pos, one_pos, fun Ω _ P B hB hw => ?_⟩
    exact absurd ((putPay_lt_american_iff hB hr hσ hK hs hT).1 hw) hx
  obtain ⟨c, hc, h⟩ := exists_presetLoss_ge.{u} hr hσ hK hT hs hx
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  refine ⟨c, c / K, r * T + 2, hc, by positivity, by positivity, fun Ω _ P B hB _ => ?_⟩
  have hbd : ∀ k : ℕ, 1 ≤ k → c / (k : ℝ) ≤ presetLoss P B r σ K T k s ∧
      presetLoss P B r σ K T k s ≤ r * K * (T : ℝ) / (k : ℝ) := fun k hk =>
    ⟨h Ω P B hB k hk, presetLoss_le_div hB hr.le hσ hK hs hk⟩
  refine ⟨hbd, fun ε hε hε' => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈r * T / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hn1 : r * T / ε ≤ n := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (r * T / ε)]
  have hn2 : (n : ℝ) ≤ r * T / ε + 2 := by
    rw [hn]; push_cast
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ r * T / ε)).le]
  have hn0 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hmem : n ∈ {k : ℕ | 1 ≤ k ∧ presetLoss P B r σ K T k s ≤ ε * K} := by
    refine ⟨hn0, (hbd n hn0).2.trans ?_⟩
    rw [div_le_iff₀ hε] at hn1
    rw [div_le_iff₀ hnpos]
    calc r * K * T = K * (r * T) := by ring
      _ ≤ K * (n * ε) := by gcongr
      _ = ε * K * n := by ring
  refine ⟨⟨n, hmem⟩, ?_, ?_⟩
  · have hN : presetDatesNeeded P B r σ K T s ε ∈
        {k : ℕ | 1 ≤ k ∧ presetLoss P B r σ K T k s ≤ ε * K} := Nat.sInf_mem ⟨n, hmem⟩
    have hNpos : (0 : ℝ) < presetDatesNeeded P B r σ K T s ε := by exact_mod_cast hN.1
    have h1 := (hbd _ hN.1).1.trans hN.2
    rw [div_le_iff₀ hNpos] at h1
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  · have h1 : (presetDatesNeeded P B r σ K T s ε : ℝ) ≤ n := by exact_mod_cast Nat.sInf_le hmem
    refine h1.trans (hn2.trans ?_)
    rw [add_div]
    have : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
    linarith

/-- **Main theorem.** Let `r` be any real number and `σ, K, T > 0`.
(1) For every `k ≥ 2` and `s > 0`, the least loss `D_k(s)` with `k` dates chosen one at a time is
zero if and only if `r ≤ 0` or immediate exercise is optimal at inception.
(2) If `r > 0`, then on every compact set `J` of starting prices `s > 0` with `A > g(s)`,
`log (K / D_k(s)) / √k` tends to `1 / √8` uniformly, that is `D_k = K exp (-(1 + o(1)) √(k / 8))`.
(3) If `r > 0`, `s > 0` and `A > g(s)`, the least loss `P_k(s)` with `k` dates fixed in advance lies
between two positive multiples of `1 / k`, for every `k ≥ 1`. -/
theorem adaptive_calendar_loss {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0) (hσ : 0 < σ) (hK : 0 < K)
    (hT : 0 < T) :
    (∀ k : ℕ, 2 ≤ k → ∀ s : ℝ, 0 < s →
      (adaptLoss P B r σ K T k s = 0 ↔ r ≤ 0 ∨ american P B r σ K T s = putPay K s)) ∧
    (0 < r → ∀ J : Set ℝ, IsCompact J →
      J ⊆ {s : ℝ | 0 < s ∧ putPay K s < american P B r σ K T s} →
      TendstoUniformlyOn
        (fun (k : ℕ) (s : ℝ) => Real.log (K / adaptLoss P B r σ K T k s) / Real.sqrt (k : ℝ))
        (fun _ => 1 / Real.sqrt 8) atTop J) ∧
    (0 < r → ∀ s : ℝ, 0 < s → putPay K s < american P B r σ K T s →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        c / (k : ℝ) ≤ presetLoss P B r σ K T k s ∧
        presetLoss P B r σ K T k s ≤ C / (k : ℝ)) := by
  refine ⟨fun k hk s hs => ?_, fun hr J hJ hsub => (adaptive_rate P B hB r σ K T hr hσ hK hT).1 J hJ
    hsub, fun hr s hs hw => ?_⟩
  · exact ((zero_loss_classification P B hB r σ K T hσ hK hT s hs).2.2.2.2.2 k hk).1
  · obtain ⟨c, c', C', hc, _, _, h⟩ := preset_order.{u} r σ K T hr hσ hK hT s hs
    exact ⟨c, r * K * T, hc, mul_pos (mul_pos hr hK) (NNReal.coe_pos.2 hT), (h Ω P B hB hw).1⟩

end BlackScholesAmericanPutSharpCalendar
