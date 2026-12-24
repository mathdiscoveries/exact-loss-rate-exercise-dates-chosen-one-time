/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.RuleValue
public import BlackScholesAmericanPutSharpCalendar.AmericanValue
public import BlackScholesAmericanPutSharpCalendar.RuleConst

/-!
# The recursion for the loss of the explicit rule

Let `r, σ, K > 0`, `0 < η < 1 / 4`, `0 < ζ ≤ 1 / 8`, and let `ξ > 0` be small. Let `t ≤ T` be
the time to go, `y` the distance to the boundary and `β = ruleBeta r σ η`. Suppose the loss still to come
lies between `0` and `val` and is at most `C e^{-β (T - t)} √(max y 0)`, with `C ≥ 0`. One step of the rule
from a point with `y > 0` replaces `C` in this bound by
`C' = C (1 - (1 - η) ξ / 8) + Γ exp (-(1 - 2 ζ)² / (2 ξ))`. Iterating it bounds the loss of the rule for
starting prices above the boundary and `k ≥ 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {r σ K : ℝ}

/-- The cost of the gap chosen by the rule, without slack in the exponent. -/
lemma rule_cost_le_sharp (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T ζ ξ t h x : ℝ} (hζ : 0 < ζ)
    (hζ' : ζ ≤ 1 / 8) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hω : |drift r σ| * √T * √ξ ≤ ζ) (htT : t ≤ T)
    (hh : 0 ≤ h) (hht : h ≤ t) (hx : bd r σ K t < x) (hhξ : h ≤ ξ * (x - bd r σ K t) ^ 2)
    (hbd : bd r σ K (t - h) - bd r σ K t ≤ ζ * (x - bd r σ K t)) :
    cost r σ K t h x ≤
      K * r * (T + 1) * Real.exp (-((1 - 2 * ζ) ^ 2 / (2 * ξ))) * √(x - bd r σ K t) := by
  have hc : Continuous fun κ : ℝ =>
      K * r * (T + 1) * Real.exp (-((1 - 2 * ζ - κ) ^ 2 / (2 * ξ))) * √(x - bd r σ K t) := by
    fun_prop
  have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [sub_zero] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with κ hκ
  exact rule_cost_le_slack hr hσ hK hζ hκ.1 (by linarith [hκ.2]) hξ hξ1 hω htT hh hht hx hhξ hbd

/-- The gap of the rule is positive before the expiry and strictly above the boundary. -/
lemma ruleGap_pos {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ ξ : ℝ} (hζ : 0 < ζ)
    (hξ : 0 < ξ) {t : ℝ≥0} (ht : t < T) {y : ℝ} (hy : 0 < y) :
    0 < sSup (ruleGaps P B r σ K T ζ ξ t y) := by
  have hg := ruleGaps_greatest (T := T) hB hr hσ hK hζ.le hξ.le ht.le hy.le
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [h0] at hg
  rcases ruleGaps_maximal hB hr hσ hK hg with h | h | h
  · rw [add_zero] at h; exact ht.ne h
  · have : 0 < ξ * y ^ 2 := by positivity
    rw [NNReal.coe_zero] at h; exact this.ne h
  · have : 0 < ζ * y := by positivity
    rw [add_zero, sub_self] at h; exact this.ne h

/-- The rate `β = 2 c / y₀` of the time weight, where `c = max 1 |r / σ - σ / 2|` and
`y₀ = η / (16 c)`. -/
def ruleBeta (r σ η : ℝ) : ℝ := 32 * max 1 |drift r σ| ^ 2 / η

/-- **One step of the rule, and its iteration.** Let `r, σ, K, T > 0`, `0 < η < 1 / 4` and
`0 < ζ ≤ 1 / 8`, and put `β = ruleBeta r σ η`. There are `x₀ ∈ (0, 1)` and `Γ > 0`, depending only on
these numbers, with two properties for all parameters `0 < ξ ≤ x₀`. The first is the one-step bound, for
`C ≥ 0` and points above the boundary. Here `t` is the time to expiry and `x` the price in logarithmic
coordinates. The function `l` is any bound for the loss still to come at the next date that lies between
`0` and `val` and is at most `C e^{-β (T - t)}` times the square root of the distance to the boundary (`0`
below the boundary). The gap `h` is the gap of the rule, that is, an allowed gap for which one of the
three constraints is an equality. The second bounds the loss of the rule itself, for nonnegative
constants `C n` that satisfy the initial bound and the recursion below, for every Brownian motion, every
price above the boundary and every `k ≥ 2`. -/
theorem rule_recursion (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (T : ℝ≥0) {η ζ : ℝ} (hη : 0 < η)
    (hη' : η < 1 / 4) (hζ : 0 < ζ) (hζ' : ζ ≤ 1 / 8) :
    ∃ x₀ Γ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧ 0 < Γ ∧
      (∀ ξ : ℝ, 0 < ξ → ξ ≤ x₀ → ∀ C : ℝ, 0 ≤ C → ∀ l : ℝ → ℝ → ℝ,
        (∀ t x : ℝ, 0 ≤ t → t ≤ T → 0 ≤ l t x ∧ l t x ≤ val r σ K t x ∧
          l t x ≤ C * Real.exp (-(ruleBeta r σ η * (T - t))) * √(max (x - bd r σ K t) 0)) →
        ∀ t h x : ℝ, t ≤ T → 0 ≤ h → h ≤ t → bd r σ K t < x →
          h ≤ ξ * (x - bd r σ K t) ^ 2 →
          bd r σ K (t - h) - bd r σ K t ≤ ζ * (x - bd r σ K t) →
          (h = t ∨ h = ξ * (x - bd r σ K t) ^ 2 ∨
            bd r σ K (t - h) - bd r σ K t = ζ * (x - bd r σ K t)) →
          cost r σ K t h x + evo (drift r σ) r h (l (t - h)) x ≤
            (C * (1 - (1 - η) * ξ / 8) + Γ * Real.exp (-((1 - 2 * ζ) ^ 2 / (2 * ξ)))) *
              Real.exp (-(ruleBeta r σ η * (T - t))) * √(x - bd r σ K t)) ∧
      ∀ (ξ C : ℕ → ℝ), (∀ n, 0 < ξ n ∧ ξ n ≤ x₀) → (∀ n, 0 ≤ C n) →
        K * (σ + σ * Real.exp σ + 1) * Real.exp (ruleBeta r σ η * T) ≤ C 0 →
        (∀ n, C n * (1 - (1 - η) * ξ (n + 1) / 8) +
          Γ * Real.exp (-((1 - 2 * ζ) ^ 2 / (2 * ξ (n + 1)))) ≤ C (n + 1)) →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
          IsBrownianReal B P → ∀ s : ℝ, 0 < s → 0 < logDist P B r σ K T 0 s → ∀ k : ℕ, 2 ≤ k →
          american P B r σ K T s - gain P B r σ K s (ruleExercise P B r σ K T s ζ ξ k) ≤
            C (k - 1) * √(logDist P B r σ K T 0 s) := by
  set β := ruleBeta r σ η with hβ
  have hβ0 : 0 ≤ β := by rw [hβ, ruleBeta]; positivity
  set η₁ := η / 16 with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  have hββ : drift r σ ^ 2 / (8 * η₁) ≤ β := by
    have h1 : drift r σ ^ 2 ≤ max 1 |drift r σ| ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    rw [hβ, ruleBeta, hη₁, div_le_div_iff₀ (by positivity) hη]
    nlinarith [sq_nonneg (max 1 |drift r σ|), mul_le_mul_of_nonneg_right h1 hη.le,
      mul_nonneg (sq_nonneg (max 1 |drift r σ|)) hη.le]
  set M := |drift r σ| * √(T : ℝ) with hM
  have hc1 : Tendsto (fun x : ℝ => M * √x) (𝓝 0) (𝓝 0) := by
    have := (by fun_prop : Continuous fun x : ℝ => M * √x).tendsto 0; simpa using this
  have hc2 : Tendsto (fun x : ℝ => (M ^ 2 / 16 + 3 / 16) * (M * √x) +
      (8 * M ^ 2 + 12) * (M * √x) ^ 2 + mom4 * x) (𝓝 0) (𝓝 0) := by
    have := (by fun_prop : Continuous fun x : ℝ => (M ^ 2 / 16 + 3 / 16) * (M * √x) +
      (8 * M ^ 2 + 12) * (M * √x) ^ 2 + mom4 * x).tendsto 0
    simpa using this
  have hev := (hc1.eventually (gt_mem_nhds (by positivity : 0 < ζ / 4))).and
    (hc2.eventually (gt_mem_nhds hη₁0))
  obtain ⟨x₁, hx₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hsmall : ∀ ξ : ℝ, 0 < ξ → ξ ≤ min (x₁ / 2) ζ → ξ ≤ ζ ∧ M * √ξ ≤ ζ / 4 ∧
      (M ^ 2 / 16 + 3 / 16) * (M * √ξ) + (8 * M ^ 2 + 12) * (M * √ξ) ^ 2 + mom4 * ξ ≤ η₁ := by
    intro ξ h1 h2
    have h3 := hball (y := ξ) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos h1]
      linarith [h2.trans (min_le_left _ _)])
    exact ⟨h2.trans (min_le_right _ _), h3.1.le, h3.2.le⟩
  set G := K * r * ((T : ℝ) + 1) with hG
  have hG0 : 0 < G := by positivity
  have hexp : ∀ t : ℝ, Real.exp (-(β * (T - t))) = Real.exp (-(β * T)) * Real.exp (β * t) :=
    fun t => by rw [← Real.exp_add]; ring_nf
  have one : ∀ ξ : ℝ, 0 < ξ → ξ ≤ min (x₁ / 2) ζ → ∀ C : ℝ, 0 ≤ C → ∀ l : ℝ → ℝ → ℝ,
      (∀ t x : ℝ, 0 ≤ t → t ≤ T → 0 ≤ l t x ∧ l t x ≤ val r σ K t x ∧
        l t x ≤ C * Real.exp (-(β * (T - t))) * √(max (x - bd r σ K t) 0)) →
      ∀ t h x : ℝ, t ≤ T → 0 ≤ h → h ≤ t → bd r σ K t < x →
        h ≤ ξ * (x - bd r σ K t) ^ 2 →
        bd r σ K (t - h) - bd r σ K t ≤ ζ * (x - bd r σ K t) →
        (h = t ∨ h = ξ * (x - bd r σ K t) ^ 2 ∨
          bd r σ K (t - h) - bd r σ K t = ζ * (x - bd r σ K t)) →
        cost r σ K t h x + evo (drift r σ) r h (l (t - h)) x ≤
          (C * (1 - (1 - η) * ξ / 8) +
            G * Real.exp (β * T) * Real.exp (-((1 - 2 * ζ) ^ 2 / (2 * ξ)))) *
            Real.exp (-(β * (T - t))) * √(x - bd r σ K t) := by
    intro ξ hξ hξ' C hC l hl t h x htT hh hht hx hhξ hbd hmax
    obtain ⟨h1, h2, h3⟩ := hsmall ξ hξ hξ'
    have hC1 : 0 ≤ C * Real.exp (-(β * T)) := by positivity
    have h4 := rule_cost_le_sharp (T := T) hr hσ hK hζ hζ' hξ (by linarith) (by linarith) htT hh hht
      hx hhξ hbd
    have h5 := rule_contract hr hσ hK hζ hζ' hξ h1 hη₁0 (by linarith) hββ hC1 h2 h3 htT hh hht hx
      hhξ hbd hmax
    have h6 : evo (drift r σ) r h (l (t - h)) x ≤
        evo (drift r σ) r h (rootMaj r σ K β (C * Real.exp (-(β * T))) (t - h)) x := by
      refine evo_mono' (adm_rootMaj hr hσ hK hC1 _ _)
        (fun y => (hl (t - h) y (by linarith) (by linarith)).1) fun y => ?_
      obtain ⟨-, h7, h8⟩ := hl (t - h) y (by linarith) (by linarith)
      refine le_min h7 (h8.trans (le_of_eq ?_))
      rw [hexp]; ring
    have h9 : 1 ≤ Real.exp (β * t) := Real.one_le_exp (mul_nonneg hβ0 (hh.trans hht))
    have hs := Real.sqrt_nonneg (x - bd r σ K t)
    set D := Real.exp (-((1 - 2 * ζ) ^ 2 / (2 * ξ)))
    have hD : 0 < D := Real.exp_pos _
    have h10 : G * D * √(x - bd r σ K t) ≤ G * D * Real.exp (β * t) * √(x - bd r σ K t) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h9) hs
    have h11 : Real.exp (β * T) * Real.exp (-(β * T)) = 1 := by rw [← Real.exp_add]; simp
    calc _ ≤ G * D * Real.exp (β * t) * √(x - bd r σ K t) +
          C * Real.exp (-(β * T)) * Real.exp (β * t) * (1 - (1 / 8 - 2 * η₁) * ξ) *
            √(x - bd r σ K t) := add_le_add (h4.trans h10) (h6.trans h5)
      _ = (C * (1 - (1 - η) * ξ / 8) * Real.exp (-(β * T)) +
          G * (Real.exp (β * T) * Real.exp (-(β * T))) * D) * Real.exp (β * t) *
            √(x - bd r σ K t) := by rw [h11, hη₁]; ring
      _ = _ := by rw [hexp]; ring
  refine ⟨min (x₁ / 2) ζ, G * Real.exp (β * T), lt_min (by positivity) hζ,
    (min_le_right _ _).trans_lt (by linarith), by positivity, one, ?_⟩
  intro ξ C hξ hC hC0 hrec Ω _ P B hB s hs hy k hk
  have e : s = Real.exp (σ * (Real.log s / σ)) := by
    rw [show σ * (Real.log s / σ) = Real.log s by field_simp, Real.exp_log hs]
  have hld : logDist P B r σ K T 0 s = Real.log s / σ - bd r σ K T := by
    have h := logDist_exp (T := T) hB hr hσ hK 0 (Real.log s / σ)
    rw [← e, bdAt_eq (zero_le (a := T))] at h
    simpa using h
  rw [hld] at hy ⊢
  have hC1 : ∀ n, 0 ≤ C n * Real.exp (-(β * T)) := fun n => mul_nonneg (hC n) (Real.exp_pos _).le
  have h11 : Real.exp (β * T) * Real.exp (-(β * T)) = 1 := by rw [← Real.exp_add]; simp
  have main := rule_loss_le (T := T) (ξ := ξ) (C := fun n => C n * Real.exp (-(β * T))) hB hr hσ hK
    hζ.le (fun n => (hξ n).1.le) hβ0 hC1 ?_ ?_ hs (sub_pos.1 hy) hk
  · rw [american_eq_val hB hr.le hσ hK hs]
    refine main.trans ((min_le_right _ _).trans (le_of_eq ?_))
    rw [max_eq_left hy.le, mul_assoc (C _), mul_comm (Real.exp (-(β * T))), h11, mul_one]
  · have h1 := mul_le_mul_of_nonneg_right hC0 (Real.exp_pos (-(β * T))).le
    rwa [mul_assoc, h11, mul_one] at h1
  · intro n t h x htT hh hht hx hhξ hbd hmax
    refine le_min ?_ ?_
    · have h1 := evo_mono (μ := drift r σ) (r := r) (h := h) (x := x)
        (adm_rootMaj hr hσ hK (hC1 n) β (t - h))
        (adm_val hr.le hσ.le hK.le (t - h)) fun y => rootMaj_le_val _ _ _ _
      unfold cost; linarith
    · have h1 := one (ξ (n + 1)) (hξ _).1 (hξ _).2 (C n) (hC n)
        (rootMaj r σ K β (C n * Real.exp (-(β * T)))) (fun t x h1 h2 =>
          ⟨rootMaj_nonneg hr.le hK.le (hC1 n) _ _ _, rootMaj_le_val _ _ _ _,
            (min_le_right _ _).trans (le_of_eq (by rw [hexp]; ring))⟩) t h x htT hh hht hx hhξ hbd hmax
      refine h1.trans ?_
      rw [max_eq_left (sub_pos.2 hx).le, hexp]
      have h2 := mul_le_mul_of_nonneg_right (hrec n)
        (by positivity : 0 ≤ Real.exp (-(β * T)) * Real.exp (β * t) * √(x - bd r σ K t))
      calc _ = _ := by ring
        _ ≤ _ := h2
        _ = _ := by ring

end BlackScholesAmericanPutSharpCalendar
