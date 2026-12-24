/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.StepConst
public import BlackScholesAmericanPutSharpCalendar.UpperContract

/-!
# The constants of the explicit rule

Let `r, σ, K > 0`. For every `0 < ε < 1` there are parameters `ζ` and `ξ n` of the rule, and constants `C n` that decay like
`exp (-(1 - ε / 2) √(n / 8))`, such that `rootMaj` with constant `C n` bounds the loss still to come
when `n` further dates remain to be picked.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

/-- One step of the rule, with the cost of the gap included. -/
lemma rule_step (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T ζ ξ η C C' t h x : ℝ} (hζ : 0 < ζ)
    (hζ' : ζ ≤ 1 / 8) (hξ : 0 < ξ) (hξζ : ξ ≤ ζ) (hη : 0 < η) (hη' : η ≤ 1 / 16) (hC : 0 ≤ C)
    (hω : |drift r σ| * √T * √ξ ≤ ζ / 4)
    (hsm : ((|drift r σ| * √T) ^ 2 / 16 + 3 / 16) * (|drift r σ| * √T * √ξ) +
      (8 * (|drift r σ| * √T) ^ 2 + 12) * (|drift r σ| * √T * √ξ) ^ 2 + mom4 * ξ ≤ η)
    (hCC : C * (1 - (1 / 8 - 2 * η) * ξ) +
      K * r * (T + 1) * Real.exp (-((1 - 3 * ζ) ^ 2 / (2 * ξ))) ≤ C')
    (htT : t ≤ T) (hh : 0 ≤ h) (hht : h ≤ t) (hx : bd r σ K t < x)
    (hhξ : h ≤ ξ * (x - bd r σ K t) ^ 2)
    (hbd : bd r σ K (t - h) - bd r σ K t ≤ ζ * (x - bd r σ K t))
    (hmax : h = t ∨ h = ξ * (x - bd r σ K t) ^ 2 ∨
      bd r σ K (t - h) - bd r σ K t = ζ * (x - bd r σ K t)) :
    cost r σ K t h x + 𝓔 h (rootMaj r σ K (drift r σ ^ 2 / (8 * η)) C (t - h)) x ≤
      rootMaj r σ K (drift r σ ^ 2 / (8 * η)) C' t x := by
  have hT0 : 0 ≤ T := hh.trans (hht.trans htT)
  refine le_min ?_ ?_
  · have h1 := evo_mono (μ := drift r σ) (r := r) (h := h) (x := x)
      (adm_rootMaj hr hσ hK hC (drift r σ ^ 2 / (8 * η)) (t - h))
      (adm_val hr.le hσ.le hK.le (t - h)) fun y => rootMaj_le_val _ _ _ _
    unfold cost; linarith
  · have h1 := rule_cost_le (T := T) hr hσ hK hζ hζ' hξ (hξζ.trans (by linarith)) (by linarith) htT
      hh hht hx hhξ hbd
    have h2 := rule_contract hr hσ hK hζ hζ' hξ hξζ hη hη' le_rfl hC hω hsm htT hh hht hx hhξ hbd hmax
    rw [max_eq_left (sub_pos.2 hx).le]
    set s := √(x - bd r σ K t)
    set e := Real.exp (drift r σ ^ 2 / (8 * η) * t) with he
    have he1 : 1 ≤ e := Real.one_le_exp (by have := hh.trans hht; positivity)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    set D := K * r * (T + 1) * Real.exp (-((1 - 3 * ζ) ^ 2 / (2 * ξ))) with hD
    have hD0 : 0 ≤ D := by positivity
    have h3 : D * s ≤ D * e * s :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD0 he1) hs
    have h4 := mul_le_mul_of_nonneg_right hCC (by positivity : 0 ≤ e * s)
    calc _ ≤ D * e * s + C * e * (1 - (1 / 8 - 2 * η) * ξ) * s := by linarith
      _ = (C * (1 - (1 / 8 - 2 * η) * ξ) + D) * (e * s) := by ring
      _ ≤ C' * (e * s) := h4
      _ = _ := by ring

/-- The data of the explicit rule: its parameters, the constants of the loss bound, and what is
proved about them. -/
theorem exists_rule_constants (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T ε : ℝ} (hT : 0 ≤ T)
    (hε : 0 < ε) (hε' : ε < 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 / 8 ∧ ∃ ξ : ℕ → ℝ, (∀ n, 0 < ξ n ∧ ξ n < 1) ∧
      ∃ (β₀ : ℝ) (C : ℕ → ℝ), 0 ≤ β₀ ∧ (∀ n, 0 ≤ C n) ∧ K * (σ + σ * Real.exp σ + 1) ≤ C 0 ∧
      (∀ (n : ℕ) (t h x : ℝ), t ≤ T → 0 ≤ h → h ≤ t → bd r σ K t < x →
        h ≤ ξ (n + 1) * (x - bd r σ K t) ^ 2 →
        bd r σ K (t - h) - bd r σ K t ≤ ζ * (x - bd r σ K t) →
        (h = t ∨ h = ξ (n + 1) * (x - bd r σ K t) ^ 2 ∨
          bd r σ K (t - h) - bd r σ K t = ζ * (x - bd r σ K t)) →
        cost r σ K t h x + 𝓔 h (rootMaj r σ K β₀ (C n) (t - h)) x ≤
          rootMaj r σ K β₀ (C (n + 1)) t x) ∧
      ∀ Y : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        C (k - 1) * Real.exp (β₀ * T) * √Y ≤ K * Real.exp (-((1 - ε) * √((k : ℝ) / 8))) := by
  set α := (√8)⁻¹ with hα
  have h8 : (0 : ℝ) < √8 := by positivity
  have hα0 : 0 < α := by positivity
  have h88 : √8 * √8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hαα : α * α = 1 / 8 := by rw [hα, ← mul_inv, h88]; norm_num
  set q := 4 * α with hq
  have hq0 : 0 < q := by positivity
  set κ := (1 - ε / 2) * α with hκ
  have hκ0 : 0 < κ := mul_pos (by linarith) hα0
  set η := ε / 64 with hη
  set ζ := ε / 16 with hζ
  have hη0 : 0 < η := by positivity
  have hζ0 : 0 < ζ := by positivity
  have hη1 : η ≤ 1 / 16 := by rw [hη]; linarith
  have hζ1 : ζ ≤ 1 / 8 := by rw [hζ]; linarith
  set ρ := (1 - 3 * ζ) ^ 2 / (2 * q) with hρ
  have hκq : κ < 2 * (1 / 8 - 2 * η) * q := by
    have : 2 * (1 / 8 - 2 * η) * q = (1 - ε / 4) * α := by rw [hq, hη]; ring
    rw [this, hκ]; exact mul_lt_mul_of_pos_right (by linarith) hα0
  have hκρ : κ < ρ := by
    rw [hρ, lt_div_iff₀ (by positivity)]
    have e1 : κ * (2 * q) = 1 - ε / 2 := by
      calc κ * (2 * q) = 8 * (1 - ε / 2) * (α * α) := by rw [hκ, hq]; ring
        _ = _ := by rw [hαα]; ring
    rw [e1, hζ]; nlinarith
  set B := K * r * (T + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨N₀, -, hN₀⟩ := exists_step_constants (B := B) hκ0 hκq hκρ
  -- the parameters are small when the index is large
  set M := |drift r σ| * √T with hM
  have hlim : Tendsto (fun n : ℕ => q / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hc1 : Tendsto (fun x : ℝ => M * √x) (𝓝 0) (𝓝 0) := by
    have := (by fun_prop : Continuous fun x : ℝ => M * √x).tendsto 0; simpa using this
  have hc2 : Tendsto (fun x : ℝ => (M ^ 2 / 16 + 3 / 16) * (M * √x) +
      (8 * M ^ 2 + 12) * (M * √x) ^ 2 + mom4 * x) (𝓝 0) (𝓝 0) := by
    have := (by fun_prop : Continuous fun x : ℝ => (M ^ 2 / 16 + 3 / 16) * (M * √x) +
      (8 * M ^ 2 + 12) * (M * √x) ^ 2 + mom4 * x).tendsto 0
    simpa using this
  have hev := hlim.eventually ((gt_mem_nhds (zero_lt_one (α := ℝ))).and
    ((gt_mem_nhds hζ0).and ((hc1.eventually (gt_mem_nhds (by positivity : 0 < ζ / 4))).and
      (hc2.eventually (gt_mem_nhds hη0)))))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev
  set N := max (max N₀ N₁) 1 with hN
  have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hNN₁ : N₁ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN1 : 1 ≤ N := le_max_right _ _
  set ξ : ℕ → ℝ := fun n => q / √((n + N : ℕ) : ℝ) with hξ
  have hξ0 : ∀ n, 0 < ξ n := fun n => by
    have : 0 < ((n + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + N)
    exact div_pos hq0 (Real.sqrt_pos.2 this)
  have hξs := fun n => hN₁ (n + N) (hNN₁.trans (Nat.le_add_left _ _))
  set A := K * (σ + σ * Real.exp σ + 1) * Real.exp (κ * √(N : ℝ)) + 1 with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ K * (σ + σ * Real.exp σ + 1) * Real.exp (κ * √(N : ℝ)) := by positivity
    linarith
  set C : ℕ → ℝ := fun n => A * Real.exp (-κ * √((n + N : ℕ) : ℝ)) with hC
  have hC0 : ∀ n, 0 ≤ C n := fun n => by positivity
  refine ⟨ζ, hζ0, hζ1, ξ, fun n => ⟨hξ0 n, (hξs n).1⟩, drift r σ ^ 2 / (8 * η), C,
    by positivity, hC0, ?_, ?_, ?_⟩
  · have e1 : C 0 = A * Real.exp (-κ * √(N : ℝ)) := by simp [hC]
    rw [e1, hA, add_mul, mul_assoc, ← Real.exp_add]
    have : κ * √(N : ℝ) + -κ * √(N : ℝ) = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
    linarith [Real.exp_pos (-κ * √(N : ℝ))]
  · intro n t h x htT hh hht hx hhξ hbd hmax
    obtain ⟨-, h2, h3, h4⟩ := hξs (n + 1)
    refine rule_step hr hσ hK hζ0 hζ1 (hξ0 _) h2.le hη0 hη1 (hC0 n) h3.le h4.le ?_ htT hh
      hht hx hhξ hbd hmax
    have h5 := hN₀ (n + N) (hNN₀.trans (Nat.le_add_left _ _))
    have e1 : ((n + N : ℕ) : ℝ) + 1 = ((n + 1 + N : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h5
    have e2 : (1 - 3 * ζ) ^ 2 / (2 * ξ (n + 1)) = ρ * √((n + 1 + N : ℕ) : ℝ) := by
      have : 0 < √((n + 1 + N : ℕ) : ℝ) := by
        refine Real.sqrt_pos.2 ?_; exact_mod_cast (by omega : 0 < n + 1 + N)
      simp only [hξ, hρ]; field_simp
    have e3 : B * Real.exp (-((1 - 3 * ζ) ^ 2 / (2 * ξ (n + 1)))) ≤
        A * (B * Real.exp (-ρ * √((n + 1 + N : ℕ) : ℝ))) := by
      rw [e2, ← neg_mul]; exact le_mul_of_one_le_left (by positivity) hA1
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ A)
    calc _ ≤ C n * (1 - (1 / 8 - 2 * η) * ξ (n + 1)) +
          A * (B * Real.exp (-ρ * √((n + 1 + N : ℕ) : ℝ))) := add_le_add_right e3 _
      _ = A * (Real.exp (-κ * √((n + N : ℕ) : ℝ)) *
          (1 - (1 / 8 - 2 * η) * (q / √((n + 1 + N : ℕ) : ℝ))) +
            B * Real.exp (-ρ * √((n + 1 + N : ℕ) : ℝ))) := by simp only [hC, hξ]; ring
      _ ≤ _ := h6
  · intro Y
    set G := A * Real.exp (drift r σ ^ 2 / (8 * η) * T) * √Y with hG
    have hG0 : 0 ≤ G := by positivity
    have hpos : 0 < ε / 2 * α := by positivity
    have hl : Tendsto (fun k : ℕ => G * Real.exp (-(ε / 2 * α * √(k : ℝ)))) atTop (𝓝 (G * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_))
      exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hpos
    rw [mul_zero] at hl
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hK))
    refine ⟨max k₀ 1, fun k hk => ?_⟩
    have h1 := (hk₀ k ((le_max_left _ _).trans hk)).le
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have e1 : √((k : ℝ) / 8) = α * √(k : ℝ) := by
      rw [Real.sqrt_div (by positivity), hα]; field_simp
    have e2 : √(k : ℝ) ≤ √((k - 1 + N : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ k - 1 + N))
    have e3 : Real.exp (-κ * √((k - 1 + N : ℕ) : ℝ)) ≤
        Real.exp (-(ε / 2 * α * √(k : ℝ))) * Real.exp (-((1 - ε) * √((k : ℝ) / 8))) := by
      rw [← Real.exp_add, e1]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left e2 hκ0.le
      have e4 : κ * √(k : ℝ) = ε / 2 * α * √(k : ℝ) + (1 - ε) * (α * √(k : ℝ)) := by
        rw [hκ]; ring
      linarith
    calc _ = G * Real.exp (-κ * √((k - 1 + N : ℕ) : ℝ)) := by simp only [hC, hG]; ring
      _ ≤ G * (Real.exp (-(ε / 2 * α * √(k : ℝ))) * Real.exp (-((1 - ε) * √((k : ℝ) / 8)))) :=
          mul_le_mul_of_nonneg_left e3 hG0
      _ = G * Real.exp (-(ε / 2 * α * √(k : ℝ))) * Real.exp (-((1 - ε) * √((k : ℝ) / 8))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

end BlackScholesAmericanPutSharpCalendar
