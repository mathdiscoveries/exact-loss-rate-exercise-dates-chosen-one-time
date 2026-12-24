/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.LowerRate

/-!
# The data of the window argument for a given number of dates
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

/-- The constants of `exists_lower_constants`, scaled by a small factor, satisfy all assumptions of
the window argument. -/
lemma windowData_of {θ η t₀ a₁ a₂ w m c c₃ κ Λ L ρ' ξ₀ y₀ : ℝ} {k M : ℕ} {ξ : ℕ → ℝ} (hθ : 0 < θ)
    (hη : 0 < η) (hη1 : η < 1) (hk : 1 ≤ k) (hκ : 0 < κ) (hΛ : 0 ≤ Λ) (hc₃ : 0 < c₃)
    (hc₃c : c₃ ≤ c / 2) (hc₃g : c₃ ≤ growC r σ K 1 / 32) (ha₁ : 0 < a₁) (hw0 : 0 < w)
    (hw : w = a₁ * Real.exp (-(Real.pi / θ))) (hm : m = a₂ * Real.exp (Real.pi / θ)) (hm0 : 0 < m)
    (hm1 : m ≤ 1) (hmy : m ≤ y₀) (hμ : |drift r σ| * m ≤ η) (hr : 0 < r) (hK : 0 < K)
    (hcon : ∀ a y v : ℝ, 0 < a → 0 < y → y ≤ y₀ → 0 ≤ v → v ≤ ξ₀ →
      (1 - Λ * v) * osc θ a y ≤ evo (drift r σ) r (v * y ^ 2) (osc θ a) y)
    (htime : ((k : ℝ) + 1) * m ^ 2 ≤ t₀) (hmρ : (k : ℝ) * m ^ 2 < ρ')
    (hmL : L * ((k : ℝ) * m ^ 2) ≤ w / 2) (hL : 0 ≤ L)
    (hlip : ∀ t, |t - t₀| < ρ' → |bd r σ K t - bd r σ K t₀| ≤ L * |t - t₀|)
    (hξ0 : ∀ n, 0 < ξ n) (hξ1 : ∀ n, ξ n ≤ 1) (hξξ : ∀ n, ξ n ≤ ξ₀)
    (hEstep : ∀ n : ℕ, Real.exp (-κ * √((n + 1 + M : ℕ) : ℝ)) ≤
      Real.exp (-κ * √((n + M : ℕ) : ℝ)) * (1 - Λ * ξ n))
    (hEgap : ∀ n : ℕ, c * Real.exp (-κ * √((n + M : ℕ) : ℝ)) ≤
      gapC r K η (ξ n) * ((n + M : ℕ) : ℝ)) :
    WindowData r σ K θ η k t₀ a₁ a₂ w m
      (fun n => c₃ * w ^ 2 / ((k : ℝ) + M) * Real.exp (-κ * √((n + M : ℕ) : ℝ))) ξ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hkM : (0 : ℝ) < (k : ℝ) + M := by linarith
  have hq : 0 ≤ c₃ * w ^ 2 / ((k : ℝ) + M) := by positivity
  refine
    { hθ := hθ, hη := hη, hη1 := hη1, a₁pos := ha₁, wpos := hw0, hw := hw.le, hm := hm.ge
      mpos := hm0, m1 := hm1, hμ := hμ, contract := ?_, htime := htime, hbd := ?_
      Cpos := fun n => by positivity, Canti := ?_, ξpos := hξ0, ξ1 := hξ1, hgap := ?_, hexc := ?_ }
  · intro a y ha hy hym n v hv hvξ
    have h1 := hcon a y v ha hy (hym.trans hmy) hv (hvξ.trans (hξξ n))
    have e2 : Real.exp (-κ * √((n + 1 + M : ℕ) : ℝ)) ≤
        Real.exp (-κ * √((n + M : ℕ) : ℝ)) * (1 - Λ * v) := by
      refine (hEstep n).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      have := mul_le_mul_of_nonneg_left hvξ hΛ
      linarith
    have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hq) (osc_nonneg θ a y)
    have e4 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg hq (Real.exp_pos (-κ * √((n + M : ℕ) : ℝ))).le)
    linarith
  · intro t ht htt
    have e1 : |t - t₀| ≤ (k : ℝ) * m ^ 2 := by
      rw [abs_of_nonpos (by linarith)]; linarith
    have e2 := hlip t (e1.trans_lt hmρ)
    have e3 := mul_le_mul_of_nonneg_left e1 hL
    have e4 := le_abs_self (bd r σ K t - bd r σ K t₀)
    linarith
  · intro n
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hq
    rw [neg_mul, neg_mul]
    refine neg_le_neg (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hκ.le)
    exact_mod_cast (by omega : n + M ≤ n + 1 + M)
  · intro n hn
    set x := Real.exp (-κ * √((n + M : ℕ) : ℝ)) with hx
    have hx0 : 0 < x := Real.exp_pos _
    have e0 : 0 ≤ gapC r K η (ξ n) := by
      have := hξ0 n; have := tailC_pos; unfold gapC; positivity
    have e2 : ((n + M : ℕ) : ℝ) ≤ (k : ℝ) + M := by
      push_cast; have : (n : ℝ) ≤ k := by exact_mod_cast hn
      linarith
    have e3 : 2 * c₃ * x ≤ gapC r K η (ξ n) * ((k : ℝ) + M) := by
      refine le_trans ?_ ((hEgap n).trans (mul_le_mul_of_nonneg_left e2 e0))
      exact mul_le_mul_of_nonneg_right (by linarith) hx0.le
    calc 2 * (c₃ * w ^ 2 / ((k : ℝ) + M) * x) = 2 * c₃ * x / ((k : ℝ) + M) * w ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hkM).2 e3) (sq_nonneg _)
  · have e1 : Real.exp (-κ * √((0 + M : ℕ) : ℝ)) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      rw [neg_mul]; exact neg_nonpos.2 (by positivity)
    have e2 : c₃ * w ^ 2 / ((k : ℝ) + M) ≤ c₃ * w ^ 2 := div_le_self (by positivity) (by linarith)
    have e3 : c₃ * w ^ 2 ≤ growC r σ K 1 / 32 * w ^ 2 :=
      mul_le_mul_of_nonneg_right hc₃g (sq_nonneg _)
    have e4 := mul_le_mul_of_nonneg_left e1 hq
    linarith

end BlackScholesAmericanPutSharpCalendar
