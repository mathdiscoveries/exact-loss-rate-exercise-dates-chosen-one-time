/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import BlackScholesAmericanPutSharpCalendar.RootMoment

/-!
# The constants of the explicit rule

For `0 < κ < 2 κ' q` and `κ < ρ` the constants `exp (-κ √n)` absorb the contraction and the cost of one
step of the rule for all large `n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- For `0 < κ < 2 κ' q` and `κ < ρ` the constants `exp (-κ √n)` absorb one step of the rule for all
large `n`. -/
lemma exists_step_constants {κ κ' q ρ B : ℝ} (hκ : 0 < κ) (hq : κ < 2 * κ' * q) (hρ : κ < ρ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      Real.exp (-κ * √((N : ℝ))) * (1 - κ' * (q / √((N : ℝ) + 1))) +
        B * Real.exp (-ρ * √((N : ℝ) + 1)) ≤ Real.exp (-κ * √((N : ℝ) + 1)) := by
  set γ := κ' * q - κ / 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  -- everything in terms of `w = 1 / √(N + 1)`
  have hS : Tendsto (fun N : ℕ => √((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun s : ℝ => s * Real.exp (-(ρ - κ) * s)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hρ))
    have h2 := h.const_mul (ρ - κ)⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun s => ?_
    have : ρ - κ ≠ 0 := (sub_pos.2 hρ).ne'
    simp only [Function.comp, id, pow_one]; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ this,
      one_mul, neg_mul]
  have hK1 : Tendsto (fun s : ℝ => B * (s * Real.exp (-(ρ - κ) * s)) + (κ + κ ^ 2) * s⁻¹) atTop
      (𝓝 (B * 0 + (κ + κ ^ 2) * 0)) := (h1.const_mul B).add (tendsto_inv_atTop_zero.const_mul _)
  rw [mul_zero, mul_zero, add_zero] at hK1
  have hev := (hS.eventually ((hK1.eventually (gt_mem_nhds hγ0)).and
    ((eventually_ge_atTop (max 2 (2 * κ))).and (eventually_ge_atTop (|κ' * q| + 1)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hN₀ N ((le_max_left _ _).trans hN)
  set s := √((N : ℝ) + 1) with hs
  have hs2 : 2 ≤ s := (le_max_left _ _).trans h3
  have hs0 : 0 < s := by linarith
  have hsκ : 2 * κ ≤ s := (le_max_right _ _).trans h3
  have hss : s ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  -- `√N ≥ s - 1 / (2 s) - 1 / s ^ 3`
  set u := κ * (s - √(N : ℝ)) with hu
  have hN1 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (by positivity)
  have hNs : √(N : ℝ) ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hN0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hd1 : (s - √(N : ℝ)) * (s + √(N : ℝ)) = 1 := by nlinarith
  have hd2 : s - √(N : ℝ) ≤ 1 / s := by
    rw [le_div_iff₀ hs0]; nlinarith
  have hd3 : s - √(N : ℝ) ≤ 1 / (2 * s) + 1 / s ^ 2 := by
    have e1 : (s - √(N : ℝ)) * (2 * s) = 1 + (s - √(N : ℝ)) ^ 2 := by nlinarith
    have e2 : (s - √(N : ℝ)) ^ 2 ≤ 1 / s := by
      have f1 : (1 / s) ^ 2 ≤ 1 / s := by
        have : 1 / s ≤ 1 := by rw [div_le_one hs0]; linarith
        have h0 : 0 ≤ 1 / s := by positivity
        nlinarith
      have f2 : (s - √(N : ℝ)) ^ 2 ≤ (1 / s) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hd2 2
      exact f2.trans f1
    have e3 : s - √(N : ℝ) ≤ (1 + 1 / s) / (2 * s) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    refine e3.trans ?_
    have : (1 + 1 / s) / (2 * s) = 1 / (2 * s) + 1 / s ^ 2 / 2 := by field_simp
    rw [this]
    have : 0 ≤ 1 / s ^ 2 := by positivity
    linarith
  have hu0 : 0 ≤ u := mul_nonneg hκ.le (by linarith)
  have hu1 : u ≤ 1 := by
    have : u ≤ κ * (1 / s) := mul_le_mul_of_nonneg_left hd2 hκ.le
    refine this.trans ?_
    rw [mul_one_div, div_le_one hs0]; linarith
  have hexpu : Real.exp u ≤ 1 + u + u ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := u) (by rw [abs_of_nonneg hu0]; exact hu1)
    linarith [(abs_le.1 this).2]
  have hu2 : 1 + u + u ^ 2 ≤ 1 + κ / 2 * s⁻¹ + (κ + κ ^ 2) * s⁻¹ ^ 2 := by
    have e1 : u ≤ κ * (1 / (2 * s) + 1 / s ^ 2) := mul_le_mul_of_nonneg_left hd3 hκ.le
    have e2 : u ^ 2 ≤ (κ * (1 / s)) ^ 2 := by
      have : u ≤ κ * (1 / s) := mul_le_mul_of_nonneg_left hd2 hκ.le
      gcongr
    have e3 : κ * (1 / (2 * s) + 1 / s ^ 2) = κ / 2 * s⁻¹ + κ * s⁻¹ ^ 2 := by field_simp
    have e4 : (κ * (1 / s)) ^ 2 = κ ^ 2 * s⁻¹ ^ 2 := by field_simp
    linarith
  -- the main inequality after division by `exp (-κ s)`
  set w := s⁻¹ with hw
  have hw0 : 0 < w := by positivity
  have hfac : 0 ≤ 1 - κ' * (q / s) := by
    have : κ' * (q / s) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hs0]; linarith [le_abs_self (κ' * q)]
    linarith
  have hmain : Real.exp u * (1 - κ' * (q / s)) + B * Real.exp (-(ρ - κ) * s) ≤ 1 := by
    have e1 : κ' * (q / s) = κ' * q * w := by rw [hw]; ring
    have e2 := mul_le_mul_of_nonneg_right (hexpu.trans hu2) hfac
    have e3 : B * Real.exp (-(ρ - κ) * s) ≤ (γ - (κ + κ ^ 2) * w) * w := by
      have : B * Real.exp (-(ρ - κ) * s) = B * (s * Real.exp (-(ρ - κ) * s)) * w := by
        rw [hw]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) hw0.le
    rw [e1] at e2 ⊢
    have hq0 : 0 < κ' * q := by linarith
    have e4 : 0 ≤ (κ / 2 * w + (κ + κ ^ 2) * w ^ 2) * (κ' * q * w) := by positivity
    have e5 : (1 + κ / 2 * w + (κ + κ ^ 2) * w ^ 2) * (1 - κ' * q * w) =
        1 - γ * w + (κ + κ ^ 2) * w ^ 2 - (κ / 2 * w + (κ + κ ^ 2) * w ^ 2) * (κ' * q * w) := by
      rw [hγ]; ring
    rw [e5] at e2
    nlinarith
  have f1 : Real.exp (-κ * √(N : ℝ)) = Real.exp (-κ * s) * Real.exp u := by
    rw [← Real.exp_add, hu]; ring_nf
  have f2 : Real.exp (-ρ * s) = Real.exp (-κ * s) * Real.exp (-(ρ - κ) * s) := by
    rw [← Real.exp_add]; ring_nf
  rw [f1, f2]
  calc _ = Real.exp (-κ * s) * (Real.exp u * (1 - κ' * (q / s)) +
        B * Real.exp (-(ρ - κ) * s)) := by ring
    _ ≤ Real.exp (-κ * s) * 1 := mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = _ := mul_one _

end BlackScholesAmericanPutSharpCalendar
