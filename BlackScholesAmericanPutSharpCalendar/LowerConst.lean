/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.LowerWindow

/-!
# The constants of the lower bound

For `κ` above `1 / √8` the constants `exp (-κ √(n + M))` satisfy the two conditions of the
window argument: they absorb the contraction of the test function, and they lie below the cost of a
long gap up to a factor `n + M`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- The contraction condition, for all large indices. -/
lemma exists_contraction_index {κ Λ q : ℝ} (hκ : 0 < κ) (hq : 2 * Λ * q < κ) :
    ∀ᶠ s : ℝ in atTop, Real.exp (-κ * √(s ^ 2 + 1)) ≤ Real.exp (-κ * s) * (1 - Λ * (q / s)) := by
  set γ := κ / 2 - Λ * q with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  filter_upwards [eventually_ge_atTop ((κ + κ ^ 2) / γ + 1), eventually_ge_atTop 1,
    eventually_ge_atTop κ] with s h1 h2 h3
  have hs : 0 < s := by linarith
  have hs2 : (κ + κ ^ 2) / s ≤ γ := by
    rw [div_le_iff₀ hs]
    have : (κ + κ ^ 2) / γ ≤ s := by linarith
    rw [div_le_iff₀ hγ0] at this; linarith
  -- the increment of the square root
  set d := √(s ^ 2 + 1) - s with hd
  have hsq : √(s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hds : s < √(s ^ 2 + 1) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hd0 : 0 < d := sub_pos.2 hds
  have hd1 : d * (2 * s) = 1 - d ^ 2 := by
    have : √(s ^ 2 + 1) = d + s := by rw [hd]; ring
    rw [this] at hsq; linarith
  have hd2 : d ≤ 1 / (2 * s) := by
    rw [le_div_iff₀ (by positivity), hd1]; linarith [sq_nonneg d]
  have hd3 : 1 / (2 * s) - 1 / (2 * s) ^ 3 ≤ d := by
    have e1 : d = (1 - d ^ 2) / (2 * s) := by rw [← hd1]; field_simp
    have e2 : d ^ 2 ≤ (1 / (2 * s)) ^ 2 := pow_le_pow_left₀ hd0.le hd2 2
    have e3 : (1 - (1 / (2 * s)) ^ 2) / (2 * s) ≤ (1 - d ^ 2) / (2 * s) := by gcongr
    rw [← e1] at e3
    refine le_trans (le_of_eq ?_) e3
    field_simp
  have hexp := exp_neg_le_quadratic (mul_nonneg hκ.le hd0.le)
  have e1 : Real.exp (-κ * √(s ^ 2 + 1)) = Real.exp (-κ * s) * Real.exp (-(κ * d)) := by
    rw [← Real.exp_add, hd]; ring_nf
  rw [e1]
  refine mul_le_mul_of_nonneg_left (hexp.trans ?_) (Real.exp_pos _).le
  -- compare in powers of `1 / s`
  have hκd : κ * (1 / (2 * s) - 1 / (2 * s) ^ 3) ≤ κ * d := mul_le_mul_of_nonneg_left hd3 hκ.le
  have hκd2 : (κ * d) ^ 2 ≤ (κ * (1 / (2 * s))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd2 hκ.le) 2
  have f1 : κ * (1 / (2 * s) - 1 / (2 * s) ^ 3) = κ / 2 / s - κ / 8 / s / s / s := by
    field_simp; ring
  have f2 : (κ * (1 / (2 * s))) ^ 2 / 2 = κ ^ 2 / 8 / s / s := by field_simp; ring
  have f3 : κ / 8 / s / s / s ≤ κ / 8 / s / s := div_le_self (by positivity) h2
  have f4 : (κ / 8 + κ ^ 2 / 8) / s / s ≤ γ / s := by
    refine div_le_div_of_nonneg_right (le_trans ?_ hs2) hs.le
    gcongr <;> nlinarith [sq_nonneg κ]
  have f5 : (κ / 8 + κ ^ 2 / 8) / s / s = κ / 8 / s / s + κ ^ 2 / 8 / s / s := by ring
  have f6 : γ / s = κ / 2 / s - Λ * (q / s) := by rw [hγ]; ring
  rw [f1] at hκd
  rw [f5, f6] at f4
  linarith

/-- The cost of a long gap in terms of the index. -/
lemma gapC_ge {r K κ η q : ℝ} (hr : 0 < r) (hK : 0 < K) (hη : 0 < η) (hη1 : η < 1) (hq : 0 < q)
    (hκ : (1 + 2 * η) ^ 2 / (2 * (1 - η) * q) < κ) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s →
      c / s * Real.exp (-κ * s) ≤ gapC r K η (q / s) := by
  have h1η : 0 < 1 - η := by linarith
  set A := (1 + 2 * η) / √((1 - η) * q) with hA
  have hsq0 : 0 < √((1 - η) * q) := Real.sqrt_pos.2 (by positivity)
  have hA0 : 0 < A := by positivity
  have hA2 : A ^ 2 / 2 < κ := by
    have : A ^ 2 / 2 = (1 + 2 * η) ^ 2 / (2 * (1 - η) * q) := by
      rw [hA, div_pow, Real.sq_sqrt (by positivity)]; field_simp
    rwa [this]
  set γ := κ - A ^ 2 / 2 with hγ
  have hγ0 : 0 < γ := sub_pos.2 hA2
  set G := A ^ 2 / (4 * γ) + 1 / 2 with hG
  have ht := tailC_pos
  refine ⟨K * r * Real.exp (-r) * η * q * tailC * Real.exp (-G) / 2, by positivity,
    fun s hs => ?_⟩
  have hss : 0 < √s := Real.sqrt_pos.2 hs
  have e1 : (1 + 2 * η) / √((1 - η) * (q / s)) = A * √s := by
    rw [← mul_div_assoc, Real.sqrt_div (by positivity), hA]; field_simp
  have e2 : (A * √s + 1) ^ 2 / 2 ≤ κ * s + G := by
    have f1 : 0 ≤ (2 * γ * √s - A) ^ 2 / (4 * γ) := by positivity
    have f2 : (2 * γ * √s - A) ^ 2 / (4 * γ) = γ * √s ^ 2 - A * √s + A ^ 2 / (4 * γ) := by
      field_simp; ring
    have f3 : √s ^ 2 = s := Real.sq_sqrt hs.le
    rw [f2, f3] at f1
    have f4 : (A * √s + 1) ^ 2 / 2 = A ^ 2 / 2 * s + A * √s + 1 / 2 := by
      calc _ = A ^ 2 / 2 * √s ^ 2 + A * √s + 1 / 2 := by ring
        _ = _ := by rw [f3]
    rw [f4, hG]
    have f5 : γ * s = κ * s - A ^ 2 / 2 * s := by rw [hγ]; ring
    linarith
  have e3 : Real.exp (-G) * Real.exp (-κ * s) ≤ Real.exp (-((A * √s + 1) ^ 2 / 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  unfold gapC
  rw [e1]
  calc _ = K * r * Real.exp (-r) * η * (q / s) * tailC *
        (Real.exp (-G) * Real.exp (-κ * s)) / 2 := by ring
    _ ≤ _ := by gcongr

/-- All constants of the window argument that do not depend on the number of dates. -/
lemma exists_lower_constants {r K ε ξ₀ θ η : ℝ} (hr : 0 < r) (hK : 0 < K) (hε : 0 < ε)
    (hε1 : ε < 1) (hξ₀ : 0 < ξ₀) (hθ : θ = ε / 8) (hη : η = ε / 32) :
    ∃ (M : ℕ) (c : ℝ), 1 ≤ M ∧ 0 < c ∧ ∃ ξ : ℕ → ℝ, (∀ n, 0 < ξ n) ∧ (∀ n, ξ n ≤ 1) ∧
      (∀ n, ξ n ≤ ξ₀) ∧
      (∀ n : ℕ, Real.exp (-((1 + ε / 2) * (√8)⁻¹) * √((n + 1 + M : ℕ) : ℝ)) ≤
        Real.exp (-((1 + ε / 2) * (√8)⁻¹) * √((n + M : ℕ) : ℝ)) *
          (1 - (1 / 8 + 3 * θ ^ 2 / 2) * ξ n)) ∧
      (∀ n : ℕ, c * Real.exp (-((1 + ε / 2) * (√8)⁻¹) * √((n + M : ℕ) : ℝ)) ≤
        gapC r K η (ξ n) * ((n + M : ℕ) : ℝ)) := by
  set α := (√8)⁻¹ with hα
  have hα0 : 0 < α := by positivity
  have h88 : √8 * √8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hαα : α * α = 1 / 8 := by rw [hα, ← mul_inv, h88]; norm_num
  set κ := (1 + ε / 2) * α with hκ
  have hκ0 : 0 < κ := by positivity
  set q := 4 * α with hq
  have hq0 : 0 < q := by positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η < 1 := by rw [hη]; linarith
  have h1η : 0 < 1 - η := by linarith
  have hκq : 2 * (1 / 8 + 3 * θ ^ 2 / 2) * q < κ := by
    have : 2 * (1 / 8 + 3 * θ ^ 2 / 2) * q = (1 + 12 * θ ^ 2) * α := by rw [hq]; ring
    rw [this, hκ, hθ]
    refine mul_lt_mul_of_pos_right ?_ hα0
    nlinarith
  have hκη : (1 + 2 * η) ^ 2 / (2 * (1 - η) * q) < κ := by
    rw [div_lt_iff₀ (by positivity)]
    have : κ * (2 * (1 - η) * q) = (1 + ε / 2) * (1 - η) := by
      calc _ = 8 * (α * α) * ((1 + ε / 2) * (1 - η)) := by rw [hκ, hq]; ring
        _ = _ := by rw [hαα]; ring
    rw [this, hη]; nlinarith
  obtain ⟨c, hc, hgap⟩ := gapC_ge hr hK hη0 hη1 hq0 hκη
  have hS : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => q / √(n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hS
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((hS.eventually (exists_contraction_index hκ0 hκq)).and ((hlim.eventually (gt_mem_nhds hξ₀)).and
      (hlim.eventually (gt_mem_nhds (zero_lt_one (α := ℝ))))))
  set M := max M₀ 1 with hM
  have hMn : ∀ n, M₀ ≤ n + M := fun n => (le_max_left _ _).trans (Nat.le_add_left _ _)
  have hpos : ∀ n : ℕ, (1 : ℝ) ≤ ((n + M : ℕ) : ℝ) := fun n => by
    have : 1 ≤ M := le_max_right _ _
    exact_mod_cast (by omega : 1 ≤ n + M)
  refine ⟨M, c, le_max_right _ _, hc, fun n => q / √((n + M : ℕ) : ℝ), fun n => ?_, fun n => ?_,
    fun n => ?_, fun n => ?_, fun n => ?_⟩
  · have := hpos n
    exact div_pos hq0 (Real.sqrt_pos.2 (by linarith))
  · exact (hM₀ _ (hMn n)).2.2.le
  · exact (hM₀ _ (hMn n)).2.1.le
  · have h1 := (hM₀ _ (hMn n)).1
    rw [Real.sq_sqrt (by positivity)] at h1
    have e : ((n + M : ℕ) : ℝ) + 1 = ((n + 1 + M : ℕ) : ℝ) := by push_cast; ring
    rwa [e] at h1
  · have h1 := hpos n
    set x := ((n + M : ℕ) : ℝ) with hx
    have hsx : 0 < √x := Real.sqrt_pos.2 (by linarith)
    have h2 := hgap (√x) hsx
    have h3 : √x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h4 : 0 ≤ gapC r K η (q / √x) := by have := tailC_pos; unfold gapC; positivity
    calc c * Real.exp (-κ * √x) = c / √x * Real.exp (-κ * √x) * √x := by field_simp
      _ ≤ gapC r K η (q / √x) * √x := mul_le_mul_of_nonneg_right h2 hsx.le
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4

end BlackScholesAmericanPutSharpCalendar
