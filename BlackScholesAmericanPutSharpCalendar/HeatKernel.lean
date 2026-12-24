/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Gauss

/-!
# An explicit solution of the heat equation

For `u > 0` the function `heatW u z = z u^{-3/2} e^{-z²/(2u)}` is positive for `z > 0`, and the Gaussian
semigroup over a gap `h ≥ 0` takes `heatW u` to `heatW (u + h)`. `heatV` is the corresponding function for
`evo`, with drift and discount.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- Shifting the Gaussian mean. -/
lemma integral_mul_exp_gaussian (F : ℝ → ℝ) (p : ℝ) :
    ∫ z, F z * Real.exp (p * z) ∂gaussianReal 0 1 =
      Real.exp (p ^ 2 / 2) * ∫ z, F (z + p) ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul,
    ← integral_add_right_eq_self _ p]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  have : Real.exp (-(z + p) ^ 2 / 2) * Real.exp (p * (z + p)) =
      Real.exp (p ^ 2 / 2) * Real.exp (-z ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc _ = (√(2 * Real.pi))⁻¹ * F (z + p) *
        (Real.exp (-(z + p) ^ 2 / 2) * Real.exp (p * (z + p))) := by ring
    _ = _ := by rw [this]; ring

/-- A Gaussian weight changes the variance. -/
lemma integral_mul_exp_sq_gaussian (F : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g) :
    ∫ z, F z * Real.exp (-(g * z ^ 2 / 2)) ∂gaussianReal 0 1 =
      (√(1 + g))⁻¹ * ∫ z, F (z / √(1 + g)) ∂gaussianReal 0 1 := by
  have hs : 0 < √(1 + g) := Real.sqrt_pos.2 (by linarith)
  have hs2 : √(1 + g) ^ 2 = 1 + g := Real.sq_sqrt (by linarith)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h := Measure.integral_comp_div
    (fun z : ℝ => gaussianPDFReal 0 1 z • (F z * Real.exp (-(g * z ^ 2 / 2)))) √(1 + g)
  rw [abs_of_pos hs, smul_eq_mul] at h
  have h1 : ∫ z : ℝ, gaussianPDFReal 0 1 z • (F z * Real.exp (-(g * z ^ 2 / 2))) =
      (√(1 + g))⁻¹ * (√(1 + g) *
        ∫ z : ℝ, gaussianPDFReal 0 1 z • (F z * Real.exp (-(g * z ^ 2 / 2)))) := by
    rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  rw [h1, ← h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  have : Real.exp (-(z / √(1 + g)) ^ 2 / 2) * Real.exp (-(g * (z / √(1 + g)) ^ 2 / 2)) =
      Real.exp (-z ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, hs2]
    have : 1 + g ≠ 0 := by linarith
    field_simp; ring
  calc _ = (√(2 * Real.pi))⁻¹ * F (z / √(1 + g)) * (Real.exp (-(z / √(1 + g)) ^ 2 / 2) *
        Real.exp (-(g * (z / √(1 + g)) ^ 2 / 2))) := by ring
    _ = _ := by rw [this]; ring

/-- The function `z u^{-3/2} e^{-z²/(2u)}`. -/
def heatW (u z : ℝ) : ℝ := z * (u * √u)⁻¹ * Real.exp (-(z ^ 2 / (2 * u)))

/-- The Gaussian semigroup transports `heatW`. -/
lemma integral_heatW {u h : ℝ} (hu : 0 < u) (hh : 0 ≤ h) (Z : ℝ) :
    ∫ z, heatW u (Z + √h * z) ∂gaussianReal 0 1 = heatW (u + h) Z := by
  have huh : 0 < u + h := by linarith
  have hh2 : √h ^ 2 = h := Real.sq_sqrt hh
  set g := h / u with hg
  set p := -(Z * √h / u) with hp
  have hg0 : 0 ≤ g := by positivity
  set s := √(1 + g) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = (u + h) / u := by
    rw [hs, Real.sq_sqrt (by linarith), hg]; field_simp
  have h1 : ∀ z, heatW u (Z + √h * z) = (u * √u)⁻¹ * Real.exp (-(Z ^ 2 / (2 * u))) *
      (((Z + √h * z) * Real.exp (p * z)) * Real.exp (-(g * z ^ 2 / 2))) := by
    intro z
    have e : Real.exp (-((Z + √h * z) ^ 2 / (2 * u))) = Real.exp (-(Z ^ 2 / (2 * u))) *
        (Real.exp (p * z) * Real.exp (-(g * z ^ 2 / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [add_sq, mul_pow, hh2, hp, hg]; field_simp; ring
    unfold heatW; rw [e]; ring
  simp only [h1]
  rw [integral_const_mul,
    integral_mul_exp_sq_gaussian (fun z => (Z + √h * z) * Real.exp (p * z)) hg0]
  have h2 : ∀ z, (Z + √h * (z / s)) * Real.exp (p * (z / s)) =
      (fun z => Z + √h * (z / s)) z * Real.exp ((p / s) * z) := by
    intro z; simp only; congr 2; ring
  simp only [← hs, h2]
  rw [integral_mul_exp_gaussian (fun z => Z + √h * (z / s)) (p / s)]
  have h3 : ∫ z, (Z + √h * ((z + p / s) / s)) ∂gaussianReal 0 1 = Z * (u / (u + h)) := by
    have e : ∀ z, Z + √h * ((z + p / s) / s) = (Z + √h * p / s ^ 2) + √h / s * z + 0 * z ^ 2 := by
      intro z; field_simp; ring
    simp only [e]
    rw [integral_quad, hs2, hp, add_zero]
    have : √h * -(Z * √h / u) = -(Z * h / u) := by
      have : √h * -(Z * √h / u) = -(Z * √h ^ 2 / u) := by ring
      rw [this, hh2]
    rw [this]; field_simp; ring
  rw [h3]
  have h4 : Real.exp (-(Z ^ 2 / (2 * u))) * Real.exp ((p / s) ^ 2 / 2) =
      Real.exp (-(Z ^ 2 / (2 * (u + h)))) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, hs2, hp, neg_sq, div_pow, mul_pow, hh2]; field_simp; ring
  have h5 : s⁻¹ = √u * (√(u + h))⁻¹ := by
    have : s = √(u + h) / √u := by
      rw [hs, ← Real.sqrt_div huh.le]; congr 1; rw [hg]; field_simp
    rw [this, inv_div]; rfl
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  have hsuh : 0 < √(u + h) := Real.sqrt_pos.2 huh
  unfold heatW
  rw [← h4, h5]
  field_simp

lemma heatW_nonneg {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) : 0 ≤ heatW u z := by
  unfold heatW; positivity

lemma heatW_nonpos {u z : ℝ} (hu : 0 ≤ u) (hz : z ≤ 0) : heatW u z ≤ 0 := by
  unfold heatW
  rw [mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg hz (by positivity)

lemma mul_exp_neg_sq_le (s : ℝ) : s * Real.exp (-(s ^ 2 / 2)) ≤ 1 := by
  have h1 := Real.add_one_le_exp (s ^ 2 / 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith [sq_nonneg (s - 1)]

lemma heatW_le {u z : ℝ} (hu : 0 < u) : heatW u z ≤ u⁻¹ := by
  have hs : 0 < √u := Real.sqrt_pos.2 hu
  have h := mul_exp_neg_sq_le (z / √u)
  have e : (z / √u) ^ 2 / 2 = z ^ 2 / (2 * u) := by
    rw [div_pow, Real.sq_sqrt hu.le]; field_simp
  rw [e] at h
  have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hu.le)
  rw [mul_one] at h1
  refine le_trans (le_of_eq ?_) h1
  unfold heatW; field_simp

lemma adm_heatW {u : ℝ} (hu : 0 < u) : Adm (heatW u) := by
  have h1 : Adm fun z : ℝ => (u * √u)⁻¹ * z := Adm.id.const_mul _
  refine h1.mono (by unfold heatW; fun_prop) fun z => ?_
  have : heatW u z = (u * √u)⁻¹ * z * Real.exp (-(z ^ 2 / (2 * u))) := by unfold heatW; ring
  rw [this, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ z ^ 2 / (2 * u) := by positivity
  linarith

/-- The transported function with drift `μ` and discount rate `r`. -/
def heatV (μ r u x : ℝ) : ℝ :=
  Real.exp (-((r + μ ^ 2 / 2) * u)) * (Real.exp (-μ * x) * heatW u x)

lemma adm_heatV (μ r : ℝ) {u : ℝ} (hu : 0 < u) : Adm (heatV μ r u) :=
  ((Adm.exp (-μ)).mul (adm_heatW hu)).const_mul _

/-- `heatV` is transported by the discounted transition operator with drift. -/
lemma evo_heatV (μ r : ℝ) {u h : ℝ} (hu : 0 < u) (hh : 0 ≤ h) (x : ℝ) :
    evo μ r h (heatV μ r u) x = heatV μ r (u + h) x := by
  have hh2 : √h ^ 2 = h := Real.sq_sqrt hh
  unfold evo
  have h1 : ∀ z, heatV μ r u (x + μ * h + √h * z) =
      Real.exp (-((r + μ ^ 2 / 2) * u)) * Real.exp (-μ * (x + μ * h)) *
        ((fun z => heatW u (x + μ * h + √h * z)) z * Real.exp ((-μ * √h) * z)) := by
    intro z
    have e : Real.exp (-μ * (x + μ * h + √h * z)) =
        Real.exp (-μ * (x + μ * h)) * Real.exp ((-μ * √h) * z) := by
      rw [← Real.exp_add]; ring_nf
    unfold heatV; rw [e]; ring
  simp only [h1]
  rw [integral_const_mul, integral_mul_exp_gaussian (fun z => heatW u (x + μ * h + √h * z))]
  have h2 : ∀ z, x + μ * h + √h * (z + -μ * √h) = x + √h * z := by
    intro z
    have : √h * (-μ * √h) = -μ * √h ^ 2 := by ring
    rw [mul_add, this, hh2]; ring
  simp only [h2]
  rw [integral_heatW hu hh]
  unfold heatV
  have h3 : Real.exp (-(r * h)) * (Real.exp (-((r + μ ^ 2 / 2) * u)) * Real.exp (-μ * (x + μ * h)) *
      Real.exp ((-μ * √h) ^ 2 / 2)) =
        Real.exp (-((r + μ ^ 2 / 2) * (u + h))) * Real.exp (-μ * x) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, mul_pow, hh2]
    ring_nf
  calc _ = Real.exp (-(r * h)) * (Real.exp (-((r + μ ^ 2 / 2) * u)) *
        Real.exp (-μ * (x + μ * h)) * Real.exp ((-μ * √h) ^ 2 / 2)) * heatW (u + h) x := by ring
    _ = _ := by rw [h3]; ring

/-- Shifting the space variable commutes with the transition. -/
lemma evo_shift (μ r h b x : ℝ) (f : ℝ → ℝ) :
    evo μ r h (fun y => f (y - b)) x = evo μ r h f (x - b) := by
  unfold evo
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun z => congrArg f ?_))
  ring

lemma Adm.shift {f : ℝ → ℝ} (hf : Adm f) (b : ℝ) : Adm fun y => f (y - b) := by
  have := hf.comp_affine (-b) 1
  refine this.mono (hf.1.comp (measurable_id.sub_const b)) fun y => le_of_eq ?_
  congr 2; ring

end BlackScholesAmericanPutSharpCalendar
