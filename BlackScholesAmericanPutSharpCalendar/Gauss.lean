/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Cost

/-!
# Moments and tails of the standard normal law
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

lemma integral_z : ∫ z, z ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal

lemma integral_z_sq : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

lemma integral_z_cube : ∫ z, z ^ 3 ∂gaussianReal 0 1 = 0 := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  have h1 : ∫ z, z ^ 3 ∂gaussianReal 0 1 = ∫ z, (-z) ^ 3 ∂gaussianReal 0 1 := by
    nth_rewrite 1 [← h]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have h2 : ∫ z : ℝ, (-z) ^ 3 ∂gaussianReal 0 1 = -∫ z, z ^ 3 ∂gaussianReal 0 1 := by
    rw [← integral_neg]; congr 1; funext z; ring
  linarith

/-- The fourth moment of the standard normal law. -/
def mom4 : ℝ := ∫ z, z ^ 4 ∂gaussianReal 0 1

lemma mom4_nonneg : 0 ≤ mom4 := integral_nonneg fun _ => by positivity

lemma integrable_z_pow (n : ℕ) : Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 1) :=
  (Adm.id.pow n).integrable

lemma integral_quad (a b c : ℝ) : ∫ z, (a + b * z + c * z ^ 2) ∂gaussianReal 0 1 = a + c := by
  have h1 : Integrable (fun z : ℝ => b * z) (gaussianReal 0 1) := (Adm.id.const_mul b).integrable
  have h2 := (integrable_z_pow 2).const_mul c
  have h3 : Integrable (fun z : ℝ => a + b * z) (gaussianReal 0 1) := (integrable_const a).add h1
  rw [integral_add h3 h2, integral_add (integrable_const a) h1,
    integral_const_mul, integral_const_mul, integral_z, integral_z_sq]
  simp

lemma integral_quartic (a b c d e : ℝ) :
    ∫ z, (a + b * z + c * z ^ 2 + d * z ^ 3 + e * z ^ 4) ∂gaussianReal 0 1 =
      a + c + e * mom4 := by
  have h1 : Integrable (fun z : ℝ => a + b * z + c * z ^ 2) (gaussianReal 0 1) :=
    (((Adm.const a).add (Adm.id.const_mul b)).add ((Adm.id.pow 2).const_mul c)).integrable
  have h3 := (integrable_z_pow 3).const_mul d
  have h4 := (integrable_z_pow 4).const_mul e
  have h5 : Integrable (fun z : ℝ => a + b * z + c * z ^ 2 + d * z ^ 3) (gaussianReal 0 1) :=
    h1.add h3
  rw [integral_add h5 h4, integral_add h1 h3, integral_const_mul, integral_const_mul,
    integral_quad, integral_z_cube, mom4]
  simp

/-- The Gaussian upper tail bound. -/
lemma measure_tail_le {u h m : ℝ} (hu : 0 ≤ u) (huh : u ≤ h) (hh : 0 < h) (hm : 0 ≤ m) :
    (gaussianReal 0 1).real {z | √u * z ≤ -m} ≤ Real.exp (-(m ^ 2 / (2 * h))) := by
  have h1 : (gaussianReal 0 1).real {z | √u * z ≤ -m} ≤
      ∫ z, Real.exp (-(m / h * m)) * Real.exp ((-(m / h) * √u) * z) ∂gaussianReal 0 1 := by
    rw [← integral_indicator_one (measurableSet_le (by fun_prop) measurable_const)]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator
      (measurableSet_le (by fun_prop) measurable_const))
      ((integrable_exp_mul_gaussianReal _).const_mul _) fun z => ?_
    by_cases hz : √u * z ≤ -m
    · have h2 : ({z | √u * z ≤ -m} : Set ℝ).indicator (1 : ℝ → ℝ) z = 1 := by simp [hz]
      rw [h2, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have : 0 ≤ m / h := by positivity
      nlinarith
    · have h2 : ({z | √u * z ≤ -m} : Set ℝ).indicator (1 : ℝ → ℝ) z = 0 := by simp [hz]
      rw [h2]; positivity
  refine h1.trans ?_
  rw [integral_const_mul, integral_exp_gaussian, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [mul_pow, Real.sq_sqrt hu, neg_sq]
  have h3 : (m / h) ^ 2 * u ≤ (m / h) ^ 2 * h := by gcongr
  have h4 : (m / h) ^ 2 * h = m ^ 2 / h := by field_simp
  have h5 : m / h * m = m ^ 2 / h := by ring
  have h6 : m ^ 2 / (2 * h) = m ^ 2 / h / 2 := by field_simp
  rw [h5, h6]
  linarith

lemma hitP_le {μ u h m c x : ℝ} (hu : 0 ≤ u) (huh : u ≤ h) (hh : 0 < h) (hm : 0 ≤ m)
    (hc : c ≤ x - |μ| * h - m) : hitP μ u c x ≤ Real.exp (-(m ^ 2 / (2 * h))) := by
  refine le_trans (measureReal_mono fun z hz => ?_) (measure_tail_le hu huh hh hm)
  simp only [mem_ofPred_eq] at hz ⊢
  have h1 : -(|μ| * h) ≤ μ * u := by
    have h2 : |μ * u| ≤ |μ| * h := by
      rw [abs_mul, abs_of_nonneg hu]; gcongr
    linarith [neg_abs_le (μ * u)]
  linarith

/-- The Gaussian lower tail bound. -/
lemma le_measure_tail {a : ℝ} (ha : 0 ≤ a) :
    (√(2 * Real.pi))⁻¹ * Real.exp (-((a + 1) ^ 2 / 2)) ≤ (gaussianReal 0 1).real (Iic (-a)) := by
  have h1 : (gaussianReal 0 1).real (Icc (-a - 1) (-a)) ≤ (gaussianReal 0 1).real (Iic (-a)) :=
    measureReal_mono Icc_subset_Iic_self
  refine le_trans ?_ h1
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  have h2 : ∫ _ in Icc (-a - 1) (-a), (√(2 * Real.pi))⁻¹ * Real.exp (-((a + 1) ^ 2 / 2)) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-((a + 1) ^ 2 / 2)) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]; simp
  rw [← h2]
  refine setIntegral_mono_on (integrableOn_const (by simp)) (integrable_gaussianPDFReal _ _).integrableOn
    measurableSet_Icc fun z hz => ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [hz.1, hz.2]

/-- The constant in the lower tail bound. -/
def tailC : ℝ := (√(2 * Real.pi))⁻¹

lemma tailC_pos : 0 < tailC := by unfold tailC; positivity

lemma le_hitP {μ u c x a : ℝ} (ha : 0 ≤ a) (hc : x + μ * u - a * √u ≤ c) :
    tailC * Real.exp (-((a + 1) ^ 2 / 2)) ≤ hitP μ u c x := by
  refine (le_measure_tail ha).trans (measureReal_mono fun z hz => ?_)
  simp only [mem_Iic, mem_ofPred_eq] at hz ⊢
  have := mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg u)
  linarith

lemma hitP_pos {μ u c x : ℝ} (hu : 0 < u) : 0 < hitP μ u c x := by
  have hs := Real.sqrt_pos.2 hu
  refine lt_of_lt_of_le ?_ (le_hitP (a := |x + μ * u - c| / √u) (by positivity) ?_)
  · have := tailC_pos; positivity
  · rw [div_mul_cancel₀ _ hs.ne']; linarith [le_abs_self (x + μ * u - c)]

end BlackScholesAmericanPutSharpCalendar
