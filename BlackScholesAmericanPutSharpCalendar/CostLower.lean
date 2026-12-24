/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import BlackScholesAmericanPutSharpCalendar.Cost

/-!
# The lower bound for the cost of a gap

For `r, σ, K > 0` a gap costs at least a multiple of `r K` times the length of a part of it, times a lower
bound for the probability of being well inside the exercise region during that part.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

lemma exc_eq_zero_of_le (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) {s t β y : ℝ}
    (hβ : exc r σ K t β = 0) (hst : s ≤ t) (hy : y ≤ β) : exc r σ K s y = 0 :=
  le_antisymm (((exc_mono_time hr hK hst y).trans (monotone_exc hr hσ hK t hy)).trans hβ.le)
    (exc_nonneg hr hK _ _)

lemma exp_neg_le_quadratic {e : ℝ} (he : 0 ≤ e) : Real.exp (-e) ≤ 1 - e + e ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg he
  have h2 : 0 < 1 - e + e ^ 2 / 2 := by nlinarith [sq_nonneg (e - 1)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h3 := mul_le_mul_of_nonneg_left h1 h2.le
  nlinarith [pow_nonneg he 4]

/-- The error term in `cost_short_ge` is smaller than any multiple of `δ`. -/
lemma short_error {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (σ β m : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Real.exp (-(d * (√δ)⁻¹)) *
      Real.exp ((σ * √δ + 1) ^ 2 / 2 + (σ * √δ + 1) * √δ * m + σ * β) ≤ η * δ := by
  have hexp : Tendsto (fun s : ℝ => (s⁻¹) ^ 2 * Real.exp (-(d * s⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-(d * u))) atTop (𝓝 0) := by
      have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have h2 := (this.comp (tendsto_id.const_mul_atTop hd)).const_mul (d ^ 2)⁻¹
      rw [mul_zero] at h2
      refine h2.congr fun u => ?_
      simp only [Function.comp, id]; field_simp
    exact h1.comp tendsto_inv_nhdsGT_zero
  have hs : Tendsto (fun δ : ℝ => √δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using Real.sqrt_pos.2 hδ
  have hcoef : Tendsto (fun s : ℝ => Real.exp ((σ * s + 1) ^ 2 / 2 + (σ * s + 1) * s * m + σ * β))
      (𝓝[>] 0) (𝓝 (Real.exp ((σ * 0 + 1) ^ 2 / 2 + (σ * 0 + 1) * 0 * m + σ * β))) :=
    ((by fun_prop : Continuous fun s : ℝ =>
      Real.exp ((σ * s + 1) ^ 2 / 2 + (σ * s + 1) * s * m + σ * β)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have herr := (hexp.mul hcoef).comp hs
  rw [zero_mul] at herr
  filter_upwards [herr.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with δ h1 hδ
  have hδ : 0 < δ := hδ
  simp only [Function.comp] at h1
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hpd : (√δ)⁻¹ ^ 2 * δ = 1 := by
    rw [inv_pow, Real.sq_sqrt hδ.le]; field_simp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1.le hδ.le)
  have e : ∀ a b c : ℝ, a * b * c * δ = (a * δ) * (b * c) := fun a b c => by ring
  rw [e, hpd, one_mul]

lemma short_exponent {σ δ β d y μ r : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hr : 0 ≤ r) (hd : 0 < d)
    (hy : y ≤ β - d) :
    Real.exp (-((√δ)⁻¹ * β)) * (Real.exp (((σ + (√δ)⁻¹) ^ 2 / 2 + (σ + (√δ)⁻¹) * μ - r) * δ) *
      Real.exp ((σ + (√δ)⁻¹) * y)) ≤ Real.exp (-(d * (√δ)⁻¹)) *
        Real.exp ((σ * √δ + 1) ^ 2 / 2 + (σ * √δ + 1) * √δ * |μ| + σ * β) := by
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hsd : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  set p := (√δ)⁻¹ with hp
  have hp0 : 0 < p := by positivity
  have hps : p * √δ = 1 := by rw [hp]; field_simp
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e0 : (σ + p) * √δ = σ * √δ + 1 := by rw [add_mul, hps]
  have e1 : (σ + p) ^ 2 * δ = (σ * √δ + 1) ^ 2 := by
    rw [← e0, mul_pow, sq (√δ), hsd]
  have e2 : (σ + p) * δ = (σ * √δ + 1) * √δ := by rw [← e0, mul_assoc, hsd]
  have e3 : (σ + p) * μ * δ ≤ (σ * √δ + 1) * √δ * |μ| := by
    rw [← e2, mul_right_comm]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have e4 : (σ + p) * y ≤ (σ + p) * (β - d) := mul_le_mul_of_nonneg_left hy (by positivity)
  have e5 : 0 ≤ r * δ := by positivity
  have e6 : 0 ≤ σ * d := by positivity
  have e7 : ((σ + p) ^ 2 / 2 + (σ + p) * μ - r) * δ =
      (σ + p) ^ 2 * δ / 2 + (σ + p) * μ * δ - r * δ := by ring
  rw [e7, e1]
  linarith

/-- Well inside the exercise region a short gap `δ` costs at least `K r δ / 2`. -/
lemma cost_short_ge (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {β d : ℝ} (hd : 0 < d) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, δ ≤ t → exc r σ K t β = 0 → ∀ y ≤ β - d,
      K * r * δ / 2 ≤ cost r σ K t δ y := by
  have hsq : Tendsto (fun δ : ℝ => K * r ^ 2 * δ / 2) (𝓝[>] 0) (𝓝 (K * r ^ 2 * 0 / 2)) :=
    ((by fun_prop : Continuous fun δ : ℝ => K * r ^ 2 * δ / 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [mul_zero, zero_div] at hsq
  have hKr : 0 < K * r / 4 := by positivity
  filter_upwards [short_error hd hKr σ β |drift r σ|, hsq.eventually (gt_mem_nhds hKr),
    self_mem_nhdsWithin] with δ h1 h2 hδ t hδt hβ y hy
  have hδ : 0 < δ := hδ
  have h4 := (short_exponent (μ := drift r σ) hσ hδ hr.le hd hy).trans h1
  set p := (√δ)⁻¹ with hp
  have hp0 : 0 ≤ p := by positivity
  have hyβ : y ≤ β := by linarith
  have hvt : val r σ K t y = K - Real.exp (σ * y) := by
    have := exc_eq_zero_of_le hr.le hσ hK.le hβ le_rfl hyβ
    unfold exc at this; linarith
  have hvs : ∀ z, val r σ K (t - δ) z ≤
      (K - Real.exp (σ * z)) + Real.exp (-(p * β)) * Real.exp ((σ + p) * z) := by
    intro z
    have hv : val r σ K (t - δ) z = (K - Real.exp (σ * z)) + exc r σ K (t - δ) z := by
      unfold exc; ring
    rw [hv]
    refine add_le_add_right ?_ _
    rcases le_total z β with hz | hz
    · rw [exc_eq_zero_of_le hr.le hσ hK.le hβ (by linarith) hz]; positivity
    · refine (exc_le hr.le hK.le _ z).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hz hp0
      linarith
  have h3 := evo_mono (μ := drift r σ) (r := r) (h := δ) (x := y) (adm_val hr.le hσ.le hK.le _)
    (((Adm.const K).sub (Adm.exp σ)).add ((Adm.exp (σ + p)).const_mul _)) hvs
  rw [evo_add ((Adm.const K).sub (Adm.exp σ)) ((Adm.exp (σ + p)).const_mul _),
    evo_sub (Adm.const K) (Adm.exp σ), evo_const, evo_stock hσ.ne' hδ.le, evo_const_mul,
    evo_exp hδ.le] at h3
  have h6 := exp_neg_le_quadratic (e := r * δ) (by positivity)
  have h7 : K * Real.exp (-(r * δ)) ≤ K * (1 - r * δ + (r * δ) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left h6 hK.le
  have h8 := mul_le_mul_of_nonneg_right h2.le hδ.le
  have h9 : K * (1 - r * δ + (r * δ) ^ 2 / 2) = K - K * r * δ + K * r ^ 2 * δ / 2 * δ := by ring
  unfold cost
  rw [hvt]
  linarith

/-- **Lower bound for the cost of a gap.** If prices up to `β` are in the exercise region and the
path is at or below `β - d` with probability at least `q` during `[h', h]`, then the gap costs at
least `K r e^{-r h} (h - h') q / 2`. -/
lemma hitP_le_cost (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {t h h' β d q x : ℝ} (hh' : 0 ≤ h')
    (hhh : h' < h) (hht : h ≤ t) (hd : 0 < d) (hβ : exc r σ K t β = 0) (hq0 : 0 ≤ q)
    (hq : ∀ u, h' ≤ u → u ≤ h → q ≤ hitP (drift r σ) u (β - d) x) :
    K * r * Real.exp (-(r * h)) * (h - h') * q / 2 ≤ cost r σ K t h x := by
  have hδt : Tendsto (fun N : ℕ => (h - h') / ((N : ℝ) + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => ?_⟩
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · exact div_pos (sub_pos.2 hhh) (by positivity)
  obtain ⟨N, hN⟩ := (hδt.eventually (cost_short_ge (β := β) hr hσ hK hd)).exists
  set δ := (h - h') / ((N : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 hhh) (by positivity)
  have hNδ : h = h' + ((N + 1 : ℕ) : ℝ) * δ := by rw [hδ]; push_cast; field_simp; ring
  have htel := cost_telescope (r := r) (σ := σ) (K := K) hr.le hσ.le hK.le t x hh' hδ0.le (N + 1)
  rw [← hNδ] at htel
  rw [htel]
  have hterm : ∀ j ∈ Finset.range (N + 1), K * r * δ / 2 * (Real.exp (-(r * h)) * q) ≤
      𝓔 (h' + j * δ) (cost r σ K (t - (h' + j * δ)) δ) x := by
    intro j hj
    have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Finset.mem_range.1 hj
    have hjh : h' + (j : ℝ) * δ + δ ≤ h := by
      have h1 := mul_le_mul_of_nonneg_right hj1 hδ0.le
      have h2 : h = h' + ((N : ℝ) + 1) * δ := by rw [hNδ]; push_cast; ring
      linarith
    have hu : 0 ≤ (j : ℝ) * δ := by positivity
    have hpt : ∀ y, K * r * δ / 2 * (Iic (β - d)).indicator (fun _ => (1 : ℝ)) y ≤
        cost r σ K (t - (h' + j * δ)) δ y := by
      intro y
      by_cases hy : y ≤ β - d
      · have h1 : (Iic (β - d)).indicator (fun _ => (1 : ℝ)) y = 1 :=
          indicator_of_mem (mem_Iic.2 hy) _
        rw [h1, mul_one]
        exact hN _ (by linarith)
          (exc_eq_zero_of_le hr.le hσ hK.le hβ (by linarith) le_rfl) y hy
      · have h1 : (Iic (β - d)).indicator (fun _ => (1 : ℝ)) y = 0 :=
          indicator_of_notMem (by simpa using hy) _
        rw [h1, mul_zero]
        exact cost_nonneg hr.le hK.le hδ0.le (by linarith) y
    refine le_trans ?_ (evo_mono ((adm_ind _).const_mul _) (adm_cost hr.le hσ.le hK.le _ _) hpt)
    rw [evo_const_mul, evo_ind]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 ?_)
      (hq _ (by linarith) (by linarith)) hq0 (Real.exp_pos _).le) (by positivity)
    nlinarith
  refine le_trans (le_of_eq ?_) (le_add_of_le_of_nonneg (Finset.sum_le_sum hterm)
    (cost_nonneg hr.le hK.le hh' (by linarith) x) |>.trans_eq (add_comm _ _))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : h - h' = ((N + 1 : ℕ) : ℝ) * δ := by linarith
  rw [this]; ring

end BlackScholesAmericanPutSharpCalendar
