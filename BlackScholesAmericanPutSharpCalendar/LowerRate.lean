/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import BlackScholesAmericanPutSharpCalendar.LowerConst

/-!
# A good time, and the scales of the lower bound

Let `r, σ, K, T > 0`. The boundary is monotone, so at some time to go slightly below `T` it has a linear
modulus of continuity. The heat kernel is bounded from both sides, and the conditions on
the scales hold for all large `k`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

/-- A time to go `t₀` shortly before `T` at which the boundary is close to its value at `T` and has a
linear modulus of continuity. -/
lemma exists_good_time (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T δ : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) : ∃ t₀, 0 < t₀ ∧ t₀ < T ∧ bd r σ K t₀ < bd r σ K T + δ ∧ ∃ L ρ : ℝ, 0 ≤ L ∧
      0 < ρ ∧ ∀ t, |t - t₀| < ρ → |bd r σ K t - bd r σ K t₀| ≤ L * |t - t₀| := by
  have hmono : Monotone fun t => -bd r σ K t := (antitone_bd hr hσ hK).neg
  have h1 : ∀ᶠ t in 𝓝 T, bd r σ K t < bd r σ K T + δ :=
    (continuous_bd hr hσ hK).continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.1 h1
  set l := max (T - s) 0 with hl
  have hlT : l < T := max_lt (by linarith) hT
  have h2 : ∃ t ∈ Ioo l T, DifferentiableAt ℝ (fun t => -bd r σ K t) t := by
    by_contra hcon
    push Not at hcon
    have h3 : volume (Ioo l T) = 0 :=
      measure_mono_null (fun t ht => hcon t ht) (ae_iff.1 hmono.ae_differentiableAt)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
    linarith
  obtain ⟨t₀, ⟨ht1, ht2⟩, hd⟩ := h2
  have ht0 : 0 < t₀ := (le_max_right _ _).trans_lt ht1
  refine ⟨t₀, ht0, ht2, hball ?_, ?_⟩
  · rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_left (T - s) 0]
    · linarith
  · obtain ⟨L, hL⟩ := hd.hasDerivAt.isBigO_sub.bound
    obtain ⟨ρ, hρ, hball2⟩ := Metric.eventually_nhds_iff.1 hL
    refine ⟨max L 0, ρ, le_max_right _ _, hρ, fun t ht => ?_⟩
    have h3 := hball2 (by rwa [Real.dist_eq])
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h3
    have e : |bd r σ K t - bd r σ K t₀| = |-bd r σ K t - -bd r σ K t₀| := by
      rw [← abs_neg]; ring_nf
    rw [e]
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- An upper bound for the transported heat kernel. -/
lemma heatV_le (μ r : ℝ) {u : ℝ} (hu : 0 < u) (Z : ℝ) : heatV μ r u Z ≤
    Real.exp (-(r * u)) * (2 * Real.exp (2 * μ ^ 2 * u) / u * Real.exp (-(Z ^ 2 / (8 * u)))) := by
  rcases le_or_gt Z 0 with hZ | hZ
  · refine le_trans ?_ (by positivity : (0 : ℝ) ≤ _)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (heatW_nonpos hu.le hZ))
  have hs : 0 < √u := Real.sqrt_pos.2 hu
  have hs2 : √u ^ 2 = u := Real.sq_sqrt hu.le
  -- the linear factor
  have h1 : Z / √u * Real.exp (-(Z ^ 2 / (4 * u))) ≤ 2 := by
    have e1 := Real.add_one_le_exp (Z ^ 2 / (4 * u))
    have e2 : Z / √u ≤ 2 * (Z ^ 2 / (4 * u) + 1) := by
      have : Z ^ 2 / (4 * u) = (Z / √u) ^ 2 / 4 := by rw [div_pow, hs2]; field_simp
      rw [this]; nlinarith [sq_nonneg (Z / √u - 1)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have h2 : -μ * Z - Z ^ 2 / (8 * u) ≤ 2 * μ ^ 2 * u := by
    have : 0 ≤ (Z + 4 * μ * u) ^ 2 / (8 * u) := by positivity
    have e : (Z + 4 * μ * u) ^ 2 / (8 * u) = Z ^ 2 / (8 * u) + μ * Z + 2 * μ ^ 2 * u := by
      field_simp; ring
    linarith
  have h3 : Real.exp (-μ * Z) * Real.exp (-(Z ^ 2 / (2 * u))) ≤
      Real.exp (2 * μ ^ 2 * u) * (Real.exp (-(Z ^ 2 / (4 * u))) *
        Real.exp (-(Z ^ 2 / (8 * u)))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : Z ^ 2 / (2 * u) = Z ^ 2 / (4 * u) + Z ^ 2 / (8 * u) + Z ^ 2 / (8 * u) := by
      field_simp; ring
    linarith
  have h4 : Real.exp (-((r + μ ^ 2 / 2) * u)) ≤ Real.exp (-(r * u)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sq_nonneg μ) hu.le])
  have h5 : Real.exp (-μ * Z) * heatW u Z ≤
      2 * Real.exp (2 * μ ^ 2 * u) / u * Real.exp (-(Z ^ 2 / (8 * u))) := by
    calc _ = Z * (u * √u)⁻¹ * (Real.exp (-μ * Z) * Real.exp (-(Z ^ 2 / (2 * u)))) := by
          unfold heatW; ring
      _ ≤ Z * (u * √u)⁻¹ * (Real.exp (2 * μ ^ 2 * u) * (Real.exp (-(Z ^ 2 / (4 * u))) *
            Real.exp (-(Z ^ 2 / (8 * u))))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (Z / √u * Real.exp (-(Z ^ 2 / (4 * u)))) *
            (Real.exp (2 * μ ^ 2 * u) / u * Real.exp (-(Z ^ 2 / (8 * u)))) := by
          field_simp
      _ ≤ 2 * (Real.exp (2 * μ ^ 2 * u) / u * Real.exp (-(Z ^ 2 / (8 * u)))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  exact mul_le_mul h4 h5 (mul_nonneg (Real.exp_pos _).le (heatW_nonneg hu.le hZ.le))
    (Real.exp_pos _).le

/-- A lower bound for the transported heat kernel at positive times and distances. -/
lemma le_heatV (μ : ℝ) {r u c U ρ Y Z : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hcu : c ≤ u) (huU : u ≤ U)
    (hρ : 0 < ρ) (hρZ : ρ ≤ Z) (hZY : Z ≤ Y) :
    Real.exp (-((r + μ ^ 2 / 2) * U)) * (Real.exp (-(|μ| * Y)) *
      (ρ * (U * √U)⁻¹ * Real.exp (-(Y ^ 2 / (2 * c))))) ≤ heatV μ r u Z := by
  have hu : 0 < u := hc.trans_le hcu
  have hU : 0 < U := hu.trans_le huU
  have hZ : 0 < Z := hρ.trans_le hρZ
  unfold heatV heatW
  have h1 : Real.exp (-((r + μ ^ 2 / 2) * U)) ≤ Real.exp (-((r + μ ^ 2 / 2) * u)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left huU (by positivity)))
  have h2 : Real.exp (-(|μ| * Y)) ≤ Real.exp (-μ * Z) := by
    refine Real.exp_le_exp.2 ?_
    have e1 : |μ| * Z ≤ |μ| * Y := mul_le_mul_of_nonneg_left hZY (abs_nonneg _)
    have e2 : μ * Z ≤ |μ| * Z := mul_le_mul_of_nonneg_right (le_abs_self _) hZ.le
    linarith
  have h3 : Real.exp (-(Y ^ 2 / (2 * c))) ≤ Real.exp (-(Z ^ 2 / (2 * u))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    gcongr
  have h4 : (U * √U)⁻¹ ≤ (u * √u)⁻¹ := by gcongr
  gcongr

/-- `k ^ n` is beaten by `exp (c √k)`. -/
lemma tendsto_pow_mul_exp_sqrt (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ n * Real.exp (-(c * √(k : ℝ)))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * n)).comp
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  have h2 := h1.const_mul ((c ^ (2 * n))⁻¹)
  rw [mul_zero] at h2
  refine h2.congr fun k => ?_
  simp only [Function.comp]
  have e1 : (c * √(k : ℝ)) ^ (2 * n) = c ^ (2 * n) * (k : ℝ) ^ n := by
    rw [mul_pow, pow_mul √(k : ℝ), Real.sq_sqrt (by positivity)]
  rw [e1]; field_simp

/-- The conditions on the number `k` of dates, in terms of `d = 1 / k`. -/
lemma eventually_scales {P y₀ η t₀ ρ' L ρ ε₀ G μ A : ℝ} (hP : 0 < P) (hy₀ : 0 < y₀) (hη : 0 < η)
    (ht₀ : 0 < t₀) (hρ' : 0 < ρ') (hρ : 0 < ρ) (hε₀ : 0 < ε₀) (hG : 0 < G) (hA : 0 < A) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ ((k : ℝ)⁻¹) ^ 3 * P ≤ min 1 y₀ ∧ |μ| * (((k : ℝ)⁻¹) ^ 3 * P) ≤ η ∧
      ((k : ℝ) + 1) * (((k : ℝ)⁻¹) ^ 3 * P) ^ 2 ≤ t₀ ∧ (k : ℝ) * (((k : ℝ)⁻¹) ^ 3 * P) ^ 2 < ρ' ∧
      L * ((k : ℝ) * (((k : ℝ)⁻¹) ^ 3 * P) ^ 2) ≤ ((k : ℝ)⁻¹) ^ 4 * P⁻¹ / 2 ∧
      ((k : ℝ)⁻¹) ^ 4 ≤ ρ ∧
      2 * Real.exp (2 * μ ^ 2) * (k : ℝ) ^ 7 * Real.exp (-((k : ℝ) / 32)) ≤ ε₀ ∧
      (k : ℝ) ^ 24 * Real.exp (-(A * √(k : ℝ))) ≤ G := by
  have hd : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hpoly : ∀ (f : ℝ → ℝ), Continuous f → f 0 = 0 → ∀ c > 0,
      ∀ᶠ k : ℕ in atTop, f ((k : ℝ)⁻¹) < c := by
    intro f hf h0 c hc
    have := (hf.tendsto 0).comp hd
    rw [h0] at this
    exact this.eventually (gt_mem_nhds hc)
  have h1 := hpoly (fun d => d ^ 3 * P) (by fun_prop) (by simp) (min 1 y₀) (by positivity)
  have h2 := hpoly (fun d => |μ| * (d ^ 3 * P)) (by fun_prop) (by simp) η hη
  have h3 := hpoly (fun d => (d ^ 5 + d ^ 6) * P ^ 2) (by fun_prop) (by simp) t₀ ht₀
  have h4 := hpoly (fun d => d ^ 5 * P ^ 2) (by fun_prop) (by simp) ρ' hρ'
  have h5 := hpoly (fun d => L * (d * P ^ 2)) (by fun_prop) (by simp) (P⁻¹ / 2) (by positivity)
  have h6 := hpoly (fun d => d ^ 4) (by fun_prop) (by simp) ρ hρ
  have h7 : ∀ᶠ k : ℕ in atTop,
      2 * Real.exp (2 * μ ^ 2) * (k : ℝ) ^ 7 * Real.exp (-((k : ℝ) / 32)) < ε₀ := by
    have e1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 32))
    have e2 := e1.const_mul (2 * Real.exp (2 * μ ^ 2) * 32 ^ 7)
    rw [mul_zero] at e2
    refine (e2.eventually (gt_mem_nhds hε₀)).mono fun k hk => lt_of_eq_of_lt ?_ hk
    simp only [Function.comp]; rw [div_pow]; field_simp
  have h8 := (tendsto_pow_mul_exp_sqrt 24 hA).eventually (gt_mem_nhds hG)
  filter_upwards [eventually_ge_atTop 2, h1, h2, h3, h4, h5, h6, h7, h8]
    with k hk h1 h2 h3 h4 h5 h6 h7 h8
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkd : (k : ℝ) * (k : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hk0.ne'
  set d := (k : ℝ)⁻¹ with hd
  have hd0 : 0 < d := by positivity
  have e1 : (k : ℝ) * (d ^ 3 * P) ^ 2 = d ^ 5 * P ^ 2 := by
    calc _ = (k * d) * (d ^ 5 * P ^ 2) := by ring
      _ = _ := by rw [hkd, one_mul]
  refine ⟨hk, h1.le, h2.le, ?_, ?_, ?_, h6.le, h7.le, h8.le⟩
  · rw [add_mul, e1]; refine le_trans (le_of_eq ?_) h3.le; ring
  · rw [e1]; exact h4
  · rw [e1]
    have := mul_le_mul_of_nonneg_left h5.le (by positivity : 0 ≤ d ^ 4)
    calc _ = d ^ 4 * (L * (d * P ^ 2)) := by ring
      _ ≤ _ := this
      _ = _ := by ring

end BlackScholesAmericanPutSharpCalendar
