/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import BlackScholesAmericanPutSharpCalendar.BridgeSeries
public import BlackScholesAmericanPutSharpCalendar.GaussianLimit
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Brownian motion exists

Mathlib defines Brownian motion (`IsBrownianReal`) but does not construct one. This file does, by
the Lévy-Ciesielski series. Independent standard normal variables multiply triangle waves, whose sum
is a Brownian bridge `U` on `[0, 1)`. Then `(1 + t) U (t / (1 + t))` is a Brownian motion on `[0, ∞)`.
The construction shows that the hypotheses of the theorems can be satisfied.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- Independent standard normal coefficients. -/
def coefMeasure : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure coefMeasure := by
  unfold coefMeasure; infer_instance

lemma map_coef (i : ℕ × ℕ) : coefMeasure.map (fun ω => ω i) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ : ℕ × ℕ => gaussianReal 0 1) i

lemma hasLaw_coef (i : ℕ × ℕ) : HasLaw (fun ω => ω i) (gaussianReal 0 1) coefMeasure :=
  ⟨(measurable_pi_apply i).aemeasurable, map_coef i⟩

lemma iIndepFun_coef : iIndepFun (fun (i : ℕ × ℕ) (ω : ℕ × ℕ → ℝ) => ω i) coefMeasure :=
  iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => gaussianReal 0 1) (X := fun _ x => x)
    fun _ => measurable_id

lemma isGaussianProcess_coef :
    IsGaussianProcess (fun (i : ℕ × ℕ) (ω : ℕ × ℕ → ℝ) => ω i) coefMeasure where
  hasGaussianLaw I :=
    iIndepFun.hasGaussianLaw (X := fun (i : I) (ω : ℕ × ℕ → ℝ) => ω i)
      (fun i => (hasLaw_coef i).hasGaussianLaw)
      (iIndepFun_coef.precomp Subtype.val_injective)

lemma memLp_coef (i : ℕ × ℕ) : MemLp (fun ω : ℕ × ℕ → ℝ => ω i) 2 coefMeasure :=
  (hasLaw_coef i).hasGaussianLaw.memLp_two

lemma integral_coef (i : ℕ × ℕ) : ∫ ω, ω i ∂coefMeasure = 0 := by
  rw [(hasLaw_coef i).integral_eq, integral_id_gaussianReal]

lemma cov_coef (i j : ℕ × ℕ) :
    cov[fun ω : ℕ × ℕ → ℝ => ω i, fun ω => ω j; coefMeasure] = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [covariance_self (hasLaw_coef i).aemeasurable, (hasLaw_coef i).variance_eq,
      variance_id_gaussianReal]
    simp
  · exact (iIndepFun_coef.indepFun h).covariance_eq_zero (memLp_coef i) (memLp_coef j)

/-- The time change from `[0, ∞)` to `[0, 1)`. -/
def clock (t : ℝ≥0) : ℝ := (t : ℝ) / (1 + t)

lemma clock_nonneg (t : ℝ≥0) : 0 ≤ clock t := by unfold clock; positivity

lemma clock_lt_one (t : ℝ≥0) : clock t < 1 := by
  unfold clock; rw [div_lt_one (by positivity)]; linarith

lemma continuous_clock : Continuous clock := by
  unfold clock
  exact Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity

/-- The size of the term of level `n` at time `t`. -/
def amp (n : ℕ) (t : ℝ≥0) : ℝ := tri (2 ^ n * clock t) / 2 * √(1 / 2) ^ n

/-- The term of level `n` of the series. -/
def level (n : ℕ) (t : ℝ≥0) (ω : ℕ × ℕ → ℝ) : ℝ := amp n t * ω (n, ⌊2 ^ n * clock t⌋₊)

/-- The partial sums of the series. -/
def partialPath (N : ℕ) (t : ℝ≥0) (ω : ℕ × ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, (1 + (t : ℝ)) * level n t ω

/-- The Brownian path with coefficients `ω`. -/
def brownPath (t : ℝ≥0) (ω : ℕ × ℕ → ℝ) : ℝ := (1 + (t : ℝ)) * ∑' n, level n t ω

lemma floor_eq_iff_nat (n : ℕ) (s t : ℝ≥0) :
    ⌊2 ^ n * clock s⌋₊ = ⌊2 ^ n * clock t⌋₊ ↔ ⌊2 ^ n * clock s⌋ = ⌊2 ^ n * clock t⌋ := by
  have h : ∀ t, ((⌊2 ^ n * clock t⌋₊ : ℕ) : ℤ) = ⌊2 ^ n * clock t⌋ := fun t =>
    Int.natCast_floor_eq_floor (mul_nonneg (by positivity) (clock_nonneg t))
  rw [← h s, ← h t]; exact Nat.cast_inj.symm

lemma amp_mul_amp (n : ℕ) (s t : ℝ≥0) :
    amp n s * amp n t = tri (2 ^ n * clock s) * tri (2 ^ n * clock t) / 4 * (1 / 2) ^ n := by
  have h : √(1 / 2 : ℝ) ^ n * √(1 / 2) ^ n = (1 / 2) ^ n := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  unfold amp; rw [← h]; ring

lemma isGaussianProcess_partialPath (N : ℕ) : IsGaussianProcess (partialPath N) coefMeasure := by
  classical
  refine isGaussianProcess_coef.of_isGaussianProcess fun t => ?_
  let f : ℕ → ℕ × ℕ := fun n => (n, ⌊2 ^ n * clock t⌋₊)
  refine ⟨(Finset.range N).image f, ∑ n : Finset.range N, ((1 + (t : ℝ)) * amp n t) •
    ContinuousLinearMap.proj (⟨f n, Finset.mem_image_of_mem f n.2⟩ :
      ((Finset.range N).image f : Finset (ℕ × ℕ))), fun ω => ?_⟩
  simp only [partialPath, level, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul]
  rw [← Finset.sum_coe_sort (Finset.range N)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [f]; ring

lemma memLp_term (n : ℕ) (t : ℝ≥0) :
    MemLp (fun ω => (1 + (t : ℝ)) * level n t ω) 2 coefMeasure :=
  ((memLp_coef _).const_mul _).const_mul _

lemma integral_partialPath (N : ℕ) (t : ℝ≥0) : ∫ ω, partialPath N t ω ∂coefMeasure = 0 := by
  unfold partialPath
  rw [integral_finsetSum _ fun n _ => (memLp_term n t).integrable one_le_two]
  refine Finset.sum_eq_zero fun n _ => ?_
  unfold level
  rw [integral_const_mul, integral_const_mul, integral_coef]; ring

lemma cov_partialPath (N : ℕ) (s t : ℝ≥0) :
    cov[partialPath N s, partialPath N t; coefMeasure] =
      (1 + (s : ℝ)) * (1 + t) * ∑ n ∈ Finset.range N, levelCov n (clock s) (clock t) := by
  change cov[fun ω => ∑ n ∈ Finset.range N, (1 + (s : ℝ)) * level n s ω,
    fun ω => ∑ n ∈ Finset.range N, (1 + (t : ℝ)) * level n t ω; coefMeasure] = _
  rw [covariance_fun_sum_fun_sum' (fun n _ => memLp_term n s) (fun n _ => memLp_term n t),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have e : ∀ m, cov[fun ω => (1 + (s : ℝ)) * level n s ω, fun ω => (1 + (t : ℝ)) * level m t ω;
      coefMeasure] = if n = m then (1 + (s : ℝ)) * (1 + t) * levelCov n (clock s) (clock t)
        else 0 := by
    intro m
    unfold level
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, cov_coef]
    by_cases h : n = m
    · subst h
      simp only [Prod.mk.injEq, true_and, ite_true, floor_eq_iff_nat]
      unfold levelCov
      rw [← amp_mul_amp]
      split_ifs <;> ring
    · rw [ite_eq_right h, ite_eq_right (by simp [h])]; ring
  simp_rw [e]
  rw [Finset.sum_ite_eq, ite_eq_left hn]

lemma bridgeCov_clock (s t : ℝ≥0) :
    (1 + (s : ℝ)) * (1 + t) * bridgeCov (clock s) (clock t) = min (s : ℝ) t := by
  have hs : (0 : ℝ) < 1 + s := by positivity
  have ht : (0 : ℝ) < 1 + t := by positivity
  have f0 : ∀ t, ⌊clock t⌋ = 0 := fun t =>
    Int.floor_eq_zero_iff.2 ⟨clock_nonneg t, clock_lt_one t⟩
  have fr : ∀ t, Int.fract (clock t) = clock t := fun t =>
    Int.fract_eq_self.2 ⟨clock_nonneg t, clock_lt_one t⟩
  unfold bridgeCov
  rw [f0, f0, ite_eq_left rfl, fr, fr]
  rcases le_total (s : ℝ) t with h | h
  · have : clock s ≤ clock t := by
      unfold clock; rw [div_le_div_iff₀ hs ht]; nlinarith
    rw [min_eq_left this, min_eq_left h]; unfold clock; field_simp; ring
  · have : clock t ≤ clock s := by
      unfold clock; rw [div_le_div_iff₀ ht hs]; nlinarith
    rw [min_eq_right this, min_eq_right h]; unfold clock; field_simp; ring

/-! ### Uniform convergence -/

/-- The coefficients of level `n` grow at most like `(5 / 4) ^ n`. -/
def Tame (ω : ℕ × ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ n k, k < 2 ^ n → |ω (n, k)| ≤ C * (5 / 4) ^ n

lemma ae_tame : ∀ᵐ ω ∂coefMeasure, Tame ω := by
  let F : ℕ → (ℕ × ℕ → ℝ) → ℝ≥0∞ := fun n ω =>
    ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal ((ω (n, k) / (5 / 4) ^ n) ^ 4)
  have hF : ∀ n, Measurable (F n) := fun n =>
    Finset.measurable_fun_sum _ fun k _ => by fun_prop
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ i : ℕ × ℕ,
      ∫⁻ ω, ENNReal.ofReal ((ω i) ^ 4) ∂coefMeasure = ENNReal.ofReal m := by
    refine ⟨∫ x, x ^ 4 ∂gaussianReal 0 1, fun i => ?_⟩
    have hint : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
      refine h.congr (ae_of_all _ fun x => ?_)
      simp [Even.pow_abs (by decide : Even 4)]
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity),
      ← map_coef i, lintegral_map (by fun_prop) (by fun_prop)]
  have hFint : ∀ n, ∫⁻ ω, F n ω ∂coefMeasure = ENNReal.ofReal (m * (512 / 625) ^ n) := by
    intro n
    have h1 : ∀ k, ∫⁻ ω, ENNReal.ofReal ((ω (n, k) / (5 / 4) ^ n) ^ 4) ∂coefMeasure =
        ENNReal.ofReal ((256 / 625) ^ n) * ENNReal.ofReal m := by
      intro k
      rw [← hm (n, k), ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow, ← pow_mul, mul_comm n 4, pow_mul, div_eq_mul_inv, ← inv_pow, mul_comm]
      norm_num
    simp only [F]
    rw [lintegral_finsetSum _ fun k _ => by fun_prop]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [← mul_assoc, ← mul_pow]; norm_num; ring
  have hfin : ∫⁻ ω, ∑' n, F n ω ∂coefMeasure ≠ ∞ := by
    rw [lintegral_tsum fun n => (hF n).aemeasurable]
    simp_rw [hFint]
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left m).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hF) hfin] with ω hω
  refine ⟨1 + (∑' n, F n ω).toReal, fun n k hk => ?_⟩
  have h1 : ENNReal.ofReal ((ω (n, k) / (5 / 4) ^ n) ^ 4) ≤ ∑' n, F n ω :=
    (Finset.single_le_sum (f := fun k => ENNReal.ofReal ((ω (n, k) / (5 / 4) ^ n) ^ 4))
      (fun _ _ => zero_le) (Finset.mem_range.2 hk)).trans
      (ENNReal.le_tsum (f := fun n => F n ω) n)
  have h2 : (ω (n, k) / (5 / 4) ^ n) ^ 4 ≤ (∑' n, F n ω).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 h1
  have h3 : |ω (n, k) / (5 / 4) ^ n| ≤ 1 + (∑' n, F n ω).toReal := by
    set z := ω (n, k) / (5 / 4) ^ n
    have hz : |z| ^ 4 = z ^ 4 := Even.pow_abs (by decide) z
    rcases le_total |z| 1 with h | h
    · have : 0 ≤ (∑' n, F n ω).toReal := ENNReal.toReal_nonneg
      linarith
    · have : |z| ≤ |z| ^ 4 := le_self_pow₀ h (by norm_num)
      linarith
  rwa [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (5 / 4) ^ n), div_le_iff₀ (by positivity)]
    at h3

lemma sqrt_half_lt : √(1 / 2 : ℝ) < 3 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma abs_level_le {ω : ℕ × ℕ → ℝ} {C : ℝ} (hC : ∀ n k, k < 2 ^ n → |ω (n, k)| ≤ C * (5 / 4) ^ n)
    (n : ℕ) (t : ℝ≥0) : |level n t ω| ≤ C * (15 / 16) ^ n := by
  have hk : ⌊2 ^ n * clock t⌋₊ < 2 ^ n := by
    rw [Nat.floor_lt (mul_nonneg (by positivity) (clock_nonneg t))]
    push_cast
    exact mul_lt_of_lt_one_right (by positivity) (clock_lt_one t)
  have h1 := hC n _ hk
  have ha0 : 0 ≤ amp n t := by
    unfold amp; exact mul_nonneg (div_nonneg (tri_nonneg _) (by norm_num)) (by positivity)
  have ha : amp n t ≤ (3 / 4) ^ n := by
    unfold amp
    have h2 : √(1 / 2 : ℝ) ^ n ≤ (3 / 4) ^ n :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) sqrt_half_lt.le n
    have h3 := tri_le_one (2 ^ n * clock t)
    have h4 := tri_nonneg (2 ^ n * clock t)
    have h5 : 0 ≤ √(1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  unfold level
  rw [abs_mul, abs_of_nonneg ha0]
  calc amp n t * |ω (n, ⌊2 ^ n * clock t⌋₊)|
      ≤ (3 / 4) ^ n * (C * (5 / 4) ^ n) :=
        mul_le_mul ha h1 (abs_nonneg _) (by positivity)
    _ = C * (15 / 16) ^ n := by
        rw [mul_left_comm, ← mul_pow]; norm_num

lemma continuous_level (n : ℕ) (ω : ℕ × ℕ → ℝ) : Continuous fun t => level n t ω := by
  have h := (continuous_mul_tri fun z => ω (n, z.toNat)).comp
    (continuous_const.mul continuous_clock : Continuous fun t => (2 : ℝ) ^ n * clock t)
  have h2 := h.mul_const (1 / 2 * √(1 / 2 : ℝ) ^ n)
  refine h2.congr fun t => ?_
  simp only [Function.comp_apply, Pi.mul_apply, Int.floor_toNat, level, amp]
  ring

lemma summable_bound (C : ℝ) : Summable fun n : ℕ => C * (15 / 16 : ℝ) ^ n :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C

lemma continuous_brownPath {ω : ℕ × ℕ → ℝ} (h : Tame ω) : Continuous fun t => brownPath t ω := by
  obtain ⟨C, hC⟩ := h
  refine Continuous.mul (by fun_prop) ?_
  exact continuous_tsum (fun n => continuous_level n ω) (summable_bound C)
    fun n t => abs_level_le hC n t

lemma tendsto_partialPath {ω : ℕ × ℕ → ℝ} (h : Tame ω) (t : ℝ≥0) :
    Tendsto (fun N => partialPath N t ω) atTop (𝓝 (brownPath t ω)) := by
  obtain ⟨C, hC⟩ := h
  have hs : Summable fun n => level n t ω :=
    Summable.of_norm_bounded (summable_bound C) fun n => abs_level_le hC n t
  unfold partialPath brownPath
  simp_rw [← Finset.mul_sum]
  exact hs.hasSum.tendsto_sum_nat.const_mul _

/-- The series is a Brownian motion. -/
theorem isBrownianReal_brownPath : IsBrownianReal brownPath coefMeasure := by
  obtain ⟨h1, h2, h3⟩ := gaussianProcess_of_tendsto (P := coefMeasure) (X := partialPath)
    (Z := brownPath) (C := fun s t => min (s : ℝ) t) isGaussianProcess_partialPath
    integral_partialPath
    (fun s t => by
      simp_rw [cov_partialPath]
      rw [← bridgeCov_clock]
      exact (tendsto_sum_levelCov _ _).const_mul _)
    (fun t => by
      filter_upwards [ae_tame] with ω hω using tendsto_partialPath hω t)
  have hpre : IsPreBrownianReal brownPath coefMeasure :=
    h1.isPreBrownianReal_of_covariance h2 fun s t hst => by
      rw [h3]; exact min_eq_left (by exact_mod_cast hst)
  exact { toIsPreBrownianReal := hpre
          cont := by filter_upwards [ae_tame] with ω hω using continuous_brownPath hω }

end BlackScholesAmericanPutSharpCalendar
