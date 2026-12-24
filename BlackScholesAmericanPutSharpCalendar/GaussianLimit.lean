/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Limits of centered Gaussian processes

If centered Gaussian processes converge almost surely at each time and their covariances converge,
then the limit is a centered Gaussian process with the limiting covariance.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

universe u v

namespace BlackScholesAmericanPutSharpCalendar

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- An almost sure limit of centered real Gaussian variables with converging variances. -/
lemma map_eq_gaussian_of_tendsto [hP : IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    {v : ℕ → ℝ≥0} {w : ℝ≥0} (hY : ∀ n, AEMeasurable (Y n) P)
    (hlaw : ∀ n, P.map (Y n) = gaussianReal 0 (v n)) (hv : Tendsto v atTop (𝓝 w))
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) :
    P.map Z = gaussianReal 0 w := by
  have hZm : AEMeasurable Z P := aemeasurable_of_tendsto_metrizable_ae atTop hY hZ
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZm).2 hP
  apply Measure.ext_of_charFun
  funext t
  have h1 : Tendsto (fun n => charFun (P.map (Y n)) t) atTop (𝓝 (charFun (P.map Z) t)) := by
    simp_rw [charFun_apply_real]
    rw [integral_map hZm (by fun_prop)]
    simp_rw [fun n => integral_map (μ := P) (hY n)
      (f := fun x : ℝ => Complex.exp (t * x * Complex.I)) (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · have := hY n
      fun_prop
    · filter_upwards with ω
      rw [show (t : ℂ) * (Y n ω : ℂ) * Complex.I = ((t * Y n ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hZ] with ω hω
      have hc : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I) := by fun_prop
      exact (hc.tendsto _).comp hω
  have h2 : Tendsto (fun n => charFun (P.map (Y n)) t) atTop
      (𝓝 (charFun (gaussianReal 0 w) t)) := by
    simp_rw [hlaw, charFun_gaussianReal]
    have hc : Continuous fun a : ℝ≥0 =>
        Complex.exp (t * ((0 : ℝ) : ℂ) * Complex.I - ((a : ℝ) : ℂ) * t ^ 2 / 2) := by fun_prop
    exact (hc.tendsto w).comp hv
  exact tendsto_nhds_unique h1 h2

variable {T : Type v}

/-- An almost sure limit of centered Gaussian processes with converging covariances. -/
lemma gaussianProcess_of_tendsto {X : ℕ → T → Ω → ℝ} {Z : T → Ω → ℝ} {C : T → T → ℝ}
    (hX : ∀ n, IsGaussianProcess (X n) P) (h0 : ∀ n t, P[X n t] = 0)
    (hC : ∀ s t, Tendsto (fun n => cov[X n s, X n t; P]) atTop (𝓝 (C s t)))
    (hZ : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => X n t ω) atTop (𝓝 (Z t ω))) :
    IsGaussianProcess Z P ∧ (∀ t, P[Z t] = 0) ∧ ∀ s t, cov[Z s, Z t; P] = C s t := by
  classical
  have hP : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
  have hZm : ∀ t, AEMeasurable (Z t) P := fun t =>
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hX n).aemeasurable t) (hZ t)
  -- the law of a finite linear combination
  have key : ∀ (I : Finset T) (c : I → ℝ), P.map (fun ω => ∑ i, c i * Z i ω) =
      gaussianReal 0 (∑ i, ∑ j, c i * c j * C i j).toNNReal := by
    intro I c
    have hm : ∀ n (i : I), MemLp (fun ω => c i * X n i ω) 2 P := fun n i =>
      ((hX n).hasGaussianLaw_eval i).memLp_two.const_mul _
    have hG : ∀ n, HasGaussianLaw (fun ω => ∑ i, c i * X n i ω) P := by
      intro n
      let L : (I → ℝ) →L[ℝ] ℝ := ∑ i, c i • ContinuousLinearMap.proj i
      have := ((hX n).hasGaussianLaw I).map_fun L
      refine this.congr (ae_of_all _ fun ω => ?_)
      simp [L, Finset.restrict_def]
    refine map_eq_gaussian_of_tendsto (Y := fun n ω => ∑ i, c i * X n i ω)
      (v := fun n => (∑ i, ∑ j, c i * c j * cov[X n i, X n j; P]).toNNReal)
      (fun n => (hG n).aemeasurable) (fun n => ?_) ?_ ?_
    · rw [(hG n).map_eq_gaussianReal]
      congr 1
      · rw [integral_finsetSum _ fun i _ => (hm n i).integrable one_le_two]
        simp [integral_const_mul, h0]
      · rw [variance_fun_sum (hm n)]
        simp_rw [covariance_const_mul_left, covariance_const_mul_right]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    · refine (continuous_real_toNNReal.tendsto _).comp ?_
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (hC i j).const_mul _
    · have : ∀ᵐ ω ∂P, ∀ i : I, Tendsto (fun n => X n i ω) atTop (𝓝 (Z i ω)) :=
        ae_all_iff.2 fun i => hZ i
      filter_upwards [this] with ω hω
      exact tendsto_finsetSum _ fun i _ => (hω i).const_mul _
  have hG : IsGaussianProcess Z P := by
    refine ⟨fun I => ?_⟩
    have hVm : AEMeasurable (fun ω => I.restrict (Z · ω)) P :=
      AEMeasurable.of_eval fun i => hZm i
    refine ⟨hVm, ?_⟩
    have : IsProbabilityMeasure (P.map fun ω => I.restrict (Z · ω)) :=
      (Measure.isProbabilityMeasure_map_iff hVm).2 hP
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    refine ⟨0, (∑ i : I, ∑ j : I, L (Pi.single i 1) * L (Pi.single j 1) * C i j).toNNReal, ?_⟩
    · rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hVm]
      rw [← key I fun i => L (Pi.single i 1)]
      congr 1
      funext ω
      have : L (I.restrict (Z · ω)) = ∑ i, L (Pi.single i 1) * Z i ω := by
        conv_lhs => rw [pi_eq_sum_univ' (I.restrict (Z · ω)), map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        congr 2
      simpa using this
  have hint : ∀ t, P[Z t] = 0 := by
    intro t
    have h := key {t} fun _ => 1
    have e : (fun ω => ∑ i : ({t} : Finset T), (1 : ℝ) * Z i ω) = Z t := by
      funext ω; simp
    rw [e] at h
    have := integral_map (hZm t) (f := fun x : ℝ => x) (by fun_prop)
    rw [← this, h, integral_id_gaussianReal]
  refine ⟨hG, hint, fun s t => ?_⟩
  -- the variance of a sum and of a difference
  have var2 : ∀ e : ℝ, Var[fun ω => Z s ω + e * Z t ω; P] =
      C s s + 2 * e * C s t + e ^ 2 * C t t := by
    intro e
    have m1 : ∀ n, MemLp (X n s) 2 P := fun n => ((hX n).hasGaussianLaw_eval s).memLp_two
    have m2 : ∀ n, MemLp (fun ω => e * X n t ω) 2 P := fun n =>
      ((hX n).hasGaussianLaw_eval t).memLp_two.const_mul _
    have hG2 : ∀ n, HasGaussianLaw (fun ω => X n s ω + e * X n t ω) P := by
      intro n
      let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + e • ContinuousLinearMap.snd ℝ ℝ ℝ
      refine (((hX n).hasGaussianLaw_prodMk (s := s) (t := t)).map_fun L).congr
        (ae_of_all _ fun ω => ?_)
      simp [L]
    have hvar : ∀ n, Var[fun ω => X n s ω + e * X n t ω; P] =
        cov[X n s, X n s; P] + 2 * e * cov[X n s, X n t; P] + e ^ 2 * cov[X n t, X n t; P] := by
      intro n
      rw [variance_fun_add (m1 n) (m2 n), covariance_const_mul_right, variance_const_mul,
        covariance_self (m1 n).aemeasurable,
        covariance_self ((hX n).aemeasurable t)]
      ring
    have hlim : Tendsto (fun n => Var[fun ω => X n s ω + e * X n t ω; P]) atTop
        (𝓝 (C s s + 2 * e * C s t + e ^ 2 * C t t)) := by
      simp_rw [hvar]
      exact ((hC s s).add ((hC s t).const_mul _)).add ((hC t t).const_mul _)
    have hnn : 0 ≤ C s s + 2 * e * C s t + e ^ 2 * C t t :=
      ge_of_tendsto' hlim fun n => variance_nonneg _ _
    have hlaw : P.map (fun ω => Z s ω + e * Z t ω) =
        gaussianReal 0 (C s s + 2 * e * C s t + e ^ 2 * C t t).toNNReal := by
      refine map_eq_gaussian_of_tendsto (Y := fun n ω => X n s ω + e * X n t ω)
        (v := fun n => (Var[fun ω => X n s ω + e * X n t ω; P]).toNNReal)
        (fun n => (hG2 n).aemeasurable) (fun n => ?_)
        ((continuous_real_toNNReal.tendsto _).comp hlim) ?_
      · rw [(hG2 n).map_eq_gaussianReal]
        congr 1
        rw [integral_add ((m1 n).integrable one_le_two) ((m2 n).integrable one_le_two),
          integral_const_mul, h0, h0]
        simp
      · filter_upwards [hZ s, hZ t] with ω h1 h2
        exact h1.add (h2.const_mul _)
    have hm : AEMeasurable (fun ω => Z s ω + e * Z t ω) P := (hZm s).add ((hZm t).const_mul _)
    have h := variance_map (X := id) (μ := P) (Y := fun ω => Z s ω + e * Z t ω)
      aemeasurable_id hm
    rw [hlaw, variance_id_gaussianReal, Real.coe_toNNReal _ hnn] at h
    exact h.symm
  have ms := (hG.hasGaussianLaw_eval s).memLp_two
  have mt := (hG.hasGaussianLaw_eval t).memLp_two
  have hv : ∀ e : ℝ, Var[fun ω => Z s ω + e * Z t ω; P] =
      Var[Z s; P] + 2 * e * cov[Z s, Z t; P] + e ^ 2 * Var[Z t; P] := by
    intro e
    rw [variance_fun_add ms (mt.const_mul _), covariance_const_mul_right, variance_const_mul]
    ring
  have h1 := (hv 1).symm.trans (var2 1)
  have h2 := (hv (-1)).symm.trans (var2 (-1))
  linarith

end BlackScholesAmericanPutSharpCalendar
