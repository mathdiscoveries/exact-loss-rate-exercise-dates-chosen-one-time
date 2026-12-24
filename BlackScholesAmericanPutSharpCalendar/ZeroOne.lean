/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import BlackScholesAmericanPutSharpCalendar.MarkovStep

/-!
# Events known at time zero

Every event of the augmented filtration at time `0` has probability `0` or `1`. So on a schedule
whose current date is almost surely `0`, the next date is almost surely a constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0}

/-- An event known at time `0` is independent of the values of the path at finitely many times. -/
lemma setIntegral_zero (hB : IsBrownianReal B P) {A : Set Ω}
    (hA : MeasurableSet[augFiltration P B 0] A) (I : Finset ℝ≥0) {g : (I → ℝ) → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∫ ω in A, g (fun t => B t ω) ∂P = P.real A * ∫ ω, g (fun t => B t ω) ∂P := by
  classical
  have hP := brownian_prob hB
  have hB' := hB.toIsPreBrownianReal
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ≥0, e = fun n : ℕ => 1 / ((n : ℝ≥0) + 1) := ⟨_, rfl⟩
  have he0 : ∀ n, 0 < e n := fun n => by rw [he]; positivity
  have het : Tendsto e atTop (𝓝 0) := by rw [he]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨X, hX⟩ : ∃ X : ℕ → Ω → I → ℝ, X = fun n ω (t : I) => B (e n + t) ω - B (e n) ω :=
    ⟨_, rfl⟩
  have hXm : ∀ n, AEMeasurable (X n) P := fun n => by
    rw [hX]; exact AEMeasurable.of_eval fun t => (hB'.aemeasurable _).sub (hB'.aemeasurable _)
  have hgm : ∀ n, AEStronglyMeasurable (fun ω => g (X n ω)) P := fun n =>
    (hg.measurable.comp_aemeasurable (hXm n)).aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => g (X n ω)) atTop (𝓝 (g fun t => B t ω)) := by
    filter_upwards [hB.cont, hB'.eval_zero_ae_eq_zero] with ω h1 h2
    refine (hg.tendsto _).comp (tendsto_pi_nhds.2 fun t => ?_)
    have h3 : Tendsto (fun n => B (e n + t) ω - B (e n) ω) atTop (𝓝 (B (0 + t) ω - B 0 ω)) :=
      ((h1.tendsto _).comp (het.add_const _)).sub ((h1.tendsto _).comp het)
    rw [zero_add, h2, sub_zero] at h3
    rw [hX]; exact h3
  have hstep : ∀ n, ∫ ω in A, g (X n ω) ∂P = P.real A * ∫ ω, g (X n ω) ∂P := by
    intro n
    obtain ⟨D, hD, hAD⟩ := exists_natural (he0 n) hA
    have hDn := nullMeasurableSet_natural hB'.aemeasurable hD
    rw [setIntegral_congr_set hAD, measureReal_congr hAD]
    rw [natural_eq_comap] at hD
    obtain ⟨D', hD', rfl⟩ := hD
    have hφ : Measurable (D'.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hD'
    have hψ : Measurable fun (f : ℝ≥0 → ℝ) (t : I) => f (t : ℝ≥0) := by fun_prop
    have hind := (hB'.indepFun_shift (e n)).symm.comp hφ hψ
    have hind2 := hind.comp measurable_id hg.measurable
    set D := (fun ω (v : Iic (e n)) => B v ω) ⁻¹' D' with hDdef
    have h1 : (fun ω => D.indicator (fun _ => (1 : ℝ)) ω * g (X n ω)) =
        D.indicator fun ω => g (X n ω) := by
      ext ω; by_cases h : ω ∈ D <;> simp [h]
    have h2 := hind2.integral_fun_mul_eq_mul_integral
      ((aemeasurable_const.indicator₀ hDn).aestronglyMeasurable) (by have h := hgm n; rw [hX] at h; exact h)
    have h3 : ∫ ω, D.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real D := by
      rw [integral_indicator₀ hDn]; simp
    rw [← integral_indicator₀ hDn, ← h1, ← h3]
    rw [hX]; exact h2
  refine tendsto_nhds_unique ?_ ((tendsto_integral_of_dominated_convergence (fun _ => C) hgm
    (integrable_const C) (fun n => ae_of_all _ fun ω => hC _) hlim).const_mul (P.real A))
  simp only [← hstep]
  exact tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hgm n).restrict)
    (integrable_const C) (fun n => ae_of_all _ fun ω => hC _) (ae_restrict_of_ae hlim)

/-- **Events known at time `0` are trivial.** -/
theorem prob_zero_or_one (hB : IsBrownianReal B P) {A : Set Ω} (hA : InFiltration P B 0 A) :
    P A = 0 ∨ P A = 1 := by
  classical
  have hP := brownian_prob hB
  have hB' := hB.toIsPreBrownianReal
  rw [inFiltration_iff] at hA
  have hAn := nullMeasurableSet_aug hB'.aemeasurable hA
  have hfin : ∀ I : Finset ℝ≥0, IndepFun (A.indicator fun _ => (1 : ℝ)) (fun ω (t : I) => B t ω) P := by
    intro I
    have hYm : AEMeasurable (fun ω (t : I) => B t ω) P :=
      AEMeasurable.of_eval fun t => hB'.aemeasurable _
    have hYm' : AEMeasurable (fun ω (t : I) => B t ω) (P.restrict A) := hYm.restrict
    have heq : (P.restrict A).map (fun ω (t : I) => B t ω) =
        P A • P.map (fun ω (t : I) => B t ω) := by
      have : IsFiniteMeasure (P A • P.map (fun ω (t : I) => B t ω)) :=
        Measure.smul_finite _ (measure_ne_top _ _)
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
      rw [integral_map hYm' f.continuous.aestronglyMeasurable, integral_smul_measure,
        integral_map hYm f.continuous.aestronglyMeasurable, smul_eq_mul]
      exact setIntegral_zero hB hA I f.continuous fun x => f.norm_coe_le_norm x
    have hmul : ∀ S, MeasurableSet S → P (A ∩ (fun ω (t : I) => B t ω) ⁻¹' S) =
        P A * P ((fun ω (t : I) => B t ω) ⁻¹' S) := fun S hS => by
      have h1 := congrArg (fun m => m S) heq
      simp only [Measure.smul_apply, smul_eq_mul] at h1
      rw [Measure.map_apply_of_aemeasurable hYm' hS, Measure.map_apply_of_aemeasurable hYm hS,
        Measure.restrict_apply₀ (hYm'.nullMeasurable hS), inter_comm] at h1
      exact h1
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ ht
    have hYt : NullMeasurableSet ((fun ω (t : I) => B t ω) ⁻¹' t) P := hYm.nullMeasurable ht
    rcases Set.indicator_const_preimage A s (1 : ℝ) with h | h | h | h
    · rw [h]; simp
    · rw [h]; exact hmul t ht
    · rw [h]
      have h2 := measure_inter_add_sdiff₀ ((fun ω (t : I) => B t ω) ⁻¹' t) hAn
      have h3 : Aᶜ ∩ (fun ω (t : I) => B t ω) ⁻¹' t = (fun ω (t : I) => B t ω) ⁻¹' t \ A := by
        ext; simp [and_comm]
      have h4 := prob_compl_eq_one_sub₀ hAn
      rw [inter_comm, hmul t ht] at h2
      rw [h3, h4, ENNReal.sub_mul fun _ _ => measure_ne_top _ _, one_mul]
      exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        (by rw [add_comm]; exact h2)
    · rw [h]; simp
  have hall := IndepFun.indepFun_process₀ (aemeasurable_const.indicator₀ hAn)
    (fun t => hB'.aemeasurable t) hfin
  obtain ⟨D, hD, hAD⟩ := exists_natural (zero_lt_one (α := ℝ≥0)) hA
  rw [natural_eq_comap] at hD
  obtain ⟨D', hD', rfl⟩ := hD
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hall
  have h1 := hall {1} ((fun (f : ℝ≥0 → ℝ) (v : Iic (1 : ℝ≥0)) => f v) ⁻¹' D')
    (measurableSet_singleton _) ((by fun_prop : Measurable fun (f : ℝ≥0 → ℝ)
      (v : Iic (1 : ℝ≥0)) => f v) hD')
  have h2 : (A.indicator fun _ => (1 : ℝ)) ⁻¹' {1} = A := by
    ext ω; by_cases h : ω ∈ A <;> simp [h]
  rw [h2] at h1
  have h3 : P (A ∩ (fun ω (v : Iic (1 : ℝ≥0)) => B v ω) ⁻¹' D') = P A :=
    measure_congr (by filter_upwards [hAD] with ω h; exact propext ⟨fun h' => h'.1, fun h' => ⟨h', h.mp h'⟩⟩)
  have h4 : P A = P A * P A := by
    calc P A = _ := h3.symm
      _ = _ := h1
      _ = P A * P A := by congr 1; exact (measure_congr hAD).symm
  by_cases h0 : P A = 0
  · exact Or.inl h0
  · right
    have h5 : P A * 1 = P A * P A := by rw [mul_one]; exact h4
    exact ((ENNReal.mul_right_inj h0 (measure_ne_top _ _)).1 h5).symm

/-- If the current date is almost surely `0`, the next date is almost surely a constant. -/
theorem next_ae_const (hB : IsBrownianReal B P) {k : ℕ} {τ : Fin k → Ω → ℝ≥0}
    (hτ : Adaptive P B T k τ) {i j : Fin k} (hij : j.val = i.val + 1) (h0 : ∀ᵐ ω ∂P, τ i ω = 0) :
    ∃ c : ℝ≥0, ∀ᵐ ω ∂P, τ j ω = c := by
  have hP := brownian_prob hB
  have h01 : ∀ a : ℝ≥0, (∀ᵐ ω ∂P, a < τ j ω) ∨ ∀ᵐ ω ∂P, τ j ω ≤ a := by
    intro a
    have h1 := hτ.next i j hij a 0
    have h2 : ({ω | τ j ω ≤ a} ∩ {ω | τ i ω ≤ 0} : Set Ω) =ᵐ[P] {ω | τ j ω ≤ a} := by
      filter_upwards [h0] with ω h
      exact propext ⟨fun h' => h'.1, fun h' => ⟨h', h.le⟩⟩
    rcases prob_zero_or_one hB h1 with h3 | h3
    · left
      rw [measure_congr h2] at h3
      have := measure_eq_zero_iff_ae_notMem.1 h3
      filter_upwards [this] with ω h; exact not_le.1 h
    · right
      have h4 := nullMeasurableSet_aug hB.toIsPreBrownianReal.aemeasurable
        ((inFiltration_iff _ _ _ _).1 h1)
      have h5 := (prob_compl_eq_zero_iff₀ h4).2 h3
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with ω h
      exact (not_not.1 h).1
  have hT : ∀ ω, τ j ω ≤ T := fun ω => by
    have hk : 1 ≤ k := by have := j.2; omega
    rw [← hτ.last ⟨k - 1, by omega⟩ (by simp only; omega) ω]
    exact hτ.mono _ _ (Fin.mk_le_mk.2 (by have := j.2; omega)) ω
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ≥0, A = {a | ∀ᵐ ω ∂P, τ j ω ≤ a} := ⟨_, rfl⟩
  have hne : A.Nonempty := ⟨T, by rw [hA]; exact ae_of_all _ hT⟩
  refine ⟨sInf A, ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, τ j ω ≤ sInf A + 1 / ((n : ℝ≥0) + 1) := by
    rw [ae_all_iff]
    intro n
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf A) (by positivity : 0 < 1 / ((n : ℝ≥0) + 1)))
    rw [hA] at ha
    filter_upwards [ha] with ω h using h.trans hlt.le
  have h2 : ∀ᵐ ω ∂P, ∀ n : ℕ, sInf A ≤ τ j ω + 1 / ((n : ℝ≥0) + 1) := by
    rw [ae_all_iff]
    intro n
    by_cases h3 : sInf A ≤ 1 / ((n : ℝ≥0) + 1)
    · exact ae_of_all _ fun ω => h3.trans (le_add_of_nonneg_left zero_le)
    · push Not at h3
      have h4 : sInf A - 1 / ((n : ℝ≥0) + 1) < sInf A := tsub_lt_self
        (lt_of_le_of_lt zero_le h3) (by positivity)
      rcases h01 (sInf A - 1 / ((n : ℝ≥0) + 1)) with h5 | h5
      · filter_upwards [h5] with ω h using (tsub_lt_iff_right h3.le).1 h |>.le
      · exact absurd (csInf_le (OrderBot.bddBelow A) (show _ ∈ A by rw [hA]; rw [hA] at h5; exact h5))
          (not_le.2 h4)
  have hlim : ∀ c : ℝ≥0, Tendsto (fun n : ℕ => c + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 c) := fun c => by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add c
  filter_upwards [h1, h2] with ω h3 h4
  exact le_antisymm (ge_of_tendsto' (hlim _) h3) (ge_of_tendsto' (hlim _) h4)

end BlackScholesAmericanPutSharpCalendar
