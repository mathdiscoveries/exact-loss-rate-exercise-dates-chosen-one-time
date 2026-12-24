/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Translate

/-!
# The gaps of the explicit rule

Let `r, σ, K > 0`, `ζ, ξ ≥ 0`, `t ≤ T` and `y ≥ 0`. The allowed gaps form a closed interval starting at `0`, so
a largest one exists, and at the largest gap one of the three constraints is an equality. The next date is a Borel function of time and price.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {r σ K : ℝ} {T : ℝ≥0}

/-- The logarithmic boundary at calendar time `u`. -/
def bdAt (r σ K : ℝ) (T u : ℝ≥0) : ℝ := bd r σ K ((T - u : ℝ≥0) : ℝ)

lemma bdAt_mono (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) : Monotone (bdAt r σ K T) := fun _ _ h =>
  antitone_bd hr hσ hK (NNReal.coe_le_coe.2 (tsub_le_tsub_left h T))

lemma continuous_bdAt (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) : Continuous (bdAt r σ K T) :=
  (continuous_bd hr hσ hK).comp
    (NNReal.continuous_coe.comp (continuous_const.sub continuous_id))

lemma bdAt_eq {u : ℝ≥0} (hu : u ≤ T) : bdAt r σ K T u = bd r σ K ((T : ℝ) - u) := by
  unfold bdAt; rw [NNReal.coe_sub hu]

lemma logDist_eq (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (t : ℝ≥0)
    (x : ℝ) : logDist P B r σ K T t x = σ⁻¹ * Real.log (x / Real.exp (σ * bdAt r σ K T t)) := by
  unfold logDist bdAt
  rw [boundary_eq hB hr hσ hK]

lemma logDist_exp (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (t : ℝ≥0)
    (z : ℝ) : logDist P B r σ K T t (Real.exp (σ * z)) = z - bdAt r σ K T t := by
  rw [logDist_eq hB hr hσ hK, ← Real.exp_sub, Real.log_exp]
  field_simp

lemma ruleGaps_eq (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (ζ ξ : ℝ)
    (t : ℝ≥0) (y : ℝ) : ruleGaps P B r σ K T ζ ξ t y =
      {h | t + h ≤ T ∧ (h : ℝ) ≤ ξ * y ^ 2 ∧ bdAt r σ K T (t + h) - bdAt r σ K T t ≤ ζ * y} := by
  unfold ruleGaps
  ext h
  have e : σ⁻¹ * Real.log (boundary P B r σ K T (t + h) / boundary P B r σ K T t) =
      bdAt r σ K T (t + h) - bdAt r σ K T t := by
    rw [boundary_eq hB hr hσ hK, boundary_eq hB hr hσ hK, ← Real.exp_sub, Real.log_exp]
    unfold bdAt; field_simp
  rw [mem_ofPred_eq, mem_ofPred_eq, e]

lemma ruleGaps_down (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ ξ : ℝ}
    {t : ℝ≥0} {y : ℝ} {h h' : ℝ≥0} (hh : h ∈ ruleGaps P B r σ K T ζ ξ t y) (hle : h' ≤ h) :
    h' ∈ ruleGaps P B r σ K T ζ ξ t y := by
  rw [ruleGaps_eq hB hr hσ hK] at hh ⊢
  have h1 : (h' : ℝ) ≤ h := hle
  exact ⟨(add_le_add_right hle t).trans hh.1, h1.trans hh.2.1,
    (sub_le_sub_right (bdAt_mono hr hσ hK (add_le_add_right hle t)) _).trans hh.2.2⟩

lemma ruleGaps_greatest (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ ξ : ℝ}
    (hζ : 0 ≤ ζ) (hξ : 0 ≤ ξ) {t : ℝ≥0} (ht : t ≤ T) {y : ℝ} (hy : 0 ≤ y) :
    IsGreatest (ruleGaps P B r σ K T ζ ξ t y) (sSup (ruleGaps P B r σ K T ζ ξ t y)) := by
  have hbdd : BddAbove (ruleGaps P B r σ K T ζ ξ t y) :=
    ⟨T, fun h hh => (le_add_self : h ≤ t + h).trans hh.1⟩
  have h0 : (0 : ℝ≥0) ∈ ruleGaps P B r σ K T ζ ξ t y := by
    rw [ruleGaps_eq hB hr hσ hK]
    refine ⟨by simpa using ht, by simpa using by positivity, by simpa using by positivity⟩
  have hcl : IsClosed (ruleGaps P B r σ K T ζ ξ t y) := by
    rw [ruleGaps_eq hB hr hσ hK]
    have hc := continuous_bdAt (T := T) hr hσ hK
    have c1 : IsClosed {h : ℝ≥0 | t + h ≤ T} := isClosed_le (by fun_prop) continuous_const
    have c2 : IsClosed {h : ℝ≥0 | (h : ℝ) ≤ ξ * y ^ 2} := isClosed_le (by fun_prop) continuous_const
    have c3 : IsClosed {h : ℝ≥0 | bdAt r σ K T (t + h) - bdAt r σ K T t ≤ ζ * y} :=
      isClosed_le (by fun_prop) continuous_const
    exact c1.inter (c2.inter c3)
  exact ⟨hcl.csSup_mem ⟨0, h0⟩ hbdd, fun h hh => le_csSup hbdd hh⟩

/-- At the largest gap one of the three constraints is an equality. -/
lemma ruleGaps_maximal (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ ξ : ℝ}
    {t : ℝ≥0} {y : ℝ} {h : ℝ≥0} (hh : IsGreatest (ruleGaps P B r σ K T ζ ξ t y) h) :
    t + h = T ∨ (h : ℝ) = ξ * y ^ 2 ∨ bdAt r σ K T (t + h) - bdAt r σ K T t = ζ * y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  rw [ruleGaps_eq hB hr hσ hK] at hh
  obtain ⟨h4, h5, h6⟩ := hh.1
  have hc := continuous_bdAt (T := T) hr hσ hK
  have e1 : ∀ᶠ h' in 𝓝 h, t + h' < T :=
    (by fun_prop : Continuous fun h' : ℝ≥0 => t + h').continuousAt.eventually_lt
      continuousAt_const (lt_of_le_of_ne h4 h1)
  have e2 : ∀ᶠ h' : ℝ≥0 in 𝓝 h, (h' : ℝ) < ξ * y ^ 2 :=
    NNReal.continuous_coe.continuousAt.eventually_lt continuousAt_const (lt_of_le_of_ne h5 h2)
  have e3 : ∀ᶠ h' in 𝓝 h, bdAt r σ K T (t + h') - bdAt r σ K T t < ζ * y :=
    (by fun_prop : Continuous fun h' : ℝ≥0 =>
      bdAt r σ K T (t + h') - bdAt r σ K T t).continuousAt.eventually_lt continuousAt_const
        (lt_of_le_of_ne h6 h3)
  have e4 : ∀ᶠ h' in 𝓝[>] h, h < h' := self_mem_nhdsWithin
  obtain ⟨h', ⟨h7, h8, h9⟩, h10⟩ := (((e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds).and
    e4).exists
  exact absurd (hh.2 ⟨h7.le, h8.le, h9.le⟩) (not_le.2 h10)

lemma ruleNext_bounds (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ ξ : ℝ}
    (hζ : 0 ≤ ζ) (hξ : 0 ≤ ξ) {t : ℝ≥0} (ht : t ≤ T) (x : ℝ) :
    t ≤ ruleNext P B r σ K T ζ ξ t x ∧ ruleNext P B r σ K T ζ ξ t x ≤ T := by
  unfold ruleNext
  split_ifs with h
  · exact ⟨le_self_add, (ruleGaps_greatest hB hr hσ hK hζ hξ ht h.2.le).1.1⟩
  · exact ⟨ht, le_rfl⟩

/-- The next date of the rule is a Borel function of time and price. -/
lemma measurable_ruleNext (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    {ζ ξ : ℝ} (hζ : 0 ≤ ζ) (hξ : 0 ≤ ξ) :
    Measurable fun p : ℝ≥0 × ℝ => ruleNext P B r σ K T ζ ξ p.1 p.2 := by
  have hc := (continuous_bdAt (T := T) hr hσ hK).measurable
  have hy : Measurable fun p : ℝ≥0 × ℝ => logDist P B r σ K T p.1 p.2 := by
    simp only [logDist_eq hB hr hσ hK]
    fun_prop
  have hcond : MeasurableSet {p : ℝ≥0 × ℝ | p.1 < T ∧ 0 < logDist P B r σ K T p.1 p.2} :=
    (measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_const hy)
  refine measurable_of_Ici fun a => ?_
  have e : (fun p : ℝ≥0 × ℝ => ruleNext P B r σ K T ζ ξ p.1 p.2) ⁻¹' Ici a =
      ({p : ℝ≥0 × ℝ | p.1 < T ∧ 0 < logDist P B r σ K T p.1 p.2} ∩
        ({p | a ≤ p.1} ∪ ({p | a ≤ T} ∩
          ({p | (a : ℝ) - p.1 ≤ ξ * logDist P B r σ K T p.1 p.2 ^ 2} ∩
            {p | bdAt r σ K T a - bdAt r σ K T p.1 ≤ ζ * logDist P B r σ K T p.1 p.2})))) ∪
      ({p : ℝ≥0 × ℝ | p.1 < T ∧ 0 < logDist P B r σ K T p.1 p.2}ᶜ ∩ {p | a ≤ T}) := by
    ext p
    simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    unfold ruleNext
    split_ifs with h
    · simp only [h, and_self, true_and, not_true_eq_false, false_and, or_false]
      have hg := ruleGaps_greatest hB hr hσ hK hζ hξ h.1.le h.2.le
      rcases le_or_gt a p.1 with h1 | h1
      · simp only [h1, true_or, iff_true]; exact h1.trans le_self_add
      · simp only [not_le.2 h1, false_or]
        have h2 : p.1 + (a - p.1) = a := add_tsub_cancel_of_le h1.le
        have h3 : a ≤ p.1 + sSup (ruleGaps P B r σ K T ζ ξ p.1 (logDist P B r σ K T p.1 p.2)) ↔
            a - p.1 ∈ ruleGaps P B r σ K T ζ ξ p.1 (logDist P B r σ K T p.1 p.2) := by
          rw [← tsub_le_iff_left]
          exact ⟨fun h4 => ruleGaps_down hB hr hσ hK hg.1 h4, fun h4 => hg.2 h4⟩
        rw [h3, ruleGaps_eq hB hr hσ hK, mem_ofPred_eq, h2, NNReal.coe_sub h1.le]
    · simp only [h, false_and, not_false_eq_true, true_and, false_or]
  rw [e]
  refine (hcond.inter ((measurableSet_le measurable_const measurable_fst).union
    ((MeasurableSet.const _).inter ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_))))).union
      (hcond.compl.inter (MeasurableSet.const _)) <;> fun_prop

end BlackScholesAmericanPutSharpCalendar
