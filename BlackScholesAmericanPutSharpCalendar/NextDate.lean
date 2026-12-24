/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Calendar

/-!
# The next date after a stopping time

`dateAfter τ ν` is the first date of the schedule `τ` strictly after the stopping time `ν`. It is
known at `ν`, and it is a stopping time. Both times may be infinite.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0}

/-- The first date strictly after `ν`, and `∞` if there is none. -/
def dateAfter {k : ℕ} (τ : Fin k → Ω → ℝ≥0) (ν : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  Finset.univ.inf fun i => if ν ω < (τ i ω : WithTop ℝ≥0) then (τ i ω : WithTop ℝ≥0) else ⊤

omit [MeasurableSpace Ω] in
lemma dateAfter_le_iff {k : ℕ} {τ : Fin k → Ω → ℝ≥0} {ν : Ω → WithTop ℝ≥0} {ω : Ω} {a : ℝ≥0} :
    dateAfter τ ν ω ≤ a ↔ ∃ i, ν ω < (τ i ω : WithTop ℝ≥0) ∧ τ i ω ≤ a := by
  unfold dateAfter
  rw [Finset.inf_le_iff (WithTop.coe_lt_top a)]
  refine exists_congr fun i => ?_
  split_ifs with h
  · exact ⟨fun h1 => ⟨h, WithTop.coe_le_coe.1 h1.2⟩,
      fun h1 => ⟨Finset.mem_univ i, WithTop.coe_le_coe.2 h1.2⟩⟩
  · exact ⟨fun h1 => absurd h1.2 (not_le.2 (WithTop.coe_lt_top a)), fun h1 => absurd h1.1 h⟩

omit [MeasurableSpace Ω] in
lemma lt_dateAfter {k : ℕ} (τ : Fin k → Ω → ℝ≥0) {ν : Ω → WithTop ℝ≥0} {ω : Ω} (h : ν ω < ⊤) :
    ν ω < dateAfter τ ν ω := by
  unfold dateAfter
  rw [Finset.lt_inf_iff h]
  intro i _
  split_ifs with h1
  · exact h1
  · exact h

/-- **The next date is known.** For a `k`-date adaptive schedule and a stopping time `ν` with values
in `[0, ∞]`, the first date strictly after `ν` is measurable with respect to the information at
`ν`. -/
theorem measurableSet_dateAfter {k : ℕ} {τ : Fin k → Ω → ℝ≥0} (hτ : Adaptive P B T k τ)
    {ν : Ω → WithTop ℝ≥0} (hν : IsStoppingTime (augFilt P B) ν) (a : ℝ≥0) :
    MeasurableSet[hν.measurableSpace] {ω | dateAfter τ ν ω ≤ a} := by
  have hst := fun i => isStop_iff.1 (hτ.stop i)
  have hle : ∀ i, MeasurableSet[hν.measurableSpace] {ω | (τ i ω : WithTop ℝ≥0) ≤ ν ω} := fun i =>
    IsStoppingTime.measurableSet_stopping_time_le (hst i) hν
  have e : {ω | dateAfter τ ν ω ≤ a} = ⋃ i : Fin k,
      ({ω | (τ i ω : WithTop ℝ≥0) ≤ ν ω}ᶜ ∩ if h : i.val = 0 then {ω | τ i ω ≤ a} else
        {ω | τ i ω ≤ a} ∩ {ω | (τ ⟨i.val - 1, by omega⟩ ω : WithTop ℝ≥0) ≤ ν ω}) := by
    ext ω
    simp only [mem_ofPred_eq, dateAfter_le_iff, mem_iUnion, mem_inter_iff, mem_compl_iff, not_le]
    constructor
    · rintro ⟨i, h1, h2⟩
      have hex : ∃ n : ℕ, ∃ h : n < k, ν ω < (τ ⟨n, h⟩ ω : WithTop ℝ≥0) := ⟨i.val, i.2, h1⟩
      classical
      obtain ⟨hn, hn1⟩ := Nat.find_spec hex
      have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
      have hni : Nat.find hex ≤ i.val := Nat.find_min' hex ⟨i.2, h1⟩
      refine ⟨⟨Nat.find hex, hn⟩, hn1, ?_⟩
      have h3 : τ ⟨Nat.find hex, hn⟩ ω ≤ a := (hτ.mono _ _ (Fin.mk_le_mk.2 hni) ω).trans h2
      split_ifs with h0
      · exact h3
      · refine ⟨h3, ?_⟩
        have h4 := hmin (Nat.find hex - 1) (by simp only at h0; omega)
        push Not at h4
        exact h4 _
    · rintro ⟨i, h1, h2⟩
      refine ⟨i, h1, ?_⟩
      split_ifs at h2 with h0
      · exact h2
      · exact h2.1
  rw [e]
  refine MeasurableSet.iUnion fun i => (hle i).compl.inter ?_
  split_ifs with h0
  · obtain ⟨c, hc⟩ := hτ.first i h0
    simp only [hc]
    exact MeasurableSet.const _
  · have hp := hst ⟨i.val - 1, by omega⟩
    refine (hp.min hν).measurableSpace_mono hν (fun _ => min_le_right _ _) _
      (IsStoppingTime.measurableSet_inter_le hp hν {ω | τ i ω ≤ a} ?_)
    exact (past_iff (hτ.stop _)).1 (knownAt_iff.1 (hτ.next ⟨i.val - 1, by omega⟩ i
      (by simp only; omega)) a)

/-- The first date strictly after a stopping time is a stopping time. -/
theorem isStoppingTime_dateAfter {k : ℕ} {τ : Fin k → Ω → ℝ≥0} (hτ : Adaptive P B T k τ)
    {ν : Ω → WithTop ℝ≥0} (hν : IsStoppingTime (augFilt P B) ν) :
    IsStoppingTime (augFilt P B) (dateAfter τ ν) := fun t => by
  have h := (IsStoppingTime.measurableSet_inter_le_const_iff hν _ t).1
    ((measurableSet_dateAfter hτ hν t).inter (hν.measurableSet_le' t))
  have e : {ω | dateAfter τ ν ω ≤ t} =
      {ω | dateAfter τ ν ω ≤ t} ∩ {ω | ν ω ≤ t} ∩ {ω | ν ω ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff]
    refine ⟨fun h1 => ?_, fun h1 => h1.1.1⟩
    obtain ⟨i, h2, h3⟩ := dateAfter_le_iff.1 h1
    have h4 : ν ω ≤ t := h2.le.trans (WithTop.coe_le_coe.2 h3)
    exact ⟨⟨h1, h4⟩, h4⟩
  rw [e]
  exact ((IsStoppingTime.measurableSet_inter_le_const_iff hν _ t).2 h) |> fun h' => by
    have := h'
    rw [IsStoppingTime.measurableSet] at this
    exact this.2 t

/-- Before the expiry there is always a next date, and it is at most the expiry. -/
theorem dateAfter_le_expiry {k : ℕ} (hk : 1 ≤ k) {τ : Fin k → Ω → ℝ≥0} (hτ : Adaptive P B T k τ)
    {ν : Ω → WithTop ℝ≥0} {ω : Ω} (h : ν ω < T) : dateAfter τ ν ω ≤ T := by
  have hl := hτ.last ⟨k - 1, by omega⟩ (by simp only; omega) ω
  exact dateAfter_le_iff.2 ⟨⟨k - 1, by omega⟩, by rw [hl]; exact h, hl.le⟩

end BlackScholesAmericanPutSharpCalendar
