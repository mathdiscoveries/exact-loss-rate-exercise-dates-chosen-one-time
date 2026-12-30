/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Sort
public import BlackScholesAmericanPutSharpCalendar.Translate

/-!
# Elementary facts about schedules

Adding the expiry as one more date turns a `k`-date schedule into a `(k + 1)`-date one, so the
losses do not increase with `k ≥ 1`. On a nonempty space, the distinct dates of preset schedules
with `k ≥ 1` are precisely the subsets of `[0, T]` of size at most `k` containing `T`. The
decision to exercise at a date is known at that date.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {r σ K s : ℝ} {T : ℝ≥0}

/-- A schedule with the expiry added as one more date. -/
def padDate (T : ℝ≥0) {k : ℕ} (τ : Fin k → Ω → ℝ≥0) (i : Fin (k + 1)) (ω : Ω) : ℝ≥0 :=
  if h : i.val < k then τ ⟨i.val, h⟩ ω else T

lemma padDate_adaptive {k : ℕ} (hk : 1 ≤ k) {τ : Fin k → Ω → ℝ≥0} (h : Adaptive P B T k τ) :
    Adaptive P B T (k + 1) (padDate T τ) := by
  have hle : ∀ (i : Fin k) ω, τ i ω ≤ T := fun i ω => by
    rw [← h.last ⟨k - 1, by omega⟩ (by simp only; omega) ω]
    exact h.mono _ _ (Fin.mk_le_mk.2 (by omega)) ω
  refine ⟨fun i => ?_, fun i j hij ω => ?_, fun i hi => ?_, fun i j hij => ?_, fun i hi ω => ?_⟩
  · by_cases h1 : i.val < k
    · have e : padDate T τ i = τ ⟨i.val, h1⟩ := by ext ω; simp [padDate, h1]
      rw [e]; exact h.stop _
    · have e : padDate T τ i = fun _ : Ω => T := by ext ω; simp [padDate, h1]
      rw [e]; exact isStop_const P B T
  · have hij' : i.val ≤ j.val := hij
    unfold padDate
    split_ifs with h1 h2
    · exact h.mono _ _ (Fin.mk_le_mk.2 hij') ω
    · exact hle _ ω
    · omega
    · exact le_rfl
  · obtain ⟨c, hc⟩ := h.first ⟨0, by omega⟩ rfl
    refine ⟨c, fun ω => ?_⟩
    have h1 : i.val < k := by omega
    rw [← hc ω, padDate, dite_eq_left h1]
    congr 2
  · have h1 : i.val < k := by have := j.2; omega
    have e : padDate T τ i = τ ⟨i.val, h1⟩ := by ext ω; simp [padDate, h1]
    by_cases h2 : j.val < k
    · have e2 : padDate T τ j = τ ⟨j.val, h2⟩ := by ext ω; simp [padDate, h2]
      rw [e, e2]; exact h.next _ _ hij
    · have e2 : padDate T τ j = fun _ : Ω => T := by ext ω; simp [padDate, h2]
      rw [e, e2, knownAt_iff]
      intro a
      by_cases ha : T ≤ a
      · simpa [ha] using past_univ (h.stop ⟨i.val, h1⟩)
      · simpa [ha] using past_of_null (P := P) (B := B) (τ := τ ⟨i.val, h1⟩) (N := ∅) measure_empty
  · have h1 : ¬ i.val < k := by omega
    simp [padDate, h1]

lemma padDate_preset {k : ℕ} (hk : 1 ≤ k) {τ : Fin k → Ω → ℝ≥0} (h : Preset P B T k τ) :
    Preset P B T (k + 1) (padDate T τ) := by
  refine ⟨padDate_adaptive hk h.1, fun i => ?_⟩
  by_cases h1 : i.val < k
  · obtain ⟨c, hc⟩ := h.2 ⟨i.val, h1⟩
    exact ⟨c, fun ω => by simp [padDate, h1, hc]⟩
  · exact ⟨T, fun ω => by simp [padDate, h1]⟩

lemma padDate_exercise {k : ℕ} {τ : Fin k → Ω → ℝ≥0} {θ : Ω → ℝ≥0} (h : IsExercise P B τ θ) :
    IsExercise P B (padDate T τ) θ := by
  refine ⟨h.1, h.2.mono fun ω ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, ?_⟩⟩
  simp [padDate, hi]

/-- One more date does not decrease the best value over a class of schedules that is closed under
adding the expiry. -/
lemma bestValue_le_succ (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) {k : ℕ}
    {C : (Fin k → Ω → ℝ≥0) → Prop} {C' : (Fin (k + 1) → Ω → ℝ≥0) → Prop}
    (hne : ∃ τ θ, C τ ∧ IsExercise P B τ θ) (hC : ∀ τ, C τ → C' (padDate T τ))
    (hC' : ∀ τ, C' τ → Adaptive P B T (k + 1) τ) :
    bestValue P B r σ K s C ≤ bestValue P B r σ K s C' := by
  obtain ⟨τ₀, θ₀, h1, h2⟩ := hne
  refine csSup_le ⟨_, τ₀, θ₀, h1, h2, rfl⟩ ?_
  rintro _ ⟨τ, θ, h3, h4, rfl⟩
  refine le_csSup ⟨Cont r σ K k T (Real.log s / σ), ?_⟩ ⟨_, θ, hC τ h3, padDate_exercise h4, rfl⟩
  rintro _ ⟨τ', θ', h5, h6, rfl⟩
  exact adaptive_le_cont hB hσ hK hs (hC' _ h5) h6

lemma exists_preset (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    ∃ τ θ, Preset P B T k τ ∧ IsExercise P B τ θ :=
  ⟨_, fun _ => T, preset_two T le_rfl fun _ => rfl,
    ⟨isStop_const P B T, ae_of_all _ fun _ => ⟨⟨0, by omega⟩, by simp⟩⟩⟩

/-- `D_k` is nonincreasing in `k ≥ 1`. -/
theorem adaptLoss_anti (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : adaptLoss P B r σ K T k s ≤ adaptLoss P B r σ K T j s := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans (sub_le_sub_left ?_ _) ih
    obtain ⟨τ, θ, h1, h2⟩ := exists_preset P B T (hj.trans hk)
    exact bestValue_le_succ hB hσ hK hs ⟨τ, θ, h1.1, h2⟩
      (fun _ h => padDate_adaptive (hj.trans hk) h) fun _ h => h

/-- `P_k` is nonincreasing in `k ≥ 1`. -/
theorem presetLoss_anti (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : presetLoss P B r σ K T k s ≤ presetLoss P B r σ K T j s := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans (sub_le_sub_left ?_ _) ih
    exact bestValue_le_succ hB hσ hK hs (exists_preset P B T (hj.trans hk))
      (fun _ h => padDate_preset (hj.trans hk) h) fun _ h => h.1

/-- Every set of at most `k` dates in `[0, T]` that contains `T` is the set of dates of a preset
schedule, listed in increasing order with `T` repeated. -/
theorem exists_preset_of_finset (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) {k : ℕ} (D : Finset ℝ≥0)
    (hT : T ∈ D) (hle : ∀ t ∈ D, t ≤ T) (hcard : D.card ≤ k) :
    ∃ τ : Fin k → Ω → ℝ≥0, Preset P B T k τ ∧ ∀ ω t, t ∈ D ↔ ∃ i, τ i ω = t := by
  have hpos : 0 < D.card := Finset.card_pos.2 ⟨T, hT⟩
  obtain ⟨e, he⟩ : ∃ e : Fin D.card ↪o ℝ≥0, e = D.orderEmbOfFin rfl := ⟨_, rfl⟩
  have hmem : ∀ i, e i ∈ D := fun i => by rw [he]; exact D.orderEmbOfFin_mem rfl i
  have hsurj : ∀ t ∈ D, ∃ i, e i = t := fun t ht => by
    have : t ∈ Set.range (D.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact ht
    rw [he]; exact this
  obtain ⟨d, hd⟩ : ∃ d : Fin k → ℝ≥0, d = fun i =>
    if h : i.val < D.card then e ⟨i.val, h⟩ else T := ⟨_, rfl⟩
  have hdT : ∀ i, d i ≤ T := fun i => by
    rw [hd]; simp only
    split_ifs with h
    · exact hle _ (hmem _)
    · exact le_rfl
  have hmono : ∀ i j, i ≤ j → d i ≤ d j := fun i j hij => by
    have hij' : i.val ≤ j.val := hij
    by_cases h2 : j.val < D.card
    · have h1 : i.val < D.card := by omega
      simp only [hd, h1, h2, dite_true]
      exact e.monotone (Fin.mk_le_mk.2 hij')
    · have : d j = T := by simp [hd, h2]
      rw [this]; exact hdT i
  have hlast : ∀ i : Fin k, i.val + 1 = k → d i = T := fun i hi => by
    by_cases h1 : i.val < D.card
    · obtain ⟨j, hj⟩ := hsurj T hT
      refine le_antisymm (hdT i) ?_
      simp only [hd, h1, dite_true]
      rw [← hj]
      exact e.monotone (Fin.mk_le_mk.2 (by have := j.2; omega))
    · simp [hd, h1]
  refine ⟨fun i _ => d i, ⟨⟨fun i => isStop_const P B _, fun i j h _ => hmono i j h,
    fun i _ => ⟨d i, fun _ => rfl⟩, fun i j _ => knownAt_const P B _ _, fun i hi _ => hlast i hi⟩,
    fun i => ⟨d i, fun _ => rfl⟩⟩, fun ω t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hsurj t ht
    exact ⟨⟨j.val, by have := j.2; omega⟩, by simp [hd, hj]⟩
  · rintro ⟨i, rfl⟩
    simp only [hd]
    split_ifs with h
    · exact hmem _
    · exact hT

/-- Every preset schedule with `k ≥ 1` on a nonempty space has such a set of distinct dates,
independently of where repetitions occur. -/
theorem exists_finset_of_preset [Nonempty Ω] {k : ℕ} (hk : 1 ≤ k) {τ : Fin k → Ω → ℝ≥0}
    (h : Preset P B T k τ) : ∃ D : Finset ℝ≥0, T ∈ D ∧ (∀ t ∈ D, t ≤ T) ∧ D.card ≤ k ∧
      ∀ ω t, t ∈ D ↔ ∃ i, τ i ω = t := by
  classical
  choose d hd using h.2
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hl := h.1.last ⟨k - 1, by omega⟩ (by simp only; omega)
  refine ⟨Finset.univ.image d, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by rw [← hd _ ω₀, hl]⟩
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    rw [← hd i ω₀, ← hl ω₀]
    exact h.1.mono _ _ (Fin.mk_le_mk.2 (by omega)) ω₀
  · exact Finset.card_image_le.trans (by simp)
  · intro ω t
    simp [hd]

/-- Whether the put is exercised at a date, or later, is known at that date. -/
theorem past_decision {k : ℕ} {τ : Fin k → Ω → ℝ≥0} {θ : Ω → ℝ≥0} (hτ : Adaptive P B T k τ)
    (hθ : IsStop P B θ) (i : Fin k) :
    Past P B (τ i) {ω | θ ω = τ i ω} ∧ Past P B (τ i) {ω | τ i ω < θ ω} := by
  have hi := hτ.stop i
  have h1 := past_le hi hθ
  have h2 : Past P B (τ i) {ω | τ i ω ≤ θ ω} := by
    rw [past_iff hi]
    simpa only [WithTop.coe_le_coe] using
      IsStoppingTime.measurableSet_le_stopping_time (isStop_iff.1 hi) (isStop_iff.1 hθ)
  constructor
  · have e : {ω | θ ω = τ i ω} = {ω | θ ω ≤ τ i ω} ∩ {ω | τ i ω ≤ θ ω} := by
      ext ω; exact le_antisymm_iff
    rw [e]; exact h1.inter hi h2
  · have e : {ω | τ i ω < θ ω} = {ω | θ ω ≤ τ i ω}ᶜ := by ext ω; simp
    rw [e]; exact h1.compl hi

/-- Almost surely, a put that is not exercised by the `i`-th date has a next date, and is not
exercised before it. -/
theorem next_le_exercise {k : ℕ} {τ : Fin k → Ω → ℝ≥0} {θ : Ω → ℝ≥0} (hτ : Adaptive P B T k τ)
    (hθ : IsExercise P B τ θ) (i : Fin k) :
    ∀ᵐ ω ∂P, τ i ω < θ ω → ∃ h : i.val + 1 < k, τ ⟨i.val + 1, h⟩ ω ≤ θ ω := by
  filter_upwards [hθ.2] with ω ⟨j, hj⟩ hlt
  rw [hj] at hlt ⊢
  have hij : i.val < j.val := by
    by_contra hc
    exact absurd (hτ.mono j i (Fin.mk_le_mk.2 (not_lt.1 hc)) ω) (not_le.2 hlt)
  exact ⟨by have := j.2; omega, hτ.mono _ _ (Fin.mk_le_mk.2 hij) ω⟩

end BlackScholesAmericanPutSharpCalendar
