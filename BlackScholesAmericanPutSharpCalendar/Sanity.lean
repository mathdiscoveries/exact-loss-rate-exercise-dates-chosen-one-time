/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.BrownianExists
public import BlackScholesAmericanPutSharpCalendar.Main
public import BlackScholesAmericanPutSharpCalendar.ModelBasics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Witnesses and tests

1. For every compared theorem, a witness that all its hypotheses can hold at once. The Brownian
   motion is the real one built in `BrownianExists`, not a stand-in. Separate witnesses cover the
   conditions that appear inside the conclusions, such as `J ⊆ waitRegion`.
2. For every definition, a test that holds and a test that fails. Some tests use the real Brownian
   motion. Others replace `B` by a simple deterministic or two-valued process for which every value
   can be computed by hand. Those are tests of the definitions, not models of Black-Scholes.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar.Sanity

open BlackScholesAmericanPutSharpCalendar

/-! ## 1. Witnesses for the hypotheses -/

theorem exercise_boundary_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (_ : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0)
      (_ : 0 < r) (_ : 0 < σ) (_ : 0 < K) (_ : 0 < T), True :=
  ⟨_, _, _, _, isBrownianReal_brownPath, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, trivial⟩

set_option linter.unusedVariables false in
theorem zero_loss_classification_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (_ : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0)
      (_ : 0 < σ) (_ : 0 < K) (_ : 0 < T) (s : ℝ) (_ : 0 < s), True :=
  ⟨_, _, _, _, isBrownianReal_brownPath, 1, 1, 1, 1, one_pos, one_pos, one_pos, 1, one_pos,
    trivial⟩

set_option linter.unusedVariables false in
theorem markov_policy_optimal_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (_ : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0)
      (_ : 0 < σ) (_ : 0 < K) (_ : 0 < T) (s : ℝ) (_ : 0 < s) (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨_, _, _, _, isBrownianReal_brownPath, 1, 1, 1, 1, one_pos, one_pos, one_pos, 1, one_pos, 1,
    le_rfl, trivial⟩

theorem adaptive_rate_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (_ : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0)
      (_ : 0 < r) (_ : 0 < σ) (_ : 0 < K) (_ : 0 < T), True :=
  exercise_boundary_nonvacuous

theorem schedule_lower_bound_nonvacuous :
    ∃ (r σ K : ℝ) (T : ℝ≥0) (_ : 0 < r) (_ : 0 < σ) (_ : 0 < K) (_ : 0 < T) (J : Set ℝ)
      (_ : IsCompact J) (δ : ℝ) (_ : 0 < δ) (_ : δ < 1), True :=
  ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, {1}, isCompact_singleton, 1 / 2, by norm_num,
    by norm_num, trivial⟩

theorem explicit_rule_attains_rate_nonvacuous :
    ∃ (r σ K : ℝ) (T : ℝ≥0) (_ : 0 < r) (_ : 0 < σ) (_ : 0 < K) (_ : 0 < T) (ε : ℝ) (_ : 0 < ε)
      (_ : ε < 1), True :=
  ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, 1 / 2, by norm_num, by norm_num, trivial⟩

theorem dates_needed_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (_ : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0)
      (_ : 0 < r) (_ : 0 < σ) (_ : 0 < K) (_ : 0 < T), True :=
  exercise_boundary_nonvacuous

theorem preset_order_nonvacuous :
    ∃ (r σ K : ℝ) (T : ℝ≥0) (_ : 0 < r) (_ : 0 < σ) (_ : 0 < K) (_ : 0 < T) (s : ℝ) (_ : 0 < s),
      True :=
  ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, 1, one_pos, trivial⟩

set_option linter.unusedVariables false in
theorem adaptive_calendar_loss_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (_ : IsBrownianReal B P) (r σ K : ℝ) (T : ℝ≥0)
      (_ : 0 < σ) (_ : 0 < K) (_ : 0 < T), True :=
  ⟨_, _, _, _, isBrownianReal_brownPath, 1, 1, 1, 1, one_pos, one_pos, one_pos, trivial⟩

/-- For a real Brownian motion and any `r, σ, K, T > 0` there is a nonempty compact set `J` inside
the strict continuation region. This is the condition on `J` inside (c), (d), (e), (f) and the main
theorem. Each price in `J` also satisfies the condition on the starting price inside (f), (g) and the main
theorem. -/
theorem compact_in_waitRegion_nonvacuous (r σ K : ℝ) (T : ℝ≥0) (hr : 0 < r) (hσ : 0 < σ)
    (hK : 0 < K) (hT : 0 < T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (_ : IsBrownianReal B P) (J : Set ℝ), J.Nonempty ∧ IsCompact J ∧
        J ⊆ waitRegion P B r σ K T ∧ ∀ s ∈ J, 0 < s ∧ putPay K s < american P B r σ K T s :=
  ⟨_, _, _, _, isBrownianReal_brownPath, {K}, singleton_nonempty K, isCompact_singleton,
    singleton_subset_iff.2 (strike_mem_waitRegion isBrownianReal_brownPath hr hσ hK hT), by
      rintro s rfl; exact strike_mem_waitRegion isBrownianReal_brownPath hr hσ hK hT⟩

/-- For a real Brownian motion, `r ≥ 0`, `K, s > 0` and any `σ` and `T`, the schedule `{T}` with exercise at
`T` is adaptive and loses at most `K e^{-Λ}` with `Λ = 0`. These are the conditions on the schedule
inside (d), apart from the size of `Λ`. -/
theorem schedule_with_loss_nonvacuous (r σ K s : ℝ) (T : ℝ≥0) (hr : 0 ≤ r) (hK : 0 < K)
    (hs : 0 < s) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (_ : IsBrownianReal B P) (τ : Fin 1 → Ω → ℝ≥0) (θ : Ω → ℝ≥0) (Λ : ℝ),
        Adaptive P B T 1 τ ∧ IsExercise P B τ θ ∧
        american P B r σ K T s - gain P B r σ K s θ ≤ K * Real.exp (-Λ) := by
  refine ⟨_, _, _, _, isBrownianReal_brownPath, fun _ _ => T, fun _ => T, 0, ?_, ?_, ?_⟩
  · exact ⟨fun _ => isStop_const _ _ T, fun _ _ _ _ => le_rfl, fun _ _ => ⟨T, fun _ => rfl⟩,
      fun _ _ _ => knownAt_const _ _ T T, fun _ _ _ => rfl⟩
  · exact ⟨isStop_const _ _ T, ae_of_all _ fun _ => ⟨0, rfl⟩⟩
  · have h1 := american_le (P := coefMeasure) (B := brownPath) (σ := σ) hr hK.le hs T
    have h2 := gain_nonneg (P := coefMeasure) (B := brownPath) r σ K s fun _ => T
    simp only [neg_zero, Real.exp_zero, mul_one]
    linarith

/-! ## 2. Simple processes for the tests -/

/-- The process that is identically zero on a one-point space. -/
def flat (_ : ℝ≥0) (_ : Unit) : ℝ := 0

/-- The point mass on the one-point space. -/
abbrev one : Measure Unit := Measure.dirac ()

/-- The counting measure on two points. -/
abbrev two : Measure Bool := Measure.dirac true + Measure.dirac false

/-- A process on two points that reveals the point at once. -/
def seen (_ : ℝ≥0) (ω : Bool) : ℝ := if ω then 1 else 0

/-- A process on two points that reveals nothing. -/
def hidden (_ : ℝ≥0) (_ : Bool) : ℝ := 0

lemma isStop_unit (τ : Unit → ℝ≥0) : IsStop one flat τ :=
  fun t => (inFiltration_iff _ _ t _).2
    (@Subsingleton.measurableSet Unit (augFiltration one flat t) _ _)

lemma knownAt_unit (τ X : Unit → ℝ≥0) : KnownAt one flat τ X :=
  fun _ t => (inFiltration_iff _ _ t _).2
    (@Subsingleton.measurableSet Unit (augFiltration one flat t) _ _)

lemma inFiltration_seen (t : ℝ≥0) (A : Set Bool) : InFiltration two seen t A := by
  rw [inFiltration_iff]
  have h : A = seen 0 ⁻¹' (seen 0 '' A) := by
    refine (preimage_image_eq A ?_).symm
    intro a b hab
    cases a <;> cases b <;> simp_all [seen]
  rw [h]
  exact measurable_augFiltration two seen (zero_le (a := t))
    ((toFinite (seen 0 '' A)).measurableSet)

private lemma augFiltration_hidden (t : ℝ≥0) : augFiltration two hidden t = ⊥ := by
  refine le_antisymm (iInf₂_le_of_le (t + 1) (lt_add_one t) (sup_le ?_ ?_)) bot_le
  · refine iSup₂_le fun v _ => ?_
    rintro _ ⟨A, -, rfl⟩
    exact @MeasurableSet.const Bool ⊥ ((0 : ℝ) ∈ A)
  · refine MeasurableSpace.generateFrom_le fun N hN => ?_
    have hN' : two N = 0 := hN
    have : N = ∅ := by
      rw [Measure.add_apply, add_eq_zero] at hN'
      ext ω
      cases ω
      · simpa [Measure.dirac_apply] using hN'.2
      · simpa [Measure.dirac_apply] using hN'.1
    rw [this]; exact @MeasurableSet.empty Bool ⊥

lemma not_inFiltration_hidden (t : ℝ≥0) : ¬ InFiltration two hidden t {true} := by
  rw [inFiltration_iff, augFiltration_hidden, MeasurableSpace.measurableSet_bot_iff]
  rintro (h | h)
  · exact (singleton_ne_empty true) h
  · have : false ∈ ({true} : Set Bool) := h ▸ mem_univ false
    simp at this

/-- A time that depends on the point: `0` at `true` and `1` at `false`. -/
def coin (ω : Bool) : ℝ≥0 := if ω then 0 else 1

private lemma coin_le_zero : {ω | coin ω ≤ 0} = {true} := by
  ext ω; cases ω <;> simp [coin]

/-! ## 3. Tests: the model -/

theorem putPay_holds : putPay 3 1 = 2 ∧ putPay 1 3 = 0 := by norm_num [putPay]

theorem putPay_fails : putPay 1 3 ≠ 1 - 3 := by norm_num [putPay]

theorem stock_holds : stock (fun t (_ : Unit) => (t : ℝ)) 1 2 3 2 () = 3 * Real.exp 2 := by
  norm_num [stock]

/-- The price never reaches zero. -/
theorem stock_fails {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (r σ s : ℝ) (hs : 0 < s) (t : ℝ≥0) (ω : Ω) :
    stock B r σ s t ω ≠ 0 := (stock_pos hs t ω).ne'

/-- The past and the present of the process are known: `{B_v ∈ A} ∈ F_t` for `v ≤ t` and Borel
`A`. -/
theorem inFiltration_holds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (v t : ℝ≥0) (h : v ≤ t) (A : Set ℝ) (hA : MeasurableSet A) : InFiltration P B t (B v ⁻¹' A) :=
  (inFiltration_iff P B t _).2 (measurable_augFiltration P B h hA)

/-- What the process does not reveal is not known. -/
theorem inFiltration_fails : ¬ InFiltration two hidden 1 {true} := not_inFiltration_hidden 1

theorem isStop_holds : IsStop two seen coin := fun t => inFiltration_seen t _

theorem isStop_fails : ¬ IsStop two hidden coin := fun h =>
  not_inFiltration_hidden 0 (coin_le_zero ▸ h 0)

theorem knownAt_holds : KnownAt two seen (fun _ => 0) coin := fun _ t => inFiltration_seen t _

theorem knownAt_fails : ¬ KnownAt two hidden (fun _ => 0) coin := fun h => by
  have h1 := h 0 0
  rw [coin_le_zero] at h1
  simp only [le_refl, ofPred_true, inter_univ] at h1
  exact not_inFiltration_hidden 0 h1

/-- Under a real Brownian motion, exercising at once pays `g(s)`. -/
theorem gain_holds (r σ K s : ℝ) :
    gain coefMeasure brownPath r σ K s (fun _ => 0) = putPay K s :=
  gain_zero isBrownianReal_brownPath r σ K s

/-- Under a real Brownian motion, the European put at the strike is not worthless. -/
theorem gain_fails : gain coefMeasure brownPath 1 1 1 1 (fun _ => 1) ≠ 0 :=
  (gain_strike_pos isBrownianReal_brownPath 1 one_pos one_pos one_pos).ne'

/-- Under a real Brownian motion with `r ≥ 0`, the American value lies between the payoff and the
strike. -/
theorem american_holds (r σ K s : ℝ) (T : ℝ≥0) (hr : 0 ≤ r) (hK : 0 < K) (hs : 0 < s) :
    putPay K s ≤ american coefMeasure brownPath r σ K T s ∧
      american coefMeasure brownPath r σ K T s ≤ K := by
  refine ⟨?_, american_le hr hK.le hs T⟩
  rw [← gain_zero isBrownianReal_brownPath r σ K s]
  exact gain_le_american hr hK.le hs (isStop_const _ _ 0) fun _ => zero_le

/-- At the strike the American value is not the payoff. -/
theorem american_fails : american coefMeasure brownPath 1 1 1 1 1 ≠ putPay 1 1 :=
  (strike_mem_waitRegion isBrownianReal_brownPath one_pos one_pos one_pos one_pos).2.ne'

theorem waitRegion_holds : (1 : ℝ) ∈ waitRegion coefMeasure brownPath 1 1 1 1 :=
  strike_mem_waitRegion isBrownianReal_brownPath one_pos one_pos one_pos one_pos

theorem waitRegion_fails : ¬ (0 : ℝ) ∈ waitRegion coefMeasure brownPath 1 1 1 1 :=
  fun h => lt_irrefl _ h.1

/-- Under a real Brownian motion, the boundary at expiry is the strike. -/
theorem boundary_holds (r σ K : ℝ) (T : ℝ≥0) (hK : 0 < K) :
    boundary coefMeasure brownPath r σ K T T = K :=
  boundary_expiry isBrownianReal_brownPath r σ T hK

theorem boundary_fails : boundary coefMeasure brownPath 1 1 1 1 1 ≠ 0 := by
  rw [boundary_holds 1 1 1 1 one_pos]; norm_num

/-! ## 4. Tests: schedules and losses -/

/-- The schedule `{0, T}`. -/
def ends (T : ℝ≥0) (i : Fin 2) (_ : Unit) : ℝ≥0 := if i = 0 then 0 else T

lemma adaptive_ends (T : ℝ≥0) : Adaptive one flat T 2 (ends T) where
  stop _ := isStop_unit _
  mono i j hij ω := by fin_cases i <;> fin_cases j <;> simp_all [ends]
  first i _ := ⟨ends T i (), fun _ => rfl⟩
  next _ _ _ := knownAt_unit _ _
  last i hi ω := by
    have : i = 1 := Fin.ext (by simpa using hi)
    simp [this, ends]

theorem adaptive_holds : Adaptive one flat 1 2 (ends 1) := adaptive_ends 1

/-- The last date must be the expiry. -/
theorem adaptive_fails : ¬ Adaptive one flat 1 2 (ends 2) := fun h => by
  have := h.last 1 rfl ()
  simp [ends] at this

/-- Dates `0`, then `0` or `1` depending on the point, then `1`. -/
def split (i : Fin 3) (ω : Bool) : ℝ≥0 := if i = 0 then 0 else if i = 1 then coin ω else 1

/-- The middle date may depend on what is known at time `0`. -/
theorem adaptive_random_holds : Adaptive two seen 1 3 split where
  stop _ t := inFiltration_seen t _
  mono i j hij ω := by
    fin_cases i <;> fin_cases j <;> cases ω <;> simp_all [split, coin]
  first i hi := ⟨0, fun ω => by
    have : i = 0 := Fin.ext hi
    simp [this, split]⟩
  next _ _ _ _ t := inFiltration_seen t _
  last i hi ω := by
    have : i = 2 := Fin.ext (by simpa using hi)
    simp [this, split]

/-- The same dates are not adaptive if the point is not known at time `0`. -/
theorem adaptive_unknown_fails : ¬ Adaptive two hidden 1 3 split := fun h => by
  have h1 := h.next 0 1 rfl
  have e0 : split 0 = fun _ => 0 := by funext ω; simp [split]
  have e1 : split 1 = coin := by funext ω; simp [split]
  rw [e0, e1] at h1
  exact knownAt_fails h1

theorem preset_holds : Preset one flat 1 2 (ends 1) :=
  ⟨adaptive_ends 1, fun i => ⟨ends 1 i (), fun _ => rfl⟩⟩

/-- An adaptive schedule with a random date is not preset. -/
theorem preset_fails : ¬ Preset two seen 1 3 split := fun h => by
  obtain ⟨c, hc⟩ := h.2 1
  have h1 := hc true
  have h2 := hc false
  simp [split, coin] at h1 h2
  rw [← h1] at h2
  exact one_ne_zero h2

lemma isExercise_ends (T : ℝ≥0) (i : Fin 2) : IsExercise one flat (ends T) (ends T i) :=
  ⟨isStop_unit _, ae_of_all _ fun _ => ⟨i, rfl⟩⟩

theorem isExercise_holds : IsExercise one flat (ends 1) fun _ => 0 := isExercise_ends 1 0

/-- Exercise between the dates is not allowed. -/
theorem isExercise_fails : ¬ IsExercise one flat (ends 1) fun _ => 1 / 2 := fun h => by
  obtain ⟨i, hi⟩ := (ae_dirac_iff (by exact Subsingleton.measurableSet)).1 h.2
  fin_cases i <;> simp [ends] at hi

theorem isMarkovPolicy_holds : IsMarkovPolicy flat 1 1 1 (ends 1) fun _ => 1 := by
  refine ⟨fun _ _ => 1, fun _ => ∅, fun _ => measurable_const, fun _ => MeasurableSet.empty, ?_,
    fun _ => ⟨1, by simp [ends], fun _ _ => notMem_empty _, Or.inr rfl⟩⟩
  intro i j hij ω
  have : j = 1 := by
    apply Fin.ext; have := j.2; simp only [Fin.val_one]; omega
  simp [this, ends]

/-- Under `hidden` the price is the same at both points, so a date that depends on the point is not
a function of the date and the price. -/
theorem isMarkovPolicy_fails :
    ¬ IsMarkovPolicy hidden 1 1 1 split fun _ => 1 := by
  rintro ⟨next, -, -, -, h, -⟩
  have h1 := h 0 1 rfl true
  have h2 := h 0 1 rfl false
  have h3 : split 1 true = split 1 false := by rw [h1, h2]; simp [split, stock, hidden]
  simp [split, coin] at h3

/-! With `σ = 0`, `r = 1`, `K = 2` and starting price `1`, the discounted payoff at time `t` is
`(2 e^{-t} - 1)^+`. It is largest at time `0` and vanishes at time `1`. -/

lemma gain_flat (τ : Unit → ℝ≥0) : gain one flat 1 0 2 1 τ =
    Real.exp (-(τ () : ℝ)) * max (2 - Real.exp (τ () : ℝ)) 0 := by
  unfold gain
  rw [integral_dirac]
  simp [stock, flat, putPay]

lemma gain_flat_le (τ : Unit → ℝ≥0) : gain one flat 1 0 2 1 τ ≤ 1 := by
  rw [gain_flat]
  have h1 : Real.exp (-(τ () : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  have h2 : 1 ≤ Real.exp (τ () : ℝ) := Real.one_le_exp (τ ()).coe_nonneg
  have h3 : max (2 - Real.exp (τ () : ℝ)) 0 ≤ 1 := max_le (by linarith) zero_le_one
  nlinarith [Real.exp_pos (-(τ () : ℝ)), le_max_right (2 - Real.exp (τ () : ℝ)) 0]

lemma gain_flat_zero : gain one flat 1 0 2 1 (fun _ => 0) = 1 := by
  rw [gain_flat]; norm_num

lemma gain_flat_one : gain one flat 1 0 2 1 (fun _ => 1) = 0 := by
  rw [gain_flat]
  have : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [max_eq_right (by push_cast; linarith), mul_zero]

lemma american_flat : american one flat 1 0 2 1 1 = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨fun _ => 0, isStop_unit _, fun _ => zero_le, gain_flat_zero.symm⟩, ?_⟩
  rintro _ ⟨τ, -, -, rfl⟩; exact gain_flat_le τ

/-- With only the date `T` the best value is the European one. -/
lemma bestValue_flat_one (C : (Fin 1 → Unit → ℝ≥0) → Prop) (hC : ∀ τ, C τ ↔ τ = fun _ _ => 1) :
    bestValue one flat 1 0 2 1 C = 0 := by
  refine IsGreatest.csSup_eq ⟨⟨fun _ _ => 1, fun _ => 1, (hC _).2 rfl,
    ⟨isStop_unit _, ae_of_all _ fun _ => ⟨0, rfl⟩⟩, gain_flat_one.symm⟩, ?_⟩
  rintro _ ⟨τ, θ, hτ, hθ, rfl⟩
  obtain ⟨i, hi⟩ := (ae_dirac_iff (by exact Subsingleton.measurableSet)).1 hθ.2
  have : θ = fun _ => 1 := by funext ω; rw [(hC τ).1 hτ] at hi; exact hi
  rw [this, gain_flat_one]

lemma bestValue_flat_two (C : (Fin 2 → Unit → ℝ≥0) → Prop) (hC : C (ends 1)) :
    bestValue one flat 1 0 2 1 C = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨ends 1, fun _ => 0, hC, isExercise_holds, gain_flat_zero.symm⟩, ?_⟩
  rintro _ ⟨τ, θ, -, -, rfl⟩; exact gain_flat_le θ

lemma adaptive_one_iff (τ : Fin 1 → Unit → ℝ≥0) :
    Adaptive one flat 1 1 τ ↔ τ = fun _ _ => 1 := by
  constructor
  · intro h; funext i ω; exact h.last i (by omega) ω
  · rintro rfl
    exact ⟨fun _ => isStop_unit _, fun _ _ _ _ => le_rfl, fun _ _ => ⟨1, fun _ => rfl⟩,
      fun _ _ _ => knownAt_unit _ _, fun _ _ _ => rfl⟩

lemma preset_one_iff (τ : Fin 1 → Unit → ℝ≥0) : Preset one flat 1 1 τ ↔ τ = fun _ _ => 1 :=
  ⟨fun h => (adaptive_one_iff τ).1 h.1, fun h =>
    ⟨(adaptive_one_iff τ).2 h, fun i => ⟨1, fun ω => by rw [h]⟩⟩⟩

theorem bestValue_holds : bestValue one flat 1 0 2 1 (Adaptive one flat 1 2) = 1 :=
  bestValue_flat_two _ (adaptive_ends 1)

theorem bestValue_fails : bestValue one flat 1 0 2 1 (Adaptive one flat 1 1) ≠ 1 := by
  rw [bestValue_flat_one _ adaptive_one_iff]; norm_num

/-- With two dates the holder can exercise at time `0`, so nothing is lost. -/
theorem adaptLoss_holds : adaptLoss one flat 1 0 2 1 2 1 = 0 := by
  unfold adaptLoss; rw [american_flat, bestValue_holds]; norm_num

/-- With one date everything is lost. -/
theorem adaptLoss_fails : adaptLoss one flat 1 0 2 1 1 1 ≠ 0 := by
  unfold adaptLoss; rw [american_flat, bestValue_flat_one _ adaptive_one_iff]; norm_num

lemma adaptLoss_one : adaptLoss one flat 1 0 2 1 1 1 = 1 := by
  unfold adaptLoss; rw [american_flat, bestValue_flat_one _ adaptive_one_iff]; norm_num

theorem presetLoss_holds : presetLoss one flat 1 0 2 1 2 1 = 0 := by
  unfold presetLoss; rw [american_flat, bestValue_flat_two _ preset_holds]; norm_num

lemma presetLoss_one : presetLoss one flat 1 0 2 1 1 1 = 1 := by
  unfold presetLoss; rw [american_flat, bestValue_flat_one _ preset_one_iff]; norm_num

theorem presetLoss_fails : presetLoss one flat 1 0 2 1 1 1 ≠ 0 := by
  rw [presetLoss_one]; norm_num

private lemma sInf_eq_two {A : Set ℕ} (h0 : 0 ∉ A) (h1 : 1 ∉ A) (h2 : 2 ∈ A) : sInf A = 2 := by
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ fun n hn => ?_)
  by_contra h
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · exact h0 hn
  · exact h1 hn

/-- One date loses `1`, two dates lose nothing, so a loss of at most `K / 4 = 1 / 2` needs two. -/
theorem datesNeeded_holds : datesNeeded one flat 1 0 2 1 1 (1 / 4) = 2 := by
  refine sInf_eq_two (fun h => absurd h.1 (by norm_num)) (fun h => ?_) ⟨by norm_num, ?_⟩
  · have := h.2; rw [adaptLoss_one] at this; norm_num at this
  · rw [adaptLoss_holds]; norm_num

theorem datesNeeded_fails : datesNeeded one flat 1 0 2 1 1 (1 / 4) ≠ 1 := by
  rw [datesNeeded_holds]; norm_num

theorem presetDatesNeeded_holds : presetDatesNeeded one flat 1 0 2 1 1 (1 / 4) = 2 := by
  refine sInf_eq_two (fun h => absurd h.1 (by norm_num)) (fun h => ?_) ⟨by norm_num, ?_⟩
  · have := h.2; rw [presetLoss_one] at this; norm_num at this
  · rw [presetLoss_holds]; norm_num

theorem presetDatesNeeded_fails : presetDatesNeeded one flat 1 0 2 1 1 (1 / 4) ≠ 1 := by
  rw [presetDatesNeeded_holds]; norm_num

/-! ## 5. Tests: the explicit rule

With `σ = 1`, `r = 1 / 2` and the zero process the price never moves. Exercise at once is optimal at
every price, and the boundary is `K = 1` at all times. A start at price `e` has distance `1` from it,
and a start at price `e⁻¹` has distance `-1`. -/

lemma stock_still (s : ℝ) (t : ℝ≥0) (ω : Unit) : stock flat (1 / 2) 1 s t ω = s := by
  norm_num [stock, flat]

lemma american_still (T : ℝ≥0) (s : ℝ) : american one flat (1 / 2) 1 1 T s = putPay 1 s := by
  have hg : ∀ τ : Unit → ℝ≥0, gain one flat (1 / 2) 1 1 s τ =
      Real.exp (-(1 / 2) * (τ () : ℝ)) * putPay 1 s := by
    intro τ; unfold gain; rw [integral_dirac, stock_still]
  refine IsGreatest.csSup_eq ⟨⟨fun _ => 0, isStop_unit _, fun _ => zero_le, by rw [hg]; simp⟩, ?_⟩
  rintro _ ⟨τ, -, -, rfl⟩
  rw [hg]
  refine mul_le_of_le_one_left (putPay_nonneg _ _) (Real.exp_le_one_iff.2 ?_)
  nlinarith [(τ ()).coe_nonneg]

lemma boundary_still (T t : ℝ≥0) : boundary one flat (1 / 2) 1 1 T t = 1 := by
  have : {x : ℝ | 0 < x ∧ american one flat (1 / 2) 1 1 (T - t) x = 1 - x} = Ioc 0 1 := by
    ext x
    simp only [mem_ofPred_eq, american_still, putPay, mem_Ioc, max_eq_left_iff, sub_nonneg]
  unfold boundary; rw [this, csSup_Ioc one_pos]

lemma logDist_still (t : ℝ≥0) (c : ℝ) :
    logDist one flat (1 / 2) 1 1 1 t (Real.exp c) = c := by
  rw [logDist, boundary_still, div_one, Real.log_exp, inv_one, one_mul]

theorem logDist_holds : logDist one flat (1 / 2) 1 1 1 0 (Real.exp 1) = 1 := logDist_still 0 1

/-- Below the boundary the distance is negative. -/
theorem logDist_fails : ¬ 0 ≤ logDist one flat (1 / 2) 1 1 1 0 (Real.exp (-1)) := by
  rw [logDist_still]; norm_num

lemma ruleGaps_still : ruleGaps one flat (1 / 2) 1 1 1 (1 / 8) (1 / 2) 0 1 = Iic (1 / 2) := by
  ext h
  simp only [ruleGaps, boundary_still, mem_ofPred_eq, mem_Iic, zero_add]
  constructor
  · rintro ⟨-, h2, -⟩
    rw [← NNReal.coe_le_coe]; push_cast; linarith
  · intro h2
    have h3 : (h : ℝ) ≤ 1 / 2 := by
      have := NNReal.coe_le_coe.2 h2; push_cast at this; exact this
    refine ⟨?_, by linarith, by norm_num⟩
    rw [← NNReal.coe_le_coe]; push_cast; linarith

/-- The gap `1 / 2` is allowed: it is `ξ y ^ 2` with `ξ = 1 / 2` and `y = 1`. -/
theorem ruleGaps_holds : (1 / 2 : ℝ≥0) ∈ ruleGaps one flat (1 / 2) 1 1 1 (1 / 8) (1 / 2) 0 1 := by
  rw [ruleGaps_still]; exact le_rfl

/-- The gap `1` is too long. -/
theorem ruleGaps_fails : ¬ (1 : ℝ≥0) ∈ ruleGaps one flat (1 / 2) 1 1 1 (1 / 8) (1 / 2) 0 1 := by
  rintro ⟨-, h, -⟩
  norm_num at h

/-- Above the boundary the rule takes the largest allowed gap. -/
theorem ruleNext_holds :
    ruleNext one flat (1 / 2) 1 1 1 (1 / 8) (1 / 2) 0 (Real.exp 1) = 1 / 2 := by
  unfold ruleNext
  rw [logDist_holds, ite_eq_left ⟨one_pos, one_pos⟩, ruleGaps_still, csSup_Iic, zero_add]

lemma ruleNext_below (ξ : ℝ) (t : ℝ≥0) :
    ruleNext one flat (1 / 2) 1 1 1 (1 / 8) ξ t (Real.exp (-1)) = 1 := by
  unfold ruleNext
  refine ite_eq_right ?_
  rintro ⟨-, h⟩
  rw [logDist_still] at h
  linarith

/-- Below the boundary the next date is the expiry `1`, not an earlier date. -/
theorem ruleNext_fails :
    ruleNext one flat (1 / 2) 1 1 1 (1 / 8) (1 / 2) 0 (Real.exp (-1)) ≠ 1 / 2 := by
  rw [ruleNext_below]
  intro h
  have := congrArg NNReal.toReal h
  norm_num at this

/-- With `k = 2` and a start at distance `1`, the first date is `1 / 2` and the second is `1`. -/
theorem ruleDate_holds :
    ruleDate one flat (1 / 2) 1 1 1 (Real.exp 1) (1 / 8) (fun _ => 1 / 2) 2 1 () = 1 / 2 ∧
    ruleDate one flat (1 / 2) 1 1 1 (Real.exp 1) (1 / 8) (fun _ => 1 / 2) 2 2 () = 1 := by
  constructor
  · simp only [ruleDate, ite_true]
    rw [ite_eq_left (by norm_num)]
    exact ruleNext_holds
  · simp [ruleDate]

/-- The first date is not the starting time `0`. -/
theorem ruleDate_fails :
    ruleDate one flat (1 / 2) 1 1 1 (Real.exp 1) (1 / 8) (fun _ => 1 / 2) 2 1 () ≠ 0 := by
  rw [ruleDate_holds.1]; norm_num

/-- A process on two points that starts at `0` at `true` and at `-1` at `false`. Under the point
mass at `true` the second point is null, so the process is almost surely zero. -/
def offNull (_ : ℝ≥0) (ω : Bool) : ℝ := if ω then 0 else -1

lemma american_offNull (T : ℝ≥0) (s : ℝ) :
    american (Measure.dirac true) offNull (1 / 2) 1 1 T s = putPay 1 s := by
  have hg : ∀ τ : Bool → ℝ≥0, gain (Measure.dirac true) offNull (1 / 2) 1 1 s τ =
      Real.exp (-(1 / 2) * (τ true : ℝ)) * putPay 1 s := by
    intro τ; unfold gain; rw [integral_dirac]; norm_num [stock, offNull]
  refine IsGreatest.csSup_eq
    ⟨⟨fun _ => 0, isStop_const _ _ 0, fun _ => zero_le, by rw [hg]; simp⟩, ?_⟩
  rintro _ ⟨τ, -, -, rfl⟩
  rw [hg]
  refine mul_le_of_le_one_left (putPay_nonneg _ _) (Real.exp_le_one_iff.2 ?_)
  nlinarith [(τ true).coe_nonneg]

lemma boundary_offNull (T t : ℝ≥0) :
    boundary (Measure.dirac true) offNull (1 / 2) 1 1 T t = 1 := by
  have : {x : ℝ | 0 < x ∧ american (Measure.dirac true) offNull (1 / 2) 1 1 (T - t) x = 1 - x} =
      Ioc 0 1 := by
    ext x
    simp only [mem_ofPred_eq, american_offNull, putPay, mem_Ioc, max_eq_left_iff, sub_nonneg]
  unfold boundary; rw [this, csSup_Ioc one_pos]

/-- At the null point the price at time `0` is `e^{-1/2}`, below the boundary, although the starting
price `e^{1/2}` is above it. -/
theorem offNull_price_below :
    logDist (Measure.dirac true) offNull (1 / 2) 1 1 1 0
      (stock offNull (1 / 2) 1 (Real.exp (1 / 2)) 0 false) = -(1 / 2) := by
  rw [logDist, boundary_offNull, stock, ← Real.exp_add, div_one, Real.log_exp]
  norm_num [offNull]

/-- The first date of the rule is deterministic at every point, also where `S_0` differs from the
starting price. With `k = 2`, start `e^{1/2}` and `ξ = 1 / 2` it is `ξ (1 / 2) ^ 2 = 1 / 8`. -/
theorem ruleDate_first_deterministic (ω : Bool) :
    ruleDate (Measure.dirac true) offNull (1 / 2) 1 1 1 (Real.exp (1 / 2)) (1 / 8)
      (fun _ => 1 / 2) 2 1 ω = 1 / 8 := by
  have hd : logDist (Measure.dirac true) offNull (1 / 2) 1 1 1 0 (Real.exp (1 / 2)) = 1 / 2 := by
    rw [logDist, boundary_offNull, div_one, Real.log_exp, inv_one, one_mul]
  have hg : ruleGaps (Measure.dirac true) offNull (1 / 2) 1 1 1 (1 / 8) (1 / 2) 0 (1 / 2) =
      Iic (1 / 8) := by
    ext h
    simp only [ruleGaps, boundary_offNull, mem_ofPred_eq, mem_Iic, zero_add]
    constructor
    · rintro ⟨-, h2, -⟩
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    · intro h2
      have h3 : (h : ℝ) ≤ 1 / 8 := by
        have := NNReal.coe_le_coe.2 h2; push_cast at this; exact this
      refine ⟨?_, by linarith, by norm_num⟩
      rw [← NNReal.coe_le_coe]; push_cast; linarith
  simp only [ruleDate, ite_true]
  rw [ite_eq_left (by norm_num)]
  unfold ruleNext
  rw [hd, ite_eq_left ⟨one_pos, by norm_num⟩, hg, csSup_Iic, zero_add]

lemma ruleIndex_below :
    ruleIndex one flat (1 / 2) 1 1 1 (Real.exp (-1)) (1 / 8) (fun _ => 1 / 2) 3 () = 1 := by
  refine IsLeast.csInf_eq ⟨Or.inl ⟨le_rfl, by norm_num, ?_⟩, ?_⟩
  · rw [stock_still, logDist_still]; norm_num
  · rintro i (⟨h, -⟩ | h)
    · exact h
    · omega

/-- With `k = 3`, a price that is below the boundary at the first date is exercised there. -/
theorem ruleIndex_holds :
    ruleIndex one flat (1 / 2) 1 1 1 (Real.exp (-1)) (1 / 8) (fun _ => 1 / 2) 3 () = 1 :=
  ruleIndex_below

/-- With `k = 3`, a price that stays above the boundary is not exercised at the first date. -/
theorem ruleIndex_fails :
    ruleIndex one flat (1 / 2) 1 1 1 (Real.exp 1) (1 / 8) (fun _ => 1 / 2) 3 () ≠ 1 := by
  have h : ruleIndex one flat (1 / 2) 1 1 1 (Real.exp 1) (1 / 8) (fun _ => 1 / 2) 3 () = 2 := by
    refine IsLeast.csInf_eq ⟨Or.inr rfl, ?_⟩
    rintro i (⟨-, -, h⟩ | h)
    · rw [stock_still, logDist_still] at h
      linarith
    · omega
  rw [h]; norm_num

/-- With `k = 2` and a start above the boundary, exercise takes place at the date `1 / 2`. -/
theorem ruleExercise_holds :
    ruleExercise one flat (1 / 2) 1 1 1 (Real.exp 1) (1 / 8) (fun _ => 1 / 2) 2 () = 1 / 2 := by
  have h : ruleIndex one flat (1 / 2) 1 1 1 (Real.exp 1) (1 / 8) (fun _ => 1 / 2) 2 () = 1 := by
    refine IsLeast.csInf_eq ⟨Or.inr rfl, ?_⟩
    rintro i (⟨h, -⟩ | h)
    · exact h
    · omega
  unfold ruleExercise
  rw [h]; exact ruleDate_holds.1

/-- Exercise is not put off to the last date. -/
theorem ruleExercise_fails :
    ruleExercise one flat (1 / 2) 1 1 1 (Real.exp 1) (1 / 8) (fun _ => 1 / 2) 2 () ≠ 1 := by
  rw [ruleExercise_holds]
  intro h
  have := congrArg NNReal.toReal h
  norm_num at this

end BlackScholesAmericanPutSharpCalendar.Sanity
