/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.RuleGap
public import BlackScholesAmericanPutSharpCalendar.RuleConst

/-!
# The explicit rule as a policy, and its loss
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {r σ K s : ℝ} {T : ℝ≥0}

/-- The next date of the rule as a function of the state. -/
def rNext (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (r σ K : ℝ) (T : ℝ≥0) (ζ : ℝ) (ξ : ℕ → ℝ) (k i : ℕ)
    (p : ℝ≥0 × ℝ) : ℝ≥0 :=
  if i + 2 < k then ruleNext P B r σ K T ζ (ξ (k - (i + 2))) p.1 p.2 else max p.1 T

/-- The exercise region of the rule. -/
def rStop (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (r σ K : ℝ) (T : ℝ≥0) (k i : ℕ) : Set (ℝ≥0 × ℝ) :=
  {p | i + 2 < k → logDist P B r σ K T p.1 p.2 ≤ 0}

lemma rule_data (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ : ℝ}
    (hζ : 0 ≤ ζ) {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n) (s : ℝ) (k : ℕ) :
    PolicyData T (ruleNext P B r σ K T ζ (ξ (k - 1)) 0 s) (rNext P B r σ K T ζ ξ k)
      (rStop P B r σ K T k) where
  hc := (ruleNext_bounds hB hr hσ hK hζ (hξ _) zero_le s).2
  hnm i := by
    unfold rNext
    split_ifs
    · exact measurable_ruleNext hB hr hσ hK hζ (hξ _)
    · fun_prop
  hnx i t x ht := by
    unfold rNext
    split_ifs
    · exact ruleNext_bounds hB hr hσ hK hζ (hξ _) ht x
    · exact ⟨le_max_left _ _, max_le ht le_rfl⟩
  hSx i := by
    have hc := (continuous_bdAt (T := T) hr hσ hK).measurable
    have hy : Measurable fun p : ℝ≥0 × ℝ => logDist P B r σ K T p.1 p.2 := by
      simp only [logDist_eq hB hr hσ hK]; fun_prop
    unfold rStop
    by_cases h : i + 2 < k
    · simp only [h, true_imp_iff]; exact measurableSet_le hy measurable_const
    · simp only [h, false_imp_iff]; exact MeasurableSet.univ

/-- The dates of the rule are the dates of the policy. -/
lemma ruleDate_eq (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ : ℝ}
    (hζ : 0 ≤ ζ) {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n) (s : ℝ) {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (ω : Ω) :
    ruleDate P B r σ K T s ζ ξ k (i + 1) ω =
      polDate B r σ s (ruleNext P B r σ K T ζ (ξ (k - 1)) 0 s) (rNext P B r σ K T ζ ξ k) i ω := by
  have h := rule_data (T := T) hB hr hσ hK hζ hξ s k
  induction i with
  | zero =>
    rw [ruleDate, ite_eq_left (by omega)]
    simp only [zero_add, ruleDate, ite_true]
    rfl
  | succ i ih =>
    have h1 := polDate_le (B := B) (r := r) (σ := σ) (s := s) h.hc h.hnx i ω
    rw [ruleDate, polDate, ← ih]
    unfold rNext
    by_cases h2 : i + 2 < k
    · rw [ite_eq_left (by omega), ite_eq_left h2, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right h2, ih]; exact (max_eq_right h1).symm

lemma rule_last (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ : ℝ}
    (hζ : 0 ≤ ζ) {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n) (s : ℝ) {k : ℕ} (hk : 2 ≤ k) (ω : Ω) :
    polDate B r σ s (ruleNext P B r σ K T ζ (ξ (k - 1)) 0 s) (rNext P B r σ K T ζ ξ k) (k - 1) ω =
      T := by
  rw [← ruleDate_eq hB hr hσ hK hζ hξ s hk, ruleDate, ite_eq_right (by omega)]

/-- The exercise time of the rule is the exercise time of the policy. -/
lemma ruleExercise_eq (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ : ℝ}
    (hζ : 0 ≤ ζ) {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n) (s : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ruleExercise P B r σ K T s ζ ξ k =
      polTime B r σ s (ruleNext P B r σ K T ζ (ξ (k - 1)) 0 s) (rNext P B r σ K T ζ ξ k)
        (rStop P B r σ K T k) (k - 1) := by
  funext ω
  obtain ⟨c, hc⟩ : ∃ c, c = ruleNext P B r σ K T ζ (ξ (k - 1)) 0 s := ⟨_, rfl⟩
  have hd := fun i => ruleDate_eq (T := T) hB hr hσ hK hζ hξ s hk i ω
  rw [← hc] at hd ⊢
  -- the two families of conditions agree
  have hmem : ∀ i, i + 2 ≤ k → ((i + 1 < k ∧
      logDist P B r σ K T (ruleDate P B r σ K T s ζ ξ k (i + 1) ω)
        (stock B r σ s (ruleDate P B r σ K T s ζ ξ k (i + 1) ω) ω) ≤ 0) ∨ i + 2 = k ↔
      polState B r σ s c (rNext P B r σ K T ζ ξ k) i ω ∈ rStop P B r σ K T k i) := by
    intro i hi
    rw [hd i]
    simp only [rStop, polState, mem_ofPred_eq]
    constructor
    · rintro (h | h) h'
      · exact h.2
      · omega
    · intro h
      rcases hi.lt_or_eq with h1 | h1
      · exact Or.inl ⟨by omega, h h1⟩
      · exact Or.inr h1
  obtain ⟨q, hq⟩ : ∃ q, q = polIndex B r σ s c (rNext P B r σ K T ζ ξ k) (rStop P B r σ K T k)
    (k - 1) ω := ⟨_, rfl⟩
  have hle : ∀ i, polState B r σ s c (rNext P B r σ K T ζ ξ k) i ω ∈ rStop P B r σ K T k i → q ≤ i :=
    fun i hi => by rw [hq]; exact Nat.sInf_le (Or.inl hi)
  have hq1 : q + 2 ≤ k := by
    have := hle (k - 2) (by intro h; omega)
    omega
  have hq2 : polState B r σ s c (rNext P B r σ K T ζ ξ k) q ω ∈ rStop P B r σ K T k q := by
    rcases (polIndex_spec (B := B) (r := r) (σ := σ) (s := s) (c := c)
      (nx := rNext P B r σ K T ζ ξ k) (Sx := rStop P B r σ K T k) (k - 1) ω).2.1 with h | h
    · rw [← hq] at h; exact h
    · omega
  have hidx : ruleIndex P B r σ K T s ζ ξ k ω = q + 1 := by
    unfold ruleIndex
    refine le_antisymm (Nat.sInf_le ?_) ?_
    · rcases (hmem q hq1).2 hq2 with h | h
      · exact Or.inl ⟨by omega, h.1, h.2⟩
      · exact Or.inr (by omega)
    · refine le_csInf ⟨k - 1, Or.inr (by omega)⟩ fun i hi => ?_
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by rcases hi with h | h <;> omega⟩
      have hj : j + 2 ≤ k := by rcases hi with h | h <;> omega
      refine Nat.succ_le_succ (hle j ((hmem j hj).1 ?_))
      rcases hi with h | h
      · exact Or.inl ⟨h.2.1, h.2.2⟩
      · exact Or.inr (by omega)
  unfold ruleExercise polTime
  rw [hidx, hd q, hq]

/-- The rule gives an adaptive schedule with an exercise time, and a Markov policy. -/
theorem rule_policy (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ : ℝ}
    (hζ : 0 ≤ ζ) {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n) (s : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    Adaptive P B T k (fun i ω => ruleDate P B r σ K T s ζ ξ k (i.val + 1) ω) ∧
    IsExercise P B (fun (i : Fin k) ω => ruleDate P B r σ K T s ζ ξ k (i.val + 1) ω)
      (ruleExercise P B r σ K T s ζ ξ k) ∧
    IsMarkovPolicy B r σ s (fun (i : Fin k) ω => ruleDate P B r σ K T s ζ ξ k (i.val + 1) ω)
      (ruleExercise P B r σ K T s ζ ξ k) := by
  have h := rule_data (T := T) hB hr hσ hK hζ hξ s k
  have hl := rule_last (T := T) hB hr hσ hK hζ hξ s hk
  rw [ruleExercise_eq hB hr hσ hK hζ hξ s hk]
  simp only [ruleDate_eq hB hr hσ hK hζ hξ s hk]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ⟨policy_adaptive hB h hl, policy_exercise hB h, policy_markov h⟩

/-- **The loss of the rule.** The hypotheses are the conclusions of `exists_rule_constants`. -/
theorem rule_loss_le (hB : IsBrownianReal B P) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {ζ : ℝ}
    (hζ : 0 ≤ ζ) {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n) {β₀ : ℝ} {C : ℕ → ℝ} (hβ : 0 ≤ β₀)
    (hC : ∀ n, 0 ≤ C n) (hC0 : K * (σ + σ * Real.exp σ + 1) ≤ C 0)
    (hstep : ∀ (n : ℕ) (t h x : ℝ), t ≤ T → 0 ≤ h → h ≤ t → bd r σ K t < x →
      h ≤ ξ (n + 1) * (x - bd r σ K t) ^ 2 →
      bd r σ K (t - h) - bd r σ K t ≤ ζ * (x - bd r σ K t) →
      (h = t ∨ h = ξ (n + 1) * (x - bd r σ K t) ^ 2 ∨
        bd r σ K (t - h) - bd r σ K t = ζ * (x - bd r σ K t)) →
      cost r σ K t h x + evo (drift r σ) r h (rootMaj r σ K β₀ (C n) (t - h)) x ≤
        rootMaj r σ K β₀ (C (n + 1)) t x)
    (hs : 0 < s) (hx : bd r σ K T < Real.log s / σ) {k : ℕ} (hk : 2 ≤ k) :
    val r σ K T (Real.log s / σ) - gain P B r σ K s (ruleExercise P B r σ K T s ζ ξ k) ≤
      rootMaj r σ K β₀ (C (k - 1)) T (Real.log s / σ) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = Real.log s / σ := ⟨_, rfl⟩
  have hsx : s = Real.exp (σ * x₀) := by
    rw [hx₀, show σ * (Real.log s / σ) = Real.log s by field_simp, Real.exp_log hs]
  rw [← hx₀] at hx ⊢
  -- one step of the rule
  have core : ∀ (n : ℕ) (t : ℝ≥0) (z : ℝ), t ≤ T → bd r σ K ((T : ℝ) - t) < z →
      ∀ q, q = ruleNext P B r σ K T ζ (ξ (n + 1)) t (Real.exp (σ * z)) → t ≤ q ∧ q ≤ T ∧
      val r σ K ((T : ℝ) - t) z - rootMaj r σ K β₀ (C (n + 1)) ((T : ℝ) - t) z ≤
        evo (drift r σ) r ((q : ℝ) - t) (fun y => val r σ K ((T : ℝ) - q) y -
          rootMaj r σ K β₀ (C n) ((T : ℝ) - q) y) z := by
    intro n t z ht hz q hq
    have hb := ruleNext_bounds (T := T) hB hr hσ hK hζ (hξ (n + 1)) ht (Real.exp (σ * z))
    rw [← hq] at hb
    refine ⟨hb.1, hb.2, ?_⟩
    have htq : (t : ℝ) ≤ q := hb.1
    have hqT : (q : ℝ) ≤ T := hb.2
    have hy : logDist P B r σ K T t (Real.exp (σ * z)) = z - bd r σ K ((T : ℝ) - t) := by
      rw [logDist_exp hB hr hσ hK, bdAt_eq ht]
    have key : ((q : ℝ) - t ≤ ξ (n + 1) * (z - bd r σ K ((T : ℝ) - t)) ^ 2) ∧
        bd r σ K ((T : ℝ) - t - (q - t)) - bd r σ K ((T : ℝ) - t) ≤
          ζ * (z - bd r σ K ((T : ℝ) - t)) ∧
        ((q : ℝ) - t = (T : ℝ) - t ∨ (q : ℝ) - t = ξ (n + 1) * (z - bd r σ K ((T : ℝ) - t)) ^ 2 ∨
          bd r σ K ((T : ℝ) - t - (q - t)) - bd r σ K ((T : ℝ) - t) =
            ζ * (z - bd r σ K ((T : ℝ) - t))) := by
      have hyp : 0 < z - bd r σ K ((T : ℝ) - t) := sub_pos.2 hz
      rcases ht.lt_or_eq with htT | htT
      · obtain ⟨h, hh⟩ : ∃ h, h = sSup (ruleGaps P B r σ K T ζ (ξ (n + 1)) t
          (z - bd r σ K ((T : ℝ) - t))) := ⟨_, rfl⟩
        have hg := ruleGaps_greatest (T := T) hB hr hσ hK hζ (hξ (n + 1)) ht hyp.le
        rw [← hh] at hg
        have hqe : q = t + h := by
          rw [hq, ruleNext, hy, ite_eq_left ⟨htT, hyp⟩, hh]
        have h1 := hg.1
        have h2 := ruleGaps_maximal hB hr hσ hK hg
        rw [ruleGaps_eq hB hr hσ hK] at h1
        have h3 : (q : ℝ) - t = h := by rw [hqe]; push_cast; ring
        have h4 : (T : ℝ) - t - h = (T : ℝ) - ((t + h : ℝ≥0) : ℝ) := by push_cast; ring
        rw [bdAt_eq h1.1, bdAt_eq ht] at h2
        have h5 := h1.2.2
        rw [bdAt_eq h1.1, bdAt_eq ht] at h5
        rw [h3, h4]
        refine ⟨h1.2.1, h5, h2.imp (fun h6 => ?_) id⟩
        rw [← h6]; push_cast; ring
      · have hqe : (q : ℝ) = T := le_antisymm hqT (by rw [← htT]; exact htq)
        have e : (q : ℝ) - t = 0 := by rw [hqe, htT]; ring
        rw [e, sub_zero, sub_self]
        have := hξ (n + 1)
        refine ⟨by positivity, by positivity, Or.inl ?_⟩
        rw [htT]; ring
    have h1 := hstep n ((T : ℝ) - t) ((q : ℝ) - t) z (by linarith [t.coe_nonneg]) (by linarith)
      (by linarith) hz key.1 key.2.1 key.2.2
    have e : (T : ℝ) - t - (q - t) = (T : ℝ) - q := by ring
    unfold cost at h1
    rw [e] at h1
    rw [evo_sub (adm_val hr.le hσ.le hK.le _) (adm_rootMaj hr hσ hK (hC n) β₀ _)]
    linarith
  -- the comparison functions
  have hWc : ∀ n, Continuous (Function.uncurry fun t z => val r σ K (toGo T t) z -
      rootMaj r σ K β₀ (C n) (toGo T t) z) := fun n => by
    have h1 : Continuous fun p : ℝ × ℝ => (toGo T p.1, p.2) :=
      (continuous_toGo.comp continuous_fst).prodMk continuous_snd
    exact ((continuous_val hr.le hσ hK.le).comp h1).sub ((continuous_rootMaj hr hσ hK β₀ (C n)).comp h1)
  have hWb : ∀ n t z, |val r σ K (toGo T t) z - rootMaj r σ K β₀ (C n) (toGo T t) z| ≤ K :=
    fun n t z => by
      have h1 := rootMaj_nonneg (σ := σ) hr.le hK.le (hC n) β₀ (toGo T t) z
      have h2 := rootMaj_le_val (r := r) (σ := σ) (K := K) β₀ (C n) (toGo T t) z
      have h3 := val_le_strike (σ := σ) hr.le hK.le (toGo T t) z
      rw [abs_of_nonneg (by linarith)]; linarith
  have h := rule_data (T := T) hB hr hσ hK hζ hξ s k
  have hge := policy_ge (P := P) (B := B) (r := r) (σ := σ) (s := s) (m := k - 1) hB hσ hs hK.le h
    (rule_last hB hr hσ hK hζ hξ s hk)
    (W := fun i t z => if i + 1 < k then val r σ K (toGo T t) z -
      rootMaj r σ K β₀ (C (k - 2 - i)) (toGo T t) z else 0) (D := K)
    (v₀ := val r σ K T x₀ - rootMaj r σ K β₀ (C (k - 1)) T x₀)
    (fun i => by
      by_cases h1 : i + 1 < k
      · simp only [h1, ite_true]; exact hWc _
      · simp only [h1, ite_false]; exact continuous_const)
    (fun i t z => by
      by_cases h1 : i + 1 < k
      · simp only [h1, ite_true]; exact hWb _ _ _
      · simp only [h1, ite_false, abs_zero]; exact hK.le) ?_ ?_ ?_ ?_
  · rw [ruleExercise_eq hB hr hσ hK hζ hξ s hk]; linarith
  · have h1 := core (k - 2) 0 x₀ zero_le (by simpa using hx) _ rfl
    have e1 : k - 2 + 1 = k - 1 := by omega
    rw [e1, ← hsx] at h1
    simp only [show 0 + 1 < k by omega, ite_true, Nat.sub_zero, toGo_eq h.hc]
    rw [← hx₀]
    simpa using h1.2.2
  · intro i hi t z ht hmem
    have h1 : i + 1 < k := by omega
    simp only [h1, ite_true, toGo_eq ht]
    have htT : (0 : ℝ) ≤ (T : ℝ) - t := sub_nonneg.2 ht
    by_cases h2 : i + 2 < k
    · have h3 : logDist P B r σ K T t (Real.exp (σ * z)) ≤ 0 := hmem h2
      rw [logDist_exp hB hr hσ hK, bdAt_eq ht, sub_nonpos] at h3
      have h4 := (exc_eq_zero_iff hr hσ hK _ _).2 h3
      have h5 := rootMaj_nonneg (σ := σ) hr.le hK.le (hC (k - 2 - i)) β₀ ((T : ℝ) - t) z
      have h6 := le_pay (σ := σ) (K := K) z
      unfold exc at h4
      linarith
    · have h3 : k - 2 - i = 0 := by omega
      rw [h3]
      linarith [val_sub_pay_le hr hσ hK hβ htT hC0 z]
  · intro i hi t z ht hmem
    have h2 : i + 2 < k ∧ 0 < logDist P B r σ K T t (Real.exp (σ * z)) := by
      simpa only [rStop, mem_ofPred_eq, not_forall, not_le, exists_prop] using hmem
    have h3 := h2.2
    rw [logDist_exp hB hr hσ hK, bdAt_eq ht, sub_pos] at h3
    have e1 : k - 2 - i = (k - 2 - (i + 1)) + 1 := by omega
    have e2 : k - (i + 2) = (k - 2 - (i + 1)) + 1 := by omega
    have h4 := core (k - 2 - (i + 1)) t z ht h3 _ rfl
    have h5 : rNext P B r σ K T ζ ξ k i (t, Real.exp (σ * z)) =
        ruleNext P B r σ K T ζ (ξ (k - 2 - (i + 1) + 1)) t (Real.exp (σ * z)) := by
      rw [rNext, ite_eq_left h2.1, e2]
    rw [h5]
    simp only [show i + 1 < k by omega, show i + 1 + 1 < k by omega, ite_true, toGo_eq ht,
      toGo_eq h4.2.1]
    rw [e1]
    exact h4.2.2
  · intro z
    simp only [show ¬ (k - 1 + 1 < k) by omega, ite_false]
    exact pay_nonneg z

end BlackScholesAmericanPutSharpCalendar
