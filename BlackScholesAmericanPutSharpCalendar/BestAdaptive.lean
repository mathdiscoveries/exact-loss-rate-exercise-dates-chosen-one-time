/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Policy
public import BlackScholesAmericanPutSharpCalendar.Argmax

/-!
# The best adaptive schedule

With `m + 1` dates the best value over adaptive schedules is `Cont m T`, and it is attained by a Markov
policy. This holds for every real rate `r`, all `σ, K > 0` and every positive starting price.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {r σ K s : ℝ} {T : ℝ≥0}

/-- The time to go, kept in `[0, T]`. -/
def toGo (T : ℝ≥0) (t : ℝ) : ℝ := max (min ((T : ℝ) - t) T) 0

lemma toGo_eq {t : ℝ≥0} (ht : t ≤ T) : toGo T t = (T : ℝ) - t := by
  have h : (t : ℝ) ≤ T := ht
  unfold toGo
  rw [min_eq_left (by linarith [t.coe_nonneg]), max_eq_left (by linarith)]

lemma abs_toGo_le (t : ℝ) : |toGo T t| ≤ T := by
  unfold toGo
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (min_le_right _ _) T.coe_nonneg

lemma continuous_toGo : Continuous (toGo T) := by unfold toGo; fun_prop

lemma continuous_rem (hK : 0 ≤ K) (j : ℕ) :
    Continuous (Function.uncurry fun t x => Rem r σ K j (toGo T t) x) := by
  cases j with
  | zero => exact continuous_pay.comp continuous_snd
  | succ j =>
    exact (continuous_dyn hK j).comp
      ((continuous_toGo.comp continuous_fst).prodMk continuous_snd)

lemma abs_rem_le (hK : 0 ≤ K) (j : ℕ) (t x : ℝ) :
    |Rem r σ K j (toGo T t) x| ≤ K * Real.exp (|r| * T) := by
  cases j with
  | zero =>
    refine (abs_of_nonneg (pay_nonneg x)).trans_le ((pay_le hK x).trans ?_)
    exact le_mul_of_one_le_right hK (Real.one_le_exp (by positivity))
  | succ j => exact dyn_abs_le_one hK j (abs_toGo_le t) x

lemma pay_le_rem (j : ℕ) (t x : ℝ) : pay σ K x ≤ Rem r σ K j t x := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact pay_le_dyn j t x

/-- Waiting for the length `h` is no better than the best continuation. With one date to come the
length must be the whole time to go. -/
lemma evo_rem_le_cont (hK : 0 ≤ K) (j : ℕ) {t h : ℝ} (hh : 0 ≤ h) (hht : h ≤ t)
    (h0 : j = 0 → h = t) (x : ℝ) :
    evo (drift r σ) r h (Rem r σ K j (t - h)) x ≤ Cont r σ K j t x := by
  cases j with
  | zero => rw [h0 rfl]; exact le_rfl
  | succ j => exact evo_rem_le hK j hh hht x

/-- No adaptive schedule does better than `Cont`. -/
theorem adaptive_le_cont (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) {m : ℕ}
    {τ : Fin (m + 1) → Ω → ℝ≥0} {θ : Ω → ℝ≥0} (hτ : Adaptive P B T (m + 1) τ)
    (hθ : IsExercise P B τ θ) :
    gain P B r σ K s θ ≤ Cont r σ K m T (Real.log s / σ) := by
  have hT : ∀ i ω, τ i ω ≤ T := fun i ω => by
    rw [← hτ.last ⟨m, by omega⟩ rfl ω]
    exact hτ.mono _ _ (Fin.le_def.2 (by simp only; omega)) ω
  refine schedule_le hB hσ hs hK.le (by omega) hτ hθ
    (W := fun i t => Rem r σ K (m - i) (toGo T t)) (fun i => continuous_rem hK.le _)
    (fun i t y => abs_rem_le hK.le _ t y) ?_ (fun i t z _ => pay_le_rem _ _ z) ?_
  · intro i hi ω
    have h1 : (τ i ω : ℝ) ≤ T := hT i ω
    simp only [toGo_eq (hT i ω), Nat.sub_zero]
    refine evo_rem_le_cont hK.le m (τ i ω).coe_nonneg h1 (fun hm => ?_) _
    rw [hτ.last i (by omega) ω]
  · intro i j hij ω z
    have h1 : (τ j ω : ℝ) ≤ T := hT j ω
    have h2 : (τ i ω : ℝ) ≤ τ j ω := hτ.mono i j (Fin.le_def.2 (by omega)) ω
    have e1 : m - i.val = (m - j.val) + 1 := by omega
    have e2 : (T : ℝ) - τ j ω = ((T : ℝ) - τ i ω) - ((τ j ω : ℝ) - τ i ω) := by ring
    simp only [toGo_eq (hT j ω), toGo_eq (hT i ω), e1]
    rw [e2]
    refine (evo_rem_le_cont hK.le (m - j.val) (by linarith) (by linarith) (fun hm => ?_) z).trans
      (cont_le_dyn _ _ _)
    rw [hτ.last j (by omega) ω]

/-! ### The optimal policy -/

/-- The first date of the optimal policy. -/
def optFirst (r σ K : ℝ) (T : ℝ≥0) (x₀ : ℝ) (m : ℕ) : ℝ≥0 :=
  if 0 < m then Real.toNNReal (bestFrac r σ K (m - 1) (T, x₀) * T) else T

/-- The next date of the optimal policy, from the date and the price. -/
def optNext (r σ K : ℝ) (T : ℝ≥0) (m i : ℕ) (p : ℝ≥0 × ℝ) : ℝ≥0 :=
  if i + 1 < m then
    p.1 + Real.toNNReal (bestFrac r σ K (m - 2 - i) ((T : ℝ) - p.1, Real.log p.2 / σ) *
      ((T : ℝ) - p.1))
  else max p.1 T

/-- The optimal policy exercises when waiting is not strictly better. -/
def optStop (r σ K : ℝ) (T : ℝ≥0) (m i : ℕ) : Set (ℝ≥0 × ℝ) :=
  {p | Cont r σ K (m - 1 - i) ((T : ℝ) - p.1) (Real.log p.2 / σ) ≤ pay σ K (Real.log p.2 / σ)}

lemma measurable_cont (hK : 0 ≤ K) (n : ℕ) :
    Measurable fun p : ℝ × ℝ => Cont r σ K n p.1 p.2 := by
  cases n with
  | zero =>
    have : Continuous fun p : ℝ × ℝ => evo (drift r σ) r p.1 (pay σ K) p.2 :=
      continuous_evo (F := fun _ : ℝ × ℝ => pay σ K) (continuous_pay.comp continuous_snd)
        continuous_fst continuous_snd (continuous_const (y := K)) fun _ y => abs_pay_le hK y
    exact this.measurable
  | succ n =>
    have e : (fun p : ℝ × ℝ => Cont r σ K (n + 1) p.1 p.2) =
        fun p => Function.uncurry (contFun r σ K n) (bestFrac r σ K n p, p) :=
      funext fun p => cont_eq_bestFrac hK n p.1 p.2
    rw [e]
    exact (continuous_contFun hK n).measurable.comp ((measurable_bestFrac hK n).prodMk measurable_id)

lemma opt_data (hK : 0 ≤ K) (x₀ : ℝ) (m : ℕ) :
    PolicyData T (optFirst r σ K T x₀ m) (optNext r σ K T m) (optStop r σ K T m) where
  hc := by
    unfold optFirst
    split_ifs
    · have h := bestFrac_mem (r := r) (σ := σ) hK (m - 1) ((T : ℝ), x₀)
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      exact mul_le_of_le_one_left T.coe_nonneg h.2
    · exact le_rfl
  hnm i := by
    have h2 : Measurable fun p : ℝ≥0 × ℝ => ((T : ℝ) - p.1, Real.log p.2 / σ) := by fun_prop
    unfold optNext
    split_ifs
    · exact measurable_fst.add ((((measurable_bestFrac hK _).comp h2).mul
        (by fun_prop : Measurable fun p : ℝ≥0 × ℝ => (T : ℝ) - p.1)).real_toNNReal)
    · fun_prop
  hnx i t x ht := by
    unfold optNext
    split_ifs
    · refine ⟨le_self_add, ?_⟩
      have h := bestFrac_mem (r := r) (σ := σ) hK (m - 2 - i) ((T : ℝ) - t, Real.log x / σ)
      have ht' : (0 : ℝ) ≤ (T : ℝ) - t := sub_nonneg.2 ht
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ (mul_nonneg h.1 ht')]
      have := mul_le_of_le_one_left ht' h.2
      linarith
    · exact ⟨le_max_left _ _, max_le ht le_rfl⟩
  hSx i := by
    have h2 : Measurable fun p : ℝ≥0 × ℝ => ((T : ℝ) - p.1, Real.log p.2 / σ) := by fun_prop
    exact measurableSet_le ((measurable_cont hK _).comp h2)
      (continuous_pay.measurable.comp (measurable_snd.comp h2))

omit [MeasurableSpace Ω] in
lemma opt_last (hK : 0 ≤ K) (x₀ : ℝ) (m : ℕ) (ω : Ω) :
    polDate B r σ s (optFirst r σ K T x₀ m) (optNext r σ K T m) m ω = T := by
  have h := opt_data (r := r) (σ := σ) (T := T) hK x₀ m
  cases m with
  | zero => simp [polDate, optFirst]
  | succ m =>
    have h1 := polDate_le (B := B) (r := r) (σ := σ) (s := s) h.hc h.hnx m ω
    rw [polDate, optNext, ite_eq_right (by omega)]
    exact max_eq_right h1

/-- The optimal policy attains `Cont`. -/
theorem opt_policy_ge (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) (m : ℕ) :
    Cont r σ K m T (Real.log s / σ) ≤ gain P B r σ K s
      (polTime B r σ s (optFirst r σ K T (Real.log s / σ) m) (optNext r σ K T m)
        (optStop r σ K T m) m) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = Real.log s / σ := ⟨_, rfl⟩
  have h := opt_data (r := r) (σ := σ) (T := T) hK.le x₀ m
  rw [← hx₀]
  have hlog : ∀ z, Real.log (Real.exp (σ * z)) / σ = z := fun z => by
    rw [Real.log_exp]; field_simp
  refine policy_ge hB hσ hs hK.le h (opt_last hK.le x₀ m)
    (W := fun i t => Rem r σ K (m - i) (toGo T t)) (fun i => continuous_rem hK.le _)
    (fun i t y => abs_rem_le hK.le _ t y) ?_ ?_ ?_ ?_
  · simp only [toGo_eq h.hc, Nat.sub_zero]
    rw [← hx₀]
    cases m with
    | zero => simp [optFirst, Cont]; exact le_rfl
    | succ m =>
      have hq := bestFrac_mem (r := r) (σ := σ) hK.le m ((T : ℝ), x₀)
      have e : ((optFirst r σ K T x₀ (m + 1) : ℝ≥0) : ℝ) = bestFrac r σ K m (T, x₀) * T := by
        rw [optFirst, ite_eq_left (Nat.succ_pos m), Nat.add_sub_cancel,
          Real.coe_toNNReal _ (mul_nonneg hq.1 T.coe_nonneg)]
      rw [e, cont_eq_bestFrac hK.le]
      refine le_of_eq ?_
      unfold contFun Rem
      simp only
      congr 2; ring
  · intro i hi t z ht hmem
    have e1 : m - i = (m - 1 - i) + 1 := by omega
    simp only [optStop, mem_ofPred_eq, hlog] at hmem
    simp only [toGo_eq ht, e1, Rem]
    rw [dyn_eq_max]
    exact max_le le_rfl hmem
  · intro i hi t z ht hmem
    have e1 : m - i = (m - 1 - i) + 1 := by omega
    have e2 : m - (i + 1) = m - 1 - i := by omega
    have hn := h.hnx i t (Real.exp (σ * z)) ht
    simp only [optStop, mem_ofPred_eq, hlog, not_le] at hmem
    simp only [toGo_eq ht, toGo_eq hn.2, e1, e2]
    have h1 : Rem r σ K (m - 1 - i + 1) ((T : ℝ) - t) z = Cont r σ K (m - 1 - i) ((T : ℝ) - t) z := by
      rw [Rem, dyn_eq_max, max_eq_right hmem.le]
    rw [h1]
    have ht' : (0 : ℝ) ≤ (T : ℝ) - t := sub_nonneg.2 ht
    by_cases h2 : i + 1 < m
    · obtain ⟨j, hj⟩ : ∃ j, m - 1 - i = j + 1 := ⟨m - 2 - i, by omega⟩
      have hj' : m - 2 - i = j := by omega
      have hq := bestFrac_mem (r := r) (σ := σ) hK.le j ((T : ℝ) - t, z)
      have e : ((optNext r σ K T m i (t, Real.exp (σ * z)) : ℝ≥0) : ℝ) =
          t + bestFrac r σ K j ((T : ℝ) - t, z) * ((T : ℝ) - t) := by
        unfold optNext
        rw [ite_eq_left h2]
        simp only [hlog, hj']
        push_cast
        rw [Real.coe_toNNReal _ (mul_nonneg hq.1 ht')]
      rw [e, hj, cont_eq_bestFrac hK.le]
      refine le_of_eq ?_
      unfold contFun Rem
      simp only
      congr 2 <;> ring
    · have h3 : m - 1 - i = 0 := by omega
      have e : optNext r σ K T m i (t, Real.exp (σ * z)) = T := by
        unfold optNext
        rw [ite_eq_right h2]; exact max_eq_right ht
      rw [e, h3]
      exact le_rfl
  · intro z
    simp only [Nat.sub_self]
    exact le_rfl

/-- A Markov policy attains `Cont`. -/
theorem exists_optimal (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s) (T : ℝ≥0)
    (m : ℕ) : ∃ (τ : Fin (m + 1) → Ω → ℝ≥0) (θ : Ω → ℝ≥0),
      Adaptive P B T (m + 1) τ ∧ IsExercise P B τ θ ∧ IsMarkovPolicy B r σ s τ θ ∧
      (∀ ω, θ ω ≤ T) ∧ gain P B r σ K s θ = Cont r σ K m T (Real.log s / σ) := by
  have h := opt_data (r := r) (σ := σ) (T := T) hK.le (Real.log s / σ) m
  have h1 := policy_adaptive (r := r) (σ := σ) (s := s) hB h (opt_last hK.le _ m)
  have h2 := policy_exercise (r := r) (σ := σ) (s := s) (m := m) hB h
  exact ⟨_, _, h1, h2, policy_markov h, polTime_le h m,
    le_antisymm (adaptive_le_cont hB hσ hK hs h1 h2) (opt_policy_ge hB hσ hK hs m)⟩

/-- The best value over adaptive schedules with `m + 1` dates. -/
theorem bestValue_adaptive (hB : IsBrownianReal B P) (hσ : 0 < σ) (hK : 0 < K) (hs : 0 < s)
    (m : ℕ) : bestValue P B r σ K s (Adaptive P B T (m + 1)) =
      Cont r σ K m T (Real.log s / σ) := by
  obtain ⟨τ, θ, h1, h2, -, -, h3⟩ := exists_optimal (r := r) hB hσ hK hs T m
  have h4 : ∀ v ∈ {v : ℝ | ∃ (τ : Fin (m + 1) → Ω → ℝ≥0) (θ : Ω → ℝ≥0),
      Adaptive P B T (m + 1) τ ∧ IsExercise P B τ θ ∧ v = gain P B r σ K s θ},
      v ≤ Cont r σ K m T (Real.log s / σ) := by
    rintro _ ⟨τ, θ, hτ, hθ, rfl⟩; exact adaptive_le_cont hB hσ hK hs hτ hθ
  exact le_antisymm (csSup_le ⟨_, τ, θ, h1, h2, rfl⟩ h4)
    (h3 ▸ le_csSup ⟨_, h4⟩ ⟨τ, θ, h1, h2, rfl⟩)

end BlackScholesAmericanPutSharpCalendar
