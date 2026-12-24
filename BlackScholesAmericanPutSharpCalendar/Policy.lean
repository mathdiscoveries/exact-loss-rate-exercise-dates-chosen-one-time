/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Compare

/-!
# Policies built from Borel functions of the current state

A first date `c ≤ T`, Borel functions `nx i` for the next date and Borel sets `Sx i` for exercise define a
schedule and an exercise time. Here `t ≤ nx i (t, x) ≤ T` for all `t ≤ T`. Let `B` be a Brownian motion. If
the last date is `T` on every path, then the schedule is adaptive, the exercise time belongs to it, and
both form a Markov policy. `policy_ge` bounds its value from below by comparison functions.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u}

/-- The dates of the policy, indexed from `0`. -/
def polDate (B : ℝ≥0 → Ω → ℝ) (r σ s : ℝ) (c : ℝ≥0) (nx : ℕ → ℝ≥0 × ℝ → ℝ≥0) : ℕ → Ω → ℝ≥0
  | 0, _ => c
  | i + 1, ω => nx i (polDate B r σ s c nx i ω, stock B r σ s (polDate B r σ s c nx i ω) ω)

/-- The date and the price at the `i`-th date. -/
def polState (B : ℝ≥0 → Ω → ℝ) (r σ s : ℝ) (c : ℝ≥0) (nx : ℕ → ℝ≥0 × ℝ → ℝ≥0) (i : ℕ) (ω : Ω) :
    ℝ≥0 × ℝ :=
  (polDate B r σ s c nx i ω, stock B r σ s (polDate B r σ s c nx i ω) ω)

/-- The first index in the exercise region, or `m` if there is none before `m`. -/
def polIndex (B : ℝ≥0 → Ω → ℝ) (r σ s : ℝ) (c : ℝ≥0) (nx : ℕ → ℝ≥0 × ℝ → ℝ≥0)
    (Sx : ℕ → Set (ℝ≥0 × ℝ)) (m : ℕ) (ω : Ω) : ℕ :=
  sInf {i | polState B r σ s c nx i ω ∈ Sx i ∨ i = m}

/-- The exercise time of the policy. -/
def polTime (B : ℝ≥0 → Ω → ℝ) (r σ s : ℝ) (c : ℝ≥0) (nx : ℕ → ℝ≥0 × ℝ → ℝ≥0)
    (Sx : ℕ → Set (ℝ≥0 × ℝ)) (m : ℕ) (ω : Ω) : ℝ≥0 :=
  polDate B r σ s c nx (polIndex B r σ s c nx Sx m ω) ω

/-- No exercise at the dates with index below `i`. -/
def waiting (B : ℝ≥0 → Ω → ℝ) (r σ s : ℝ) (c : ℝ≥0) (nx : ℕ → ℝ≥0 × ℝ → ℝ≥0)
    (Sx : ℕ → Set (ℝ≥0 × ℝ)) (i : ℕ) : Set Ω :=
  {ω | ∀ j < i, polState B r σ s c nx j ω ∉ Sx j}

variable {B : ℝ≥0 → Ω → ℝ} {r σ s : ℝ} {c : ℝ≥0} {nx : ℕ → ℝ≥0 × ℝ → ℝ≥0}
  {Sx : ℕ → Set (ℝ≥0 × ℝ)} {T : ℝ≥0} {m : ℕ}

lemma polDate_le (hc : c ≤ T) (hnx : ∀ i t x, t ≤ T → t ≤ nx i (t, x) ∧ nx i (t, x) ≤ T) (i : ℕ)
    (ω : Ω) : polDate B r σ s c nx i ω ≤ T := by
  induction i with
  | zero => exact hc
  | succ i ih => exact (hnx i _ _ ih).2

lemma polDate_step (hc : c ≤ T) (hnx : ∀ i t x, t ≤ T → t ≤ nx i (t, x) ∧ nx i (t, x) ≤ T) (i : ℕ)
    (ω : Ω) : polDate B r σ s c nx i ω ≤ polDate B r σ s c nx (i + 1) ω :=
  (hnx i _ _ (polDate_le hc hnx i ω)).1

lemma polIndex_spec (m : ℕ) (ω : Ω) :
    polIndex B r σ s c nx Sx m ω ≤ m ∧
    (polState B r σ s c nx (polIndex B r σ s c nx Sx m ω) ω ∈ Sx (polIndex B r σ s c nx Sx m ω) ∨
      polIndex B r σ s c nx Sx m ω = m) ∧
    ∀ j < polIndex B r σ s c nx Sx m ω, polState B r σ s c nx j ω ∉ Sx j :=
  ⟨Nat.sInf_le (Or.inr rfl),
    Nat.sInf_mem (s := {i | polState B r σ s c nx i ω ∈ Sx i ∨ i = m}) ⟨m, Or.inr rfl⟩,
    fun _ hj h => Nat.notMem_of_lt_sInf hj (Or.inl h)⟩

lemma polIndex_eq_iff {i : ℕ} (hi : i ≤ m) (ω : Ω) : polIndex B r σ s c nx Sx m ω = i ↔
    ω ∈ waiting B r σ s c nx Sx i ∧ (polState B r σ s c nx i ω ∈ Sx i ∨ i = m) := by
  obtain ⟨h1, h2, h3⟩ := polIndex_spec (B := B) (r := r) (σ := σ) (s := s) (c := c) (nx := nx)
    (Sx := Sx) m ω
  constructor
  · rintro rfl; exact ⟨h3, h2⟩
  · rintro ⟨h4, h5⟩
    refine le_antisymm (Nat.sInf_le h5) (not_lt.1 fun hlt => ?_)
    rcases h2 with h2 | h2
    · exact h4 _ hlt h2
    · omega

lemma waiting_succ (i : ℕ) : waiting B r σ s c nx Sx (i + 1) =
    waiting B r σ s c nx Sx i ∩ {ω | polState B r σ s c nx i ω ∈ Sx i}ᶜ := by
  ext ω
  simp only [waiting, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | h
    · exact h2
    · exact h1 j h

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- The conditions on the ingredients of a policy with `m + 1` dates. -/
structure PolicyData (T c : ℝ≥0) (nx : ℕ → ℝ≥0 × ℝ → ℝ≥0) (Sx : ℕ → Set (ℝ≥0 × ℝ)) : Prop where
  hc : c ≤ T
  hnm : ∀ i, Measurable (nx i)
  hnx : ∀ i t x, t ≤ T → t ≤ nx i (t, x) ∧ nx i (t, x) ≤ T
  hSx : ∀ i, MeasurableSet (Sx i)

lemma measurable_toPrice (r σ s : ℝ) : Measurable fun p : ℝ≥0 × ℝ =>
    (p.1, s * Real.exp ((r - σ ^ 2 / 2) * (p.1 : ℝ) + σ * p.2)) := by fun_prop

lemma polDate_stop_known (hB : IsBrownianReal B P) (h : PolicyData T c nx Sx) (i : ℕ) :
    IsStop P B (polDate B r σ s c nx i) ∧
      KnownAt P B (polDate B r σ s c nx i) (polDate B r σ s c nx (i + 1)) := by
  have key : ∀ i, IsStop P B (polDate B r σ s c nx i) →
      KnownAt P B (polDate B r σ s c nx i) (polDate B r σ s c nx (i + 1)) := fun i hi =>
    knownAt_of_state hB.cont hi ((h.hnm i).comp (measurable_toPrice r σ s)) fun _ => rfl
  have h1 : IsStop P B (polDate B r σ s c nx i) := by
    induction i with
    | zero => exact isStop_const P B c
    | succ i ih => exact (key i ih).isStop (polDate_step h.hc h.hnx i)
  exact ⟨h1, key i h1⟩

lemma past_polState (hB : IsBrownianReal B P) (h : PolicyData T c nx Sx) (i : ℕ) :
    Past P B (polDate B r σ s c nx i) {ω | polState B r σ s c nx i ω ∈ Sx i} :=
  past_state hB.cont (polDate_stop_known hB h i).1 (measurable_toPrice r σ s (h.hSx i))

lemma past_waiting (hB : IsBrownianReal B P) (h : PolicyData T c nx Sx) (i : ℕ) :
    Past P B (polDate B r σ s c nx i) (waiting B r σ s c nx Sx i) ∧
      Past P B (polDate B r σ s c nx i) (waiting B r σ s c nx Sx (i + 1)) := by
  have hstep : ∀ i, Past P B (polDate B r σ s c nx i) (waiting B r σ s c nx Sx i) →
      Past P B (polDate B r σ s c nx i) (waiting B r σ s c nx Sx (i + 1)) := fun i hi => by
    have hs := (polDate_stop_known (r := r) (σ := σ) (s := s) hB h i).1
    rw [waiting_succ]
    exact hi.inter hs ((past_polState hB h i).compl hs)
  have h1 : Past P B (polDate B r σ s c nx i) (waiting B r σ s c nx Sx i) := by
    induction i with
    | zero =>
      have : waiting B r σ s c nx Sx 0 = univ := by ext; simp [waiting]
      rw [this]; exact past_univ (polDate_stop_known hB h 0).1
    | succ i ih =>
      exact (hstep i ih).mono (polDate_stop_known hB h (i + 1)).1 (polDate_step h.hc h.hnx i)
  exact ⟨h1, hstep i h1⟩

lemma isStop_polTime (hB : IsBrownianReal B P) (h : PolicyData T c nx Sx) (m : ℕ) :
    IsStop P B (polTime B r σ s c nx Sx m) := by
  intro t
  rw [inFiltration_iff]
  have e : {ω | polTime B r σ s c nx Sx m ω ≤ t} = ⋃ i ∈ Iic m,
      (waiting B r σ s c nx Sx i ∩ {ω | polState B r σ s c nx i ω ∈ Sx i ∨ i = m}) ∩
        {ω | polDate B r σ s c nx i ω ≤ t} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_Iic, exists_prop]
    constructor
    · intro h1
      have hm := (polIndex_spec (B := B) (r := r) (σ := σ) (s := s) (c := c) (nx := nx)
        (Sx := Sx) m ω).1
      exact ⟨_, hm, (polIndex_eq_iff hm ω).1 rfl, h1⟩
    · rintro ⟨i, hi, h1, h2⟩
      have h3 := (polIndex_eq_iff hi ω).2 h1
      unfold polTime; rw [h3]; exact h2
  rw [e]
  refine MeasurableSet.biUnion (to_countable _) fun i _ => ?_
  have hs := (polDate_stop_known (r := r) (σ := σ) (s := s) hB h i).1
  refine ((past_waiting hB h i).1.inter hs ?_) t
  by_cases him : i = m
  · have : {ω | polState B r σ s c nx i ω ∈ Sx i ∨ i = m} = univ := by ext; simp [him]
    rw [this]; exact past_univ hs
  · simp only [him, or_false]; exact past_polState hB h i

omit [MeasurableSpace Ω] in
lemma polTime_le (h : PolicyData T c nx Sx) (m : ℕ) (ω : Ω) : polTime B r σ s c nx Sx m ω ≤ T :=
  polDate_le h.hc h.hnx _ ω

/-- The schedule is adaptive. -/
theorem policy_adaptive (hB : IsBrownianReal B P) (h : PolicyData T c nx Sx)
    (hlast : ∀ ω, polDate B r σ s c nx m ω = T) :
    Adaptive P B T (m + 1) (fun i ω => polDate B r σ s c nx i.val ω) where
  stop i := (polDate_stop_known hB h i).1
  mono i j hij ω := monotone_nat_of_le_succ (f := fun n => polDate B r σ s c nx n ω)
    (fun n => polDate_step h.hc h.hnx n ω) hij
  first i hi := ⟨c, fun ω => by simp only [hi]; rfl⟩
  next i j hij := by simp only [hij]; exact (polDate_stop_known hB h i).2
  last i hi ω := by
    have : i.val = m := by omega
    rw [this]; exact hlast ω

theorem policy_exercise (hB : IsBrownianReal B P) (h : PolicyData T c nx Sx) :
    IsExercise P B (fun (i : Fin (m + 1)) ω => polDate B r σ s c nx i.val ω)
      (polTime B r σ s c nx Sx m) :=
  ⟨isStop_polTime hB h m, ae_of_all _ fun ω =>
    ⟨⟨_, Nat.lt_succ_of_le (polIndex_spec (Sx := Sx) m ω).1⟩, rfl⟩⟩

omit [MeasurableSpace Ω] in
theorem policy_markov (h : PolicyData T c nx Sx) :
    IsMarkovPolicy B r σ s (fun (i : Fin (m + 1)) ω => polDate B r σ s c nx i.val ω)
      (polTime B r σ s c nx Sx m) := by
  refine ⟨fun i => nx i, fun i => Sx i, fun i => h.hnm i, fun i => h.hSx i, ?_, fun ω => ?_⟩
  · intro i j hij ω
    simp only [hij]; rfl
  · obtain ⟨h1, h2, h3⟩ := polIndex_spec (B := B) (r := r) (σ := σ) (s := s) (c := c) (nx := nx)
      (Sx := Sx) m ω
    refine ⟨⟨_, Nat.lt_succ_of_le h1⟩, rfl, fun j hj => h3 j hj, h2.imp id fun h4 => ?_⟩
    simp only [h4]

/-- **Lower bound for the value of a policy.** The conditions are only needed at times `t` that the
`i`-th date can take, as recorded by `R i t`. -/
theorem policy_ge_of_reach (hB : IsBrownianReal B P) (hσ : 0 < σ) (hs : 0 < s) {K : ℝ} (hK : 0 ≤ K)
    (h : PolicyData T c nx Sx) (hlast : ∀ ω, polDate B r σ s c nx m ω = T)
    {R : ℕ → ℝ≥0 → Prop} (hR : ∀ i ω, R i (polDate B r σ s c nx i ω))
    {W : ℕ → ℝ → ℝ → ℝ} (hW : ∀ i, Continuous (Function.uncurry (W i))) {D v₀ : ℝ}
    (hD : ∀ i t y, |W i t y| ≤ D)
    (h0 : v₀ ≤ evo (drift r σ) r c (W 0 c) (Real.log s / σ))
    (hin : ∀ i < m, ∀ (t : ℝ≥0) (z : ℝ), t ≤ T → R i t → (t, Real.exp (σ * z)) ∈ Sx i →
      W i t z ≤ pay σ K z)
    (hout : ∀ i < m, ∀ (t : ℝ≥0) (z : ℝ), t ≤ T → R i t → (t, Real.exp (σ * z)) ∉ Sx i →
      W i t z ≤ evo (drift r σ) r ((nx i (t, Real.exp (σ * z)) : ℝ) - t)
        (W (i + 1) (nx i (t, Real.exp (σ * z)))) z)
    (hend : ∀ z, W m T z ≤ pay σ K z) :
    v₀ ≤ gain P B r σ K s (polTime B r σ s c nx Sx m) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = Real.log s / σ := ⟨_, rfl⟩
  have hle := polDate_le (B := B) (r := r) (σ := σ) (s := s) h.hc h.hnx
  have hst : ∀ i ω, polState B r σ s c nx i ω = (polDate B r σ s c nx i ω,
      Real.exp (σ * logZ B x₀ (drift r σ) (polDate B r σ s c nx i ω) ω)) := fun i ω => by
    rw [hx₀, ← stock_eq hσ hs]; rfl
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 0 0)
  have hψ : Continuous (Function.uncurry fun (_ : ℝ) y => pay σ K y) :=
    continuous_pay.comp continuous_snd
  have h1 := compare_ge (P := P) (B := B) hB x₀ (drift r σ) r (T := T) (n := m + 1)
    (τ := fun i => match i with
      | 0 => fun _ => 0
      | i + 1 => polDate B r σ s c nx i)
    (A := fun i => match i with
      | 0 => univ
      | i + 1 => waiting B r σ s c nx Sx i)
    (θ := polTime B r σ s c nx Sx m) (ψ := fun _ => pay σ K) (C := K)
    (V := fun i => match i with
      | 0 => fun _ _ => v₀
      | i + 1 => W i) (D := max |v₀| D)
    (isStop_const P B 0)
    (fun i _ => by
      rcases i with _ | i
      · exact knownAt_const P B 0 c
      · exact (polDate_stop_known hB h i).2)
    (fun i _ ω => by
      rcases i with _ | i
      · exact zero_le
      · exact polDate_step h.hc h.hnx i ω)
    (fun i _ ω => by
      rcases i with _ | i
      · exact zero_le
      · exact hle i ω) rfl
    (fun i _ => by
      rcases i with _ | i
      · have : waiting B r σ s c nx Sx 0 = univ := by ext; simp [waiting]
        simp only [this]; exact past_univ (isStop_const P B 0)
      · exact (past_waiting hB h i).2)
    (fun i _ => by
      rcases i with _ | i
      · exact subset_univ _
      · exact fun ω hω j hj => hω j (by omega))
    (isStop_polTime hB h m) (ae_of_all _ (polTime_le h m))
    (fun i hi => ae_of_all _ fun ω h2 h3 => by
      rcases i with _ | i
      · exact absurd (fun j hj => absurd hj (Nat.not_lt_zero j)) h3
      · have h4 := waiting_succ (B := B) (r := r) (σ := σ) (s := s) (c := c) (nx := nx)
          (Sx := Sx) i
        simp only at h2 h3
        rw [h4] at h3
        have h5 : polState B r σ s c nx i ω ∈ Sx i := by
          by_contra h6; exact h3 ⟨h2, h6⟩
        have h6 := (polIndex_eq_iff (Sx := Sx) (show i ≤ m by omega) ω).2 ⟨h2, Or.inl h5⟩
        unfold polTime; rw [h6])
    (ae_of_all _ fun ω h2 => by
      have h6 := (polIndex_eq_iff (Sx := Sx) (le_refl m) ω).2 ⟨h2, Or.inr rfl⟩
      unfold polTime; rw [h6])
    hψ (fun _ y => by rw [abs_of_nonneg (pay_nonneg y)]; exact pay_le hK y)
    (fun i => by
      rcases i with _ | i
      · exact continuous_const
      · exact hW i)
    (fun i t y => by
      rcases i with _ | i
      · exact le_max_left _ _
      · exact (hD i t y).trans (le_max_right _ _))
    (fun i hi => ae_of_all _ fun ω h2 h3 => by
      rcases i with _ | i
      · exact absurd (fun j hj => absurd hj (Nat.not_lt_zero j)) h3
      · have h4 := waiting_succ (B := B) (r := r) (σ := σ) (s := s) (c := c) (nx := nx)
          (Sx := Sx) i
        simp only at h2 h3
        rw [h4] at h3
        have h5 : polState B r σ s c nx i ω ∈ Sx i := by
          by_contra h6; exact h3 ⟨h2, h6⟩
        rw [hst] at h5
        exact hin i (by omega) _ _ (hle i ω) (hR i ω) h5)
    (fun i hi => by
      rcases i with _ | i
      · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω _
        simp only [logZ, hω]
        rw [← hx₀] at h0
        simpa [polDate] using h0
      · refine ae_of_all _ fun ω h2 => ?_
        have h5 : polState B r σ s c nx i ω ∉ Sx i := h2 i (Nat.lt_succ_self i)
        rw [hst] at h5
        have h6 := hout i (by omega) _ _ (hle i ω) (hR i ω) h5
        rw [← hst] at h6
        exact h6)
    (ae_of_all _ fun ω _ => by
      simp only [hlast ω]; exact hend _)
  rw [gain_eq hσ hs, ← hx₀]
  refine le_trans (le_of_eq ?_) h1
  exact (integral_zero_state hB x₀ (drift r σ) r fun _ _ => v₀).symm

/-- **Lower bound for the value of a policy.** -/
theorem policy_ge (hB : IsBrownianReal B P) (hσ : 0 < σ) (hs : 0 < s) {K : ℝ} (hK : 0 ≤ K)
    (h : PolicyData T c nx Sx) (hlast : ∀ ω, polDate B r σ s c nx m ω = T)
    {W : ℕ → ℝ → ℝ → ℝ} (hW : ∀ i, Continuous (Function.uncurry (W i))) {D v₀ : ℝ}
    (hD : ∀ i t y, |W i t y| ≤ D)
    (h0 : v₀ ≤ evo (drift r σ) r c (W 0 c) (Real.log s / σ))
    (hin : ∀ i < m, ∀ (t : ℝ≥0) (z : ℝ), t ≤ T → (t, Real.exp (σ * z)) ∈ Sx i →
      W i t z ≤ pay σ K z)
    (hout : ∀ i < m, ∀ (t : ℝ≥0) (z : ℝ), t ≤ T → (t, Real.exp (σ * z)) ∉ Sx i →
      W i t z ≤ evo (drift r σ) r ((nx i (t, Real.exp (σ * z)) : ℝ) - t)
        (W (i + 1) (nx i (t, Real.exp (σ * z)))) z)
    (hend : ∀ z, W m T z ≤ pay σ K z) :
    v₀ ≤ gain P B r σ K s (polTime B r σ s c nx Sx m) :=
  policy_ge_of_reach (R := fun _ _ => True) hB hσ hs hK h hlast (fun _ _ => trivial) hW hD h0
    (fun i hi t z ht _ => hin i hi t z ht) (fun i hi t z ht _ => hout i hi t z ht) hend

/-- **Upper bound for every schedule.** -/
theorem schedule_le (hB : IsBrownianReal B P) (hσ : 0 < σ) (hs : 0 < s) {K : ℝ} (hK : 0 ≤ K)
    {k : ℕ} (hk : 1 ≤ k) {τ : Fin k → Ω → ℝ≥0} {θ : Ω → ℝ≥0} (hτ : Adaptive P B T k τ)
    (hθ : IsExercise P B τ θ)
    {W : ℕ → ℝ → ℝ → ℝ} (hW : ∀ i, Continuous (Function.uncurry (W i))) {D v₀ : ℝ}
    (hD : ∀ i t y, |W i t y| ≤ D)
    (h0 : ∀ i : Fin k, i.val = 0 → ∀ ω,
      evo (drift r σ) r (τ i ω) (W 0 (τ i ω)) (Real.log s / σ) ≤ v₀)
    (hpay : ∀ i (t : ℝ≥0) z, t ≤ T → pay σ K z ≤ W i t z)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → ∀ ω z,
      evo (drift r σ) r ((τ j ω : ℝ) - τ i ω) (W j (τ j ω)) z ≤ W i (τ i ω) z) :
    gain P B r σ K s θ ≤ v₀ := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = Real.log s / σ := ⟨_, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  -- the dates indexed by the natural numbers
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Ω → ℝ≥0, d = fun i => if h : i < m + 1 then τ ⟨i, h⟩ else fun _ => T :=
    ⟨_, rfl⟩
  have hd1 : ∀ i (h : i < m + 1), d i = τ ⟨i, h⟩ := fun i h => by rw [hd]; exact dite_eq_left h
  have hdT : ∀ i, i < m + 1 → ∀ ω, d i ω ≤ T := fun i hi ω => by
    rw [hd1 i hi, ← hτ.last ⟨m, by omega⟩ rfl ω]
    exact hτ.mono _ _ (Fin.mk_le_mk.2 (by omega)) ω
  have hdmono : ∀ i j, i ≤ j → j < m + 1 → ∀ ω, d i ω ≤ d j ω := fun i j hij hj ω => by
    rw [hd1 i (by omega), hd1 j hj]; exact hτ.mono _ _ (Fin.mk_le_mk.2 hij) ω
  have hdstop : ∀ i, i < m + 1 → IsStop P B (d i) := fun i hi => by rw [hd1 i hi]; exact hτ.stop _
  have hdex : ∀ᵐ ω ∂P, ∃ i, i < m + 1 ∧ θ ω = d i ω := by
    filter_upwards [hθ.2] with ω ⟨i, hi⟩
    exact ⟨i, i.2, by rw [hd1 i i.2]; exact hi⟩
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 0 0)
  have hψ : Continuous (Function.uncurry fun (_ : ℝ) y => pay σ K y) :=
    continuous_pay.comp continuous_snd
  have hex : ∀ i < m + 1, ∀ ω, (∃ j, j < m + 1 ∧ θ ω = d j ω) → (∀ l, l < i → d l ω < θ ω) →
      θ ω ≤ d i ω → θ ω = d i ω := by
    rintro i hi ω ⟨j, hj, hj'⟩ h1 h2
    refine le_antisymm h2 ?_
    rcases lt_or_ge j i with h3 | h3
    · exact absurd (h1 j h3) (by rw [hj']; exact lt_irrefl _)
    · rw [hj']; exact hdmono i j h3 hj ω
  have h1 := compare_le (P := P) (B := B) hB x₀ (drift r σ) r (T := T) (n := m + 1)
    (τ := fun i => match i with
      | 0 => fun _ => 0
      | i + 1 => d i)
    (A := fun i => match i with
      | 0 => univ
      | i + 1 => {ω | ∀ l, l < i → d l ω < θ ω})
    (θ := θ) (ψ := fun _ => pay σ K) (C := K)
    (V := fun i => match i with
      | 0 => fun _ _ => v₀
      | i + 1 => W i) (D := max |v₀| D)
    (isStop_const P B 0)
    (fun i hi => by
      rcases i with _ | i
      · obtain ⟨c, hc⟩ := hτ.first ⟨0, by omega⟩ rfl
        have : d 0 = fun _ => c := by rw [hd1 0 (by omega)]; exact funext hc
        simp only [this]; exact knownAt_const P B 0 c
      · simp only [hd1 i (by omega), hd1 (i + 1) (by omega)]
        exact hτ.next _ _ rfl)
    (fun i hi ω => by
      rcases i with _ | i
      · exact zero_le
      · exact hdmono i (i + 1) (by omega) (by omega) ω)
    (fun i hi ω => by
      rcases i with _ | i
      · exact zero_le
      · exact hdT i (by omega) ω) rfl
    (fun i hi => by
      rcases i with _ | i
      · have : {ω | ∀ l, l < 0 → d l ω < θ ω} = univ := by ext; simp
        simp only [this]; exact past_univ (isStop_const P B 0)
      · have h2 : ∀ n, n ≤ i + 1 → Past P B (d i) {ω | ∀ l, l < n → d l ω < θ ω} := by
          intro n
          induction n with
          | zero =>
            intro _
            have : {ω | ∀ l, l < 0 → d l ω < θ ω} = univ := by ext; simp
            rw [this]; exact past_univ (hdstop i (by omega))
          | succ n ih =>
            intro hn
            have h3 := ((past_le (hdstop n (by omega)) hθ.1).compl (hdstop n (by omega))).mono
              (hdstop i (by omega)) (hdmono n i (by omega) (by omega))
            have e : {ω | ∀ l, l < n + 1 → d l ω < θ ω} =
                {ω | ∀ l, l < n → d l ω < θ ω} ∩ {ω | θ ω ≤ d n ω}ᶜ := by
              ext ω
              simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_le]
              constructor
              · exact fun h => ⟨fun l hl => h l (by omega), h n (by omega)⟩
              · rintro ⟨h4, h5⟩ l hl
                rcases (Nat.lt_succ_iff.1 hl).eq_or_lt with rfl | h6
                · exact h5
                · exact h4 l h6
            rw [e]
            exact (ih (by omega)).inter (hdstop i (by omega)) h3
        exact h2 (i + 1) le_rfl)
    (fun i _ => by
      rcases i with _ | i
      · exact subset_univ _
      · exact fun ω hω l hl => hω l (by omega))
    hθ.1 (by
      filter_upwards [hdex] with ω ⟨i, hi, hi'⟩
      rw [hi']; exact hdT i hi ω)
    (fun i hi => by
      filter_upwards [hdex] with ω hω h2 h3
      rcases i with _ | i
      · exact absurd (fun j hj => absurd hj (Nat.not_lt_zero j)) h3
      · refine hex i (by omega) ω hω h2 (not_lt.1 fun h4 => h3 fun l hl => ?_)
        rcases (Nat.lt_succ_iff.1 hl).eq_or_lt with rfl | h6
        · exact h4
        · exact h2 l h6)
    (by
      filter_upwards [hdex] with ω hω h2
      refine hex m (by omega) ω hω h2 ?_
      obtain ⟨j, hj, hj'⟩ := hω
      rw [hj']; exact hdmono j m (by omega) (by omega) ω)
    hψ (fun _ y => by rw [abs_of_nonneg (pay_nonneg y)]; exact pay_le hK y)
    (fun i => by
      rcases i with _ | i
      · exact continuous_const
      · exact hW i)
    (fun i t y => by
      rcases i with _ | i
      · exact le_max_left _ _
      · exact (hD i t y).trans (le_max_right _ _))
    (fun i hi => ae_of_all _ fun ω h2 h3 => by
      rcases i with _ | i
      · exact absurd (fun j hj => absurd hj (Nat.not_lt_zero j)) h3
      · exact hpay i _ _ (hdT i (by omega) ω))
    (fun i hi => by
      rcases i with _ | i
      · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω _
        have h2 := h0 ⟨0, by omega⟩ rfl ω
        rw [← hd1 0 (by omega), ← hx₀] at h2
        simpa [logZ, hω] using h2
      · refine ae_of_all _ fun ω _ => ?_
        have h2 := hstep ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl ω
          (logZ B x₀ (drift r σ) (d i ω) ω)
        rw [← hd1 i (by omega), ← hd1 (i + 1) (by omega)] at h2
        exact h2)
    (ae_of_all _ fun ω _ => hpay m _ _ (hdT m (by omega) ω))
  rw [gain_eq hσ hs, ← hx₀]
  refine h1.trans (le_of_eq ?_)
  exact integral_zero_state hB x₀ (drift r σ) r fun _ _ => v₀

end BlackScholesAmericanPutSharpCalendar
