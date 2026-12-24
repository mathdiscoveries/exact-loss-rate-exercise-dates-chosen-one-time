/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Translate
public import BlackScholesAmericanPutSharpCalendar.PresetLower

/-!
# The least loss with dates fixed in advance

Let `σ, K > 0` and let the starting price be positive. For `r ≥ 0` equal gaps lose at most `r K T / k`. For
`r, T > 0` and a starting price above the boundary, every preset schedule loses at least `c / k`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {r σ K s : ℝ} {T : ℝ≥0}

lemma abs_Pre_le (hr : 0 ≤ r) (hK : 0 ≤ K) (l : List ℝ) (hl : ∀ h ∈ l, 0 ≤ h) (x : ℝ) :
    |Pre r σ K l x| ≤ K := by
  rw [abs_of_nonneg (Pre_nonneg l x)]; exact Pre_le_strike hr hK l hl x

lemma continuous_Pre (hr : 0 ≤ r) (hK : 0 ≤ K) (l : List ℝ) (hl : ∀ h ∈ l, 0 ≤ h) :
    Continuous (Pre r σ K l) := by
  induction l with
  | nil => exact continuous_pay
  | cons h l ih =>
    have hl' : ∀ g ∈ l, 0 ≤ g := fun g hg => hl g (by simp [hg])
    have h1 : Continuous fun x => evo (drift r σ) r h (Pre r σ K l) x :=
      continuous_evo (F := fun _ : ℝ => Pre r σ K l) ((ih hl').comp continuous_snd)
        continuous_const continuous_id (continuous_const (y := K))
        fun _ y => abs_Pre_le hr hK l hl' y
    exact continuous_pay.max h1

/-- **Upper bound.** Equal gaps lose at most `r K T / k`. -/
theorem presetLoss_le_div (hB : IsBrownianReal B P) (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) : presetLoss P B r σ K T k s ≤ r * K * T / k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, δ = T / ((m : ℝ≥0) + 1) := ⟨_, rfl⟩
  have hδT : ((m : ℝ≥0) + 1) * δ = T := by rw [hδ]; field_simp
  obtain ⟨nx, hnx⟩ : ∃ nx : ℕ → ℝ≥0 × ℝ → ℝ≥0, nx = fun _ p => max p.1 (min (p.1 + δ) T) :=
    ⟨_, rfl⟩
  obtain ⟨Sx, hSx⟩ : ∃ Sx : ℕ → Set (ℝ≥0 × ℝ), Sx = fun i =>
    {p | evo (drift r σ) r δ (Pre r σ K (List.replicate (m - 1 - i) (δ : ℝ))) (Real.log p.2 / σ) ≤
      pay σ K (Real.log p.2 / σ)} := ⟨_, rfl⟩
  have hrep : ∀ n, ∀ h ∈ List.replicate n (δ : ℝ), 0 ≤ h := fun n h hh => by
    rw [List.eq_of_mem_replicate hh]; exact δ.coe_nonneg
  have h : PolicyData T δ nx Sx := by
    refine ⟨?_, fun i => ?_, fun i t x ht => ?_, fun i => ?_⟩
    · rw [hδ]; exact div_le_self zero_le (by simp)
    · rw [hnx]; fun_prop
    · rw [hnx]; exact ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
    · rw [hSx]
      have h1 : Measurable fun p : ℝ≥0 × ℝ => Real.log p.2 / σ := by fun_prop
      exact measurableSet_le (((adm_Pre hK.le _).evo (δ : ℝ)).meas.comp h1)
        (continuous_pay.measurable.comp h1)
  have hstepδ : ∀ i < m, max (((i : ℝ≥0) + 1) * δ) (min (((i : ℝ≥0) + 1) * δ + δ) T) =
      ((i + 1 : ℕ) + 1 : ℝ≥0) * δ := by
    intro i hi
    have h1 : ((i + 1 : ℕ) + 1 : ℝ≥0) * δ ≤ T := by
      rw [← hδT]; gcongr; omega
    have h2 : ((i : ℝ≥0) + 1) * δ + δ = ((i + 1 : ℕ) + 1 : ℝ≥0) * δ := by push_cast; ring
    rw [h2, min_eq_left h1, max_eq_right]
    rw [← h2]; exact le_self_add
  have hD : ∀ i ≤ m, ∀ ω, polDate B r σ s δ nx i ω = ((i : ℝ≥0) + 1) * δ := by
    intro i
    induction i with
    | zero => intro _ ω; simp [polDate]
    | succ i ih =>
      intro hi ω
      rw [polDate, ih (by omega) ω, hnx]
      exact hstepδ i (by omega)
  have hlast : ∀ ω, polDate B r σ s δ nx m ω = T := fun ω => by rw [hD m le_rfl ω, hδT]
  have hpre : Preset P B T (m + 1) (fun i ω => polDate B r σ s δ nx i.val ω) :=
    ⟨policy_adaptive hB h hlast, fun i => ⟨_, hD i.val (by omega)⟩⟩
  have hge := policy_ge_of_reach (P := P) (B := B) (r := r) (σ := σ) (s := s) (m := m) hB hσ hs hK.le
    h hlast (R := fun i t => i ≤ m → t = ((i : ℝ≥0) + 1) * δ) (fun i ω hi => hD i hi ω)
    (W := fun i _ => Pre r σ K (List.replicate (m - i) (δ : ℝ))) (D := K)
    (v₀ := evo (drift r σ) r δ (Pre r σ K (List.replicate m (δ : ℝ))) (Real.log s / σ))
    (fun i => (continuous_Pre hr hK.le _ (hrep _)).comp continuous_snd)
    (fun i _ y => abs_Pre_le hr hK.le _ (hrep _) y) (by simp) ?_ ?_ ?_
  · have h1 := val_le_evo_Pre_replicate (r := r) (σ := σ) (K := K) hr hσ hK.le δ.coe_nonneg m
      (Real.log s / σ)
    have h2 : ((m + 1 : ℕ) : ℝ) * (δ : ℝ) = T := by
      rw [← hδT]; push_cast; ring
    rw [h2] at h1
    have h3 := gain_le_bestPreset (r := r) (K := K) hB hσ hK hs hk hpre
      (policy_exercise (Sx := Sx) hB h)
    unfold presetLoss
    rw [american_eq_val hB hr hσ hK hs]
    have h4 : r * K * T / ((m + 1 : ℕ) : ℝ) = K * r * δ := by
      rw [← h2]; push_cast; field_simp
    rw [h4]; linarith
  · intro i hi t z _ _ hmem
    have e1 : m - i = (m - 1 - i) + 1 := by omega
    rw [hSx] at hmem
    simp only [mem_ofPred_eq, Real.log_exp] at hmem
    rw [show σ * z / σ = z by field_simp] at hmem
    simp only [e1, List.replicate_succ]
    exact max_le le_rfl hmem
  · intro i hi t z _ hR hmem
    have e1 : m - i = (m - 1 - i) + 1 := by omega
    have e2 : m - (i + 1) = m - 1 - i := by omega
    rw [hSx] at hmem
    simp only [mem_ofPred_eq, Real.log_exp, not_le] at hmem
    rw [show σ * z / σ = z by field_simp] at hmem
    have e3 : ((nx i (t, Real.exp (σ * z)) : ℝ≥0) : ℝ) - t = δ := by
      rw [hR hi.le, hnx]
      simp only
      rw [hstepδ i hi]; push_cast; ring
    rw [e3, e1, e2, List.replicate_succ]
    exact max_le hmem.le le_rfl
  · intro z; simp only [Nat.sub_self]; exact le_rfl

/-- The gaps after the date with index `i`, for `n` more dates. -/
def gapList (e : ℕ → ℝ) : ℕ → ℕ → List ℝ
  | 0, _ => []
  | n + 1, i => (e (i + 1) - e i) :: gapList e n (i + 1)

lemma gapList_length (e : ℕ → ℝ) (n i : ℕ) : (gapList e n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [gapList, ih]

lemma gapList_sum (e : ℕ → ℝ) (n i : ℕ) : (gapList e n i).sum = e (i + n) - e i := by
  induction n generalizing i with
  | zero => simp [gapList]
  | succ n ih =>
    rw [gapList, List.sum_cons, ih, show i + 1 + n = i + (n + 1) by omega]; ring

lemma gapList_nonneg {e : ℕ → ℝ} (he : Monotone e) (n i : ℕ) : ∀ h ∈ gapList e n i, 0 ≤ h := by
  induction n generalizing i with
  | zero => intro h hh; simp [gapList] at hh
  | succ n ih =>
    intro h hh
    rw [gapList, List.mem_cons] at hh
    rcases hh with rfl | hh
    · exact sub_nonneg.2 (he (Nat.le_succ i))
    · exact ih _ h hh

/-- **Lower bound.** The constant depends only on the contract and the starting price. -/
theorem exists_presetLoss_ge (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T) (hs : 0 < s)
    (hx : bd r σ K T < Real.log s / σ) : ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
        ∀ k : ℕ, 1 ≤ k → c / k ≤ presetLoss P B r σ K T k s := by
  obtain ⟨c, hc, h⟩ := exists_preset_lower hr hσ hK (NNReal.coe_pos.2 hT) hx
  refine ⟨c, hc, fun Ω _ P B hB k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have key : bestValue P B r σ K s (Preset P B T (m + 1)) ≤
      val r σ K T (Real.log s / σ) - c / ((m + 1 : ℕ) : ℝ) := by
    refine csSup_le ⟨_, _, fun _ => T, preset_two T le_rfl fun _ => rfl,
      ⟨isStop_const P B T, ae_of_all _ fun _ => ⟨0, by simp⟩⟩, rfl⟩ ?_
    rintro _ ⟨τ, θ, hτ, hθ, rfl⟩
    choose d hd using hτ.2
    have hP := brownian_prob hB
    have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    obtain ⟨ω₀⟩ := hne
    obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun i => (d ⟨min i m, by omega⟩ : ℝ) := ⟨_, rfl⟩
    have hem : Monotone e := fun i j hij => by
      rw [he]
      have := hτ.1.mono ⟨min i m, by omega⟩ ⟨min j m, by omega⟩
        (Fin.mk_le_mk.2 (min_le_min_right m hij)) ω₀
      rw [hd, hd] at this
      exact NNReal.coe_le_coe.2 this
    have hei : ∀ i : Fin (m + 1), e i.val = d i := fun i => by
      rw [he]
      have : (⟨min i.val m, by omega⟩ : Fin (m + 1)) = i := Fin.ext (min_eq_left (by omega))
      simp only [this]
    have heT : e m = T := by
      have h1 := hτ.1.last ⟨m, by omega⟩ rfl ω₀
      rw [hd] at h1
      rw [← h1]; exact hei ⟨m, by omega⟩
    have h1 := schedule_le (P := P) (B := B) (r := r) (σ := σ) (s := s) hB hσ hs hK.le hk hτ.1 hθ
      (W := fun i _ => Pre r σ K (gapList e (m - i) i)) (D := K)
      (v₀ := evo (drift r σ) r (e 0) (Pre r σ K (gapList e m 0)) (Real.log s / σ))
      (fun i => (continuous_Pre hr.le hK.le _ (gapList_nonneg hem _ _)).comp continuous_snd)
      (fun i _ y => abs_Pre_le hr.le hK.le _ (gapList_nonneg hem _ _) y)
      (fun i hi ω => by
        have h2 : (τ i ω : ℝ) = e 0 := by rw [hd, ← hei i, hi]
        rw [h2]; exact le_rfl)
      (fun i _ z _ => pay_le_Pre _ z)
      (fun i j hij ω z => by
        have h2 : (τ j ω : ℝ) - τ i ω = e (i.val + 1) - e i.val := by
          rw [hd, hd, ← hei i, ← hei j, hij]
        have h3 : m - i.val = (m - j.val) + 1 := by omega
        rw [h2]
        simp only [h3, gapList, ← hij]
        exact le_max_right _ _)
    have he0 : 0 ≤ e 0 := by rw [he]; exact NNReal.coe_nonneg _
    have h2 := h (e 0 :: gapList e m 0) (by simp)
      (fun g hg => by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact he0
        · exact gapList_nonneg hem _ _ g hg)
      (by rw [List.sum_cons, gapList_sum, zero_add, heT]; ring)
    have h3 : evo (drift r σ) r (e 0) (Pre r σ K (gapList e m 0)) (Real.log s / σ) ≤
        Pre r σ K (e 0 :: gapList e m 0) (Real.log s / σ) := le_max_right _ _
    rw [List.length_cons, gapList_length] at h2
    linarith
  unfold presetLoss
  rw [american_eq_val hB hr.le hσ hK hs]
  linarith

end BlackScholesAmericanPutSharpCalendar
