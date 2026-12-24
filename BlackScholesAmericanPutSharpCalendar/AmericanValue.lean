/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.BestAdaptive
public import BlackScholesAmericanPutSharpCalendar.Value

/-!
# The American value

Here `σ, K > 0` and the starting price is positive. For `r ≥ 0` the American value is the supremum over the number of dates of the best values with
finitely many dates. For `r ≤ 0` it is the European value: waiting until the expiry is optimal.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {r σ K s : ℝ} {T : ℝ≥0}

/-- The first grid time at or after `θ`, stopped at `T`. -/
def gridTime (N : ℕ) (T : ℝ≥0) (θ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 := min (gridPt N (gridUp N (θ ω))) T

lemma isStop_gridTime {θ : Ω → ℝ≥0} (hθ : IsStop P B θ) (N : ℕ) (T : ℝ≥0) :
    IsStop P B (gridTime N T θ) := by
  intro t
  rw [inFiltration_iff]
  rcases le_or_gt T t with h | h
  · have : {ω | gridTime N T θ ω ≤ t} = univ := by
      ext ω; simpa [gridTime] using Or.inr h
    rw [this]; exact MeasurableSet.univ
  · have : {ω | gridTime N T θ ω ≤ t} = ⋃ j ∈ {j : ℕ | gridPt N j ≤ t}, {ω | θ ω ≤ gridPt N j} := by
      ext ω
      simp only [gridTime, mem_ofPred_eq, min_le_iff, not_le.2 h, or_false, mem_iUnion, exists_prop,
        ← gridUp_le_iff]
      exact ⟨fun h1 => ⟨_, h1, le_rfl⟩, fun ⟨j, h1, h2⟩ => (gridPt_mono N h2).trans h1⟩
    rw [this]
    exact MeasurableSet.biUnion (to_countable _) fun j hj =>
      augFiltration_mono hj _ ((inFiltration_iff _ _ _ _).1 (hθ _))

/-- The value of a stopping time on a grid. -/
lemma gain_gridTime_le (hB : IsBrownianReal B P) (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) {θ : Ω → ℝ≥0} (hθ : IsStop P B θ) (hθT : ∀ ω, θ ω ≤ T) (N : ℕ) :
    gain P B r σ K s (gridTime N T θ) ≤ val r σ K T (Real.log s / σ) := by
  obtain ⟨n, hn⟩ : ∃ n, n = gridUp N T := ⟨_, rfl⟩
  have hnT : min (gridPt N n) T = T := min_eq_right (hn ▸ le_gridPt N T)
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ → ℝ, W = fun t z => val r σ K ((T : ℝ) - t) z := ⟨_, rfl⟩
  have hWc : Continuous (Function.uncurry W) := by
    rw [hW]
    exact (continuous_val hr hσ hK.le).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => ((T : ℝ) - p.1, p.2))
  have h := compare_le (P := P) (B := B) hB (Real.log s / σ) (drift r σ) r (T := T) (n := n)
    (τ := fun j _ => min (gridPt N j) T)
    (A := fun j => {ω | ∀ l < j, min (gridPt N l) T < θ ω})
    (θ := gridTime N T θ) (ψ := fun _ => pay σ K) (C := K) (V := fun _ => W) (D := K)
    (isStop_const P B _) (fun _ _ => knownAt_const P B _ _)
    (fun j _ _ => min_le_min_right _ (gridPt_mono N (Nat.le_succ j)))
    (fun _ _ _ => min_le_right _ _) (by ext; simp)
    (fun j _ => by
      have e : {ω | ∀ l < j + 1, min (gridPt N l) T < θ ω} =
          ⋂ l ∈ {l : ℕ | l < j + 1}, {ω | θ ω ≤ min (gridPt N l) T}ᶜ := by
        ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, not_le]
      intro t
      have h1 : MeasurableSet[augFiltration P B (min (gridPt N j) T)]
          {ω | ∀ l < j + 1, min (gridPt N l) T < θ ω} := by
        rw [e]
        refine MeasurableSet.biInter (to_countable _) fun l hl => ?_
        exact (augFiltration_mono (min_le_min_right _ (gridPt_mono N (Nat.lt_succ_iff.1 hl))) _
          ((inFiltration_iff _ _ _ _).1 (hθ _))).compl
      by_cases h2 : min (gridPt N j) T ≤ t
      · have : {_ω : Ω | min (gridPt N j) T ≤ t} = univ := by ext; simp only [h2, mem_ofPred_eq, mem_univ]
        rw [this, inter_univ]; exact augFiltration_mono h2 _ h1
      · have : {_ω : Ω | min (gridPt N j) T ≤ t} = ∅ := by
          ext; simp only [h2, mem_ofPred_eq, mem_empty_iff_false]
        rw [this, inter_empty]; exact @MeasurableSet.empty _ (augFiltration P B t))
    (fun j _ ω hω l hl => hω l (by omega)) (isStop_gridTime hθ N T)
    (ae_of_all _ fun ω => min_le_right _ _)
    (fun j _ => ae_of_all _ fun ω h1 h2 => by
      have h3 : θ ω ≤ min (gridPt N j) T := by
        refine not_lt.1 fun h4 => h2 fun l hl => ?_
        rcases (Nat.lt_succ_iff.1 hl).eq_or_lt with rfl | h6
        · exact h4
        · exact h1 l h6
      have h4 : gridUp N (θ ω) = j := by
        refine le_antisymm ((gridUp_le_iff _ _ _).2 (h3.trans (min_le_left _ _))) ?_
        by_contra h5
        have h6 := h1 _ (not_le.1 h5)
        exact absurd h6 (not_lt.2 (le_min (le_gridPt _ _) (hθT ω)))
      unfold gridTime; rw [h4])
    (ae_of_all _ fun ω h1 => by
      have h4 : n ≤ gridUp N (θ ω) := by
        by_contra h5
        have h6 := h1 _ (not_le.1 h5)
        exact absurd h6 (not_lt.2 (le_min (le_gridPt _ _) (hθT ω)))
      have h5 : gridUp N (θ ω) = n := le_antisymm (hn ▸ gridUp_mono N (hθT ω)) h4
      unfold gridTime; rw [h5])
    (continuous_pay.comp continuous_snd)
    (fun _ y => abs_pay_le hK.le y) (fun _ => hWc)
    (fun _ t y => by
      rw [hW, abs_of_nonneg (val_nonneg hr hK.le _ _)]; exact val_le_strike hr hK.le _ _)
    (fun j _ => ae_of_all _ fun ω _ _ => by rw [hW]; exact pay_le_val hr hK.le _ _)
    (fun j _ => ae_of_all _ fun ω _ => by
      rw [hW]
      have h1 : ((min (gridPt N j) T : ℝ≥0) : ℝ) ≤ (min (gridPt N (j + 1)) T : ℝ≥0) :=
        NNReal.coe_le_coe.2 (min_le_min_right _ (gridPt_mono N (Nat.le_succ j)))
      have h2 : ((min (gridPt N (j + 1)) T : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 (min_le_right _ _)
      have h3 := evo_val_le (r := r) (σ := σ) hr hK.le
        (h := ((min (gridPt N (j + 1)) T : ℝ≥0) : ℝ) - (min (gridPt N j) T : ℝ≥0))
        (t := (T : ℝ) - (min (gridPt N j) T : ℝ≥0)) (by linarith) (by linarith)
        (logZ B (Real.log s / σ) (drift r σ) (min (gridPt N j) T) ω)
      have e : (T : ℝ) - (min (gridPt N j) T : ℝ≥0) -
          (((min (gridPt N (j + 1)) T : ℝ≥0) : ℝ) - (min (gridPt N j) T : ℝ≥0)) =
          (T : ℝ) - (min (gridPt N (j + 1)) T : ℝ≥0) := by ring
      rw [e] at h3; exact h3)
    (ae_of_all _ fun ω _ => by rw [hW]; exact pay_le_val hr hK.le _ _)
  rw [gain_eq hσ hs]
  refine h.trans (le_of_eq ?_)
  have h0 : min (gridPt N 0) T = 0 := by simp [gridPt]
  simp only [h0]
  rw [integral_zero_state hB _ _ _ W, hW]
  simp

/-- The value of a stopping time before `T` is at most `val`. -/
theorem gain_le_val (hB : IsBrownianReal B P) (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) {θ : Ω → ℝ≥0} (hθ : IsStop P B θ) (hθT : ∀ ω, θ ω ≤ T) :
    gain P B r σ K s θ ≤ val r σ K T (Real.log s / σ) := by
  have hP := brownian_prob hB
  refine le_of_tendsto (f := fun N => gain P B r σ K s (gridTime N T θ)) (x := atTop) ?_
    (Eventually.of_forall fun N => gain_gridTime_le hB hr hσ hK hs hθ hθT N)
  simp only [gain_eq hσ hs]
  have hψ : Continuous (Function.uncurry fun (_ : ℝ) y => pay σ K y) :=
    continuous_pay.comp continuous_snd
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (|r| * T) * K)
    (fun N => (integrable_state hB _ _ r (isStop_gridTime hθ N T)
      (ae_of_all _ fun ω => min_le_right _ _) hψ fun _ y => abs_pay_le hK.le y).aestronglyMeasurable)
    (integrable_const _) (fun N => ae_of_all _ fun ω => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (exp_neg_le (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (min_le_right _ _)))
      (abs_pay_le hK.le _) (abs_nonneg _) (Real.exp_pos _).le
  · filter_upwards [hB.cont] with ω hω
    have h1 : Tendsto (fun N => gridTime N T θ ω) atTop (𝓝 (θ ω)) := by
      have := (tendsto_gridPt (θ ω)).min (tendsto_const_nhds (x := T))
      rwa [min_eq_left (hθT ω)] at this
    have h2 : Continuous fun q : ℝ≥0 => Real.exp (-(r * q)) *
        pay σ K (logZ B (Real.log s / σ) (drift r σ) q ω) := by
      unfold logZ
      exact (by fun_prop : Continuous fun q : ℝ≥0 => Real.exp (-(r * q))).mul
        (continuous_pay.comp (by fun_prop))
    exact (h2.tendsto _).comp h1

/-- **The American value for `r ≥ 0`.** -/
theorem american_eq_val (hB : IsBrownianReal B P) (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) (T : ℝ≥0) : american P B r σ K T s = val r σ K T (Real.log s / σ) := by
  have hP := brownian_prob hB
  refine le_antisymm (csSup_le ⟨_, fun _ => 0, isStop_const P B 0, fun _ => zero_le, rfl⟩ ?_) ?_
  · rintro _ ⟨τ, h1, h2, rfl⟩; exact gain_le_val hB hr hσ hK hs h1 h2
  · unfold val
    rw [max_eq_left T.coe_nonneg]
    refine ciSup_le fun n => ?_
    rw [dyn_eq_max]
    refine max_le ?_ ?_
    · have h1 := gain_le_american (P := P) (B := B) (σ := σ) hr hK.le hs (isStop_const P B 0)
        (fun _ => zero_le) (T := T)
      rw [gain_zero hB] at h1
      refine le_trans (le_of_eq ?_) h1
      have e : σ * (Real.log s / σ) = Real.log s := by field_simp
      unfold pay putPay
      rw [e, Real.exp_log hs]
    · obtain ⟨τ, θ, -, h2, -, h3, h4⟩ := exists_optimal (r := r) hB hσ hK hs T n
      rw [← h4]
      exact gain_le_american hr hK.le hs h2.1 h3

/-- For `r ≤ 0` the discounted transition of the payoff dominates the payoff. -/
lemma pay_le_evo_of_nonpos (hr : r ≤ 0) (hσ : 0 < σ) (hK : 0 ≤ K) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    pay σ K x ≤ evo (drift r σ) r h (pay σ K) x := by
  refine max_le ?_ (evo_nonneg fun y => pay_nonneg y)
  refine le_trans ?_ (le_evo_pay hσ.ne' hK hh x)
  have h1 : 1 ≤ Real.exp (-(r * h)) := Real.one_le_exp (by nlinarith)
  have h2 := mul_le_mul_of_nonneg_right h1 hK
  linarith

/-- For `r ≤ 0` no stopping time does better than the expiry. -/
theorem gain_le_expiry (hB : IsBrownianReal B P) (hr : r ≤ 0) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) {θ : Ω → ℝ≥0} (hθ : IsStop P B θ) (hθT : ∀ᵐ ω ∂P, θ ω ≤ T) :
    gain P B r σ K s θ ≤ gain P B r σ K s fun _ => T := by
  have hP := brownian_prob hB
  have hψ : Continuous (Function.uncurry fun (_ : ℝ) y => pay σ K y) :=
    continuous_pay.comp continuous_snd
  -- replace `θ` by its minimum with `T`
  obtain ⟨θ', hθ'⟩ : ∃ θ' : Ω → ℝ≥0, θ' = fun ω => min (θ ω) T := ⟨_, rfl⟩
  have h1 : θ =ᵐ[P] θ' := by
    filter_upwards [hθT] with ω hω
    simp only [hθ', min_eq_left hω]
  have h2 : IsStop P B θ' := by
    intro t
    rw [inFiltration_iff]
    have : {ω | θ' ω ≤ t} = {ω | θ ω ≤ t} ∪ {_ω | T ≤ t} := by ext ω; simp [hθ']
    rw [this]
    exact ((inFiltration_iff _ _ _ _).1 (hθ t)).union (MeasurableSet.const _)
  have h3 : ∀ ω, θ' ω ≤ T := fun ω => by rw [hθ']; exact min_le_right _ _
  have e1 : gain P B r σ K s θ = gain P B r σ K s θ' := by
    unfold gain
    refine integral_congr_ae ?_
    filter_upwards [h1] with ω hω
    rw [hω]
  rw [e1, gain_eq hσ hs, gain_eq hσ hs]
  have h4 := step_integral hB (Real.log s / σ) (drift r σ) r h2 (X := fun _ => T)
    (knownAt_iff.2 fun a => by
      by_cases ha : T ≤ a
      · have : {_ω : Ω | T ≤ a} = univ := by ext; simp only [ha, mem_ofPred_eq, mem_univ]
        rw [this]; exact past_univ h2
      · have : {_ω : Ω | T ≤ a} = univᶜ := by
          ext; simp only [ha, mem_ofPred_eq, compl_univ, mem_empty_iff_false]
        rw [this]; exact (past_univ h2).compl h2) h3 (fun _ => le_rfl) (past_univ h2) hψ
    (C := K) fun _ y => abs_pay_le hK.le y
  rw [setIntegral_univ, setIntegral_univ, integrableOn_univ] at h4
  refine le_trans (integral_mono (integrable_state hB _ _ r h2 (ae_of_all _ h3) hψ
    fun _ y => abs_pay_le hK.le y) h4.2 fun ω => ?_) (le_of_eq h4.1.symm)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact pay_le_evo_of_nonpos hr hσ hK.le (sub_nonneg.2 (NNReal.coe_le_coe.2 (h3 ω))) _

/-- **The American value for `r ≤ 0`** is the European value. -/
theorem american_eq_expiry (hB : IsBrownianReal B P) (hr : r ≤ 0) (hσ : 0 < σ) (hK : 0 < K)
    (hs : 0 < s) (T : ℝ≥0) : american P B r σ K T s = gain P B r σ K s fun _ => T := by
  have h1 : ∀ v ∈ {v : ℝ | ∃ τ : Ω → ℝ≥0, IsStop P B τ ∧ (∀ ω, τ ω ≤ T) ∧
      v = gain P B r σ K s τ}, v ≤ gain P B r σ K s fun _ => T := by
    rintro _ ⟨τ, h1, h2, rfl⟩; exact gain_le_expiry hB hr hσ hK hs h1 (ae_of_all _ h2)
  exact le_antisymm (csSup_le ⟨_, fun _ => T, isStop_const P B T, fun _ => le_rfl, rfl⟩ h1)
    (le_csSup ⟨_, h1⟩ ⟨_, isStop_const P B T, fun _ => le_rfl, rfl⟩)

end BlackScholesAmericanPutSharpCalendar
