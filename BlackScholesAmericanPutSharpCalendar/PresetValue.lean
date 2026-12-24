/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.LowerRate

/-!
# Dates fixed in advance: the value and the two bounds for the loss

`Pre r σ K l` is the value of the put when the remaining dates are separated by the gaps in the list
`l`. For `r ≥ 0` equal gaps `δ` lose at most `K r δ`. For the lower bound a gap `h ≥ hs` that
starts at a time to go at least `t₀` contributes `h` times the positive part of a shifted `heatV`. Every other
gap contributes `0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- The value just before a decision when the gaps to the remaining dates are the list `l`. -/
def Pre (r σ K : ℝ) : List ℝ → ℝ → ℝ
  | [], x => pay σ K x
  | h :: l, x => max (pay σ K x) (evo (drift r σ) r h (Pre r σ K l) x)

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

lemma pay_le_Pre (l : List ℝ) (x : ℝ) : pay σ K x ≤ Pre r σ K l x := by
  cases l
  · exact le_rfl
  · exact le_max_left _ _

lemma Pre_nonneg (l : List ℝ) (x : ℝ) : 0 ≤ Pre r σ K l x := (pay_nonneg x).trans (pay_le_Pre l x)

lemma adm_Pre (hK : 0 ≤ K) (l : List ℝ) : Adm (Pre r σ K l) := by
  induction l with
  | nil => exact adm_pay hK
  | cons h l ih => exact (adm_pay hK).max (ih.evo h)

lemma Pre_le_strike (hr : 0 ≤ r) (hK : 0 ≤ K) (l : List ℝ) (hl : ∀ h ∈ l, 0 ≤ h) (x : ℝ) :
    Pre r σ K l x ≤ K := by
  induction l generalizing x with
  | nil => exact pay_le hK x
  | cons h l ih =>
    exact max_le (pay_le hK x) (evo_le_of_le hr (hl h (by simp)) hK (adm_Pre hK l)
      fun y => ih (fun g hg => hl g (by simp [hg])) y)

/-- With equal gaps `δ` the value loses at most `K r δ`. -/
lemma val_le_Pre_replicate (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ)
    (x : ℝ) : val r σ K (j * δ) x ≤ Pre r σ K (List.replicate j δ) x + K * r * δ := by
  have h0 : 0 ≤ K * r * δ := by positivity
  induction j generalizing x with
  | zero => simp [val_zero hK, Pre, h0]
  | succ j ih =>
    have h1 := val_le_evo_add (r := r) (σ := σ) (K := K) (s := j * δ) (δ := δ) (c := K * r * δ) hr
      hσ.ne' hK (by positivity) hδ (adm_Pre hK (List.replicate j δ)) (pay_le_Pre _) ih le_rfl x
    have e : ((j + 1 : ℕ) : ℝ) * δ = j * δ + δ := by push_cast; ring
    rw [e]
    exact h1.trans (add_le_add_left (le_max_right _ _) _)

/-- The preset upper bound, for `k` equally spaced dates. -/
lemma val_le_evo_Pre_replicate (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 ≤ δ)
    (j : ℕ) (x : ℝ) : val r σ K ((j + 1 : ℕ) * δ) x ≤
      𝓔 δ (Pre r σ K (List.replicate j δ)) x + K * r * δ := by
  have e : ((j + 1 : ℕ) : ℝ) * δ = j * δ + δ := by push_cast; ring
  rw [e]
  exact val_le_evo_add hr hσ.ne' hK (by positivity) hδ (adm_Pre hK _) (pay_le_Pre _)
    (val_le_Pre_replicate hr hσ hK hδ j) le_rfl x

/-! ### The lower bound -/

/-- The contribution of one gap `h`, started at time to go `t`, seen from a point that lies `a`
units of time earlier. -/
def gapTerm (r σ K hs z₀ t₀ t a h x : ℝ) : ℝ :=
  if hs ≤ h ∧ t₀ ≤ t then
    h * max (heatV (drift r σ) r (a + h / 16) (x - (bd r σ K t + z₀))) 0 else 0

/-- The sum of the contributions of all gaps. -/
def gapSum (r σ K hs z₀ t₀ : ℝ) : List ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | h :: l, t, a, x => gapTerm r σ K hs z₀ t₀ t a h x + gapSum r σ K hs z₀ t₀ l (t - h) (a + h) x

variable {hs z₀ t₀ : ℝ}

lemma gapTerm_nonneg (hs0 : 0 < hs) (t a h x : ℝ) : 0 ≤ gapTerm r σ K hs z₀ t₀ t a h x := by
  unfold gapTerm
  split_ifs with hc
  · exact mul_nonneg (hs0.le.trans hc.1) (le_max_right _ _)
  · exact le_rfl

lemma gapSum_nonneg (hs0 : 0 < hs) (l : List ℝ) (t a x : ℝ) :
    0 ≤ gapSum r σ K hs z₀ t₀ l t a x := by
  induction l generalizing t a with
  | nil => exact le_rfl
  | cons h l ih => exact add_nonneg (gapTerm_nonneg hs0 _ _ _ _) (ih _ _)

lemma adm_gapTerm (hs0 : 0 < hs) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) :
    Adm (gapTerm r σ K hs z₀ t₀ t a h) := by
  unfold gapTerm
  split_ifs with hc
  · have : 0 < a + h / 16 := by linarith [hc.1]
    exact ((((adm_heatV _ _ this).shift _).max (Adm.const 0))).const_mul h
  · exact Adm.const 0

lemma adm_gapSum (hs0 : 0 < hs) (l : List ℝ) (hl : ∀ h ∈ l, 0 ≤ h) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Adm (gapSum r σ K hs z₀ t₀ l t a) := by
  induction l generalizing t a with
  | nil => exact Adm.const 0
  | cons h l ih =>
    exact (adm_gapTerm hs0 t ha h).add
      (ih (fun g hg => hl g (by simp [hg])) (t - h) (add_nonneg ha (hl h (by simp))))

lemma gapTerm_le_evo (hs0 : 0 < hs) (t : ℝ) {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (h x : ℝ) :
    gapTerm r σ K hs z₀ t₀ t (a + g) h x ≤ 𝓔 g (gapTerm r σ K hs z₀ t₀ t a h) x := by
  unfold gapTerm
  split_ifs with hc
  · have hu : 0 < a + h / 16 := by linarith [hc.1]
    rw [evo_const_mul]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (evo_nonneg fun y => le_max_right _ _))
      (hs0.le.trans hc.1)
    have h1 := evo_mono (μ := drift r σ) (r := r) (h := g) (x := x)
      ((adm_heatV (drift r σ) r hu).shift (bd r σ K t + z₀))
      (((adm_heatV (drift r σ) r hu).shift (bd r σ K t + z₀)).max (Adm.const 0))
      fun y => le_max_left _ _
    rw [evo_shift, evo_heatV _ _ hu hg] at h1
    rwa [show a + g + h / 16 = a + h / 16 + g by ring]
  · simp [evo_const]

lemma gapSum_le_evo (hs0 : 0 < hs) (l : List ℝ) (hl : ∀ h ∈ l, 0 ≤ h) (t : ℝ) {a g : ℝ}
    (ha : 0 ≤ a) (hg : 0 ≤ g) (x : ℝ) :
    gapSum r σ K hs z₀ t₀ l t (a + g) x ≤ 𝓔 g (gapSum r σ K hs z₀ t₀ l t a) x := by
  induction l generalizing t a with
  | nil => simp [gapSum, evo_const]
  | cons h l ih =>
    have hh := hl h (by simp)
    have hl' : ∀ g ∈ l, 0 ≤ g := fun g hg => hl g (by simp [hg])
    have h1 := ih hl' (t - h) (add_nonneg ha hh)
    have h2 := gapTerm_le_evo (r := r) (σ := σ) (K := K) (z₀ := z₀) (t₀ := t₀) hs0 t ha hg h x
    have h3 : 𝓔 g (gapSum r σ K hs z₀ t₀ (h :: l) t a) x =
        𝓔 g (gapTerm r σ K hs z₀ t₀ t a h) x +
          𝓔 g (gapSum r σ K hs z₀ t₀ l (t - h) (a + h)) x :=
      evo_add (adm_gapTerm hs0 t ha h) (adm_gapSum hs0 l hl' _ (add_nonneg ha hh))
    rw [h3]
    refine add_le_add h2 ?_
    rwa [show a + g + h = a + h + g by ring]

/-- **Comparison.** If a multiple of each term lies below the cost of its gap, and the same multiple
of the sum lies below the loss from stopping, then it lies below the total loss. -/
lemma gapSum_le_loss (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hs0 : 0 < hs) {T c : ℝ} (hc : 0 ≤ c)
    (hcost : ∀ t h x, 0 ≤ h → h ≤ t → t ≤ T → c * gapTerm r σ K hs z₀ t₀ t 0 h x ≤
      cost r σ K t h x)
    (hstop : ∀ l : List ℝ, (∀ h ∈ l, 0 ≤ h) → l.sum ≤ T → ∀ x, 0 < pay σ K x →
      c * gapSum r σ K hs z₀ t₀ l l.sum 0 x ≤ exc r σ K l.sum x)
    (l : List ℝ) (hl : ∀ h ∈ l, 0 ≤ h) (hT : l.sum ≤ T) (x : ℝ) :
    c * gapSum r σ K hs z₀ t₀ l l.sum 0 x ≤ val r σ K l.sum x - Pre r σ K l x := by
  induction l generalizing x with
  | nil => simp [gapSum, Pre, val_zero hK.le]
  | cons h l ih =>
    have hh := hl h (by simp)
    have hl' : ∀ g ∈ l, 0 ≤ g := fun g hg => hl g (by simp [hg])
    have hls : 0 ≤ l.sum := List.sum_nonneg hl'
    have hsum : (h :: l).sum = h + l.sum := List.sum_cons
    have hsub : (h :: l).sum - h = l.sum := by rw [hsum]; ring
    have hstep : c * gapSum r σ K hs z₀ t₀ (h :: l) (h :: l).sum 0 x ≤
        val r σ K (h :: l).sum x - 𝓔 h (Pre r σ K l) x := by
      have h1 := hcost (h :: l).sum h x hh (by rw [hsum]; linarith) hT
      have h2 := gapSum_le_evo (r := r) (σ := σ) (K := K) (z₀ := z₀) (t₀ := t₀) hs0 l hl'
        l.sum le_rfl hh x
      have h3 := evo_mono (μ := drift r σ) (r := r) (h := h) (x := x)
        ((adm_gapSum (r := r) (σ := σ) (K := K) (z₀ := z₀) (t₀ := t₀) hs0 l hl' l.sum
          le_rfl).const_mul c) ((adm_val hr.le hσ.le hK.le l.sum).sub (adm_Pre hK.le l))
        (ih hl' (by rw [hsum] at hT; linarith))
      rw [evo_const_mul, evo_sub (adm_val hr.le hσ.le hK.le _) (adm_Pre hK.le l)] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 hc
      have h5 : gapSum r σ K hs z₀ t₀ (h :: l) (h :: l).sum 0 x =
          gapTerm r σ K hs z₀ t₀ (h :: l).sum 0 h x + gapSum r σ K hs z₀ t₀ l l.sum (0 + h) x := by
        rw [gapSum, hsub]
      unfold cost at h1
      rw [hsub] at h1
      rw [h5, mul_add]
      linarith
    have hP : Pre r σ K (h :: l) x = max (pay σ K x) (𝓔 h (Pre r σ K l) x) := rfl
    rw [hP]
    rcases (pay_nonneg (σ := σ) (K := K) x).eq_or_lt with h0 | h0
    · rw [← h0, max_eq_right (evo_nonneg fun y => Pre_nonneg _ _)]; exact hstep
    · have h2 := hstop (h :: l) hl hT x h0
      have h3 : pay σ K x = K - Real.exp (σ * x) := by
        unfold pay at h0 ⊢
        rcases max_cases (K - Real.exp (σ * x)) 0 with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · rw [h] at h0; exact absurd h0 (lt_irrefl _)
      unfold exc at h2
      rcases max_cases (pay σ K x) (𝓔 h (Pre r σ K l) x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · rw [h3]; exact h2
      · exact hstep

end BlackScholesAmericanPutSharpCalendar
