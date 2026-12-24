/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Topology.Order.Compact
public import BlackScholesAmericanPutSharpCalendar.Kernel

/-!
# The dynamic programming functions

`pay σ K` is the put payoff in the coordinate `x = log s / σ`, and `drift r σ` is the drift of that
coordinate. `Dyn r σ K n t` is the value of the put with time to go `t` when the holder may exercise
now, may pick `n` further dates one at a time, and may exercise at expiry.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- The drift of `log S / σ`. -/
def drift (r σ : ℝ) : ℝ := (r - σ ^ 2 / 2) / σ

/-- The put payoff in the coordinate `x = log s / σ`. -/
def pay (σ K x : ℝ) : ℝ := max (K - Real.exp (σ * x)) 0

/-- The value with time to go `t` and `n` further dates to be picked one at a time. -/
def Dyn (r σ K : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => max (pay σ K x) (evo (drift r σ) r t (pay σ K) x)
  | n + 1, t, x => max (pay σ K x)
      (sSup ((fun q : ℝ => evo (drift r σ) r (q * t) (Dyn r σ K n ((1 - q) * t)) x) '' Icc 0 1))

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

lemma pay_nonneg (x : ℝ) : 0 ≤ pay σ K x := le_max_right _ _

lemma le_pay (x : ℝ) : K - Real.exp (σ * x) ≤ pay σ K x := le_max_left _ _

lemma pay_le (hK : 0 ≤ K) (x : ℝ) : pay σ K x ≤ K :=
  max_le (by linarith [Real.exp_pos (σ * x)]) hK

lemma abs_pay_le (hK : 0 ≤ K) (x : ℝ) : |pay σ K x| ≤ K := by
  rw [abs_of_nonneg (pay_nonneg x)]; exact pay_le hK x

@[fun_prop] lemma continuous_pay : Continuous (pay σ K) := by unfold pay; fun_prop

lemma adm_pay (hK : 0 ≤ K) : Adm (pay σ K) :=
  .of_bound continuous_pay.measurable (abs_pay_le hK)

/-- The discounted stock is a martingale. -/
lemma evo_stock (hσ : σ ≠ 0) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    𝓔 h (fun y => Real.exp (σ * y)) x = Real.exp (σ * x) := by
  rw [evo_exp hh]
  have : σ ^ 2 / 2 + σ * drift r σ - r = 0 := by unfold drift; field_simp; ring
  rw [this]; simp

/-- Jensen's inequality for the put payoff. -/
lemma le_evo_pay (hσ : σ ≠ 0) (hK : 0 ≤ K) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    Real.exp (-(r * h)) * K - Real.exp (σ * x) ≤ 𝓔 h (pay σ K) x := by
  have h1 := evo_mono (μ := drift r σ) (r := r) (h := h) (x := x)
    ((Adm.const K).sub (Adm.exp σ)) (adm_pay (σ := σ) hK) le_pay
  rwa [evo_sub (Adm.const K) (Adm.exp σ), evo_const, evo_stock hσ hh] at h1

/-- The envelope of `Dyn`. -/
lemma dyn_abs_le (hK : 0 ≤ K) (n : ℕ) (t x : ℝ) :
    |Dyn r σ K n t x| ≤ K * Real.exp (|r| * |t|) := by
  have key : ∀ (s u : ℝ) (f : ℝ → ℝ), |s| + |u| ≤ |t| →
      (∀ y, |f y| ≤ K * Real.exp (|r| * |u|)) → |𝓔 s f x| ≤ K * Real.exp (|r| * |t|) := by
    intro s u f hsu hf
    refine (abs_evo_le hf).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
    have h1 : -(r * s) ≤ |r| * |s| := by rw [← abs_mul]; exact neg_le_abs _
    nlinarith [abs_nonneg r]
  have hp : |pay σ K x| ≤ K * Real.exp (|r| * |t|) :=
    (abs_pay_le hK x).trans (le_mul_of_one_le_right hK (Real.one_le_exp (by positivity)))
  induction n generalizing t x with
  | zero =>
    refine (abs_max_le_max_abs_abs).trans (max_le hp ?_)
    exact key t 0 _ (by simp) (by simpa using abs_pay_le hK)
  | succ n ih =>
    refine (abs_max_le_max_abs_abs).trans (max_le hp ?_)
    have hq : ∀ q ∈ Icc (0 : ℝ) 1, |𝓔 (q * t) (Dyn r σ K n ((1 - q) * t)) x| ≤
        K * Real.exp (|r| * |t|) := by
      intro q hq
      refine key _ ((1 - q) * t) _ ?_ fun y => ih _ y ?_ ?_
      · rw [abs_mul, abs_mul, abs_of_nonneg hq.1, abs_of_nonneg (sub_nonneg.2 hq.2)]
        linarith
      · intro s u f hsu hf
        refine (abs_evo_le hf).trans ?_
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
        have h1 : -(r * s) ≤ |r| * |s| := by rw [← abs_mul]; exact neg_le_abs _
        nlinarith [abs_nonneg r]
      · exact (abs_pay_le hK y).trans
          (le_mul_of_one_le_right hK (Real.one_le_exp (by positivity)))
    rw [abs_le]
    constructor
    · refine (abs_le.1 (hq 0 (by simp))).1.trans (le_csSup ?_ ⟨0, by simp, rfl⟩)
      exact ⟨_, by rintro _ ⟨q, h, rfl⟩; exact (abs_le.1 (hq q h)).2⟩
    · exact csSup_le ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨q, h, rfl⟩; exact (abs_le.1 (hq q h)).2)

/-- The integrand of the supremum in `Dyn` is jointly continuous. -/
lemma continuous_dyn_aux (hK : 0 ≤ K) {n : ℕ}
    (ih : Continuous fun p : ℝ × ℝ => Dyn r σ K n p.1 p.2) :
    Continuous fun p : (ℝ × ℝ) × ℝ =>
      𝓔 (p.2 * p.1.1) (Dyn r σ K n ((1 - p.2) * p.1.1)) p.1.2 := by
  refine continuous_evo (F := fun p : (ℝ × ℝ) × ℝ => Dyn r σ K n ((1 - p.2) * p.1.1))
    (b := fun p => K * Real.exp (|r| * |(1 - p.2) * p.1.1|)) ?_ (by fun_prop) (by fun_prop)
    (by fun_prop) fun p y => dyn_abs_le hK n _ y
  exact ih.comp (by fun_prop :
    Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => ((1 - q.1.2) * q.1.1.1, q.2))

lemma continuous_dyn (hK : 0 ≤ K) (n : ℕ) :
    Continuous fun p : ℝ × ℝ => Dyn r σ K n p.1 p.2 := by
  induction n with
  | zero =>
    refine (continuous_pay.comp continuous_snd).max ?_
    exact continuous_evo (F := fun _ : ℝ × ℝ => pay σ K) (b := fun _ => K)
      (continuous_pay.comp continuous_snd) continuous_fst continuous_snd continuous_const
      fun _ => abs_pay_le hK
  | succ n ih =>
    refine (continuous_pay.comp continuous_snd).max ?_
    exact IsCompact.continuous_sSup (f := fun (p : ℝ × ℝ) (q : ℝ) =>
      𝓔 (q * p.1) (Dyn r σ K n ((1 - q) * p.1)) p.2) isCompact_Icc (continuous_dyn_aux hK ih)

lemma continuous_dyn_right (hK : 0 ≤ K) (n : ℕ) (t : ℝ) : Continuous (Dyn r σ K n t) :=
  (continuous_dyn hK n).comp (by fun_prop : Continuous fun x : ℝ => (t, x))

lemma adm_dyn (hK : 0 ≤ K) (n : ℕ) (t : ℝ) : Adm (Dyn r σ K n t) :=
  .of_bound (continuous_dyn_right hK n t).measurable (dyn_abs_le hK n t)

lemma pay_le_dyn (n : ℕ) (t x : ℝ) : pay σ K x ≤ Dyn r σ K n t x := by
  cases n <;> exact le_max_left _ _

lemma dyn_nonneg (n : ℕ) (t x : ℝ) : 0 ≤ Dyn r σ K n t x := (pay_nonneg x).trans (pay_le_dyn n t x)

lemma dyn_bddAbove (hK : 0 ≤ K) (n : ℕ) (t x : ℝ) : BddAbove
    ((fun q : ℝ => 𝓔 (q * t) (Dyn r σ K n ((1 - q) * t)) x) '' Icc 0 1) :=
  isCompact_Icc.bddAbove_image ((continuous_dyn_aux hK (continuous_dyn hK n)).comp
    (by fun_prop : Continuous fun q : ℝ => ((t, x), q))).continuousOn

lemma evo_dyn_le (hK : 0 ≤ K) (n : ℕ) {h t : ℝ} (hh : 0 ≤ h) (hht : h ≤ t) (x : ℝ) :
    𝓔 h (Dyn r σ K n (t - h)) x ≤ Dyn r σ K (n + 1) t x := by
  refine le_max_of_le_right (le_csSup (dyn_bddAbove hK n t x) ?_)
  rcases hh.eq_or_lt with rfl | hh
  · exact ⟨0, by simp, by simp⟩
  · have ht : 0 < t := hh.trans_le hht
    refine ⟨h / t, ⟨by positivity, (div_le_one ht).2 hht⟩, ?_⟩
    have h1 : h / t * t = h := by field_simp
    have h2 : (1 - h / t) * t = t - h := by field_simp
    simp only [h1, h2]

lemma exists_dyn_eq (hK : 0 ≤ K) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∃ h, 0 ≤ h ∧ h ≤ t ∧
      Dyn r σ K (n + 1) t x = max (pay σ K x) (𝓔 h (Dyn r σ K n (t - h)) x) := by
  obtain ⟨q, hq, h⟩ := isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.2 zero_le_one)
    ((continuous_dyn_aux (r := r) (σ := σ) hK (continuous_dyn hK n)).comp
      (by fun_prop : Continuous fun q : ℝ => ((t, x), q))).continuousOn
  refine ⟨q * t, mul_nonneg hq.1 ht, mul_le_of_le_one_left ht hq.2, ?_⟩
  have h1 : t - q * t = (1 - q) * t := by ring
  rw [h1]
  exact congrArg (max (pay σ K x)) h

lemma dyn_succ_le (hK : 0 ≤ K) {n : ℕ} {t x c : ℝ} (ht : 0 ≤ t) (hc : pay σ K x ≤ c)
    (h : ∀ h, 0 ≤ h → h ≤ t → 𝓔 h (Dyn r σ K n (t - h)) x ≤ c) : Dyn r σ K (n + 1) t x ≤ c := by
  obtain ⟨u, hu, hut, he⟩ := exists_dyn_eq (r := r) (σ := σ) hK n ht x
  rw [he]; exact max_le hc (h u hu hut)

/-- One more date does not lower the value. -/
lemma dyn_le_succ (hK : 0 ≤ K) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Dyn r σ K n t x ≤ Dyn r σ K (n + 1) t x := by
  induction n generalizing t x with
  | zero =>
    refine max_le (pay_le_dyn _ _ _) (le_trans ?_ (evo_dyn_le hK 0 ht le_rfl x))
    exact evo_mono (adm_pay hK) (adm_dyn hK _ _) fun y => pay_le_dyn _ _ _
  | succ n ih =>
    refine dyn_succ_le hK ht (pay_le_dyn _ _ _) fun h hh hht => ?_
    refine le_trans ?_ (evo_dyn_le hK (n + 1) hh hht x)
    exact evo_mono (adm_dyn hK _ _) (adm_dyn hK _ _) fun y => ih (sub_nonneg.2 hht) y

lemma dyn_mono (hK : 0 ≤ K) {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Dyn r σ K m t x ≤ Dyn r σ K n t x := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (dyn_le_succ hK n ht x)

/-- A longer time to go together with one more date does not lower the value. -/
lemma dyn_le_dyn_succ (hK : 0 ≤ K) (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    Dyn r σ K n s x ≤ Dyn r σ K (n + 1) t x := by
  induction n generalizing s t x with
  | zero =>
    refine max_le (pay_le_dyn _ _ _) (le_trans ?_ (evo_dyn_le hK 0 hs hst x))
    exact evo_mono (adm_pay hK) (adm_dyn hK _ _) fun y => pay_le_dyn _ _ _
  | succ n ih =>
    refine dyn_succ_le hK hs (pay_le_dyn _ _ _) fun h hh hhs => ?_
    refine le_trans ?_ (evo_dyn_le hK (n + 1) hh (hhs.trans hst) x)
    exact evo_mono (adm_dyn hK _ _) (adm_dyn hK _ _)
      fun y => ih (sub_nonneg.2 hhs) (by linarith) y

lemma dyn_zero_time (hK : 0 ≤ K) (n : ℕ) (x : ℝ) : Dyn r σ K n 0 x = pay σ K x := by
  induction n generalizing x with
  | zero => simp [Dyn]
  | succ n ih =>
    refine le_antisymm (dyn_succ_le hK le_rfl le_rfl fun h hh hh0 => ?_) (pay_le_dyn _ _ _)
    obtain rfl : h = 0 := le_antisymm hh0 hh
    simp [ih]

end BlackScholesAmericanPutSharpCalendar
