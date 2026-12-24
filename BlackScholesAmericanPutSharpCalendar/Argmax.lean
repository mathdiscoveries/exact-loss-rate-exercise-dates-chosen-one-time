/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Dynamic
public import BlackScholesAmericanPutSharpCalendar.Kernel

/-!
# The best continuation and a Borel choice of the next date

`Cont n t x` is the best value of waiting when `n + 1` dates remain, the last of them at the expiry.
For `K ≥ 0` the least fraction of the remaining time that attains it is a Borel function of time and
price.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

/-- The value of continuing optimally with `n + 1` dates to come, over the time to go `t`. -/
def Cont (r σ K : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => evo (drift r σ) r t (pay σ K) x
  | n + 1, t, x =>
    sSup ((fun q => evo (drift r σ) r (q * t) (Dyn r σ K n ((1 - q) * t)) x) '' Icc 0 1)

/-- The value at a date when `j` dates are still to come. -/
def Rem (r σ K : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, x => pay σ K x
  | j + 1, t, x => Dyn r σ K j t x

lemma dyn_eq_max (n : ℕ) (t x : ℝ) : Dyn r σ K n t x = max (pay σ K x) (Cont r σ K n t x) := by
  cases n <;> rfl

lemma cont_le_dyn (n : ℕ) (t x : ℝ) : Cont r σ K n t x ≤ Dyn r σ K n t x := by
  rw [dyn_eq_max]; exact le_max_right _ _

/-- The function maximised in `Cont`. -/
def contFun (r σ K : ℝ) (n : ℕ) (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  evo (drift r σ) r (q * p.1) (Dyn r σ K n ((1 - q) * p.1)) p.2

/-- The least maximiser over `[0, 1]` of a function with a parameter. -/
def leastArg {X : Type*} (g : ℝ → X → ℝ) (p : X) : ℝ :=
  sInf {q | q ∈ Icc (0 : ℝ) 1 ∧ ∀ q' ∈ Icc (0 : ℝ) 1, g q' p ≤ g q p}

section leastArg

variable {X : Type*} [TopologicalSpace X] {g : ℝ → X → ℝ}

lemma isCompact_args (hg : Continuous (Function.uncurry g)) (p : X) :
    IsCompact {q | q ∈ Icc (0 : ℝ) 1 ∧ ∀ q' ∈ Icc (0 : ℝ) 1, g q' p ≤ g q p} := by
  have h1 : Continuous fun q => g q p :=
    hg.comp (by fun_prop : Continuous fun q : ℝ => (q, p))
  refine isCompact_Icc.of_isClosed_subset ?_ fun q hq => hq.1
  have e : {q | q ∈ Icc (0 : ℝ) 1 ∧ ∀ q' ∈ Icc (0 : ℝ) 1, g q' p ≤ g q p} =
      Icc 0 1 ∩ ⋂ q' ∈ Icc (0 : ℝ) 1, {q | g q' p ≤ g q p} := by
    ext q; simp
  rw [e]
  exact isClosed_Icc.inter (isClosed_biInter fun q' _ => isClosed_le continuous_const h1)

lemma leastArg_mem (hg : Continuous (Function.uncurry g)) (p : X) :
    leastArg g p ∈ {q | q ∈ Icc (0 : ℝ) 1 ∧ ∀ q' ∈ Icc (0 : ℝ) 1, g q' p ≤ g q p} := by
  refine (isCompact_args hg p).sInf_mem ?_
  have h1 : Continuous fun q => g q p := hg.comp (by fun_prop : Continuous fun q : ℝ => (q, p))
  obtain ⟨q, hq, hq'⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)) h1.continuousOn
  exact ⟨q, hq, fun q' h => hq' h⟩

lemma measurable_leastArg [MeasurableSpace X] [OpensMeasurableSpace X]
    (hg : Continuous (Function.uncurry g)) : Measurable (leastArg g) := by
  refine measurable_of_Iic fun a => IsClosed.measurableSet ?_
  set M := {b : Icc (0 : ℝ) 1 × X | (b.1 : ℝ) ≤ a ∧
    ∀ q' ∈ Icc (0 : ℝ) 1, g q' b.2 ≤ g b.1 b.2} with hM
  have hMc : IsClosed M := by
    have e : M = {b | (b.1 : ℝ) ≤ a} ∩ ⋂ q' ∈ Icc (0 : ℝ) 1, {b | g q' b.2 ≤ g b.1 b.2} := by
      ext b; simp [hM]
    rw [e]
    refine (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_biInter fun q' _ => isClosed_le ?_ ?_)
    · exact hg.comp (by fun_prop : Continuous fun b : Icc (0 : ℝ) 1 × X => (q', b.2))
    · exact hg.comp (by fun_prop : Continuous fun b : Icc (0 : ℝ) 1 × X => ((b.1 : ℝ), b.2))
  have e : leastArg g ⁻¹' Iic a = Prod.snd '' M := by
    ext p
    have hp := leastArg_mem hg p
    constructor
    · intro h
      exact ⟨(⟨leastArg g p, hp.1⟩, p), ⟨h, hp.2⟩, rfl⟩
    · rintro ⟨⟨q, p'⟩, ⟨h1, h2⟩, rfl⟩
      exact (csInf_le (isCompact_args hg p').bddBelow ⟨q.2, h2⟩).trans h1
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hMc

end leastArg

lemma dyn_abs_le_one (hK : 0 ≤ K) (n : ℕ) {t T : ℝ} (htT : |t| ≤ T) (x : ℝ) :
    |Dyn r σ K n t x| ≤ K * Real.exp (|r| * T) := by
  refine (dyn_abs_le hK n t x).trans ?_
  gcongr

lemma continuous_contFun (hK : 0 ≤ K) (n : ℕ) :
    Continuous (Function.uncurry (contFun r σ K n)) := by
  have h1 : Continuous fun a : (ℝ × ℝ × ℝ) × ℝ => Dyn r σ K n ((1 - a.1.1) * a.1.2.1) a.2 :=
    (continuous_dyn hK n).comp
      (by fun_prop : Continuous fun a : (ℝ × ℝ × ℝ) × ℝ => ((1 - a.1.1) * a.1.2.1, a.2))
  exact continuous_evo (F := fun a : ℝ × ℝ × ℝ => Dyn r σ K n ((1 - a.1) * a.2.1))
    (h := fun a => a.1 * a.2.1) (x := fun a => a.2.2)
    (b := fun a => K * Real.exp (|r| * |(1 - a.1) * a.2.1|)) h1 (by fun_prop) (by fun_prop)
    (by fun_prop) fun a y => dyn_abs_le hK n _ y

/-- The least optimal fraction of the time to go. -/
def bestFrac (r σ K : ℝ) (n : ℕ) : ℝ × ℝ → ℝ := leastArg (contFun r σ K n)

lemma bestFrac_mem (hK : 0 ≤ K) (n : ℕ) (p : ℝ × ℝ) : bestFrac r σ K n p ∈ Icc (0 : ℝ) 1 :=
  (leastArg_mem (continuous_contFun hK n) p).1

lemma measurable_bestFrac (hK : 0 ≤ K) (n : ℕ) : Measurable (bestFrac r σ K n) :=
  measurable_leastArg (continuous_contFun hK n)

lemma cont_eq_bestFrac (hK : 0 ≤ K) (n : ℕ) (t x : ℝ) :
    Cont r σ K (n + 1) t x = contFun r σ K n (bestFrac r σ K n (t, x)) (t, x) := by
  have h := leastArg_mem (continuous_contFun (r := r) (σ := σ) hK n) (t, x)
  have h1 : ∀ v ∈ (fun q => 𝓔 (q * t) (Dyn r σ K n ((1 - q) * t)) x) '' Icc 0 1,
      v ≤ contFun r σ K n (bestFrac r σ K n (t, x)) (t, x) := by
    rintro _ ⟨q, hq, rfl⟩; exact h.2 q hq
  exact le_antisymm (csSup_le ⟨_, 0, by simp, rfl⟩ h1) (le_csSup ⟨_, h1⟩ ⟨_, h.1, rfl⟩)

lemma evo_rem_le (hK : 0 ≤ K) (n : ℕ) {t h : ℝ} (hh : 0 ≤ h) (hht : h ≤ t) (x : ℝ) :
    𝓔 h (Dyn r σ K n (t - h)) x ≤ Cont r σ K (n + 1) t x := by
  rcases (hh.trans hht).eq_or_lt with h0 | h0
  · have hh0 : h = 0 := by linarith
    have ht : t = 0 := h0.symm
    subst hh0 ht
    rw [cont_eq_bestFrac hK]
    simp [contFun]
  · rw [cont_eq_bestFrac hK]
    have hm := (leastArg_mem (continuous_contFun (r := r) (σ := σ) hK n) (t, x)).2 (h / t)
      ⟨by positivity, (div_le_one h0).2 hht⟩
    refine le_trans (le_of_eq ?_) hm
    unfold contFun
    have e1 : h / t * t = h := by field_simp
    have e2 : (1 - h / t) * t = t - h := by field_simp
    simp only [e1, e2]

end BlackScholesAmericanPutSharpCalendar
