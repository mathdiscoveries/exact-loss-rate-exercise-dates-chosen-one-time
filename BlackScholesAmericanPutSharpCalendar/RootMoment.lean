/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import BlackScholesAmericanPutSharpCalendar.Gauss

/-!
# The square root loses an eighth of the variance

For a Gaussian variable `V` with mean `a - δ` and variance `v`, the expectation of `√(1 + V)^+` is at
most `1 + a / 2 - δ / 4 - v / 8` up to higher order terms, when these numbers are small and `δ ≥ 0`. This gives the decay rate of the explicit
rule.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

lemma sqrt_le_poly (v : ℝ) :
    √(max (1 + v) 0) ≤ 1 + v / 2 - v ^ 2 / 8 + v ^ 3 / 16 + v ^ 4 := by
  have hp : 0 ≤ 1 + v / 2 - v ^ 2 / 8 + v ^ 3 / 16 + v ^ 4 := by
    nlinarith [sq_nonneg (v ^ 2 + v / 32 - 1 / 4), sq_nonneg (v + 1 / 2), sq_nonneg v,
      sq_nonneg (v ^ 2)]
  refine Real.sqrt_le_iff.2 ⟨hp, max_le ?_ (sq_nonneg _)⟩
  have h1 : (1 + v / 2 - v ^ 2 / 8 + v ^ 3 / 16 + v ^ 4) ^ 2 - (1 + v) =
      v ^ 4 * (v ^ 4 + v ^ 3 / 8 - 63 / 256 * v ^ 2 + 63 / 64 * v + 133 / 64) := by ring
  have h2 : 0 ≤ v ^ 4 + v ^ 3 / 8 - 63 / 256 * v ^ 2 + 63 / 64 * v + 133 / 64 := by
    nlinarith [sq_nonneg (v ^ 2 + v / 16 - 1 / 2), sq_nonneg (v + 7 / 10), sq_nonneg v]
  have h3 : 0 ≤ v ^ 4 * (v ^ 4 + v ^ 3 / 8 - 63 / 256 * v ^ 2 + 63 / 64 * v + 133 / 64) :=
    mul_nonneg (by positivity) h2
  linarith

lemma integral_sqrt_le (m s : ℝ) :
    ∫ z, √(max (1 + (m + s * z)) 0) ∂gaussianReal 0 1 ≤
      1 + m / 2 - m ^ 2 / 8 + m ^ 3 / 16 + m ^ 4 +
        s ^ 2 * (-1 / 8 + 3 * m / 16 + 6 * m ^ 2) + s ^ 4 * mom4 := by
  rw [← integral_quartic (1 + m / 2 - m ^ 2 / 8 + m ^ 3 / 16 + m ^ 4)
    (s * (1 / 2 - m / 4 + 3 * m ^ 2 / 16 + 4 * m ^ 3)) _ (s ^ 3 * (1 / 16 + 4 * m)) (s ^ 4)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => Real.sqrt_nonneg _) ?_
    (ae_of_all _ fun z => (sqrt_le_poly _).trans (le_of_eq (by ring)))
  exact ((((Adm.const _).add (Adm.id.const_mul _)).add ((Adm.id.pow 2).const_mul _)).add
    ((Adm.id.pow 3).const_mul _)).add ((Adm.id.pow 4).const_mul _) |>.integrable

/-- The expected square root for mean `a - δ` and variance `v`. The hypothesis `hω` says that the
higher order terms are small. -/
lemma integral_sqrt_le' {a δ v M ω η s : ℝ} (hs : s ^ 2 = v) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 8)
    (hv' : v ≤ 1 / 8) (haM : a ^ 2 ≤ M ^ 2 * v) (haω : |a| ≤ ω)
    (hω : (M ^ 2 / 16 + 3 / 16) * ω + (8 * M ^ 2 + 12) * ω ^ 2 + mom4 * v ≤ η) :
    ∫ z, √(max (1 + (a - δ + s * z)) 0) ∂gaussianReal 0 1 ≤
      1 + a / 2 - δ / 4 - v / 8 + η * v := by
  have hv : 0 ≤ v := hs ▸ sq_nonneg s
  refine (integral_sqrt_le (a - δ) s).trans ?_
  have hs4 : s ^ 4 = v ^ 2 := by rw [← hs]; ring
  rw [hs, hs4]
  have ha0 := abs_nonneg a
  have hω0 : 0 ≤ ω := ha0.trans haω
  have hle := le_abs_self a
  have hsq : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  -- the cubic term
  have h1 : (a - δ) ^ 3 ≤ M ^ 2 * v * ω := by
    have h1 : (a - δ) ^ 3 ≤ |a| ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone (by linarith)
    have h2 : |a| ^ 3 = a ^ 2 * |a| := by rw [hsq]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul haM haω ha0 (by positivity))
  have h2 : (a - δ) * v ≤ ω * v := mul_le_mul_of_nonneg_right (by linarith) hv
  have ha2 : a ^ 2 ≤ ω ^ 2 := by rw [hsq]; gcongr
  -- the quartic term
  have h3 : (a - δ) ^ 4 ≤ 8 * (M ^ 2 * v * ω ^ 2) + δ / 64 := by
    have e1 : (a - δ) ^ 4 ≤ 8 * a ^ 4 + 8 * δ ^ 4 := by
      nlinarith [sq_nonneg (a + δ), sq_nonneg (a ^ 2 - δ ^ 2), sq_nonneg ((a + δ) ^ 2),
        sq_nonneg (a - δ), sq_nonneg (a * δ), sq_nonneg (a ^ 2 + δ ^ 2 - (a + δ) ^ 2),
        mul_nonneg (sq_nonneg (a - δ)) (sq_nonneg (a + δ)), sq_nonneg (a ^ 2 + δ ^ 2)]
    have e2 : a ^ 4 ≤ M ^ 2 * v * ω ^ 2 := by
      have : a ^ 4 = a ^ 2 * a ^ 2 := by ring
      rw [this]; exact mul_le_mul haM ha2 (sq_nonneg _) (by positivity)
    have e3 : δ ^ 4 ≤ δ / 512 := by
      have : δ ^ 3 ≤ (1 / 8) ^ 3 := by gcongr
      calc δ ^ 4 = δ ^ 3 * δ := by ring
        _ ≤ (1 / 8) ^ 3 * δ := by gcongr
        _ = _ := by ring
    linarith
  have h4 : (a - δ) ^ 2 * v ≤ 2 * (ω ^ 2 * v) + δ / 4 * v := by
    have e1 : (a - δ) ^ 2 ≤ 2 * ω ^ 2 + δ / 4 := by nlinarith [sq_nonneg (a + δ)]
    calc _ ≤ (2 * ω ^ 2 + δ / 4) * v := mul_le_mul_of_nonneg_right e1 hv
      _ = _ := by ring
  have h5 : δ / 4 * v ≤ δ / 32 := by nlinarith
  have h6 := mul_le_mul_of_nonneg_right hω hv
  have h7 : 0 ≤ (a - δ) ^ 2 := sq_nonneg _
  nlinarith

end BlackScholesAmericanPutSharpCalendar
