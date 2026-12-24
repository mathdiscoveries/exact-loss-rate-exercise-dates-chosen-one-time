/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.UpperStep

/-!
# The explicit rule contracts the distance to the boundary

Let `r, σ, K > 0`, `C ≥ 0`, `0 < η ≤ 1 / 16`, `0 < ζ ≤ 1 / 8` and `β₀ ≥ (drift r σ)² / (8 η)`, and let `ξ > 0` be
small in terms of `r`, `σ`, `ζ`, `η` and the horizon `T`. Start one gap of the rule at time to go `t ≤ T` and at
distance `y > 0` above the boundary. The discounted transition over the gap of `rootMaj`, the square-root
bound cut off at the value, is at most `1 - (1 / 8 - 2 η) ξ` times `C e^{β₀ t} √y`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

/-- The transition of `rootMaj` in scaled variables. -/
lemma evo_rootMaj_le (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {β₀ C t h x : ℝ} (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hx : bd r σ K t < x) :
    𝓔 h (rootMaj r σ K β₀ C (t - h)) x ≤
      C * Real.exp (β₀ * (t - h)) * √(x - bd r σ K t) *
        ∫ z, √(max (1 + (drift r σ * h / (x - bd r σ K t) -
          (bd r σ K (t - h) - bd r σ K t) / (x - bd r σ K t) +
            √h / (x - bd r σ K t) * z)) 0) ∂gaussianReal 0 1 := by
  set y := x - bd r σ K t with hy
  have hy0 : 0 < y := sub_pos.2 hx
  set μ := drift r σ with hμ
  set δ := (bd r σ K (t - h) - bd r σ K t) / y with hδ
  set a := μ * h / y with ha
  set s := √h / y with hs
  have e0 : ∀ z, rootMaj r σ K β₀ C (t - h) (x + μ * h + √h * z) ≤
      C * Real.exp (β₀ * (t - h)) * √y * √(max (1 + (a - δ + s * z)) 0) := by
    intro z
    refine (min_le_right _ _).trans (le_of_eq ?_)
    have e1 : x + μ * h + √h * z - bd r σ K (t - h) = y * (1 + (a - δ + s * z)) := by
      rw [ha, hδ, hs, hy]; field_simp; ring
    have e2 : max (y * (1 + (a - δ + s * z))) 0 = y * max (1 + (a - δ + s * z)) 0 := by
      rw [mul_max_of_nonneg _ _ hy0.le, mul_zero]
    rw [e1, e2, Real.sqrt_mul hy0.le]; ring
  have hint : Integrable (fun z => √(max (1 + (a - δ + s * z)) 0)) (gaussianReal 0 1) := by
    have : Adm fun z : ℝ => 1 + |1 + (a - δ + s * z)| :=
      (Adm.const 1).add ((Adm.id.mono (g := fun x => |x|) (by fun_prop) (by simp)).comp_affine
        (1 + (a - δ)) s |>.mono (by fun_prop) fun z => by ring_nf; exact le_rfl)
    refine (this.mono (by fun_prop) fun z => ?_).integrable
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, max_le ?_ (sq_nonneg _)⟩
    have := le_abs_self (1 + (a - δ + s * z))
    nlinarith [abs_nonneg (1 + (a - δ + s * z))]
  rw [← integral_const_mul]
  refine (mul_le_of_le_one_left (integral_nonneg fun _ =>
    rootMaj_nonneg hr.le hK.le hC _ _ _) (Real.exp_le_one_iff.2
      (by nlinarith [mul_nonneg hr.le hh]))).trans ?_
  exact integral_mono ((adm_rootMaj hr hσ hK hC _ _).integrable_affine _ _)
    (hint.const_mul _) e0

lemma weight_le {β h t w : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (hw : w ≤ 1 / 2) :
    Real.exp (β * (t - h)) * (1 + β / 2 * h - w) ≤ Real.exp (β * t) * (1 - w) := by
  have e1 : Real.exp (β * t) = Real.exp (β * (t - h)) * Real.exp (β * h) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have e2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (β * h))
    (by linarith : 0 ≤ 1 - w)
  have e3 : 0 ≤ β * h * (1 / 2 - w) := mul_nonneg (mul_nonneg hβ hh) (by linarith)
  linarith

lemma scalar_variance {u η ξ δ : ℝ} (hη : 0 < η) (hξ : 0 < ξ) (hδ : 0 ≤ δ) :
    1 + u * ξ / 2 - δ / 4 - ξ / 8 + η * ξ ≤
      1 + u ^ 2 / (16 * η) * ξ - (1 / 8 - 2 * η) * ξ := by
  have e1 : u / 2 ≤ η + u ^ 2 / (16 * η) := by
    have e0 : 0 ≤ (4 * η - u) ^ 2 / (16 * η) := by positivity
    have e2 : (4 * η - u) ^ 2 / (16 * η) = η - u / 2 + u ^ 2 / (16 * η) := by
      field_simp; ring
    linarith
  have e4 := mul_le_mul_of_nonneg_right e1 hξ.le
  linarith

lemma scalar_boundary {a ζ η ξ v b : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) (hξ : 0 ≤ ξ)
    (hξζ : ξ ≤ ζ) (hv : 0 ≤ v) (ha : a ≤ ζ / 4) (hb : 0 ≤ b) :
    1 + a / 2 - ζ / 4 - v / 8 + η * v ≤ 1 + b - (1 / 8 - 2 * η) * ξ := by
  have e1 : η * v ≤ 1 / 16 * v := mul_le_mul_of_nonneg_right hη' hv
  have e2 : 0 ≤ η * ξ := mul_nonneg hη.le hξ
  linarith

/-- The discounted transition of `rootMaj` over a gap of the rule is at most `1 - (1 / 8 - 2 η) ξ` times
the square-root bound at the start of the gap. -/
lemma rule_contract (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T ζ ξ η β₀ C t h x : ℝ}
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1 / 8) (hξ : 0 < ξ) (hξζ : ξ ≤ ζ) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (hβ : drift r σ ^ 2 / (8 * η) ≤ β₀) (hC : 0 ≤ C)
    (hω : |drift r σ| * √T * √ξ ≤ ζ / 4)
    (hsm : ((|drift r σ| * √T) ^ 2 / 16 + 3 / 16) * (|drift r σ| * √T * √ξ) +
      (8 * (|drift r σ| * √T) ^ 2 + 12) * (|drift r σ| * √T * √ξ) ^ 2 + mom4 * ξ ≤ η)
    (htT : t ≤ T) (hh : 0 ≤ h) (hht : h ≤ t) (hx : bd r σ K t < x)
    (hhξ : h ≤ ξ * (x - bd r σ K t) ^ 2)
    (hbd : bd r σ K (t - h) - bd r σ K t ≤ ζ * (x - bd r σ K t))
    (hmax : h = t ∨ h = ξ * (x - bd r σ K t) ^ 2 ∨
      bd r σ K (t - h) - bd r σ K t = ζ * (x - bd r σ K t)) :
    𝓔 h (rootMaj r σ K β₀ C (t - h)) x ≤
      C * Real.exp (β₀ * t) * (1 - (1 / 8 - 2 * η) * ξ) *
        √(x - bd r σ K t) := by
  set y := x - bd r σ K t with hy
  set μ := drift r σ with hμ
  have hβ0 : 0 ≤ β₀ := le_trans (by positivity) hβ
  have hy0 : 0 < y := sub_pos.2 hx
  have hT0 : 0 ≤ T := hh.trans (hht.trans htT)
  have hw1 : (1 / 8 - 2 * η) * ξ ≤ 1 / 64 := by nlinarith
  have hw0 : 0 ≤ (1 / 8 - 2 * η) * ξ := mul_nonneg (by linarith) hξ.le
  have hrhs : 0 ≤ C * Real.exp (β₀ * t) * (1 - (1 / 8 - 2 * η) * ξ) * √y :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _)
  rcases hmax with hmax | hmax
  · -- the next date is the expiry
    subst hmax
    have : rootMaj r σ K β₀ C (h - h) = fun _ => 0 := by
      funext z; rw [sub_self]; exact rootMaj_zero hr hσ hK hC _ _
    rw [this, evo_const, mul_zero]; exact hrhs
  -- scaled quantities
  set δ := (bd r σ K (t - h) - bd r σ K t) / y with hδ
  set a := μ * h / y with ha
  set s := √h / y with hs
  set v := h / y ^ 2 with hv
  have hsv : s ^ 2 = v := by rw [hs, div_pow, Real.sq_sqrt hh]
  have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.2 (antitone_bd hr hσ hK (by linarith))) hy0.le
  have hδζ : δ ≤ ζ := (div_le_iff₀ hy0).2 hbd
  have hv0 : 0 ≤ v := by positivity
  have hvξ : v ≤ ξ := (div_le_iff₀ (by positivity)).2 hhξ
  set M := |μ| * √T with hM
  have hM2 : M ^ 2 = μ ^ 2 * T := by rw [hM, mul_pow, sq_abs, Real.sq_sqrt hT0]
  have haM : a ^ 2 ≤ M ^ 2 * v := by
    have : a ^ 2 = μ ^ 2 * h * v := by rw [ha, hv]; field_simp
    rw [this, hM2]
    have := hht.trans htT
    gcongr
  have hω0 : 0 ≤ M * √ξ := by positivity
  have haω : |a| ≤ M * √ξ := by
    refine abs_le_of_sq_le_sq ?_ hω0
    rw [mul_pow, Real.sq_sqrt hξ.le]
    exact haM.trans (by gcongr)
  have hexpect := integral_sqrt_le' (η := η) hsv hδ0 (hδζ.trans hζ') (hvξ.trans (hξζ.trans hζ'))
    haM haω (le_trans (by have := mom4_nonneg; gcongr) hsm)
  -- the drift is absorbed by the exponential factor
  have hbound : 1 + a / 2 - δ / 4 - v / 8 + η * v ≤
      1 + β₀ / 2 * h - (1 / 8 - 2 * η) * ξ := by
    have hβh : 0 ≤ β₀ / 2 * h := by positivity
    rcases hmax with hmax | hmax
    · have hvξ' : v = ξ := by rw [hv, hmax]; field_simp
      have haξ : a = μ * y * ξ := by rw [ha, hmax]; field_simp
      have e3 : (μ * y) ^ 2 / (16 * η) * ξ = μ ^ 2 / (8 * η) / 2 * h := by
        rw [hmax]; field_simp; ring
      have e4 : μ ^ 2 / (8 * η) / 2 * h ≤ β₀ / 2 * h := by gcongr
      have e5 := scalar_variance (u := μ * y) hη hξ hδ0
      rw [hvξ', haξ]
      linarith
    · have hδζ' : δ = ζ := by rw [hδ, hmax]; field_simp
      rw [hδζ']
      exact scalar_boundary hη hη' hξ.le hξζ hv0 ((le_abs_self a).trans (haω.trans hω)) hβh
  have hweight := weight_le (β := β₀) (t := t) (w := (1 / 8 - 2 * η) * ξ) (by positivity) hh
    (by linarith)
  have hroot := evo_rootMaj_le (β₀ := β₀) hr hσ hK hC hh (t := t) hx
  refine hroot.trans ?_
  have hpos : 0 ≤ C * √y := by positivity
  calc C * Real.exp (β₀ * (t - h)) * √y * ∫ z, √(max (1 + (a - δ + s * z)) 0) ∂gaussianReal 0 1
      ≤ C * Real.exp (β₀ * (t - h)) * √y * (1 + β₀ / 2 * h - (1 / 8 - 2 * η) * ξ) :=
        mul_le_mul_of_nonneg_left (hexpect.trans hbound) (by positivity)
    _ = C * √y * (Real.exp (β₀ * (t - h)) * (1 + β₀ / 2 * h - (1 / 8 - 2 * η) * ξ)) := by ring
    _ ≤ C * √y * (Real.exp (β₀ * t) * (1 - (1 / 8 - 2 * η) * ξ)) :=
        mul_le_mul_of_nonneg_left hweight hpos
    _ = _ := by ring

end BlackScholesAmericanPutSharpCalendar
