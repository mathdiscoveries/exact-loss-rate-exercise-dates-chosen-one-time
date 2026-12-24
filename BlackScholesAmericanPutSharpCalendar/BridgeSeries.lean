/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Triangle waves and the covariance of the Brownian bridge

The deterministic part of the Lévy-Ciesielski construction of Brownian motion. The triangle wave
`tri` has period one, and `bridgeCov` is the covariance of independent Brownian bridges on the unit
intervals. The dyadic recursion `bridgeCov_rec` sums the series of the construction.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- The triangle wave of period one, zero at the integers and one at the half-integers. -/
def tri (x : ℝ) : ℝ := 1 - |2 * Int.fract x - 1|

lemma tri_nonneg (x : ℝ) : 0 ≤ tri x := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  have : |2 * Int.fract x - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  unfold tri; linarith

lemma tri_le_one (x : ℝ) : tri x ≤ 1 := by
  have := abs_nonneg (2 * Int.fract x - 1)
  unfold tri; linarith

/-- The covariance of independent Brownian bridges on the intervals between integers. -/
def bridgeCov (x y : ℝ) : ℝ :=
  if ⌊x⌋ = ⌊y⌋ then min (Int.fract x) (Int.fract y) - Int.fract x * Int.fract y else 0

lemma abs_bridgeCov_le (x y : ℝ) : |bridgeCov x y| ≤ 1 := by
  unfold bridgeCov
  split_ifs
  · have a0 := Int.fract_nonneg x
    have a1 := (Int.fract_lt_one x).le
    have b0 := Int.fract_nonneg y
    have b1 := (Int.fract_lt_one y).le
    have h1 : Int.fract x * Int.fract y ≤ 1 := by nlinarith
    have h2 : 0 ≤ Int.fract x * Int.fract y := mul_nonneg a0 b0
    have h3 : 0 ≤ min (Int.fract x) (Int.fract y) := le_min a0 b0
    have h4 : min (Int.fract x) (Int.fract y) ≤ 1 := (min_le_left _ _).trans a1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

lemma floor_fract_two_mul (x : ℝ) :
    (Int.fract x < 1 / 2 ∧ ⌊2 * x⌋ = 2 * ⌊x⌋ ∧ Int.fract (2 * x) = 2 * Int.fract x) ∨
    (1 / 2 ≤ Int.fract x ∧ ⌊2 * x⌋ = 2 * ⌊x⌋ + 1 ∧
      Int.fract (2 * x) = 2 * Int.fract x - 1) := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have hx : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  rcases lt_or_ge (Int.fract x) (1 / 2) with h | h
  · left
    have hf : ⌊2 * x⌋ = 2 * ⌊x⌋ := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    refine ⟨h, hf, ?_⟩
    rw [Int.fract, hf]; push_cast; linarith
  · right
    have hf : ⌊2 * x⌋ = 2 * ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    refine ⟨h, hf, ?_⟩
    rw [Int.fract, hf]; push_cast; linarith

lemma tri_of_lt {x : ℝ} (h : Int.fract x < 1 / 2) : tri x = 2 * Int.fract x := by
  unfold tri; rw [abs_of_neg (by linarith)]; ring

lemma tri_of_ge {x : ℝ} (h : 1 / 2 ≤ Int.fract x) : tri x = 2 - 2 * Int.fract x := by
  unfold tri; rw [abs_of_nonneg (by linarith)]; ring

/-- One step of the dyadic refinement of the bridge covariance. -/
lemma bridgeCov_rec (x y : ℝ) :
    bridgeCov x y =
      (if ⌊x⌋ = ⌊y⌋ then tri x * tri y / 4 else 0) + bridgeCov (2 * x) (2 * y) / 2 := by
  have ha1 := Int.fract_lt_one x
  have hb1 := Int.fract_lt_one y
  unfold bridgeCov
  rcases floor_fract_two_mul x with ⟨hx, fx, gx⟩ | ⟨hx, fx, gx⟩ <;>
  rcases floor_fract_two_mul y with ⟨hy, fy, gy⟩ | ⟨hy, fy, gy⟩ <;>
  rw [fx, fy, gx, gy] <;>
  by_cases h : ⌊x⌋ = ⌊y⌋
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega), tri_of_lt hx, tri_of_lt hy,
      ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega)]; ring
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), tri_of_lt hx, tri_of_ge hy,
      min_eq_left (by linarith)]
    ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega)]; ring
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), tri_of_ge hx, tri_of_lt hy,
      min_eq_right (by linarith)]
    ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega)]; ring
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega), tri_of_ge hx, tri_of_ge hy, min_sub_sub_right,
      ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega)]; ring

/-- The covariance of level `n` of the series. -/
def levelCov (n : ℕ) (x y : ℝ) : ℝ :=
  if ⌊2 ^ n * x⌋ = ⌊2 ^ n * y⌋ then tri (2 ^ n * x) * tri (2 ^ n * y) / 4 * (1 / 2) ^ n else 0

lemma sum_levelCov (N : ℕ) (x y : ℝ) :
    ∑ n ∈ Finset.range N, levelCov n x y =
      bridgeCov x y - (1 / 2) ^ N * bridgeCov (2 ^ N * x) (2 ^ N * y) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, bridgeCov_rec (2 ^ N * x) (2 ^ N * y)]
    have e : ∀ z : ℝ, 2 * (2 ^ N * z) = 2 ^ (N + 1) * z := fun z => by ring
    rw [e, e]
    unfold levelCov
    split_ifs <;> ring

lemma tendsto_sum_levelCov (x y : ℝ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, levelCov n x y) atTop (𝓝 (bridgeCov x y)) := by
  simp_rw [sum_levelCov]
  have h : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N * bridgeCov (2 ^ N * x) (2 ^ N * y)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => (1 / 2 : ℝ) ^ N) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_bridgeCov_le _ _)
  simpa using tendsto_const_nhds.sub h

/-- A triangle wave with an arbitrary height on each unit interval is continuous. -/
lemma continuous_mul_tri (a : ℤ → ℝ) : Continuous fun x : ℝ => a ⌊x⌋ * tri x := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set m := ⌊x₀⌋ with hm
  have h1 : (m : ℝ) ≤ x₀ := Int.floor_le x₀
  have h2 : x₀ < m + 1 := Int.lt_floor_add_one x₀
  have hc : Continuous fun x : ℝ => a (m - 1) * max 0 (1 - |2 * (x - m) + 1|) +
      a m * max 0 (1 - |2 * (x - m) - 1|) := by fun_prop
  refine hc.continuousAt.congr ?_
  filter_upwards [Ioo_mem_nhds (show (m : ℝ) - 1 < x₀ by linarith) h2] with x hx
  rcases lt_or_ge x m with h | h
  · have hf : ⌊x⌋ = m - 1 := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨hx.1.le, by linarith⟩
    have hfr : Int.fract x = x - m + 1 := by rw [Int.fract, hf]; push_cast; ring
    have e1 : max 0 (1 - |2 * (x - m) - 1|) = 0 :=
      max_eq_left (by rw [abs_of_neg (by linarith)]; linarith)
    have e2 : 1 - |2 * (x - m) + 1| = tri x := by
      unfold tri; rw [hfr]; congr 2; ring
    simp only [e1, e2, hf, max_eq_right (tri_nonneg x)]; ring
  · have hf : ⌊x⌋ = m := by
      rw [Int.floor_eq_iff]; exact ⟨h, hx.2⟩
    have hfr : Int.fract x = x - m := by rw [Int.fract, hf]
    have e1 : max 0 (1 - |2 * (x - m) + 1|) = 0 :=
      max_eq_left (by rw [abs_of_nonneg (by linarith)]; linarith)
    have e2 : 1 - |2 * (x - m) - 1| = tri x := by
      unfold tri; rw [hfr]
    simp only [e1, e2, hf, max_eq_right (tri_nonneg x)]; ring

end BlackScholesAmericanPutSharpCalendar
