/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.PresetValue

/-!
# Dates fixed in advance: the estimates for one gap

A gap of length `h ≥ hs` costs at least a multiple of `hs` times its term, and the sum of all terms is
bounded by a multiple of `z² / hs + 1`, where `z > 0` bounds the distance from the boundary. The multiple
grows with `z`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

lemma gapTerm_le_cost (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T : ℝ} (hT : 0 < T) :
    ∃ c : ℝ, 0 < c ∧ ∀ hs t₀ t h x : ℝ, 0 < hs → 0 ≤ h → h ≤ t → t ≤ T →
      c * hs * gapTerm r σ K hs √hs t₀ t 0 h x ≤ cost r σ K t h x := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = drift r σ := ⟨_, rfl⟩
  set C2 := 4 + |μ| * √T with hC2
  have hC20 : 0 ≤ C2 := by positivity
  have htc := tailC_pos
  set A := K * r * Real.exp (-(r * T)) * tailC * Real.exp (-((C2 + 1) ^ 2)) / 4 with hA
  have hA0 : 0 < A := by positivity
  set M := 32 * Real.exp (2 * μ ^ 2 * T) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨A / M, by positivity, fun hs t₀ t h x hs0 hh0 hht htT => ?_⟩
  unfold gapTerm
  split_ifs with hc
  swap
  · rw [mul_zero]; exact cost_nonneg hr.le hK.le hh0 hht x
  have hh : 0 < h := hs0.trans_le hc.1
  have hhT : h ≤ T := hht.trans htT
  set w := x - (bd r σ K t + √hs) with hw
  rcases le_or_gt w 0 with hw0 | hw0
  · have : heatV (drift r σ) r (0 + h / 16) w ≤ 0 := by
      unfold heatV
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (heatW_nonpos (by linarith) hw0))
    rw [max_eq_right this, mul_zero, mul_zero]
    exact cost_nonneg hr.le hK.le hh.le hht x
  set X := Real.exp (-(2 * w ^ 2 / h)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have h1 : h * max (heatV (drift r σ) r (0 + h / 16) w) 0 ≤ M * X := by
    have h2 := heatV_le μ r (by linarith : (0:ℝ) < 0 + h / 16) w
    have e1 : w ^ 2 / (8 * (0 + h / 16)) = 2 * w ^ 2 / h := by field_simp; ring
    rw [e1, ← hX] at h2
    have h3 : Real.exp (-(r * (0 + h / 16))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have h4 : Real.exp (2 * μ ^ 2 * (0 + h / 16)) ≤ Real.exp (2 * μ ^ 2 * T) := by
      gcongr; linarith
    have h5 : heatV μ r (0 + h / 16) w ≤ 2 * Real.exp (2 * μ ^ 2 * T) / (0 + h / 16) * X := by
      refine h2.trans ((mul_le_of_le_one_left (by positivity) h3).trans ?_)
      gcongr
    have h6 : max (heatV μ r (0 + h / 16) w) 0 ≤
        2 * Real.exp (2 * μ ^ 2 * T) / (0 + h / 16) * X := max_le h5 (by positivity)
    rw [← hμ]
    calc h * max (heatV μ r (0 + h / 16) w) 0 ≤
        h * (2 * Real.exp (2 * μ ^ 2 * T) / (0 + h / 16) * X) := by gcongr
      _ = M * X := by rw [hM]; field_simp; ring
  have hsT : 0 < √T := Real.sqrt_pos.2 hT
  have h7 : A * h * X ≤ cost r σ K t h x := by
    have h8 := hitP_le_cost (r := r) (σ := σ) (K := K) (t := t) (h := h) (h' := h / 2)
      (β := bd r σ K t) (d := √h) (q := tailC * (X * Real.exp (-((C2 + 1) ^ 2)))) (x := x) hr hσ hK
      (by linarith) (by linarith) hht (Real.sqrt_pos.2 hh) (exc_bd hr hσ hK t) (by positivity) ?_
    · refine le_trans ?_ h8
      have h9 : Real.exp (-(r * T)) ≤ Real.exp (-(r * h)) := by gcongr
      calc A * h * X = K * r * Real.exp (-(r * T)) * (h - h / 2) *
            (tailC * (X * Real.exp (-((C2 + 1) ^ 2)))) / 2 := by rw [hA]; ring
        _ ≤ _ := by gcongr; linarith
    · intro u hu1 hu2
      have hu0 : 0 < u := by linarith
      have hsu : 0 < √u := Real.sqrt_pos.2 hu0
      have hsu2 : √u ^ 2 = u := Real.sq_sqrt hu0.le
      rw [← hμ]
      have hsh : √h ≤ 2 * √u := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      have hshs : √hs ≤ 2 * √u := (Real.sqrt_le_sqrt hc.1).trans hsh
      have hsuT : √u ≤ √T := Real.sqrt_le_sqrt (hu2.trans hhT)
      refine le_trans ?_ (le_hitP (a := w / √u + C2) (by positivity) ?_)
      · refine mul_le_mul_of_nonneg_left ?_ htc.le
        rw [hX, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h10 : (w / √u) ^ 2 ≤ 2 * w ^ 2 / h := by
          rw [div_pow, hsu2, div_le_div_iff₀ hu0 hh]
          nlinarith [sq_nonneg w]
        nlinarith [sq_nonneg (w / √u - (C2 + 1))]
      · have e2 : (w / √u + C2) * √u = w + C2 * √u := by field_simp
        rw [e2]
        have h11 : μ * u ≤ |μ| * √T * √u := by
          calc μ * u ≤ |μ| * u := by gcongr; exact le_abs_self μ
            _ = |μ| * (√u * √u) := by rw [Real.mul_self_sqrt hu0.le]
            _ ≤ |μ| * (√T * √u) := by gcongr
            _ = _ := by ring
        have e3 : C2 * √u = 4 * √u + |μ| * √T * √u := by rw [hC2]; ring
        rw [e3]
        linarith
  refine le_trans ?_ h7
  calc A / M * hs * (h * max (heatV (drift r σ) r (0 + h / 16) w) 0) ≤ A / M * h * (M * X) := by
        gcongr
        exact hc.1
    _ = A * h * X := by field_simp

/-- The potential that bounds the sum of the terms. -/
def gapPhi (hs z a : ℝ) : ℝ :=
  if a ≤ z ^ 2 then 16 * a / hs else 16 * z ^ 2 / hs + (128 - 128 * z / √a)

lemma gapPhi_nonneg {hs z a : ℝ} (hs0 : 0 < hs) (hz : 0 < z) (ha : 0 ≤ a) : 0 ≤ gapPhi hs z a := by
  unfold gapPhi
  split_ifs with h
  · positivity
  · push Not at h
    have h1 : z ≤ √a := Real.le_sqrt_of_sq_le h.le
    have h2 : 128 * z / √a ≤ 128 := by
      rw [div_le_iff₀ (hz.trans_le h1)]; linarith
    have : 0 ≤ 16 * z ^ 2 / hs := by positivity
    linarith

lemma gapPhi_le {hs z a : ℝ} (hs0 : 0 < hs) (hz : 0 < z) :
    gapPhi hs z a ≤ 16 * z ^ 2 / hs + 128 := by
  unfold gapPhi
  split_ifs with h
  · have : 16 * a / hs ≤ 16 * z ^ 2 / hs := by gcongr
    linarith
  · have : 0 ≤ 128 * z / √a := by positivity
    linarith

lemma tail_step {z p q : ℝ} (hz : 0 < z) (hp : 0 < p) (hpq : p ≤ q) :
    (q ^ 2 - p ^ 2) * (64 * z / (q ^ 2 * q)) ≤ 128 * z / p - 128 * z / q := by
  have hq : 0 < q := hp.trans_le hpq
  have e : 128 * z / p - 128 * z / q - (q ^ 2 - p ^ 2) * (64 * z / (q ^ 2 * q)) =
      64 * z * (q - p) * (2 * q ^ 2 - p * (q + p)) / (p * q ^ 3) := by
    field_simp; ring
  have h1 : 0 ≤ 2 * q ^ 2 - p * (q + p) := by nlinarith
  have h2 : 0 ≤ q - p := by linarith
  have : 0 ≤ 64 * z * (q - p) * (2 * q ^ 2 - p * (q + p)) / (p * q ^ 3) := by positivity
  linarith

lemma gapPhi_step {hs z a h H : ℝ} (hz : 0 < z) (hh : 0 ≤ h)
    (h1 : H ≤ 16 / hs) (h2 : 0 < a + h → H ≤ 64 * z / ((a + h) * √(a + h))) :
    h * H ≤ gapPhi hs z (a + h) - gapPhi hs z a := by
  have hz2 : 0 < z ^ 2 := by positivity
  have hsz : √(z ^ 2) = z := Real.sqrt_sq hz.le
  unfold gapPhi
  split_ifs with h3 h4 h4
  · calc h * H ≤ h * (16 / hs) := by gcongr
      _ = _ := by ring
  · linarith
  · push Not at h3
    have hah : 0 < a + h := hz2.trans h3
    have h5 := h2 hah
    set q := √(a + h) with hq
    have hq2 : q ^ 2 = a + h := Real.sq_sqrt hah.le
    have hzq : z ≤ q := Real.le_sqrt_of_sq_le h3.le
    have h6 := tail_step hz hz hzq
    rw [hq2] at h6
    have h7 : (a + h - z ^ 2) * H ≤ (a + h - z ^ 2) * (64 * z / ((a + h) * q)) :=
      mul_le_mul_of_nonneg_left h5 (by linarith)
    have h8 : (z ^ 2 - a) * H ≤ (z ^ 2 - a) * (16 / hs) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have e1 : 128 * z / z = 128 := by field_simp
    rw [e1] at h6
    have e2 : (z ^ 2 - a) * (16 / hs) = 16 * z ^ 2 / hs - 16 * a / hs := by ring
    linarith
  · push Not at h3 h4
    have ha0 : 0 < a := hz2.trans h4
    have hah : 0 < a + h := by linarith
    have h6 := tail_step (z := z) (p := √a) (q := √(a + h)) hz (Real.sqrt_pos.2 ha0)
      (Real.sqrt_le_sqrt (by linarith))
    rw [Real.sq_sqrt ha0.le, Real.sq_sqrt hah.le] at h6
    have h7 := mul_le_mul_of_nonneg_left (h2 hah) hh
    have e1 : a + h - a = h := by ring
    rw [e1] at h6
    linarith

/-- The sum of the terms seen from a point at distance at most `z` above the boundary. -/
lemma gapSum_le_phi (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {hs z₀ t₀ x z : ℝ} (hs0 : 0 < hs)
    (hz₀ : 0 ≤ z₀) (hz : 0 < z) (l : List ℝ) (hl : ∀ h ∈ l, 0 ≤ h) (t a : ℝ) (ha : 0 ≤ a)
    (hx : x - bd r σ K t ≤ z) :
    gapSum r σ K hs z₀ t₀ l t a x ≤
      Real.exp (|drift r σ| * z) * (16 * z ^ 2 / hs + 128 - gapPhi hs z a) := by
  have hE : 0 < Real.exp (|drift r σ| * z) := Real.exp_pos _
  induction l generalizing t a with
  | nil =>
    exact mul_nonneg hE.le (sub_nonneg.2 (gapPhi_le hs0 hz))
  | cons h l ih =>
    have hh := hl h (by simp)
    have hbd := antitone_bd hr hσ hK (show t - h ≤ t by linarith)
    have h1 := ih (fun g hg => hl g (by simp [hg])) (t - h) (a + h) (by linarith) (by linarith)
    have h2 : gapTerm r σ K hs z₀ t₀ t a h x ≤
        Real.exp (|drift r σ| * z) * (gapPhi hs z (a + h) - gapPhi hs z a) := by
      unfold gapTerm
      split_ifs with hc
      swap
      · have h3 := gapPhi_step (hs := hs) (a := a) (H := 0) hz hh (by positivity) fun _ => by positivity
        exact mul_nonneg hE.le (by linarith)
      have hh0 : 0 < h := hs0.trans_le hc.1
      set w := x - (bd r σ K t + z₀) with hw
      have hwz : w ≤ z := by linarith
      have hu : 0 < a + h / 16 := by linarith
      have hah : 0 < a + h := by linarith
      obtain ⟨H, hH⟩ : ∃ H, H = max (heatW (a + h / 16) w) 0 := ⟨_, rfl⟩
      have h3 : max (heatV (drift r σ) r (a + h / 16) w) 0 ≤ Real.exp (|drift r σ| * z) * H := by
        rcases le_or_gt w 0 with hw0 | hw0
        · have : heatV (drift r σ) r (a + h / 16) w ≤ 0 := by
            unfold heatV
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
              (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (heatW_nonpos hu.le hw0))
          rw [max_eq_right this]
          exact mul_nonneg hE.le (hH ▸ le_max_right _ _)
        · have h4 := heatW_nonneg hu.le hw0.le
          rw [hH, max_eq_left h4]
          refine max_le ?_ (by positivity)
          unfold heatV
          have h5 : Real.exp (-((r + drift r σ ^ 2 / 2) * (a + h / 16))) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ (r + drift r σ ^ 2 / 2) * (a + h / 16) := by positivity
            linarith
          have h6 : Real.exp (-drift r σ * w) ≤ Real.exp (|drift r σ| * z) := by
            refine Real.exp_le_exp.2 ?_
            calc -drift r σ * w ≤ |drift r σ| * w := by
                  gcongr; exact neg_le_abs _
              _ ≤ _ := by gcongr
          refine (mul_le_of_le_one_left (by positivity) h5).trans ?_
          gcongr
      have hH1 : H ≤ 16 / hs := by
        rw [hH]
        refine max_le ((heatW_le hu).trans ?_) (by positivity)
        rw [inv_eq_one_div, div_le_div_iff₀ hu hs0]
        linarith [hc.1]
      have hH2 : 0 < a + h → H ≤ 64 * z / ((a + h) * √(a + h)) := by
        intro _
        rw [hH]
        refine max_le ?_ (by positivity)
        rcases le_or_gt w 0 with hw0 | hw0
        · exact (heatW_nonpos hu.le hw0).trans (by positivity)
        have h16 : (a + h) / 16 ≤ a + h / 16 := by linarith
        have hs16 : √(a + h) / 4 ≤ √(a + h / 16) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [div_pow, Real.sq_sqrt hah.le]; linarith
        have hsah : 0 < √(a + h) := Real.sqrt_pos.2 hah
        have h7 : (a + h) * √(a + h) / 64 ≤ (a + h / 16) * √(a + h / 16) := by
          calc (a + h) * √(a + h) / 64 = (a + h) / 16 * (√(a + h) / 4) := by ring
            _ ≤ _ := by gcongr
        unfold heatW
        have h8 : Real.exp (-(w ^ 2 / (2 * (a + h / 16)))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ w ^ 2 / (2 * (a + h / 16)) := by positivity
          linarith
        calc w * ((a + h / 16) * √(a + h / 16))⁻¹ * Real.exp (-(w ^ 2 / (2 * (a + h / 16)))) ≤
            w * ((a + h / 16) * √(a + h / 16))⁻¹ := mul_le_of_le_one_right (by positivity) h8
          _ ≤ z * ((a + h) * √(a + h) / 64)⁻¹ := by gcongr
          _ = _ := by field_simp
      calc h * max (heatV (drift r σ) r (a + h / 16) w) 0 ≤
          h * (Real.exp (|drift r σ| * z) * H) := by gcongr
        _ = Real.exp (|drift r σ| * z) * (h * H) := by ring
        _ ≤ _ := by gcongr; exact gapPhi_step hz hh hH1 hH2
    rw [gapSum]
    calc _ ≤ Real.exp (|drift r σ| * z) * (gapPhi hs z (a + h) - gapPhi hs z a) +
        Real.exp (|drift r σ| * z) * (16 * z ^ 2 / hs + 128 - gapPhi hs z (a + h)) :=
          add_le_add h2 h1
      _ = _ := by ring

end BlackScholesAmericanPutSharpCalendar
