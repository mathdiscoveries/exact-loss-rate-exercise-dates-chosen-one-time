/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.PresetTerms

/-!
# Dates fixed in advance: the lower bound `c / k`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

/-- Lower bound for the sum of the terms: gaps shorter than `hs` lose at most `hs` each. -/
lemma le_gapSum {hs z₀ T c₀ A m x : ℝ} (hs0 : 0 < hs) (hm : 0 ≤ m) (hcT : c₀ ≤ T)
    (hterm : ∀ a h, 0 ≤ a → a ≤ c₀ → hs ≤ h → a + h ≤ T → A ≤ a + h →
      m * h ≤ gapTerm r σ K hs z₀ (T - c₀) (T - a) a h x)
    (l : List ℝ) (hl : ∀ h ∈ l, 0 ≤ h) (a : ℝ) (ha : 0 ≤ a) (hsum : a + l.sum = T) :
    m * (max (c₀ - max a A) 0 - hs * l.length) ≤
      gapSum r σ K hs z₀ (T - c₀) l (T - a) a x := by
  induction l generalizing a with
  | nil =>
    simp only [List.sum_nil, add_zero] at hsum
    have : c₀ - max a A ≤ 0 := by linarith [le_max_left a A]
    simp [gapSum, max_eq_right this]
  | cons h l ih =>
    have hh := hl h (by simp)
    have hl' : ∀ g ∈ l, 0 ≤ g := fun g hg => hl g (by simp [hg])
    have hls : 0 ≤ l.sum := List.sum_nonneg hl'
    rw [List.sum_cons] at hsum
    have h1 := ih hl' (a + h) (by linarith) (by linarith)
    have e : T - a - h = T - (a + h) := by ring
    rw [gapSum, e]
    have h2 : m * (max (c₀ - max a A) 0 - max (c₀ - max (a + h) A) 0 - hs) ≤
        gapTerm r σ K hs z₀ (T - c₀) (T - a) a h x := by
      have h0 := gapTerm_nonneg (r := r) (σ := σ) (K := K) (z₀ := z₀) (t₀ := T - c₀) hs0
        (T - a) a h x
      have hd : max (c₀ - max a A) 0 - max (c₀ - max (a + h) A) 0 ≤ h := by
        have h3 : max (a + h) A ≤ max a A + h :=
          max_le (by linarith [le_max_left a A]) (by linarith [le_max_right a A])
        have h4 : max (c₀ - max a A) 0 ≤ max (c₀ - max (a + h) A) 0 + h :=
          max_le (by linarith [le_max_left (c₀ - max (a + h) A) 0])
            (by linarith [le_max_right (c₀ - max (a + h) A) 0])
        linarith
      rcases lt_or_ge h hs with h5 | h5
      · exact (mul_nonpos_of_nonneg_of_nonpos hm (by linarith)).trans h0
      rcases lt_or_ge c₀ a with h6 | h6
      · have h7 : max (c₀ - max a A) 0 = 0 := max_eq_right (by linarith [le_max_left a A])
        have h8 := le_max_right (c₀ - max (a + h) A) 0
        exact (mul_nonpos_of_nonneg_of_nonpos hm (by linarith)).trans h0
      rcases lt_or_ge (a + h) A with h9 | h9
      · rw [max_eq_right h9.le, max_eq_right (by linarith : a ≤ A)]
        exact (mul_nonpos_of_nonneg_of_nonpos hm (by linarith)).trans h0
      · refine le_trans ?_ (hterm a h ha h6 h5 (by linarith) h9)
        exact mul_le_mul_of_nonneg_left (by linarith) hm
    have e2 : ((h :: l).length : ℝ) = l.length + 1 := by simp
    rw [e2]
    calc _ = m * (max (c₀ - max a A) 0 - max (c₀ - max (a + h) A) 0 - hs) +
          m * (max (c₀ - max (a + h) A) 0 - hs * l.length) := by ring
      _ ≤ _ := add_le_add h2 h1

/-- The common constant in the comparison. -/
lemma exists_preset_const (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T : ℝ} (hT : 0 < T) :
    ∃ c : ℝ, 0 < c ∧ ∀ hs t₀ : ℝ, 0 < hs → 0 < t₀ → ∀ l : List ℝ, (∀ h ∈ l, 0 ≤ h) → l.sum ≤ T →
      ∀ x, c * hs * gapSum r σ K hs √hs t₀ l l.sum 0 x ≤ val r σ K l.sum x - Pre r σ K l x := by
  obtain ⟨c₁, hc₁, h1⟩ := gapTerm_le_cost hr hσ hK hT
  set Z := Real.log K / σ - bd r σ K T with hZ
  have hZ0 : 0 < Z := sub_pos.2 (bd_lt hr hσ hK hT)
  set E := Real.exp (|drift r σ| * Z) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hG := growC_pos (σ := σ) hr hK hZ0.le
  set G := growC r σ K Z with hGdef
  set c := min c₁ (G / (576 * E)) with hc
  have hc0 : 0 < c := lt_min hc₁ (by positivity)
  refine ⟨c, hc0, fun hs t₀ hs0 ht₀ l hl hlT x => ?_⟩
  refine gapSum_le_loss hr hσ hK hs0 (by positivity) ?_ ?_ l hl hlT x
  · intro t h x hh hht htT
    refine le_trans ?_ (h1 hs t₀ t h x hs0 hh hht htT)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hs0.le)
      (gapTerm_nonneg hs0 _ _ _ _)
  · intro l hl hlT x hx
    have hexc := exc_nonneg (σ := σ) hr.le hK.le l.sum x
    have hxK : x < Real.log K / σ := by
      rw [lt_div_iff₀ hσ, Real.lt_log_iff_exp_lt hK]
      unfold pay at hx
      rcases lt_max_iff.1 hx with h | h
      · rw [mul_comm]; linarith
      · exact absurd h (lt_irrefl _)
    -- short time to go: no term counts
    have hzero : ∀ (l : List ℝ), (∀ h ∈ l, 0 ≤ h) → ∀ t a, t < t₀ →
        gapSum r σ K hs √hs t₀ l t a x = 0 := by
      intro l
      induction l with
      | nil => intro _ t a _; rfl
      | cons h l ih =>
        intro hl t a ht
        have hh := hl h (by simp)
        rw [gapSum, ih (fun g hg => hl g (by simp [hg])) _ _ (by linarith)]
        unfold gapTerm
        rw [ite_eq_right (fun hc => absurd hc.2 (not_le.2 ht)), add_zero]
    rcases lt_or_ge l.sum t₀ with ht | ht
    · rw [hzero l hl _ _ ht, mul_zero]; exact hexc
    set z := x - bd r σ K l.sum with hz
    rcases le_or_gt z √hs with hz1 | hz1
    · -- no term counts below the shifted boundary
      have hzero2 : ∀ (l : List ℝ), (∀ h ∈ l, 0 ≤ h) → ∀ t a, 0 ≤ a → x - bd r σ K t ≤ √hs →
          gapSum r σ K hs √hs t₀ l t a x = 0 := by
        intro l
        induction l with
        | nil => intro _ t a _ _; rfl
        | cons h l ih =>
          intro hl t a ha ht
          have hh := hl h (by simp)
          have hbd := antitone_bd hr hσ hK (show t - h ≤ t by linarith)
          rw [gapSum, ih (fun g hg => hl g (by simp [hg])) _ _ (by linarith) (by linarith)]
          unfold gapTerm
          split_ifs with hc
          · have hu : 0 ≤ a + h / 16 := by linarith
            have : heatV (drift r σ) r (a + h / 16) (x - (bd r σ K t + √hs)) ≤ 0 := by
              unfold heatV
              exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
                (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
                  (heatW_nonpos hu (by linarith)))
            rw [max_eq_right this]; simp
          · simp
      rw [hzero2 l hl _ _ le_rfl hz1, mul_zero]; exact hexc
    · have hsh : 0 < √hs := Real.sqrt_pos.2 hs0
      have hz0 : 0 < z := hsh.trans hz1
      have hzZ : z ≤ Z := by
        have := antitone_bd hr hσ hK hlT
        linarith
      have hhz : hs ≤ z ^ 2 := by
        have := pow_le_pow_left₀ hsh.le hz1.le 2
        rwa [Real.sq_sqrt hs0.le] at this
      have h2 := gapSum_le_phi (z₀ := √hs) (t₀ := t₀) hr hσ hK hs0 hsh.le hz0 l hl l.sum 0 le_rfl
        (le_refl z)
      have h3 := gapPhi_nonneg hs0 hz0 (le_refl (0 : ℝ))
      have h4 : gapSum r σ K hs √hs t₀ l l.sum 0 x ≤ E * (144 * z ^ 2 / hs) := by
        refine h2.trans (mul_le_mul ?_ ?_ (by linarith [gapPhi_le (a := 0) hs0 hz0]) hE0.le)
        · rw [hE]; gcongr
        · have : 128 ≤ 128 * z ^ 2 / hs := by rw [le_div_iff₀ hs0]; linarith
          have e : 144 * z ^ 2 / hs = 16 * z ^ 2 / hs + 128 * z ^ 2 / hs := by ring
          linarith
      have h5 := exc_growth_bd (L := z / 2) (x := x) hr hσ hK (ht₀.trans_le ht) (by linarith)
        (by linarith)
      have h6 : G ≤ growC r σ K (z / 2) := growC_anti hr hK (by linarith) (by linarith)
      calc c * hs * gapSum r σ K hs √hs t₀ l l.sum 0 x ≤
          G / (576 * E) * hs * (E * (144 * z ^ 2 / hs)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) hs0.le) h4
              (gapSum_nonneg hs0 _ _ _ _) (by positivity)
        _ = G * (z / 2) ^ 2 := by field_simp; ring
        _ ≤ growC r σ K (z / 2) * (z / 2) ^ 2 := by gcongr
        _ ≤ _ := h5

/-- **The lower bound for dates fixed in advance.** Above the boundary, any `k ≥ 1` gaps of total
length `T` lose at least `c / k`. -/
theorem exists_preset_lower (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T : ℝ} (hT : 0 < T) {x : ℝ}
    (hx : bd r σ K T < x) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : List ℝ, l ≠ [] → (∀ h ∈ l, 0 ≤ h) → l.sum = T →
      c / l.length ≤ val r σ K T x - Pre r σ K l x := by
  obtain ⟨c, hc, h1⟩ := exists_preset_const hr hσ hK hT
  set y := x - bd r σ K T with hy
  have hy0 : 0 < y := sub_pos.2 hx
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 ((continuous_bd hr hσ hK).continuousAt (x := T)) (y / 4)
    (by linarith : 0 < y / 4)
  obtain ⟨c₀, hc₀, hc₀δ, hc₀T, hc₀y⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < δ ∧ c₀ ≤ T / 2 ∧ c₀ ≤ y ^ 2 / 4 :=
    ⟨min (δ / 2) (min (T / 2) (y ^ 2 / 4)), by positivity,
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Real.exp (-((r + drift r σ ^ 2 / 2) * T)) *
    (Real.exp (-(|drift r σ| * y)) * (y / 2 * (T * √T)⁻¹ *
      Real.exp (-(y ^ 2 / (2 * (c₀ / 64)))))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    have := Real.sqrt_pos.2 hT
    rw [hm]; positivity
  refine ⟨c * (c₀ / 4) * m * (c₀ / 4), by positivity, fun l hne hl hsum => ?_⟩
  have hk1 : (1 : ℝ) ≤ l.length := by exact_mod_cast List.length_pos_iff.2 hne
  have hk0 : (0 : ℝ) < l.length := by linarith
  obtain ⟨hs, hhs⟩ : ∃ hs, hs = c₀ / (4 * l.length) := ⟨_, rfl⟩
  have hs0 : 0 < hs := by rw [hhs]; positivity
  have hsk : hs * l.length = c₀ / 4 := by rw [hhs]; field_simp
  have hsc : hs ≤ c₀ / 4 := by nlinarith
  have hsy : √hs ≤ y / 4 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h3 := h1 hs (T - c₀) hs0 (by linarith) l hl hsum.le x
  have h4 := le_gapSum (r := r) (σ := σ) (K := K) (z₀ := √hs) (T := T) (c₀ := c₀)
    (A := 17 * c₀ / 64) (m := m) (x := x) hs0 hm0.le (by linarith) ?_ l hl 0 le_rfl
    (by rw [hsum]; ring)
  · rw [hsk, sub_zero] at h4
    rw [hsum] at h3
    have h5 : max 0 (17 * c₀ / 64) = 17 * c₀ / 64 := max_eq_right (by positivity)
    have h6 : c₀ / 4 ≤ max (c₀ - max 0 (17 * c₀ / 64)) 0 - c₀ / 4 := by
      rw [h5]; linarith [le_max_left (c₀ - 17 * c₀ / 64) 0]
    have h7 : m * (c₀ / 4) ≤ gapSum r σ K hs √hs (T - c₀) l T 0 x :=
      (mul_le_mul_of_nonneg_left h6 hm0.le).trans h4
    refine le_trans ?_ h3
    calc c * (c₀ / 4) * m * (c₀ / 4) / l.length = c * hs * (m * (c₀ / 4)) := by
          rw [hhs]; field_simp
      _ ≤ _ := by gcongr
  · intro a h ha hac hsh hahT hAa
    unfold gapTerm
    rw [ite_eq_left ⟨hsh, by linarith⟩, mul_comm]
    have hh : 0 < h := hs0.trans_le hsh
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) hh.le
    have hb1 : bd r σ K (T - a) < bd r σ K T + y / 4 := by
      have h5 := h2 (x := T - a) (by
        rw [Real.dist_eq, show T - a - T = -a by ring, abs_neg, abs_of_nonneg ha]; linarith)
      rw [Real.dist_eq] at h5
      linarith [(abs_lt.1 h5).2]
    have hb2 := antitone_bd hr hσ hK (show T - a ≤ T by linarith)
    rw [hm]
    have hsq := Real.sqrt_nonneg hs
    refine le_heatV (drift r σ) hr.le (by linarith) ?_ (by linarith) (by linarith) (by linarith)
      (by linarith)
    linarith

end BlackScholesAmericanPutSharpCalendar
