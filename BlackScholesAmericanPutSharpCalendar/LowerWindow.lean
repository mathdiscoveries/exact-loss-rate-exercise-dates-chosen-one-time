/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Boundary
public import BlackScholesAmericanPutSharpCalendar.OscContract
public import BlackScholesAmericanPutSharpCalendar.HeatKernel

/-!
# A lower bound for the loss that holds for every schedule

`lossN n t x` is the loss that remains with time to go `t` when `n` further dates can be picked.
Near the boundary it dominates multiples of the oscillating test functions of all scales in a window.
Farther back in time it dominates a nonnegative multiple of `heatPhi`, a heat kernel cut off below. The
function `heatPhi` is nonnegative, and it is at most its own discounted transition.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

/-- The least loss with time to go `t` and `n` further dates. -/
def lossN (r σ K : ℝ) (n : ℕ) (t x : ℝ) : ℝ := val r σ K t x - Dyn r σ K n t x

lemma lossN_nonneg (hr : 0 ≤ r) (hK : 0 ≤ K) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ lossN r σ K n t x := sub_nonneg.2 (dyn_le_val hr hK n ht x)

lemma adm_lossN (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (n : ℕ) (t : ℝ) :
    Adm (lossN r σ K n t) := (adm_val hr hσ hK t).sub (adm_dyn hK n t)

lemma cost_add_evo_lossN (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (n : ℕ) (t h x : ℝ) :
    cost r σ K t h x + 𝓔 h (lossN r σ K n (t - h)) x =
      val r σ K t x - 𝓔 h (Dyn r σ K n (t - h)) x := by
  unfold cost lossN
  rw [evo_sub (adm_val hr hσ hK _) (adm_dyn hK _ _)]; ring

/-- A lower bound for the loss follows from one for stopping now, needed only where the payoff is
positive, and one for each choice of the next date. -/
lemma le_lossN_succ (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) {n : ℕ} {t x A : ℝ} (ht : 0 ≤ t)
    (hpay : 0 < pay σ K x → A ≤ exc r σ K t x)
    (hstep : ∀ h, 0 ≤ h → h ≤ t →
      A ≤ cost r σ K t h x + 𝓔 h (lossN r σ K n (t - h)) x) : A ≤ lossN r σ K (n + 1) t x := by
  obtain ⟨h, hh, hht, he⟩ := exists_dyn_eq (r := r) (σ := σ) hK n ht x
  have h1 := hstep h hh hht
  rw [cost_add_evo_lossN hr hσ hK] at h1
  unfold lossN
  rw [he]
  rcases (pay_nonneg (σ := σ) (K := K) x).eq_or_lt with h0 | h0
  · rw [← h0, max_eq_right (evo_nonneg fun y => dyn_nonneg _ _ _)]; exact h1
  · have h2 := hpay h0
    have h3 : pay σ K x = K - Real.exp (σ * x) := by
      unfold pay at h0 ⊢
      rcases max_cases (K - Real.exp (σ * x)) 0 with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · rw [h] at h0; exact absurd h0 (lt_irrefl _)
    unfold exc at h2
    rcases max_cases (pay σ K x) (𝓔 h (Dyn r σ K n (t - h)) x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [h3]; exact h2
    · exact h1

lemma le_lossN_zero (hK : 0 ≤ K) {t x A : ℝ}
    (hpay : 0 < pay σ K x → A ≤ exc r σ K t x) (hstep : A ≤ cost r σ K t t x) :
    A ≤ lossN r σ K 0 t x := by
  have h1 : cost r σ K t t x = val r σ K t x - 𝓔 t (pay σ K) x := by
    unfold cost
    rw [sub_self]
    congr 2; funext y; exact val_zero hK y
  rw [h1] at hstep
  have hd : Dyn r σ K 0 t x = max (pay σ K x) (𝓔 t (pay σ K) x) := rfl
  unfold lossN
  rw [hd]
  rcases (pay_nonneg (σ := σ) (K := K) x).eq_or_lt with h0 | h0
  · rw [← h0, max_eq_right (evo_nonneg fun y => pay_nonneg _)]; exact hstep
  · have h2 := hpay h0
    have h3 : pay σ K x = K - Real.exp (σ * x) := by
      unfold pay at h0 ⊢
      rcases max_cases (K - Real.exp (σ * x)) 0 with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · rw [h] at h0; exact absurd h0 (lt_irrefl _)
    unfold exc at h2
    rcases max_cases (pay σ K x) (𝓔 t (pay σ K) x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [h3]; exact h2
    · exact hstep

/-- The size of the cost of a gap `ξ y²` started at distance `y` from the boundary. -/
def gapC (r K η ξ : ℝ) : ℝ :=
  K * r * Real.exp (-r) * η * ξ * tailC *
    Real.exp (-(((1 + 2 * η) / √((1 - η) * ξ) + 1) ^ 2 / 2)) / 2

/-- A gap of `ξ y²` or more costs at least `gapC ξ * y²`. -/
lemma cost_big (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {η ξ t h b x : ℝ} (hη : 0 < η)
    (hη1 : η < 1) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hb : exc r σ K t b = 0) (hx : b < x)
    (hx1 : x - b ≤ 1) (hμ : |drift r σ| * (x - b) ≤ η) (hhξ : ξ * (x - b) ^ 2 ≤ h) (hht : h ≤ t) :
    gapC r K η ξ * (x - b) ^ 2 ≤ cost r σ K t h x := by
  set y := x - b with hy
  have hy0 : 0 < y := sub_pos.2 hx
  set g := ξ * y ^ 2 with hg
  have hg0 : 0 < g := by positivity
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hx1
  have hg1 : g ≤ 1 := (mul_le_mul hξ1 hy2 (sq_nonneg _) zero_le_one).trans (one_mul 1).le
  refine le_trans ?_ (cost_mono hr.le hσ.le hK.le hg0.le hhξ hht x)
  set s := √((1 - η) * ξ) with hs
  have h1η : 0 < 1 - η := by linarith
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  set a := (1 + 2 * η) / s with ha
  have hq : ∀ u, (1 - η) * g ≤ u → u ≤ g →
      tailC * Real.exp (-((a + 1) ^ 2 / 2)) ≤ hitP (drift r σ) u (b - η * y) x := by
    intro u hu hug
    refine le_hitP (by positivity) ?_
    have e1 : s * y ≤ √u := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, hs, Real.sq_sqrt (by positivity), mul_assoc, ← hg]; exact hu
    have e2 : (1 + 2 * η) * y ≤ a * √u := by
      calc (1 + 2 * η) * y = a * (s * y) := by rw [ha]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by positivity)
    have hu0 : 0 ≤ u := le_trans (by positivity) hu
    have e3 : drift r σ * u ≤ η * y := by
      calc drift r σ * u ≤ |drift r σ| * u := mul_le_mul_of_nonneg_right (le_abs_self _) hu0
        _ ≤ |drift r σ| * g := mul_le_mul_of_nonneg_left hug (abs_nonneg _)
        _ ≤ |drift r σ| * (1 * y ^ 2) := by rw [hg]; gcongr
        _ = |drift r σ| * y * y := by ring
        _ ≤ η * y := mul_le_mul_of_nonneg_right hμ hy0.le
    have : x = b + y := by rw [hy]; ring
    rw [this]; linarith
  have h1 := hitP_le_cost (q := tailC * Real.exp (-((a + 1) ^ 2 / 2))) (t := t) (h := g)
    (h' := (1 - η) * g) (d := η * y) (x := x) hr hσ hK (by positivity) (by nlinarith)
    (hhξ.trans hht) (by positivity) hb (by have := tailC_pos; positivity) hq
  refine le_trans ?_ h1
  have h2 : Real.exp (-r) ≤ Real.exp (-(r * g)) := Real.exp_le_exp.2 (by nlinarith)
  have h3 : gapC r K η ξ * y ^ 2 =
      K * r * Real.exp (-r) * (η * g) * (tailC * Real.exp (-((a + 1) ^ 2 / 2))) / 2 := by
    rw [gapC, hg]; ring
  have h4 : g - (1 - η) * g = η * g := by ring
  have := tailC_pos
  rw [h3, h4]
  gcongr

lemma growC_anti (hr : 0 < r) (hK : 0 < K) {L L' : ℝ} (hL : 0 ≤ L) (hLL : L ≤ L') :
    growC r σ K L' ≤ growC r σ K L := by
  unfold growC; gcongr

/-- The assumptions of the window argument. The scales `a ∈ [a₁, a₂]` have supports inside
`[w, m]`, the `N` steps use a time window of length `N m²` before `t₀`, and the boundary moves by at
most `w / 2` in that window. -/
structure WindowData (r σ K θ η : ℝ) (N : ℕ) (t₀ a₁ a₂ w m : ℝ) (C ξ : ℕ → ℝ) : Prop where
  hθ : 0 < θ
  hη : 0 < η
  hη1 : η < 1
  a₁pos : 0 < a₁
  wpos : 0 < w
  hw : w ≤ a₁ * Real.exp (-(Real.pi / θ))
  hm : a₂ * Real.exp (Real.pi / θ) ≤ m
  mpos : 0 < m
  m1 : m ≤ 1
  hμ : |drift r σ| * m ≤ η
  contract : ∀ a y : ℝ, 0 < a → 0 < y → y ≤ m → ∀ (n : ℕ) (v : ℝ), 0 ≤ v → v ≤ ξ n →
    C (n + 1) * osc θ a y ≤ C n * evo (drift r σ) r (v * y ^ 2) (osc θ a) y
  htime : (N + 1) * m ^ 2 ≤ t₀
  hbd : ∀ t, t₀ - N * m ^ 2 ≤ t → t ≤ t₀ → bd r σ K t ≤ bd r σ K t₀ + w / 2
  Cpos : ∀ n, 0 ≤ C n
  Canti : ∀ n, C (n + 1) ≤ C n
  ξpos : ∀ n, 0 < ξ n
  ξ1 : ∀ n, ξ n ≤ 1
  hgap : ∀ n ≤ N, 2 * C n ≤ gapC r K η (ξ n) * w ^ 2
  hexc : 2 * C 0 ≤ growC r σ K 1 / 16 * w ^ 2

namespace WindowData

variable {θ η : ℝ} {N : ℕ} {t₀ a₁ a₂ w m : ℝ} {C ξ : ℕ → ℝ}

lemma C_le (D : WindowData r σ K θ η N t₀ a₁ a₂ w m C ξ) {i j : ℕ} (h : i ≤ j) : C j ≤ C i :=
  antitone_nat_of_succ_le D.Canti h

lemma supp (D : WindowData r σ K θ η N t₀ a₁ a₂ w m C ξ) {a y : ℝ} (ha : a₁ ≤ a) (ha' : a ≤ a₂)
    (h : 0 < osc θ a y) : w ≤ y ∧ y ≤ m := by
  obtain ⟨-, -, -, h1, h2⟩ := osc_support D.hθ (D.a₁pos.trans_le ha) h
  exact ⟨D.hw.trans ((mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans h1),
    h2.trans ((mul_le_mul_of_nonneg_right ha' (Real.exp_pos _).le).trans D.hm)⟩

lemma osc_le_two (D : WindowData r σ K θ η N t₀ a₁ a₂ w m C ξ) {a y : ℝ} (hy : y ≤ m) :
    osc θ a y ≤ 2 := by
  refine (osc_le θ a y).trans ?_
  have : √y ≤ 1 := Real.sqrt_le_one.2 (hy.trans D.m1)
  linarith

/-- A long gap costs more than the test function. -/
lemma long_gap (D : WindowData r σ K θ η N t₀ a₁ a₂ w m C ξ) (hr : 0 < r) (hσ : 0 < σ)
    (hK : 0 < K) {n : ℕ} (hn : n ≤ N) {t h a x : ℝ} (htt : t ≤ t₀) (ha : a₁ ≤ a) (ha' : a ≤ a₂)
    (hpos : 0 < osc θ a (x - bd r σ K t₀)) (hh : ξ n * (x - bd r σ K t₀) ^ 2 ≤ h) (hht : h ≤ t) :
    C n * osc θ a (x - bd r σ K t₀) ≤ cost r σ K t h x := by
  obtain ⟨h1, h2⟩ := D.supp ha ha' hpos
  set y := x - bd r σ K t₀ with hy
  have hy0 : 0 < y := D.wpos.trans_le h1
  have h3 := cost_big (t := t) (x := x) (b := bd r σ K t₀) (h := h) hr hσ hK D.hη D.hη1 (D.ξpos n)
    (D.ξ1 n) ((exc_eq_zero_iff hr hσ hK _ _).2 (antitone_bd hr hσ hK htt)) (sub_pos.1 hy0)
    (h2.trans D.m1) ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans D.hμ) hh hht
  refine le_trans ?_ h3
  have h4 : 0 ≤ gapC r K η (ξ n) := by
    have := D.hη; have := D.ξpos n; have := tailC_pos; unfold gapC; positivity
  calc C n * osc θ a y ≤ C n * 2 := mul_le_mul_of_nonneg_left (D.osc_le_two h2) (D.Cpos n)
    _ = 2 * C n := by ring
    _ ≤ gapC r K η (ξ n) * w ^ 2 := D.hgap n hn
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.wpos.le h1 2) h4

/-- In the window, stopping now costs more than the test function. -/
lemma stop_now (D : WindowData r σ K θ η N t₀ a₁ a₂ w m C ξ) (hr : 0 < r) (hσ : 0 < σ)
    (hK : 0 < K) (n : ℕ) {t a x : ℝ} (ht : t₀ - N * m ^ 2 ≤ t) (htt : t ≤ t₀) (ha : a₁ ≤ a)
    (ha' : a ≤ a₂) (hpos : 0 < osc θ a (x - bd r σ K t₀)) :
    C n * osc θ a (x - bd r σ K t₀) ≤ exc r σ K t x := by
  obtain ⟨h1, h2⟩ := D.supp ha ha' hpos
  set y := x - bd r σ K t₀ with hy
  have hy0 : 0 < y := D.wpos.trans_le h1
  have hm2 : 0 < m ^ 2 := by have := D.mpos; positivity
  have ht0 : 0 < t := by have := D.htime; linarith
  have h3 := exc_growth_bd (L := y / 4) (x := x) hr hσ hK ht0 (by positivity)
    (by have := D.hbd t ht htt; linarith)
  refine le_trans ?_ h3
  have h4 : growC r σ K 1 ≤ growC r σ K (y / 4) :=
    growC_anti hr hK (by positivity) (by linarith [D.m1])
  have h5 := growC_pos (σ := σ) hr hK (zero_le_one (α := ℝ))
  calc C n * osc θ a y ≤ C 0 * 2 :=
        mul_le_mul (D.C_le (Nat.zero_le n)) (D.osc_le_two h2) (osc_nonneg _ _ _) (D.Cpos 0)
    _ = 2 * C 0 := by ring
    _ ≤ growC r σ K 1 / 16 * w ^ 2 := D.hexc
    _ ≤ growC r σ K 1 / 16 * y ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.wpos.le h1 2) (by positivity)
    _ = growC r σ K 1 * (y / 4) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)

/-- One step in the window, for every length of the next gap. -/
lemma step (D : WindowData r σ K θ η N t₀ a₁ a₂ w m C ξ) (hr : 0 < r) (hσ : 0 < σ)
    (hK : 0 < K) {n : ℕ} (hn : n + 1 ≤ N)
    (ih : ∀ t, t₀ - (N - n) * m ^ 2 ≤ t → t ≤ t₀ → ∀ a, a₁ ≤ a → a ≤ a₂ → ∀ x,
      C n * osc θ a (x - bd r σ K t₀) ≤ lossN r σ K n t x)
    {t : ℝ} (ht : t₀ - (N - (n + 1)) * m ^ 2 ≤ t) (htt : t ≤ t₀) {a : ℝ} (ha : a₁ ≤ a)
    (ha' : a ≤ a₂) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) (hht : h ≤ t) :
    C (n + 1) * osc θ a (x - bd r σ K t₀) ≤
      cost r σ K t h x + 𝓔 h (lossN r σ K n (t - h)) x := by
  have hloss : 0 ≤ 𝓔 h (lossN r σ K n (t - h)) x :=
    evo_nonneg fun y => lossN_nonneg hr.le hK.le n (sub_nonneg.2 hht) y
  have hcost := cost_nonneg (σ := σ) hr.le hK.le hh hht x
  rcases (osc_nonneg θ a (x - bd r σ K t₀)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; linarith
  obtain ⟨h1, h2⟩ := D.supp ha ha' hpos
  set y := x - bd r σ K t₀ with hy
  have hy0 : 0 < y := D.wpos.trans_le h1
  have ha0 : 0 < a := D.a₁pos.trans_le ha
  rcases le_or_gt h (ξ n * y ^ 2) with hle | hgt
  · -- a short gap: contraction of the test function
    have hv : h / y ^ 2 ≤ ξ n := (div_le_iff₀ (by positivity)).2 hle
    have h3 := D.contract a y ha0 hy0 h2 n (h / y ^ 2) (by positivity) hv
    rw [div_mul_cancel₀ _ (by positivity : y ^ 2 ≠ 0)] at h3
    have hhm : h ≤ m ^ 2 := by
      have e1 : y ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hy0.le h2 2
      have e2 : ξ n * y ^ 2 ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right (D.ξ1 n) (sq_nonneg _)
      linarith
    have h4 : C n * 𝓔 h (osc θ a) y ≤ 𝓔 h (lossN r σ K n (t - h)) x := by
      rw [hy, ← evo_shift, ← evo_const_mul]
      refine evo_mono (((adm_osc θ a).shift _).const_mul _) (adm_lossN hr.le hσ.le hK.le _ _)
        fun z => ih (t - h) ?_ (by linarith) a ha ha' z
      linarith
    linarith
  · have h3 := D.long_gap hr hσ hK (n := n) (by omega) htt ha ha' hpos hgt.le hht
    have h4 := mul_le_mul_of_nonneg_right (D.Canti n) (osc_nonneg θ a y)
    linarith

/-- **The window estimate.** The loss dominates the test functions of all scales. -/
lemma window (D : WindowData r σ K θ η N t₀ a₁ a₂ w m C ξ) (hr : 0 < r) (hσ : 0 < σ)
    (hK : 0 < K) (n : ℕ) (hn : n ≤ N) :
    ∀ t, t₀ - (N - n) * m ^ 2 ≤ t → t ≤ t₀ → ∀ a, a₁ ≤ a → a ≤ a₂ → ∀ x,
      C n * osc θ a (x - bd r σ K t₀) ≤ lossN r σ K n t x := by
  have hm2 : 0 < m ^ 2 := by have := D.mpos; positivity
  have htm := D.htime
  induction n with
  | zero =>
    intro t ht htt a ha ha' x
    rw [Nat.cast_zero, sub_zero] at ht
    have ht0 : 0 < t := by linarith
    rcases (osc_nonneg θ a (x - bd r σ K t₀)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact lossN_nonneg hr.le hK.le _ ht0.le _
    · refine le_lossN_zero hK.le (fun _ => D.stop_now hr hσ hK 0 ht htt ha ha' hpos)
        (D.long_gap hr hσ hK (Nat.zero_le _) htt ha ha' hpos ?_ le_rfl)
      obtain ⟨h1, h2⟩ := D.supp ha ha' hpos
      have hy0 := D.wpos.trans_le h1
      have e1 := pow_le_pow_left₀ hy0.le h2 2
      have e2 := mul_le_mul_of_nonneg_right (D.ξ1 0) (sq_nonneg (x - bd r σ K t₀))
      linarith
  | succ n ih =>
    intro t ht htt a ha ha' x
    push_cast at ht
    have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    have ht1 : t₀ - N * m ^ 2 ≤ t := by nlinarith
    have ht0 : 0 < t := by linarith
    rcases (osc_nonneg θ a (x - bd r σ K t₀)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact lossN_nonneg hr.le hK.le _ ht0.le _
    · exact le_lossN_succ hr.le hσ.le hK.le ht0.le
        (fun _ => D.stop_now hr hσ hK _ ht1 htt ha ha' hpos)
        fun h hh hht => D.step hr hσ hK hn (ih (by omega)) ht htt ha ha' x hh hht

end WindowData

/-- The subsolution used before the window: the transported heat kernel cut off at the level `ε`. -/
def heatPhi (μ r ε b u x : ℝ) : ℝ := max (heatV μ r u (x - b) - ε * Real.exp (-(r * u))) 0

lemma adm_heatPhi (μ r ε b : ℝ) {u : ℝ} (hu : 0 < u) : Adm (heatPhi μ r ε b u) :=
  (((adm_heatV μ r hu).shift b).sub (Adm.const _)).max (Adm.const 0)

lemma heatPhi_nonneg (μ r ε b u x : ℝ) : 0 ≤ heatPhi μ r ε b u x := le_max_right _ _

lemma heatPhi_le_evo (μ r ε b : ℝ) {u h : ℝ} (hu : 0 < u) (hh : 0 ≤ h) (x : ℝ) :
    heatPhi μ r ε b (u + h) x ≤ evo μ r h (heatPhi μ r ε b u) x := by
  refine max_le ?_ (evo_nonneg fun y => heatPhi_nonneg _ _ _ _ _ _)
  have h1 := evo_mono (μ := μ) (r := r) (h := h) (x := x)
    (((adm_heatV μ r hu).shift b).sub (Adm.const (ε * Real.exp (-(r * u)))))
    (adm_heatPhi μ r ε b hu) fun y => le_max_left _ _
  rw [evo_sub ((adm_heatV μ r hu).shift b) (Adm.const _), evo_shift, evo_heatV μ r hu hh,
    evo_const] at h1
  refine le_trans (le_of_eq ?_) h1
  have : Real.exp (-(r * (u + h))) = Real.exp (-(r * h)) * Real.exp (-(r * u)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring

/-- **The estimate before the window.** Let `κ ≥ 0`. Suppose that at `t₀`, wherever
the cut-off heat kernel is positive, `κ` times it is at most `C N` times some test function of the window,
and that on `[t₀, T]` this multiple is at most the excess `exc`. Then it is at most the loss `lossN n` on
`[t₀, T]` for every `n ≤ N`. -/
lemma lossN_ge_heatPhi {θ η : ℝ} {N : ℕ} {t₀ a₁ a₂ w m : ℝ} {C ξ : ℕ → ℝ}
    (D : WindowData r σ K θ η N t₀ a₁ a₂ w m C ξ) (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K)
    {T u₀ ε b κ : ℝ} (hu₀ : 0 < u₀) (hκ : 0 ≤ κ)
    (hstart : ∀ x, 0 < heatPhi (drift r σ) r ε b u₀ x → ∃ a, a₁ ≤ a ∧ a ≤ a₂ ∧
      κ * heatPhi (drift r σ) r ε b u₀ x ≤ C N * osc θ a (x - bd r σ K t₀))
    (hexc : ∀ t, t₀ ≤ t → t ≤ T → ∀ x,
      κ * heatPhi (drift r σ) r ε b (u₀ + (t - t₀)) x ≤ exc r σ K t x)
    (n : ℕ) (hn : n ≤ N) : ∀ t, t₀ ≤ t → t ≤ T → ∀ x,
      κ * heatPhi (drift r σ) r ε b (u₀ + (t - t₀)) x ≤ lossN r σ K n t x := by
  have ht₀ : 0 < t₀ := by
    have := D.htime; have := D.mpos
    have : 0 < ((N : ℝ) + 1) * m ^ 2 := by positivity
    linarith
  -- a gap that crosses `t₀`
  have hcross : ∀ (F : ℝ → ℝ → ℝ), (∀ s, 0 ≤ s → Adm (F s)) →
      (∀ h, 0 ≤ h → h ≤ t₀ → ∀ x, κ * heatPhi (drift r σ) r ε b u₀ x ≤
        cost r σ K t₀ h x + 𝓔 h (F (t₀ - h)) x) →
      ∀ t, t₀ ≤ t → ∀ h, t - t₀ ≤ h → h ≤ t → ∀ x,
        κ * heatPhi (drift r σ) r ε b (u₀ + (t - t₀)) x ≤
          cost r σ K t h x + 𝓔 h (F (t - h)) x := by
    intro F hF hstep t ht h hh hht x
    have hg : 0 ≤ t - t₀ := sub_nonneg.2 ht
    rw [cost_split hr.le hσ.le hK.le hg hh]
    have e1 : 𝓔 h (F (t - h)) x = 𝓔 (t - t₀) (𝓔 (h - (t - t₀)) (F (t - h))) x := by
      rw [evo_evo hg (sub_nonneg.2 hh) (hF _ (by linarith))]; congr 1; ring
    have hAc : Adm (cost r σ K t₀ (h - (t - t₀))) := adm_cost hr.le hσ.le hK.le _ _
    have hAF : Adm (𝓔 (h - (t - t₀)) (F (t - h))) := (hF _ (by linarith)).evo _
    have e2 : t - (t - t₀) = t₀ := by ring
    rw [e1, e2, add_assoc, ← evo_add hAc hAF]
    have h1 : κ * heatPhi (drift r σ) r ε b (u₀ + (t - t₀)) x ≤
        𝓔 (t - t₀) (fun y => κ * heatPhi (drift r σ) r ε b u₀ y) x := by
      rw [evo_const_mul]
      exact mul_le_mul_of_nonneg_left (heatPhi_le_evo _ _ _ _ hu₀ hg x) hκ
    have h2 : 𝓔 (t - t₀) (fun y => κ * heatPhi (drift r σ) r ε b u₀ y) x ≤
        𝓔 (t - t₀) (fun y => cost r σ K t₀ (h - (t - t₀)) y +
          𝓔 (h - (t - t₀)) (F (t - h)) y) x := by
      refine evo_mono ((adm_heatPhi _ _ _ _ hu₀).const_mul κ) (hAc.add hAF) fun y => ?_
      have := hstep (h - (t - t₀)) (sub_nonneg.2 hh) (by linarith) y
      rwa [show t₀ - (h - (t - t₀)) = t - h by ring] at this
    have h3 := cost_nonneg (σ := σ) (t := t) hr.le hK.le hg (by linarith) x
    linarith
  -- the step inequality at `t₀`
  have hat : ∀ (n : ℕ), n ≤ N → ∀ (A : ℝ → ℝ),
      (∀ x a, a₁ ≤ a → a ≤ a₂ → C n * osc θ a (x - bd r σ K t₀) ≤ A x) → (∀ x, 0 ≤ A x) →
      ∀ x, κ * heatPhi (drift r σ) r ε b u₀ x ≤ A x := by
    intro n hn A hA hA0 x
    rcases (heatPhi_nonneg (drift r σ) r ε b u₀ x).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact hA0 x
    · obtain ⟨a, ha, ha', h1⟩ := hstart x hpos
      exact h1.trans ((mul_le_mul_of_nonneg_right (D.C_le hn) (osc_nonneg _ _ _)).trans
        (hA x a ha ha'))
  have hm2 : 0 < m ^ 2 := by have := D.mpos; positivity
  have htm := D.htime
  induction n with
  | zero =>
    intro t ht htT x
    refine le_lossN_zero hK.le (fun _ => hexc t ht htT x) ?_
    have hsplit := cost_split (r := r) (σ := σ) (K := K) (t := t) hr.le hσ.le hK.le
      (sub_nonneg.2 ht) (by linarith : t - t₀ ≤ t) x
    have e2 : t - (t - t₀) = t₀ := by ring
    rw [e2] at hsplit
    rw [hsplit]
    have h0 : ∀ y, κ * heatPhi (drift r σ) r ε b u₀ y ≤ cost r σ K t₀ t₀ y := by
      refine hat 0 (Nat.zero_le _) _ (fun y a ha ha' => ?_)
        fun y => cost_nonneg hr.le hK.le ht₀.le le_rfl y
      rcases (osc_nonneg θ a (y - bd r σ K t₀)).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero]; exact cost_nonneg hr.le hK.le ht₀.le le_rfl y
      · refine D.long_gap hr hσ hK (Nat.zero_le _) le_rfl ha ha' hpos ?_ le_rfl
        obtain ⟨h1, h2⟩ := D.supp ha ha' hpos
        have hy0 := D.wpos.trans_le h1
        have e1 := pow_le_pow_left₀ hy0.le h2 2
        have e2 := mul_le_mul_of_nonneg_right (D.ξ1 0) (sq_nonneg (y - bd r σ K t₀))
        have e3 : 0 ≤ (N : ℝ) * m ^ 2 := by positivity
        linarith
    have h1 : κ * heatPhi (drift r σ) r ε b (u₀ + (t - t₀)) x ≤
        𝓔 (t - t₀) (fun y => κ * heatPhi (drift r σ) r ε b u₀ y) x := by
      rw [evo_const_mul]
      exact mul_le_mul_of_nonneg_left (heatPhi_le_evo _ _ _ _ hu₀ (sub_nonneg.2 ht) x) hκ
    have h2 := evo_mono (μ := drift r σ) (r := r) (h := t - t₀) (x := x)
      ((adm_heatPhi (drift r σ) r ε b hu₀).const_mul κ) (adm_cost hr.le hσ.le hK.le t₀ t₀) h0
    have h3 := cost_nonneg (σ := σ) (t := t) hr.le hK.le (sub_nonneg.2 ht) (by linarith) x
    linarith
  | succ n ih =>
    intro t ht htT x
    refine le_lossN_succ hr.le hσ.le hK.le (ht₀.le.trans ht) (fun _ => hexc t ht htT x)
      fun h hh hht => ?_
    rcases le_total h (t - t₀) with hle | hge
    · -- the next date comes before the window
      have h1 := heatPhi_le_evo (drift r σ) r ε b (u := u₀ + (t - h - t₀)) (h := h)
        (by linarith) hh x
      have e1 : u₀ + (t - h - t₀) + h = u₀ + (t - t₀) := by ring
      rw [e1] at h1
      have h2 := evo_mono (μ := drift r σ) (r := r) (h := h) (x := x)
        ((adm_heatPhi (drift r σ) r ε b (by linarith : 0 < u₀ + (t - h - t₀))).const_mul κ)
        (adm_lossN hr.le hσ.le hK.le n (t - h))
        (ih (by omega) (t - h) (by linarith) (by linarith))
      rw [evo_const_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 hκ
      have h4 := cost_nonneg (σ := σ) (t := t) hr.le hK.le hh hht x
      linarith
    · refine hcross (lossN r σ K n) (fun s _ => adm_lossN hr.le hσ.le hK.le n s) ?_ t ht h hge hht x
      intro g hg hgt
      refine hat (n + 1) hn _ (fun y a ha ha' => ?_) fun y => ?_
      · have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
        exact D.step hr hσ hK hn (D.window hr hσ hK n (by omega)) (by nlinarith) le_rfl ha ha' y
          hg hgt
      · exact add_nonneg (cost_nonneg hr.le hK.le hg hgt y)
          (evo_nonneg fun z => lossN_nonneg hr.le hK.le n (sub_nonneg.2 hgt) z)

end BlackScholesAmericanPutSharpCalendar
