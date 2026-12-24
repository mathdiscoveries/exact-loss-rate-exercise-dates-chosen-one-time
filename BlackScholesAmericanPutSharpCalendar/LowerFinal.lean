/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.LowerParts
public import BlackScholesAmericanPutSharpCalendar.LowerData

/-!
# The lower bound for the loss with `k` dates

The constants, the scales and the good time are put together. Let `r, σ, K, T > 0` and `0 < ε < 1`. For
starting points in a bounded interval that stays above the boundary, the loss with `k` further dates is
at least `K exp (-(1 + ε) √(k / 8))` for all large `k`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

variable {r σ K : ℝ}

/-- The estimate before the window, for scales that are powers of `d = 1 / k`. -/
lemma lossN_ge_of_data (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {θ η t₀ T w m d ε₀ : ℝ} {k : ℕ}
    {C ξ : ℕ → ℝ} (hD : WindowData r σ K θ η k t₀ (d ^ 4) (d ^ 3) w m C ξ) (ht₀ : 0 < t₀)
    (hT : t₀ < T) (hkd : (k : ℝ) * d = 1) (hd0 : 0 < d) (hd2 : d ≤ 1 / 2) (hε₀ : 0 < ε₀)
    (hC : 0 < C k)
    (hfar : 2 * Real.exp (2 * drift r σ ^ 2) * (k : ℝ) ^ 7 * Real.exp (-((k : ℝ) / 32)) ≤ ε₀)
    (x : ℝ) : C k * (d ^ 4) ^ 2 * d ^ 7 / (2 * Real.exp (2 * drift r σ ^ 2 * (T + 1))) *
      heatPhi (drift r σ) r ε₀ (bd r σ K t₀ + d ^ 4) (d ^ 7 + (T - t₀)) x ≤ lossN r σ K k T x := by
  set μ := drift r σ with hμ
  set E := 2 * Real.exp (2 * μ ^ 2 * (T + 1)) with hE
  have hE0 : 0 < E := by positivity
  have ha0 : 0 < d ^ 4 := by positivity
  have ha1 : d ^ 4 ≤ 1 := pow_le_one₀ hd0.le (by linarith)
  have hu0 : 0 < d ^ 7 := by positivity
  have hu1 : d ^ 7 ≤ 1 := pow_le_one₀ hd0.le (by linarith)
  set κ' := C k * (d ^ 4) ^ 2 * d ^ 7 / E with hκ'
  have hκ'0 : 0 < κ' := by positivity
  set b := bd r σ K t₀ + d ^ 4 with hb
  have hsup : ∀ u, d ^ 7 ≤ u → u ≤ T + 1 → ∀ z, κ' * heatPhi μ r ε₀ b u z ≤ C k * (d ^ 4) ^ 2 := by
    intro u hu huT z
    refine (mul_le_mul_of_nonneg_left (heatPhi_sup μ b hr.le hε₀.le hu0 hu huT) hκ'0.le).trans
      (le_of_eq ?_)
    rw [← hE, hκ']; field_simp
  refine lossN_ge_heatPhi hD hr hσ hK (T := T) hu0 hκ'0.le (fun z hz => ?_)
    (fun t ht htT z => ?_) k le_rfl T hT.le le_rfl x
  · have hzb := lt_of_heatPhi_pos hε₀ hu0 hz
    have hy2 := heatPhi_near hkd hd0 hd2 hfar hz
    set y := z - bd r σ K t₀ with hy
    have hya : d ^ 4 < y := by linarith
    refine ⟨y, hya.le, hy2, ?_⟩
    refine (hsup _ le_rfl (by linarith) z).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine le_trans (Real.le_sqrt_of_sq_le ?_) (osc_self (θ := θ) (ha0.trans hya))
    calc ((d ^ 4) ^ 2) ^ 2 = d ^ 4 * (d ^ 4) ^ 3 := by ring
      _ ≤ d ^ 4 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le ha1) ha0.le
      _ ≤ y := by linarith
  · have hu : 0 < d ^ 7 + (t - t₀) := by linarith
    rcases (heatPhi_nonneg μ r ε₀ b (d ^ 7 + (t - t₀)) z).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact exc_nonneg hr.le hK.le _ _
    have hzb := lt_of_heatPhi_pos hε₀ hu hpos
    refine (hsup _ (by linarith) (by linarith) z).trans ?_
    refine le_trans ?_ (exc_mono_time hr.le hK.le ht z)
    refine le_trans ?_ (exc_growth_bd (L := d ^ 4 / 2) (x := z) hr hσ hK ht₀ (by positivity)
      (by linarith))
    have e2 : growC r σ K 1 ≤ growC r σ K (d ^ 4 / 2) :=
      growC_anti hr hK (by positivity) (by linarith)
    have e3 : C k ≤ growC r σ K 1 / 4 := by
      have f0 := growC_pos (σ := σ) hr hK (zero_le_one (α := ℝ))
      have f1 := hD.C_le (Nat.zero_le k)
      have f2 := hD.hexc
      have f5 : Real.exp (-(Real.pi / θ)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg Real.pi_pos.le hD.hθ.le))
      have f6 : d ^ 4 * Real.exp (-(Real.pi / θ)) ≤ 1 :=
        (mul_le_mul ha1 f5 (Real.exp_pos _).le zero_le_one).trans (one_mul 1).le
      have f3 : w ^ 2 ≤ 1 := pow_le_one₀ hD.wpos.le (hD.hw.trans f6)
      have f4 : growC r σ K 1 / 16 * w ^ 2 ≤ growC r σ K 1 / 16 * 1 :=
        mul_le_mul_of_nonneg_left f3 (by positivity)
      linarith
    calc C k * (d ^ 4) ^ 2 ≤ growC r σ K 1 / 4 * (d ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_right e3 (sq_nonneg _)
      _ = growC r σ K 1 * (d ^ 4 / 2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 (sq_nonneg _)

/-- **Lower bound at the exact rate.** Uniformly for starting points in `[lo, hi]` above the
boundary, the least loss with `k` further dates is at least `K exp (-(1 + ε) √(k / 8))` for all large `k`. -/
theorem lossN_lower_rate (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) {T lo hi ε : ℝ} (hT : 0 < T)
    (hlo : bd r σ K T < lo) (hε : 0 < ε) (hε1 : ε < 1) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ x, lo ≤ x → x ≤ hi →
        K * Real.exp (-((1 + ε) * √((k : ℝ) / 8))) ≤ lossN r σ K k T x := by
  have hθ0 : 0 < ε / 8 := by positivity
  have hη0 : 0 < ε / 32 := by positivity
  have hη1 : ε / 32 < 1 := by linarith
  obtain ⟨ξ₀, y₀, hξ₀, -, hy₀, -, hcon⟩ := osc_contract (drift r σ) hr.le hθ0 (by linarith)
  obtain ⟨M, c, hM, hc, ξ, hξ0, hξ1, hξξ, hEstep, hEgap⟩ :=
    exists_lower_constants hr hK hε hε1 hξ₀ rfl rfl
  have hα0 : 0 < (√8)⁻¹ := by positivity
  have hκ0 : 0 < (1 + ε / 2) * (√8)⁻¹ := by positivity
  obtain ⟨t₀, ht₀, ht₀T, hbt, L, ρ', hL, hρ', hlip⟩ := exists_good_time (r := r) (σ := σ) (K := K)
    (δ := (lo - bd r σ K T) / 2) hr hσ hK hT (by linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (lo - bd r σ K t₀) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hc₀0 : 0 < T - t₀ := sub_pos.2 ht₀T
  obtain ⟨P, hP⟩ : ∃ P, P = Real.exp (Real.pi / (ε / 8)) := ⟨_, rfl⟩
  have hP0 : 0 < P := hP ▸ Real.exp_pos _
  have hPinv : Real.exp (-(Real.pi / (ε / 8))) = P⁻¹ := by rw [hP]; exact Real.exp_neg _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max (hi - bd r σ K t₀) ρ := ⟨_, rfl⟩
  -- the level reached at the starting time
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = Real.exp (-((r + drift r σ ^ 2 / 2) * (T - t₀ + 1))) *
      (Real.exp (-(|drift r σ| * Y)) * (ρ * ((T - t₀ + 1) * √(T - t₀ + 1))⁻¹ *
        Real.exp (-(Y ^ 2 / (2 * (T - t₀)))))) := ⟨_, rfl⟩
  have hv₀0 : 0 < v₀ := by rw [hv₀]; positivity
  have hg₁0 : 0 < growC r σ K 1 := growC_pos hr hK zero_le_one
  obtain ⟨c₃, hc₃⟩ : ∃ c₃, c₃ = min (c / 2) (growC r σ K 1 / 32) := ⟨_, rfl⟩
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * Real.exp (2 * drift r σ ^ 2 * (T + 1)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  have hG0 : 0 < c₃ * P⁻¹ ^ 2 * v₀ /
      (2 * E * K * (1 + M) * Real.exp ((1 + ε / 2) * (√8)⁻¹ * √(M : ℝ))) := by positivity
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (eventually_scales (μ := drift r σ) (L := L) hP0 hy₀ hη0
    ht₀ hρ' hρ0 (half_pos hv₀0) hG0 (by positivity : 0 < ε / 2 * (√8)⁻¹))
  refine ⟨k₁, fun k hk x hxlo hxhi => ?_⟩
  obtain ⟨hk2, hm1, hmμ, hmt, hmρ, hmL, ha1ρ, hfar, hfin⟩ := hk₁ k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkd : (k : ℝ) * (k : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hk0.ne'
  have hd2 : (k : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by exact_mod_cast hk2)
  generalize hd : (k : ℝ)⁻¹ = d at *
  have hd0 : 0 < d := by rw [← hd]; positivity
  have hD := windowData_of (r := r) (σ := σ) (K := K) (θ := ε / 8) (η := ε / 32) (t₀ := t₀)
    (a₁ := d ^ 4) (a₂ := d ^ 3) (w := d ^ 4 * P⁻¹) (m := d ^ 3 * P) (k := k) (M := M) (L := L)
    (ρ' := ρ') hθ0 hη0 hη1 (by omega) hκ0 (by positivity) hc₃0
    (hc₃ ▸ min_le_left _ _) (hc₃ ▸ min_le_right _ _) (by positivity) (by positivity)
    (by rw [hPinv]) (by rw [hP]) (by positivity) (hm1.trans (min_le_left _ _))
    (hm1.trans (min_le_right _ _)) hmμ hr hK hcon hmt hmρ hmL hL hlip hξ0 hξ1 hξξ hEstep hEgap
  have hmain := lossN_ge_of_data hr hσ hK hD ht₀ ht₀T hkd hd0 hd2 (half_pos hv₀0) (by positivity)
    hfar x
  refine le_trans ?_ hmain
  -- the heat kernel at the starting point
  have hu1 : d ^ 7 ≤ 1 := pow_le_one₀ hd0.le (by linarith)
  have hu0 : 0 < d ^ 7 := by positivity
  have hphi : v₀ / 2 ≤
      heatPhi (drift r σ) r (v₀ / 2) (bd r σ K t₀ + d ^ 4) (d ^ 7 + (T - t₀)) x := by
    have e0 : ρ ≤ x - (bd r σ K t₀ + d ^ 4) := by linarith
    have e1 := le_heatV (drift r σ) (u := d ^ 7 + (T - t₀)) (c := T - t₀) (U := T - t₀ + 1)
      (ρ := ρ) (Y := Y) (Z := x - (bd r σ K t₀ + d ^ 4)) hr.le hc₀0 (by linarith) (by linarith) hρ0
      e0 (by have := le_max_left (hi - bd r σ K t₀) ρ; rw [hY]; linarith [pow_pos hd0 4])
    rw [← hv₀] at e1
    have e2 : v₀ / 2 * Real.exp (-(r * (d ^ 7 + (T - t₀)))) ≤ v₀ / 2 :=
      mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    refine le_trans ?_ (le_max_left _ _)
    linarith
  rw [← hE]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hphi (by positivity))
  push_cast
  exact final_constants hK rfl hκ0 hc₃0 (by positivity) hv₀0 hE0 (by positivity) hk1 hkd hd0 hfin

end BlackScholesAmericanPutSharpCalendar
