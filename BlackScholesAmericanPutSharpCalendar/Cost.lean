/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlackScholesAmericanPutSharpCalendar.Value

/-!
# The cost of not exercising during a gap

`cost r σ K t h x` is what the holder loses at time to go `t` when exercise is not allowed during
the next gap `h`. For `r, K ≥ 0` and `σ > 0` it is at most `r K h` times a bound for the probability of
being below a level just above the exercise region. The bound comes from cutting the gap into many short
pieces. The lower bound is in `CostLower`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BlackScholesAmericanPutSharpCalendar

/-- The loss from not being allowed to exercise during the next gap `h`. -/
def cost (r σ K t h x : ℝ) : ℝ := val r σ K t x - evo (drift r σ) r h (val r σ K (t - h)) x

/-- The probability that the path started from `x` is at or below `c` after time `u`. -/
def hitP (μ u c x : ℝ) : ℝ := (gaussianReal 0 1).real {z | x + μ * u + √u * z ≤ c}

variable {r σ K : ℝ}

local notation "𝓔" => evo (drift r σ) r

lemma hitP_nonneg (μ u c x : ℝ) : 0 ≤ hitP μ u c x := measureReal_nonneg

lemma hitP_le_one (μ u c x : ℝ) : hitP μ u c x ≤ 1 := measureReal_le_one

lemma adm_ind (c : ℝ) : Adm ((Iic c).indicator fun _ => (1 : ℝ)) :=
  (Adm.const 1).indicator measurableSet_Iic

lemma evo_ind (μ r u c x : ℝ) :
    evo μ r u ((Iic c).indicator fun _ => (1 : ℝ)) x = Real.exp (-(r * u)) * hitP μ u c x := by
  unfold evo hitP
  congr 1
  have : (fun z : ℝ => (Iic c).indicator (fun _ => (1 : ℝ)) (x + μ * u + √u * z)) =
      {z | x + μ * u + √u * z ≤ c}.indicator fun _ => 1 := by
    funext z; simp [indicator]
  rw [this, integral_indicator (measurableSet_le (by fun_prop) measurable_const)]
  simp

lemma cost_nonneg (hr : 0 ≤ r) (hK : 0 ≤ K) {t h : ℝ} (hh : 0 ≤ h) (hht : h ≤ t) (x : ℝ) :
    0 ≤ cost r σ K t h x := sub_nonneg.2 (evo_val_le hr hK hh hht x)

/-- A longer gap costs at least as much. -/
lemma cost_mono (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) {t h h' : ℝ} (hh : 0 ≤ h) (hhh : h ≤ h')
    (hht : h' ≤ t) (x : ℝ) : cost r σ K t h x ≤ cost r σ K t h' x := by
  unfold cost
  have h1 : 𝓔 h' (val r σ K (t - h')) x = 𝓔 h (𝓔 (h' - h) (val r σ K (t - h'))) x := by
    rw [evo_evo hh (sub_nonneg.2 hhh) (adm_val hr hσ hK _)]; congr 1; ring
  rw [h1]
  refine sub_le_sub_left (evo_mono ((adm_val hr hσ hK _).evo _) (adm_val hr hσ hK _) fun y => ?_) _
  have := evo_val_le (r := r) (σ := σ) (K := K) (t := t - h) hr hK (sub_nonneg.2 hhh)
    (by linarith) y
  rwa [show t - h - (h' - h) = t - h' by ring] at this

/-- A gap `h` loses at most `K r h`. -/
lemma cost_le (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) {t h : ℝ} (hh : 0 ≤ h) (hht : h ≤ t)
    (x : ℝ) : cost r σ K t h x ≤ K * r * h := by
  have := val_add_le (r := r) (σ := σ) (K := K) hr hσ hK (sub_nonneg.2 hht) hh x
  rw [sub_add_cancel] at this
  unfold cost; linarith

/-- Splitting a gap: the cost over `h'` plus the transition of the cost over the rest. -/
lemma cost_split (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) {t h h' : ℝ} (hh : 0 ≤ h) (hhh : h ≤ h')
    (x : ℝ) : cost r σ K t h' x = cost r σ K t h x + 𝓔 h (cost r σ K (t - h) (h' - h)) x := by
  unfold cost
  rw [evo_sub (adm_val hr hσ hK _) ((adm_val hr hσ hK _).evo _),
    evo_evo hh (sub_nonneg.2 hhh) (adm_val hr hσ hK _)]
  rw [show t - h - (h' - h) = t - h' by ring, show h + (h' - h) = h' by ring]
  ring

lemma adm_cost (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (t h : ℝ) : Adm (cost r σ K t h) :=
  (adm_val hr hσ hK t).sub ((adm_val hr hσ hK _).evo h)

/-- Telescoping a gap into `N` pieces of length `δ`, after an initial piece `h`. -/
lemma cost_telescope (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (t x : ℝ) {h δ : ℝ} (hh : 0 ≤ h)
    (hδ : 0 ≤ δ) (N : ℕ) : cost r σ K t (h + N * δ) x = cost r σ K t h x +
      ∑ j ∈ Finset.range N, 𝓔 (h + j * δ) (cost r σ K (t - (h + j * δ)) δ) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih,
      cost_split hr hσ hK (h := h + N * δ) (by positivity) (by push_cast; nlinarith)]
    congr 3
    push_cast; ring

/-! ### The upper bound -/

/-- Away from the exercise region the cost of a short gap is exponentially small. -/
lemma cost_short_le (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) {s δ g a p : ℝ} (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) (hg : K * r * δ ≤ g) (ha : g ≤ exc r σ K s a) (hp : 0 ≤ p) (y : ℝ) :
    cost r σ K (s + δ) δ y ≤
      K * r * δ * Real.exp (-p * (y - a) + (p ^ 2 / 2 + p * |drift r σ|) * δ) := by
  set P := p ^ 2 / 2 + p * |drift r σ| with hP
  have hP0 : 0 ≤ P := by positivity
  set b : ℝ → ℝ → ℝ := fun q y => K * r * δ * Real.exp (-p * (y - a) + P * q) with hb
  have hc0 : 0 ≤ K * r * δ := by positivity
  have hb0 : ∀ q y, 0 ≤ b q y := fun q y => mul_nonneg hc0 (Real.exp_pos _).le
  have hbe : ∀ q, b q = fun y => K * r * δ * Real.exp (p * a + P * q) * Real.exp (-p * y) := by
    intro q; funext y; simp only [hb]
    rw [mul_assoc (K * r * δ), ← Real.exp_add]; ring_nf
  have hba : ∀ q, Adm (b q) := fun q => by rw [hbe]; exact (Adm.exp (-p)).const_mul _
  have hbs : ∀ h q, 0 ≤ h → ∀ y, 𝓔 h (b (q - h)) y ≤ b q y := by
    intro h q hh y
    rw [hbe (q - h), evo_const_mul, evo_exp hh, hbe q]
    simp only
    rw [mul_assoc (K * r * δ), mul_assoc (K * r * δ)]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    have h1 : -p * drift r σ ≤ p * |drift r σ| := by
      have := neg_abs_le (drift r σ); nlinarith
    have h2 : ((-p) ^ 2 / 2 + -p * drift r σ - r) * h ≤ P * h := by
      refine mul_le_mul_of_nonneg_right ?_ hh
      rw [hP]; nlinarith
    nlinarith
  have hpay : ∀ q, 0 ≤ q → q ≤ δ → ∀ y, pay σ K y ≤ 𝓔 q (val r σ K s) y + b q y := by
    intro q hq hqδ y
    have hqq : K * r * q ≤ K * r * δ := by gcongr
    rcases le_total a y with hay | hya
    · refine max_le ?_ (add_nonneg (evo_nonneg fun z => val_nonneg hr hK _ _) (hb0 _ _))
      have h1 := val_add_le (r := r) (σ := σ) (K := K) hr hσ hK hs hq y
      have h2 := val_mono (r := r) (σ := σ) (K := K) hr hK (by linarith : s ≤ s + q) y
      have h3 := monotone_exc (r := r) (σ := σ) (K := K) hr hσ hK s hay
      have h4 : exc r σ K s y = val r σ K s y - (K - Real.exp (σ * y)) := rfl
      linarith [hb0 q y]
    · have h1 := pay_le_evo_pay (r := r) hr hσ.ne' hK hq y
      have h2 := evo_mono (μ := drift r σ) (r := r) (h := q) (x := y) (adm_pay (σ := σ) hK)
        (adm_val hr hσ.le hK s) (pay_le_val hr hK s)
      have h3 : K * r * δ ≤ b q y := by
        refine le_mul_of_one_le_right hc0 (Real.one_le_exp ?_)
        have : 0 ≤ P * q := by positivity
        nlinarith
      linarith
  have key : ∀ n q, 0 ≤ q → q ≤ δ → ∀ y,
      Dyn r σ K n (s + q) y ≤ 𝓔 q (val r σ K s) y + b q y := by
    have hcross : ∀ (m : ℕ) (q h : ℝ), 0 ≤ q → q ≤ h → h ≤ s + q → ∀ y,
        𝓔 h (Dyn r σ K m (s + q - h)) y ≤ 𝓔 q (val r σ K s) y + b q y := by
      intro m q h hq hqh hhs y
      have h1 : 𝓔 h (Dyn r σ K m (s + q - h)) y =
          𝓔 q (𝓔 (h - q) (Dyn r σ K m (s + q - h))) y := by
        rw [evo_evo hq (sub_nonneg.2 hqh) (adm_dyn hK _ _)]; congr 1; ring
      rw [h1]
      refine le_add_of_le_of_nonneg (evo_mono ((adm_dyn hK _ _).evo _) (adm_val hr hσ.le hK s)
        fun z => ?_) (hb0 _ _)
      have h2 := evo_dyn_le (r := r) (σ := σ) (K := K) hK m (sub_nonneg.2 hqh)
        (by linarith : h - q ≤ s) z
      rw [show s - (h - q) = s + q - h by ring] at h2
      exact h2.trans (dyn_le_val hr hK _ hs z)
    intro n
    induction n with
    | zero =>
      intro q hq hqδ y
      refine max_le (hpay q hq hqδ y) (le_trans ?_ (hcross 0 q (s + q) hq (by linarith) le_rfl y))
      exact evo_mono (adm_pay hK) (adm_dyn hK _ _) fun z => pay_le_dyn _ _ _
    | succ n ih =>
      intro q hq hqδ y
      refine dyn_succ_le hK (by positivity) (hpay q hq hqδ y) fun h hh hhs => ?_
      rcases le_total h q with hhq | hqh
      · have h1 : 𝓔 q (val r σ K s) y = 𝓔 h (𝓔 (q - h) (val r σ K s)) y := by
          rw [evo_evo hh (sub_nonneg.2 hhq) (adm_val hr hσ.le hK s)]; congr 1; ring
        rw [h1]
        refine (evo_mono (adm_dyn hK _ _) (((adm_val hr hσ.le hK s).evo _).add (hba (q - h)))
          fun z => ?_).trans ((evo_add ((adm_val hr hσ.le hK s).evo _) (hba _)).trans_le
            (add_le_add_right (hbs h q hh y) _))
        have := ih (q - h) (sub_nonneg.2 hhq) (by linarith) z
        rwa [show s + (q - h) = s + q - h by ring] at this
      · exact hcross n q h hq hqh hhs y
  have h1 := val_le (r := r) (σ := σ) (K := K) (x := y) (by positivity : 0 ≤ s + δ)
    fun n => key n δ hδ le_rfl y
  unfold cost
  rw [add_sub_cancel_right]
  linarith

/-- The error made by one short piece in `cost_le_hitP`. -/
lemma tendsto_barrier {d : ℝ} (hd : 0 < d) (m : ℝ) : Tendsto (fun δ : ℝ =>
    Real.exp (-(√δ)⁻¹ * d + (((√δ)⁻¹) ^ 2 / 2 + (√δ)⁻¹ * m) * δ)) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun δ : ℝ => √δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using Real.sqrt_pos.2 hδ
  have h1 : Tendsto (fun s : ℝ => Real.exp (-s⁻¹ * d + (1 / 2 + m * s))) (𝓝[>] 0) (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine Tendsto.atBot_add (C := 1 / 2 + m * 0) ?_ ?_
    · have := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
      exact (tendsto_neg_atTop_atBot.comp this).atBot_mul_const hd
    · exact ((by fun_prop : Continuous fun s : ℝ => 1 / 2 + m * s).tendsto 0).mono_left
        nhdsWithin_le_nhds
  refine (h1.comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have h2 : √δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
  have h3 : δ = √δ ^ 2 := (Real.sq_sqrt (le_of_lt hδ)).symm
  simp only [Function.comp]
  congr 1
  have h4 : (((√δ)⁻¹) ^ 2 / 2 + (√δ)⁻¹ * m) * δ = 1 / 2 + m * √δ := by
    nth_rewrite 3 [h3]
    field_simp
  rw [h4]

/-- **Upper bound for the cost of a gap.** If the path stays above `b` with probability at least
`1 - q` at each time of the gap, and the exercise region stays strictly below `b` until the end of
the gap, then the gap costs at most `K r h q`. -/
lemma cost_le_hitP (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K) {t h a b q x : ℝ} (hh : 0 < h)
    (hht : h ≤ t) (hab : a < b) (ha : 0 < exc r σ K (t - h) a)
    (hq : ∀ u, 0 ≤ u → u < h → hitP (drift r σ) u b x ≤ q) :
    cost r σ K t h x ≤ K * r * h * q := by
  have hq0 : 0 ≤ q := (hitP_nonneg _ _ _ _).trans (hq 0 le_rfl hh)
  set ε : ℝ → ℝ := fun δ =>
    Real.exp (-(√δ)⁻¹ * (b - a) + (((√δ)⁻¹) ^ 2 / 2 + (√δ)⁻¹ * |drift r σ|) * δ) with hε
  have hδt : Tendsto (fun N : ℕ => h / ((N : ℝ) + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => ?_⟩
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · exact div_pos hh (by positivity)
  have hlim : Tendsto (fun N : ℕ => K * r * h * (q + ε (h / ((N : ℝ) + 1)))) atTop
      (𝓝 (K * r * h * (q + 0))) :=
    (((tendsto_barrier (sub_pos.2 hab) _).comp hδt).const_add q).const_mul _
  rw [add_zero] at hlim
  have hsmall : ∀ᶠ N : ℕ in atTop, K * r * (h / ((N : ℝ) + 1)) ≤ exc r σ K (t - h) a := by
    have h1 : Tendsto (fun N : ℕ => K * r * (h / ((N : ℝ) + 1))) atTop (𝓝 (K * r * 0)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin hδt).const_mul _
    rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds ha)).mono fun _ h => h.le
  refine ge_of_tendsto hlim ?_
  filter_upwards [hsmall] with N hN
  set δ := h / ((N : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := div_pos hh (by positivity)
  have hNδ : h = 0 + ((N + 1 : ℕ) : ℝ) * δ := by rw [hδ]; push_cast; field_simp; ring
  have hc0 : cost r σ K t 0 x = 0 := by simp [cost]
  have htel := cost_telescope (r := r) (σ := σ) (K := K) hr hσ.le hK t x le_rfl hδ0.le (N + 1)
  rw [← hNδ, hc0, zero_add] at htel
  rw [htel]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      𝓔 (0 + j * δ) (cost r σ K (t - (0 + j * δ)) δ) x ≤ K * r * δ * (q + ε δ) := by
    intro j hj
    have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Finset.mem_range.1 hj
    have hjh : (j : ℝ) * δ + δ ≤ h := by
      rw [hNδ]; push_cast; nlinarith
    rw [zero_add]
    have hu : 0 ≤ (j : ℝ) * δ := by positivity
    have hs : t - j * δ = (t - j * δ - δ) + δ := by ring
    have hs0 : 0 ≤ t - j * δ - δ := by linarith
    have hpt : ∀ y, cost r σ K (t - j * δ) δ y ≤
        K * r * δ * ((Iic b).indicator (fun _ => (1 : ℝ)) y + ε δ) := by
      intro y
      have hε0 : 0 ≤ ε δ := (Real.exp_pos _).le
      have hc : 0 ≤ K * r * δ := by positivity
      by_cases hy : y ≤ b
      · have := cost_le (r := r) (σ := σ) (K := K) (t := t - j * δ) hr hσ hK hδ0.le (by linarith) y
        have h1 : (Iic b).indicator (fun _ => (1 : ℝ)) y = 1 := by simp [hy]
        rw [h1]; nlinarith
      · have h1 : (Iic b).indicator (fun _ => (1 : ℝ)) y = 0 := by simp [hy]
        rw [h1, zero_add, hs]
        have h2 := cost_short_le (r := r) (σ := σ) (K := K) (g := exc r σ K (t - h) a) (a := a)
          (p := (√δ)⁻¹) hr hσ hK hs0 hδ0.le hN (exc_mono_time hr hK (by linarith) a)
          (by positivity) y
        refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc)
        have h3 : (0 : ℝ) ≤ (√δ)⁻¹ := by positivity
        push Not at hy
        nlinarith
    refine (evo_mono (adm_cost hr hσ.le hK _ _)
      (((adm_ind b).add (Adm.const (ε δ))).const_mul _) hpt).trans ?_
    rw [evo_const_mul, evo_add (adm_ind b) (Adm.const _), evo_ind, evo_const]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact (mul_le_of_le_one_left (hitP_nonneg _ _ _ _)
        (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hr hu]))).trans (hq _ hu (by linarith))
    · exact mul_le_of_le_one_left (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hr hu]))
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h9 : ((N + 1 : ℕ) : ℝ) * δ = h := by linarith
  calc _ = K * r * (((N + 1 : ℕ) : ℝ) * δ) * (q + ε δ) := by ring
    _ = _ := by rw [h9]

end BlackScholesAmericanPutSharpCalendar
