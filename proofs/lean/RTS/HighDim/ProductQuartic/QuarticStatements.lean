import RTS.HighDim.ProductQuartic.ProductEnergyVariance
import RTS.HighDim.ProductQuartic.ProductJumpAngle

/-!
# The product quartic at large `D` (paper: `res:product-quartic`)

`energy_quartic` is part (i): the variance of the energy error of the sampler and the positivity of its limit at every angle.
Part (iii): `best_angle` gives the existence of the best angle without a
Metropolis step, and `MeanJump.tune` the best step of the adjusted sampler at a fixed angle.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanQuartic

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanDuhamel MeanField MeanShadow MeanSmall MeanVar MeanAmplitude
  MeanJump
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero phi_en phi_deriv)
open SamplerRun (sv LD co)
open ShadowThm (scr)
open ShadowDensity (fld)
open FlowMap (flow)

variable {L l l1 : ℝ → ℝ} {n : ℕ}

/-- **`res:product-quartic`(i)**: the variance of the energy error of the sampler for the product quartic. The limit is
positive at
every angle. -/
theorem energy_quartic : ∃ X : ℝ → ℝ, Vol L4 l4 m4 (p1 l4 m4) X ∧ (∀ Y, Vol L4 l4 m4 (p1 l4 m4) Y → ∀ r, 0 ≤ r → Y r = X r) ∧
    ∀ θ, 0 < θ → 0 < 2 * (Gam L4 l4 m4 X 0 - Gam L4 l4 m4 X θ) ∧ ∃ G : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → Tendsto (fun K : ℕ => Var[Wn L4 n (√((n : ℝ) + 1) * (θ / K)) K; rh L4 n]
      / (((n : ℝ) + 1) * (θ / K) ^ 4)) atTop
        (𝓝 (G n))) ∧ Tendsto G atTop (𝓝 (2 * (Gam L4 l4 m4 X 0 - Gam L4 l4 m4 X θ))) := by
  obtain ⟨X, V, U⟩ := vol_exists po4 (p1_obs quartic_pt)
  have h6 : ContDiff ℝ 6 L4 := by fun_prop
  exact ⟨X, V, U, fun θ hθ => ⟨quartic_pos V hθ, energy_var quartic_pt h6 V hθ⟩⟩

/-! ### The best angle without a Metropolis step -/

theorem max_exists {f : ℝ → ℝ} (cf : ContinuousOn f (Ioi 0)) {C : ℝ} (h0 : ∀ θ, 0 < θ → f θ ≤ C * θ)
    (h1 : ∀ θ, 0 < θ → f θ ≤ C / θ)
    (h2 : ∃ θ, 0 < θ ∧ 0 < f θ) : ∃ m, 0 < m ∧ 0 < f m ∧ ∀ θ, 0 < θ → f θ ≤ f m := by
  obtain ⟨t, t0, ft⟩ := h2
  have C0 : 0 < C := by
    by_contra h
    push Not at h
    nlinarith [h0 t t0]
  obtain ⟨a, ha⟩ : ∃ a, a = min t (f t / C) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = max t (C / f t) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; exact lt_min t0 (div_pos ft C0)
  have at' : a ≤ t := by rw [ha]; exact min_le_left _ _
  have tb : t ≤ b := by rw [hb]; exact le_max_left _ _
  obtain ⟨m, hm, M⟩ := isCompact_Icc.exists_isMaxOn (s := Icc a b) ⟨t, at', tb⟩ (cf.mono fun x hx => a0.trans_le hx.1)
  have Mt : f t ≤ f m := M ⟨at', tb⟩
  refine ⟨m, a0.trans_le hm.1, ft.trans_le Mt, fun θ hθ => ?_⟩
  rcases lt_or_ge θ a with h | h
  · have : θ < f t / C := h.trans_le (by rw [ha]; exact min_le_right _ _)
    rw [lt_div_iff₀ C0] at this
    linarith [h0 θ hθ]
  rcases lt_or_ge b θ with h' | h'
  · have : C / f t < θ := (show C / f t ≤ b by rw [hb]; exact le_max_right _ _).trans_lt h'
    rw [div_lt_iff₀ ft] at this
    refine ((h1 θ hθ).trans ?_).trans Mt
    rw [div_le_iff₀ hθ]; linarith
  · exact M ⟨h, h'⟩

theorem growth_x : ∀ ε > 0, ∃ C, ∀ x : ℝ, |x| ≤ C * exp (ε * L4 x) := fun ε hε => by
  refine ⟨1 + 1 / ε, fun x => ?_⟩
  have L0 : 0 ≤ L4 x := by simp only [L4]; positivity
  have h1 : 1 ≤ exp (ε * L4 x) := one_le_exp (by positivity)
  have h2 : L4 x ≤ 1 / ε * exp (ε * L4 x) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε]; linarith [add_one_le_exp (ε * L4 x)]
  have h3 : |x| ≤ 1 + L4 x := by
    simp only [L4]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1), sq_nonneg (x ^ 2)]
  linarith

theorem disp_fam : Fam L4 fun σ y => ((phi l4 σ y).1 - y.1) ^ 2 :=
  Fam.npow po4 ((Fam.flow po4 (fst_obs po4 growth_x).g0).sub (fst_obs po4 growth_x).g0) 2

/-- The displacement in terms of the energy. -/
theorem disp_le {θ : ℝ} (hθ : 0 ≤ θ) (y : LeapMap.Z) : ((phi l4 θ y).1 - y.1) ^ 2 ≤ 8 * En L4 y * θ ^ 2 ∧
    ((phi l4 θ y).1 - y.1) ^ 2 ≤ 8 * En L4 y := by
  have en : ∀ t, En L4 (phi l4 t y) = En L4 y := fun t => phi_en po4 t y
  have bd : ∀ w : LeapMap.Z, w.1 ^ 2 ≤ 2 * En L4 w ∧ w.2 ^ 2 ≤ 2 * En L4 w ∧ 0 ≤ En L4 w := fun w => by
    simp only [En, L4]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2, sq_nonneg (w.1 ^ 2)]
  obtain ⟨-, -, E0⟩ := bd y
  constructor
  · have d : ∀ t, HasDerivAt (fun t => (phi l4 t y).1) (phi l4 t y).2 t := fun t => by
      have := MeanFree.fst_deriv (phi_deriv po4 y t).hasDerivWithinAt (s := univ)
      rwa [hasDerivWithinAt_univ] at this
    have b : ∀ t ∈ (univ : Set ℝ), ‖(phi l4 t y).2‖ ≤ √(2 * En L4 y) := fun t _ => by
      rw [norm_eq_abs, ← en t]
      exact abs_le_sqrt (bd _).2.1
    have m := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (d t).hasDerivWithinAt) b (mem_univ 0)
      (mem_univ θ)
    rw [phi_zero po4, sub_zero, norm_eq_abs, norm_eq_abs] at m
    have m2 := pow_le_pow_left₀ (abs_nonneg _) m 2
    rw [sq_abs, mul_pow, sq_abs, sq_sqrt (by positivity)] at m2
    nlinarith [sq_nonneg θ, mul_nonneg E0 (sq_nonneg θ)]
  · have a := (bd (phi l4 θ y)).1
    rw [en θ] at a
    nlinarith [(bd y).1, sq_nonneg ((phi l4 θ y).1 + y.1)]

/-- The squared jump is at most `C θ²` and at most `C`. -/
theorem jp_bound : ∃ C, 0 ≤ C ∧ ∀ θ, 0 < θ → Jp L4 l4 θ ≤ C * θ ^ 2 ∧ Jp L4 l4 θ ≤ C := by
  have I : ∀ θ, Integrable (fun y => ((phi l4 θ y).1 - y.1) ^ 2) (mu L4) := fun θ => fam_int po4 disp_fam θ
  have IE : Integrable (fun y => En L4 y) (mu L4) := by
    have := fam_int po4 ((Fam.pot po4).add ((Fam.npow po4 (Fam.vel po4) 2).const_mul (1 / 2))) 0
    refine this.congr (.of_forall fun y => ?_)
    simp only [En]; ring
  refine ⟨8 * ∫ y, En L4 y ∂mu L4, mul_nonneg (by norm_num) (integral_nonneg fun y => by simp only [En, L4]; positivity),
    fun θ hθ => ⟨?_, ?_⟩⟩
  · refine (integral_mono (I θ) ((IE.const_mul 8).mul_const (θ ^ 2)) fun y => (disp_le hθ.le y).1).trans_eq ?_
    rw [integral_mul_const, integral_const_mul]
  · refine (integral_mono (I θ) (IE.const_mul 8) fun y => (disp_le hθ.le y).2).trans_eq ?_
    rw [integral_const_mul]

/-- The squared jump is positive at every angle. -/
theorem jp_pos {θ : ℝ} (hθ : 0 < θ) : 0 < Jp L4 l4 θ := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun e => ?_
  have z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (fam_int po4 disp_fam θ)).mp e.symm
  obtain ⟨a, -, ha⟩ := zero_at hθ 0
  have := MeanPositive.mu_open po4 (disp_fam.c1 θ) z (exp a, 0)
  rw [show (phi l4 θ (exp a, 0)).1 = 0 from ha, zero_sub, neg_sq] at this
  exact (pow_pos (exp_pos a) 2).ne' this

/-- **`res:product-quartic`(iii), the best angle without a Metropolis step**: the squared jump per unit of the angle has a
maximum. -/
theorem best_angle : ∃ m, 0 < m ∧ 0 < Jp L4 l4 m ∧ ∀ θ, 0 < θ → Jp L4 l4 θ / θ ≤ Jp L4 l4 m / m := by
  have c : Continuous (Jp L4 l4) := fam_cont po4 disp_fam
  obtain ⟨C, C0, hC⟩ := jp_bound
  obtain ⟨m, m0, -, hm⟩ := max_exists (f := fun θ => Jp L4 l4 θ / θ) (C := C)
    (c.continuousOn.div continuousOn_id fun x hx => (ne_of_gt hx))
    (fun θ hθ => by rw [div_le_iff₀ hθ]; linarith [(hC θ hθ).1, sq θ])
    (fun θ hθ => div_le_div_of_nonneg_right (hC θ hθ).2 hθ.le) ⟨1, one_pos, div_pos (jp_pos one_pos) one_pos⟩
  exact ⟨m, m0, jp_pos m0, hm⟩

end RTS.MeanQuartic
