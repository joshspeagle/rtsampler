import RTS.HighDim.ProductQuartic.ProductVarianceLowerBound

/-!
# Positivity of the limiting variance for the product quartic (paper: `res:product-quartic`(i))

The potential of one coordinate is `x²/2 + x⁴/4`. The free motion from `(A, 0)` turns around the origin with an angular
velocity of at
least `A / 3` (`ang_low`), so at every time `θ > 0` it passes the position `0` for arbitrarily large amplitudes `A`
(`zero_at`). At such
amplitudes the modifier changes by `-A⁶/12` up to terms of order `A⁵`, while the change is zero from the start `(0, 0)`.
Therefore the
change is not a function of the velocity alone, and `quartic_pos` follows from `MeanPositive.pos_of`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanAmplitude

open Sampler MartsLimit MeanStart MeanResponse MeanDuhamel MeanField MeanShadow MeanPositive
open PairLaw (mu En)
open MeanFree (Po phi phi_zero phi_en phi_deriv phi_cont)

/-- The potential of one coordinate of the product quartic, with three derivatives. -/
noncomputable abbrev L4 (x : ℝ) : ℝ := x ^ 2 / 2 + x ^ 4 / 4
abbrev l4 (x : ℝ) : ℝ := x + x ^ 3
abbrev m4 (x : ℝ) : ℝ := 1 + 3 * x ^ 2
abbrev k4 (x : ℝ) : ℝ := 6 * x

theorem po4 : Po L4 l4 m4 := MeanGauss.quartic_po

theorem quartic_pt : Pt L4 l4 m4 k4 where
  po := po4
  d2 x := by
    have := ((hasDerivAt_pow 2 x).const_mul 3).const_add 1
    exact this.congr_deriv (by push_cast; ring)
  g2 ε hε := by
    refine ⟨3 + 6 / ε, fun x => ?_⟩
    have L0 : 0 ≤ L4 x := by simp only [L4]; positivity
    have h1 : 1 ≤ exp (ε * L4 x) := one_le_exp (by positivity)
    have h2 : L4 x ≤ exp (ε * L4 x) / ε := by
      rw [le_div_iff₀ hε]; linarith [add_one_le_exp (ε * L4 x)]
    have h3 : |k4 x| ≤ 3 + 6 * L4 x := by
      simp only [k4, L4]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1), sq_nonneg (x ^ 2)]
    calc |k4 x| ≤ 3 * exp (ε * L4 x) + 6 * (exp (ε * L4 x) / ε) := by linarith
      _ = _ := by ring

/-! ### The motion from rest at a large amplitude -/

/-- The orbit from rest at the amplitude `A`. -/
noncomputable abbrev orb (A t : ℝ) : LeapMap.Z := phi l4 t (A, 0)

theorem orb_en (A t : ℝ) : (orb A t).1 ^ 2 / 2 + (orb A t).1 ^ 4 / 4 + (orb A t).2 ^ 2 / 2 = A ^ 2 / 2 + A ^ 4 / 4 := by
  have := phi_en po4 t (A, 0)
  simp only [En, L4] at this
  linarith

theorem orb_x {A : ℝ} (t : ℝ) : (orb A t).1 ^ 2 ≤ A ^ 2 := by
  have e := orb_en A t
  by_contra h
  push Not at h
  have : A ^ 4 ≤ (orb A t).1 ^ 4 := by nlinarith [sq_nonneg A, sq_nonneg (orb A t).1]
  nlinarith [sq_nonneg (orb A t).2]

theorem den_pos {A : ℝ} (hA : 0 < A) (t : ℝ) : 0 < A ^ 2 * (orb A t).1 ^ 2 + (orb A t).2 ^ 2 := by
  have e := orb_en A t
  rcases eq_or_ne (orb A t).1 0 with h | h
  · rw [h] at e ⊢
    have : 0 < A ^ 2 / 2 + A ^ 4 / 4 := by positivity
    nlinarith
  · positivity

/-- The angular velocity of `(A x, v)`. -/
noncomputable def ang (A t : ℝ) : ℝ :=
  A * ((orb A t).2 ^ 2 + (orb A t).1 * l4 (orb A t).1) / (A ^ 2 * (orb A t).1 ^ 2 + (orb A t).2 ^ 2)

theorem ang_low {A : ℝ} (hA : 0 < A) (t : ℝ) : A / 3 ≤ ang A t := by
  have e := orb_en A t
  have hx := orb_x (A := A) t
  rw [ang, le_div_iff₀ (den_pos hA t)]
  generalize (orb A t).1 = x at *
  generalize (orb A t).2 = v at *
  have h1 : A ^ 2 * x ^ 2 ≤ A ^ 2 * A ^ 2 := by gcongr
  have h2 : A ^ 2 * x ^ 2 + v ^ 2 ≤ 3 * (v ^ 2 + x * l4 x) := by
    simp only [l4]
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg A]
  nlinarith

theorem ang_cont : Continuous fun p : ℝ × ℝ => ang (exp p.1) p.2 := by
  have c : Continuous fun p : ℝ × ℝ => orb (exp p.1) p.2 := by
    have c2 : Continuous fun p : ℝ × ℝ => ((p.2, (exp p.1, 0)) : ℝ × LeapMap.Z) := by fun_prop
    exact (phi_cont po4).comp c2
  have c1 := continuous_fst.comp c
  have c2 := continuous_snd.comp c
  have ce : Continuous fun p : ℝ × ℝ => exp p.1 := by fun_prop
  simp only [Function.comp_def] at c1 c2
  unfold ang
  refine Continuous.div (ce.mul ((c2.pow 2).add (c1.mul (c1.add (c1.pow 3))))) (((ce.pow 2).mul (c1.pow 2)).add (c2.pow 2))
    fun p => ?_
  exact (den_pos (exp_pos p.1) p.2).ne'

theorem ang_time (a : ℝ) : Continuous fun t => ang (exp a) t := by
  have := Continuous.comp (g := fun p : ℝ × ℝ => ang (exp p.1) p.2) ang_cont (Continuous.prodMk_right a)
  simpa only [Function.comp_def] using this

/-- The angle at time `θ`. -/
noncomputable def al (a θ : ℝ) : ℝ := ∫ t in (0 : ℝ)..θ, ang (exp a) t

theorem al_cont (θ : ℝ) : Continuous fun a => al a θ :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun a t => ang (exp a) t) ang_cont 0 θ

theorem al_low {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) : θ * (exp a / 3) ≤ al a θ := by
  have m := intervalIntegral.integral_mono_on hθ (intervalIntegrable_const (c := exp a / 3) (μ := volume))
    ((ang_time a).intervalIntegrable 0 θ)
    (fun t _ => ang_low (exp_pos a) t)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at m
  exact m

/-- The motion in polar coordinates: `A x sin α + v cos α = 0`. -/
theorem polar (a θ : ℝ) : exp a * (orb (exp a) θ).1 * sin (al a θ) + (orb (exp a) θ).2 * cos (al a θ) = 0 := by
  obtain ⟨A, hA⟩ : ∃ A, A = exp a := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; exact exp_pos a
  have c : Continuous fun t => ang A t := by rw [hA]; exact ang_time a
  have co : Continuous fun t => orb A t := MeanFree.phi_cont_time po4 (A, 0)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ → ℝ, κ = fun t => (A ^ 2 * (orb A t).1 - l4 (orb A t).1) * (orb A t).2 / (A ^ 2 * (orb A t).1 ^ 2 +
    (orb A t).2 ^ 2) :=
    ⟨_, rfl⟩
  have cκ : Continuous κ := by
    rw [hκ]
    refine Continuous.div ?_ ?_ fun t => (den_pos A0 t).ne'
    · have c1 := continuous_fst.comp co
      have c2 := continuous_snd.comp co
      simp only [Function.comp_def] at c1 c2
      exact ((continuous_const.mul c1).sub (c1.add (c1.pow 3))).mul c2
    · have c1 := continuous_fst.comp co
      have c2 := continuous_snd.comp co
      simp only [Function.comp_def] at c1 c2
      exact (continuous_const.mul (c1.pow 2)).add (c2.pow 2)
  have dα : ∀ t, HasDerivAt (al a) (ang A t) t := fun t => by
    have : al a = fun t => ∫ s in (0 : ℝ)..t, ang A s := by funext t; rw [al, hA]
    rw [this]; exact c.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have dx : ∀ t, HasDerivAt (fun t => (orb A t).1) (orb A t).2 t := fun t => by
    have := MeanFree.fst_deriv (phi_deriv po4 (A, 0) t).hasDerivWithinAt (s := univ)
    rwa [hasDerivWithinAt_univ] at this
  have dv : ∀ t, HasDerivAt (fun t => (orb A t).2) (-l4 (orb A t).1) t := fun t => by
    have := MeanFree.snd_deriv (phi_deriv po4 (A, 0) t).hasDerivWithinAt (s := univ)
    rwa [hasDerivWithinAt_univ] at this
  have dU : ∀ t, HasDerivAt (fun t => A * (orb A t).1 * sin (al a t) + (orb A t).2 * cos (al a t))
      (κ t * (A * (orb A t).1 * sin (al a t) + (orb A t).2 * cos (al a t))) t := fun t => by
    have h := (((dx t).const_mul A).fun_mul (dα t).sin).fun_add ((dv t).fun_mul (dα t).cos)
    refine h.congr_deriv ?_
    have p := (den_pos A0 t).ne'
    rw [hκ, ang]
    beta_reduce
    generalize (orb A t).1 = x at *
    generalize (orb A t).2 = v at *
    generalize sin (al a t) = s
    generalize cos (al a t) = q
    field_simp; ring
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -|θ|) (b := |θ|)).exists_bound_of_continuousOn cκ.continuousOn
  have g := MeanFree.gron (K := K) (T := |θ|) (fun s _ => dU s) (fun s hs => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK s (abs_le.mp hs)) (norm_nonneg _)) (le_refl |θ|)
  have z : A * (orb A 0).1 * sin (al a 0) + (orb A 0).2 * cos (al a 0) = 0 := by
    have : orb A 0 = (A, 0) := phi_zero po4 (A, 0)
    rw [this, al, intervalIntegral.integral_same]; simp
  rw [z, norm_zero, zero_mul] at g
  rw [← hA]
  exact norm_le_zero_iff.mp g

/-- **At every time the motion passes the origin for arbitrarily large amplitudes.** -/
theorem zero_at {θ : ℝ} (hθ : 0 < θ) (R : ℝ) : ∃ a, R ≤ a ∧ (orb (exp a) θ).1 = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((al R θ - π / 2) / π)
  have k1 : al R θ ≤ π / 2 + k * π := by
    rw [div_le_iff₀ pi_pos] at hk; linarith
  obtain ⟨b, hb, h2⟩ : ∃ b, R ≤ b ∧ π / 2 + k * π ≤ al b θ := by
    refine ⟨max R (3 * (π / 2 + k * π) / θ), le_max_left _ _, ?_⟩
    refine le_trans ?_ (al_low hθ.le _)
    have h1 := add_one_le_exp (max R (3 * (π / 2 + k * π) / θ))
    have h3 := le_max_right R (3 * (π / 2 + k * π) / θ)
    have h4 : 3 * (π / 2 + k * π) / θ ≤ exp (max R (3 * (π / 2 + k * π) / θ)) := by linarith
    rw [div_le_iff₀ hθ] at h4
    linarith
  obtain ⟨a, ha, e⟩ := intermediate_value_Icc hb (al_cont θ).continuousOn ⟨k1, h2⟩
  refine ⟨a, ha.1, ?_⟩
  have p := polar a θ
  beta_reduce at e
  rw [e] at p
  have c0 : cos (π / 2 + k * π) = 0 := by rw [cos_add_nat_mul_pi, cos_pi_div_two, mul_zero]
  have s0 : sin (π / 2 + k * π) ≠ 0 := by rw [sin_add_nat_mul_pi, sin_pi_div_two, mul_one]; exact pow_ne_zero _ (by norm_num)
  rw [c0, mul_zero, add_zero] at p
  rcases mul_eq_zero.mp p with h | h
  · exact (mul_eq_zero.mp h).resolve_left (exp_pos a).ne'
  · exact absurd h s0

/-! ### The change of the modifier -/

theorem at_zero (X : ℝ → ℝ) (θ : ℝ) : Psi l4 m4 X θ (0, 0) = 0 := by
  have h : ∀ t, orb 0 t = (0, 0) := fun t => by
    have e := orb_en 0 t
    have x0 : (orb 0 t).1 = 0 := by
      have := orb_x (A := 0) t
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by simpa using this) (sq_nonneg _))
    rw [x0] at e
    have v0 : (orb 0 t).2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    exact Prod.ext x0 v0
  simp only [orb] at h
  simp [Psi, h, pw]

theorem at_large {X : ℝ → ℝ} (cX : Continuous X) {θ : ℝ} (hθ : 0 < θ) : ∃ A, Psi l4 m4 X θ (A, 0) < 0 := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (f := fun s => X (θ - s)) (s := uIcc 0 θ) (by fun_prop)
  obtain ⟨a, ha, h0⟩ := zero_at hθ (max 0 (48 * (|M| * θ)))
  obtain ⟨A, hA⟩ : ∃ A, A = exp a := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by rw [hA]; exact one_le_exp ((le_max_left _ _).trans ha)
  have A2 : 48 * (|M| * θ) < A := by
    have := add_one_le_exp a
    have := (le_max_right 0 (48 * (|M| * θ))).trans ha
    rw [hA]; linarith
  rw [← hA] at h0
  refine ⟨A, ?_⟩
  have b : |∫ s in (0 : ℝ)..θ, X (θ - s) * pw l4 (phi l4 s (A, 0))| ≤ |M| * (4 * A ^ 5) * |θ - 0| := by
    rw [← norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [norm_mul]
    refine mul_le_mul ((hM s (uIoc_subset_uIcc hs)).trans (le_abs_self M)) ?_ (norm_nonneg _) (abs_nonneg _)
    have e := orb_en A s
    have hx := orb_x (A := A) s
    rw [pw, norm_eq_abs, abs_mul]
    change |(orb A s).2| * |l4 (orb A s).1| ≤ _
    generalize (orb A s).1 = x at *
    generalize (orb A s).2 = v at *
    have A0 : 0 ≤ A := by linarith
    have x1 : |x| ≤ A := abs_le_of_sq_le_sq hx A0
    have v1 : |v| ≤ 2 * A ^ 2 := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have : A ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ A1 (by norm_num)
      nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]
    have l0 : |l4 x| ≤ 2 * A ^ 3 := by
      have : A ≤ A ^ 3 := le_self_pow₀ A1 (by norm_num)
      calc |x + x ^ 3| ≤ |x| + |x| ^ 3 := (abs_add_le _ _).trans (by rw [abs_pow])
        _ ≤ A + A ^ 3 := by gcongr
        _ ≤ _ := by linarith
    calc _ ≤ (2 * A ^ 2) * (2 * A ^ 3) := mul_le_mul v1 l0 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [sub_zero, abs_of_pos hθ] at b
  have b2 := (abs_le.mp b).2
  have e1 : p1 l4 m4 (phi l4 θ (A, 0)) ≤ 0 := by
    change (phi l4 θ (A, 0)).1 = 0 at h0
    rw [p1, h0]; simp only [m4, l4]
    nlinarith [sq_nonneg (phi l4 θ (A, 0)).2]
  have e2 : A ^ 6 / 12 ≤ p1 l4 m4 (A, 0) := by
    simp only [p1, m4, l4]
    nlinarith [sq_nonneg A, sq_nonneg (A ^ 2)]
  have A5 : 0 < A ^ 5 := by positivity
  have fin : |M| * (4 * A ^ 5) * θ < A ^ 6 / 12 := by
    have : (48 * (|M| * θ)) * A ^ 5 < A * A ^ 5 := mul_lt_mul_of_pos_right A2 A5
    nlinarith
  rw [Psi]; linarith

/-- **`res:product-quartic`(i), positivity**: for the product quartic the limiting variance is positive at every angle `θ >
0`. -/
theorem quartic_pos {X : ℝ → ℝ} (V : Vol L4 l4 m4 (p1 l4 m4) X) {θ : ℝ} (hθ : 0 < θ) :
    0 < 2 * (Gam L4 l4 m4 X 0 - Gam L4 l4 m4 X θ) := by
  obtain ⟨A, hA⟩ := at_large V.1 hθ
  exact pos_of quartic_pt V hθ.le (x := A) (x' := 0) (v := 0) (by rw [at_zero]; exact hA.ne)

end RTS.MeanAmplitude
