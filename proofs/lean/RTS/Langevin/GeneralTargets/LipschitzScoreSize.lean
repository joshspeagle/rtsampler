import RTS.Accuracy.BiasSize.PoissonGradientEveryFriction
import RTS.Dynamics.PolarGaussian.GaussianNormMoments
import RTS.Dynamics.PolarGaussian.ShiftedGaussianNoise
/-!
# The size of a Lipschitz score in high dimension (paper: `thm:langevin-general`)

`Tar U s M` is the target `π ∝ e^{-U}` with the score `s = -∇U` and its Lipschitz constant `M`. Under `π` the score is sub-Gaussian with a
constant that contains only `M` (`exp_inner`, `exp_sq`). So `|s|²/D` has moments that do not depend on the dimension `D` (`mom`), and its part
above the level `4 M` has a mean of at most `8 M / D` (`tail`). The standard normal law is the case `U = |x|²/2`, `M = 1` (`gauss_tar`), which
gives the moments of a normal vector (`gauss_mom`).

The modules of this group are `GelScore`, `GelKick` (expansion of the kick), `GelNoise` (means over one normal vector), `GelVel` (the velocity in
one step), `GelStep` (inequalities between real numbers), `GelOne` (one step of both chains), `GelRef` (the reference chain), `GelRay` (the ray
tracer in the original units), `GelRun` (many steps), `GelMain` (the comparison with the reference chain), `GelProd` (one coordinate of a
symmetric target), `GelCoord` (product targets) and `GelEx` (batches and examples).

The comparison with the Langevin equation is in `GelOde` (its solutions), `GelBm` (the Brownian motion), `GelPath` (one step of the equation),
`GelErr` (the error along one path), `GelMean` (its mean), `GelLang` (the theorem of the paper), `GelMany` (its coordinates), `GelLangEx`
(examples), `GelIndep` (the coordinates are independent copies) and `GelStat` (the invariant law).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The target.** The potential `U` has the gradient `-s`, the score `s` has a continuous derivative and the Lipschitz constant `M`, and
`e^{-U}` is integrable. -/
structure Tar (U : E → ℝ) (s : E → E) (M : ℝ) : Prop where
  grad : ∀ x, HasGradientAt U (-(s x)) x
  C1 : ContDiff ℝ 1 s
  M0 : 0 < M
  lip : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖
  int : Integrable fun x => exp (-U x)

/-- The law with the density `e^{-U}`, up to the normalizing constant. -/
noncomputable def law (U : E → ℝ) : Measure E := volume.tilted fun x => -U x

variable {U : E → ℝ} {s : E → E} {M : ℝ}

theorem Tar.prob (T : Tar U s M) : IsProbabilityMeasure (law U) := isProbabilityMeasure_tilted T.int

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem descent_of [CompleteSpace E] (hU : ∀ x, HasGradientAt U (-(s x)) x) (lip : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) (x w : E) :
    U (x + w) ≤ U x - ⟪s x, w⟫ + M / 2 * ‖w‖ ^ 2 := by
  have lin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => U (x + t • w) + t * ⟪s x, w⟫ - M / 2 * ‖w‖ ^ 2 * t ^ 2)
      (⟪-(s (x + t • w)), w⟫ + ⟪s x, w⟫ - M * ‖w‖ ^ 2 * t) t := fun t => by
    have h1 := (hU (x + t • w)).hasFDerivAt.comp_hasDerivAt t (lin t)
    have h2 := (h1.add ((hasDerivAt_id t).mul_const ⟪s x, w⟫)).sub (((hasDerivAt_id t).pow 2).const_mul (M / 2 * ‖w‖ ^ 2))
    refine h2.congr_deriv ?_
    simp [InnerProductSpace.toDual_apply_apply]; ring
  have anti : AntitoneOn (fun t : ℝ => U (x + t • w) + t * ⟪s x, w⟫ - M / 2 * ‖w‖ ^ 2 * t ^ 2) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(d t).deriv]
    have h := (le_abs_self _).trans (abs_real_inner_le_norm (s x - s (x + t • w)) w)
    have l := lip x (x + t • w)
    have n : ‖x - (x + t • w)‖ = t * ‖w‖ := by rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    rw [n] at l
    have k := mul_le_mul_of_nonneg_right l (norm_nonneg w)
    rw [inner_sub_left] at h
    rw [inner_neg_left]
    nlinarith
  have := anti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, one_pow, mul_one] at this
  linarith

theorem Tar.cont (T : Tar U s M) : Continuous s := T.C1.continuous

theorem Tar.contU (T : Tar U s M) : Continuous U := continuous_iff_continuousAt.mpr fun x => (T.grad x).continuousAt

/-- **The score is sub-Gaussian under the target**, `E exp(s(x)·w) ≤ exp(M |w|²/2)`. -/
theorem exp_inner (T : Tar U s M) (w : E) :
    ∫⁻ x, ENNReal.ofReal (exp ⟪s x, w⟫) ∂law U ≤ ENNReal.ofReal (exp (M / 2 * ‖w‖ ^ 2)) := by
  have cU := T.contU
  have cs := T.cont
  haveI := T.prob
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ x : E, exp (-U x) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; exact integral_nonneg fun x => (exp_pos _).le
  have one : ∫⁻ x, ENNReal.ofReal (exp (-U x) / Z) = 1 := by
    have h : ∫⁻ _, 1 ∂law U = 1 := by rw [lintegral_one, measure_univ]
    rw [law, lintegral_tilted] at h
    simpa [← hZ] using h
  have m : Measurable fun x => ENNReal.ofReal (exp (-U x) / Z) :=
    (by fun_prop : Continuous fun x => exp (-U x) / Z).measurable.ennreal_ofReal
  rw [law, lintegral_tilted, ← hZ]
  calc ∫⁻ x, ENNReal.ofReal (exp (-U x) / Z) * ENNReal.ofReal (exp ⟪s x, w⟫)
      ≤ ∫⁻ x, ENNReal.ofReal (exp (M / 2 * ‖w‖ ^ 2)) * ENNReal.ofReal (exp (-U (x + w)) / Z) := lintegral_mono fun x => by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, ← exp_add, ← mul_div_assoc, ← exp_add]
        have := descent_of T.grad T.lip x w
        exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) Z0
    _ = ENNReal.ofReal (exp (M / 2 * ‖w‖ ^ 2)) * ∫⁻ x, ENNReal.ofReal (exp (-U (x + w)) / Z) :=
        lintegral_const_mul _ (m.comp (measurable_add_const w))
    _ = ENNReal.ofReal (exp (M / 2 * ‖w‖ ^ 2)) := by
        rw [lintegral_add_right_eq_self (μ := (volume : Measure E)) (fun x => ENNReal.ofReal (exp (-U x) / Z)) w, one, mul_one]

/-- **The exponential moment of the squared score.** -/
theorem exp_sq (T : Tar U s M) {lam : ℝ} (l0 : 0 ≤ lam) (l1 : 2 * lam * M < 1) :
    ∫⁻ x, ENNReal.ofReal (exp (lam * ‖s x‖ ^ 2)) ∂law U ≤ ENNReal.ofReal ((1 - 2 * lam * M) ^ (-(Module.finrank ℝ E / 2 : ℝ))) := by
  have cs := T.cont
  haveI := T.prob
  have q : √(2 * lam) ^ 2 = 2 * lam := sq_sqrt (by positivity)
  have e : ∀ x, ENNReal.ofReal (exp (lam * ‖s x‖ ^ 2)) = ∫⁻ z, ENNReal.ofReal (exp ⟪z, √(2 * lam) • s x⟫) ∂stdGaussian E := fun x => by
    rw [ShiftedNoise.lintegral_exp_inner, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, q]
    congr 2; ring
  simp only [e]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
  have r : ∀ z, ∫⁻ x, ENNReal.ofReal (exp ⟪z, √(2 * lam) • s x⟫) ∂law U ≤ ENNReal.ofReal (exp (lam * M * ‖z‖ ^ 2)) := fun z => by
    have h := exp_inner T (√(2 * lam) • z)
    have k : ∀ x, ⟪z, √(2 * lam) • s x⟫ = ⟪s x, √(2 * lam) • z⟫ := fun x => by
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    simp only [k]
    refine h.trans (le_of_eq ?_)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, q]; congr 2; ring
  refine (lintegral_mono r).trans (le_of_eq ?_)
  rw [NoiseMoments.lintegral_exp_sq (by linarith)]
  congr 2; ring

/-- `(1 - 1/D)^{-D/2} ≤ 2` for `D ≥ 2`. -/
theorem bern {D : ℝ} (hD : 2 ≤ D) : (1 - 1 / D) ^ (-(D / 2)) ≤ 2 := by
  have d0 : 0 < D := by linarith
  have h := one_add_mul_self_le_rpow_one_add (s := -(1 / D)) (by rw [neg_le_neg_iff, div_le_one d0]; linarith) (p := D / 2) (by linarith)
  have e : 1 + D / 2 * -(1 / D) = 1 / 2 := by field_simp; norm_num
  rw [e, ← sub_eq_add_neg] at h
  have p : 0 ≤ 1 - 1 / D := by rw [sub_nonneg, div_le_one d0]; linarith
  rw [rpow_neg p]
  exact (inv_anti₀ (by norm_num) h).trans (by norm_num)

/-- The normalized squared score has an exponential moment that does not depend on the dimension. -/
theorem exp_norm (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) :
    ∫⁻ x, ENNReal.ofReal (exp (‖s x‖ ^ 2 / Module.finrank ℝ E / (2 * M))) ∂law U ≤ 2 := by
  have d : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have M0 := T.M0
  have d0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have k : 2 * (1 / (2 * M * Module.finrank ℝ E)) * M = 1 / Module.finrank ℝ E := by field_simp
  have h := exp_sq T (lam := 1 / (2 * M * Module.finrank ℝ E)) (by positivity) (by rw [k, div_lt_one d0]; linarith)
  rw [k] at h
  have e : ∀ x, ‖s x‖ ^ 2 / Module.finrank ℝ E / (2 * M) = 1 / (2 * M * Module.finrank ℝ E) * ‖s x‖ ^ 2 := fun x => by
    field_simp
  simp only [e]
  refine h.trans ?_
  have := ENNReal.ofReal_le_ofReal (bern d)
  rwa [ENNReal.ofReal_ofNat] at this

/-- **Moments of the normalized score** `|s|²/D`, without the dimension. -/
theorem mom (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((‖s x‖ ^ 2 / Module.finrank ℝ E) ^ k) ∂law U ≤ ENNReal.ofReal (2 * (k ! * (2 * M) ^ k)) := by
  have M0 := T.M0
  have cs := T.cont
  have p : ∀ x, ENNReal.ofReal ((‖s x‖ ^ 2 / Module.finrank ℝ E) ^ k) ≤
      ENNReal.ofReal (k ! * (2 * M) ^ k) * ENNReal.ofReal (exp (‖s x‖ ^ 2 / Module.finrank ℝ E / (2 * M))) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := pow_div_factorial_le_exp (x := ‖s x‖ ^ 2 / Module.finrank ℝ E / (2 * M)) (by positivity) k
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
    linarith
  refine (lintegral_mono p).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right (exp_norm T hD) _).trans (le_of_eq ?_)
  rw [show (2 : ℝ) * (k ! * (2 * M) ^ k) = k ! * (2 * M) ^ k * 2 by ring,
    ENNReal.ofReal_mul (p := k ! * (2 * M) ^ k) (by positivity), ENNReal.ofReal_ofNat]

/-- **Large values of the score.** The part of `|s|²/D` above the level `4 M` has a mean of at most `8 M / D`. -/
theorem tail (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) :
    ∫⁻ x, ENNReal.ofReal (if 4 * M < ‖s x‖ ^ 2 / Module.finrank ℝ E then ‖s x‖ ^ 2 / Module.finrank ℝ E else 0) ∂law U ≤
      ENNReal.ofReal (8 * M / Module.finrank ℝ E) := by
  have M0 := T.M0
  have cs := T.cont
  obtain ⟨D, hd⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have d : (2 : ℝ) ≤ D := by rw [hd]; exact_mod_cast hD
  have d0 : 0 < D := by linarith
  rw [← hd]
  have k : 2 * (1 / (4 * M)) * M = 1 / 2 := by field_simp; norm_num
  have h := exp_sq T (lam := 1 / (4 * M)) (by positivity) (by rw [k]; norm_num)
  rw [k, ← hd] at h
  have two : ((1 : ℝ) - 1 / 2) ^ (-(D / 2)) = exp (D / 2 * log 2) := by
    rw [rpow_def_of_pos (by norm_num)]
    congr 1
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv]; ring
  rw [two] at h
  have p : ∀ x, ENNReal.ofReal (if 4 * M < ‖s x‖ ^ 2 / D then ‖s x‖ ^ 2 / D else 0) ≤
      ENNReal.ofReal (8 * M / D * exp (-(D / 2 * log 2))) * ENNReal.ofReal (exp (1 / (4 * M) * ‖s x‖ ^ 2)) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with c
    · obtain ⟨r, hr⟩ : ∃ r, r = ‖s x‖ ^ 2 / D := ⟨_, rfl⟩
      rw [← hr] at c ⊢
      have r1 : ‖s x‖ ^ 2 = r * D := by rw [hr]; field_simp
      have l2 : log 2 ≤ 1 := by have := log_two_lt_d9; linarith
      have a1 : r * D / (8 * M) ≤ exp (r * D / (8 * M)) := (by linarith [add_one_le_exp (r * D / (8 * M))])
      have a2 : D / 2 * log 2 ≤ r * D / (8 * M) := by
        have b1 : D / 2 * log 2 ≤ D / 2 := by nlinarith
        have b2 : D / 2 ≤ r * D / (8 * M) := by rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith
      have a3 : r * D / (8 * M) ≤ -(D / 2 * log 2) + 1 / (4 * M) * ‖s x‖ ^ 2 := by
        have : 1 / (4 * M) * ‖s x‖ ^ 2 = 2 * (r * D / (8 * M)) := by rw [r1]; field_simp; ring
        linarith
      rw [mul_assoc, ← exp_add]
      calc r = 8 * M / D * (r * D / (8 * M)) := by field_simp
        _ ≤ 8 * M / D * exp (-(D / 2 * log 2) + 1 / (4 * M) * ‖s x‖ ^ 2) := by
            have := a1.trans (exp_le_exp.mpr a3)
            gcongr
    · positivity
  refine (lintegral_mono p).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right h _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-! ### The standard normal law -/

/-- The standard normal law is the target with `U = |x|²/2`, `s = -x` and `M = 1`. -/
theorem gauss_tar : Tar (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) 1 where
  grad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
    · ext v; simp
    · ring
  C1 := contDiff_neg
  M0 := one_pos
  lip x y := by rw [one_mul, ← neg_sub', norm_neg]
  int := by
    have h := GaussianStart.integrable_exp (E := E)
    refine h.congr (.of_forall fun x => ?_)
    simp only; congr 1; ring

theorem gauss_law : law (fun x : E => ‖x‖ ^ 2 / 2) = stdGaussian E := HypoGrad.gauss_law

/-- Moments of `|ζ|²/D` for a standard normal vector `ζ`, without the dimension. -/
theorem gauss_mom (hD : 2 ≤ Module.finrank ℝ E) (k : ℕ) :
    ∫⁻ x : E, ENNReal.ofReal ((‖x‖ ^ 2 / Module.finrank ℝ E) ^ k) ∂stdGaussian E ≤ ENNReal.ofReal (2 * (k ! * 2 ^ k)) := by
  have h := mom (gauss_tar (E := E)) hD k
  simpa only [gauss_law, norm_neg, mul_one] using h

end RTS.GelScore
