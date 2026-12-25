import RTS.Bias.AveragedStep.NoiseSource

/-!
# The noise source to fourth order (paper: `lem:g4`, `lem:onestep-noise`, `thm:averaged`(iii))

The averaged DKD step at `(x', u')` is the Gaussian mean of `ρ(y - (h/2) U, U) Z^{-(D-1)}` over the kick
`U = K^{-hc s(y) - hcσ ζ} u'` with `y = x' - (h/2) u'`. For `ρ₀ = e^{-L}` the density before the kick is expanded in `h` up to the
order `h²`, and the three averages `AvgKickMean.mean_Q`, `mean_V`, `mean_G` give the noise term up to `O(σ² h⁵)`.

* `noise_at`: the noise term at the midpoint `y`.
* `noise_second`: the noise term at the end point `x'`.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgFourth

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean AvgKickMean AvgNoise AvgStep AvgWord AvgSource
open ShadowThm FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

/-! ### Derivatives along curves -/

theorem der_L (hL : Differentiable ℝ L) {p : ℝ → E} {p' : E} {t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun h => L (p h)) (-⟪scr L (p t), p'⟫) t := by
  have h1 := (hL (p t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hp
  refine h1.congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, scr, inner_neg_left, neg_neg]

theorem der_exp (hL : Differentiable ℝ L) {p : ℝ → E} {p' : E} {t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun h => exp (-L (p h))) (⟪scr L (p t), p'⟫ * exp (-L (p t))) t := by
  refine (der_L hL hp).fun_neg.exp.congr_deriv ?_
  ring

theorem cd_grad {k : ℕ} (hL : ContDiff ℝ (k + 1 : ℕ) L) : ContDiff ℝ k (gradient L) := by
  have h1 : ContDiff ℝ k (fderiv ℝ L) := hL.fderiv_right (by norm_cast)
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp h1

theorem cd_Hess {k : ℕ} (hL : ContDiff ℝ (k + 2 : ℕ) L) : ContDiff ℝ k (Hess L) :=
  (cd_grad (k := k + 1) (by exact_mod_cast hL)).fderiv_right (by norm_cast)

theorem der_scr (hL : ContDiff ℝ 2 L) {p : ℝ → E} {p' : E} {t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun h => scr L (p h)) (-(Hess L (p t) p')) t := by
  have h1 : Differentiable ℝ (gradient L) := (cd_grad (k := 1) (by exact_mod_cast hL)).differentiable (by norm_num)
  exact ((h1 (p t)).hasFDerivAt.comp_hasDerivAt t hp).fun_neg

/-! ### The scalars of the expansion -/

/-- `uᵀ H u` -/
noncomputable def hu (L : E → ℝ) (x u : E) : ℝ := ⟪Hess L x u, u⟫

/-- `tr H` -/
noncomputable def th (L : E → ℝ) (x : E) : ℝ := LinearMap.trace ℝ E (Hess L x : E →ₗ[ℝ] E)

/-- The Hessian as a bilinear form. -/
noncomputable def bH (L : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp (Hess L x)

/-- The form `a, b ↦ (a·s) (b·s)`. -/
noncomputable def bS (L : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ (scr L x)).smulRight (innerSL ℝ (scr L x))

theorem bH_apply (x a b : E) : bH L x a b = ⟪Hess L x a, b⟫ := rfl

theorem bS_apply (x a b : E) : bS L x a b = ⟪scr L x, a⟫ * ⟪scr L x, b⟫ := by simp [bS]

theorem hess_symm (hL : ContDiff ℝ 2 L) (x a b : E) : ⟪Hess L x a, b⟫ = ⟪Hess L x b, a⟫ := by
  have h1 : Differentiable ℝ (gradient L) := (cd_grad (k := 1) (by exact_mod_cast hL)).differentiable (by norm_num)
  have h2 : ∀ a b, ⟪Hess L x a, b⟫ = fderiv ℝ (fderiv ℝ L) x a b := fun a b => by
    have e : fderiv ℝ L = fun y => InnerProductSpace.toDual ℝ E (gradient L y) := by
      funext y; simp [gradient]
    have h3 : HasFDerivAt (fun y => InnerProductSpace.toDual ℝ E (gradient L y))
        ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp (Hess L x)) x :=
      ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp x (h1 x).hasFDerivAt
    rw [e, h3.fderiv]
    rfl
  rw [h2, h2]
  exact (hL.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b

theorem tr_bH (x : E) : tr (bH L x) = th L x := by
  rw [tr, th, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_congr rfl fun i _ => by rw [bH_apply, real_inner_comm]; rfl

theorem tr_bS (x : E) : tr (bS L x) = ‖scr L x‖ ^ 2 := by
  rw [tr, ← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (scr L x)]
  exact Finset.sum_congr rfl fun i _ => by rw [bS_apply, real_inner_comm, Real.norm_eq_abs, sq_abs, sq]

theorem tr_lin (a b : ℝ) (M N : E →L[ℝ] E →L[ℝ] ℝ) : tr (a • M + b • N) = a * tr M + b * tr N := by
  simp only [tr, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

theorem cd_bH {k : ℕ} (hL : ContDiff ℝ (k + 2 : ℕ) L) : ContDiff ℝ k (bH L) := by
  have h : ContDiff ℝ k fun x => (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) (innerSL ℝ)) (Hess L x) :=
    (ContinuousLinearMap.contDiff _).comp (cd_Hess hL)
  exact h

theorem cd_hu {k : ℕ} (hL : ContDiff ℝ (k + 2 : ℕ) L) : ContDiff ℝ k fun p : E × E => hu L p.1 p.2 :=
  ((cd_Hess hL).comp contDiff_fst |>.clm_apply contDiff_snd).inner ℝ contDiff_snd

theorem cd_th {k : ℕ} (hL : ContDiff ℝ (k + 2 : ℕ) L) : ContDiff ℝ k (th L) := by
  have : th L = fun x => ∑ i, ⟪stdOrthonormalBasis ℝ E i, Hess L x (stdOrthonormalBasis ℝ E i)⟫ := by
    funext x; rw [th, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]; rfl
  rw [this]
  exact ContDiff.sum fun i _ => contDiff_const.inner ℝ ((cd_Hess hL).clm_apply contDiff_const)

/-! ### Taylor expansions in the step size -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Taylor expansion in the last variable, uniformly on bounded sets. -/
theorem tay {k : ℕ} {F : X × ℝ → ℝ} (hF : ContDiff ℝ k F) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x h, ‖x‖ ≤ R → |h| ≤ 1 →
    |F (x, h) - ∑ i ∈ Finset.range k, h ^ i / i ! * (dh^[i] F) (x, 0)| ≤ C * |h| ^ k := by
  obtain ⟨C, C0, hC⟩ := line hF (max R 0) 1
  have d1 : ‖((0 : X), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  refine ⟨C, C0, fun x h hx hh => ?_⟩
  have k1 := hC (x, 0) (0, 1) (by rw [Prod.norm_def, norm_zero]; exact max_le_max hx le_rfl) h (by rw [d1, mul_one]; exact hh)
  have e : ∀ i ∈ Finset.range k, der F i (x, 0) (0, 1) = (dh^[i] F) (x, 0) := fun i hi => by
    have hik := Finset.mem_range.mp hi
    have := der_of_chain hF (x, (0 : ℝ)) (0, 1) (f := fun i t => (dh^[i] F) (x, t)) (fun t => by simp) (fun i hi t => by
      have hd : Differentiable ℝ (dh^[i] F) :=
        (contDiff_iter (k := 1) i (hF.of_le (by norm_cast; omega))).differentiable (by norm_num)
      simpa only [Function.iterate_succ_apply'] using hasDerivAt_dh hd x t) i hik.le 0
    simpa using this
  rw [Finset.sum_congr rfl fun i hi => by rw [e i hi], d1, mul_one] at k1
  simpa using k1

/-- First order. -/
theorem tay1 {F : X × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x h, ‖x‖ ≤ R → |h| ≤ 1 →
    |F (x, h) - F (x, 0)| ≤ C * |h| := by
  obtain ⟨C, C0, hC⟩ := tay (k := 1) (by exact_mod_cast hF) R
  exact ⟨C, C0, fun x h hx hh => by simpa using hC x h hx hh⟩

/-- Second order. -/
theorem tay2 {F : X × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x h d, ‖x‖ ≤ R → |h| ≤ 1 →
    HasDerivAt (fun h => F (x, h)) d 0 → |F (x, h) - F (x, 0) - h * d| ≤ C * |h| ^ 2 := by
  obtain ⟨C, C0, hC⟩ := tay (k := 2) (by exact_mod_cast hF) R
  refine ⟨C, C0, fun x h d hx hh hd => ?_⟩
  have k := hC x h hx hh
  have e := (hasDerivAt_dh (hF.differentiable (by norm_num)) x 0).unique hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero, id_eq, Function.iterate_one, e, pow_zero,
    Nat.factorial, Nat.cast_one, div_one, one_mul, zero_add, pow_one, mul_one] at k
  rwa [sub_sub]

/-! ### The density before the kick -/

/-- `π(y - (h/2) U)` as a function of `((y, U), h)`. -/
noncomputable def pre (L : E → ℝ) (q : (E × E) × ℝ) : ℝ := exp (-L (q.1.1 - (q.2 / 2) • q.1.2))

theorem cd_pre {k : WithTop ℕ∞} (hL : ContDiff ℝ k L) : ContDiff ℝ k (pre L) := by
  have h1 : ContDiff ℝ k fun q : (E × E) × ℝ => q.1.1 - (q.2 / 2) • q.1.2 := by fun_prop
  exact (hL.comp h1).neg.exp

theorem line_curve (y U : E) (h : ℝ) : HasDerivAt (fun h : ℝ => y - (h / 2) • U) (-((1 / 2 : ℝ) • U)) h := by
  have := (((hasDerivAt_id h).div_const 2).smul_const U).const_sub y
  simpa using this

theorem pre_one (hL : ContDiff ℝ 2 L) (y U : E) (h : ℝ) : dh (pre L) ((y, U), h) =
    -(1 / 2) * ⟪scr L (y - (h / 2) • U), U⟫ * exp (-L (y - (h / 2) • U)) := by
  have h1 := hasDerivAt_dh ((cd_pre hL).differentiable (by norm_num)) (y, U) h
  have h2 := der_exp (hL.differentiable (by norm_num)) (line_curve y U h)
  rw [h1.unique h2, inner_neg_right, real_inner_smul_right]; ring

theorem pre_two (hL : ContDiff ℝ 3 L) (y U : E) : (dh^[2] (pre L)) ((y, U), 0) =
    exp (-L y) * (1 / 4 * (⟪scr L y, U⟫ * ⟪scr L y, U⟫) - 1 / 4 * ⟪Hess L y U, U⟫) := by
  have c1 : ContDiff ℝ (1 : ℕ) (dh (pre L)) := contDiff_dh (by exact_mod_cast (cd_pre hL).of_le (by norm_num))
  have h1 := hasDerivAt_dh (c1.differentiable (by norm_num)) (y, U) 0
  have p := line_curve y U 0
  have h2 := (der_scr (hL.of_le (by norm_num)) p).inner ℝ (hasDerivAt_const (0 : ℝ) U)
  have h3 := (h2.const_mul (-(1 / 2 : ℝ))).fun_mul (der_exp (hL.differentiable (by norm_num)) p)
  have h4 : HasDerivAt (fun h => dh (pre L) ((y, U), h)) _ 0 :=
    h3.congr_of_eventuallyEq (.of_forall fun h => pre_one (hL.of_le (by norm_num)) y U h)
  rw [show (dh^[2] (pre L)) = dh (dh (pre L)) from rfl, h1.unique h4]
  simp only [zero_div, zero_smul, sub_zero, inner_zero_right, _root_.map_neg, _root_.map_smul, neg_neg, inner_neg_right,
    real_inner_smul_right, real_inner_smul_left, zero_add]
  ring

variable [MeasurableSpace E] [BorelSpace E]

theorem nz_one' (t : ℝ) (W : E) (u : Dir E) :
    nz t W u (fun _ => 1) = ∫ ζ, jac (W + t • ζ) u ∂stdGaussian E - jac W u := by simp [nz, AvgNoise.mk]

/-- The second-order coefficient at the midpoint. -/
noncomputable def Y (L : E → ℝ) (y u : E) : ℝ :=
  (nn - 2) / (12 * nn) * (‖scr L y‖ ^ 2 - (nn + 1) * ⟪scr L y, u⟫ ^ 2) + (nn + 1) / 4 * hu L y u - 1 / 4 * th L y

/-- The bilinear form of the second derivative of the density before the kick. -/
noncomputable def bM (L : E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ := (1 / 4 : ℝ) • bS L y + (-(1 / 4) : ℝ) • bH L y

omit [MeasurableSpace E] [BorelSpace E] in
theorem bM_apply (y a b : E) : bM L y a b = 1 / 4 * (⟪scr L y, a⟫ * ⟪scr L y, b⟫) - 1 / 4 * ⟪Hess L y a, b⟫ := by
  change 1 / 4 * bS L y a b + -(1 / 4) * bH L y a b = _
  rw [bS_apply, bH_apply]; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem bM_norm {y : E} {S B : ℝ} (h1 : ‖scr L y‖ ≤ S) (h2 : ‖Hess L y‖ ≤ B) :
    ‖bM L y‖ ≤ 1 / 4 * (S * S) + 1 / 4 * B := by
  have S0 := (norm_nonneg _).trans h1
  have B0 := (norm_nonneg _).trans h2
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun a b => ?_
  have k1 : |⟪scr L y, a⟫| ≤ S * ‖a‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have k2 : |⟪scr L y, b⟫| ≤ S * ‖b‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have k3 : |⟪Hess L y a, b⟫| ≤ B * ‖a‖ * ‖b‖ :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ h2 a)
  rw [bM_apply, Real.norm_eq_abs]
  calc _ ≤ 1 / 4 * (|⟪scr L y, a⟫| * |⟪scr L y, b⟫|) + 1 / 4 * |⟪Hess L y a, b⟫| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_mul (1 / 4 : ℝ) ⟪Hess L y a, b⟫, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    _ ≤ 1 / 4 * ((S * ‖a‖) * (S * ‖b‖)) + 1 / 4 * (B * ‖a‖ * ‖b‖) := by gcongr
    _ = _ := by ring

theorem pre_zero (t : ℝ) (W y : E) (u : Dir E) :
    nz t W u (fun U => (dh^[0] (pre L)) ((y, U), 0)) = exp (-L y) * nz t W u fun _ => 1 := by
  rw [← nz_smul]; refine nz_congr _ _ _ fun v => ?_
  simp [pre]

theorem pre_first (hL : ContDiff ℝ 2 L) (t : ℝ) (W y : E) (u : Dir E) :
    nz t W u (fun U => (dh^[1] (pre L)) ((y, U), 0)) = -(1 / 2) * exp (-L y) * nz t W u fun U => ⟪scr L y, U⟫ := by
  rw [← nz_smul]; refine nz_congr _ _ _ fun v => ?_
  rw [Function.iterate_one, pre_one hL]
  simp only [zero_div, zero_smul, sub_zero]; ring

theorem pre_second (hL : ContDiff ℝ 3 L) (t : ℝ) (W y : E) (u : Dir E) :
    nz t W u (fun U => (dh^[2] (pre L)) ((y, U), 0)) = exp (-L y) * nz t W u fun U => bM L y U U := by
  rw [← nz_smul]; refine nz_congr _ _ _ fun v => ?_
  rw [pre_two hL, bM_apply]

/-- The algebra of `noise_at`: `b = u·s`, `q = |s|²`, `g = uᵀHu`, `k = tr H`. -/
theorem alg_at {n : ℝ} (n0 : n ≠ 0) (e h t b q g k A₀ A₁ A₂ N : ℝ) :
    N - 1 / 2 * t ^ 2 * (e * (-(n / 6) * h * b + h ^ 2 *
      ((n - 2) / (12 * n) * (q - (n + 1) * b ^ 2) + (n + 1) / 4 * g - 1 / 4 * k))) =
    (N - (e * A₀ + h * (-(1 / 2) * e * A₁) + h ^ 2 / 2 * (e * A₂))) +
      (e * (A₀ - 1 / 2 * (t ^ 2 * (2 * n ^ 2 / 3 * (-(h * n⁻¹) * b) +
        n * (2 * n + 1) / 3 * ((h * n⁻¹) ^ 2 * q - (n + 1) * (-(h * n⁻¹) * b) ^ 2)))) +
      (-(h * (1 / 2) * e) * (A₁ - 1 / 2 * (t ^ 2 * (-(n * b) - (5 * n + 3) / 3 *
        (-(h * n⁻¹) * q - (n + 1) * (-(h * n⁻¹) * b) * b)))) +
      h ^ 2 / 2 * e * (A₂ - 1 / 2 * (t ^ 2 * (2 * (1 / 4 * q + -(1 / 4) * k) -
        2 * (n + 1) * (1 / 4 * (b * b) - 1 / 4 * g)))))) := by
  field_simp
  ring

theorem bound_at {x₀ x₁ x₂ x₃ e h t w P S C₀ C₁ C₂ C₃ : ℝ} (e0 : 0 ≤ e) (eP : e ≤ P) (h0 : 0 ≤ h) (h1 : h ≤ 1) (t0 : 0 ≤ t)
    (S0 : 0 ≤ S) (w0 : 0 ≤ w) (hw : w ≤ S * h) (c0 : 0 ≤ C₀) (c1 : 0 ≤ C₁) (c2 : 0 ≤ C₂) (c3 : 0 ≤ C₃)
    (k0 : |x₀| ≤ C₀ * t ^ 2 * h ^ 3) (k1 : |x₁| ≤ C₁ * t ^ 2 * (w + t) ^ 3) (k2 : |x₂| ≤ C₂ * t ^ 2 * (w + t) ^ 2)
    (k3 : |x₃| ≤ C₃ * t ^ 2 * (w + t) ^ 1) :
    |x₀ + (e * x₁ + (-(h * (1 / 2) * e) * x₂ + h ^ 2 / 2 * e * x₃))| ≤
      (C₀ + P * (C₁ + C₂ + C₃) * (S + 1) ^ 3) * t ^ 2 * (h + t) ^ 3 := by
  have P0 : 0 ≤ P := e0.trans eP
  set r := h + t with hr
  have r0 : 0 ≤ r := by positivity
  have hw' : w + t ≤ (S + 1) * r := by rw [hr]; nlinarith [mul_nonneg S0 t0]
  have hh : h ≤ r := by linarith
  have s1 : (1 : ℝ) ≤ S + 1 := by linarith
  have s0 : 0 ≤ S + 1 := by linarith
  have wt : 0 ≤ w + t := by positivity
  have b0 : |x₀| ≤ C₀ * t ^ 2 * r ^ 3 := k0.trans (by gcongr)
  have b1 : |e * x₁| ≤ P * C₁ * (S + 1) ^ 3 * t ^ 2 * r ^ 3 := by
    rw [abs_mul, abs_of_nonneg e0]
    calc _ ≤ P * (C₁ * t ^ 2 * ((S + 1) * r) ^ 3) := by gcongr; exact k1.trans (by gcongr)
      _ = _ := by ring
  have b2 : |-(h * (1 / 2) * e) * x₂| ≤ P * C₂ * (S + 1) ^ 3 * t ^ 2 * r ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ h * (1 / 2) * e)]
    calc _ ≤ r * 1 * P * (C₂ * t ^ 2 * ((S + 1) * r) ^ 2) := by
          gcongr
          · norm_num
          · exact k2.trans (by gcongr)
      _ = P * C₂ * (S + 1) ^ 2 * t ^ 2 * r ^ 3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have b3 : |h ^ 2 / 2 * e * x₃| ≤ P * C₃ * (S + 1) ^ 3 * t ^ 2 * r ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 2 * e)]
    calc _ ≤ r ^ 2 / 1 * P * (C₃ * t ^ 2 * ((S + 1) * r) ^ 1) := by
          gcongr
          · norm_num
          · exact k3.trans (by gcongr)
      _ = P * C₃ * (S + 1) ^ 1 * t ^ 2 * r ^ 3 := by ring
      _ ≤ _ := by gcongr; norm_num
  calc _ ≤ |x₀| + (|e * x₁| + (|-(h * (1 / 2) * e) * x₂| + |h ^ 2 / 2 * e * x₃|)) :=
        (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))))
    _ ≤ _ := add_le_add b0 (add_le_add b1 (add_le_add b2 b3))
    _ = _ := by ring

variable [Nontrivial E]

/-- **The noise term at the midpoint.** -/
theorem noise_at (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) {R : ℝ} (R0 : 0 ≤ R) (T : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ y (u : Dir E) (h t : ℝ), ‖y‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ t → t ≤ T →
      |nz t (-(h * nn⁻¹) • scr L y) u (fun U => pre L ((y, U), h)) -
        1 / 2 * t ^ 2 * (exp (-L y) * (-(nn / 6) * h * ⟪scr L y, (u : E)⟫ + h ^ 2 * Y L y u))| ≤
          C * t ^ 2 * (h + t) ^ 3 := by
  obtain ⟨S, S0, hS⟩ := bdd_field (cd_scr hL).continuous R
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (cd_Hess (k := 0) (hL.of_le (by norm_num))).continuous.continuousOn
  obtain ⟨P, hP⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (f := fun y => exp (-L y)) (by have := hL.continuous; fun_prop)
  have P0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 (by simpa using R0))
  have n0 : nn ≠ 0 := cod_ne hD
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  obtain ⟨C₀, C00, h0⟩ := nz_taylor (P := E) 3 (cd_pre (hL.of_le (by norm_num))) R S T 1
  obtain ⟨C₁, C10, h1⟩ := mean_Q (E := E) S T
  obtain ⟨C₂, C20, h2⟩ := mean_V (E := E) S S T
  obtain ⟨C₃, C30, h3⟩ := mean_G (E := E) (1 / 4 * (S * S) + 1 / 4 * B) S T
  refine ⟨C₀ + P * (C₁ + C₂ + C₃) * (S + 1) ^ 3, by positivity, fun y u h t hy hh0 hh1 t0 tT => ?_⟩
  have hy' : y ∈ Metric.closedBall (0 : E) R := by simpa using hy
  have eP : exp (-L y) ≤ P := by
    have := hP y hy'
    rwa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] at this
  have sS : ‖scr L y‖ ≤ S := hS y hy
  set W := -(h * nn⁻¹) • scr L y with hW
  have wb : ‖W‖ ≤ S * h := by
    rw [hW, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh0 cN)]
    calc _ ≤ h * 1 * S := by gcongr
      _ = _ := by ring
  have wS : ‖W‖ ≤ S := wb.trans (mul_le_of_le_one_right S0 hh1)
  have k0 := h0 y hy u W t h wS t0 tT (by rwa [abs_of_nonneg hh0])
  have k1 := h1 u W t wS t0 tT
  have k2 := h2 (scr L y) u W t sS wS t0 tT
  have k3 := h3 (bM L y) u W t (fun a b => by
    rw [bM_apply, bM_apply, hess_symm (hL.of_le (by norm_num)) y a b]; ring) (bM_norm sS (hB y hy')) wS t0 tT
  have nV : nz t W u (fun U => ⟪scr L y, U⟫) = ∫ ζ, ⟪scr L y, (KK (W + t • ζ) u : E)⟫ * jac (W + t • ζ) u ∂stdGaussian E -
      ⟪scr L y, (KK W u : E)⟫ * jac W u := rfl
  have nG : nz t W u (fun U => bM L y U U) = ∫ ζ, bM L y (KK (W + t • ζ) u : E) (KK (W + t • ζ) u : E) *
      jac (W + t • ζ) u ∂stdGaussian E - bM L y (KK W u : E) (KK W u : E) * jac W u := rfl
  have i1 : ⟪(u : E), W⟫ = -(h * nn⁻¹) * ⟪scr L y, (u : E)⟫ := by
    rw [hW, real_inner_smul_right, real_inner_comm (scr L y) (u : E)]
  have i2 : ⟪scr L y, W⟫ = -(h * nn⁻¹) * ‖scr L y‖ ^ 2 := by
    rw [hW, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have i3 : ‖W‖ ^ 2 = (h * nn⁻¹) ^ 2 * ‖scr L y‖ ^ 2 := by
    rw [hW, norm_smul, mul_pow, norm_neg, Real.norm_eq_abs, sq_abs]
  have i4 : tr (bM L y) = 1 / 4 * ‖scr L y‖ ^ 2 + -(1 / 4) * th L y := by rw [bM, tr_lin, tr_bS, tr_bH]
  rw [← nz_one', i1, i3] at k1
  rw [← nV, i1, i2] at k2
  rw [← nG, i4, bM_apply] at k3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pre_zero, pre_first (hL.of_le (by norm_num)),
    pre_second (hL.of_le (by norm_num)), pow_zero, Nat.factorial, Nat.cast_one, div_one, one_mul, zero_add, pow_one,
    Nat.succ_eq_add_one, mul_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMul, abs_of_nonneg hh0] at k0
  have key := bound_at (exp_pos (-L y)).le eP hh0 hh1 t0 S0 (norm_nonneg W) wb C00 C10 C20 C30 k0 k1 k2 k3
  rw [← alg_at n0] at key
  exact key

/-! ### From the midpoint to the end point -/

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem cd_mid {k : ℕ} : ContDiff ℝ k fun q : (E × E) × ℝ => q.1.1 - (q.2 / 2) • q.1.2 := by fun_prop

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem cd_first (hL : ContDiff ℝ 5 L) : ContDiff ℝ 2 fun q : (E × E) × ℝ =>
    exp (-L (q.1.1 - (q.2 / 2) • q.1.2)) * ⟪scr L (q.1.1 - (q.2 / 2) • q.1.2), q.1.2⟫ := by
  have h1 : ContDiff ℝ 2 fun q : (E × E) × ℝ => q.1.1 - (q.2 / 2) • q.1.2 := by exact_mod_cast cd_mid (E := E) (k := 2)
  exact ((hL.of_le (by norm_num)).comp h1).neg.exp.mul
    ((((cd_scr hL).of_le (by norm_num)).comp h1).inner ℝ contDiff_fst.snd)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem cd_Y (hL : ContDiff ℝ 5 L) : ContDiff ℝ 1 fun p : E × E => exp (-L p.1) * Y L p.1 p.2 := by
  have s : ContDiff ℝ 1 fun p : E × E => scr L p.1 := ((cd_scr hL).of_le (by norm_num)).comp contDiff_fst
  have a : ContDiff ℝ 1 fun p : E × E => ‖scr L p.1‖ ^ 2 := s.norm_sq ℝ
  have b : ContDiff ℝ 1 fun p : E × E => ⟪scr L p.1, p.2⟫ ^ 2 := (s.inner ℝ contDiff_snd).pow 2
  have c : ContDiff ℝ 1 fun p : E × E => hu L p.1 p.2 := by
    exact_mod_cast cd_hu (k := 1) (hL.of_le (by norm_num))
  have d : ContDiff ℝ 1 fun p : E × E => th L p.1 := by
    have : ContDiff ℝ 1 (th L) := by exact_mod_cast cd_th (k := 1) (hL.of_le (by norm_num))
    exact this.comp contDiff_fst
  have e : ContDiff ℝ 1 fun p : E × E => exp (-L p.1) := ((hL.of_le (by norm_num)).comp contDiff_fst).neg.exp
  unfold Y
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem first_der (hL : ContDiff ℝ 5 L) (x u : E) : HasDerivAt (fun h : ℝ =>
    exp (-L (x - (h / 2) • u)) * ⟪scr L (x - (h / 2) • u), u⟫)
      (exp (-L x) * (1 / 2 * hu L x u - 1 / 2 * ⟪scr L x, u⟫ ^ 2)) 0 := by
  have p := line_curve x u 0
  have h1 := der_exp (hL.differentiable (by norm_num)) p
  have h2 := (der_scr (hL.of_le (by norm_num)) p).inner ℝ (hasDerivAt_const (0 : ℝ) u)
  refine (h1.fun_mul h2).congr_deriv ?_
  simp only [zero_div, zero_smul, sub_zero, inner_zero_right, _root_.map_neg, _root_.map_smul, neg_neg, inner_neg_right,
    real_inner_smul_right, real_inner_smul_left, zero_add, hu]
  ring

/-- The second-order coefficient of the noise term at the end point. -/
noncomputable def Xc (L : E → ℝ) (x u : E) : ℝ :=
  nn⁻¹ * ⟪scr L x, u⟫ ^ 2 + (nn - 2) / (2 * nn ^ 2) * (‖scr L x‖ ^ 2 - ⟪scr L x, u⟫ ^ 2) +
    (2 * nn + 3) / (2 * nn) * hu L x u - 3 / (2 * nn) * th L x

omit [Nontrivial E] in
theorem dens_dkd (c σ h : ℝ) (s : E → E) (ρ : Phase E → ℝ) (z : Phase E) :
    dens c σ s (dkd h) ρ z = mkD (h * c * (σ * 1)) (-(h * c) • s (z.1 - (h / 2) • (z.2 : E))) z.2
      fun U => ρ (z.1 - (h / 2) • (z.2 : E) - (h / 2) • (U : E), U) := rfl

omit [Nontrivial E] in
theorem mk_zero (W : E) (u : Dir E) (f : E → ℝ) : AvgNoise.mk 0 W u f = f (KK W u) * jac W u := by
  simp [AvgNoise.mk]

omit [Nontrivial E] in
/-- The noise term of the averaged density is `nz` of the density before the kick. -/
theorem dens_noise (c σ h : ℝ) (s : E → E) (F : E × E → ℝ) (z : Phase E) :
    dens c σ s (dkd h) (fun z => F (z.1, z.2)) z - dens c 0 s (dkd h) (fun z => F (z.1, z.2)) z =
      nz (h * c * σ) (-(h * c) • s (z.1 - (h / 2) • (z.2 : E))) z.2
        fun U => F (z.1 - (h / 2) • (z.2 : E) - (h / 2) • U, U) := by
  have m := mk_zero (-(h * c) • s (z.1 - (h / 2) • (z.2 : E))) z.2
    fun U => F (z.1 - (h / 2) • (z.2 : E) - (h / 2) • U, U)
  rw [dens_dkd, dens_dkd, nz, ← m, AvgStep.mk_eq, AvgStep.mk_eq]
  simp

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] in
/-- The algebra of `noise_second`. -/
theorem alg_end {n : ℝ} (n0 : n ≠ 0) (h σ e b q g k N G₁ G₂ : ℝ) :
    N - n⁻¹ * σ ^ 2 * h ^ 2 / 12 * (e * (-(h * b) + h ^ 2 * (n⁻¹ * b ^ 2 + (n - 2) / (2 * n ^ 2) * (q - b ^ 2) +
      (2 * n + 3) / (2 * n) * g - 3 / (2 * n) * k))) =
    (N - 1 / 2 * (h * n⁻¹ * σ) ^ 2 * (-(n / 6) * h * G₁ + h ^ 2 * G₂)) +
      (1 / 2 * (h * n⁻¹ * σ) ^ 2 * (-(n / 6) * h) * (G₁ - e * b - h * (e * (1 / 2 * g - 1 / 2 * b ^ 2))) +
        1 / 2 * (h * n⁻¹ * σ) ^ 2 * h ^ 2 * (G₂ - e * ((n - 2) / (12 * n) * (q - (n + 1) * b ^ 2) +
          (n + 1) / 4 * g - 1 / 4 * k))) := by
  field_simp
  ring

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] in
theorem bound_end {n h σ Sg x₀ x₁ x₂ C₀ C₁ C₂ : ℝ} (n1 : 1 ≤ n) (h0 : 0 ≤ h) (s0 : 0 ≤ σ) (s1 : σ ≤ Sg)
    (c0 : 0 ≤ C₀) (c1 : 0 ≤ C₁) (c2 : 0 ≤ C₂) (k0 : |x₀| ≤ C₀ * (h * n⁻¹ * σ) ^ 2 * (h + h * n⁻¹ * σ) ^ 3)
    (k1 : |x₁| ≤ C₁ * h ^ 2) (k2 : |x₂| ≤ C₂ * h) :
    |x₀ + (1 / 2 * (h * n⁻¹ * σ) ^ 2 * (-(n / 6) * h) * x₁ + 1 / 2 * (h * n⁻¹ * σ) ^ 2 * h ^ 2 * x₂)| ≤
      (C₀ * (1 + Sg) ^ 3 + C₁ + C₂) * σ ^ 2 * h ^ 5 := by
  have i0 : 0 ≤ n⁻¹ := by positivity
  have i1 : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ n1
  have t1 : h * n⁻¹ * σ ≤ h * 1 * σ := by gcongr
  have t2 : h * n⁻¹ * σ ≤ h * 1 * Sg := by gcongr
  have t0 : 0 ≤ h * n⁻¹ * σ := by positivity
  have b0 : |x₀| ≤ C₀ * (1 + Sg) ^ 3 * σ ^ 2 * h ^ 5 := by
    calc _ ≤ C₀ * (h * 1 * σ) ^ 2 * (h + h * 1 * Sg) ^ 3 := k0.trans (by gcongr)
      _ = _ := by ring
  have b1 : |1 / 2 * (h * n⁻¹ * σ) ^ 2 * (-(n / 6) * h) * x₁| ≤ C₁ * σ ^ 2 * h ^ 5 := by
    have e : 1 / 2 * (h * n⁻¹ * σ) ^ 2 * (-(n / 6) * h) = -(1 / 12 * n⁻¹ * σ ^ 2 * h ^ 3) := by
      have : n ≠ 0 := by positivity
      field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * 1 * σ ^ 2 * h ^ 3 * (C₁ * h ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  have b2 : |1 / 2 * (h * n⁻¹ * σ) ^ 2 * h ^ 2 * x₂| ≤ C₂ * σ ^ 2 * h ^ 5 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * (h * 1 * σ) ^ 2 * h ^ 2 * (C₂ * h) := by gcongr; norm_num
      _ = _ := by ring
  calc _ ≤ |x₀| + (|1 / 2 * (h * n⁻¹ * σ) ^ 2 * (-(n / 6) * h) * x₁| + |1 / 2 * (h * n⁻¹ * σ) ^ 2 * h ^ 2 * x₂|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ _ := add_le_add b0 (add_le_add b1 b2)
    _ = _ := by ring

/-- **The noise term up to `O(σ² h⁵)`** (`lem:g4`, first half). For `L ∈ C⁵`, uniformly on compact sets, one averaged DKD
step maps `ρ₀` to its image under the clean step plus
`c σ² h² / 12 · e^{-L} (-h (u·s) + h² X)`. -/
theorem noise_second (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) {R : ℝ} (R0 : 0 ≤ R) {Sg : ℝ} (S0 : 0 ≤ Sg) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |dens nn⁻¹ σ (scr L) (dkd h) (rho0 L) z - dens nn⁻¹ 0 (scr L) (dkd h) (rho0 L) z -
        nn⁻¹ * σ ^ 2 * h ^ 2 / 12 * (exp (-L z.1) * (-(h * ⟪scr L z.1, (z.2 : E)⟫) + h ^ 2 * Xc L z.1 z.2))| ≤
          C * σ ^ 2 * h ^ 5 := by
  obtain ⟨C₀, C00, h0⟩ := noise_at hL hD (R := R + 1) (by positivity) Sg
  obtain ⟨C₁, C10, h1⟩ := tay2 (cd_first hL) (max R 1)
  have c2 : ContDiff ℝ 1 fun q : (E × E) × ℝ =>
      exp (-L (q.1.1 - (q.2 / 2) • q.1.2)) * Y L (q.1.1 - (q.2 / 2) • q.1.2) q.1.2 := by
    have h1 : ContDiff ℝ 1 fun q : (E × E) × ℝ => q.1.1 - (q.2 / 2) • q.1.2 := by exact_mod_cast cd_mid (E := E) (k := 1)
    exact comp2 (F := fun x u => exp (-L x) * Y L x u) (cd_Y hL) h1 contDiff_fst.snd
  obtain ⟨C₂, C20, h2⟩ := tay1 c2 (max R 1)
  have n0 : nn ≠ 0 := cod_ne hD
  have n1 : 1 ≤ nn := by exact_mod_cast (show 1 ≤ cod E by unfold cod; omega)
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  refine ⟨C₀ * (1 + Sg) ^ 3 + C₁ + C₂, by positivity, fun z h σ hz hh0 hh1 σ0 σ1 => ?_⟩
  have hzn : ‖(z.1, (z.2 : E))‖ ≤ max R 1 := by rw [Prod.norm_def, norm_dir]; exact max_le_max hz le_rfl
  have ah : |h| ≤ 1 := by rwa [abs_of_nonneg hh0]
  have yb : ‖z.1 - (h / 2) • (z.2 : E)‖ ≤ R + 1 := by
    refine (norm_sub_le _ _).trans (add_le_add hz ?_)
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have t0 : 0 ≤ h * nn⁻¹ * σ := by positivity
  have tS : h * nn⁻¹ * σ ≤ Sg := by
    calc _ ≤ 1 * 1 * Sg := by gcongr
      _ = _ := by ring
  have k0 := h0 _ z.2 h (h * nn⁻¹ * σ) yb hh0 hh1 t0 tS
  have k1 := h1 (z.1, (z.2 : E)) h _ hzn ah (first_der hL z.1 z.2)
  have k2 := h2 (z.1, (z.2 : E)) h hzn ah
  simp only [zero_div, zero_smul, sub_zero, abs_of_nonneg hh0] at k1 k2
  have e : dens nn⁻¹ σ (scr L) (dkd h) (rho0 L) z - dens nn⁻¹ 0 (scr L) (dkd h) (rho0 L) z =
      nz (h * nn⁻¹ * σ) (-(h * nn⁻¹) • scr L (z.1 - (h / 2) • (z.2 : E))) z.2
        fun U => pre L ((z.1 - (h / 2) • (z.2 : E), U), h) :=
    dens_noise nn⁻¹ σ h (scr L) (fun p => exp (-L p.1)) z
  rw [e]
  set y := z.1 - (h / 2) • (z.2 : E) with hy
  set N := nz (h * nn⁻¹ * σ) (-(h * nn⁻¹) • scr L y) z.2 fun U => pre L ((y, U), h)
  have k0' : |N - 1 / 2 * (h * nn⁻¹ * σ) ^ 2 * (-(nn / 6) * h * (exp (-L y) * ⟪scr L y, (z.2 : E)⟫) +
      h ^ 2 * (exp (-L y) * Y L y z.2))| ≤ C₀ * (h * nn⁻¹ * σ) ^ 2 * (h + h * nn⁻¹ * σ) ^ 3 := by
    refine le_trans (le_of_eq ?_) k0
    congr 1; ring
  have key := bound_end n1 hh0 σ0 σ1 C00 C10 C20 k0' k1 k2
  rw [show Y L z.1 z.2 = (nn - 2) / (12 * nn) * (‖scr L z.1‖ ^ 2 - (nn + 1) * ⟪scr L z.1, (z.2 : E)⟫ ^ 2) +
    (nn + 1) / 4 * hu L z.1 z.2 - 1 / 4 * th L z.1 from rfl, ← alg_end n0] at key
  exact key

end RTS.AvgFourth
