import RTS.Models.PoissonModels.ModelDefs
import RTS.Directional.GaussianNoise.GaussianIntegrationByParts
import RTS.Bias.AveragedStep.GaussianSecondDifferences

/-!
# The law of the funnel (for `MdlHierFunnel`)

The funnel is the centered hierarchical model without observations. The logarithm `τ` of the scale has the law `N(0, w)`, and given `τ` the
effects `θ` have the law `N(0, exp (2 τ) I)`.
* `pot`: the potential `|θ|² exp (-2 τ) / 2 + J τ + τ² / (2 w)`, where `J` is the dimension of `θ`.
* `law_eq`: the law is the image of independent normal variables `(ξ, τ)` under the map `(ξ, τ) ↦ (exp τ ξ, τ)`.
* `law_moment`: the moments of one coordinate of `θ`. The moment of order `n` is the one of the normal law times `exp (w n² / 2)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Module WithLp
open scoped RealInnerProductSpace ENNReal ContDiff NNReal

namespace RTS.MdlHierFunnelLaw

open GaussianStart GaussIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The potential of the funnel** at the effects `x.fst` and the logarithm `x.snd` of their scale. -/
noncomputable def pot (w : ℝ) (x : WithLp 2 (E × ℝ)) : ℝ :=
  ‖x.fst‖ ^ 2 * exp (-2 * x.snd) / 2 + finrank ℝ E * x.snd + x.snd ^ 2 / (2 * w)

/-- The map from two independent normal variables to the funnel. -/
noncomputable def push (p : E × ℝ) : WithLp 2 (E × ℝ) := toLp 2 (exp p.2 • p.1, p.2)

/-- The normalizing constant. -/
noncomputable def con (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : ℝ) : ℝ :=
  (√(2 * π * w))⁻¹ * (2 * π) ^ (-(finrank ℝ E / 2 : ℝ))

theorem con_pos {w : ℝ} (w0 : 0 < w) : 0 < con E w := by unfold con; positivity

/-- The density of `(ξ, τ)` in the coordinates of the funnel. -/
theorem dens {w : ℝ} (w0 : 0 < w) (θ : E) (τ : ℝ) :
    gaussianPDFReal 0 w.toNNReal τ * (exp (-(finrank ℝ E * τ)) * exp (-L0 (exp (-τ) • θ))) =
      con E w * exp (-pot w (toLp 2 (θ, τ))) := by
  have e1 : ‖exp (-τ) • θ‖ ^ 2 = exp (-2 * τ) * ‖θ‖ ^ 2 := by
    rw [norm_smul, norm_eq_abs, abs_exp, mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
  rw [exp_L0, e1, gaussianPDFReal, Real.coe_toNNReal w w0.le, con]
  have e2 : exp (-pot w (toLp 2 (θ, τ))) =
      exp (-(τ - 0) ^ 2 / (2 * w)) * (exp (-(finrank ℝ E * τ)) * exp (-(1 / 2) * (exp (-2 * τ) * ‖θ‖ ^ 2))) := by
    rw [← exp_add, ← exp_add]
    congr 1
    change -(‖θ‖ ^ 2 * exp (-2 * τ) / 2 + finrank ℝ E * τ + τ ^ 2 / (2 * w)) = _
    ring
  rw [e2]; ring

section measure
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The law of the funnel**, with the density proportional to `exp (-pot w)`. -/
noncomputable def law (w : ℝ) : Measure (WithLp 2 (E × ℝ)) := volume.tilted fun x => -pot w x

omit [FiniteDimensional ℝ E] in
theorem continuous_pot (w : ℝ) : Continuous (pot w : WithLp 2 (E × ℝ) → ℝ) := by
  have h1 : Continuous fun x : WithLp 2 (E × ℝ) => x.fst := (fstL 2 ℝ E ℝ).continuous
  have h2 : Continuous fun x : WithLp 2 (E × ℝ) => x.snd := (sndL 2 ℝ E ℝ).continuous
  unfold pot
  fun_prop

theorem measurable_push : Measurable (push : E × ℝ → WithLp 2 (E × ℝ)) := by
  have h : Continuous fun p : E × ℝ => (exp p.2 • p.1, p.2) := by fun_prop
  exact (WithLp.measurable_toLp 2 (E × ℝ)).comp h.measurable

theorem lintegral_scale (τ : ℝ) {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ξ, h (exp τ • ξ) = ENNReal.ofReal (exp (-(finrank ℝ E * τ))) * ∫⁻ θ, h θ := by
  have h1 := map_addHaar_smul (volume : Measure E) (exp_pos τ).ne'
  rw [← lintegral_map hh (measurable_const_smul (exp τ)), h1, lintegral_smul_measure, smul_eq_mul]
  congr 2
  rw [abs_of_pos (by positivity), ← exp_nat_mul, ← exp_neg]

theorem map_push {w : ℝ} (w0 : 0 < w) : ((stdGaussian E).prod (gaussianReal 0 w.toNNReal)).map push =
    (volume : Measure (WithLp 2 (E × ℝ))).withDensity fun x => ENNReal.ofReal (con E w * exp (-pot w x)) := by
  have hv : w.toNNReal ≠ 0 := (Real.toNNReal_pos.2 w0).ne'
  have mL : Measurable (L0 : E → ℝ) := measurable_L0
  have mt : Measurable (toLp 2 : E × ℝ → WithLp 2 (E × ℝ)) := WithLp.measurable_toLp 2 (E × ℝ)
  have md : Measurable fun x : WithLp 2 (E × ℝ) => ENNReal.ofReal (con E w * exp (-pot w x)) := by
    have := (continuous_pot (E := E) w).measurable
    fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hR : ∫⁻ x, f x ∂(volume : Measure (WithLp 2 (E × ℝ))).withDensity (fun x => ENNReal.ofReal (con E w * exp (-pot w x))) =
      ∫⁻ τ : ℝ, ∫⁻ θ : E, ENNReal.ofReal (con E w * exp (-pot w (toLp 2 (θ, τ)))) * f (toLp 2 (θ, τ)) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ md hf, ← (WithLp.volume_preserving_toLp E ℝ).map_eq, lintegral_map (md.mul hf) mt,
      volume_eq_prod]
    exact lintegral_prod_symm' (fun p : E × ℝ => ENNReal.ofReal (con E w * exp (-pot w (toLp 2 p))) * f (toLp 2 p))
      ((md.mul hf).comp mt)
  have hL : ∫⁻ x, f x ∂((stdGaussian E).prod (gaussianReal 0 w.toNNReal)).map push =
      ∫⁻ τ : ℝ, gaussianPDF 0 w.toNNReal τ * ∫⁻ ξ, f (push (ξ, τ)) ∂stdGaussian E := by
    rw [lintegral_map hf measurable_push, lintegral_prod_symm' (fun p => f (push p)) (hf.comp measurable_push),
      gaussianReal_of_var_ne_zero _ hv]
    exact lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _)
      (g := fun τ => ∫⁻ ξ, f (push (ξ, τ)) ∂stdGaussian E)
      (Measurable.lintegral_prod_left' (f := fun p : E × ℝ => f (push p)) (hf.comp measurable_push))
  rw [hR, hL]
  refine lintegral_congr fun τ => ?_
  have mθ : Measurable fun θ : E => f (toLp 2 (θ, τ)) := hf.comp (mt.comp (by fun_prop))
  have mg : Measurable fun θ : E => ENNReal.ofReal (exp (-L0 (exp (-τ) • θ))) * f (toLp 2 (θ, τ)) :=
    Measurable.mul (by fun_prop) mθ
  have h1 := lintegral_scale τ mg
  simp only [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul] at h1
  have h2 : ∫⁻ ξ, f (push (ξ, τ)) ∂stdGaussian E = ∫⁻ ξ, ENNReal.ofReal (exp (-L0 ξ)) * f (toLp 2 (exp τ • ξ, τ)) := by
    rw [← withDensity_L0]
    exact lintegral_withDensity_eq_lintegral_mul volume (f := fun ξ : E => ENNReal.ofReal (exp (-L0 ξ))) (by fun_prop)
      (g := fun ξ => f (push (ξ, τ))) (hf.comp (measurable_push.comp (by fun_prop)))
  rw [h2, h1, ← mul_assoc, ← lintegral_const_mul _ mg]
  refine lintegral_congr fun θ => ?_
  rw [← mul_assoc, ← dens w0 θ τ, gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ENNReal.ofReal_mul (exp_pos _).le,
    mul_assoc (ENNReal.ofReal (gaussianPDFReal 0 w.toNNReal τ))]

/-- **The law of the funnel is the image of independent normal variables.** -/
theorem law_eq {w : ℝ} (w0 : 0 < w) :
    (law w : Measure (WithLp 2 (E × ℝ))) = ((stdGaussian E).prod (gaussianReal 0 w.toNNReal)).map push := by
  have K0 : 0 < con E w := con_pos w0
  have e : ∀ x : WithLp 2 (E × ℝ), exp (-(pot w x + -log (con E w))) = con E w * exp (-pot w x) := fun x => by
    rw [neg_add, neg_neg, add_comm, exp_add, exp_log K0]
  haveI : IsProbabilityMeasure (((stdGaussian E).prod (gaussianReal 0 w.toNNReal)).map push) :=
    (isProbabilityMeasure_map_iff measurable_push.aemeasurable).2 inferInstance
  have I : ∫ x : WithLp 2 (E × ℝ), exp (-(pot w x + -log (con E w))) = 1 := by
    have h1 : (((stdGaussian E).prod (gaussianReal 0 w.toNNReal)).map push) Set.univ = 1 := measure_univ
    rw [map_push w0, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    have := continuous_pot (E := E) w
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le) (by fun_prop)]
    simp only [e, h1, ENNReal.toReal_one]
  rw [map_push w0, law, ← MinibatchInstances.tilt_const volume (pot w) (-log (con E w)), Measure.tilted]
  simp only [I, div_one]
  simp only [e]

end measure

section moments
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem int_pow_inner (e : E) (n : ℕ) : Integrable (fun ξ : E => ⟪ξ, e⟫ ^ n) (stdGaussian E) := by
  refine AvgGauss.integrable_poly (by fun_prop) (B := ‖e‖ ^ n) (k := n) fun ξ => ?_
  rw [abs_pow, ← mul_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm ξ e).trans ?_) n
  nlinarith [norm_nonneg ξ, norm_nonneg e]

/-- The recursion for the moments of a normal variable. -/
theorem moment_succ {e : E} (he : ‖e‖ = 1) (n : ℕ) :
    ∫ ξ, ⟪ξ, e⟫ ^ (n + 2) ∂stdGaussian E = (n + 1) * ∫ ξ, ⟪ξ, e⟫ ^ n ∂stdGaussian E := by
  have h1 : ∀ ξ : E, HasFDerivAt (fun ξ : E => ⟪ξ, e⟫ ^ (n + 1)) (((n + 1 : ℕ) * ⟪ξ, e⟫ ^ n) • innerSL ℝ e) ξ := fun ξ => by
    have h2 : HasFDerivAt (fun ξ : E => ⟪ξ, e⟫) (innerSL ℝ e) ξ := by
      have := (innerSL ℝ e).hasFDerivAt (x := ξ)
      simpa only [innerSL_apply_apply, real_inner_comm] using! this
    simpa using h2.pow (n + 1)
  have h3 : ∀ ξ : E, fderiv ℝ (fun ξ : E => ⟪ξ, e⟫ ^ (n + 1)) ξ e = (n + 1) * ⟪ξ, e⟫ ^ n := fun ξ => by
    rw [(h1 ξ).fderiv]
    simp [real_inner_self_eq_norm_sq, he]
  have h4 := gauss_ibp (fun ξ => (h1 ξ).differentiableAt) e (int_pow_inner e (n + 1))
    ((int_pow_inner e (n + 2)).congr (.of_forall fun ξ => by simp only; ring))
    (((int_pow_inner e n).const_mul (n + 1 : ℝ)).congr (.of_forall fun ξ => (h3 ξ).symm))
  simp only [h3, integral_const_mul] at h4
  rw [← h4]
  exact integral_congr_ae (.of_forall fun ξ => by simp only; ring)

theorem moment_odd {e : E} (he : ‖e‖ = 1) (i : ℕ) : ∫ ξ, ⟪ξ, e⟫ ^ (2 * i + 1) ∂stdGaussian E = 0 := by
  induction i with
  | zero =>
    have h := gauss_ibp (E := E) (f := fun _ => 1) (differentiable_const 1) e (integrable_const 1)
      ((int_pow_inner e 1).congr (.of_forall fun ξ => by simp)) (by simp)
    simpa using h
  | succ i ih => rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, moment_succ he, ih, mul_zero]

theorem moment_even {e : E} (he : ‖e‖ = 1) (i : ℕ) : 0 < ∫ ξ, ⟪ξ, e⟫ ^ (2 * i) ∂stdGaussian E := by
  induction i with
  | zero => simp
  | succ i ih => rw [show 2 * (i + 1) = 2 * i + 2 by ring, moment_succ he]; positivity

/-- **The moments of one coordinate of the effects.** -/
theorem law_moment {w : ℝ} (w0 : 0 < w) (e : E) (n : ℕ) :
    Integrable (fun x : WithLp 2 (E × ℝ) => ⟪x.fst, e⟫ ^ n) (law w) ∧
      ∫ x : WithLp 2 (E × ℝ), ⟪x.fst, e⟫ ^ n ∂law w = (∫ ξ, ⟪ξ, e⟫ ^ n ∂stdGaussian E) * exp (w * n ^ 2 / 2) := by
  have c1 : Continuous fun x : WithLp 2 (E × ℝ) => ⟪x.fst, e⟫ ^ n := by
    have h1 : Continuous fun x : WithLp 2 (E × ℝ) => x.fst := (fstL 2 ℝ E ℝ).continuous
    fun_prop
  have e1 : (fun x : WithLp 2 (E × ℝ) => ⟪x.fst, e⟫ ^ n) ∘ push = fun p : E × ℝ => ⟪p.1, e⟫ ^ n * exp (n * p.2) := by
    funext p
    change ⟪exp p.2 • p.1, e⟫ ^ n = _
    rw [real_inner_smul_left, mul_pow, ← exp_nat_mul]; ring
  have i1 := (int_pow_inner e n).mul_prod (integrable_exp_mul_gaussianReal (μ := 0) (v := w.toNNReal) (n : ℝ))
  rw [law_eq w0]
  refine ⟨(integrable_map_measure c1.aestronglyMeasurable measurable_push.aemeasurable).2 (by rw [e1]; exact i1), ?_⟩
  rw [integral_map measurable_push.aemeasurable c1.aestronglyMeasurable]
  have e2 : ∀ p : E × ℝ, ⟪(push p).fst, e⟫ ^ n = ⟪p.1, e⟫ ^ n * exp (n * p.2) := fun p => congrFun e1 p
  simp only [e2]
  rw [integral_prod_mul (fun ξ : E => ⟪ξ, e⟫ ^ n) fun τ : ℝ => exp (n * τ)]
  have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := w.toNNReal)) (n : ℝ)
  simp only [mgf, id, Real.coe_toNNReal w w0.le, zero_mul, zero_add] at h2
  rw [h2]

end moments

end RTS.MdlHierFunnelLaw
