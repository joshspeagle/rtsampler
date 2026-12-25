import RTS.Bias.RadialTargets.CleanBiasGaussian

/-!
# Examples of regular targets (paper: `def:tame`)

* `quad`: a positive definite quadratic form is the potential of a regular target.
* `perturb`: the class is closed under the addition of a function whose derivatives of the orders one to three are bounded.
* `quad_perturb`: both together. This covers mixtures of Gaussians with one covariance matrix, and a Gaussian prior with a logistic likelihood.

The constant in each statement makes the total mass one.
-/

open MeasureTheory Measure Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

namespace RTS.GapClass

open Sampler ShadowThm BiasKernel BiasTame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The constant that makes the total mass one. -/
theorem norm_const {F : E → ℝ} (cF : Continuous F) (hF : ∫⁻ x, ENNReal.ofReal (exp (-F x)) ≠ ⊤) :
    ∃ C : ℝ, ∫⁻ x, ENNReal.ofReal (exp (-(F x + C))) = 1 := by
  have mF : Measurable fun x => ENNReal.ofReal (exp (-F x)) := by fun_prop
  have Z0 : ∫⁻ x, ENNReal.ofReal (exp (-F x)) ≠ 0 := by
    rw [Ne, lintegral_eq_zero_iff mF]
    intro h0
    have hf : ∀ᵐ x : E, False := h0.mono fun x hx => by
      have : 0 < ENNReal.ofReal (exp (-F x)) := ENNReal.ofReal_pos.mpr (exp_pos _)
      exact this.ne' hx
    exact hf.exists.elim fun _ h => h
  set Z := ∫⁻ x, ENNReal.ofReal (exp (-F x)) with hZ
  have z0 : 0 < Z.toReal := ENNReal.toReal_pos Z0 hF
  refine ⟨log Z.toReal, ?_⟩
  have e : ∀ x, ENNReal.ofReal (exp (-(F x + log Z.toReal))) = Z⁻¹ * ENNReal.ofReal (exp (-F x)) := fun x => by
    rw [neg_add, exp_add, exp_neg (log _), exp_log z0, mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos z0, ENNReal.ofReal_toReal hF]
  simp only [e]
  rw [lintegral_const_mul _ mF, ← hZ, ENNReal.inv_mul_cancel Z0 hF]

omit [MeasurableSpace E] [BorelSpace E] in
theorem grad_add {F g : E → ℝ} (hF : Differentiable ℝ F) (hg : Differentiable ℝ g) (C : ℝ) :
    gradient (fun x => F x + g x + C) = fun x => gradient F x + gradient g x := by
  funext x
  unfold gradient
  rw [fderiv_add_const, fderiv_fun_add (hF x) (hg x), map_add]

omit [MeasurableSpace E] [BorelSpace E] in
theorem grad_diff {g : E → ℝ} (cg : ContDiff ℝ 6 g) : Differentiable ℝ (gradient g) := by
  have h1 : ContDiff ℝ 5 (fderiv ℝ g) := cg.fderiv_right (by norm_num)
  exact ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp h1).differentiable (by norm_num)

/-- **Regular targets are stable under perturbations** whose derivatives of the orders one to three are bounded. -/
theorem perturb {L g : E → ℝ} {m b M Γ γ G₁ G₂ G₃ : ℝ} (h : Tame L m b M Γ γ) (cg : ContDiff ℝ 6 g) (h1 : ∀ x, ‖gradient g x‖ ≤ G₁)
    (h2 : ∀ x, ‖Hess g x‖ ≤ G₂) (G30 : 0 ≤ G₃) (h3 : ∀ x y, ‖Hess g y - Hess g x‖ ≤ G₃ * ‖y - x‖) :
    ∃ C m' b' M' Γ' γ' : ℝ, Tame (fun x => L x + g x + C) m' b' M' Γ' γ' := by
  have m0 := h.m0
  have G10 : 0 ≤ G₁ := (norm_nonneg _).trans (h1 0)
  have G20 : 0 ≤ G₂ := (norm_nonneg _).trans (h2 0)
  have dL : Differentiable ℝ L := h.smooth.differentiable (by norm_num)
  have dg : Differentiable ℝ g := cg.differentiable (by norm_num)
  have dG := grad_diff cg
  have dGL := grad_diff h.smooth
  have nf : ∀ x, ‖fderiv ℝ g x‖ ≤ G₁ := fun x => by
    have : ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by unfold gradient; exact LinearIsometryEquiv.norm_map _ _
    rw [← this]; exact h1 x
  have lg : ∀ x, |g x - g 0| ≤ G₁ * ‖x‖ := fun x => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (s := univ) (fun y _ => dg y) (fun y _ => nf y) convex_univ (mem_univ (0 : E)) (mem_univ x)
    rwa [sub_zero, Real.norm_eq_abs] at this
  have fin : ∫⁻ x, ENNReal.ofReal (exp (-(L x + g x))) ≠ ⊤ := by
    have i := (h.expint G₁).const_mul (exp |g 0|)
    have l := i.lintegral_lt_top
    have mL : Measurable fun x => ENNReal.ofReal (exp (-L x)) := by
      have := h.smooth.continuous; fun_prop
    rw [pos, lintegral_withDensity_eq_lintegral_mul _ mL (by fun_prop)] at l
    refine ne_top_of_le_ne_top l.ne (lintegral_mono fun x => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    have a1 := (abs_le.mp (lg x)).1
    have a2 := neg_abs_le (g 0)
    linarith
  obtain ⟨C, hC⟩ := norm_const (F := fun x => L x + g x) (h.smooth.continuous.add cg.continuous) fin
  have eg := grad_add dL dg C
  have eH : ∀ x, Hess (fun x => L x + g x + C) x = Hess L x + Hess g x := fun x => by
    unfold Hess; rw [eg, fderiv_fun_add (dGL x) (dG x)]
  refine ⟨C, m / 2, b + G₁ ^ 2 / (2 * m), M + G₂, Γ + G₃, γ, ?_⟩
  refine ⟨(h.smooth.add cg).add contDiff_const, by positivity, by have := h.b0; positivity, by have := h.M0; positivity, by have := h.G0; positivity, h.g0,
    fun x => ?_, fun x => ?_, fun x y hy => ?_, hC⟩
  · rw [eg]
    simp only [inner_add_right]
    have a1 := h.diss x
    have a2 : -(‖x‖ * G₁) ≤ ⟪x, gradient g x⟫ := by
      have := (abs_le.mp (abs_real_inner_le_norm x (gradient g x))).1
      have k : ‖x‖ * ‖gradient g x‖ ≤ ‖x‖ * G₁ := by gcongr; exact h1 x
      linarith
    have a3 : ‖x‖ * G₁ ≤ m / 2 * ‖x‖ ^ 2 + G₁ ^ 2 / (2 * m) := by
      have : 0 ≤ (m * ‖x‖ - G₁) ^ 2 / (2 * m) := by positivity
      have e : (m * ‖x‖ - G₁) ^ 2 / (2 * m) = m / 2 * ‖x‖ ^ 2 - ‖x‖ * G₁ + G₁ ^ 2 / (2 * m) := by field_simp; ring
      linarith
    linarith
  · rw [eH]; exact (norm_add_le _ _).trans (add_le_add (h.hess x) (h2 x))
  · rw [eH, eH]
    have e : Hess L y + Hess g y - (Hess L x + Hess g x) = (Hess L y - Hess L x) + (Hess g y - Hess g x) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (h.third x y hy) (h3 x y)).trans ?_)
    have e1 : 1 ≤ exp (γ * ‖x‖) := one_le_exp (mul_nonneg h.g0 (norm_nonneg _))
    have e2 : G₃ * ‖y - x‖ ≤ G₃ * exp (γ * ‖x‖) * ‖y - x‖ := by gcongr; exact le_mul_of_one_le_right G30 e1
    linarith

/-- **Positive definite quadratic forms.** -/
theorem quad {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) :
    ∃ C : ℝ, Tame (fun x => ⟪x, A x⟫ / 2 + C) lm 0 (‖A‖ + 1) 0 0 := by
  have cq : ContDiff ℝ 6 fun x : E => ⟪x, A x⟫ / 2 := (contDiff_id.inner ℝ A.contDiff).div_const 2
  have fin : ∫⁻ x : E, ENNReal.ofReal (exp (-(⟪x, A x⟫ / 2))) ≠ ⊤ := by
    have i := (expint_aux (E := E) (half_pos l0) 0).lintegral_lt_top
    refine ne_top_of_le_ne_top i.ne (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    have := hA x; linarith
  obtain ⟨C, hC⟩ := norm_const (F := fun x : E => ⟪x, A x⟫ / 2) cq.continuous fin
  have eg : gradient (fun x : E => ⟪x, A x⟫ / 2 + C) = fun x => A x := by
    funext x
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have d := (((hasFDerivAt_id x).inner ℝ (A.hasFDerivAt (x := x))).mul_const (1 / 2 : ℝ)).add_const C
    refine (d.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
    · simp only [id]; ring
    · ext y
      have e1 : ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (id x, A x)).comp ((ContinuousLinearMap.id ℝ E).prod A)) y = 1 / 2 * (⟪x, A y⟫ + ⟪y, A x⟫) := by
        change (1 / 2 : ℝ) * (fderivInnerCLM ℝ (id x, A x)) (y, A y) = _
        rw [fderivInnerCLM_apply]; rfl
      refine e1.trans ?_
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm (A x) y, ← sA x y]; ring
  have eH : ∀ x, Hess (fun x : E => ⟪x, A x⟫ / 2 + C) x = A := fun x => by unfold Hess; rw [eg]; exact A.fderiv
  refine ⟨C, cq.add contDiff_const, l0, le_rfl, by positivity, le_rfl, le_rfl, fun x => ?_, fun x => ?_, fun x y _ => ?_, hC⟩
  · rw [eg]; have := hA x; linarith
  · rw [eH]; linarith
  · rw [eH, eH, sub_self, norm_zero]; simp

/-- **A positive definite quadratic form plus a function with bounded derivatives of the orders one to three** is, up to a constant, the potential of a regular target. -/
theorem quad_perturb {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (l0 : 0 < lm) (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {g : E → ℝ} (cg : ContDiff ℝ 6 g)
    {G₁ G₂ G₃ : ℝ} (h1 : ∀ x, ‖gradient g x‖ ≤ G₁) (h2 : ∀ x, ‖Hess g x‖ ≤ G₂) (G30 : 0 ≤ G₃) (h3 : ∀ x y, ‖Hess g y - Hess g x‖ ≤ G₃ * ‖y - x‖) :
    ∃ C m b M Γ γ : ℝ, Tame (fun x => ⟪x, A x⟫ / 2 + g x + C) m b M Γ γ := by
  obtain ⟨C, h⟩ := quad sA l0 hA
  obtain ⟨C', m', b', M', Γ', γ', h'⟩ := perturb h cg h1 h2 G30 h3
  refine ⟨C + C', m', b', M', Γ', γ', ?_⟩
  have e : (fun x : E => ⟪x, A x⟫ / 2 + g x + (C + C')) = fun x => ⟪x, A x⟫ / 2 + C + g x + C' := by funext x; ring
  rw [e]; exact h'

end RTS.GapClass
