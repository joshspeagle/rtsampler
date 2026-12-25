import RTS.Directional.MiniBatchStep.RandomFieldSteps
import RTS.Dynamics.PolarGaussian.GaussianPolarStart

/-!
# Integration by parts for the Gaussian law, and linear fields (paper: `thm:minibatch`)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.GaussIBP

open GaussianStart DerivNorm StepExpansion

section ibp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem int_gauss (g : E → ℝ) : ∫ x, g x ∂stdGaussian E = ∫ x, exp (-L0 x) * g x := by
  have m := measurable_L0 (E := E)
  rw [← withDensity_L0, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

theorem integrable_gauss (g : E → ℝ) :
    Integrable g (stdGaussian E) ↔ Integrable fun x => exp (-L0 x) * g x := by
  have m := measurable_L0 (E := E)
  rw [← withDensity_L0, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem deriv_dens (x e : E) : HasFDerivAt (fun x : E => exp (-L0 x)) (exp (-L0 x) • -innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (L0 : E → ℝ) (innerSL ℝ x) x := by
    have h3 := (h1.const_mul (1 / 2 : ℝ)).add_const (Module.finrank ℝ E / 2 * log (2 * π))
    have e : (L0 : E → ℝ) = fun x => 1 / 2 * ‖x‖ ^ 2 + Module.finrank ℝ E / 2 * log (2 * π) := by
      funext x; unfold L0; ring
    rw [e]
    refine h3.congr_fderiv ?_
    ext y; simp
  exact h2.neg.exp

/-- `E ⟪ξ, e⟫ f(ξ) = E ∂_e f(ξ)`. -/
theorem gauss_ibp {f : E → ℝ} (hf : Differentiable ℝ f) (e : E) (i0 : Integrable f (stdGaussian E))
    (i1 : Integrable (fun ξ => ⟪ξ, e⟫ * f ξ) (stdGaussian E))
    (i2 : Integrable (fun ξ => fderiv ℝ f ξ e) (stdGaussian E)) :
    ∫ ξ, ⟪ξ, e⟫ * f ξ ∂stdGaussian E = ∫ ξ, fderiv ℝ f ξ e ∂stdGaussian E := by
  rw [integrable_gauss] at i0 i1 i2
  rw [int_gauss, int_gauss]
  have d : ∀ x : E, fderiv ℝ (fun x : E => exp (-L0 x)) x e = -(exp (-L0 x) * ⟪x, e⟫) := fun x => by
    rw [(deriv_dens x e).fderiv]; simp
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E)) (𝕜 := ℝ) (f := f)
    (g := fun x => exp (-L0 x)) (v := e) (i2.congr (.of_forall fun x => mul_comm _ _))
    (i1.neg.congr (.of_forall fun x => by simp only [d, Pi.neg_apply]; ring))
    (i0.congr (.of_forall fun x => mul_comm _ _)) (fun x _ => hf x)
    (fun x _ => (deriv_dens x e).differentiableAt)
  simp only [d] at this
  have e1 : ∫ x, exp (-L0 x) * (⟪x, e⟫ * f x) = -∫ x, f x * -(exp (-L0 x) * ⟪x, e⟫) := by
    rw [← integral_neg]; exact integral_congr_ae (.of_forall fun x => by ring)
  rw [e1, this, neg_neg]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

end ibp

/-- Linear fields with slow values are slow with all derivatives. -/
theorem dn_linear' {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F →L[ℝ] G) (k : ℕ) (w : F) : dn k (fun x => L x) w ≤ ‖L w‖ + ‖L‖ := by
  have h2 : ∀ i, ‖iteratedFDeriv ℝ (i + 2) (fun x => L x) w‖ = 0 := fun i => by
    rw [← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (fun x => L x) = fun _ => L := funext fun x => L.fderiv
    rw [this, iteratedFDeriv_succ_const]; simp
  have h1 : ‖iteratedFDeriv ℝ 1 (fun x => L x) w‖ = ‖L‖ := by
    rw [← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (fun x => L x) = fun _ => L := funext fun x => L.fderiv
    rw [this]; simp
  rcases k with _ | k
  · simp [dn]
  · rw [dn, sum_range_succ', sum_range_succ']
    simp only [h2, sum_const_zero, zero_add, h1, norm_iteratedFDeriv_zero]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ}

theorem SC_linear {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hV : ∀ z, 0 ≤ V z)
    (L : (E × E) →L[ℝ] G) (h : Slow V fun z => ‖L z‖) : SC V fun z => L z :=
  ⟨L.contDiff, fun k => (h.add (Slow.const hV ‖L‖)).mono fun z => by
    rw [abs_of_nonneg (dn_nonneg _ _ _), abs_of_nonneg (by positivity)]
    exact dn_linear' L k z⟩

/-- A function whose square is at most `C (1 + V)` is slow. -/
theorem slow_sq (hV : ∀ z, 0 ≤ V z) {f : E × E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, f z ^ 2 ≤ C * (1 + V z)) : Slow V f := fun θ hθ => by
  refine ⟨1 + C * (1 + 1 / θ), by positivity, fun z => ?_⟩
  have v := hV z
  have a1 : |f z| ≤ 1 + f z ^ 2 := by nlinarith [sq_abs (f z), sq_nonneg (|f z| - 1), abs_nonneg (f z)]
  have a2 : V z ≤ 1 / θ * exp (θ * V z) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ, one_mul]; linarith [add_one_le_exp (θ * V z)]
  have a3 : 1 ≤ exp (θ * V z) := one_le_exp (by positivity)
  calc _ ≤ 1 + C * (1 + V z) := a1.trans (by linarith [h z])
    _ ≤ exp (θ * V z) + C * (exp (θ * V z) + 1 / θ * exp (θ * V z)) := by gcongr
    _ = _ := by ring

end RTS.GaussIBP
