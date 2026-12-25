import RTS.Adjusted.GeneralAcceptance.AcceptanceDefs
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The Gaussian Poincaré inequality for `C¹` functions (paper: `thm:acceptance`)

For the standard normal law `γ` on a Euclidean space and a `C¹` function `g` with compact support, `Var_γ(g) ≤ ∫ |∇g|² dγ`
(`gauss_poincare`). `HypoGrad.space_poinc` contains the inequality for smooth functions. A convolution with a smooth kernel of small support
carries it over, because it converges to `g` together with the derivative (`mollify`).

The module `AccSphere` applies the inequality to functions of the form `k(|x|) f(x/|x|)`, and obtains the Poincaré inequality on the sphere.
-/

open Real MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Convolution

namespace RTS.AccSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {g : E → ℝ}

/-- The Gaussian Poincaré inequality for smooth functions with compact support. -/
theorem gauss_smooth (cg : ContDiff ℝ ∞ g) (sg : HasCompactSupport g) :
    ∫ x, (g x - ∫ y, g y ∂stdGaussian E) ^ 2 ∂stdGaussian E ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂stdGaussian E := by
  obtain ⟨S, hS⟩ := HypoGrad.half_force (E := E)
  have h := HypoGrad.space_poinc (U := fun x : E => ‖x‖ ^ 2 / 2) (g := g) ((contDiff_norm_sq ℝ).div_const 2) HypoGrad.half_sq hS one_pos
    (fun x w => by
      have e : fderiv ℝ (fun x : E => -x) x = -ContinuousLinearMap.id ℝ E := (hasFDerivAt_id x).fun_neg.fderiv
      rw [e]; simp) (HypoBoch.test_cx (HypoBoch.cx_compact cg sg))
  rwa [HypoGrad.gauss_law, div_one] at h

/-- The convolution of a bounded function with a normed bump function is bounded. -/
theorem conv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (b : ContDiffBump (0 : E)) {f : E → F} {C : ℝ}
    (cf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C) (x : E) : ‖(b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ ≤ 3 * C := by
  have a := b.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := 2 * C) cf.aestronglyMeasurable fun y _ => by
    rw [dist_eq_norm]; linarith [norm_sub_le (f y) (f x), hC x, hC y]
  rw [dist_eq_norm] at a
  have := norm_sub_norm_le ((b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) (f x)
  linarith [hC x]

/-- **Mollification.** A `C¹` function with compact support is the pointwise limit of smooth functions `h n` with compact support, its derivative
is the pointwise limit of their derivatives, and all of them have a common bound. -/
theorem mollify (cg : ContDiff ℝ 1 g) (sg : HasCompactSupport g) : ∃ (h : ℕ → E → ℝ) (B : ℝ),
    (∀ n, ContDiff ℝ ∞ (h n) ∧ HasCompactSupport (h n)) ∧ (∀ x, Tendsto (fun n => h n x) atTop (𝓝 (g x))) ∧
      (∀ x, Tendsto (fun n => fderiv ℝ (h n) x) atTop (𝓝 (fderiv ℝ g x))) ∧ ∀ n x, |h n x| ≤ B ∧ ‖fderiv ℝ (h n) x‖ ≤ B := by
  let b : ℕ → ContDiffBump (0 : E) := fun n => ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) this]; linarith⟩
  have cd : Continuous (fderiv ℝ g) := cg.continuous_fderiv (by norm_num)
  obtain ⟨B₀, hB₀⟩ := sg.exists_bound_of_continuous cg.continuous
  obtain ⟨B₁, hB₁⟩ := (sg.fderiv ℝ).exists_bound_of_continuous cd
  let h : ℕ → E → ℝ := fun n => (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have eL : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR E = (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) := by
    ext c A v; simp [ContinuousLinearMap.precompR_apply]
  have lb : ∀ n, LocallyIntegrable ((b n).normed volume) (volume : Measure E) := fun n => (b n).continuous_normed.locallyIntegrable
  have fd : ∀ n x, fderiv ℝ (h n) x = ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ g) x := fun n x => by
    have := (sg.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (lb n) cg x).fderiv
    rw [eL] at this; exact this
  have lim : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨h, 3 * max B₀ B₁, fun n => ⟨(b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed
    cg.continuous.locallyIntegrable, HasCompactSupport.convolution _ (b n).hasCompactSupport_normed sg⟩, fun x =>
    ContDiffBump.convolution_tendsto_right_of_continuous lim cg.continuous x, fun x => ?_, fun n x => ⟨?_, ?_⟩⟩
  · simp only [fd]
    exact ContDiffBump.convolution_tendsto_right_of_continuous lim cd x
  · exact conv_bound (b n) cg.continuous (fun x => (hB₀ x).trans (le_max_left _ _)) x
  · rw [fd]
    exact conv_bound (b n) cd (fun x => (hB₁ x).trans (le_max_right _ _)) x

/-- **The Gaussian Poincaré inequality** for `C¹` functions with compact support. -/
theorem gauss_poincare (cg : ContDiff ℝ 1 g) (sg : HasCompactSupport g) :
    ∫ x, (g x - ∫ y, g y ∂stdGaussian E) ^ 2 ∂stdGaussian E ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂stdGaussian E := by
  obtain ⟨h, B, hs, l0, l1, bd⟩ := mollify cg sg
  have m0 : ∀ {f : E → ℝ}, Continuous f → HasCompactSupport f → MemLp f 2 (stdGaussian E) := fun cf sf => cf.memLp_of_hasCompactSupport sf
  have c1 : ∀ n, Continuous (fderiv ℝ (h n)) := fun n => (hs n).1.continuous_fderiv (by simp)
  have key : ∀ n, ∫ x, h n x ^ 2 ∂stdGaussian E - (∫ x, h n x ∂stdGaussian E) ^ 2 ≤ ∫ x, ‖fderiv ℝ (h n) x‖ ^ 2 ∂stdGaussian E := fun n => by
    rw [← HypoBoch.center (m0 (hs n).1.continuous (hs n).2)]
    exact gauss_smooth (hs n).1 (hs n).2
  have t1 : Tendsto (fun n => ∫ x, h n x ∂stdGaussian E) atTop (𝓝 (∫ x, g x ∂stdGaussian E)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => (hs n).1.continuous.aestronglyMeasurable) (integrable_const B)
      (fun n => .of_forall fun x => (bd n x).1) (.of_forall l0)
  have t2 : Tendsto (fun n => ∫ x, h n x ^ 2 ∂stdGaussian E) atTop (𝓝 (∫ x, g x ^ 2 ∂stdGaussian E)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B ^ 2) (fun n => ((hs n).1.continuous.pow 2).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bd n x).1 2) (.of_forall fun x => (l0 x).pow 2)
  have t3 : Tendsto (fun n => ∫ x, ‖fderiv ℝ (h n) x‖ ^ 2 ∂stdGaussian E) atTop (𝓝 (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂stdGaussian E)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B ^ 2) (fun n => ((c1 n).norm.pow 2).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow, abs_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (bd n x).2 2) (.of_forall fun x => (l1 x).norm.pow 2)
  rw [HypoBoch.center (m0 cg.continuous sg)]
  exact le_of_tendsto_of_tendsto' (t2.sub (t1.pow 2)) t3 key

end RTS.AccSphere
