import RTS.Optimality.LowerBound.BoundValue
import RTS.Accuracy.BiasSize.BiasCoefficientAlgorithm

/-!
# The information bound for linear functions on Gaussian targets (paper: `thm:info`, `thm:cost-law`(iv))

The target is `N(p, H⁻¹)`, the potential is `⟨H (x - p), x - p⟩ / 2`, the errors of the score of one datum have the covariance `Σ₁ = A Aᵀ` with an
invertible matrix `A`, and `f(x) = w · x`. With `b = H⁻¹ w` the value of the bound is `b · Σ₁ b = w · H⁻¹ Σ₁ H⁻¹ w = |Aᵀ b|²`.

* `target`: the Gaussian target belongs to class (b).
* `gauss_value`: this number is the supremum of `Cov_π (f, ψ)² / E_π |A⁻¹∇ψ|²` over the smooth functions `ψ` with compact support.
* `V_gauss`: it is the value of the information bound `InfoMain.information_bound`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoGauss

open InfoOracle InfoTilt InfoDirection InfoCutoff InfoValue InfoMain
open ContinuousLinearMap (adjoint)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {H A : E →L[ℝ] E} {p : E} {m : ℝ}

omit [FiniteDimensional ℝ E] in
theorem quad_deriv (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (x : E) :
    HasFDerivAt (fun x => ⟪H (x - p), x - p⟫ / 2) (innerSL ℝ (H (x - p))) x := by
  have d := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const p
  have h := (((H.hasFDerivAt (x := x - p)).comp x d).inner ℝ d).mul_const (2⁻¹ : ℝ)
  refine (h.congr_fderiv ?_ : HasFDerivAt (fun x => ⟪H (x - p), x - p⟫ * 2⁻¹) _ x)
  ext y
  have : ⟪H y, x - p⟫ = ⟪H (x - p), y⟫ := by rw [sym, real_inner_comm]
  simp [fderivInnerCLM_apply, this, -map_sub]; ring

theorem linear_deriv (a x : E) : gradient (fun x : E => ⟪a, x⟫) x = a := by
  have d : fderiv ℝ (fun x : E => ⟪a, x⟫) x = InnerProductSpace.toDual ℝ E a := (innerSL ℝ a).fderiv
  rw [gradient, d, LinearIsometryEquiv.symm_apply_apply]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian targets belong to class (b).** The precision matrix `H` is symmetric and at least `m > 0`. -/
theorem target (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (m0 : 0 < m) (lo : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) :
    Target (fun x => ⟪H (x - p), x - p⟫ / 2) fun x => -H (x - p) where
  smooth := ((H.contDiff.comp (contDiff_id.sub contDiff_const)).inner ℝ (contDiff_id.sub contDiff_const)).div_const 2
  grad x w := by rw [(quad_deriv sym x).fderiv, innerSL_apply_apply, inner_neg_left, neg_neg]
  force := by
    refine ⟨fun _ => ‖H‖, (H.contDiff.comp (contDiff_id.sub contDiff_const)).neg, fun i hi x => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have d : fderiv ℝ (fun x => -H (x - p)) = fun _ => -H := funext fun x => by
      have h := ((H.hasFDerivAt (x := x - p)).comp x ((hasFDerivAt_id x).sub_const p)).neg
      rw [ContinuousLinearMap.comp_id] at h
      exact h.fderiv
    rw [← norm_iteratedFDeriv_fderiv, d]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · rw [iteratedFDeriv_const_of_ne h.ne']; simp
  inward := ⟨m / 2, ‖H p‖ ^ 2 / (2 * m), by positivity, fun x => by
    have h1 := lo x
    have h2 := real_inner_le_norm x (H p)
    have h3 : ‖x‖ * ‖H p‖ ≤ m / 2 * ‖x‖ ^ 2 + ‖H p‖ ^ 2 / (2 * m) := by
      have e : m / 2 * ‖x‖ ^ 2 + ‖H p‖ ^ 2 / (2 * m) - ‖x‖ * ‖H p‖ = (m * ‖x‖ - ‖H p‖) ^ 2 / (2 * m) := by field_simp; ring
      have : 0 ≤ (m * ‖x‖ - ‖H p‖) ^ 2 / (2 * m) := by positivity
      linarith
    rw [map_sub, inner_neg_right, inner_sub_right, real_inner_comm (H x)]; linarith⟩

theorem pos_linear (a : E) : Pos fun x : E => ⟪a, x⟫ := (ExplSize.mean_fn a).1

omit [MeasurableSpace E] [BorelSpace E] in
/-- The solution of the Poisson equation for `f(x) = w · x` is `-b · x` with `H b = w`. -/
theorem poisson_linear (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (b x : E) :
    OverStep.gen (fun x => -H (x - p)) (fun x : E => ⟪-b, x⟫) x = ⟪H b, x⟫ - ⟪H b, p⟫ := by
  have d : ∀ x, fderiv ℝ (fun x : E => ⟪-b, x⟫) x = innerSL ℝ (-b) := fun x => (innerSL ℝ (-b)).fderiv
  have d2 : fderiv ℝ (fderiv ℝ fun x : E => ⟪-b, x⟫) x = 0 := by
    rw [show fderiv ℝ (fun x : E => ⟪-b, x⟫) = fun _ => innerSL ℝ (-b) from funext d]; simp
  rw [OverStep.gen, OverStep.lap, d, d2]
  rw [← inner_sub_right, sym]
  simp [-map_sub]

/-- The covariance of `w · x` with a function of the class is the mean of its derivative in the direction `H⁻¹ w`. -/
theorem cov_linear (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (m0 : 0 < m) (lo : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (b : E) {u : E → ℝ} (hu : Pos u) :
    cov[fun x => ⟪H b, x⟫, u; volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2)] =
      ∫ x, ⟪gradient u x, b⟫ ∂volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2) := by
  rw [(target sym m0 lo).cov_poisson hu (pos_linear (-b)) (poisson_linear sym b), ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [linear_deriv, inner_neg_right, neg_neg]

theorem info_linear (iA : IsUnit A) (b x : E) : info (fun _ => A) (fun x : E => ⟪A (adjoint A b), x⟫) x = ‖adjoint A b‖ ^ 2 := by
  rw [info, linear_deriv]
  change ‖(Ring.inverse A * A) (adjoint A b)‖ ^ 2 = _
  rw [Ring.inverse_mul_cancel _ iA]; rfl

theorem inner_value (b : E) : ⟪A (adjoint A b), b⟫ = ‖adjoint A b‖ ^ 2 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- The Cauchy-Schwarz bound for linear functions on Gaussian targets. -/
theorem cov_linear_le (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (m0 : 0 < m) (lo : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (iA : IsUnit A) (b : E)
    {u : E → ℝ} (hu : Pos u) : cov[fun x => ⟪H b, x⟫, u; volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2)] ^ 2 ≤
      ‖adjoint A b‖ ^ 2 * ∫ x, info (fun _ => A) u x ∂volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2) := by
  have T := target (p := p) sym m0 lo
  have := T.prob
  have g2 := T.mem_gradient hu
  have h2 : MemLp (fun x => ⟪gradient u x, b⟫) 2 (volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2)) := g2.inner_const b
  have i2 : Integrable (fun x => info (fun _ => A) u x) (volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2)) := by
    have k : MemLp (fun x => Ring.inverse A (gradient u x)) 2 (volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2)) :=
      (Ring.inverse A).comp_memLp' g2
    exact (memLp_two_iff_integrable_sq_norm k.aestronglyMeasurable).mp k
  have c := HypoBoch.center h2
  have n : 0 ≤ ∫ x, (⟪gradient u x, b⟫ - ∫ y, ⟪gradient u y, b⟫ ∂volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2)) ^ 2
      ∂volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2) := integral_nonneg fun x => sq_nonneg _
  rw [cov_linear sym m0 lo b hu, ← integral_const_mul]
  refine (by linarith : _ ≤ ∫ x, ⟪gradient u x, b⟫ ^ 2 ∂volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2)).trans ?_
  refine integral_mono h2.integrable_sq (i2.const_mul _) fun x => ?_
  have e : ⟪gradient u x, b⟫ = ⟪Ring.inverse A (gradient u x), adjoint A b⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    change _ = ⟪(A * Ring.inverse A) (gradient u x), b⟫
    rw [Ring.mul_inverse_cancel _ iA]; rfl
  beta_reduce
  rw [e, info, ← mul_pow, ← sq_abs]
  gcongr
  rw [mul_comm]; exact abs_real_inner_le_norm _ _

/-- **The value of the bound for linear functions on Gaussian targets.** With `b = H⁻¹ w` the supremum of `Cov_π (w · x, ψ)² / E_π |A⁻¹∇ψ|²`
over the smooth functions `ψ` with compact support is `|Aᵀ b|² = w · H⁻¹ Σ₁ H⁻¹ w`. -/
theorem gauss_value (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (m0 : 0 < m) (lo : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (iA : IsUnit A) {b : E}
    (b0 : adjoint A b ≠ 0) :
    IsLUB {v | ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      0 < ∫ x, info (fun _ => A) ψ x ∂(volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2)) ∧
      v = cov[fun x => ⟪H b, x⟫, ψ; volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2)] ^ 2 /
        ∫ x, info (fun _ => A) ψ x ∂volume.tilted fun x => -(⟪H (x - p), x - p⟫ / 2)} (‖adjoint A b‖ ^ 2) := by
  have T := target (p := p) sym m0 lo
  have := T.prob
  have q0 : 0 < ‖adjoint A b‖ ^ 2 := by positivity
  constructor
  · rintro v ⟨ψ, cψ, sψ, J0, rfl⟩
    rw [div_le_iff₀ J0]
    exact cov_linear_le sym m0 lo iA b (pos_compact cψ sψ)
  · intro y hy
    have pa := pos_linear (E := E) (A (adjoint A b))
    obtain ⟨ψ, cψ, sψ, l1, l2⟩ := approx pa.smooth (T.mem pa) (T.mem_gradient pa) (T.mem (pos_linear (H b)))
      (B := fun _ => Ring.inverse A) continuous_const (K := ‖Ring.inverse A‖) fun _ => le_rfl
    change Tendsto (fun n => ∫ x, info (fun _ => A) (ψ n) x ∂_) _
      (𝓝 (∫ x, info (fun _ => A) (fun x : E => ⟪A (adjoint A b), x⟫) x ∂_)) at l2
    simp only [info_linear iA] at l2
    rw [cov_linear sym m0 lo b pa] at l1
    simp only [linear_deriv, inner_value, integral_const, probReal_univ, one_smul] at l1 l2
    have l3 := (l1.pow 2).div l2 q0.ne'
    rw [sq (‖adjoint A b‖ ^ 2), mul_div_assoc, div_self q0.ne', mul_one] at l3
    exact le_of_tendsto l3 ((l2.eventually (lt_mem_nhds q0)).mono fun n h => hy ⟨ψ n, cψ n, sψ n, h, rfl⟩)

/-- **The value of the information bound on Gaussian targets** (`thm:info`(i)). For the target `N(p, H⁻¹)`, errors with the constant covariance
`Σ₁ = A Aᵀ` and `f(x) = w · x` it is `w · H⁻¹ Σ₁ H⁻¹ w = |Aᵀ b|²` with `H b = w`. -/
theorem V_gauss (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (m0 : 0 < m) (lo : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (iA : IsUnit A) {b : E}
    (b0 : adjoint A b ≠ 0) : V (fun _ => A) (fun x => ⟪H (x - p), x - p⟫ / 2) (fun x => ⟪H b, x⟫) = ENNReal.ofReal (‖adjoint A b‖ ^ 2) :=
  V_of_isLUB (gauss_value sym m0 lo iA b0)

end RTS.InfoGauss
