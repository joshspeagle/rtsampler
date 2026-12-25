import RTS.Directional.DirectionalLimit.InvarianceCriterion

/-!
# The generator in terms of the covariance (paper: `thm:aniso`, eq. (sphsde))

The generator `gen` of `AnisoGenerator` is written with a square root `K` of the covariance `C = K Kᵀ`. It
depends on `C` only:
`𝓛 f = Df(u, c P_u s - γ' [tr(P_u C) u + 2 λ P_u C u]) + γ' ∑_i D²f((0, P_u C e_i), (0, P_u e_i))`, `γ' = c² τ² / 2`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoForm

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The generator of the spherical diffusion with score `S` and covariance `C` at the position. -/
noncomputable def genC (lam c γ : ℝ) (S : E) (C : E →L[ℝ] E) (f : E × E → ℝ) (z : E × E) : ℝ :=
  fderiv ℝ f z (z.2, c • proj z.2 S -
    γ • ((LinearMap.trace ℝ E (C : E →ₗ[ℝ] E) - ⟪z.2, C z.2⟫) • z.2 + (2 * lam) • proj z.2 (C z.2))) +
  γ * ∑ i, fderiv ℝ (fderiv ℝ f) z (0, proj z.2 (C (stdOrthonormalBasis ℝ E i)))
    (0, proj z.2 (stdOrthonormalBasis ℝ E i))

theorem sum_quad (lam : ℝ) (K : E →L[ℝ] E) {u : E} (hu : ‖u‖ = 1) :
    ∑ j, quad lam u (K (stdOrthonormalBasis ℝ E j)) =
      -((LinearMap.trace ℝ E (cov K : E →ₗ[ℝ] E) - ⟪u, cov K u⟫) / 2) • u - lam • proj u (cov K u) := by
  have h1 : ∑ j, ‖proj u (K (stdOrthonormalBasis ℝ E j))‖ ^ 2 =
      LinearMap.trace ℝ E (cov K : E →ₗ[ℝ] E) - ⟪u, cov K u⟫ := by
    simp only [norm_proj_sq hu, sum_sub_distrib, sum_norm_sq, sum_inner_sq]
  have h2 : ∑ j, ⟪u, K (stdOrthonormalBasis ℝ E j)⟫ • proj u (K (stdOrthonormalBasis ℝ E j)) =
      proj u (cov K u) := by
    have e : cov K u = ∑ j, ⟪u, K (stdOrthonormalBasis ℝ E j)⟫ • K (stdOrthonormalBasis ℝ E j) := by
      change K (ContinuousLinearMap.adjoint K u) = _
      conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' (ContinuousLinearMap.adjoint K u)]
      rw [_root_.map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rw [e, ← projL_apply, _root_.map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, projL_apply]
  have h3 : ∑ j, quad lam u (K (stdOrthonormalBasis ℝ E j)) =
      -((∑ j, ‖proj u (K (stdOrthonormalBasis ℝ E j))‖ ^ 2) / 2) • u -
        lam • ∑ j, ⟪u, K (stdOrthonormalBasis ℝ E j)⟫ • proj u (K (stdOrthonormalBasis ℝ E j)) := by
    simp only [quad, sum_sub_distrib, smul_sum, smul_smul]
    congr 1
    rw [← sum_smul, sum_neg_distrib, sum_div]
  rw [h3, h1, h2]

theorem sum_second (Q : E × E →L[ℝ] E × E →L[ℝ] ℝ) (K : E →L[ℝ] E) (u : E) :
    ∑ j, Q (0, proj u (K (stdOrthonormalBasis ℝ E j))) (0, proj u (K (stdOrthonormalBasis ℝ E j))) =
      ∑ i, Q (0, proj u (cov K (stdOrthonormalBasis ℝ E i))) (0, proj u (stdOrthonormalBasis ℝ E i)) := by
  let b := stdOrthonormalBasis ℝ E
  let I : E →L[ℝ] E × E := (ContinuousLinearMap.inr ℝ E E).comp (projL u)
  have hI : ∀ v, I v = (0, proj u v) := fun v => rfl
  have e1 : ∀ i, I (cov K (b i)) = ∑ j, ⟪K (b j), b i⟫ • I (K (b j)) := fun i => by
    have : cov K (b i) = K (ContinuousLinearMap.adjoint K (b i)) := rfl
    rw [this]
    conv_lhs => rw [← b.sum_repr' (ContinuousLinearMap.adjoint K (b i))]
    rw [_root_.map_sum, _root_.map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, ContinuousLinearMap.adjoint_inner_right]
  have e2 : ∀ j, I (K (b j)) = ∑ i, ⟪K (b j), b i⟫ • I (b i) := fun j => by
    conv_lhs => rw [← b.sum_repr' (K (b j))]
    rw [_root_.map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_comm]
  simp only [← hI]
  change ∑ j, Q (I (K (b j))) (I (K (b j))) = ∑ i, Q (I (cov K (b i))) (I (b i))
  have l : ∀ j, Q (I (K (b j))) (I (K (b j))) = ∑ i, ⟪K (b j), b i⟫ * Q (I (K (b j))) (I (b i)) := fun j => by
    conv_lhs => arg 2; rw [e2 j]
    rw [_root_.map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have r : ∀ i, Q (I (cov K (b i))) (I (b i)) = ∑ j, ⟪K (b j), b i⟫ * Q (I (K (b j))) (I (b i)) := fun i => by
    rw [e1 i, _root_.map_sum, _root_.sum_apply]
    exact sum_congr rfl fun j _ => by rw [map_smul]; rfl
  simp only [l, r]
  exact sum_comm

/-- `thm:aniso`: the limit generator depends on the noise matrix `K` only through `C = K Kᵀ`, and it is the
generator of the spherical diffusion of the paper. -/
theorem gen_eq (lam c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) (f : E × E → ℝ) (z : Phase E) :
    gen lam c τ s K f (up z) = genC lam c ((c * τ) ^ 2 / 2) (s z.1) (cov (K z.1)) f (up z) := by
  have e : c • proj (z.2 : E) (s z.1) + (c * τ) ^ 2 • ∑ j, quad lam (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)) =
      c • proj (z.2 : E) (s z.1) - ((c * τ) ^ 2 / 2) •
        ((LinearMap.trace ℝ E (cov (K z.1) : E →ₗ[ℝ] E) - ⟪(z.2 : E), cov (K z.1) z.2⟫) • (z.2 : E) +
          (2 * lam) • proj (z.2 : E) (cov (K z.1) z.2)) := by
    rw [sum_quad lam (K z.1) (norm_dir z.2)]; module
  have h : gen lam c τ s K f (up z) = fderiv ℝ f (up z) ((z.2 : E), c • proj (z.2 : E) (s z.1) +
      (c * τ) ^ 2 • ∑ j, quad lam (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j))) +
      (c * τ) ^ 2 / 2 * ∑ j, fderiv ℝ (fderiv ℝ f) (up z)
        (0, proj (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)))
        (0, proj (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j))) := rfl
  rw [h, e, sum_second]
  rfl

end RTS.AnisoForm
