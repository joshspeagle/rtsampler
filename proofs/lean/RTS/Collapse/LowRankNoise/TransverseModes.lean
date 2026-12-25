import RTS.Collapse.IsotropicNoise.ManifoldUniqueness

/-!
# The generator on transverse modes (paper: `res:collapse`)

The generator with score `s` and covariance `C = r² P_V` applied to products `η(x) G(u)`. For a unit vector `e` in
the orthogonal complement of `V` this gives the exact action on `X²`, `X U` and `U²`, where `X = ⟪x - x₀, e⟫` and
`U = ⟪u, e⟫`, and on `|P_V u|²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoModes

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The drift of the direction in the generator. -/
noncomputable def drift (lam c γ : ℝ) (S : E) (C : E →L[ℝ] E) (u : E) : E :=
  c • proj u S - γ • ((LinearMap.trace ℝ E (C : E →ₗ[ℝ] E) - ⟪u, C u⟫) • u + (2 * lam) • proj u (C u))

/-- The generator on a function of the direction. -/
noncomputable def vg (lam c γ : ℝ) (S : E) (C : E →L[ℝ] E) (G : E → ℝ) (u : E) : ℝ :=
  fderiv ℝ G u (drift lam c γ S C u) +
  γ * ∑ i, fderiv ℝ (fderiv ℝ G) u (proj u (C (stdOrthonormalBasis ℝ E i))) (proj u (stdOrthonormalBasis ℝ E i))

theorem genC_prod (lam c γ : ℝ) (S : E) (C : E →L[ℝ] E) {η G : E → ℝ} (hη : ContDiff ℝ 2 η) (hG : ContDiff ℝ 2 G)
    (z : E × E) : genC lam c γ S C (fun z => η z.1 * G z.2) z =
      fderiv ℝ η z.1 z.2 * G z.2 + η z.1 * vg lam c γ S C G z.2 := by
  have hf : ContDiff ℝ 2 fun z : E × E => η z.1 * G z.2 := (hη.comp contDiff_fst).mul (hG.comp contDiff_snd)
  have d1 : ∀ x, HasFDerivAt η (fderiv ℝ η x) x := fun x => ((hη.differentiable two_ne_zero) x).hasFDerivAt
  have d2 : ∀ x, HasFDerivAt G (fderiv ℝ G x) x := fun x => ((hG.differentiable two_ne_zero) x).hasFDerivAt
  have h1 : fderiv ℝ (fun z : E × E => η z.1 * G z.2) z = _ :=
    (((d1 z.1).comp z hasFDerivAt_fst).mul ((d2 z.2).comp z hasFDerivAt_snd)).fderiv
  have h2 : ∀ a b, fderiv ℝ (fun z : E × E => η z.1 * G z.2) z (a, b) =
      fderiv ℝ η z.1 a * G z.2 + η z.1 * fderiv ℝ G z.2 b := fun a b => by
    rw [h1]
    change η z.1 * fderiv ℝ G z.2 b + G z.2 * fderiv ℝ η z.1 a = _
    ring
  have h3 : (fderiv ℝ fun v => η z.1 * G v) = fun v => η z.1 • fderiv ℝ G v := by
    funext v; exact ((d2 v).const_mul (η z.1)).fderiv
  have g1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by rw [one_add_one_eq_two])
  have h4 : ∀ v w, fderiv ℝ (fderiv ℝ fun z : E × E => η z.1 * G z.2) z (0, v) (0, w) =
      η z.1 * fderiv ℝ (fderiv ℝ G) z.2 v w := fun v w => by
    have h5 := slice_second hf z.1 z.2 v w
    rw [Prod.mk.eta] at h5
    have h6 : fderiv ℝ (fun v => η z.1 • fderiv ℝ G v) z.2 = _ :=
      (((g1.differentiable one_ne_zero) z.2).hasFDerivAt.const_smul (η z.1)).fderiv
    rw [← h5]
    change fderiv ℝ (fderiv ℝ fun v => η z.1 * G v) z.2 v w = _
    rw [h3, h6]; rfl
  rw [genC, h2]
  simp only [h4]
  rw [vg, drift, ← mul_sum]; ring

theorem vg_one (lam c γ : ℝ) (S : E) (C : E →L[ℝ] E) (u : E) : vg lam c γ S C (fun _ => 1) u = 0 := by
  have h : (fderiv ℝ fun _ : E => (1 : ℝ)) = fun _ => 0 := by funext v; exact (hasFDerivAt_const (1 : ℝ) v).fderiv
  have h2 : fderiv ℝ (fun _ : E => (0 : E →L[ℝ] ℝ)) u = 0 := (hasFDerivAt_const (0 : E →L[ℝ] ℝ) u).fderiv
  rw [vg, h, h2]
  simp

/-- A linear function of the direction. -/
theorem vg_lin (lam c γ : ℝ) (S : E) (C : E →L[ℝ] E) (e u : E) :
    vg lam c γ S C (fun v => ⟪v, e⟫) u = ⟪drift lam c γ S C u, e⟫ := by
  have h0 : ∀ v, HasFDerivAt (fun v : E => ⟪v, e⟫) (innerSL ℝ e) v := fun v => by
    have : (fun v : E => ⟪v, e⟫) = fun v => innerSL ℝ e v := funext fun v => real_inner_comm _ _
    rw [this]; exact (innerSL ℝ e).hasFDerivAt
  have h : (fderiv ℝ fun v : E => ⟪v, e⟫) = fun _ => innerSL ℝ e := by funext v; exact (h0 v).fderiv
  have h2 : fderiv ℝ (fun _ : E => (innerSL ℝ e : E →L[ℝ] ℝ)) u = 0 := (hasFDerivAt_const _ u).fderiv
  rw [vg, h, h2]
  simp only [_root_.zero_apply, sum_const_zero, mul_zero, add_zero]
  exact real_inner_comm _ _

/-- A quadratic function `⟪v, M v⟫` of the direction, for a symmetric `M`. -/
theorem vg_quad (lam c γ : ℝ) (S : E) (C : E →L[ℝ] E) {M : E →L[ℝ] E} (hM : ∀ v w, ⟪M v, w⟫ = ⟪v, M w⟫) (u : E) :
    vg lam c γ S C (fun v => ⟪v, M v⟫) u = 2 * ⟪drift lam c γ S C u, M u⟫ +
      2 * γ * ∑ i, ⟪proj u (C (stdOrthonormalBasis ℝ E i)), M (proj u (stdOrthonormalBasis ℝ E i))⟫ := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • (innerSL ℝ).comp M
  have hB : ∀ v w, B v w = 2 * ⟪M v, w⟫ := fun v w => rfl
  have h0 : ∀ v, HasFDerivAt (fun v : E => ⟪v, M v⟫) (B v) v := fun v => by
    have := (hasFDerivAt_id (𝕜 := ℝ) v).inner ℝ (M.hasFDerivAt (x := v))
    refine this.congr_fderiv ?_
    ext w
    rw [hB]
    change ⟪v, M w⟫ + ⟪w, M v⟫ = _
    rw [← hM, real_inner_comm (M v) w]; ring
  have h : (fderiv ℝ fun v : E => ⟪v, M v⟫) = fun v => B v := by funext v; exact (h0 v).fderiv
  have h2 : fderiv ℝ (fun v => B v) u = B := B.hasFDerivAt.fderiv
  rw [vg, h, h2, hB, real_inner_comm]
  have h3 : ∀ i, B (proj u (C (stdOrthonormalBasis ℝ E i))) (proj u (stdOrthonormalBasis ℝ E i)) =
      2 * ⟪proj u (C (stdOrthonormalBasis ℝ E i)), M (proj u (stdOrthonormalBasis ℝ E i))⟫ := fun i => by
    rw [hB, hM]
  simp only [h3]
  rw [← mul_sum]; ring

section null
variable (V : Submodule ℝ E)

theorem symm_proj (v w : E) : ⟪V.starProjection v, w⟫ = ⟪v, V.starProjection w⟫ :=
  V.inner_starProjection_left_eq_right v w

theorem idem_proj (v : E) : V.starProjection (V.starProjection v) = V.starProjection v :=
  V.starProjection_eq_self_iff.mpr (V.orthogonalProjectionOnto v).2

variable {V}

theorem cov_proj (r : ℝ) : cov (r • V.starProjection) = r ^ 2 • V.starProjection := by
  ext v
  refine ext_inner_left ℝ fun w => ?_
  change ⟪w, r • V.starProjection (ContinuousLinearMap.adjoint (r • V.starProjection) v)⟫ = ⟪w, r ^ 2 • V.starProjection v⟫
  rw [real_inner_smul_right, ← symm_proj, ContinuousLinearMap.adjoint_inner_right, real_inner_smul_right]
  change r * ⟪r • V.starProjection (V.starProjection w), v⟫ = _
  rw [idem_proj, real_inner_smul_left, symm_proj]; ring

/-- The weight of the direction inside `V`. -/
noncomputable def qd (V : Submodule ℝ E) (u : E) : ℝ := ⟪u, V.starProjection u⟫

theorem drift_proj (lam c γ r : ℝ) (S u : E) : drift lam c γ S (r ^ 2 • V.starProjection) u =
    c • (S - ⟪u, S⟫ • u) - (γ * r ^ 2) • ((Module.finrank ℝ V - qd V u) • u +
      (2 * lam) • (V.starProjection u - qd V u • u)) := by
  have h1 : (r ^ 2 • V.starProjection : E →L[ℝ] E) u = r ^ 2 • V.starProjection u := rfl
  rw [drift, AnisoRestrict.trace_proj, h1, proj, proj, real_inner_smul_right, qd]
  module

/-! ### One transverse mode -/

theorem perp {e : E} (he : e ∈ Vᗮ) (v : E) : ⟪V.starProjection v, e⟫ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (V.orthogonalProjectionOnto v).2 he

theorem sum_mul (x y : E) : ∑ i, ⟪x, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E i, y⟫ = ⟪x, y⟫ :=
  (stdOrthonormalBasis ℝ E).sum_inner_mul_inner x y

/-- The generator on `U = ⟪u, e⟫`, `e` orthogonal to `V`. -/
theorem vg_U (lam c γ r : ℝ) (S u : E) {e : E} (he : e ∈ Vᗮ) :
    vg lam c γ S (r ^ 2 • V.starProjection) (fun v => ⟪v, e⟫) u = c * (⟪S, e⟫ - ⟪u, S⟫ * ⟪u, e⟫) -
      γ * r ^ 2 * (Module.finrank ℝ V - (1 + 2 * lam) * qd V u) * ⟪u, e⟫ := by
  rw [vg_lin, drift_proj]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, perp he]
  ring

/-- The generator on `U²`. -/
theorem vg_U2 (lam c γ r : ℝ) (S u : E) {e : E} (he : e ∈ Vᗮ) :
    vg lam c γ S (r ^ 2 • V.starProjection) (fun v => ⟪v, e⟫ ^ 2) u =
      2 * c * (⟪S, e⟫ - ⟪u, S⟫ * ⟪u, e⟫) * ⟪u, e⟫ -
        2 * (γ * r ^ 2) * (Module.finrank ℝ V - (2 + 2 * lam) * qd V u) * ⟪u, e⟫ ^ 2 := by
  let M : E →L[ℝ] E := (innerSL ℝ e).smulRight e
  have hM : ∀ v, M v = ⟪e, v⟫ • e := fun v => rfl
  have e1 : (fun v : E => ⟪v, e⟫ ^ 2) = fun v => ⟪v, M v⟫ := by
    funext v; rw [hM, real_inner_smul_right, real_inner_comm v e]; ring
  have sM : ∀ v w, ⟪M v, w⟫ = ⟪v, M w⟫ := fun v w => by
    rw [hM, hM, real_inner_smul_left, real_inner_smul_right, real_inner_comm v e]; ring
  have t : ∀ i, ⟪proj u ((r ^ 2 • V.starProjection : E →L[ℝ] E) (stdOrthonormalBasis ℝ E i)),
      M (proj u (stdOrthonormalBasis ℝ E i))⟫ = r ^ 2 * (⟪u, e⟫ ^ 2 *
        (⟪V.starProjection u, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E i, u⟫) - ⟪u, e⟫ *
          (⟪V.starProjection u, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E i, e⟫)) := fun i => by
    have h1 : (r ^ 2 • V.starProjection : E →L[ℝ] E) (stdOrthonormalBasis ℝ E i) =
        r ^ 2 • V.starProjection (stdOrthonormalBasis ℝ E i) := rfl
    rw [hM, h1, proj, proj, real_inner_smul_right, inner_sub_right e, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right u, real_inner_smul_right e, perp he, ← symm_proj V u,
      real_inner_comm (stdOrthonormalBasis ℝ E i) e, real_inner_comm u e, real_inner_comm (stdOrthonormalBasis ℝ E i) u]
    ring
  rw [e1, vg_quad lam c γ S _ sM, sum_congr rfl fun i _ => t i, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_mul, sum_mul, perp he, hM, real_inner_smul_right, ← vg_lin, vg_U lam c γ r S u he, real_inner_comm u e,
    symm_proj, qd]
  ring

theorem sum_norm_proj_sub : ∑ i, ⟪V.starProjection (stdOrthonormalBasis ℝ E i),
    V.starProjection (stdOrthonormalBasis ℝ E i)⟫ = Module.finrank ℝ V := by
  have h := sum_norm_sq (V.starProjection : E →L[ℝ] E)
  have h1 : cov (V.starProjection : E →L[ℝ] E) = (1 : ℝ) • V.starProjection := by
    have := cov_proj (V := V) 1
    rwa [one_smul, one_pow] at this
  rw [h1, AnisoRestrict.trace_proj, one_mul] at h
  rw [← h]
  exact sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _

/-- The generator on the weight `|P_V u|²` of the direction inside `V`. -/
theorem vg_qd (lam c γ r : ℝ) (S : E) {u : E} :
    vg lam c γ S (r ^ 2 • V.starProjection) (qd V) u = 2 * c * (⟪S, V.starProjection u⟫ - ⟪u, S⟫ * qd V u) +
      2 * (γ * r ^ 2) * (1 - qd V u) * (Module.finrank ℝ V - (2 + 2 * lam) * qd V u) := by
  have q1 : ⟪V.starProjection u, V.starProjection u⟫ = qd V u := by rw [symm_proj, idem_proj, qd]
  have q2 : ⟪u, V.starProjection u⟫ = qd V u := rfl
  have t : ∀ i, ⟪proj u ((r ^ 2 • V.starProjection : E →L[ℝ] E) (stdOrthonormalBasis ℝ E i)),
      V.starProjection (proj u (stdOrthonormalBasis ℝ E i))⟫ = r ^ 2 *
        (⟪V.starProjection (stdOrthonormalBasis ℝ E i), V.starProjection (stdOrthonormalBasis ℝ E i)⟫ -
          ⟪V.starProjection u, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E i, u⟫ -
          ⟪V.starProjection u, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E i, V.starProjection u⟫ +
          qd V u * (⟪V.starProjection u, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E i, u⟫)) := fun i => by
    have h1 : (r ^ 2 • V.starProjection : E →L[ℝ] E) (stdOrthonormalBasis ℝ E i) =
        r ^ 2 • V.starProjection (stdOrthonormalBasis ℝ E i) := rfl
    have h2 : ⟪V.starProjection (stdOrthonormalBasis ℝ E i), V.starProjection u⟫ =
        ⟪V.starProjection u, stdOrthonormalBasis ℝ E i⟫ := by
      rw [symm_proj, idem_proj, real_inner_comm]
    have h3 : ⟪u, V.starProjection (stdOrthonormalBasis ℝ E i)⟫ = ⟪V.starProjection u, stdOrthonormalBasis ℝ E i⟫ :=
      (symm_proj V u _).symm
    rw [h1, proj, proj, map_sub, map_smul]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_smul_left, h2, h3, q2]
    rw [real_inner_comm (stdOrthonormalBasis ℝ E i) u, real_inner_comm (stdOrthonormalBasis ℝ E i)
      (V.starProjection u)]
    ring
  change vg lam c γ S (r ^ 2 • V.starProjection) (fun v => ⟪v, V.starProjection v⟫) u = _
  rw [vg_quad lam c γ S _ (symm_proj V), sum_congr rfl fun i _ => t i, ← mul_sum, sum_add_distrib, sum_sub_distrib,
    sum_sub_distrib, ← mul_sum, sum_mul, sum_mul, sum_norm_proj_sub, q1, symm_proj, q2, drift_proj]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, q1, q2]
  ring

end null

end RTS.AnisoModes
