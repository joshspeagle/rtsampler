import RTS.Collapse.IsotropicNoise.IsotropicGenerator
import RTS.Bias.AveragedStep.NoisyKickMeanContinued

/-!
# Spherical diffusion, friction and forcing (paper: running text of `ss:noise`, `ss:mechanism`, `ss:friction`,
`pf:averaged` and `pf:friction`)

`c = 1 / (D - 1)`, and `Δ_S = ∑ V_i²` is the Laplacian `lap` of the unit sphere.

* `lap_first`, `lap_second`: `Δ_S u_a = -(D-1) u_a` and `Δ_S u_a² = 2 |a|² - 2 D u_a²`.
* `lap_symm`, `lap_mean`: `Δ_S` is self-adjoint for the uniform law and has mean zero.
* `adjoint_V`, `adjoint_A`, `adjoint_B`: the adjoints `e:adjoints` of the paper in weak form, with a weight.
* `step_rate`: mean change of a smooth observable in one noisy DKD step per unit orbital time, at fixed friction
  `γ_n = σ² h_⊥ / 2`.
* `velocity_rate`, `square_rate`, `mean_forcing`: damping `D/(D-1) γ_n` of the velocity, and the forcing of its
  square, whose mean over the coordinates is twice the damping rate.
* `tangent_energy`: energy of the tangent perturbation before the normalization.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.TextNoiseSphere

open Sampler AnisoKick AnisoGenerator AnisoInvariance AnisoIso AnisoForm

section laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fderiv_first (a : E) : fderiv ℝ (fun v : E => ⟪v, a⟫) = fun _ => innerSL ℝ a := by
  have h : (fun v : E => ⟪v, a⟫) = innerSL ℝ a := by ext v; simp [real_inner_comm]
  funext u
  rw [h]; exact (innerSL ℝ a).fderiv

theorem hasFDerivAt_inner (a u : E) : HasFDerivAt (fun v : E => ⟪v, a⟫) (innerSL ℝ a) u := by
  have h : (fun v : E => ⟪v, a⟫) = innerSL ℝ a := by ext v; simp [real_inner_comm]
  rw [h]; exact (innerSL ℝ a).hasFDerivAt

theorem cd_inner {n : WithTop ℕ∞} (a : E) : ContDiff ℝ n fun v : E => ⟪v, a⟫ := contDiff_id.inner ℝ contDiff_const

theorem fderiv_square (a : E) : fderiv ℝ (fun v : E => ⟪v, a⟫ ^ 2) = fun u => (2 * ⟪u, a⟫) • innerSL ℝ a := by
  funext u
  have h := (hasFDerivAt_inner a u).pow 2
  rw [h.fderiv]; norm_num

theorem second_square (a u v w : E) :
    fderiv ℝ (fderiv ℝ fun v : E => ⟪v, a⟫ ^ 2) u v w = 2 * ⟪v, a⟫ * ⟪w, a⟫ := by
  rw [fderiv_square]
  have h := ((hasFDerivAt_inner a u).const_mul 2).smul_const (innerSL ℝ a)
  rw [h.fderiv]
  change (2 * ⟪a, v⟫) * ⟪a, w⟫ = _
  rw [real_inner_comm a v, real_inner_comm a w]

variable [FiniteDimensional ℝ E]

local notation "DD" => (Module.finrank ℝ E : ℝ)

/-- `Δ_S` annihilates constants (`ss:mechanism`). -/
theorem lap_const (r : ℝ) (u : E) : lap (fun _ => r) u = 0 := by
  have h : ∀ a : E, tang a (fun _ : E => r) = fun _ => 0 := fun a => by funext v; simp [tang]
  simp only [lap, h]
  simp [tang]

/-- Every coordinate of the direction is a first spherical harmonic, `Δ_S u_a = -(D-1) u_a` (`ss:friction`). -/
theorem lap_first (a : E) {u : E} (hu : ‖u‖ = 1) : lap (fun v => ⟪v, a⟫) u = -((DD - 1) * ⟪u, a⟫) := by
  rw [lap_eq (cd_inner a) hu, fderiv_first]
  simp [real_inner_comm]

/-- One kick with noise `c σ h ζ` contributes `½ c² σ² h² Δ_S`, which shrinks linear functions of the direction by
the factor `d = ½ c σ² h²` (`ss:mechanism`). -/
theorem shrink {c : ℝ} (hc : c * (DD - 1) = 1) (σ h : ℝ) (a : E) {u : E} (hu : ‖u‖ = 1) :
    1 / 2 * (c ^ 2 * σ ^ 2 * h ^ 2) * lap (fun v => ⟪v, a⟫) u = -(1 / 2 * c * σ ^ 2 * h ^ 2 * ⟪u, a⟫) := by
  rw [lap_first a hu]
  linear_combination (-(1 / 2 * c * σ ^ 2 * h ^ 2 * ⟪u, a⟫)) * hc

theorem sum_proj_sq (a : E) {u : E} (hu : ‖u‖ = 1) :
    ∑ i, ⟪proj u (stdOrthonormalBasis ℝ E i), a⟫ ^ 2 = ‖a‖ ^ 2 - ⟪u, a⟫ ^ 2 := by
  rw [← norm_proj_sq hu, ← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (proj u a)]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]; congr 1
  simp only [proj, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u (stdOrthonormalBasis ℝ E i)]; ring

/-- `Δ_S u_a² = 2 |a|² - 2 D u_a²` (`ss:friction`). -/
theorem lap_second (a : E) {u : E} (hu : ‖u‖ = 1) :
    lap (fun v => ⟪v, a⟫ ^ 2) u = 2 * ‖a‖ ^ 2 - 2 * DD * ⟪u, a⟫ ^ 2 := by
  rw [lap_eq ((cd_inner a).pow 2) hu]
  simp only [second_square]
  have h : ∀ i, 2 * ⟪proj u (stdOrthonormalBasis ℝ E i), a⟫ * ⟪proj u (stdOrthonormalBasis ℝ E i), a⟫ =
      2 * ⟪proj u (stdOrthonormalBasis ℝ E i), a⟫ ^ 2 := fun i => by ring
  simp only [h, ← mul_sum, sum_proj_sq a hu, fderiv_square]
  change _ - _ * ((2 * ⟪u, a⟫) * ⟪a, u⟫) = _
  rw [real_inner_comm a u]; ring

theorem tang_mul (a : E) {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (u : E) :
    tang a (fun v => g v * f v) u = g u * tang a f u + f u * tang a g u := by
  have h : HasFDerivAt (fun v => g v * f v) _ u :=
    ((hg.differentiable one_ne_zero) u).hasFDerivAt.mul ((hf.differentiable one_ne_zero) u).hasFDerivAt
  rw [tang, h.fderiv]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem int2 {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun u : Dir E => f u * g u) (unif E) := int_unif (hf.mul hg)

/-- `V_a^* g = -V_a g + (D-1) u_a g` for the uniform law (`e:adjoints`). -/
theorem adjoint_V (a : E) {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∫ u : Dir E, tang a f u * g u ∂unif E =
      ∫ u : Dir E, f u * (-tang a g u + (DD - 1) * ⟪(u : E), a⟫ * g u) ∂unif E := by
  have h := ibp a (hg.mul hf)
  have hc : ∀ {φ : E → ℝ}, ContDiff ℝ 1 φ → Continuous (tang a φ) := fun hφ =>
    (contDiff_tang (n := 0) a (by simpa using hφ)).continuous
  have cf := hf.continuous
  have cg := hg.continuous
  have dim : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = DD - 1 := by
    have : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
    push_cast [Nat.cast_sub this]; ring
  have e1 : ∫ u : Dir E, tang a (fun v => g v * f v) u ∂unif E =
      ∫ u : Dir E, tang a f u * g u ∂unif E + ∫ u : Dir E, f u * tang a g u ∂unif E := by
    rw [← integral_add (int2 (hc hf) cg) (int2 cf (hc hg))]
    refine integral_congr_ae (.of_forall fun u => ?_)
    beta_reduce
    rw [tang_mul a hf hg]; ring
  have e2 : ∫ u : Dir E, f u * (-tang a g u + (DD - 1) * ⟪(u : E), a⟫ * g u) ∂unif E =
      (DD - 1) * ∫ u : Dir E, ⟪(u : E), a⟫ * (g u * f u) ∂unif E - ∫ u : Dir E, f u * tang a g u ∂unif E := by
    have c3 : Continuous fun u : E => (DD - 1) * (⟪u, a⟫ * (g u * f u)) := by fun_prop
    rw [← integral_const_mul, ← integral_sub (int_unif c3) (int2 cf (hc hg))]
    refine integral_congr_ae (.of_forall fun u => ?_)
    beta_reduce; ring
  have h' : ∫ u : Dir E, tang a (fun v => g v * f v) u ∂unif E =
      (DD - 1) * ∫ u : Dir E, ⟪(u : E), a⟫ * (g u * f u) ∂unif E := by rw [← dim]; exact h
  rw [e2, ← h', e1]; ring

/-- The Dirichlet form of `Δ_S`. -/
theorem lap_dirichlet {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ∫ u : Dir E, g u * lap f u ∂unif E =
      -∑ i, ∫ u : Dir E, tang (stdOrthonormalBasis ℝ E i) f u * tang (stdOrthonormalBasis ℝ E i) g u ∂unif E := by
  have t1 : ∀ a, ContDiff ℝ 1 (tang a f) := fun a => contDiff_tang (n := 1) a (by rw [one_add_one_eq_two]; exact hf)
  have hc : ∀ {φ : E → ℝ} (a : E), ContDiff ℝ 1 φ → Continuous (tang a φ) := fun a hφ =>
    (contDiff_tang (n := 0) a (by simpa using hφ)).continuous
  have cg := hg.continuous
  have cf := hf.continuous
  have h1 : ∀ i, ∫ u : Dir E, g u * tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E i) f) u ∂unif E =
      ∫ u : Dir E, (DD - 1) * (⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * tang (stdOrthonormalBasis ℝ E i) f u) * g u ∂unif E -
        ∫ u : Dir E, tang (stdOrthonormalBasis ℝ E i) f u * tang (stdOrthonormalBasis ℝ E i) g u ∂unif E := fun i => by
    have h := adjoint_V (stdOrthonormalBasis ℝ E i) (t1 (stdOrthonormalBasis ℝ E i)) hg
    have c1 := (t1 (stdOrthonormalBasis ℝ E i)).continuous
    have c2 := hc (stdOrthonormalBasis ℝ E i) hg
    have c3 : Continuous fun u : E => (DD - 1) * (⟪u, stdOrthonormalBasis ℝ E i⟫ *
        tang (stdOrthonormalBasis ℝ E i) f u) * g u := by fun_prop
    rw [← integral_sub (int_unif c3) (int2 c1 c2)]
    rw [show (fun u : Dir E => g u * tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E i) f) u) =
      fun u : Dir E => tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E i) f) u * g u from
      funext fun u => mul_comm _ _, h]
    refine integral_congr_ae (.of_forall fun u => ?_)
    beta_reduce; ring
  have i1 : ∀ i, Integrable (fun u : Dir E => g u * tang (stdOrthonormalBasis ℝ E i)
      (tang (stdOrthonormalBasis ℝ E i) f) u) (unif E) := fun i => int2 cg (hc _ (t1 _))
  have i2 : ∀ i, Integrable (fun u : Dir E => (DD - 1) * (⟪(u : E), stdOrthonormalBasis ℝ E i⟫ *
      tang (stdOrthonormalBasis ℝ E i) f u) * g u) (unif E) := fun i => by
    have c1 := (t1 (stdOrthonormalBasis ℝ E i)).continuous
    have c3 : Continuous fun u : E => (DD - 1) * (⟪u, stdOrthonormalBasis ℝ E i⟫ *
        tang (stdOrthonormalBasis ℝ E i) f u) * g u := by fun_prop
    exact int_unif c3
  simp only [lap, mul_sum]
  rw [integral_finsetSum _ fun i _ => i1 i]
  simp only [h1]
  rw [sum_sub_distrib, ← integral_finsetSum _ fun i _ => i2 i]
  have z : ∀ u : Dir E, ∑ i, (DD - 1) * (⟪(u : E), stdOrthonormalBasis ℝ E i⟫ *
      tang (stdOrthonormalBasis ℝ E i) f u) * g u = 0 := fun u => by
    have h2 : proj (u : E) (u : E) = 0 := by rw [proj, real_inner_self_eq_norm_sq, norm_dir]; simp
    have h := congrArg (fderiv ℝ f (u : E)) (sum_proj_basis (u : E))
    rw [_root_.map_sum, h2, map_zero] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [← sum_mul, ← mul_sum]
    have h3 : ∑ i, ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * tang (stdOrthonormalBasis ℝ E i) f u = 0 := h
    rw [h3]; ring
  simp only [z, integral_zero, zero_sub]

/-- `Δ_S` is self-adjoint for the uniform law (`ss:mechanism`). -/
theorem lap_symm {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∫ u : Dir E, g u * lap f u ∂unif E = ∫ u : Dir E, f u * lap g u ∂unif E := by
  rw [lap_dirichlet hf (hg.of_le one_le_two), lap_dirichlet hg (hf.of_le one_le_two)]
  simp only [mul_comm]

/-- The spherical diffusion preserves the uniform law: `Δ_S f` has mean zero (`ss:mechanism`). -/
theorem lap_mean {f : E → ℝ} (hf : ContDiff ℝ 2 f) : ∫ u : Dir E, lap f u ∂unif E = 0 := by
  have h := lap_symm hf (g := fun _ => 1) contDiff_const
  simpa [lap_const] using h

end laplacian

/-! ### The adjoints of drift and kick with respect to `π dx ⊗ Unif` -/

section adjoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E]

local notation "DD" => (Module.finrank ℝ E : ℝ)

/-- `A^* ρ₀ = -(u·s) π` for the drift `A = u·∇_x` (`e:adjoints`), tested with `f ∈ C¹` of compact support. -/
theorem adjoint_A {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫)
    {f : E × E → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) :
    ∫ z : Phase E, fderiv ℝ f (up z) ((z.2 : E), 0) ∂rho L =
      -∫ z : Phase E, ⟪(z.2 : E), s z.1⟫ * f (up z) ∂rho L := by
  have hs := continuous_score hL gr
  have c0 := hf.continuous
  have k1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have cu : Continuous (up : Phase E → E × E) := continuous_up
  have cL := hL.continuous
  have cw : Continuous fun z : Phase E => exp (-L z.1) := by fun_prop
  have d1 : Continuous fun z : Phase E => fderiv ℝ f (up z) ((z.2 : E), 0) :=
    (k1.comp cu).clm_apply (by fun_prop)
  have ci : Continuous fun z : Phase E => ⟪(z.2 : E), s z.1⟫ := by fun_prop
  have cfu : Continuous fun z : Phase E => f (up z) := c0.comp cu
  have z0 : ∀ z : Phase E, up z ∉ tsupport f → f (up z) = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have z1 : ∀ z : Phase E, up z ∉ tsupport f → fderiv ℝ f (up z) = 0 := fun z hz => fderiv_of_notMem_tsupport ℝ hz
  have hF : ContDiff ℝ 1 fun p : E × E => exp (-L p.1) * f p := (hL.comp contDiff_fst).neg.exp.mul hf
  have cF : HasCompactSupport fun p : E × E => exp (-L p.1) * f p := cf.mul_left
  have h := (integral_transport 0 (L := fun _ : E => (0 : ℝ)) contDiff_const (s := fun _ => 0) (fun x w => by simp)
    hF cF (β := 0) (by simp)).2
  have e : ∀ z : Phase E, exp (-(0 * (0 : ℝ))) * (fderiv ℝ (fun p : E × E => exp (-L p.1) * f p) (up z) ((z.2 : E), 0) +
      0 * fderiv ℝ (fun p : E × E => exp (-L p.1) * f p) (up z) (0, proj (z.2 : E) 0)) =
      exp (-L z.1) * fderiv ℝ f (up z) ((z.2 : E), 0) + exp (-L z.1) * (⟪(z.2 : E), s z.1⟫ * f (up z)) := fun z => by
    have a0 : HasFDerivAt (fun p : E × E => L p.1) ((fderiv ℝ L z.1).comp (ContinuousLinearMap.fst ℝ E E)) (up z) :=
      (((hL.differentiable one_ne_zero) z.1).hasFDerivAt).comp (up z) (hasFDerivAt_fst (p := up z))
    have a2 : HasFDerivAt (fun p : E × E => exp (-L p.1) * f p) _ (up z) :=
      (a0.neg.exp).mul ((hf.differentiable one_ne_zero) (up z)).hasFDerivAt
    have v1 : (fderiv ℝ L z.1) (z.2 : E) = -⟪s z.1, (z.2 : E)⟫ := gr z.1 z.2
    rw [a2.fderiv]
    change exp (-(0 * (0 : ℝ))) * ((exp (-L z.1) * fderiv ℝ f (up z) ((z.2 : E), 0) +
      f (up z) * (exp (-L z.1) * -(fderiv ℝ L z.1 (z.2 : E)))) + 0 * _) = _
    rw [v1, real_inner_comm (s z.1) (z.2 : E)]
    simp; ring
  simp only [e] at h
  have i1 : Integrable (fun z : Phase E => exp (-L z.1) * fderiv ℝ f (up z) ((z.2 : E), 0))
      ((volume : Measure E).prod (unif E)) := integrable_cpt (cw.mul d1) cf fun z hz => by rw [z1 z hz]; simp
  have i2 : Integrable (fun z : Phase E => exp (-L z.1) * (⟪(z.2 : E), s z.1⟫ * f (up z)))
      ((volume : Measure E).prod (unif E)) := integrable_cpt (cw.mul (ci.mul cfu)) cf fun z hz => by rw [z0 z hz]; simp
  rw [integral_add i1 i2] at h
  rw [integral_rho cL.measurable, integral_rho cL.measurable]
  linarith

/-- `B^* ρ₀ = (u·s) π` for the kick `B = c (P_u s)·∇_u` with `c (D - 1) = 1` (`e:adjoints`). -/
theorem adjoint_B {c : ℝ} (hc : c * (DD - 1) = 1) {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {f : E × E → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) :
    ∫ z : Phase E, c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) ∂rho L =
      ∫ z : Phase E, ⟪(z.2 : E), s z.1⟫ * f (up z) ∂rho L := by
  have hs := continuous_score hL gr
  have k1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have cu : Continuous (up : Phase E → E × E) := continuous_up
  have cL := hL.continuous
  have cw : Continuous fun z : Phase E => exp (-L z.1) := by fun_prop
  have cp : Continuous fun z : Phase E => proj (z.2 : E) (s z.1) := by unfold proj; fun_prop
  have d1 : Continuous fun z : Phase E => fderiv ℝ f (up z) ((z.2 : E), 0) :=
    (k1.comp cu).clm_apply (by fun_prop)
  have d2 : Continuous fun z : Phase E => fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) :=
    (k1.comp cu).clm_apply (continuous_const.prodMk cp)
  have z1 : ∀ z : Phase E, up z ∉ tsupport f → fderiv ℝ f (up z) = 0 := fun z hz => fderiv_of_notMem_tsupport ℝ hz
  have dim : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = DD - 1 := by
    have : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
    push_cast [Nat.cast_sub this]; ring
  have h := (integral_transport c hL gr hf cf (β := 1) (by rw [dim, hc])).2
  have a := adjoint_A hL gr hf cf
  rw [integral_rho cL.measurable, integral_rho cL.measurable] at a
  rw [integral_rho cL.measurable, integral_rho cL.measurable]
  have i1 : Integrable (fun z : Phase E => exp (-L z.1) * fderiv ℝ f (up z) ((z.2 : E), 0))
      ((volume : Measure E).prod (unif E)) := integrable_cpt (cw.mul d1) cf fun z hz => by rw [z1 z hz]; simp
  have i2 : Integrable (fun z : Phase E => exp (-L z.1) * (c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1))))
      ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul (continuous_const.mul d2)) cf fun z hz => by rw [z1 z hz]; simp
  have e : ∀ z : Phase E, exp (-(1 * L z.1)) * (fderiv ℝ f (up z) ((z.2 : E), 0) +
      c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1))) = exp (-L z.1) * fderiv ℝ f (up z) ((z.2 : E), 0) +
      exp (-L z.1) * (c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1))) := fun z => by rw [one_mul]; ring
  simp only [e] at h
  rw [integral_add i1 i2] at h
  linarith

/-- `X^*(G ρ₀) = G X^* ρ₀ - ρ₀ X G` for a first-order operator `X = V·∇` whose adjoint on `ρ₀` is `b ρ₀`
(`e:adjoints`): the rule holds as soon as it holds for `G = 1`. -/
theorem adjoint_weight {L : E → ℝ} (hL : ContDiff ℝ 1 L) {V : E × E → E × E} (hV : Continuous V) {b : E × E → ℝ}
    (hb : Continuous b)
    (h1 : ∀ f : E × E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ z : Phase E, fderiv ℝ f (up z) (V (up z)) ∂rho L = ∫ z : Phase E, b (up z) * f (up z) ∂rho L)
    {f G : E × E → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) (hG : ContDiff ℝ 1 G) :
    ∫ z : Phase E, fderiv ℝ f (up z) (V (up z)) * G (up z) ∂rho L =
      ∫ z : Phase E, f (up z) * (G (up z) * b (up z) - fderiv ℝ G (up z) (V (up z))) ∂rho L := by
  have cL := hL.continuous
  have cu : Continuous (up : Phase E → E × E) := continuous_up
  have cw : Continuous fun z : Phase E => exp (-L z.1) := by fun_prop
  have k1 : Continuous fun p => fderiv ℝ f p (V p) := (hf.continuous_fderiv one_ne_zero).clm_apply hV
  have k2 : Continuous fun p => fderiv ℝ G p (V p) := (hG.continuous_fderiv one_ne_zero).clm_apply hV
  have c0 := hf.continuous
  have cG := hG.continuous
  have h := h1 (fun p => f p * G p) (hf.mul hG) cf.mul_right
  have e : ∀ z : Phase E, fderiv ℝ (fun p => f p * G p) (up z) (V (up z)) =
      fderiv ℝ f (up z) (V (up z)) * G (up z) + f (up z) * fderiv ℝ G (up z) (V (up z)) := fun z => by
    have a : HasFDerivAt (fun p => f p * G p) _ (up z) :=
      ((hf.differentiable one_ne_zero) (up z)).hasFDerivAt.mul ((hG.differentiable one_ne_zero) (up z)).hasFDerivAt
    rw [a.fderiv]
    change f (up z) * fderiv ℝ G (up z) (V (up z)) + G (up z) * fderiv ℝ f (up z) (V (up z)) = _
    ring
  simp only [e] at h
  rw [integral_rho cL.measurable, integral_rho cL.measurable] at h
  rw [integral_rho cL.measurable, integral_rho cL.measurable]
  have z0 : ∀ z : Phase E, up z ∉ tsupport f → f (up z) = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have z1 : ∀ z : Phase E, up z ∉ tsupport f → fderiv ℝ f (up z) = 0 := fun z hz => fderiv_of_notMem_tsupport ℝ hz
  have i1 : Integrable (fun z : Phase E => exp (-L z.1) * (fderiv ℝ f (up z) (V (up z)) * G (up z)))
      ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul ((k1.mul cG).comp cu)) cf fun z hz => by rw [z1 z hz]; simp
  have i2 : Integrable (fun z : Phase E => exp (-L z.1) * (f (up z) * fderiv ℝ G (up z) (V (up z))))
      ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul ((c0.mul k2).comp cu)) cf fun z hz => by rw [z0 z hz]; simp
  have i3 : Integrable (fun z : Phase E => exp (-L z.1) * (b (up z) * (f (up z) * G (up z))))
      ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul ((hb.mul (c0.mul cG)).comp cu)) cf fun z hz => by rw [z0 z hz]; simp
  have e2 : ∀ z : Phase E, exp (-L z.1) * (fderiv ℝ f (up z) (V (up z)) * G (up z) +
      f (up z) * fderiv ℝ G (up z) (V (up z))) = exp (-L z.1) * (fderiv ℝ f (up z) (V (up z)) * G (up z)) +
      exp (-L z.1) * (f (up z) * fderiv ℝ G (up z) (V (up z))) := fun z => by ring
  have e3 : ∀ z : Phase E, exp (-L z.1) * (f (up z) * (G (up z) * b (up z) - fderiv ℝ G (up z) (V (up z)))) =
      exp (-L z.1) * (b (up z) * (f (up z) * G (up z))) -
      exp (-L z.1) * (f (up z) * fderiv ℝ G (up z) (V (up z))) := fun z => by ring
  simp only [e2] at h
  simp only [e3]
  rw [integral_add i1 i2] at h
  rw [integral_sub i3 i2]
  linarith

end adjoints

/-! ### One noisy step per unit orbital time -/

section step
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E]

local notation "DD" => (Module.finrank ℝ E : ℝ)

omit [Nontrivial E] in
/-- The generator limit at a point needs no compact support. -/
theorem local_limit {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2)
    (hκ : IsShear lam κ) {s : E → E} {K : E → E →L[ℝ] E} (hs : Continuous s) (hK : Continuous K) (c τ : ℝ)
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (z : Phase E) :
    Tendsto (fun h : ℝ => (avg κ s K c τ h f z - f (up z)) / h) (𝓝[>] 0) (𝓝 (gen lam c τ s K f (up z))) := by
  let χ : ContDiffBump ((z.1, 0) : E × E) := ⟨2, 3, by norm_num, by norm_num⟩
  have hg : ContDiff ℝ 3 fun p => χ p * f p := χ.contDiff.mul hf
  have cg : HasCompactSupport fun p => χ p * f p := χ.hasCompactSupport.mul_right
  have key := (generator_limit mκ hκ hs hK c τ hg cg).tendsto_at z
  have d0 : dist (up z) ((z.1, 0) : E × E) < 2 := by
    rw [dist_eq_norm]
    change ‖((z.1 - z.1, (z.2 : E) - 0) : E × E)‖ < 2
    rw [sub_self, sub_zero, Prod.norm_mk, norm_zero, norm_dir]; norm_num
  have ev : (fun p => χ p * f p) =ᶠ[𝓝 (up z)] f := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (Metric.mem_ball.mpr d0)] with p hp
    rw [hp]; simp
  have e1 : gen lam c τ s K (fun p => χ p * f p) (up z) = gen lam c τ s K f (up z) := by
    simp only [gen, genF, ev.fderiv_eq, ev.fderiv.fderiv_eq]
  rw [e1] at key
  refine key.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
  have e2 : (fun p => χ p * f p) (up z) = f (up z) := ev.self_of_nhds
  have e3 : avg κ s K c τ h (fun p => χ p * f p) z = avg κ s K c τ h f z := by
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    have m := (stepF_move κ (s (z.1 + (h / 2) • (z.2 : E))) (K (z.1 + (h / 2) • (z.2 : E))) c τ hh.1.le z ζ).1
    have d1 : up (step κ s K c τ h z ζ) ∈ Metric.closedBall ((z.1, 0) : E × E) χ.rIn := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖(((step κ s K c τ h z ζ).1 - z.1, ((step κ s K c τ h z ζ).2 : E) - 0) : E × E)‖ ≤ 2
      rw [sub_zero, Prod.norm_mk, norm_dir]
      refine max_le (le_trans m ?_) (by norm_num)
      linarith [hh.2]
    beta_reduce
    rw [χ.one_of_mem_closedBall d1, one_mul]
  beta_reduce at e2
  rw [e2, e3]

/-- One noisy DKD step of the sampler at per-coordinate step `η`: arc `h = √D η`, bending constant
`c = 1/(D-1)`, score `s + σ ζ`. -/
noncomputable def nstep (s : E → E) (σ η : ℝ) (z : Phase E) (ζ : E) : Phase E :=
  run (fun ζ y => (DD - 1)⁻¹ • (s y + σ • ζ)) ((DKD (√DD * η)).map fun m => (m, ζ)) z

/-- Mean change of a smooth observable in one noisy step per unit orbital time, at fixed friction
`γ = σ² η / 2` and fixed dimension: transport along the flow plus `γ D / (D-1)²` times the spherical Laplacian. -/
theorem step_rate (hD : 2 ≤ Module.finrank ℝ E) {s : E → E} (hs : Continuous s) {γ : ℝ} (hγ : 0 ≤ γ)
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (z : Phase E) :
    Tendsto (fun η : ℝ => (∫ ζ, f (up (nstep s √(2 * γ / η) η z ζ)) ∂stdGaussian E - f (up z)) / η) (𝓝[>] 0)
      (𝓝 (√DD * (fderiv ℝ f (up z) ((z.2 : E), 0) + (DD - 1)⁻¹ * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1))) +
        DD / (DD - 1) ^ 2 * γ * lap (fun v => f (z.1, v)) (z.2 : E))) := by
  have D2 : (2 : ℝ) ≤ DD := by exact_mod_cast hD
  have D0 : 0 < √DD := Real.sqrt_pos.mpr (by linarith)
  have sq : √DD * √DD = DD := Real.mul_self_sqrt (by linarith)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = √(2 * γ * √DD) := ⟨_, rfl⟩
  have τ2 : τ ^ 2 = 2 * γ * √DD := by rw [hτ, Real.sq_sqrt (by positivity)]
  have h := local_limit (lam := 1 / 2) (κ := KK) measurable_KK shear_KK hs
    (continuous_const (y := (ContinuousLinearMap.id ℝ E))) (DD - 1)⁻¹ τ hf z
  have cid : cov (ContinuousLinearMap.id ℝ E) = (1 : ℝ) • ContinuousLinearMap.id ℝ E := by
    have := cov_smul_id (E := E) 1
    simpa using this
  rw [iso_gen (1 / 2) (DD - 1)⁻¹ τ s cid (hf.of_le (by norm_num))] at h
  have hl : Tendsto (fun η : ℝ => √DD * η) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun η : ℝ => √DD * η) (𝓝 0) (𝓝 (√DD * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact mul_pos D0 hη
  have h2 := (h.comp hl).const_mul √DD
  have e : √DD * (fderiv ℝ f (up z) ((z.2 : E), 0) + (DD - 1)⁻¹ * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) +
      ((DD - 1)⁻¹ * τ) ^ 2 / 2 * 1 * lap (fun v => f (z.1, v)) (z.2 : E)) =
      √DD * (fderiv ℝ f (up z) ((z.2 : E), 0) + (DD - 1)⁻¹ * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1))) +
        DD / (DD - 1) ^ 2 * γ * lap (fun v => f (z.1, v)) (z.2 : E) := by
    have : √DD * (((DD - 1)⁻¹ * τ) ^ 2 / 2) = DD / (DD - 1) ^ 2 * γ := by
      have d1 : DD - 1 ≠ 0 := by linarith
      have e5 : √DD * (((DD - 1)⁻¹ * τ) ^ 2 / 2) = (√DD * √DD) * ((DD - 1)⁻¹) ^ 2 * γ := by rw [mul_pow, τ2]; ring
      rw [e5, sq]; field_simp
    rw [← this]; ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have η0 : (0 : ℝ) < η := hη
  have hσ : τ / √(√DD * η) = √(2 * γ / η) := by
    rw [hτ, ← Real.sqrt_div (by positivity)]
    congr 1; field_simp
  have e4 : avg KK s (fun _ => ContinuousLinearMap.id ℝ E) (DD - 1)⁻¹ τ (√DD * η) f z =
      ∫ ζ, f (up (nstep s √(2 * γ / η) η z ζ)) ∂stdGaussian E := by
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    beta_reduce
    rw [step_eq_run, hσ]; rfl
  simp only [Function.comp_apply]
  rw [e4]; field_simp

/-- Emergent friction (`ss:noise`, `ss:friction`): in one noisy step the mean velocity `v = √D u` changes per unit
orbital time by the deterministic turn and by `-D/(D-1) γ v`, at every phase point and for every continuous score. -/
theorem velocity_rate (hD : 2 ≤ Module.finrank ℝ E) {s : E → E} (hs : Continuous s) {γ : ℝ} (hγ : 0 ≤ γ) (z : Phase E)
    (a : E) :
    Tendsto (fun η : ℝ => (∫ ζ, √DD * ⟪((nstep s √(2 * γ / η) η z ζ).2 : E), a⟫ ∂stdGaussian E -
        √DD * ⟪(z.2 : E), a⟫) / η) (𝓝[>] 0)
      (𝓝 (DD / (DD - 1) * ⟪proj (z.2 : E) (s z.1), a⟫ - DD / (DD - 1) * γ * (√DD * ⟪(z.2 : E), a⟫))) := by
  have D2 : (2 : ℝ) ≤ DD := by exact_mod_cast hD
  have d1 : DD - 1 ≠ 0 := by linarith
  have sq : √DD * √DD = DD := Real.mul_self_sqrt (by linarith)
  have hf : ContDiff ℝ 3 fun p : E × E => √DD * ⟪p.2, a⟫ := contDiff_const.mul ((cd_inner a).comp contDiff_snd)
  have h := step_rate hD hs hγ hf z
  have d : HasFDerivAt (fun p : E × E => √DD * ⟪p.2, a⟫)
      (√DD • (innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)) (up z) :=
    ((hasFDerivAt_inner a (z.2 : E)).comp (up z) (hasFDerivAt_snd (p := up z))).const_mul √DD
  have l : lap (fun v : E => √DD * ⟪v, a⟫) (z.2 : E) = √DD * -((DD - 1) * ⟪(z.2 : E), a⟫) := by
    have e : (fun v : E => √DD * ⟪v, a⟫) = fun v => ⟪v, √DD • a⟫ := by funext v; rw [real_inner_smul_right]
    rw [e, lap_first _ (norm_dir z.2), real_inner_smul_right]; ring
  rw [d.fderiv, l] at h
  have e : √DD * ((√DD • (innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)) ((z.2 : E), (0 : E)) + (DD - 1)⁻¹ *
      (√DD • (innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)) ((0 : E), proj (z.2 : E) (s z.1))) +
      DD / (DD - 1) ^ 2 * γ * (√DD * -((DD - 1) * ⟪(z.2 : E), a⟫)) =
      DD / (DD - 1) * ⟪proj (z.2 : E) (s z.1), a⟫ - DD / (DD - 1) * γ * (√DD * ⟪(z.2 : E), a⟫) := by
    change √DD * (√DD * ⟪a, (0 : E)⟫ + (DD - 1)⁻¹ * (√DD * ⟪a, proj (z.2 : E) (s z.1)⟫)) + _ = _
    rw [inner_zero_right, real_inner_comm (proj (z.2 : E) (s z.1)) a]
    have e5 : √DD * (√DD * 0 + (DD - 1)⁻¹ * (√DD * ⟪proj (z.2 : E) (s z.1), a⟫)) =
      (√DD * √DD) * (DD - 1)⁻¹ * ⟪proj (z.2 : E) (s z.1), a⟫ := by ring
    rw [e5, sq]; field_simp; ring
  rw [e] at h
  exact h

/-- Forcing of the squared velocity (`ss:friction`, `pf:friction`): for a unit vector `a` and `v_a = √D u·a`, the mean
of `v_a²` changes per unit orbital time by the deterministic turn, by twice the damping rate `D/(D-1) γ` times
`-v_a²`, and by the forcing `2 γ D/(D-1)² (D - v_a²)`. -/
theorem square_rate (hD : 2 ≤ Module.finrank ℝ E) {s : E → E} (hs : Continuous s) {γ : ℝ} (hγ : 0 ≤ γ) (z : Phase E)
    {a : E} (ha : ‖a‖ = 1) :
    Tendsto (fun η : ℝ => (∫ ζ, DD * ⟪((nstep s √(2 * γ / η) η z ζ).2 : E), a⟫ ^ 2 ∂stdGaussian E -
        DD * ⟪(z.2 : E), a⟫ ^ 2) / η) (𝓝[>] 0)
      (𝓝 (2 * √DD * (DD / (DD - 1)) * ⟪(z.2 : E), a⟫ * ⟪proj (z.2 : E) (s z.1), a⟫ -
        2 * (DD / (DD - 1) * γ) * (DD * ⟪(z.2 : E), a⟫ ^ 2) +
        2 * γ * (DD / (DD - 1) ^ 2) * (DD - DD * ⟪(z.2 : E), a⟫ ^ 2))) := by
  have D2 : (2 : ℝ) ≤ DD := by exact_mod_cast hD
  have d1 : DD - 1 ≠ 0 := by linarith
  have hf : ContDiff ℝ 3 fun p : E × E => DD * ⟪p.2, a⟫ ^ 2 :=
    contDiff_const.mul (((cd_inner a).comp contDiff_snd).pow 2)
  have h := step_rate hD hs hγ hf z
  have d : HasFDerivAt (fun p : E × E => DD * ⟪p.2, a⟫ ^ 2) (DD • ((2 * ⟪(z.2 : E), a⟫) • (innerSL ℝ a)).comp
      (ContinuousLinearMap.snd ℝ E E)) (up z) := by
    have h1 : HasFDerivAt (fun v : E => ⟪v, a⟫ ^ 2) ((2 * ⟪(z.2 : E), a⟫) • innerSL ℝ a) (z.2 : E) := by
      have := (hasFDerivAt_inner a (z.2 : E)).pow 2
      simpa using this
    exact (h1.comp (up z) (hasFDerivAt_snd (p := up z))).const_mul DD
  have l : lap (fun v : E => DD * ⟪v, a⟫ ^ 2) (z.2 : E) = DD * (2 - 2 * DD * ⟪(z.2 : E), a⟫ ^ 2) := by
    have sq : √DD * √DD = DD := Real.mul_self_sqrt (by linarith)
    have e : (fun v : E => DD * ⟪v, a⟫ ^ 2) = fun v => ⟪v, √DD • a⟫ ^ 2 := by
      funext v; rw [real_inner_smul_right, mul_pow, Real.sq_sqrt (by linarith)]
    rw [e, lap_second _ (norm_dir z.2), real_inner_smul_right, norm_smul, ha, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_one, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [d.fderiv, l] at h
  have e : √DD * ((DD • ((2 * ⟪(z.2 : E), a⟫) • (innerSL ℝ a)).comp (ContinuousLinearMap.snd ℝ E E))
      ((z.2 : E), (0 : E)) + (DD - 1)⁻¹ * (DD • ((2 * ⟪(z.2 : E), a⟫) • (innerSL ℝ a)).comp
      (ContinuousLinearMap.snd ℝ E E)) ((0 : E), proj (z.2 : E) (s z.1))) +
      DD / (DD - 1) ^ 2 * γ * (DD * (2 - 2 * DD * ⟪(z.2 : E), a⟫ ^ 2)) =
      2 * √DD * (DD / (DD - 1)) * ⟪(z.2 : E), a⟫ * ⟪proj (z.2 : E) (s z.1), a⟫ -
        2 * (DD / (DD - 1) * γ) * (DD * ⟪(z.2 : E), a⟫ ^ 2) +
        2 * γ * (DD / (DD - 1) ^ 2) * (DD - DD * ⟪(z.2 : E), a⟫ ^ 2) := by
    change √DD * (DD * ((2 * ⟪(z.2 : E), a⟫) * ⟪a, (0 : E)⟫) + (DD - 1)⁻¹ *
      (DD * ((2 * ⟪(z.2 : E), a⟫) * ⟪a, proj (z.2 : E) (s z.1)⟫))) + _ = _
    rw [inner_zero_right, real_inner_comm a (proj (z.2 : E) (s z.1))]
    field_simp; ring
  rw [e] at h
  exact h

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- The forcing of `square_rate`, averaged over the `D` coordinates, is twice the damping rate of `velocity_rate`
(`ss:friction`, `pf:friction`): `2 D/(D-1) γ` per unit orbital time. -/
theorem mean_forcing (hD : 2 ≤ Module.finrank ℝ E) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (u : Dir E)
    (γ : ℝ) : (∑ i, 2 * γ * (DD / (DD - 1) ^ 2) * (DD - DD * ⟪(u : E), b i⟫ ^ 2)) / DD = 2 * (DD / (DD - 1) * γ) := by
  have D2 : (2 : ℝ) ≤ DD := by exact_mod_cast hD
  have d1 : DD - 1 ≠ 0 := by linarith
  have h := b.sum_sq_norm_inner_right (u : E)
  have e : ∑ i, ⟪(u : E), b i⟫ ^ 2 = 1 := by
    rw [norm_dir, one_pow] at h
    rw [← h]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hc : (Fintype.card ι : ℝ) = DD := by rw [Module.finrank_eq_card_basis b.toBasis]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, e, sum_const, card_univ, nsmul_eq_mul, hc]
  field_simp

omit [Nontrivial E] in
/-- Energy of the tangent perturbation before the normalization (`ss:noise`): the kick adds `√D c h σ P_u ζ` to
`v = √D u`, which raises `E |v|² / D` from `1` to `1 + (c h σ)² (D - 1)`. With `h = √D h_⊥` and `c = 1/(D-1)` the
increment is `D/(D-1) σ² h_⊥²`. -/
theorem tangent_energy (hD : 2 ≤ Module.finrank ℝ E) (u : Dir E) (σ η : ℝ) :
    (∫ ζ, ‖√DD • (u : E) + (√DD * ((DD - 1)⁻¹ * (√DD * η) * σ)) • proj (u : E) ζ‖ ^ 2 ∂stdGaussian E) / DD =
      1 + DD / (DD - 1) * (σ ^ 2 * η ^ 2) := by
  have D2 : (2 : ℝ) ≤ DD := by exact_mod_cast hD
  have d1 : DD - 1 ≠ 0 := by linarith
  have sq : √DD ^ 2 = DD := Real.sq_sqrt (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = √DD * ((DD - 1)⁻¹ * (√DD * η) * σ) := ⟨_, rfl⟩
  have r2 : r ^ 2 = DD ^ 2 * ((DD - 1)⁻¹) ^ 2 * (σ ^ 2 * η ^ 2) := by
    have : r = √DD ^ 2 * ((DD - 1)⁻¹ * η * σ) := by rw [hr]; ring
    rw [this, sq]; ring
  have e : ∀ ζ : E, ‖√DD • (u : E) + r • proj (u : E) ζ‖ ^ 2 =
      DD + r ^ 2 * (‖ζ‖ ^ 2 - ⟪(u : E), ζ⟫ * ⟪(u : E), ζ⟫) := fun ζ => by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      inner_proj (norm_dir u), mul_pow, mul_pow, norm_proj_sq (norm_dir u), norm_dir,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), sq, Real.norm_eq_abs, sq_abs]
    ring
  have m := ((AvgMean.m_norm (E := E)).sub (AvgMean.m_pair (u : E) (u : E))).mul (r ^ 2)
  have pr : IsProbabilityMeasure (stdGaussian E) := inferInstance
  rw [← hr]
  simp only [e]
  rw [integral_add (integrable_const _) m.int, m.eq, integral_const, r2, real_inner_self_eq_norm_sq, norm_dir]
  simp only [probReal_univ, one_smul]
  field_simp

end step

end RTS.TextNoiseSphere
