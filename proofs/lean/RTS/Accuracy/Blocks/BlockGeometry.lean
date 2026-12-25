import RTS.Accuracy.ErrorOfAverages.AverageConstants
import RTS.Accuracy.BiasSize.PoissonUniqueGaussian
import RTS.Collapse.LowRankNoise.RankKCollapse

/-!
# A block of a product target (paper: `cor:blocks`)

The block is a subspace `K` of the space `E`, `P` is the orthogonal projection on `K` and `Q` the one on the complement. The target is
`exp (-(U₁ (P x) + U₂ (Q x)))`. This file contains the tools.
* `SC_lift`, `test_lift`: `φ (P x, P v)` is a test function on `E × E` for every test function `φ` on `K × K`.
* `gen_lift`, `gv_lift`: the generator and the velocity gradient of such a function are those of the block.
* `law_block`: the image of the target under `P` is the target `exp (-U₁)` of the block. `law_joint` adds the velocity.
* `Pot`: the hypotheses on a factor that has no bound for its Hessian. `Pot.join`: the product of two factors satisfies them.

The other modules: `BlkField` (the field restricted to the block), `BlkAlgo` (the theorem for Algorithm 2), `BlkAvg` (averages) and `BlkEx`
(an example).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkGeom

open DerivNorm StepExpansion ExplGrad AnisoCollapse HypoSize MinibatchInstances
open ChainBounds (Force)
open ChainGenerator (gen lapV gauss_second)

section lift
variable {Z Z' G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Composition with a linear contraction does not increase the derivatives. -/
theorem it_lift (L : Z →L[ℝ] Z') (hL : ‖L‖ ≤ 1) {φ : Z' → G} (h : ContDiff ℝ ∞ φ) (i : ℕ) (z : Z) :
    ‖iteratedFDeriv ℝ i (fun z => φ (L z)) z‖ ≤ ‖iteratedFDeriv ℝ i φ (L z)‖ := by
  have e : iteratedFDeriv ℝ i (fun z => φ (L z)) z = (iteratedFDeriv ℝ i φ (L z)).compContinuousLinearMap fun _ => L :=
    ContinuousLinearMap.iteratedFDeriv_comp_right L h z (by exact_mod_cast le_top)
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

theorem fd_lift (L : Z →L[ℝ] Z') {φ : Z' → G} (h : ContDiff ℝ ∞ φ) (z w : Z) :
    fderiv ℝ (fun z => φ (L z)) z w = fderiv ℝ φ (L z) (L w) := by
  have d : HasFDerivAt (fun z => φ (L z)) ((fderiv ℝ φ (L z)).comp L) z :=
    ((h.differentiable (by simp)) (L z)).hasFDerivAt.comp z L.hasFDerivAt
  rw [d.fderiv]; rfl

theorem app_fd {φ : Z → G} (h : ContDiff ℝ ∞ φ) (z a b : Z) :
    fderiv ℝ (fderiv ℝ φ) z a b = fderiv ℝ (fun y => fderiv ℝ φ y b) z a := by
  have d : DifferentiableAt ℝ (fderiv ℝ φ) z := ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
  rw [fderiv_clm_apply d (differentiableAt_const b)]; simp

theorem fd2_lift (L : Z →L[ℝ] Z') {φ : Z' → G} (h : ContDiff ℝ ∞ φ) (z a b : Z) :
    fderiv ℝ (fderiv ℝ fun z => φ (L z)) z a b = fderiv ℝ (fderiv ℝ φ) (L z) (L a) (L b) := by
  have c : ContDiff ℝ ∞ fun y => fderiv ℝ φ y (L b) := (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [app_fd (φ := fun z => φ (L z)) (h.comp L.contDiff), app_fd h, ← fd_lift L c]
  congr 2; funext y; exact fd_lift L h y b

end lift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Submodule ℝ E}

section block

variable (K) in
/-- The projections of the position and of the velocity on the block. -/
noncomputable def PP : E × E →L[ℝ] K × K := K.orthogonalProjectionOnto.prodMap K.orthogonalProjectionOnto

theorem PP_apply (z : E × E) : PP K z = (K.orthogonalProjectionOnto z.1, K.orthogonalProjectionOnto z.2) := rfl

theorem PP_le (z : E × E) : ‖PP K z‖ ≤ ‖z‖ := by
  rw [PP_apply, Prod.norm_def, Prod.norm_def]
  exact max_le_max (K.norm_orthogonalProjectionOnto_apply_le z.1) (K.norm_orthogonalProjectionOnto_apply_le z.2)

theorem PP_norm : ‖PP K‖ ≤ 1 := (PP K).opNorm_le_bound zero_le_one fun z => by rw [one_mul]; exact PP_le z

/-- A slow function of the block is a slow function on the whole space. -/
theorem SC_lift {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : K × K → G} (h : SC (fun z : K × K => ‖z‖ ^ 2) φ) :
    SC (fun z : E × E => ‖z‖ ^ 2) fun z => φ (PP K z) :=
  ⟨h.1.comp (PP K).contDiff, fun k θ θ0 => by
    obtain ⟨A, A0, hA⟩ := h.2 k θ θ0
    refine ⟨A, A0, fun z => ?_⟩
    rw [abs_of_nonneg (dn_nonneg _ _ _)]
    refine (sum_le_sum fun i _ => it_lift (PP K) PP_norm h.1 i z).trans (((le_abs_self _).trans (hA _)).trans ?_)
    have : ‖PP K z‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (PP_le z) 2
    gcongr⟩

/-- **A test function of the block is a test function on the whole space.** -/
theorem test_lift {φ : K × K → ℝ} (h : Test (fun z : K × K => ‖z‖ ^ 2) {0} φ) :
    Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z => φ (PP K z) :=
  ⟨SC_lift h.1, fun g hg z => by rw [Set.mem_singleton_iff.mp hg, Prod.mk_zero_zero, add_zero]⟩

/-- **The velocity gradient** of a function of the block lies in the block. -/
theorem gv_lift {φ : K × K → ℝ} (h : ContDiff ℝ ∞ φ) (z : E × E) :
    gv (fun z => φ (PP K z)) z = ((gv φ (PP K z) : K) : E) := by
  refine ext_inner_right ℝ fun u => ?_
  rw [gv_inner, fd_lift _ h, PP_apply (0, u)]
  change fderiv ℝ φ (PP K z) (K.orthogonalProjectionOnto 0, K.orthogonalProjectionOnto u) = _
  rw [map_zero, ← gv_inner, K.inner_orthogonalProjectionOnto_eq_of_mem_left]

end block

section laws
variable [MeasurableSpace E] [BorelSpace E]

/-- **The generator** of a function of the block is the generator of the block. -/
theorem gen_lift {s : E → E} {s₁ : K → K} (hs : ∀ x, K.orthogonalProjectionOnto (s x) = s₁ (K.orthogonalProjectionOnto x)) (γ : ℝ)
    {φ : K × K → ℝ} (h : ContDiff ℝ ∞ φ) (z : E × E) : gen s γ (fun z => φ (PP K z)) z = gen s₁ γ φ (PP K z) := by
  have a : PP K (z.2, s z.1 - γ • z.2) = ((PP K z).2, s₁ (PP K z).1 - γ • (PP K z).2) := by
    simp only [PP_apply, map_sub, map_smul, hs]
  have B : ∀ φ' : K × K → ℝ, ∀ z' : K × K, lapV φ' z' = ∫ u, fderiv ℝ (fderiv ℝ φ') z' (0, u) (0, u) ∂stdGaussian K := fun φ' z' =>
    ((gauss_second ((((fderiv ℝ (fderiv ℝ φ') z').comp (ContinuousLinearMap.inr ℝ K K)).flip.comp
      (ContinuousLinearMap.inr ℝ K K)).flip)).2).symm
  have B' : lapV (fun z => φ (PP K z)) z =
      ∫ v, fderiv ℝ (fderiv ℝ fun z => φ (PP K z)) z (0, v) (0, v) ∂stdGaussian E :=
    ((gauss_second ((((fderiv ℝ (fderiv ℝ fun z => φ (PP K z)) z).comp (ContinuousLinearMap.inr ℝ E E)).flip.comp
      (ContinuousLinearMap.inr ℝ E E)).flip)).2).symm
  have c : Continuous fun u : K => fderiv ℝ (fderiv ℝ φ) (PP K z) (0, u) (0, u) := by fun_prop
  rw [gen, gen, fd_lift _ h, a, B', B, ← gauss_proj (V := K),
    integral_map K.orthogonalProjectionOnto.continuous.aemeasurable c.aestronglyMeasurable]
  congr 2
  refine integral_congr_ae (.of_forall fun v => ?_)
  change fderiv ℝ (fderiv ℝ fun z => φ (PP K z)) z (0, v) (0, v) = _
  rw [fd2_lift _ h, PP_apply (0, v)]
  simp only [map_zero]

/-- The two projections preserve the volume. -/
theorem vol_split : MeasurePreserving (fun x : E => (K.orthogonalProjectionOnto x, Kᗮ.orthogonalProjectionOnto x)) volume
    ((volume : Measure K).prod (volume : Measure Kᗮ)) := by
  have h := (WithLp.volume_preserving_ofLp K Kᗮ).comp K.orthogonalDecomposition.measurePreserving
  refine cast (congrArg (fun f => MeasurePreserving f volume _) (funext fun x => ?_)) h
  simp

/-- **The block of a product target** has the target of the block as its law. -/
theorem law_block {U₁ : K → ℝ} {U₂ : Kᗮ → ℝ} (m1 : Measurable U₁) (m2 : Measurable U₂) (i2 : Integrable fun y => exp (-U₂ y)) :
    (volume.tilted fun x : E => -(U₁ (K.orthogonalProjectionOnto x) + U₂ (Kᗮ.orthogonalProjectionOnto x))).map
      K.orthogonalProjectionOnto = volume.tilted fun y => -U₁ y := by
  have mp := vol_split (K := K)
  have mP : Measurable (K.orthogonalProjectionOnto : E → K) := K.orthogonalProjectionOnto.continuous.measurable
  have Z : ∫ x : E, exp (-(U₁ (K.orthogonalProjectionOnto x) + U₂ (Kᗮ.orthogonalProjectionOnto x))) =
      (∫ y, exp (-U₁ y)) * ∫ y, exp (-U₂ y) := by
    have mF : Measurable fun p : K × Kᗮ => exp (-U₁ p.1) * exp (-U₂ p.2) := by fun_prop
    rw [← integral_prod_mul, ← mp.map_eq, integral_map mp.measurable.aemeasurable mF.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [← exp_add]; congr 1; ring
  have p2 : IsProbabilityMeasure (volume.tilted fun y => -U₂ y) := isProbabilityMeasure_tilted i2
  have one : ∫⁻ y, ENNReal.ofReal (exp (-U₂ y) / ∫ y, exp (-U₂ y)) = 1 := by
    have := lintegral_tilted (μ := volume) (fun y => -U₂ y) fun _ => 1
    rw [lintegral_one, measure_univ] at this
    simpa using this.symm
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have mG : Measurable fun p : K × Kᗮ => ENNReal.ofReal (exp (-U₁ p.1) / ∫ y, exp (-U₁ y)) * g p.1 *
      ENNReal.ofReal (exp (-U₂ p.2) / ∫ y, exp (-U₂ y)) := by fun_prop
  rw [lintegral_map hg mP, lintegral_tilted, lintegral_tilted, Z]
  have e : ∀ x : E, ENNReal.ofReal (exp (-(U₁ (K.orthogonalProjectionOnto x) + U₂ (Kᗮ.orthogonalProjectionOnto x))) /
      ((∫ y, exp (-U₁ y)) * ∫ y, exp (-U₂ y))) * g (K.orthogonalProjectionOnto x) =
      (fun p : K × Kᗮ => ENNReal.ofReal (exp (-U₁ p.1) / ∫ y, exp (-U₁ y)) * g p.1 *
        ENNReal.ofReal (exp (-U₂ p.2) / ∫ y, exp (-U₂ y))) (K.orthogonalProjectionOnto x, Kᗮ.orthogonalProjectionOnto x) := fun x => by
    have a0 : 0 ≤ ∫ y, exp (-U₁ y) := integral_nonneg fun _ => (exp_pos _).le
    beta_reduce
    rw [mul_right_comm, ← ENNReal.ofReal_mul (div_nonneg (exp_pos _).le a0), div_mul_div_comm, ← exp_add]
    congr 4; ring
  simp only [e]
  rw [mp.lintegral_comp mG]
  have := lintegral_prod_mul (μ := (volume : Measure K)) (ν := (volume : Measure Kᗮ))
    (f := fun y => ENNReal.ofReal (exp (-U₁ y) / ∫ y, exp (-U₁ y)) * g y)
    (g := fun y => ENNReal.ofReal (exp (-U₂ y) / ∫ y, exp (-U₂ y))) (by fun_prop) (by fun_prop)
  rw [this, one, mul_one]

/-- The law of the projections of the position and of the velocity. -/
theorem law_joint {pr : Measure E} [SFinite pr] {pr₁ : Measure K} (h : pr.map K.orthogonalProjectionOnto = pr₁) :
    (pr.prod (stdGaussian E)).map (PP K) = pr₁.prod (stdGaussian K) := by
  have mP : Measurable (K.orthogonalProjectionOnto : E → K) := K.orthogonalProjectionOnto.continuous.measurable
  rw [← h, ← gauss_proj (V := K), Measure.map_prod_map _ _ mP mP]
  rfl

end laws

section pot

/-- **The hypotheses on a factor without a bound for its Hessian**: a smooth potential `U` with the score `s = -∇U`, bounded
derivatives of `s` of order one and higher, and an inward drift. -/
structure Pot (U : E → ℝ) (s : E → E) : Prop where
  smooth : ContDiff ℝ ∞ U
  grad : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫
  force : ∃ S, Force s S
  inward : ∃ α ζ : ℝ, 0 < α ∧ ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ

variable (K) in
/-- The potential of the product target. -/
noncomputable def join (U₁ : K → ℝ) (U₂ : Kᗮ → ℝ) (x : E) : ℝ :=
  U₁ (K.orthogonalProjectionOnto x) + U₂ (Kᗮ.orthogonalProjectionOnto x)

theorem split_norm (x : E) : ‖x‖ ^ 2 = ‖K.orthogonalProjectionOnto x‖ ^ 2 + ‖Kᗮ.orthogonalProjectionOnto x‖ ^ 2 :=
  K.norm_sq_eq_add_norm_sq_projection x

theorem score_proj (s₁ : K → K) (s₂ : Kᗮ → Kᗮ) (x : E) :
    K.orthogonalProjectionOnto (score K s₁ s₂ x) = s₁ (K.orthogonalProjectionOnto x) := by
  rw [score, add_comm]; exact proj_data _ _

/-- **The product of two factors** satisfies the hypotheses. -/
theorem Pot.join {U₁ : K → ℝ} {s₁ : K → K} {U₂ : Kᗮ → ℝ} {s₂ : Kᗮ → Kᗮ} (h1 : Pot U₁ s₁) (h2 : Pot U₂ s₂) :
    Pot (join K U₁ U₂) (score K s₁ s₂) := by
  obtain ⟨S₁, f1⟩ := h1.force
  obtain ⟨S₂, f2⟩ := h2.force
  obtain ⟨α₁, ζ₁, a1, i1⟩ := h1.inward
  obtain ⟨α₂, ζ₂, a2, i2⟩ := h2.inward
  have c1 : ContDiff ℝ ∞ fun x : E => s₁ (K.orthogonalProjectionOnto x) := f1.smooth.comp K.orthogonalProjectionOnto.contDiff
  have c2 : ContDiff ℝ ∞ fun x : E => s₂ (Kᗮ.orthogonalProjectionOnto x) := f2.smooth.comp Kᗮ.orthogonalProjectionOnto.contDiff
  have d1 : ContDiff ℝ ∞ fun x : E => (s₁ (K.orthogonalProjectionOnto x) : E) := K.subtypeL.contDiff.comp c1
  have d2 : ContDiff ℝ ∞ fun x : E => (s₂ (Kᗮ.orthogonalProjectionOnto x) : E) := Kᗮ.subtypeL.contDiff.comp c2
  refine ⟨(h1.smooth.comp K.orthogonalProjectionOnto.contDiff).add (h2.smooth.comp Kᗮ.orthogonalProjectionOnto.contDiff),
    fun x w => score_grad K (h1.smooth.of_le (by simp)) (h2.smooth.of_le (by simp)) h1.grad h2.grad x w,
    ⟨fun i => S₁ i + S₂ i, d1.add d2, fun i hi x => ?_⟩, ⟨min α₁ α₂, ζ₁ + ζ₂, lt_min a1 a2, fun x => ?_⟩⟩
  · have e : iteratedFDeriv ℝ i (score K s₁ s₂) x = iteratedFDeriv ℝ i (fun x : E => (s₁ (K.orthogonalProjectionOnto x) : E)) x +
        iteratedFDeriv ℝ i (fun x : E => (s₂ (Kᗮ.orthogonalProjectionOnto x) : E)) x :=
      iteratedFDeriv_add_apply (d1.contDiffAt.of_le (by exact_mod_cast le_top)) (d2.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [show (fun x : E => (s₁ (K.orthogonalProjectionOnto x) : E)) = K.subtypeₗᵢ ∘ fun x => s₁ (K.orthogonalProjectionOnto x) from rfl,
        K.subtypeₗᵢ.norm_iteratedFDeriv_comp_left c1.contDiffAt (by exact_mod_cast le_top)]
      exact (it_lift _ K.orthogonalProjectionOnto_norm_le f1.smooth i x).trans (f1.bound i hi _)
    · rw [show (fun x : E => (s₂ (Kᗮ.orthogonalProjectionOnto x) : E)) = Kᗮ.subtypeₗᵢ ∘ fun x => s₂ (Kᗮ.orthogonalProjectionOnto x)
          from rfl, Kᗮ.subtypeₗᵢ.norm_iteratedFDeriv_comp_left c2.contDiffAt (by exact_mod_cast le_top)]
      exact (it_lift _ Kᗮ.orthogonalProjectionOnto_norm_le f2.smooth i x).trans (f2.bound i hi _)
  · have k1 := i1 (K.orthogonalProjectionOnto x)
    have k2 := i2 (Kᗮ.orthogonalProjectionOnto x)
    have e : ⟪x, score K s₁ s₂ x⟫ = ⟪K.orthogonalProjectionOnto x, s₁ (K.orthogonalProjectionOnto x)⟫ +
        ⟪Kᗮ.orthogonalProjectionOnto x, s₂ (Kᗮ.orthogonalProjectionOnto x)⟫ := by
      rw [score, inner_add_right, K.inner_orthogonalProjectionOnto_eq_of_mem_right, Kᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rw [e, split_norm (K := K) x]
    have l1 : min α₁ α₂ * ‖K.orthogonalProjectionOnto x‖ ^ 2 ≤ α₁ * ‖K.orthogonalProjectionOnto x‖ ^ 2 := by gcongr; exact min_le_left _ _
    have l2 : min α₁ α₂ * ‖Kᗮ.orthogonalProjectionOnto x‖ ^ 2 ≤ α₂ * ‖Kᗮ.orthogonalProjectionOnto x‖ ^ 2 := by
      gcongr; exact min_le_right _ _
    linarith

/-- The hypotheses for a target with a bound for the Hessian and a Poincaré constant contain those of `Pot`. -/
theorem Pot.of [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {s : E → E} {η lam : ℝ} (T : Target U s η lam) : Pot U s :=
  ⟨T.smooth, T.grad, T.force, T.inward⟩

/-- The density is integrable. -/
theorem Pot.int [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {s : E → E} (h : Pot U s) : Integrable fun x => exp (-U x) := by
  obtain ⟨S, hs⟩ := h.force
  obtain ⟨α, ζ, α0, inw⟩ := h.inward
  obtain ⟨c, G⟩ := good_space (γ := 1) one_pos h.smooth h.grad hs α0 inw
  obtain ⟨g', W, S', a, κ, K', L, C, c', T, -⟩ := G
  have := (T.iU).const_mul (exp c)
  refine this.congr (.of_forall fun x => ?_)
  beta_reduce
  rw [← exp_add]; congr 1; ring

end pot

end RTS.BlkGeom
