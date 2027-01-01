import RTS.Paper.Thermostat.SmoothPosterior
import RTS.Models.ModelAlgorithm.ModelBiasField

/-!
# The field that determines the coefficient of the bias (`thm:bias`, `thm:coefficient`)

Both theorems give the coefficient of `h²` in the bias of Algorithm 1 as

`b_f = -E[∇_v φ · W]`,

where `φ` is a solution of the Poisson equation `𝓛 φ = f - E_π f`, the expectation is over `(x, v) ~ π ⊗ N(0, I_D)`, and `W(x, v)` is the
vector

`W = (1/4) (H + Σ) s + ∇_x [ΔL / 12 + v · H v / 24] - (1/(3 B²)) E[((ζ · v)² - |ζ|²) ζ]`.

Here `H(x)` is the Hessian matrix of `L`, `s = -∇L` is the score, `Σ = Σ₁ / B` is the covariance matrix of the mean of a batch, and `ζ` is
the error of a single estimate at `x`. The terms without `Σ` and `ζ` are those of the chain with exact scores.

**Definitions.** `generator` is the operator `𝓛`, `velocityGradient φ` is `∇_v φ`, `fullField` is the part of `W` for exact scores,
`batchField` the part that comes from the batches, and `biasField` is `W`. The remaining lemmas say that these fields are those of the
archive, and `laws_exist` gives the stationary distributions of Algorithm 1 and of the chain with exact scores to the theorems on the bias.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open Real (exp)
open scoped RealInnerProductSpace ContDiff

namespace RTS.Paper.Thermostat

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The generator** `𝓛 φ = v·∇_x φ + s·∇_v φ + γ (Δ_v φ - v·∇_v φ)` of the Langevin equation. -/
noncomputable def generator (L : E → ℝ) (γ : ℝ) (φ : State E → ℝ) (z : State E) : ℝ :=
  fderiv ℝ φ z (z.2, 0) + fderiv ℝ φ z (0, score L z.1) +
    γ * (∑ i, fderiv ℝ (fderiv ℝ φ) z (0, stdOrthonormalBasis ℝ E i) (0, stdOrthonormalBasis ℝ E i) - fderiv ℝ φ z (0, z.2))

/-- The gradient `∇_v φ` in the velocity. -/
noncomputable def velocityGradient (φ : State E → ℝ) (z : State E) : E := gradient (fun v => φ (z.1, v)) z.2

/-- The Hessian matrix `∇²L(x)`. -/
noncomputable def hessianMatrix (L : E → ℝ) (x : E) : E →L[ℝ] E := fderiv ℝ (gradient L) x

/-- The Laplacian `ΔL(x)`, the trace of the Hessian matrix. -/
noncomputable def laplacian (L : E → ℝ) (x : E) : ℝ := ∑ i, ⟪stdOrthonormalBasis ℝ E i, hessianMatrix L x (stdOrthonormalBasis ℝ E i)⟫

/-- **The field of the chain with exact scores**: `(1/4) H s + ∇_x [ΔL / 12 + v · H v / 24]`. -/
noncomputable def fullField (L : E → ℝ) (z : State E) : E :=
  (1 / 4 : ℝ) • hessianMatrix L z.1 (score L z.1) + gradient (fun x => 1 / 12 * laplacian L x + 1 / 24 * ⟪z.2, hessianMatrix L x z.2⟫) z.1

variable {ι : Type*} [MeasurableSpace ι]

omit [FiniteDimensional ℝ E] in
/-- The covariance matrix `Σ(x) = Σ₁(x) / B` of the error of a batch mean, where `Σ₁(x)` is that of one estimate. -/
noncomputable def batchCov (J : Type*) [Fintype J] (p : Measure ι) (g : ι → E → E) (x : E) : E →L[ℝ] E :=
  (2 * Fintype.card J : ℝ)⁻¹ • covMatrix p fun i => g i x

/-- **The field of the batches**: `(1/4) Σ s - (1/(3 B²)) E[((ζ · v)² - |ζ|²) ζ]`, where `ζ = g_i(x) - s(x)` is the error of a single estimate. -/
noncomputable def batchField (J : Type*) [Fintype J] (L : E → ℝ) (p : Measure ι) (g : ι → E → E) (z : State E) : E :=
  (1 / 4 : ℝ) • batchCov J p g z.1 (score L z.1) -
    (3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ •
      ∫ i, (⟪g i z.1 - score L z.1, z.2⟫ ^ 2 - ‖g i z.1 - score L z.1‖ ^ 2) • (g i z.1 - score L z.1) ∂p

/-- **The field of Algorithm 1**: `W = (1/4) (H + Σ) s + ∇_x [ΔL / 12 + v · H v / 24] - (1/(3 B²)) E[((ζ · v)² - |ζ|²) ζ]`. -/
noncomputable def biasField (J : Type*) [Fintype J] (L : E → ℝ) (p : Measure ι) (g : ι → E → E) (z : State E) : E :=
  fullField L z + batchField J L p g z

end Definitions

/-! ### These definitions are those of the archive -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem generator_eq (L : E → ℝ) (γ : ℝ) (φ : State E → ℝ) (z : State E) :
    generator L γ φ z = ChainGenerator.gen (score L) γ φ z := by
  have e : ((z.2, score L z.1 - γ • z.2) : E × E) = (z.2, 0) + (0, score L z.1) - γ • ((0 : E), z.2) := by
    ext <;> simp
  rw [ChainGenerator.gen, e, map_sub, map_add, map_smul, smul_eq_mul, generator, ChainGenerator.lapV]; ring

theorem velocityGradient_eq {φ : State E → ℝ} (h : ContDiff ℝ ∞ φ) (z : State E) : velocityGradient φ z = ExplGrad.gv φ z := by
  refine ext_inner_right ℝ fun u => ?_
  have d : HasFDerivAt (fun v => φ (z.1, v)) ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ E E)) z.2 :=
    ((h.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  rw [ExplGrad.gv_inner, velocityGradient, gradient, InnerProductSpace.toDual_symm_apply, d.fderiv]; rfl

theorem fderiv_score (L : E → ℝ) (x : E) : fderiv ℝ (score L) x = -hessianMatrix L x := by
  have : score L = fun x => -gradient L x := rfl
  rw [this, fderiv_fun_neg]; rfl

/-- The derivative of the score is symmetric. -/
theorem score_sym {L : E → ℝ} (h : ContDiff ℝ ∞ L) (x a c : E) : ⟪fderiv ℝ (score L) x a, c⟫ = ⟪a, fderiv ℝ (score L) x c⟫ :=
  ExplBound.hess_sym h (grad_score L) (score_smooth h).1 x a c

theorem fullField_eq {L : E → ℝ} (h : ContDiff ℝ ∞ L) (z : State E) : fullField L z = ExplFull.W0 (score L) z := by
  obtain ⟨x, v⟩ := z
  have cs := (score_smooth h).1
  have sym := score_sym h
  have H : ∀ y, hessianMatrix L y = -fderiv ℝ (score L) y := fun y => by rw [fderiv_score, neg_neg]
  have d : HasFDerivAt (fun y => hessianMatrix L y) (-fderiv ℝ (fderiv ℝ (score L)) x) x := by
    have : (fun y => hessianMatrix L y) = fun y => -fderiv ℝ (score L) y := funext H
    rw [this]
    exact (((cs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)).neg
  have q : ∀ a : E, HasFDerivAt (fun y => ⟪a, hessianMatrix L y a⟫) _ x := fun a =>
    (hasFDerivAt_const a x).inner ℝ (d.clm_apply (hasFDerivAt_const a x))
  have t : HasFDerivAt (fun y => 1 / 12 * laplacian L y + 1 / 24 * ⟪v, hessianMatrix L y v⟫) _ x :=
    ((HasFDerivAt.fun_sum fun i _ => q (stdOrthonormalBasis ℝ E i)).const_mul (1 / 12)).add ((q v).const_mul (1 / 24))
  refine ext_inner_right ℝ fun u => ?_
  have two := fun a => ExplBound.second_form cs sym x u a
  rw [fullField, inner_add_left, gradient, InnerProductSpace.toDual_symm_apply, t.fderiv, ExplFull.W0, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, two, ExplFull.lapS, sum_inner, H]
  simp only [two, _root_.add_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, smul_eq_mul, _root_.neg_apply, inner_neg_left, inner_neg_right, ContinuousLinearMap.flip_apply,
    _root_.zero_apply, inner_zero_left, map_zero, add_zero, neg_zero, zero_add]
  rw [Finset.sum_neg_distrib]
  ring

variable {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p]
  {L : E → ℝ} {g : ι → E → E}

/-- The covariance matrix of a single estimate is that of its error. -/
theorem cov_errors (mean : ∀ x, ∑ i, p.real {i} • (g i x - score L x) = 0) (x : E) :
    covMatrix p (fun i => g i x) = BatchVar.Cv (fun i => p.real {i}) fun i => g i x - score L x := by
  have m := mean x
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, weights_sum (p := p), one_smul] at m
  ext e
  rw [covMatrix, integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite, sub_eq_zero.mp m, BatchVar.Cv_apply,
    _root_.sum_apply]
  exact sum_congr rfl fun i _ => rfl

/-- The field of the batches is that of the archive, if the mean of the estimates is the score. -/
theorem batchField_eq [DecidableEq J] (hB : 2 ≤ Fintype.card J) (mean : ∀ x, ∑ i, p.real {i} • (g i x - score L x) = 0) (z : State E) :
    batchField J L p g z = ExplNoise.X (score L) (fun b x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b)
      (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (CutSharp.Rb (fun i => g i x - score L x) 1 b.1 +
        CutSharp.Rb (fun i => g i x - score L x) 1 b.2)) (batchLaw J p) z := by
  obtain ⟨x, v⟩ := z
  refine ext_inner_right ℝ fun u => ?_
  rw [ExplAlgo.X_in (s := score L) (weights_sum (p := p)) mean hB (batch_prob p) x v u, batchField, batchCov, inner_sub_left, cov_errors mean,
    integral_fintype Integrable.of_finite, ExplAlgo.qf_smul, ExplAlgo.qf_Tk, _root_.smul_apply, smul_smul, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, sum_inner]
  have tr : ∑ k, ExplThird.tri (fun i => p.real {i}) (fun i => g i x - score L x) (stdOrthonormalBasis ℝ E k) u =
      ∑ i, p.real {i} * (‖g i x - score L x‖ ^ 2 * ⟪g i x - score L x, u⟫) := by
    simp only [ExplThird.tri]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [ExplAlgo.normsq_sum, sum_mul, mul_sum]
  rw [tr, ExplThird.tri, ← sum_sub_distrib, neg_mul, ← sub_eq_add_neg]
  congr 1
  · congr 1
    rw [mul_inv]; norm_num; ring
  · congr 1
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_smul_left]; ring

/-- **The stationary distributions of both chains**, for all `h ≤ h₁`. This is how the theorems on the bias use the archive. -/
theorem laws_exist [MeasurableSpace E] [BorelSpace E] (A : SmoothSetting L p g) (hB : 2 ≤ Fintype.card J) {γ h₁ : ℝ}
    (one : ∀ h, 0 < h → h ≤ h₁ → NfxBias.One {0} (ChainStep.Pk (score L)
        (fun b x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b) (batchLaw J p)
        (CutSharp.Kx (3 / 2) fun (a : J → ι) x => CutSharp.Rb (fun i => g i x - score L x) 1 a) γ h) ∧
      NfxBias.One {0} (NfxBias.fullG (score L) γ h)) :
    ∃ μ μ₀ : ℝ → Measure (State E),
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (step h γ g) (drawLaw J E p) (μ h) ∧
        OnlyStationary (fullStep L h γ) (stdGaussian E) (μ₀ h)) ∧
      ∀ f b,
        (NfxBias.Order2 {0} (posterior L) (ChainStep.Pk (score L)
          (fun b x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b) (batchLaw J p)
          (CutSharp.Kx (3 / 2) fun (a : J → ι) x => CutSharp.Rb (fun i => g i x - score L x) 1 a) γ) h₁ f b →
            BiasSecond μ h₁ (posterior L) f b) ∧
        (NfxBias.Order2 {0} (posterior L) (NfxBias.fullG (score L) γ) h₁ f b → BiasSecond μ₀ h₁ (posterior L) f b) := by
  have kA := fun h z => algorithm_kernel (p := p) (J := J) hB A.continuous_score (fun i => (A.errors i).1.continuous)
    (fun i x => (add_sub_cancel (score L x) (g i x)).symm) h γ z
  have kF := fun h z => full_kernel A.continuous_score h γ z
  have mA : ∀ h, Measurable fun q : State E × Draws J ι E => step h γ g q.1 q.2 := fun h =>
    step_measurable (fun i => (A.continuous i).measurable) h γ
  have mF := fun h => fullStep_measurable A.continuous_score h γ
  have ex : ∀ h, ∃ m : Measure (State E) × Measure (State E), 0 < h → h ≤ h₁ →
      OnlyStationary (step h γ g) (drawLaw J E p) m.1 ∧ OnlyStationary (fullStep L h γ) (stdGaussian E) m.2 := fun h => by
    by_cases c : 0 < h ∧ h ≤ h₁
    · obtain ⟨m, hm⟩ := exists_only (mA h) (kA h) (one h c.1 c.2).1
      obtain ⟨m', hm'⟩ := exists_only (mF h) (kF h) (one h c.1 c.2).2
      exact ⟨(m, m'), fun _ _ => ⟨hm, hm'⟩⟩
    · exact ⟨(0, 0), fun a b => (c ⟨a, b⟩).elim⟩
  choose m hm using ex
  exact ⟨fun h => (m h).1, fun h => (m h).2, hm, fun f b =>
    ⟨biasSecond_of_order mA kA fun h a c => (hm h a c).1, biasSecond_of_order mF kF fun h a c => (hm h a c).2⟩⟩

end Bridge

end RTS.Paper.Thermostat
