import RTS.Optimality.BoundAttained.NearTargetsDefs
import RTS.Optimality.LowerBound.BoundSmallestNoise

/-!
# The mean at a target near a given one (paper: `thm:optimal`)

Let `π_t ∝ exp (-U - t ψ)` with a smooth function `ψ` of compact support, and let `π = π_0`.
* `mean_near`: `E_{π_t} f = E_π f - t Cov_π (f, ψ) + o(t)`.
* `mean_Hp`: if `φ` solves the kinetic Poisson equation for `f - E_π f` with any friction matrix, then `Cov_π (f, ψ)` is the mean of `H φ`, where
  `H φ = -∇ψ · ∇_v φ` is the change of the generator with `t`.
So the average of the chain at `π_t`, which `LamKit.main` locates at `E_π f - t E [H φ]`, estimates `E_{π_t} f` up to `o(t)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamLocal

open StepExpansion ExplGrad HypoBoch DuoMatrix InfoValue OptField InfoTilt LamDefs
open GrowExpand (Nz)
open ExplSize (quadN)
open OverDeriv (Cx)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U f ψ : E → ℝ} {s : E → E}

/-- **The mean at a nearby target**: `E_{π_t} f = E_π f - t Cov_π (f, ψ) + o(t)`. -/
theorem mean_near (T : Target U s) (hf : Cx f) (hψ : CS ψ) {η : ℝ} (η0 : 0 < η) : ∃ τ, 0 < τ ∧ ∀ t, |t| ≤ τ →
    |∫ x, f x ∂(volume.tilted fun x => -(U x + t * ψ x)) - ∫ x, f x ∂(volume.tilted fun x => -U x) +
      t * cov[f, ψ; volume.tilted fun x => -U x]| ≤ η * |t| := by
  have := T.prob
  have ig : Integrable f (volume.tilted fun x => -U x) := (T.mem (test_cx hf)).integrable one_le_two
  have mψ : Measurable ψ := hψ.1.continuous.measurable
  obtain ⟨C, hC⟩ := hψ.2.exists_bound_of_continuous hψ.1.continuous
  have d := hasDerivAt_mean ig mψ (fun x => (Real.norm_eq_abs _).symm.le.trans (hC x)) 0
  rw [slope_zero ig mψ (fun x => (Real.norm_eq_abs _).symm.le.trans (hC x)), hasDerivAt_iff_isLittleO_nhds_zero] at d
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp (isLittleO_iff.mp d η0)
  refine ⟨r / 2, half_pos r0, fun t ht => ?_⟩
  have k := hr (show dist t 0 < r by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
  simp only [mean, zero_add, tilt_tilt T.integrable, zero_mul, add_zero, smul_eq_mul, Real.norm_eq_abs] at k
  refine (le_of_eq (congrArg _ ?_)).trans k
  ring

/-- **The mean of `H φ`** is the covariance of `f` and `ψ`, where `φ` solves the kinetic Poisson equation for `f` with the friction matrix `G(x)`. -/
theorem mean_Hp (T : Target U s) (hf : Cx f) {G : E → E →L[ℝ] E} (sG : SC (Nz : E × E → ℝ) fun z : E × E => G z.1) {φ : E × E → ℝ} {c : ℝ}
    (t : Test (Nz : E × E → ℝ) {0} φ) (e : ∀ z, genM s G φ z = f z.1 - c) (hψ : CS ψ) :
    ∫ z, Hp (gradient ψ) φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = cov[f, ψ; volume.tilted fun x => -U x] := by
  have := T.prob
  have V0 := (quadN (E := E)).nonneg
  have tf : SC (Nz : E × E → ℝ) fun z : E × E => f z.1 := (test_cx hf).1
  have a := genM_test quadN T.prd T.scs (per T) sG t e tf hψ.pos
  have b := genM_test (u := fun _ => 1) quadN T.prd T.scs (per T) sG t e tf ⟨SC.const V0 1, fun _ _ _ => rfl⟩
  simp only [mul_one, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, integral_zero, neg_zero] at b
  have f2 := T.mem (test_cx hf)
  rw [integral_sub (f2.integrable one_le_two) (integrable_const c)] at b
  simp only [integral_const, probReal_univ, one_smul] at b
  have g : ∀ z : E × E, fderiv ℝ ψ z.1 (gv φ z) = ⟪gradient ψ z.1, gv φ z⟫ := fun z => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  simp only [g] at a
  have fu : Integrable (fun x => f x * ψ x) (volume.tilted fun x => -U x) := f2.integrable_mul (T.mem hψ.pos)
  have u1 := (T.mem hψ.pos).integrable one_le_two
  simp only [sub_mul] at a
  rw [integral_sub fu (u1.const_mul c), integral_const_mul] at a
  simp only [Hp]
  rw [integral_neg, covariance_eq_sub f2 (T.mem hψ.pos), ← a, show ∫ x, f x ∂(volume.tilted fun x => -U x) = c by linarith]
  rfl

end RTS.LamLocal
