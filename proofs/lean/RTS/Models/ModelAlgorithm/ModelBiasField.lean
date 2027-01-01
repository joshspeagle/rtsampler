import RTS.Models.ModelAlgorithm.CheckedAlgorithm
import RTS.Accuracy.BiasSize.BiasCoefficientAlgorithm

/-!
# The coefficient of the bias as the mean of a field, for general models (paper: `thm:bias`, `thm:coefficient`)

`MdlRunMain.coeff` is the coefficient of `h²` in the bias of Algorithm 1 on a model. It contains up to four derivatives of the solution `φ` of
the Poisson equation. Integration by parts (`ExplFull.full_ibp` and `ExplNoise.noise_ibp`) leaves the velocity gradient of `φ` alone.
`coeff_field` says that the coefficient is `-E⟨∇_v φ, W₀ + X⟩` with the explicit fields `ExplFull.W0` (the step with exact scores) and
`ExplNoise.X` (the batches).
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlRunField

open StepExpansion ExplGrad MdlRunVel MdlDefs MdlRunBatch
open BatchVar (pr)
open GrowData (nB SB)
open ExplFull (W0 SC_W0 full_ibp)
open ExplNoise (X SC_X noise_ibp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {L : E → ℝ} {F : E → E} {w : ι → ℝ} {g : ι → E → E}

/-- **The coefficient of the bias on a model** is the mean of `-⟨∇_v φ, W₀ + X⟩`, and this mean exists. -/
theorem coeff_field (P : Split L F w g) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (γ : ℝ) {φ : E × E → ℝ}
    (h : Test (Nm L) {0} φ) :
    Integrable (fun z => ⟪gv φ z, W0 (ms w g) z + X (ms w g) (nB (er w g)) (SB (er w g)) ν z⟫)
      ((volume.tilted fun x => -L x).prod (stdGaussian E)) ∧
    MdlRunMain.coeff L w g ν γ φ =
      -∫ z, ⟪gv φ z, W0 (ms w g) z + X (ms w g) (nB (er w g)) (SB (er w g)) ν z⟫ ∂(volume.tilted fun x => -L x).prod (stdGaussian E) := by
  have Q : Vel (Nm L) 2 := vel_Nm P.model.smooth.continuous P.model.one
  have H := alg (J := J) P hN hν
  have gr : ∀ x u, fderiv ℝ L x u = -⟪ms w g x, u⟫ := P.mean
  have I := MdlRunAlg.prd P.model gr P.cm
  have cs : ContDiff ℝ ∞ (ms w g) := ContDiff.sum fun i _ => (P.smooth i).const_smul (w i)
  have i₀ := I.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg h.1) (SC_W0 Q H.scs cs))
  have i₁ := I.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg h.1) (SC_X Q H))
  simp only [inner_add_right]
  exact ⟨i₀.add i₁, by rw [MdlRunMain.coeff, full_ibp Q I H cs (ExplBound.hess_sym P.model.smooth gr cs) h γ, noise_ibp Q I H h.1, ← neg_add',
    ← integral_add i₀ i₁]⟩

end RTS.MdlRunField
