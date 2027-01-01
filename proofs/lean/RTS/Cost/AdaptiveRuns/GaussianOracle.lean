import RTS.Dynamics.PolarGaussian.ShiftedGaussianNoise
import RTS.Basics.Gaussian.ChiSquareAdaptiveRun

/-!
# Samplers that ask a sequence of questions (paper: `sec:cost-bound`, `lem:chi2`, `prop:cramer-rao`(i))

A sampler chooses the query point and the batch size of query `k + 1` from its start and auxiliary
randomness `w` and from the past answers. A batch size of zero means that the run has stopped.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.Oracle

open ShiftedNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : Type*} [MeasurableSpace W]

/-- Query points and batch sizes as functions of `w` and the past answers (zero beyond the first `k`). -/
structure Sampler (W E : Type*) [MeasurableSpace W] [MeasurableSpace E] where
  query : ℕ → W × (ℕ → E) → E
  batch : ℕ → W × (ℕ → E) → ℝ
  mq : ∀ k, Measurable (query k)
  mb : ∀ k, Measurable (batch k)
  b0 : ∀ k z, 0 ≤ batch k z

variable {S : Sampler W E} {σ : ℝ}

/-! ### From nonnegative functions to real functions -/

/-- An identity for all `F ≥ 0` gives the identity for real functions. -/
theorem integral_of_lintegral {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨] {P : Measure Ω} {X Y : Ω → 𝓨}
    (mX : Measurable X) (mY : Measurable Y) {L : Ω → ℝ} (L0 : ∀ ω, 0 ≤ L ω) (mL : Measurable L)
    (h : ∀ F : 𝓨 → ℝ≥0∞, Measurable F → ∫⁻ ω, F (X ω) ∂P = ∫⁻ ω, F (Y ω) * ENNReal.ofReal (L ω) ∂P) {T : 𝓨 → ℝ}
    (mT : Measurable T) : ∫ ω, T (X ω) ∂P = ∫ ω, T (Y ω) * L ω ∂P := by
  have e : P.map X = (P.withDensity fun ω => ENNReal.ofReal (L ω)).map Y := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF mX, lintegral_map hF mY, h F hF]
    refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul P mL.ennreal_ofReal (hF.comp mY)).symm
    exact lintegral_congr fun ω => mul_comm _ _
  rw [← integral_map mX.aemeasurable mT.aestronglyMeasurable, e, integral_map mY.aemeasurable mT.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul mL.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (L0 ω), smul_eq_mul]; ring

end RTS.Oracle
