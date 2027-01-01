import RTS.LargeData.GaussianRates.AlgorithmRateHypotheses
import RTS.LargeData.GaussianRates.GaussianCoupling

/-!
# The kernels of the algorithm on Gaussian targets (paper: `prop:gauss-rate`)

`Pg` is the kernel of the algorithm with two halves and the cut `3/2`, and `Pg2` is the kernel of two copies with the same batches and refresh vectors.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrMain

open CutSharp AlgoTwo BatchVar DampCov NoiseLimit HalvesRule RandomStep RateAlgo RateTransport RateEss GsrForm GsrPair GsrLaw GsrStep GsrCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ l : ℝ}
variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- The kernel of the algorithm on the target `N(m, H⁻¹)` when the errors of the scores are `ξ i`. -/
noncomputable abbrev Pg (ν : Measure ((J → ι) × (J → ι))) (ξ : ι → E) (H : E →L[ℝ] E) (m : E) (h γ : ℝ) : Kernel (E × E) (E × E) :=
  Pa ν (fun y => -H (y - m)) (fun i _ => ξ i) h γ

/-- The kernel of two copies of the algorithm that use the same batches and the same refresh vectors. -/
noncomputable abbrev Pg2 (ν : Measure ((J → ι) × (J → ι))) (ξ : ι → E) (H : E →L[ℝ] E) (m : E) (h γ : ℝ) :
    Kernel ((E × E) × (E × E)) ((E × E) × (E × E)) :=
  rk (ν.prod (stdGaussian E)) (twin (step (fun y => -H (y - m)) (fun i _ => ξ i) h γ))

end RTS.GsrMain
