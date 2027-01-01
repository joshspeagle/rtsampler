import RTS.Cost.AdaptiveRuns.SamplersEquivariant
import RTS.Cost.AdaptiveRuns.GaussianOracle
import RTS.Cost.AdaptiveRuns.EquivariantSamplerBound
import RTS.Cost.AdaptiveRuns.EfficiencyBound
import RTS.Cost.Subsampling.GeneralOracleBound
import RTS.Cost.Subsampling.SequentialSubsampling
import RTS.Cost.Subsampling.RandomParameterBound
import RTS.Cost.Subsampling.GaussianPriorBound
import RTS.Cost.Subsampling.FiniteDataReading
import RTS.Cost.Subsampling.SingleGradientSamplers
import RTS.Cost.Subsampling.FiniteDataRegression
import RTS.Cost.Subsampling.NonGaussianNoiseBound
import RTS.Cost.Subsampling.BoundAttainedOneDirection
import RTS.Cost.CostLaw.EstimatedCovarianceExcess
import RTS.Cost.CostLaw.UnbiasedSquaredCovariance
import RTS.Cost.CostLaw.UnbiasedSquaredCovGaussian
import RTS.Cost.CostLaw.RandomRecursionMoments
import RTS.Cost.CostLaw.RandomRecursionAverages
import RTS.Cost.CostLaw.BatchDampingCost
import RTS.Cost.CostLaw.CostUnderStepRule
import RTS.Cost.CostLaw.CostTwoHalves
import RTS.Cost.CostLaw.EffectiveSampleCost
import RTS.Cost.CostLaw.LeverageRegression
import RTS.Cost.CostLaw.CostLawNumbers
import RTS.Cost.CostLaw.CurvatureOfBatchChain
import RTS.Cost.CostLaw.ControlVariateCost
import RTS.Cost.CostLaw.StateDependentNoiseCost
import RTS.Cost.CostLaw.ReferencePointRegression
import RTS.Cost.CostLaw.KickErrorCovariance
import RTS.Cost.CostLaw.RecursionOneRate
import RTS.Cost.CostLaw.SecondMomentBoundedError
import RTS.Cost.CostLaw.ProjectionRemarks
import RTS.Cost.CostLaw.ScalarFrictionRemark
import RTS.Cost.Sghmc.SghmcLongRun
import RTS.Cost.Sghmc.SghmcMoments
import RTS.Cost.Sghmc.SghmcOneLaw
import RTS.Cost.Subsampling.FloorForErrorDistributions
import RTS.Cost.Subsampling.BatchMethods
import RTS.Cost.Subsampling.BoundForBatchMethods

/-!
# Cost: information bounds for noisy scores and the cost of an effective sample

* `AdaptiveRuns`: Cramér-Rao bounds for samplers that ask a noisy oracle (4 files)
* `Subsampling`: information bounds for sequential subsampling and finite data (12 files)
* `CostLaw`: the cost of an effective sample (20 files)
* `Sghmc`: the average of a run of SGHMC for every distribution of the errors (3 files)
-/
