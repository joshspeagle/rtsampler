import RTS.Directional.GaussianNoise.TaylorAlongCurve
import RTS.Directional.GaussianNoise.GaussianByCovariance
import RTS.Directional.GaussianNoise.GaussianIntegrationByParts
import RTS.Directional.Midpoint.MidpointFriction
import RTS.Directional.Midpoint.NoiseAsRefresh
import RTS.Directional.Midpoint.MidpointDampingMeasurable
import RTS.Directional.Midpoint.StableStepCovariance
import RTS.Directional.DirectionalLimit.KickShear
import RTS.Directional.DirectionalLimit.NoisyGenerator
import RTS.Directional.DirectionalLimit.InvarianceCriterion
import RTS.Directional.DirectionalLimit.StationaryWeakLimits
import RTS.Directional.DirectionalLimit.DirectionalThermostat
import RTS.Directional.NoiseLimit.RandomDampingCovariance
import RTS.Directional.NoiseLimit.SecondMomentLimit
import RTS.Directional.NoiseLimit.NoiseLimitRule
import RTS.Directional.NoiseLimit.NoiseLimitCost
import RTS.Directional.NoiseLimit.NoiseLimitMatrix
import RTS.Directional.NoiseLimit.NoiseLimitCostPrinted
import RTS.Directional.NoiseLimit.NoiseLimitExample
import RTS.Directional.NoiseLimit.ScalarFriction
import RTS.Directional.StepRule.StepRuleAverages
import RTS.Directional.StepRule.DampingWithCut
import RTS.Directional.StepRule.DampingWithCutCost
import RTS.Directional.StepRule.TwoHalvesDamping
import RTS.Directional.StepRule.BatchCovarianceSpread
import RTS.Directional.StepRule.BatchesWithoutReplacement
import RTS.Directional.StepRule.ThermostatFactors
import RTS.Directional.StepRule.MeasuredStepRule
import RTS.Directional.StepRule.StepRuleInterval
import RTS.Directional.StepRule.StepRuleStatement
import RTS.Directional.StepRule.FourthMomentConstant
import RTS.Directional.StepRule.VelocityUnderStepRule
import RTS.Directional.StepRule.CurvatureAnySign
import RTS.Directional.StepRule.StepRulePowerIteration
import RTS.Directional.StepRule.HeavyTailedScores
import RTS.Directional.StepRule.DampingRuleExamples
import RTS.Directional.Thermometer.SplitBatchThermometer
import RTS.Directional.Thermometer.ThermometerHighDim
import RTS.Directional.Thermometer.ThermometerOddBatches
import RTS.Directional.Thermometer.ThermometerHotDirection
import RTS.Directional.Thermometer.KineticTemperatures
import RTS.Directional.Harris.HarrisOneLaw
import RTS.Directional.Harris.HarrisExistence
import RTS.Directional.Harris.HarrisExplicitRate
import RTS.Directional.PoissonEquation.KineticLangevinChain
import RTS.Directional.PoissonEquation.ShiftSchedules
import RTS.Directional.PoissonEquation.ShiftedDensityBounds
import RTS.Directional.PoissonEquation.KineticDecay
import RTS.Directional.PoissonEquation.KineticStartDerivatives
import RTS.Directional.PoissonEquation.KineticDerivativesAllTimes
import RTS.Directional.PoissonEquation.KineticOneStep
import RTS.Directional.PoissonEquation.KineticOneStepError
import RTS.Directional.PoissonEquation.KineticDecaySum
import RTS.Directional.PoissonEquation.KineticPoisson
import RTS.Directional.MiniBatchStep.RandomFieldSteps
import RTS.Directional.MiniBatchStep.StepExpansions
import RTS.Directional.MiniBatchStep.VelocityRefreshExpansion
import RTS.Directional.MiniBatchStep.RefreshThirdOrder
import RTS.Directional.MiniBatchStep.PalindromicKernel
import RTS.Directional.MiniBatchStep.PalindromicStepExpansion
import RTS.Directional.MiniBatchStep.MiniBatchChain
import RTS.Directional.MiniBatchStep.MiniBatchEnergyOneStep
import RTS.Directional.MiniBatchStep.MiniBatchEnergyBound
import RTS.Directional.MiniBatchStep.MiniBatchStationaryLaw
import RTS.Directional.MiniBatchBias.BiasFromOneStep
import RTS.Directional.MiniBatchBias.ThirdOrderTerm
import RTS.Directional.MiniBatchBias.MiniBatchBiasFormula
import RTS.Directional.MiniBatchBias.TargetIntegrationByParts
import RTS.Directional.MiniBatchBias.MiniBatchTheorem
import RTS.Directional.MiniBatchBias.MiniBatchTorusSpace
import RTS.Directional.MiniBatchBias.MiniBatchSecondOrder
import RTS.Directional.MiniBatchBias.MiniBatchOnePoisson
import RTS.Directional.MiniBatchBias.FullGradientCase
import RTS.Directional.MiniBatchBias.LogisticRegressionBias
import RTS.Directional.OtherKicks.BatchErrorProducts
import RTS.Directional.OtherKicks.ErrorBatch
import RTS.Directional.OtherKicks.KickExpansion
import RTS.Directional.OtherKicks.NearDynamics
import RTS.Directional.OtherKicks.NormalErrors
import RTS.Directional.OtherKicks.PosteriorMeans
import RTS.Directional.OtherKicks.PublishedKicks
import RTS.Directional.OtherKicks.SkewedNoise
import RTS.Directional.OtherKicks.SmallStepEnergy
import RTS.Directional.OtherKicks.SmallStepLaw
import RTS.Directional.OtherKicks.SpreadAnyErrors
import RTS.Directional.OtherKicks.StationaryLaws
import RTS.Directional.OtherKicks.StationaryMeans
import RTS.Directional.OtherKicks.SymmetricFunctions
import RTS.Directional.OtherKicks.ThermostatLaw
import RTS.Directional.OtherKicks.TwoHalvesMean
import RTS.Directional.OtherKicks.KicksAnyErrors
import RTS.Directional.StepRule.UnseenErrorsInRuns
import RTS.Directional.StepRule.AnyErrorChain
import RTS.Directional.StepRule.AnyErrorMoments
import RTS.Directional.StepRule.FiniteWeights

/-!
# Directional: the directional thermostat (Algorithm 2): damping, step rule, bias of second order

* `GaussianNoise`: Gaussian noise with a given covariance (3 files)
* `Midpoint`: gradient noise as a refresh (4 files)
* `DirectionalLimit`: the generator under noise of any covariance, the directional thermostat (5 files)
* `NoiseLimit`: second moments and cost of the damped mini-batch step (8 files)
* `StepRule`: the damping from two halves of a batch and the automatic step (20 files)
* `OtherKicks`: second moments and posterior means of the published kicks mCCAdL and NOGIN (17 files)
* `Thermometer`: temperatures by direction and the split-batch thermometer (5 files)
* `Harris`: convergence from drift and minorization (Harris) (3 files)
* `PoissonEquation`: the kinetic Langevin chain and the Poisson equation of its generator (10 files)
* `MiniBatchStep`: one mini-batch step: expansion, energy, stationary law (10 files)
* `MiniBatchBias`: the second-order bias of mini-batch chains (10 files)
-/
