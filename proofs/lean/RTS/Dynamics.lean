import RTS.Dynamics.Step.ExactKick
import RTS.Dynamics.Step.KickAngles
import RTS.Dynamics.Step.KickEquation
import RTS.Dynamics.Step.KickJacobian
import RTS.Dynamics.Step.RayTracer
import RTS.Dynamics.Step.StepInPlane
import RTS.Dynamics.Step.NoisyStep
import RTS.Dynamics.Step.LyapunovDissipation
import RTS.Dynamics.Step.LyapunovOneStep
import RTS.Dynamics.Flow.FlowMap
import RTS.Dynamics.Flow.FlowInvariance
import RTS.Dynamics.Flow.BendingConstant
import RTS.Dynamics.Flow.FlowReversalGaussian
import RTS.Dynamics.Flow.StepsToFlow
import RTS.Dynamics.Flow.StepsToFlowRate
import RTS.Dynamics.Flow.RaysStayInPlane
import RTS.Dynamics.Flow.BouguerInvariant
import RTS.Dynamics.Flow.RadialTargetFlow
import RTS.Dynamics.Flow.FrequencyLaplacian
import RTS.Dynamics.Flow.FlowStatements
import RTS.Dynamics.PolarGaussian.TanhBijection
import RTS.Dynamics.PolarGaussian.PowerIterationRandomStart
import RTS.Dynamics.PolarGaussian.GaussianNormMoments
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Dynamics.PolarGaussian.GaussianPolarStart
import RTS.Dynamics.PolarGaussian.ShiftedGaussianNoise
import RTS.Dynamics.GaussianPlane.RadiusCosineChain
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw
import RTS.Dynamics.GaussianPlane.SturmReducedFlow
import RTS.Dynamics.GaussianPlane.ExponentialWeightsOnFlow
import RTS.Dynamics.GaussianEnergy.RapidityStep
import RTS.Dynamics.GaussianEnergy.EnergyIdentity
import RTS.Dynamics.GaussianEnergy.StepAgainstRotation
import RTS.Dynamics.GaussianEnergy.TrajectoryAgainstRotation
import RTS.Dynamics.GaussianEnergy.EnergyErrorLimit
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw
import RTS.Dynamics.GaussianEnergy.MartsEnergyError
import RTS.Dynamics.GaussianEnergy.HmcEnergyLimit
import RTS.Dynamics.GaussianEnergy.HmcEnergyVariance
import RTS.Dynamics.GaussianEnergy.OptimalAcceptance
import RTS.Dynamics.GaussianEnergy.KdkEnergyError
import RTS.Dynamics.GaussianEnergy.KdkGeneralTargets
import RTS.Dynamics.GaussianEnergy.KdkGeneralStatement
import RTS.Dynamics.ProductTargets.LeapfrogCoordinate
import RTS.Dynamics.ProductTargets.CoupledAgainstLeapfrog
import RTS.Dynamics.ProductTargets.CoordinateLeapfrogLaw
import RTS.Dynamics.ProductTargets.CoordinateMeans
import RTS.Dynamics.ProductTargets.KickInProductScaling
import RTS.Dynamics.ProductTargets.ProductSamplerRun
import RTS.Dynamics.ProductTargets.ProductFluctuations
import RTS.Dynamics.ProductTargets.AcceptanceOfGaussian
import RTS.Dynamics.ProductTargets.ProductStartLaw
import RTS.Dynamics.LinearLangevin.LinearChainCorrelations
import RTS.Dynamics.LinearLangevin.LinearChainToLangevin
import RTS.Dynamics.LinearLangevin.LinearChainSmallSteps
import RTS.Dynamics.LinearLangevin.LangevinEquation
import RTS.Dynamics.LinearLangevin.LangevinSolutionLaw
import RTS.Dynamics.LinearLangevin.LangevinStationaryLaw
import RTS.Dynamics.LinearLangevin.LangevinAutocorrelation
import RTS.Dynamics.LinearLangevin.LangevinFullRefresh
import RTS.Dynamics.LinearLangevin.OscillatorFirstZero
import RTS.Dynamics.LinearLangevin.PartialRefreshCorrelation
import RTS.Dynamics.LinearLangevin.SplittingConstants
import RTS.Dynamics.LinearLangevin.CostAtEveryRefreshTime
import RTS.Dynamics.LinearLangevin.WideDirectionTime
import RTS.Dynamics.Step.TurnTaylorBounds
import RTS.Dynamics.Step.TurnAngle

/-!
# Dynamics: one kick, one step, the flow; energy error on Gaussian and product targets

* `Step`: the kick, one step of the ray tracer and its reversal (11 files)
* `Flow`: the flow of the ray tracer, invariance, radial targets (11 files)
* `PolarGaussian`: a Gaussian vector as length and direction, its moments (7 files)
* `GaussianPlane`: the Gaussian target reduced to radius and cosine (4 files)
* `GaussianEnergy`: energy error of a trajectory on the Gaussian (13 files)
* `ProductTargets`: product targets: their phase space, the start and means over the coordinates (9 files)
* `LinearLangevin`: the Langevin equation on a Gaussian target and its autocorrelations (13 files)
-/
