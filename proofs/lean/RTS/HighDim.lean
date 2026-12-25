import RTS.HighDim.ExactGradients.NoisyRadiusExpansions
import RTS.HighDim.ExactGradients.TemperingHighDim
import RTS.HighDim.ExactGradients.CleanLimitStability
import RTS.HighDim.ExactGradients.PeriodDoubling
import RTS.HighDim.ExactGradients.PeriodTwoCycle
import RTS.HighDim.ExactGradients.ReducedFlowNoReturn
import RTS.HighDim.ExactGradients.LimitMapFollowsFlow
import RTS.HighDim.ExactGradients.LimitMapAllNoise
import RTS.HighDim.ExactGradients.TrajectoryFromLargeRadius
import RTS.HighDim.ExactGradients.RefreshedMapAttraction
import RTS.HighDim.ExactGradients.TrajectoryCoordinates
import RTS.HighDim.ExactGradients.StatisticConcentration
import RTS.HighDim.ExactGradients.CleanRadiusChain
import RTS.HighDim.ExactGradients.CleanRadiusConcentration
import RTS.HighDim.ExactGradients.CleanStationaryLaws
import RTS.HighDim.ExactGradients.CleanRadiusStatement
import RTS.HighDim.ExactGradients.HighDimBias
import RTS.HighDim.ExactGradients.SmallArcBiasEveryDimension
import RTS.HighDim.ExactGradients.LimitScalars
import RTS.HighDim.ExactGradients.PolarLaws
import RTS.HighDim.ExactGradients.MarginalsTotalVariation
import RTS.HighDim.ExactGradients.RadialMapTotalVariation
import RTS.HighDim.ExactGradients.GaussianHighDim
import RTS.HighDim.ExactGradients.LinearProcesses
import RTS.HighDim.ExactGradients.RefreshedCoordinates
import RTS.HighDim.ExactGradients.CorrelationLimits
import RTS.HighDim.ExactGradients.ObservableAutocorrelations
import RTS.HighDim.ExactGradients.LimitMapDerivative
import RTS.HighDim.ExactGradients.RefreshedRadiusFluctuations
import RTS.HighDim.ExactGradients.RefreshedAutocorrelations
import RTS.HighDim.ExactGradients.LimitChainRange
import RTS.HighDim.ExactGradients.UnadjustedTrajectoryLength
import RTS.HighDim.ExactGradients.UnadjustedHmc
import RTS.HighDim.EnergyVariance.RadialCorrelators
import RTS.HighDim.EnergyVariance.RadialHierarchy
import RTS.HighDim.EnergyVariance.RadialAutocorrelation
import RTS.HighDim.EnergyVariance.EnergyVarianceLimit
import RTS.HighDim.MeanField.ProductStationaryLaw
import RTS.HighDim.MeanField.CoordinateAverages
import RTS.HighDim.MeanField.FreeCoordinateMotion
import RTS.HighDim.MeanField.LinearResponse
import RTS.HighDim.MeanField.DuhamelIdentity
import RTS.HighDim.MeanField.RayCovariances
import RTS.HighDim.MeanField.CollectiveMode
import RTS.HighDim.MeanField.CollectiveModeExamples
import RTS.HighDim.ProductQuartic.AnharmonicityProduct
import RTS.HighDim.ProductQuartic.AnharmonicityRadialQuartic
import RTS.HighDim.ProductQuartic.ProductShadowModifier
import RTS.HighDim.ProductQuartic.ProductEnergySmallStep
import RTS.HighDim.ProductQuartic.ProductEnergyHighDim
import RTS.HighDim.ProductQuartic.ProductEnergyVariance
import RTS.HighDim.ProductQuartic.ProductVarianceLowerBound
import RTS.HighDim.ProductQuartic.QuarticVariancePositive
import RTS.HighDim.ProductQuartic.CoordinateIntegrationByParts
import RTS.HighDim.ProductQuartic.ProductBiasEquation
import RTS.HighDim.ProductQuartic.ProductBiasSolution
import RTS.HighDim.ProductQuartic.ProductBiasClosedForm
import RTS.HighDim.ProductQuartic.ProductBiasSmallAngle
import RTS.HighDim.ProductQuartic.QuarticCertifiedValues
import RTS.HighDim.ProductQuartic.ProductJumpAngle
import RTS.HighDim.ProductQuartic.QuarticBestAngle
import RTS.HighDim.ProductQuartic.QuarticStatements
import RTS.HighDim.ProductQuartic.QuarticVolterraPrinted
import RTS.HighDim.Recurrence.RadialMotionPeriodic
import RTS.HighDim.Recurrence.PeriodicObservable
import RTS.HighDim.Recurrence.LeastPeriod
import RTS.HighDim.Recurrence.RadialRecurrence
import RTS.HighDim.Recurrence.HalfWaves
import RTS.HighDim.Recurrence.RadialWavePeriod
import RTS.HighDim.Recurrence.PerturbedOscillatorZeros
import RTS.HighDim.Recurrence.NearCircularSecondOrder
import RTS.HighDim.Recurrence.ReturnAfterPeriod
import RTS.HighDim.Recurrence.RadialOrbitalUnits
import RTS.HighDim.Recurrence.RadialShell
import RTS.HighDim.Recurrence.RadialAgainstGaussian
import RTS.HighDim.Recurrence.PeriodDispersion
import RTS.HighDim.Recurrence.FirstRecurrenceDeficit
import RTS.HighDim.Recurrence.RadialQuarticExample
import RTS.HighDim.Recurrence.RecurrenceStatements
import RTS.HighDim.ExactGradients.VarianceAtFixedStep

/-!
# HighDim: exact gradients in high dimension

* `ExactGradients`: radius and coordinates of the refreshed chain with exact gradients (34 files)
* `EnergyVariance`: the energy variance in high dimension (radial autocorrelation) (4 files)
* `MeanField`: the collective mode of a product target (8 files)
* `ProductQuartic`: the product quartic in high dimension (18 files)
* `Recurrence`: recurrence of the potential along rays of radial targets (16 files)
-/
