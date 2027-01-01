import RTS.Adjusted.Exactness.AdjustedKernel
import RTS.Adjusted.Exactness.ExactnessInstances
import RTS.Adjusted.Exactness.FullPartialRefresh
import RTS.Adjusted.Exactness.TestedPathWithRefreshes
import RTS.Adjusted.Exactness.WindowsAndTrees
import RTS.Adjusted.Exactness.DoublingAlgorithm
import RTS.Adjusted.Jitter.JitterAutocorrelation
import RTS.Adjusted.RadialLimit.RadialStepNoise
import RTS.Adjusted.RadialLimit.TaggedCoordinate
import RTS.Adjusted.RadialLimit.AdjustedLimitKernel
import RTS.Adjusted.RadialLimit.AdjustedLimitConvergence
import RTS.Adjusted.RadialLimit.AdjustedLimitChain
import RTS.Adjusted.FarStarts.FarTrajectories
import RTS.Adjusted.FarStarts.FarEnergyErrors
import RTS.Adjusted.FarStarts.FarListRuns
import RTS.Adjusted.FarStarts.FarRandomLists
import RTS.Adjusted.FarStarts.FarAdjustedChain
import RTS.Adjusted.FarStarts.FarStartStatements
import RTS.Adjusted.FarStarts.FarAcceptanceRates
import RTS.Adjusted.FarStarts.KdkDriftMinorization
import RTS.Adjusted.FarStarts.KdkErgodicCases
import RTS.Adjusted.FarStarts.KdkAdjustedErgodic
import RTS.Adjusted.FarStarts.KdkFarTrajectories
import RTS.Adjusted.FarStarts.KdkErgodicity
import RTS.Adjusted.FarStarts.CommonPartEveryLength
import RTS.Adjusted.FarStarts.RandomListInvariance
import RTS.Adjusted.FarStarts.CommonPartShort
import RTS.Adjusted.OffShell.OffShellPlane
import RTS.Adjusted.OffShell.OffShellEnergy
import RTS.Adjusted.OffShell.TurningPointFlow
import RTS.Adjusted.OffShell.OffShellSign
import RTS.Adjusted.OffShell.OffShellJointLimit
import RTS.Adjusted.OffShell.OffShellCompositions
import RTS.Adjusted.OffShell.OffShellRandomSteps
import RTS.Adjusted.OffShell.OffShellAdjustedChain
import RTS.Adjusted.OffShell.FollowLimitUntilRejection
import RTS.Adjusted.OffShell.OffShellLimitPath
import RTS.Adjusted.OffShell.AdjustedChainFromMode
import RTS.Adjusted.OffShell.QuarterTurnsFromMode
import RTS.Adjusted.OffShell.UntestedReachShell
import RTS.Adjusted.OffShell.OffShellSchemes
import RTS.Adjusted.OffShell.BlockConstants
import RTS.Adjusted.NoisyTests.NoisyTestChain
import RTS.Adjusted.NoisyTests.PenaltyTest
import RTS.Adjusted.NoisyTests.PenaltyEveryProposal
import RTS.Adjusted.NoisyTests.AnyNoisyRule
import RTS.Adjusted.NoisyTests.PenaltyExample
import RTS.Adjusted.NoisyTests.SequentialInformation
import RTS.Adjusted.NoisyTests.SequentialPair
import RTS.Adjusted.NoisyTests.SequentialBound
import RTS.Adjusted.NoisyTests.SequentialChain
import RTS.Adjusted.NoisyTests.SequentialGaussian
import RTS.Adjusted.NoisyTests.SequentialExample
import RTS.Adjusted.NoisyTests.SequentialConstantSharp
import RTS.Adjusted.NoisyTests.SequentialTwoValues
import RTS.Adjusted.NoisyTests.WhitenedNumbers
import RTS.Adjusted.NoisyTests.WhitenedTests
import RTS.Adjusted.NoisyTests.WhitenedCost
import RTS.Adjusted.NoisyTests.WhitenedInformation
import RTS.Adjusted.NoisyTests.WhitenedSequential
import RTS.Adjusted.NoisyTests.WhitenedEither
import RTS.Adjusted.NoisyTests.WhitenedExample
import RTS.Adjusted.NoisyTests.NoisyTreesFloor
import RTS.Adjusted.NoisyTests.PenaltyAnisotropicNoise
import RTS.Adjusted.NoisyTests.CostBoundExamples
import RTS.Adjusted.NoisyTests.PenaltyConstant
import RTS.Adjusted.AdjustedRemarks.QuarterTurnRemarks
import RTS.Adjusted.AdjustedRemarks.FixedHorizonResonance
import RTS.Adjusted.AdjustedRemarks.MeanAcceptanceRemark
import RTS.Adjusted.GeneralAcceptance.AcceptanceDefs
import RTS.Adjusted.GeneralAcceptance.AcceptanceTargetFamilies
import RTS.Adjusted.GeneralAcceptance.AcceptanceRidge
import RTS.Adjusted.GeneralAcceptance.FrobeniusNorm
import RTS.Adjusted.GeneralAcceptance.KickDerivative
import RTS.Adjusted.GeneralAcceptance.KickRadialPart
import RTS.Adjusted.GeneralAcceptance.MidpointScoreLaw
import RTS.Adjusted.GeneralAcceptance.OneStepRejection
import RTS.Adjusted.GeneralAcceptance.MidpointSumInequalities
import RTS.Adjusted.GeneralAcceptance.TrajectoryRejection
import RTS.Adjusted.GeneralAcceptance.StepFromMidpoint
import RTS.Adjusted.GeneralAcceptance.RejectionAtMidpoint
import RTS.Adjusted.GeneralAcceptance.DirectionGradients
import RTS.Adjusted.GeneralAcceptance.MidpointKeyEstimate
import RTS.Adjusted.GeneralAcceptance.ScoreSecondDifference
import RTS.Adjusted.GeneralAcceptance.SphereCalculus
import RTS.Adjusted.GeneralAcceptance.SphereExtension
import RTS.Adjusted.GeneralAcceptance.GaussianPoincare
import RTS.Adjusted.GeneralAcceptance.RejectionTelescoping
import RTS.Adjusted.GeneralAcceptance.WarmStartRayTracer
import RTS.Adjusted.GeneralAcceptance.RejectionExamples
import RTS.Adjusted.GeneralAcceptance.WarmStartUntested
import RTS.Adjusted.GeneralAcceptance.RejectionOverSegments
import RTS.Adjusted.GeneralAcceptance.WarmStartRejections
import RTS.Adjusted.GeneralAcceptance.AcceptanceGeneralTargets
import RTS.Adjusted.GeneralAcceptance.AcceptanceFromPotential
import RTS.Adjusted.GeneralAcceptance.AcceptanceCorollaries
import RTS.Adjusted.GeneralAcceptance.AcceptanceNormalLimit
import RTS.Adjusted.GeneralAcceptance.RejectionAtMidpointNormal
import RTS.Adjusted.GeneralAcceptance.AcceptanceWarmStart
import RTS.Adjusted.GeneralAcceptance.AcceptanceWarmRefreshed
import RTS.Adjusted.Exactness.MeanOverDependentInputs
import RTS.Adjusted.Exactness.ReversedInputs
import RTS.Adjusted.Exactness.TestedPathDependentErrors
import RTS.Adjusted.GeneralAcceptance.RidgeLinearTerm
import RTS.Adjusted.RadialLimit.JointLimitOfEnergyError
import RTS.Adjusted.RadialLimit.LimitOfTheTestedChain
import RTS.Adjusted.RadialLimit.TrajectoryWithAnyLength

/-!
# Adjusted: Metropolis tests, trees, acceptance

* `Exactness`: the adjusted chain, refreshes, windows and doubling trees as Markov kernels (9 files)
* `Jitter`: the autocorrelation of `x²` under random trajectory angles (1 file)
* `RadialLimit`: the limit chain of the radius for the adjusted samplers (8 files)
* `FarStarts`: starts far from the mode and geometric ergodicity with a first KDK step (15 files)
* `OffShell`: starts off the typical shell, and the noise constant of random splittings (15 files)
* `NoisyTests`: accept tests on a noisy log ratio (24 files)
* `AdjustedRemarks`: a coordinate along the flow, resonances, and the mean acceptance rate (3 files)
* `GeneralAcceptance`: the acceptance rate on general targets (32 files)
-/
