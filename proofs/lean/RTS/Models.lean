import RTS.Models.PoissonModels.ModelDefs
import RTS.Models.PoissonModels.DescentFieldPaper
import RTS.Models.PoissonModels.FamilyPathMoments
import RTS.Models.PoissonModels.FamilyNoiseShift
import RTS.Models.PoissonModels.FamilyLogDensityMoments
import RTS.Models.PoissonModels.FamilyMovedStart
import RTS.Models.PoissonModels.FamilySemigroupDerivatives
import RTS.Models.PoissonModels.FamilyBoundedForces
import RTS.Models.PoissonModels.FamilyFosterDrift
import RTS.Models.PoissonModels.FamilyOverlap
import RTS.Models.PoissonModels.FamilyHarris
import RTS.Models.PoissonModels.FamilyDecaySums
import RTS.Models.PoissonModels.FamilyOneStep
import RTS.Models.PoissonModels.SmoothLimits
import RTS.Models.PoissonModels.FamilyPoisson
import RTS.Models.PoissonModels.FamilyPoissonExamples
import RTS.Models.PoissonModels.SmoothTruncation
import RTS.Models.PoissonModels.TruncatedPotentials
import RTS.Models.PoissonModels.PotentialFamilies
import RTS.Models.PoissonModels.PotentialEnergyStep
import RTS.Models.PoissonModels.ModelTargetIntegrals
import RTS.Models.PoissonModels.PoissonUnboundedDerivatives
import RTS.Models.PoissonModels.PoissonEveryModel
import RTS.Models.PoissonModels.PoissonModelsExamples
import RTS.Models.ModelAlgorithm.ModelEnergyBalance
import RTS.Models.ModelAlgorithm.ModelDataScores
import RTS.Models.ModelAlgorithm.ModelRegion
import RTS.Models.ModelAlgorithm.ModelRegionLevel
import RTS.Models.ModelAlgorithm.CheckedRegionDrift
import RTS.Models.ModelAlgorithm.CheckedDrift
import RTS.Models.ModelAlgorithm.CheckedChain
import RTS.Models.ModelAlgorithm.ResetExpansion
import RTS.Models.ModelAlgorithm.ModelStepAlgebra
import RTS.Models.ModelAlgorithm.ModelVelocityRefresh
import RTS.Models.ModelAlgorithm.CheckedExpansion
import RTS.Models.ModelAlgorithm.CheckedStationaryLaw
import RTS.Models.ModelAlgorithm.CheckedBias
import RTS.Models.ModelAlgorithm.BiasAnyPoisson
import RTS.Models.ModelAlgorithm.CheckedAverages
import RTS.Models.ModelAlgorithm.CheckedAgainstUnchecked
import RTS.Models.ModelAlgorithm.TwoStepSizes
import RTS.Models.ModelAlgorithm.CheckedAlgorithm
import RTS.Models.ModelAlgorithm.RadiusCheck
import RTS.Models.ModelAlgorithm.ModelsTheorem
import RTS.Models.ModelAlgorithm.ModelsTwoSidedAverages
import RTS.Models.ModelAlgorithm.UncheckedAverages
import RTS.Models.ModelAlgorithm.LinearGrowthModels
import RTS.Models.ModelAlgorithm.ExponentialGrowthPosteriors
import RTS.Models.ModelAlgorithm.AlgorithmModelExamples
import RTS.Models.ModelAlgorithm.AlgorithmUnknownNoise
import RTS.Models.Posteriors.ModelTools
import RTS.Models.Posteriors.TriangularDescentField
import RTS.Models.Posteriors.TriangularBlockModels
import RTS.Models.Posteriors.PosteriorPotentials
import RTS.Models.Posteriors.NormalPriorBlocks
import RTS.Models.Posteriors.LossFunctions
import RTS.Models.Posteriors.ClassificationRobustLosses
import RTS.Models.Posteriors.ActivationFunctions
import RTS.Models.Posteriors.ConvexAndGlmModels
import RTS.Models.Posteriors.NetworkLayers
import RTS.Models.Posteriors.LayeredPosteriors
import RTS.Models.Posteriors.NeuralNetworks
import RTS.Models.Posteriors.SharedWeights
import RTS.Models.Posteriors.UnknownNoiseModels
import RTS.Models.Posteriors.UnknownNoiseField
import RTS.Models.Posteriors.UnknownNoiseRegression
import RTS.Models.Posteriors.RescaledModels
import RTS.Models.Posteriors.PosteriorScores
import RTS.Models.Posteriors.PosteriorAlgorithm
import RTS.Models.Posteriors.HierarchicalField
import RTS.Models.Posteriors.HierarchicalNonCentered
import RTS.Models.Posteriors.HierarchicalHalfNormal
import RTS.Models.Posteriors.HierarchicalCentered
import RTS.Models.Posteriors.HierarchicalUnknownNoise
import RTS.Models.Posteriors.LogScaleHalfNormal
import RTS.Models.Posteriors.FunnelNotCovered
import RTS.Models.Posteriors.FunnelLaw
import RTS.Models.Posteriors.TwoSidedAveragesExamples
import RTS.Models.Posteriors.ModelsAveragesBlocksExamples
import RTS.Models.Posteriors.ModelsWithDescentField

/-!
# Models: regression, networks and hierarchical models

* `PoissonModels`: models with a descent field and their Poisson equation (24 files)
* `ModelAlgorithm`: the algorithm on general models, with and without a check (26 files)
* `Posteriors`: regression, networks and hierarchical models as instances (30 files)
-/
