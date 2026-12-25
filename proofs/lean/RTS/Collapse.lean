import RTS.Collapse.LimitProcess.GeneratorCovarianceForm
import RTS.Collapse.LimitProcess.GeneratorFieldForm
import RTS.Collapse.LimitProcess.EulerSchemes
import RTS.Collapse.LimitProcess.PhaseSpaceSchemes
import RTS.Collapse.LimitProcess.NoisyStepScheme
import RTS.Collapse.LimitProcess.TwoSchemesCompared
import RTS.Collapse.LimitProcess.EulerStepSizes
import RTS.Collapse.LimitProcess.ChainComparison
import RTS.Collapse.LimitProcess.FiniteDimensionalLaws
import RTS.Collapse.LimitProcess.LimitSemigroup
import RTS.Collapse.LimitProcess.LimitSemigroupKernels
import RTS.Collapse.LimitProcess.SemigroupGenerator
import RTS.Collapse.LimitProcess.NoisyChainSemigroup
import RTS.Collapse.LimitProcess.LimitInvariantLaws
import RTS.Collapse.LimitProcess.UniformPreservingKick
import RTS.Collapse.LimitProcess.ExactDirectionalScheme
import RTS.Collapse.LimitProcess.DirectionalThermostatLimit
import RTS.Collapse.LimitProcess.DirectionalOneLaw
import RTS.Collapse.LimitProcess.ThermostatOnCollapsedSet
import RTS.Collapse.IsotropicNoise.StateNoiseFriction
import RTS.Collapse.IsotropicNoise.SphericalDiffusion
import RTS.Collapse.IsotropicNoise.IsotropicGenerator
import RTS.Collapse.IsotropicNoise.IsotropicUniqueLaw
import RTS.Collapse.IsotropicNoise.DensityLawUnique
import RTS.Collapse.IsotropicNoise.DensityUniqueness
import RTS.Collapse.IsotropicNoise.AnnihilatedDensityConstant
import RTS.Collapse.IsotropicNoise.ManifoldUniqueness
import RTS.Collapse.LowRankNoise.RankKCollapse
import RTS.Collapse.LowRankNoise.CollapseLimitSemigroup
import RTS.Collapse.LowRankNoise.CollapseLimitAdditions
import RTS.Collapse.LowRankNoise.CollapsedLaw
import RTS.Collapse.LowRankNoise.StationaryOnManifold
import RTS.Collapse.LowRankNoise.TransverseCollapse
import RTS.Collapse.LowRankNoise.TransverseModes
import RTS.Collapse.LowRankNoise.TransverseMoments
import RTS.Collapse.RankTwoThree.SecondOrderCalculus
import RTS.Collapse.RankTwoThree.OneSidedTestFunctions
import RTS.Collapse.RankTwoThree.VanishingErrorTests
import RTS.Collapse.RankTwoThree.GeneratorOnPosition
import RTS.Collapse.RankTwoThree.RankThreeInequality
import RTS.Collapse.RankTwoThree.RankThreeTestFunction
import RTS.Collapse.RankTwoThree.CollapseRankThree
import RTS.Collapse.RankTwoThree.CollapseRankThreeSemigroup
import RTS.Collapse.RankTwoThree.CollapseGaussianFactors
import RTS.Collapse.RankTwoThree.StrongScoreInequalities
import RTS.Collapse.RankTwoThree.StrongScoreFactors
import RTS.Collapse.RankTwoThree.StrongScoreGenerator
import RTS.Collapse.RankTwoThree.StrongScoreFunctions
import RTS.Collapse.RankTwoThree.StrongScoreCombined
import RTS.Collapse.RankTwoThree.StrongScoreWeight
import RTS.Collapse.RankTwoThree.StrongScoreNullPart
import RTS.Collapse.RankTwoThree.StrongScoreTestInequality
import RTS.Collapse.RankTwoThree.StrongScoreModel
import RTS.Collapse.RankTwoThree.StrongScoreBoundedTest
import RTS.Collapse.RankTwoThree.StrongScoreCollapse
import RTS.Collapse.RankTwoThree.StrongScoreSemigroup
import RTS.Collapse.RankTwoThree.RankTwoInequalities
import RTS.Collapse.RankTwoThree.RankTwoQuadratics
import RTS.Collapse.RankTwoThree.RankTwoTestFunction
import RTS.Collapse.RankTwoThree.CollapseRankTwo
import RTS.Collapse.RankTwoThree.CollapseRankTwoSemigroup
import RTS.Collapse.UnitSpeed.UnitSpeedThermostat
import RTS.Collapse.UnitSpeed.UnitSpeedMatrixStep
import RTS.Collapse.UnitSpeed.UnitSpeedLinearPart
import RTS.Collapse.UnitSpeed.RefreshDensity
import RTS.Collapse.UnitSpeed.RefreshDomination
import RTS.Collapse.UnitSpeed.UnitSpeedPair
import RTS.Collapse.UnitSpeed.UnitSpeedSingleDirections
import RTS.Collapse.UnitSpeed.UnitSpeedCoupling
import RTS.Collapse.UnitSpeed.UnitSpeedExistence
import RTS.Collapse.UnitSpeed.UnitSpeedDensity
import RTS.Collapse.UnitSpeed.EntropyAverageBound
import RTS.Collapse.UnitSpeed.UnitSpeedFieldNoise
import RTS.Collapse.UnitSpeed.EntropyArbitraryKernel

/-!
# Collapse: noise of low rank: the small-step limit and the collapse

* `LimitProcess`: the small-step limit under anisotropic noise and its invariant laws (19 files)
* `IsotropicNoise`: isotropic noise: one invariant law (8 files)
* `LowRankNoise`: the invariant manifold under noise of low rank, uniqueness for isotropic noise (8 files)
* `RankTwoThree`: collapse at rank two, rank three and for unbounded scores (26 files)
* `UnitSpeed`: the directional thermostat with constant speed at finite steps (13 files)
-/
