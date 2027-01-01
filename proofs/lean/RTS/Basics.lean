import RTS.Basics.Analysis.PartialDerivatives
import RTS.Basics.Analysis.SmoothIntegrals
import RTS.Basics.Analysis.DerivativeNorms
import RTS.Basics.Analysis.UniformOrders
import RTS.Basics.Analysis.OdeInitialValue
import RTS.Basics.Analysis.BochnerEvenFunction
import RTS.Basics.Analysis.VolterraEquation
import RTS.Basics.Analysis.ClosedFormInequalities
import RTS.Basics.Analysis.RouthHurwitzCubic
import RTS.Basics.Analysis.PowerIteration
import RTS.Basics.Gaussian.ReferenceSamplerLaws
import RTS.Basics.Gaussian.CramerRaoCore
import RTS.Basics.Gaussian.ChiSquareAdaptiveRun
import RTS.Basics.LinearChains.StableMatrices
import RTS.Basics.LinearChains.LinearChainLaw
import RTS.Basics.LinearChains.GaussianLinearChain
import RTS.Basics.LinearChains.WienerIntegral
import RTS.Basics.LinearChains.BrownianMotionExists
import RTS.Basics.LinearChains.IndependentNoiseExists
import RTS.Basics.LinearChains.StationaryChainLimits
import RTS.Basics.LinearChains.ConvergenceInProbability
import RTS.Basics.LinearChains.ObservableLimits
import RTS.Basics.MarkovChains.ReversibleChains
import RTS.Basics.MarkovChains.SquaredJumpBound
import RTS.Basics.MarkovChains.SquaredJumpSharp
import RTS.Basics.MarkovChains.StationaryRateFromSteps
import RTS.Basics.MarkovChains.ChainsFiniteDimensional
import RTS.Basics.MarkovChains.AsymptoticVarianceLimit
import RTS.Basics.Metropolis.EnergyErrorSymmetry
import RTS.Basics.Metropolis.ReversalPairedMaps
import RTS.Basics.Metropolis.PairedMapsExactness
import RTS.Basics.Metropolis.RefreshInsideTrajectory
import RTS.Basics.Metropolis.ProposalLogRatio
import RTS.Basics.Metropolis.AcceptanceOfSum

/-!
# Basics: general facts that are not about one sampler

* `Analysis`: calculus, differential equations and elementary inequalities (10 files)
* `Gaussian`: Gaussian laws, their moments, uniform directions (3 files)
* `LinearChains`: linear chains, Brownian motion and the Langevin equation on a Gaussian target (9 files)
* `MarkovChains`: drift and minorization, reversible chains, convergence of chains (6 files)
* `Metropolis`: exactness of a Metropolis test for any reversible map (6 files)
-/
