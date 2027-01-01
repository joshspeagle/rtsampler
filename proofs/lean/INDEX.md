# Index of the archive

Every file with its first heading. The third column is the former name of the file, which is also its namespace unless a namespace is given. A file without a former name is quoted by its own name, and the files of the folder `Paper` have the keys that the ledgers use.

## Paper

The numbered statements of the two papers, each in a file with its text, its definitions and all differences between the text and the formal statement. Start here.

### Thermostat: statements of "A Directional Thermostat for Mini-Batch Posterior Sampling"

| file | content | key |
|---|---|---|
| [Thermostat](RTS/Paper/Thermostat.lean) | The statements of "A Directional Thermostat for Mini-Batch Posterior Sampling": list of the statements | |
| [Algorithm](RTS/Paper/Thermostat/Algorithm.lean) | The algorithm (`alg:thermostat`, Algorithm 1) | `ThermoAlgorithm`, namespace `RTS.Paper.Thermostat` |
| [OneFriction](RTS/Paper/Thermostat/OneFriction.lean) | Scalar friction yields anisotropic variances (`prop:one-friction`, Proposition 1) | `ThermoOneFriction`, namespace `RTS.Paper.Thermostat` |
| [Refresh](RTS/Paper/Thermostat/Refresh.lean) | Matched directional noise acts as a velocity refresh (`prop:refresh`, Proposition 2) | `ThermoRefresh`, namespace `RTS.Paper.Thermostat` |
| [Halves](RTS/Paper/Thermostat/Halves.lean) | The two halves of a batch (`prop:halves`, Proposition 3) and the damping matrix | `ThermoHalves`, namespace `RTS.Paper.Thermostat` |
| [SkewedErrors](RTS/Paper/Thermostat/SkewedErrors.lean) | The mean of a kick (from the text of `sec:thermostat`, with `prop:s-skewed`(i) of the Online Supplement) | `ThermoSkewedErrors`, namespace `RTS.Paper.Thermostat` |
| [Table](RTS/Paper/Thermostat/Table.lean) | The models of Table 2 (`tab:models`, upper part) | `ThermoTable`, namespace `RTS.Paper.Thermostat` |
| [Bias](RTS/Paper/Thermostat/Bias.lean) | Theorem 4 (`thm:bias`): second-order weak error | `ThermoBias`, namespace `RTS.Paper.Thermostat` |
| [Epochs](RTS/Paper/Thermostat/Epochs.lean) | Shuffled-epoch duality (`prop:epochs`, Proposition 5) | `ThermoEpochs`, namespace `RTS.Paper.Thermostat` |
| [StepRule](RTS/Paper/Thermostat/StepRule.lean) | Finite-step variance guarantee (`thm:rule`, Theorem 6) | `ThermoStepRule`, namespace `RTS.Paper.Thermostat` |
| [AutomaticStep](RTS/Paper/Thermostat/AutomaticStep.lean) | Finite-sample automatic step guarantee (`thm:automatic`, Theorem 7, with Algorithm 2, `alg:step`) | `ThermoAutomaticStep`, namespace `RTS.Paper.Thermostat` |
| [ManyData](RTS/Paper/Thermostat/ManyData.lean) | Large-sample variance guarantee (`thm:many`, Theorem 8) | `ThermoManyData`, namespace `RTS.Paper.Thermostat` |
| [Price](RTS/Paper/Thermostat/Price.lean) | Minimax information lower bound (`thm:price`, Theorem 9) | `ThermoPrice`, namespace `RTS.Paper.Thermostat` |
| [Cost](RTS/Paper/Thermostat/Cost.lean) | Gradient cost of the directional thermostat (`thm:cost`, Theorem 10) | `ThermoCost`, namespace `RTS.Paper.Thermostat` |
| [Coefficient](RTS/Paper/Thermostat/Coefficient.lean) | Theorem 11 (`thm:coefficient`): explicit second-order bias coefficient | `ThermoCoefficient`, namespace `RTS.Paper.Thermostat` |
| [OneParameter](RTS/Paper/Thermostat/OneParameter.lean) | The size of the bias, and one parameter among many (`thm:s-size`, `prop:many`, statements of the Online Supplement) | `ThermoOneParameter`, namespace `RTS.Paper.Thermostat` |
| [EpochChain](RTS/Paper/Thermostat/EpochChain.lean) | Epochs that pass through the data in a random order | `ThermoEpochChain`, namespace `RTS.Paper.Thermostat` |
| [EpochHeat](RTS/Paper/Thermostat/EpochHeat.lean) | The heat that shuffled epochs retain | `ThermoEpochHeat`, namespace `RTS.Paper.Thermostat` |
| [Lemmas](RTS/Paper/Thermostat/Lemmas.lean) | Lemmas for the proofs of the front files | `ThermoLemmas`, namespace `RTS.Paper.Thermostat` |
| [NormalMoments](RTS/Paper/Thermostat/NormalMoments.lean) | The mean and the covariance of the states on a normal posterior | `ThermoNormalMoments`, namespace `RTS.Paper.Thermostat` |
| [NormalPosterior](RTS/Paper/Thermostat/NormalPosterior.lean) | The algorithm on a normal posterior | `ThermoNormalPosterior`, namespace `RTS.Paper.Thermostat` |
| [Posterior](RTS/Paper/Thermostat/Posterior.lean) | The posterior and the estimates of the score | `ThermoPosterior`, namespace `RTS.Paper.Thermostat` |
| [SmoothPosterior](RTS/Paper/Thermostat/SmoothPosterior.lean) | The assumptions of the appendix `app:bias` | `ThermoSmoothPosterior`, namespace `RTS.Paper.Thermostat` |
| [StationaryLaw](RTS/Paper/Thermostat/StationaryLaw.lean) | Stationary distributions and bias: common definitions of the statements in `sec:bias` and `app:bias` | `ThermoStationaryLaw`, namespace `RTS.Paper.Thermostat` |
| [AnyErrors](RTS/Paper/Thermostat/AnyErrors.lean) | Normal posteriors and errors with any law: Algorithm 1 in the form of the archive | `ThermoAnyErrors`, namespace `RTS.Paper.Thermostat` |
| [Calibration](RTS/Paper/Thermostat/Calibration.lean) | The conclusion of the step rule (`thm:rule`, `thm:automatic`) | `ThermoCalibration`, namespace `RTS.Paper.Thermostat` |
| [MeanEigenvalues](RTS/Paper/Thermostat/MeanEigenvalues.lean) | The numbers `E λ̄` and `E max {λ₁ - 3/2, 0}` for errors with any law | `ThermoMeanEigenvalues`, namespace `RTS.Paper.Thermostat` |
| [SafeForms](RTS/Paper/Thermostat/SafeForms.lean) | The condition of the automatic step as inequalities between quadratic forms | `ThermoSafeForms`, namespace `RTS.Paper.Thermostat` |
| [ScalarFrictionLimit](RTS/Paper/Thermostat/ScalarFrictionLimit.lean) | The limits of SGHMC with a scalar friction (`prop:one-friction`, Proposition 1) | `ThermoScalarFrictionLimit`, namespace `RTS.Paper.Thermostat` |
| [BiasField](RTS/Paper/Thermostat/BiasField.lean) | The field that determines the coefficient of the bias (`thm:bias`, `thm:coefficient`) | `ThermoBiasField`, namespace `RTS.Paper.Thermostat` |
| [CostAnyErrors](RTS/Paper/Thermostat/CostAnyErrors.lean) | The sum of the positions of Algorithm 1 for errors with any law (`thm:cost`) | `ThermoCostAnyErrors`, namespace `RTS.Paper.Thermostat` |
| [AutomaticStepExample](RTS/Paper/Thermostat/AutomaticStepExample.lean) | The automatic step in an example (for `thm:automatic`) | `ThermoAutomaticStepExample`, namespace `RTS.Paper.Thermostat` |
| [EpochBias](RTS/Paper/Thermostat/EpochBias.lean) | The bias on shuffled epochs: definitions, and the chains of the archive (for `prop:epochs`) | `ThermoEpochBias`, namespace `RTS.Paper.Thermostat` |
| [WarmUpNumbers](RTS/Paper/Thermostat/WarmUpNumbers.lean) | The numbers that Algorithm 2 measures on one batch (for `thm:s-automatic`, parts (iii) and (iv)) | `ThermoWarmUpNumbers`, namespace `RTS.Paper.Thermostat` |
| [WarmUpRisk](RTS/Paper/Thermostat/WarmUpRisk.lean) | How often the automatic step is too long or too short (`thm:s-automatic`, parts (iii) and (iv)) | `ThermoWarmUpRisk`, namespace `RTS.Paper.Thermostat` |

### RayTracer: statements of "Why Constant-Speed Samplers Tolerate Gradient Noise, and When They Do Not"

| file | content | key |
|---|---|---|
| [RayTracer](RTS/Paper/RayTracer.lean) | The statements of "Why Constant-Speed Samplers Tolerate Gradient Noise, and When They Do Not": list of the statements | |
| [Algorithm](RTS/Paper/RayTracer/Algorithm.lean) | The algorithm (`alg:raytracer`, Algorithm 1) | `RayAlgorithm`, namespace `RTS.Paper.RayTracer` |
| [Step](RTS/Paper/RayTracer/Step.lean) | One-step reversibility and volume Jacobian (`prop:step`, Proposition 1) | `RayStep`, namespace `RTS.Paper.RayTracer` |
| [WeakNoise](RTS/Paper/RayTracer/WeakNoise.lean) | Weak-noise tempering (`thm:weak`, Theorem 2) | `RayWeakNoise`, namespace `RTS.Paper.RayTracer` |
| [OtherSamplers](RTS/Paper/RayTracer/OtherSamplers.lean) | Variable-norm samplers (`prop:others`, Proposition 3) | `RayOtherSamplers`, namespace `RTS.Paper.RayTracer` |
| [StrongNoise](RTS/Paper/RayTracer/StrongNoise.lean) | Strong-noise Langevin limit (`thm:strong`, Theorem 4) | `RayStrongNoise`, namespace `RTS.Paper.RayTracer` |
| [Times](RTS/Paper/RayTracer/Times.lean) | Variance and autocorrelation times (`prop:times`, Proposition 5) | `RayTimes`, namespace `RTS.Paper.RayTracer` |
| [Refreshes](RTS/Paper/RayTracer/Refreshes.lean) | Optimal partial refreshment (`prop:refreshes`, Proposition 6) | `RayRefreshes`, namespace `RTS.Paper.RayTracer` |
| [Floor](RTS/Paper/RayTracer/Floor.lean) | Minimax oracle lower bound (`thm:floor`, Theorem 7) | `RayFloor`, namespace `RTS.Paper.RayTracer` |
| [Temperatures](RTS/Paper/RayTracer/Temperatures.lean) | Directional temperatures (`prop:temperatures`, Proposition 8) | `RayTemperatures`, namespace `RTS.Paper.RayTracer` |
| [Collapse](RTS/Paper/RayTracer/Collapse.lean) | Subspace collapse (`thm:collapse`, Theorem 9) | `RayCollapse`, namespace `RTS.Paper.RayTracer` |
| [Test](RTS/Paper/RayTracer/Test.lean) | Metropolis adjustment with full gradients (`thm:test`, Theorem 11) | `RayTest`, namespace `RTS.Paper.RayTracer` |
| [BatchTest](RTS/Paper/RayTracer/BatchTest.lean) | Mini-batch Metropolis bound (`prop:batch-test`, Proposition 12) | `RayBatchTest`, namespace `RTS.Paper.RayTracer` |
| [NoiseByPosition](RTS/Paper/RayTracer/NoiseByPosition.lean) | State-dependent noise (`prop:position`, Proposition 10) | `RayNoiseByPosition`, namespace `RTS.Paper.RayTracer` |
| [LongRuns](RTS/Paper/RayTracer/LongRuns.lean) | Averages over long runs for functions with several values (`thm:s-strong`(iii), a statement of the Online Supplement) | `RayLongRuns`, namespace `RTS.Paper.RayTracer.LongRuns` |
| [RefreshCorrelations](RTS/Paper/RayTracer/RefreshCorrelations.lean) | Autocorrelations at the full refreshes (`thm:s-refreshes`(ii), a statement of the Online Supplement) | `RayRefreshCorrelations`, namespace `RTS.Paper.RayTracer` |
| [FullRefreshes](RTS/Paper/RayTracer/FullRefreshes.lean) | Full refreshes (`prop:s-full-refreshes`, a statement of the Online Supplement) | `RayFullRefreshes`, namespace `RTS.Paper.RayTracer` |
| [StartAtMode](RTS/Paper/RayTracer/StartAtMode.lean) | A start at the mode (`prop:s-start`, a statement of the Online Supplement) | `RayStartAtMode`, namespace `RTS.Paper.RayTracer` |
| [StepBias](RTS/Paper/RayTracer/StepBias.lean) | The bias of the steps for unequal curvatures (`prop:f-unequal-steps`, a statement of the Online Supplement) | `RayStepBias`, namespace `RTS.Paper.RayTracer` |
| [Endpoints](RTS/Paper/RayTracer/Endpoints.lean) | The positions at full refreshes | `RayEndpoints`, namespace `RTS.Paper.RayTracer` |
| [Lemmas](RTS/Paper/RayTracer/Lemmas.lean) | Lemmas for the proofs of the front files | `RayLemmas`, namespace `RTS.Paper.RayTracer` |
| [Process](RTS/Paper/RayTracer/Process.lean) | Convergence of a chain to a process | `RayProcess`, namespace `RTS.Paper.RayTracer` |
| [RefreshUnique](RTS/Paper/RayTracer/RefreshUnique.lean) | One stationary distribution at the full refreshes (a step of the proof of `thm:s-refreshes`(ii) in the Online Supplement) | `RayRefreshUnique`, namespace `RTS.Paper.RayTracer.RefreshUnique` |
| [TimesLimit](RTS/Paper/RayTracer/TimesLimit.lean) | The autocorrelation times for `D → ∞` and then `h → 0` | `RayTimesLimit`, namespace `RTS.Paper.RayTracer.PaperRefresh` |
| [CollapseTime](RTS/Paper/RayTracer/CollapseTime.lean) | How long the noiseless directions keep a velocity (`thm:collapse`(iii)) | `RayCollapseTime`, namespace `RTS.Paper.RayTracer` |
| [PositionLimit](RTS/Paper/RayTracer/PositionLimit.lean) | The limit of small steps for errors that depend on the position | `RayPositionLimit`, namespace `RTS.Paper.RayTracer` |
| [TemperatureLaw](RTS/Paper/RayTracer/TemperatureLaw.lean) | The normal law of a coordinate at a fixed step | `RayTemperatureLaw`, namespace `RTS.Paper.RayTracer` |
| [UnboundedNoise](RTS/Paper/RayTracer/UnboundedNoise.lean) | Unbounded noise levels (`prop:f-unbounded`(ii), a statement of the Online Supplement) | `RayUnboundedNoise`, namespace `RTS.Paper.RayTracer` |

## Basics

General facts that are not about one sampler.

### Analysis: calculus, differential equations and elementary inequalities

| file | content | former name |
|---|---|---|
| [PartialDerivatives](RTS/Basics/Analysis/PartialDerivatives.lean) | Derivatives of functions of two real variables by their partial derivatives | `PlaneCalc`, namespace `RTS` |
| [SmoothIntegrals](RTS/Basics/Analysis/SmoothIntegrals.lean) | Smooth integrals and smooth limits (paper: `lem:poisson`) | `SmoothTools` |
| [DerivativeNorms](RTS/Basics/Analysis/DerivativeNorms.lean) | The sum of the norms of the first `k` derivatives at a point (paper: `lem:poisson`) | `DerivNorm` |
| [UniformOrders](RTS/Basics/Analysis/UniformOrders.lean) | Uniform order estimates | `Scale`, namespace `RTS` |
| [OdeInitialValue](RTS/Basics/Analysis/OdeInitialValue.lean) | Differential equations: linear equations, and derivatives in the initial value | `FlowDiff` |
| [VolterraEquation](RTS/Basics/Analysis/VolterraEquation.lean) | A linear Volterra equation of the second kind (paper: `res:mean-field`) | `MeanVolterra` |
| [PowerIteration](RTS/Basics/Analysis/PowerIteration.lean) | Power iteration (paper: `lem:power`) | `PowerIter` |

### Gaussian: Gaussian laws, their moments, uniform directions

| file | content | former name |
|---|---|---|
| [ReferenceSamplerLaws](RTS/Basics/Gaussian/ReferenceSamplerLaws.lean) | Exact laws of noisy ULA and HMC, and the stability of SGHMC (paper: `thm:ula`, `thm:hmc`, `prop:sghmc`) | `Reference` |
| [CramerRaoCore](RTS/Basics/Gaussian/CramerRaoCore.lean) | Core of the sequential Cramér-Rao bound (paper: `prop:cramer-rao`) | `CramerRao`, namespace `RTS` |
| [ChiSquareAdaptiveRun](RTS/Basics/Gaussian/ChiSquareAdaptiveRun.lean) | Estimates for the chi-square information (paper: `lem:chi2`, `prop:cramer-rao`) | `ChiSquare`, namespace `RTS` |

### LinearChains: linear chains, Brownian motion and the Langevin equation on a Gaussian target

| file | content | former name |
|---|---|---|
| [StableMatrices](RTS/Basics/LinearChains/StableMatrices.lean) | Stable linear chains and flows | `StableFlow` |
| [LinearChainLaw](RTS/Basics/LinearChains/LinearChainLaw.lean) | The stationary law of a stable linear chain | `LinearLaw` |
| [GaussianLinearChain](RTS/Basics/LinearChains/GaussianLinearChain.lean) | A linear chain with Gaussian noise (paper: `e:limitchain`, `thm:limit`) | `LinChain` |
| [WienerIntegral](RTS/Basics/LinearChains/WienerIntegral.lean) | Integrals of smooth functions against Brownian motion | `WienerIntegral` |
| [BrownianMotionExists](RTS/Basics/LinearChains/BrownianMotionExists.lean) | A real Brownian motion exists | `BrownianExists` |
| [StationaryChainLimits](RTS/Basics/LinearChains/StationaryChainLimits.lean) | Limits of stationary chains in growing dimension (paper: `thm:limit`(i)) | `CoordPath` |
| [ConvergenceInProbability](RTS/Basics/LinearChains/ConvergenceInProbability.lean) | Convergence to zero in probability and tightness along a family of probability spaces | `CoordProb` |
| [ObservableLimits](RTS/Basics/LinearChains/ObservableLimits.lean) | The limit theorem for observables of stationary chains (paper: `thm:limit`(i)) | `CoordWeak` |

### MarkovChains: drift and minorization, reversible chains, convergence of chains

| file | content | former name |
|---|---|---|
| [ReversibleChains](RTS/Basics/MarkovChains/ReversibleChains.lean) | Reversible chains on `L²(π)` and the squared-jump bound (paper: `lem:ess`) | `ReversibleChain` |
| [SquaredJumpBound](RTS/Basics/MarkovChains/SquaredJumpBound.lean) | Effective samples from the squared jump (paper: `lem:ess`) | `SquaredJump` |
| [SquaredJumpSharp](RTS/Basics/MarkovChains/SquaredJumpSharp.lean) | Stationary chains exist, and the bound of `lem:ess` is attained (paper: `lem:ess` and the sentence after `prop:any-rule`) | `EssSharp` |
| [StationaryRateFromSteps](RTS/Basics/MarkovChains/StationaryRateFromSteps.lean) | From one-step estimates to stationary laws | `StationaryRate` |
| [ChainsFiniteDimensional](RTS/Basics/MarkovChains/ChainsFiniteDimensional.lean) | Convergence of Markov chains in finite-dimensional distributions (a tool for `res:radial-chain`) | `LargeFeller` |
| [AsymptoticVarianceLimit](RTS/Basics/MarkovChains/AsymptoticVarianceLimit.lean) | The asymptotic variance of a reversible chain exists (paper: `prop:s-batch-test`, part (ii)) | `VarianceLimit` |

### Metropolis: exactness of a Metropolis test for any reversible map

| file | content | former name |
|---|---|---|
| [EnergyErrorSymmetry](RTS/Basics/Metropolis/EnergyErrorSymmetry.lean) | Energy-error symmetry and exactness of the adjusted chain | `Involution`, namespace `RTS` |
| [ReversalPairedMaps](RTS/Basics/Metropolis/ReversalPairedMaps.lean) | Exactness with random batches (paper: `thm:exactness`) | `Batches`, namespace `RTS` |
| [PairedMapsExactness](RTS/Basics/Metropolis/PairedMapsExactness.lean) | Elementary moves, and random segments in a tested path (paper: `thm:general`) | `General`, namespace `RTS` |
| [RefreshInsideTrajectory](RTS/Basics/Metropolis/RefreshInsideTrajectory.lean) | Tested trajectories with refreshes inside (paper: `thm:refresh`) | `Refresh`, namespace `RTS` |
| [ProposalLogRatio](RTS/Basics/Metropolis/ProposalLogRatio.lean) | The log ratio of a proposed pair, for every target and every proposal kernel | `LogRatio` |
| [AcceptanceOfSum](RTS/Basics/Metropolis/AcceptanceOfSum.lean) | Acceptance of a sum (paper: `lem:fluct`) | `Acceptance` |

## Dynamics

One kick, one step, the flow; energy error on Gaussian and product targets.

### Step: the kick, one step of the ray tracer and its reversal

| file | content | former name |
|---|---|---|
| [ExactKick](RTS/Dynamics/Step/ExactKick.lean) | The exact hyperbolic kick (paper: `prop:step`(ii), `thm:kick`) | `Kick`, namespace `RTS` |
| [KickAngles](RTS/Dynamics/Step/KickAngles.lean) | Smoothness of the kick (paper: `thm:kick`) | `KickMore` |
| [KickEquation](RTS/Dynamics/Step/KickEquation.lean) | The kick as the solution of its equation (paper: `prop:step`(ii), `thm:kick`(i), (iv)) | `KickSolve` |
| [KickJacobian](RTS/Dynamics/Step/KickJacobian.lean) | The Jacobian of the kick on the sphere (paper: `thm:kick`(iii)) | `SphereKick`, namespace `RTS` |
| [RayTracer](RTS/Dynamics/Step/RayTracer.lean) | The ray tracer satisfies the conditions of the exactness theorem | `Sampler` |
| [StepInPlane](RTS/Dynamics/Step/StepInPlane.lean) | One exact step in the plane (paper: `lem:apx-reduced`) | `PlanarStep` |
| [NoisyStep](RTS/Dynamics/Step/NoisyStep.lean) | One noisy step of the sampler on `N(0, I_D)` (paper: `lem:apx-reduced`) | `NoisyStep` |
| [LyapunovDissipation](RTS/Dynamics/Step/LyapunovDissipation.lean) | Dissipation of the Lyapunov function (paper: `lem:apx-flow`) | `Lyapunov`, namespace `RTS` |
| [LyapunovOneStep](RTS/Dynamics/Step/LyapunovOneStep.lean) | One-step decrease of the Lyapunov function (paper: `lem:apx-lyap`) | `LyapunovStep` |
| [TurnTaylorBounds](RTS/Dynamics/Step/TurnTaylorBounds.lean) | Taylor bounds for the turn with sharp constants | namespace `RTS.TurnTaylorBounds` |
| [TurnAngle](RTS/Dynamics/Step/TurnAngle.lean) | The angle of a turn (paper: text after `eq:turn`) | `TurnAngle` |

### Flow: the flow of the ray tracer, invariance, radial targets

| file | content | former name |
|---|---|---|
| [FlowMap](RTS/Dynamics/Flow/FlowMap.lean) | The flow of the ray tracer (paper: `prop:step`(i), `thm:invariance`(ii)) | `FlowMap` |
| [FlowInvariance](RTS/Dynamics/Flow/FlowInvariance.lean) | The flow preserves the target (paper: `prop:step`(i), `thm:invariance`(iii), `thm:jacobian`(ii)) | `FlowInvariance` |
| [BendingConstant](RTS/Dynamics/Flow/BendingConstant.lean) | The bending constant is fixed by the target (paper: section 2, `thm:invariance`) | `FlowUnique` |
| [FlowReversalGaussian](RTS/Dynamics/Flow/FlowReversalGaussian.lean) | The score and the field of the flow on the Gaussian | `FlowVarW` |
| [StepsToFlow](RTS/Dynamics/Flow/StepsToFlow.lean) | Splitting steps converge to the flow (paper: `prop:step`, `thm:invariance`) | `FlowSteps` |
| [StepsToFlowRate](RTS/Dynamics/Flow/StepsToFlowRate.lean) | One DKD step through the second order | `FlowRate` |
| [RaysStayInPlane](RTS/Dynamics/Flow/RaysStayInPlane.lean) | Rays of a radial target stay in a plane (paper: `prop:radial-targets`, `prop:reduction`(i)) | `PlaneRay` |
| [BouguerInvariant](RTS/Dynamics/Flow/BouguerInvariant.lean) | Radial targets (paper: `prop:radial-targets`, `prop:reduction`(i)) | `GaussianReduction`, namespace `RTS` |
| [RadialTargetFlow](RTS/Dynamics/Flow/RadialTargetFlow.lean) | The flow of a radial target (paper: `prop:radial-targets`, `prop:reduction`(i)) | `FlowRadial` |
| [FrequencyLaplacian](RTS/Dynamics/Flow/FrequencyLaplacian.lean) | The target with the potential `L` | `FlowLaplace` |
| [FlowStatements](RTS/Dynamics/Flow/FlowStatements.lean) | The score of a radial target | `FlowPaper` |

### PolarGaussian: a Gaussian vector as length and direction, its moments

| file | content | former name |
|---|---|---|
| [TanhBijection](RTS/Dynamics/PolarGaussian/TanhBijection.lean) | The hyperbolic tangent as an increasing map into `(-1, 1)` | `TanhTools`, namespace `RTS` |
| [PowerIterationRandomStart](RTS/Dynamics/PolarGaussian/PowerIterationRandomStart.lean) | A random start of the power iteration (paper: the text after `lem:power`) | `PowerStart` |
| [GaussianNormMoments](RTS/Dynamics/PolarGaussian/GaussianNormMoments.lean) | Moments of a standard Gaussian vector with constants that do not depend on the dimension | `NoiseMoments` |
| [GaussianDirectionMoments](RTS/Dynamics/PolarGaussian/GaussianDirectionMoments.lean) | Moments of a Gaussian vector along and across a direction (paper: `prop:anu`) | `ChiMoments` |
| [SphereMoments](RTS/Dynamics/PolarGaussian/SphereMoments.lean) | Moments of the uniform law on the sphere | `SphereMoments` |
| [GaussianPolarStart](RTS/Dynamics/PolarGaussian/GaussianPolarStart.lean) | The start of a trajectory on the Gaussian (paper: `prop:reduction`(ii)) | `GaussianStart` |
| [ShiftedGaussianNoise](RTS/Dynamics/PolarGaussian/ShiftedGaussianNoise.lean) | Sequences of Gaussian vectors with adapted shifts (paper: `lem:poisson`) | `ShiftedNoise` |

### GaussianPlane: the Gaussian target reduced to radius and cosine

| file | content | former name |
|---|---|---|
| [RadiusCosineChain](RTS/Dynamics/GaussianPlane/RadiusCosineChain.lean) | The reduction of the Gaussian dynamics to `(R, q)` (paper: `prop:reduction`(iii)) | `RadialChain` |
| [RefreshedCosineLaw](RTS/Dynamics/GaussianPlane/RefreshedCosineLaw.lean) | The law of the refreshed cosine (paper: `prop:reduction`(iii)) | `RadialLaw` |
| [SturmReducedFlow](RTS/Dynamics/GaussianPlane/SturmReducedFlow.lean) | The reduced Gaussian flow (paper: `eq:Rq`) | `SturmFlow` |
| [ExponentialWeightsOnFlow](RTS/Dynamics/GaussianPlane/ExponentialWeightsOnFlow.lean) | Exponential weights along the Gaussian flow (paper: `res:clean-series`, resolvent bound) | `CleanSeriesPath` |

### GaussianEnergy: energy error of a trajectory on the Gaussian

| file | content | former name |
|---|---|---|
| [RapidityStep](RTS/Dynamics/GaussianEnergy/RapidityStep.lean) | One Gaussian DKD step in rapidity form (paper: `lem:beskos-step`) | `Rapidity`, namespace `RTS` |
| [EnergyIdentity](RTS/Dynamics/GaussianEnergy/EnergyIdentity.lean) | Energy identity of one step (paper: `lem:beskos-gamma`) | `EnergyIdentity` |
| [StepAgainstRotation](RTS/Dynamics/GaussianEnergy/StepAgainstRotation.lean) | One Gaussian step against a rotation, and the limit of the energy error | `RadialStep` |
| [TrajectoryAgainstRotation](RTS/Dynamics/GaussianEnergy/TrajectoryAgainstRotation.lean) | A trajectory against a rotation, and the remainder of the energy error | `Trajectory` |
| [EnergyErrorLimit](RTS/Dynamics/GaussianEnergy/EnergyErrorLimit.lean) | Limit law of the energy error (paper: `thm:energy`(iii), closed-form part) | `EnergyLimit` |
| [EnergyErrorLaw](RTS/Dynamics/GaussianEnergy/EnergyErrorLaw.lean) | Normal moments, a central limit theorem and the energy error of a trajectory (paper: `thm:energy`(iii), for MARTS) | `EnergyLaw` |
| [MartsEnergyError](RTS/Dynamics/GaussianEnergy/MartsEnergyError.lean) | The energy error of MARTS from the definition of the sampler | `MartsLimit` |
| [HmcEnergyLimit](RTS/Dynamics/GaussianEnergy/HmcEnergyLimit.lean) | The energy error of HMC as a sum over the coordinates (paper: `thm:energy`, for HMC) | `HMCLimit` |
| [HmcEnergyVariance](RTS/Dynamics/GaussianEnergy/HmcEnergyVariance.lean) | Mean and variance of the HMC energy error at finite step size and dimension (paper: `thm:energy`(ii)) | `HmcVariance` |
| [OptimalAcceptance](RTS/Dynamics/GaussianEnergy/OptimalAcceptance.lean) | Optimal tuning (paper: `prop:tuning`, `thm:energy`(iv), the constant of `prop:penalty`) | `Tuning` |
| [KdkEnergyError](RTS/Dynamics/GaussianEnergy/KdkEnergyError.lean) | Two kicks by the same field vector (paper: `rem:beskos-kdk`) | `LargeKdk` |
| [KdkGeneralTargets](RTS/Dynamics/GaussianEnergy/KdkGeneralTargets.lean) | Hessians that are a multiple of the identity (paper: `prop:kdk-general`) | `GeneralTargets` |
| [KdkGeneralStatement](RTS/Dynamics/GaussianEnergy/KdkGeneralStatement.lean) | KDK on general targets, the criterion (paper: `prop:kdk-general`) | `KdkGeneral` |

### ProductTargets: product targets: their phase space, the start and means over the coordinates

| file | content | former name |
|---|---|---|
| [LeapfrogCoordinate](RTS/Dynamics/ProductTargets/LeapfrogCoordinate.lean) | The phase space of one coordinate (paper: `thm:product`) | `LeapMap` |
| [CoupledAgainstLeapfrog](RTS/Dynamics/ProductTargets/CoupledAgainstLeapfrog.lean) | Rules for the mean over the coordinates (paper: `thm:product`) | `Coarse` |
| [CoordinateLeapfrogLaw](RTS/Dynamics/ProductTargets/CoordinateLeapfrogLaw.lean) | The stationary law of one coordinate (paper: `thm:product`) | `PairLaw` |
| [CoordinateMeans](RTS/Dynamics/ProductTargets/CoordinateMeans.lean) | Means of the velocity of a coordinate (paper: `thm:product`) | `PairMeans` |
| [KickInProductScaling](RTS/Dynamics/ProductTargets/KickInProductScaling.lean) | The mean over the coordinates and a bound for `tanh` (paper: `thm:product`) | `KickStep` |
| [ProductSamplerRun](RTS/Dynamics/ProductTargets/ProductSamplerRun.lean) | A product target in the variables of its coordinates (paper: `thm:product`) | `SamplerRun` |
| [ProductFluctuations](RTS/Dynamics/ProductTargets/ProductFluctuations.lean) | The first coordinates of a sequence (paper: `thm:product`) | `Fluctuation` |
| [AcceptanceOfGaussian](RTS/Dynamics/ProductTargets/AcceptanceOfGaussian.lean) | The Gaussian law in `lem:fluct` at every `t ≥ 0` | `FluctAll` |
| [ProductStartLaw](RTS/Dynamics/ProductTargets/ProductStartLaw.lean) | The law of the start on a product target (paper: `thm:product`) | `ProductStart` |

### LinearLangevin: the Langevin equation on a Gaussian target and its autocorrelations

| file | content | former name |
|---|---|---|
| [LinearChainCorrelations](RTS/Dynamics/LinearLangevin/LinearChainCorrelations.lean) | Correlations and autocorrelation times of a linear chain (paper: `thm:limit`(iii)) | `LinChainCorr` |
| [LinearChainToLangevin](RTS/Dynamics/LinearLangevin/LinearChainToLangevin.lean) | The Langevin equation as the limit of linear chains (paper: `thm:limit`(ii)) | `LinChainFdd` |
| [LinearChainSmallSteps](RTS/Dynamics/LinearLangevin/LinearChainSmallSteps.lean) | Small steps of a linear chain (paper: `thm:limit`(ii)) | `LinChainLimit` |
| [LangevinEquation](RTS/Dynamics/LinearLangevin/LangevinEquation.lean) | The kinetic Langevin equation on a Gaussian (paper: `e:langevin`, `eq:aniso-langevin`) | `Langevin` |
| [LangevinSolutionLaw](RTS/Dynamics/LinearLangevin/LangevinSolutionLaw.lean) | The law of the kinetic Langevin equation (paper: `e:langevin`, `eq:aniso-langevin`) | `LangevinLaw`, namespace `RTS.Langevin` |
| [LangevinStationaryLaw](RTS/Dynamics/LinearLangevin/LangevinStationaryLaw.lean) | The stationary law of the kinetic Langevin equation (paper: `prop:temperatures`, `thm:limit`(iii), `prop:ceiling`) | `LangevinStationary`, namespace `RTS.Langevin` |
| [LangevinAutocorrelation](RTS/Dynamics/LinearLangevin/LangevinAutocorrelation.lean) | Autocorrelations in the Langevin limit (paper: `thm:limit`(iii), `prop:ceiling`, `prop:damping`) | `LangevinTimes`, namespace `RTS.Langevin` |
| [LangevinFullRefresh](RTS/Dynamics/LinearLangevin/LangevinFullRefresh.lean) | Full refreshes in the Langevin limit (paper: `ass:F`, `thm:records`, `prop:temperatures`(iii), `prop:damping`(iii)) | `LangevinRefresh`, namespace `RTS.Langevin` |
| [OscillatorFirstZero](RTS/Dynamics/LinearLangevin/OscillatorFirstZero.lean) | The first zero of the damped oscillator (paper: `prop:damping`(iii)) | `FirstZero` |
| [PartialRefreshCorrelation](RTS/Dynamics/LinearLangevin/PartialRefreshCorrelation.lean) | Partial-refresh correlation (paper: `prop:anu`) | `PartialRefresh` |
| [SplittingConstants](RTS/Dynamics/LinearLangevin/SplittingConstants.lean) | Langevin-limit autocorrelation time and full-refresh autoregression | `Schemes` |
| [CostAtEveryRefreshTime](RTS/Dynamics/LinearLangevin/CostAtEveryRefreshTime.lean) | The cost of a draw with full refreshes at any time (ray tracer paper, online supplement, `prop:s-full-refreshes`(iv)) | namespace `RTS.CostAtEveryRefreshTime` |
| [WideDirectionTime](RTS/Dynamics/LinearLangevin/WideDirectionTime.lean) | The autocorrelation time of a direction with variance `l` (paper: `sec:f-practice`, the cost per effective sample) | `WideDirectionTime` |

## Concentration

The Gaussian target in high dimension with noise, at a fixed step.

### LimitMap: the limit map of radius and cosine and its Lyapunov function

| file | content | former name |
|---|---|---|
| [LimitMapFixedPoint](RTS/Concentration/LimitMap/LimitMapFixedPoint.lean) | The limit map on `X = {Q² ≤ R}` (paper: `lem:apx-reduced`, `prop:apx-attract`) | `LimitMap` |
| [CircularOrbitContraction](RTS/Concentration/LimitMap/CircularOrbitContraction.lean) | Local contraction around the noisy circular orbit (paper: `lem:apx-local`) | `LocalContraction` |
| [GlobalAttraction](RTS/Concentration/LimitMap/GlobalAttraction.lean) | Global attraction of the noisy circular orbit (paper: `prop:apx-attract`) | `Attraction` |
| [AdaptedDistance](RTS/Concentration/LimitMap/AdaptedDistance.lean) | A distance to the fixed point that shrinks in one step (paper: `pf:concentration`) | `AdaptedDistance` |
| [LargeRadiusKick](RTS/Concentration/LimitMap/LargeRadiusKick.lean) | The kick at large radius (paper: `lem:apx-large`) | `LargeRadius` |
| [NoiseSecondOrder](RTS/Concentration/LimitMap/NoiseSecondOrder.lean) | Second-order expansion of a step in the noise (paper: `thm:concentration`(iv), mean) | `SecondOrder` |
| [CleanLimitMap](RTS/Concentration/LimitMap/CleanLimitMap.lean) | The limit map of the noise-free step (paper: `thm:limit-chain`(i)) | `LimitOrbit` |
| [CleanFixedOrbit](RTS/Concentration/LimitMap/CleanFixedOrbit.lean) | A function with value zero and slope one at zero | `LimitRotation`, namespace `RTS.LimitOrbit` |
| [UniformDirectionCosine](RTS/Concentration/LimitMap/UniformDirectionCosine.lean) | The cosine between a fixed vector and a uniform direction (paper: `hyp:L`) | `RadiusCos` |
| [RefreshFactor](RTS/Concentration/LimitMap/RefreshFactor.lean) | Refresh factors close to `1 - γ_r h` | `RefreshFactor` |

### FixedStep: concentration onto the noisy circular orbit at a fixed step

| file | content | former name |
|---|---|---|
| [RotationalSymmetry](RTS/Concentration/FixedStep/RotationalSymmetry.lean) | Rotational symmetry (paper: `ss:noise`, `ss:concentration`) | `TextNoiseSym` |
| [LargeRadiusReturn](RTS/Concentration/FixedStep/LargeRadiusReturn.lean) | Return from large radius with noise (paper: `lem:apx-drift`, deterministic part) | `NoisyDrift` |
| [NoisyStepBounds](RTS/Concentration/FixedStep/NoisyStepBounds.lean) | Pointwise bounds for one noisy step (paper: `lem:apx-reduced`, `lem:apx-drift`) | `StepNoise` |
| [NoisyStepMoments](RTS/Concentration/FixedStep/NoisyStepMoments.lean) | The chain on `N(0, I_D)` with Gaussian noise: moments of one step (paper: `lem:apx-drift`) | `StepMoments` |
| [StationaryExponentialMoments](RTS/Concentration/FixedStep/StationaryExponentialMoments.lean) | Exponential moments of `\|x\|/√D` under a stationary law (paper: `lem:apx-drift`) | `StepDrift` |
| [RadiusConcentration](RTS/Concentration/FixedStep/RadiusConcentration.lean) | Concentration of `(\|x\|²/D, x·u/√D)` with the rate `D^{-1/2}` (paper: `thm:concentration`) | `Concentration` |
| [ConcentrationMomentRate](RTS/Concentration/FixedStep/ConcentrationMomentRate.lean) | The `L^p` rate (paper: `thm:concentration`(ii), (iv)) | `ConcentrationRate` |
| [ConcentrationStatement](RTS/Concentration/FixedStep/ConcentrationStatement.lean) | `thm:concentration` | `ConcentrationTheorem` |
| [ConditionalStepMean](RTS/Concentration/FixedStep/ConditionalStepMean.lean) | The conditional mean of one step (paper: `thm:concentration`(iv), mean) | `MeanStep` |
| [MeanRadiusRate](RTS/Concentration/FixedStep/MeanRadiusRate.lean) | The mean radius to order `1/D` (paper: `thm:concentration`(iv)) | `MeanRate` |
| [RotationInvariantStationary](RTS/Concentration/FixedStep/RotationInvariantStationary.lean) | Existence of a stationary law invariant under rotations (paper: `thm:concentration`(i)) | `Existence` |
| [ConcentrationSequences](RTS/Concentration/FixedStep/ConcentrationSequences.lean) | Sequences of chains (paper: `thm:concentration`(ii), `res:finiteD`(ii)) | `NfxConc` |
| [OrbitRadiusExpansion](RTS/Concentration/FixedStep/OrbitRadiusExpansion.lean) | The expansion of the radius in the step size (paper: `lem:apx-local`, `res:finiteD`(ii)) | `NfxRadius` |
| [NoisyOrbitRadius](RTS/Concentration/FixedStep/NoisyOrbitRadius.lean) | The radius of the noisy circular orbit (paper: `res:finiteD`(ii), `res:tempering`(ii), `thm:limit-chain`(ii)) | `RadiusSeries` |

### UniformStep: the same with constants that do not depend on the step

| file | content | former name |
|---|---|---|
| [KickCoefficients](RTS/Concentration/UniformStep/KickCoefficients.lean) | Smooth coefficients of the kick (`lem:unif-step`, used for `thm:uniform`) | `DstarSmooth` |
| [KickInvariantVariables](RTS/Concentration/UniformStep/KickInvariantVariables.lean) | The exact kick in invariant variables, and the Gaussian moments that enter one step | `DstarMoments` |
| [NearConstantVariables](RTS/Concentration/UniformStep/NearConstantVariables.lean) | Random variables that stay close to a number (`lem:unif-step`, used for `thm:uniform`) | `DstarNear` |
| [UniformKickRefresh](RTS/Concentration/UniformStep/UniformKickRefresh.lean) | The kick and the refresh with constants that do not depend on the step (`lem:unif-step`(i), (ii), used for `thm:uniform`) | `DstarKick` |
| [UniformObservables](RTS/Concentration/UniformStep/UniformObservables.lean) | `(R, Q)` at the midpoint of one step (`lem:unif-step`(iii), used for `thm:uniform`) | `DstarObs` |
| [UniformStepNearLimit](RTS/Concentration/UniformStep/UniformStepNearLimit.lean) | Preparations for one step of `(R, Q)` near the limit map (`lem:unif-step`, used for `thm:uniform`) | `DstarState` |
| [UniformQuadraticForm](RTS/Concentration/UniformStep/UniformQuadraticForm.lean) | Contraction in one quadratic form for all refresh rates, and powers of the form (`lem:unif-local`, used for `thm:uniform`) | `DstarQuad` |
| [UniformLocalPowers](RTS/Concentration/UniformStep/UniformLocalPowers.lean) | The refresh rate, and Young's inequality for powers (`lem:unif-local`, used for `thm:uniform`) | `DstarLocal` |
| [FlowLyapunovNoLog](RTS/Concentration/UniformStep/FlowLyapunovNoLog.lean) | A Lyapunov function for the limit flow without a logarithm (`lem:unif-core`, used for `thm:uniform`) | `DstarFlow` |
| [UniformCoreDecrease](RTS/Concentration/UniformStep/UniformCoreDecrease.lean) | The mean of a function of two variables, and the length of one noisy step (`lem:unif-core`, used for `thm:uniform`) | `DstarCore` |
| [UniformLyapunovGlue](RTS/Concentration/UniformStep/UniformLyapunovGlue.lean) | Bounds for a Lyapunov function outside a neighbourhood of the fixed point (`lem:unif-glue`, used for `thm:uniform`) | `DstarGlue` |
| [KickTurnLargeRadius](RTS/Concentration/UniformStep/KickTurnLargeRadius.lean) | How the exact noisy kick turns the direction when `\|x\|` is large (`lem:unif-turn`, used for `thm:uniform`) | `DstarTurn` |
| [RadialLyapunov](RTS/Concentration/UniformStep/RadialLyapunov.lean) | The Lyapunov function at large radius: geometry and real inequalities (`lem:unif-far`, used for `thm:uniform`) | `DstarRadial` |
| [RadialLyapunovKick](RTS/Concentration/UniformStep/RadialLyapunovKick.lean) | Bounds on mean and second moment for the increment of the radial Lyapunov function (`lem:unif-far`, used for `thm:uniform`) | `DstarIncr` |
| [FarDriftCosh](RTS/Concentration/UniformStep/FarDriftCosh.lean) | The increment of `\|Y\| + C₂ ph` without noise (`lem:unif-far`, used for `thm:uniform`) | `DstarFar` |
| [FarDriftOneStep](RTS/Concentration/UniformStep/FarDriftOneStep.lean) | Bounds on mean and second moment in two stages, and the radius at the midpoint (`lem:unif-far`, used for `thm:uniform`) | `DstarFarDrift` |
| [UniformMean](RTS/Concentration/UniformStep/UniformMean.lean) | The mean with a constant that does not depend on the step (`thm:uniform`(iii)) | `DstarMean` |
| [UniformMeanRate](RTS/Concentration/UniformStep/UniformMeanRate.lean) | Tools for the mean of a stationary law (`thm:uniform`(iii)): the two test functions and their cut-off | `DstarMeanRate` |
| [UniformExistence](RTS/Concentration/UniformStep/UniformExistence.lean) | A one-step drift gives a stationary law that is invariant under rotations (`thm:uniform`(i)) | `DstarExist` |
| [UniformJointLimit](RTS/Concentration/UniformStep/UniformJointLimit.lean) | The distance to a point `(r, 0)` of the plane, and its powers (`thm:uniform`(ii), `cor:joint`) | `DstarJoint` |
| [UniformConcentration](RTS/Concentration/UniformStep/UniformConcentration.lean) | The radius of the noisy circular orbit is unique (`thm:uniform`) | `DstarUniform` |
| [PrintedConstants](RTS/Concentration/UniformStep/PrintedConstants.lean) | The constants of a lemma on the noisy chain, as printed (paper: `lem:unif-far`) | `RevMConst` |

### GeneralCovariance: the same for noise of any covariance and for full refreshes

| file | content | former name |
|---|---|---|
| [CovNoiseMoments](RTS/Concentration/GeneralCovariance/CovNoiseMoments.lean) | Moments of anisotropic kick noise in the form that one step uses (`ass:C`, constants that do not depend on the step) | `StepUNoise` |
| [CovKick](RTS/Concentration/GeneralCovariance/CovKick.lean) | The kick with anisotropic noise (`ass:C`, constants that do not depend on the step) | `StepUKick` |
| [CovObservables](RTS/Concentration/GeneralCovariance/CovObservables.lean) | `(R, Q)` after one step with anisotropic noise (`ass:C`, constants that do not depend on the step) | `StepUObs` |
| [CovQuadraticForm](RTS/Concentration/GeneralCovariance/CovQuadraticForm.lean) | The local quadratic form with a weight that grows along a trajectory (`ass:C`, constants that do not depend on the step) | `StepUQuad` |
| [CovLocalPowers](RTS/Concentration/GeneralCovariance/CovLocalPowers.lean) | Powers of the local quadratic form after one step, with a weight that grows along a trajectory | `StepULocal` |
| [CovCoreDecrease](RTS/Concentration/GeneralCovariance/CovCoreDecrease.lean) | Decrease of the bounded Lyapunov function over one noisy step, with a weight that grows along a trajectory | `StepUCore` |
| [CovLyapunovGlue](RTS/Concentration/GeneralCovariance/CovLyapunovGlue.lean) | The Lyapunov function away from the fixed point, over one step and over one full refresh | `StepUGlue` |
| [CovRadialLyapunov](RTS/Concentration/GeneralCovariance/CovRadialLyapunov.lean) | The Lyapunov function at large radius with a small weight in the middle range | `StepURadial` |
| [CovFarIncrement](RTS/Concentration/GeneralCovariance/CovFarIncrement.lean) | The increment at large radius for noise `K ζ` (`ass:C`, constants that do not depend on the step) | `StepUFar` |
| [CovFarDrift](RTS/Concentration/GeneralCovariance/CovFarDrift.lean) | Drift of `cosh((LL + τ δ - l)₊)` over one step (`ass:C`, constants that do not depend on the step) | `StepUFarDrift` |
| [CovLyapunov](RTS/Concentration/GeneralCovariance/CovLyapunov.lean) | One Lyapunov function for the steps of a trajectory and for the full refresh | `StepUStep` |
| [DriftGivesMoments](RTS/Concentration/GeneralCovariance/DriftGivesMoments.lean) | A geometric drift gives moments and a stationary law (`ass:C`, constants that do not depend on the step) | `StepUDrift` |
| [CovMoments](RTS/Concentration/GeneralCovariance/CovMoments.lean) | Noise with a general covariance: moments with constants that do not depend on the step (`ass:C`(ii), (iii)) | `StepUMain` |
| [CovMeans](RTS/Concentration/GeneralCovariance/CovMeans.lean) | The means of the two scalars for noise `K ζ` (`thm:uniform`(iii) with a general covariance) | `StepUMean` |
| [CovUniformConcentration](RTS/Concentration/GeneralCovariance/CovUniformConcentration.lean) | Concentration onto the noisy circular orbit with constants that do not depend on the step, for noise with a general covariance | `StepUUniform` |
| [CycleMomentsUniform](RTS/Concentration/GeneralCovariance/CycleMomentsUniform.lean) | Full refreshes: moments with constants that do not depend on the step (`ass:C`(ii) with full refreshes) | `StepUCycle` |
| [BoundedRadiusDecrease](RTS/Concentration/GeneralCovariance/BoundedRadiusDecrease.lean) | The decrease of a bounded function at bounded radii with the printed weight | namespace `RTS.BoundedRadiusDecrease` |
| [FixedPointRate](RTS/Concentration/GeneralCovariance/FixedPointRate.lean) | One step near the fixed point with the printed weight and rate | namespace `RTS.FixedPointRate` |
| [OneFunctionOfState](RTS/Concentration/GeneralCovariance/OneFunctionOfState.lean) | One Lyapunov function of `(R, Q)` for all states (paper on constant-speed samplers, online appendix, `prop:s-one-function`) | namespace `RTS.OneFunctionOfState` |

### Coordinates: single coordinates of the noisy chain in high dimension

| file | content | former name |
|---|---|---|
| [AnisotropicNoiseMoments](RTS/Concentration/Coordinates/AnisotropicNoiseMoments.lean) | Exponential moments of anisotropic kick noise (paper: `ass:C`(iii)) | `CoordNoise` |
| [AnisotropicNoiseDrift](RTS/Concentration/Coordinates/AnisotropicNoiseDrift.lean) | One step with kick noise `σ K ζ` (paper: `ass:C`(iii), `lem:apx-drift`) | `CoordDrift` |
| [AnisotropicConcentration](RTS/Concentration/Coordinates/AnisotropicConcentration.lean) | Concentration for anisotropic kick noise (paper: `ass:C`(iii)) | `CoordConcentration` |
| [ObservableConcentration](RTS/Concentration/Coordinates/ObservableConcentration.lean) | Concentration of an observable that follows an attracting map (paper: `ass:C`(ii), (iii)) | `CoordRate` |
| [KrylovBogoliubov](RTS/Concentration/Coordinates/KrylovBogoliubov.lean) | Existence of a stationary law (paper: `ass:C`(ii), (iii)) | `CoordExist` |
| [CoordinateSecondMoments](RTS/Concentration/Coordinates/CoordinateSecondMoments.lean) | Second moments of the coordinates (paper: `ass:C`(iii), `thm:limit`(i)) | `CoordMoment` |
| [CoordinateStep](RTS/Concentration/Coordinates/CoordinateStep.lean) | One coordinate of the noisy chain (paper: `ass:C`, `thm:limit`(i)) | `CoordStep` |
| [LimitChainStable](RTS/Concentration/Coordinates/LimitChainStable.lean) | Stability of the limit linear chain (paper: `ass:C`, `e:limitchain`) | `CoordStable` |
| [IndependentCopies](RTS/Concentration/Coordinates/IndependentCopies.lean) | Independent copies (paper: `thm:limit`(i)) | `CoordInput` |
| [CoordinatesHighDim](RTS/Concentration/Coordinates/CoordinatesHighDim.lean) | The coordinates of the noisy chain in high dimension (paper: `thm:limit`(i), `ass:C`(iii), `prop:temperatures`) | `CoordChain` |
| [AffineMeanSquareChains](RTS/Concentration/Coordinates/AffineMeanSquareChains.lean) | Chains on a finite-dimensional space that contract in mean square (paper: `ass:F`) | `CoordAffine` |
| [CoordinatesNoFullRefresh](RTS/Concentration/Coordinates/CoordinatesNoFullRefresh.lean) | The noisy chain without full refreshes, for anisotropic noise (paper: `ass:C`(iii), `thm:limit`(i), `prop:temperatures`) | `CoordNoisy` |
| [CoordinatesToLangevin](RTS/Concentration/Coordinates/CoordinatesToLangevin.lean) | First `D → ∞`, then `h → 0` (paper: `def:limit`, `thm:limit`, `prop:temperatures`(i),(ii)) | `CoordLangevin` |
| [LimitChainPathwise](RTS/Concentration/Coordinates/LimitChainPathwise.lean) | The limit chain along one path (paper: `ass:F`) | `CoordPathwise` |
| [LimitChainBrownian](RTS/Concentration/Coordinates/LimitChainBrownian.lean) | The Langevin equation as a limit of the linear chain (paper: `ass:F`) | `CoordBrownian` |
| [ChainsWithRecords](RTS/Concentration/Coordinates/ChainsWithRecords.lean) | Limits of stationary chains together with a record of each transition (paper: `ass:F`, `thm:records`) | `CoordRecord` |
| [LimitChainLinear](RTS/Concentration/Coordinates/LimitChainLinear.lean) | The limit linear chain (paper: `e:limitchain`, `thm:limit`) | `LimitLinear` |
| [LimitChainToLangevin](RTS/Concentration/Coordinates/LimitChainToLangevin.lean) | The kinetic Langevin limit of the limit chain (paper: `thm:limit`(ii),(iii), `def:limit`, `prop:temperatures`) | `LangevinLimit` |
| [MeansFromFixedState](RTS/Concentration/Coordinates/MeansFromFixedState.lean) | Means along a chain from a fixed state (paper: `thm:chain-times`) | `IatPath` |

### UnequalScales: the bias of the steps for unequal curvatures in high dimension

| file | content | former name |
|---|---|---|
| [BiasOfTheSteps](RTS/Concentration/UnequalScales/BiasOfTheSteps.lean) | The bias of the steps for unequal curvatures | namespace `RTS.UnequalScales` |
| [EquilibriumStart](RTS/Concentration/UnequalScales/EquilibriumStart.lean) | The normal target with different curvatures, and the start in equilibrium | namespace `RTS.UnequalScales` |
| [ExactStepFixedPoint](RTS/Concentration/UnequalScales/ExactStepFixedPoint.lean) | Variances that a step with the exact score does not change (paper on constant-speed samplers, online appendix, `sec:f-full`) | namespace `RTS.FullRefreshScales` |
| [FixedPointExpansion](RTS/Concentration/UnequalScales/FixedPointExpansion.lean) | The variances at the fixed point, up to the third order in the step | namespace `RTS.UnequalScales` |
| [GroupSums](RTS/Concentration/UnequalScales/GroupSums.lean) | Laws of large numbers for the group averages | namespace `RTS.UnequalScales` |
| [LawOfTheState](RTS/Concentration/UnequalScales/LawOfTheState.lean) | The law of the state after `n` passes | namespace `RTS.UnequalScales` |
| [LyapunovForm](RTS/Concentration/UnequalScales/LyapunovForm.lean) | The group averages settle at a fixed point | namespace `RTS.UnequalScales` |
| [MomentsConverge](RTS/Concentration/UnequalScales/MomentsConverge.lean) | The group averages of the sampler follow the recursion | namespace `RTS.UnequalScales` |
| [OrdersInStep](RTS/Concentration/UnequalScales/OrdersInStep.lean) | Orders in the size of the step | namespace `RTS.UnequalScales` |
| [PassLimit](RTS/Concentration/UnequalScales/PassLimit.lean) | One pass in the limit of high dimension | namespace `RTS.UnequalScales` |
| [SamplerStep](RTS/Concentration/UnequalScales/SamplerStep.lean) | The sampler, and the group averages after one pass | namespace `RTS.UnequalScales` |
| [SecondMoments](RTS/Concentration/UnequalScales/SecondMoments.lean) | The recursion of the second moments for unequal curvatures | namespace `RTS.UnequalScales` |
| [SmallStepFixedPoint](RTS/Concentration/UnequalScales/SmallStepFixedPoint.lean) | Fixed points of maps that move a point by a small step | namespace `RTS.UnequalScales` |
| [Symmetry](RTS/Concentration/UnequalScales/Symmetry.lean) | Symmetries of the sampler, and the size of the state | namespace `RTS.UnequalScales` |
| [VariancesWithFullRefreshes](RTS/Concentration/UnequalScales/VariancesWithFullRefreshes.lean) | Variances with full refreshes and exact scores (paper on constant-speed samplers, online appendix, `sec:f-full`) | namespace `RTS.FullRefreshScales` |

### FullRefreshes: the noisy chain with full velocity refreshes

| file | content | former name |
|---|---|---|
| [RefreshCycle](RTS/Concentration/FullRefreshes/RefreshCycle.lean) | The noisy chain with full velocity refreshes (paper: `ass:C`(ii) with full refreshes, `ass:F`) | `CoordCycle` |
| [CycleMapAttracts](RTS/Concentration/FullRefreshes/CycleMapAttracts.lean) | The refreshed limit map is attracting (paper: `ass:C`(ii) with full refreshes) | `CoordCycleMap` |
| [CycleLyapunov](RTS/Concentration/FullRefreshes/CycleLyapunov.lean) | The Lyapunov function over one refreshed cycle (paper: `ass:C`(ii) with full refreshes) | `CoordCycleLyap` |
| [CycleLocalContraction](RTS/Concentration/FullRefreshes/CycleLocalContraction.lean) | Local contraction of a refreshed cycle (paper: `ass:C`(ii) with full refreshes) | `CoordCycleLocal` |
| [CycleLargeRadius](RTS/Concentration/FullRefreshes/CycleLargeRadius.lean) | One refreshed cycle at large radius (paper: `ass:C`(ii) with full refreshes) | `CoordCycleLarge` |
| [CycleDrift](RTS/Concentration/FullRefreshes/CycleDrift.lean) | Drift of the Lyapunov function over one refreshed cycle (paper: `ass:C`(ii) with full refreshes) | `CoordCycleDrift` |
| [CycleConcentration](RTS/Concentration/FullRefreshes/CycleConcentration.lean) | Radius concentration under full refreshes in friction scaling (paper: `ass:C`(ii) with full refreshes, `ass:F`) | `CoordCycleConc` |
| [CycleRadiusConcentration](RTS/Concentration/FullRefreshes/CycleRadiusConcentration.lean) | Concentration of the radius under full velocity refreshes (paper: `ass:C`(ii) with full refreshes, `ass:F`) | `CoordCycleChain` |
| [CycleOneCoordinate](RTS/Concentration/FullRefreshes/CycleOneCoordinate.lean) | One coordinate along a refreshed trajectory (paper: `ass:C`(ii) with full refreshes, `ass:F`) | `CoordRefreshEntry` |
| [CycleTrajectoryHighDim](RTS/Concentration/FullRefreshes/CycleTrajectoryHighDim.lean) | A trajectory of a coordinate in high dimension (paper: `ass:F`) | `CoordRefreshTraj` |
| [CycleFollowsLimit](RTS/Concentration/FullRefreshes/CycleFollowsLimit.lean) | A coordinate follows the limit chain in mean square along a trajectory (paper: `ass:F`, `thm:limit`(i)) | `CoordRefreshStep` |
| [CycleSecondMoments](RTS/Concentration/FullRefreshes/CycleSecondMoments.lean) | Second moments of the coordinates under full refreshes (paper: `ass:C`(ii) with full refreshes, `ass:F`) | `CoordRefreshMoment` |
| [CycleLimitSecondMoments](RTS/Concentration/FullRefreshes/CycleLimitSecondMoments.lean) | Second moments of the limit chain with full refreshes (paper: `ass:F`) | `CoordRefreshSecond` |
| [CycleFixedStepLimit](RTS/Concentration/FullRefreshes/CycleFixedStepLimit.lean) | The refreshed chain in high dimension at a fixed step (paper: `ass:F`) | `CoordRefreshLimit` |
| [CycleHighDim](RTS/Concentration/FullRefreshes/CycleHighDim.lean) | The refreshed chain in high dimension for every law of the number of steps (paper: `ass:F`, `ass:C`(ii)) | `CoordRefreshHigh` |
| [CycleToLangevin](RTS/Concentration/FullRefreshes/CycleToLangevin.lean) | First `D → ∞`, then `h → 0` with full refreshes (paper: `ass:F`) | `CoordRefreshed` |
| [CycleLangevinStatements](RTS/Concentration/FullRefreshes/CycleLangevinStatements.lean) | The Langevin limit with full velocity refreshes (paper: `ass:F`, `ass:C`(ii), `thm:records`, `prop:temperatures`(iii)) | `CoordRefreshedMain` |
| [LangevinWithRefreshes](RTS/Concentration/FullRefreshes/LangevinWithRefreshes.lean) | The Langevin equation with full velocity refreshes (paper: `ass:F`, `thm:records`, `prop:temperatures`(iii)) | `CoordLangevinCycle` |
| [RefreshAutocorrelations](RTS/Concentration/FullRefreshes/RefreshAutocorrelations.lean) | Autocorrelations at the refreshes (paper: `thm:records`) | `CoordRecords` |

### UTurn: the flow on the Gaussian in high dimension, and rotations

| file | content | former name |
|---|---|---|
| [GaussianFlowHighDim](RTS/Concentration/UTurn/GaussianFlowHighDim.lean) | The flow on the Gaussian in high dimension (paper: `prop:uturn-shift`) | `LargeFlow` |
| [UTurnCriterion](RTS/Concentration/UTurn/UTurnCriterion.lean) | The flow on the Gaussian is measurable in its start (paper: `prop:uturn-shift`) | `LargeUturn` |
| [SquaredCoordinateFlow](RTS/Concentration/UTurn/SquaredCoordinateFlow.lean) | Rotations, and single coordinates under them (paper: `prop:uturn-shift`) | `LargeSquare` |

## Directional

The directional thermostat (Algorithm 2): damping, step rule, bias of second order.

### GaussianNoise: Gaussian noise with a given covariance

| file | content | former name |
|---|---|---|
| [TaylorAlongCurve](RTS/Directional/GaussianNoise/TaylorAlongCurve.lean) | Taylor expansion along a quadratic curve (paper: `thm:minibatch`) | `CurveTaylor` |
| [GaussianByCovariance](RTS/Directional/GaussianNoise/GaussianByCovariance.lean) | Gaussian laws on a Euclidean space, by mean and covariance form | `GaussOp` |
| [GaussianIntegrationByParts](RTS/Directional/GaussianNoise/GaussianIntegrationByParts.lean) | Integration by parts for the Gaussian law, and linear fields (paper: `thm:minibatch`) | `GaussIBP` |

### Midpoint: gradient noise as a refresh

| file | content | former name |
|---|---|---|
| [MidpointFriction](RTS/Directional/Midpoint/MidpointFriction.lean) | The average of a run with midpoint friction | `Midpoint` |
| [NoiseAsRefresh](RTS/Directional/Midpoint/NoiseAsRefresh.lean) | Gradient noise as a refresh (paper: `thm:midpoint`) | `MidpointLaw` |
| [MidpointDampingMeasurable](RTS/Directional/Midpoint/MidpointDampingMeasurable.lean) | The damping of the midpoint step is measurable (paper: `thm:midpoint`(i)) | `MidpointMeas` |

### DirectionalLimit: the generator under noise of any covariance, the directional thermostat

| file | content | former name |
|---|---|---|
| [KickShear](RTS/Directional/DirectionalLimit/KickShear.lean) | The shear of a kick (paper: `thm:aniso`) | `AnisoKick` |
| [NoisyGenerator](RTS/Directional/DirectionalLimit/NoisyGenerator.lean) | The generator of the noisy ray tracer (paper: `thm:aniso`) | `AnisoGenerator` |
| [InvarianceCriterion](RTS/Directional/DirectionalLimit/InvarianceCriterion.lean) | The adjoint of the noise and the invariance criterion (paper: `thm:aniso`) | `AnisoInvariance` |
| [StationaryWeakLimits](RTS/Directional/DirectionalLimit/StationaryWeakLimits.lean) | Weak limits of the stationary laws (paper: `thm:aniso`) | `AnisoStationary` |
| [DirectionalThermostat](RTS/Directional/DirectionalLimit/DirectionalThermostat.lean) | Integration by parts on the sphere for the directional thermostat (paper: `prop:directional`) | `Directional`, namespace `RTS` |

### NoiseLimit: second moments and cost of the damped mini-batch step

| file | content | former name |
|---|---|---|
| [RandomDampingCovariance](RTS/Directional/NoiseLimit/RandomDampingCovariance.lean) | Covariance of the damped mini-batch step with a random damping (paper: `thm:noise-limit`) | `DampCov` |
| [SecondMomentLimit](RTS/Directional/NoiseLimit/SecondMomentLimit.lean) | The limit of the second moments (paper: `thm:noise-limit`) | `DampLimit` |
| [NoiseLimitRule](RTS/Directional/NoiseLimit/NoiseLimitRule.lean) | The noise limit of the step rule (paper: `thm:noise-limit`) | `NoiseLimit` |
| [NoiseLimitCost](RTS/Directional/NoiseLimit/NoiseLimitCost.lean) | The cost of the damped mini-batch step with an estimated covariance (paper: `thm:noise-limit`) | `NoiseCost` |
| [NoiseLimitMatrix](RTS/Directional/NoiseLimit/NoiseLimitMatrix.lean) | The limit of the noise theorem is one matrix (paper: `thm:noise-limit`) | `NfxForm` |
| [NoiseLimitCostPrinted](RTS/Directional/NoiseLimit/NoiseLimitCostPrinted.lean) | The cost of a linear average in the form of the paper (paper: `thm:noise-limit`(ii)) | `NfxCost` |
| [NoiseLimitExample](RTS/Directional/NoiseLimit/NoiseLimitExample.lean) | An example for the noise theorem (paper: `thm:noise-limit`) | `NfxEx` |
| [ScalarFriction](RTS/Directional/NoiseLimit/ScalarFriction.lean) | The limit of a chain with one scalar friction (paper: `prop:one-friction`) | `ScalarFriction` |

### StepRule: the damping from two halves of a batch and the automatic step

| file | content | former name |
|---|---|---|
| [DampingWithCut](RTS/Directional/StepRule/DampingWithCut.lean) | Matrices with given eigenvalues, for a damping with a cut (paper: `thm:step-rule`) | `CutRule` |
| [TwoHalvesDamping](RTS/Directional/StepRule/TwoHalvesDamping.lean) | A damping from two halves of the batch (paper: `alg:directional`, `thm:step-rule`) | `CutSharp` |
| [BatchCovarianceSpread](RTS/Directional/StepRule/BatchCovarianceSpread.lean) | The spread of the batch covariance (paper: `thm:step-rule`) | `BatchVar` |
| [BatchesWithoutReplacement](RTS/Directional/StepRule/BatchesWithoutReplacement.lean) | Batches without replacement (paper: `prop:finite-population`) | `BatchNoReplace` |
| [ThermostatFactors](RTS/Directional/StepRule/ThermostatFactors.lean) | The noise estimate of the directional thermostat and its eigenpairs (paper: `alg:directional`, `thm:step-rule`) | `AlgoTwo` |
| [MeasuredStepRule](RTS/Directional/StepRule/MeasuredStepRule.lean) | The step rule of the algorithm in measured quantities (paper: `thm:step-rule`, `alg:directional`) | `AlgoRule` |
| [StepRuleInterval](RTS/Directional/StepRule/StepRuleInterval.lean) | The step rule selects an interval of steps (paper: text after `thm:step-rule`) | `AlgoRuleStep` |
| [StepRuleStatement](RTS/Directional/StepRule/StepRuleStatement.lean) | The step rule of the algorithm in one statement (paper: `thm:step-rule`) | `HalvesRule` |
| [FourthMomentConstant](RTS/Directional/StepRule/FourthMomentConstant.lean) | Scores with the fourth moments of a Gaussian law (paper: `thm:step-rule`(i) and the text after it) | `KappaGauss` |
| [VelocityUnderStepRule](RTS/Directional/StepRule/VelocityUnderStepRule.lean) | The velocity under the step rule (paper: `thm:step-rule`, the thermometer of `alg:directional`) | `RevAHeat` |
| [CurvatureAnySign](RTS/Directional/StepRule/CurvatureAnySign.lean) | A curvature estimate for Hessians of any sign (paper: `lem:power`, `alg:directional`) | `RevANorm` |
| [HeavyTailedScores](RTS/Directional/StepRule/HeavyTailedScores.lean) | Scores with heavy tails (paper: `prop:heavy-tails`, `prop:no-rule`, `alg:directional`) | `HeavyTail` |
| [DampingRuleExamples](RTS/Directional/StepRule/DampingRuleExamples.lean) | Examples for `prop:heavy-tails` and `prop:no-rule` | `ExFactors` |
| [UnseenErrorsInRuns](RTS/Directional/StepRule/UnseenErrorsInRuns.lean) | Errors that no batch of a run shows | namespace `RTS.UnseenErrorsInRuns` |
| [AnyErrorChain](RTS/Directional/StepRule/AnyErrorChain.lean) | The first and second moments of the chain when the errors have any law (paper: `thm:rule`, `thm:automatic`) | `AnyErrorChain`, namespace `RTS.AnyError` |
| [AnyErrorMoments](RTS/Directional/StepRule/AnyErrorMoments.lean) | One half of a batch whose errors have any law (paper: `thm:rule`, `thm:automatic`) | `AnyErrorMoments`, namespace `RTS.AnyError` |
| [FiniteWeights](RTS/Directional/StepRule/FiniteWeights.lean) | Finitely many points with the same means (paper: `thm:rule`, `thm:automatic`) | `FiniteWeights` |

### OtherKicks: second moments and posterior means of the published kicks mCCAdL and NOGIN

| file | content | former name |
|---|---|---|
| [BatchErrorProducts](RTS/Directional/OtherKicks/BatchErrorProducts.lean) | Means of products of the errors of a batch, for errors with any law | namespace `RTS.SpreadAnyErrors` |
| [ErrorBatch](RTS/Directional/OtherKicks/ErrorBatch.lean) | The errors of a batch (paper on the thermostat: `eq:one-estimate`, `sec:relation`) | namespace `RTS.OtherKicks` |
| [KickExpansion](RTS/Directional/OtherKicks/KickExpansion.lean) | The two kicks for one batch, up to terms of third order (paper on the thermostat: `sec:relation`, online appendix: `prop:s-other-kicks`) | namespace `RTS.OtherKicks` |
| [NearDynamics](RTS/Directional/OtherKicks/NearDynamics.lean) | mCCAdL and NOGIN follow the damped linear dynamics (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`) | namespace `RTS.OtherKicks` |
| [NormalErrors](RTS/Directional/OtherKicks/NormalErrors.lean) | Kicks with normal errors (paper on the thermostat: `sec:relation`, online appendix: `prop:s-other-kicks`) | namespace `RTS.OtherKicks` |
| [PosteriorMeans](RTS/Directional/OtherKicks/PosteriorMeans.lean) | Skewed errors move the posterior means of mCCAdL and NOGIN (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`) | namespace `RTS.OtherKicks` |
| [PublishedKicks](RTS/Directional/OtherKicks/PublishedKicks.lean) | The second moments of the velocity after the kicks of mCCAdL and NOGIN (paper on the thermostat: `sec:relation`, online appendix: `prop:s-other-kicks`) | namespace `RTS.OtherKicks` |
| [SkewedNoise](RTS/Directional/OtherKicks/SkewedNoise.lean) | Kicks whose damping also acts on the noise (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`) | namespace `RTS.OtherKicks` |
| [SmallStepEnergy](RTS/Directional/OtherKicks/SmallStepEnergy.lean) | An energy for the linear dynamics with friction (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`) | namespace `RTS.OtherKicks` |
| [SmallStepLaw](RTS/Directional/OtherKicks/SmallStepLaw.lean) | Exactly one stationary law at small steps (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`) | namespace `RTS.OtherKicks` |
| [SpreadAnyErrors](RTS/Directional/OtherKicks/SpreadAnyErrors.lean) | The spread of the single estimate, for errors with any law | namespace `RTS.SpreadAnyErrors` |
| [StationaryLaws](RTS/Directional/OtherKicks/StationaryLaws.lean) | The posterior means of mCCAdL and NOGIN at small steps (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`) | namespace `RTS.OtherKicks` |
| [StationaryMeans](RTS/Directional/OtherKicks/StationaryMeans.lean) | The means of a stationary law of mCCAdL and of NOGIN (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`) | namespace `RTS.OtherKicks` |
| [SymmetricFunctions](RTS/Directional/OtherKicks/SymmetricFunctions.lean) | Functions of a symmetric matrix (paper on the thermostat: `sec:relation`) | namespace `RTS.OtherKicks` |
| [ThermostatLaw](RTS/Directional/OtherKicks/ThermostatLaw.lean) | Algorithm 1 has one stationary law at small steps, with the exact mean (paper on the thermostat: `eq:kick`, online appendix: `prop:s-skewed`) | namespace `RTS.OtherKicks` |
| [TwoHalvesMean](RTS/Directional/OtherKicks/TwoHalvesMean.lean) | The posterior mean of the directional thermostat is exact (paper on the thermostat: `eq:kick`, `sec:relation`, online appendix: `sec:s-skewed`) | namespace `RTS.OtherKicks` |
| [KicksAnyErrors](RTS/Directional/OtherKicks/KicksAnyErrors.lean) | The second moments of the velocity after three kicks, for errors with any law (online appendix: `prop:s-other-kicks`) | `KicksAny` |

### Thermometer: temperatures by direction and the mean reading of the thermometer

| file | content | former name |
|---|---|---|
| [SplitBatchThermometer](RTS/Directional/Thermometer/SplitBatchThermometer.lean) | The reading of the thermometer and the temperature along one direction | `Thermometer` |
| [KineticTemperatures](RTS/Directional/Thermometer/KineticTemperatures.lean) | Kinetic temperatures: the average over the directions and the Nosé-Hoover thermostat (ray tracer paper: Section 6.1, thermostat paper: Section 2.2) | `TextDirTemp` |
| [EqualShares](RTS/Directional/Thermometer/EqualShares.lean) | The stationary law of SGNHT for equal noise shares (example for `ScalarThermostats`) | `EqualShares` |
| [QuadraticTests](RTS/Directional/Thermometer/QuadraticTests.lean) | Quadratic test functions for the stationary law of a diffusion (for `ScalarThermostats`) | `QuadraticTests` |
| [ScalarThermostats](RTS/Directional/Thermometer/ScalarThermostats.lean) | Directional temperatures of the Nosé-Hoover thermostat (paper: Section 6.1, the sentence on SGHMC and SGNHT) | `ScalarThermostats` |

### Harris: convergence from drift and minorization (Harris)

| file | content | former name |
|---|---|---|
| [HarrisOneLaw](RTS/Directional/Harris/HarrisOneLaw.lean) | A kernel with a drift and a small set has one stationary law (paper: `thm:minibatch`) | `HarrisKernel` |
| [HarrisExistence](RTS/Directional/Harris/HarrisExistence.lean) | Existence and uniqueness of the stationary law (paper: `thm:minibatch`) | `HarrisLaw` |
| [HarrisExplicitRate](RTS/Directional/Harris/HarrisExplicitRate.lean) | Geometric ergodicity with explicit dependence of the constants (paper: `prop:gc-ergodic`) | `BiasHarris` |

### PoissonEquation: the kinetic Langevin chain and the Poisson equation of its generator

| file | content | former name |
|---|---|---|
| [KineticLangevinChain](RTS/Directional/PoissonEquation/KineticLangevinChain.lean) | A discrete kinetic Langevin chain and its shift formula (paper: `lem:poisson`) | `KineticChain` |
| [ShiftSchedules](RTS/Directional/PoissonEquation/ShiftSchedules.lean) | Two schedules, moments and the semigroup property (paper: `lem:poisson`) | `Schedules` |
| [ShiftedDensityBounds](RTS/Directional/PoissonEquation/ShiftedDensityBounds.lean) | Uniform bounds for the density of a moved start (paper: `lem:poisson`) | `ChainBounds` |
| [KineticDecay](RTS/Directional/PoissonEquation/KineticDecay.lean) | Geometric decay of the chain, uniformly in the step (paper: `lem:poisson`) | `ChainDecay` |
| [KineticStartDerivatives](RTS/Directional/PoissonEquation/KineticStartDerivatives.lean) | Derivatives of all orders of the chain in its start (paper: `lem:poisson`) | `ChainSmooth` |
| [KineticDerivativesAllTimes](RTS/Directional/PoissonEquation/KineticDerivativesAllTimes.lean) | Derivatives of the chain's expectations at all times (paper: `lem:poisson`) | `ChainDeriv` |
| [KineticOneStep](RTS/Directional/PoissonEquation/KineticOneStep.lean) | One step against the generator (paper: `lem:poisson`) | `ChainGenerator` |
| [KineticOneStepError](RTS/Directional/PoissonEquation/KineticOneStepError.lean) | The size of the one-step error (paper: `lem:poisson`) | `ChainGenError`, namespace `RTS.ChainGenerator` |
| [KineticDecaySum](RTS/Directional/PoissonEquation/KineticDecaySum.lean) | The sum of the decaying expectations (paper: `lem:poisson`) | `ChainPoisson` |
| [KineticPoisson](RTS/Directional/PoissonEquation/KineticPoisson.lean) | The Poisson equation of the kinetic diffusion (paper: `lem:poisson`) | `ChainLimit` |

### MiniBatchStep: one mini-batch step: expansion, energy, stationary law

| file | content | former name |
|---|---|---|
| [RandomFieldSteps](RTS/Directional/MiniBatchStep/RandomFieldSteps.lean) | Kicks and drifts with finitely many random fields (paper: `thm:minibatch`) | `RandomStep` |
| [StepExpansions](RTS/Directional/MiniBatchStep/StepExpansions.lean) | Expansions of a step in the step size (paper: `thm:minibatch`) | `StepExpansion` |
| [VelocityRefreshExpansion](RTS/Directional/MiniBatchStep/VelocityRefreshExpansion.lean) | Expansion of the refresh (paper: `thm:minibatch`) | `KineticRefresh` |
| [RefreshThirdOrder](RTS/Directional/MiniBatchStep/RefreshThirdOrder.lean) | The refresh expands to third order (paper: `thm:minibatch`) | `RefreshExpansion` |
| [PalindromicKernel](RTS/Directional/MiniBatchStep/PalindromicKernel.lean) | The palindromic step as a kernel (paper: `thm:minibatch`) | `SplitStep` |
| [PalindromicStepExpansion](RTS/Directional/MiniBatchStep/PalindromicStepExpansion.lean) | The palindromic step (paper: `thm:minibatch`) | `StepSplitting` |
| [MiniBatchChain](RTS/Directional/MiniBatchStep/MiniBatchChain.lean) | The mini-batch chain (paper: `thm:minibatch`) | `ChainStep` |
| [MiniBatchEnergyOneStep](RTS/Directional/MiniBatchStep/MiniBatchEnergyOneStep.lean) | One energy bound for the exact and the mini-batch chains (paper: `lem:poisson`, `thm:minibatch`) | `StepLyap` |
| [MiniBatchEnergyBound](RTS/Directional/MiniBatchStep/MiniBatchEnergyBound.lean) | The energy bound for the two chains (paper: `lem:poisson`, `thm:minibatch`) | `ChainLyap` |
| [MiniBatchStationaryLaw](RTS/Directional/MiniBatchStep/MiniBatchStationaryLaw.lean) | The stationary law of the mini-batch chain (paper: `thm:minibatch`) | `StationaryLaw` |

### MiniBatchBias: the second-order bias of mini-batch chains

| file | content | former name |
|---|---|---|
| [BiasFromOneStep](RTS/Directional/MiniBatchBias/BiasFromOneStep.lean) | The bias of a stationary law from the expansion of one step (paper: `thm:minibatch`) | `StepBias` |
| [ThirdOrderTerm](RTS/Directional/MiniBatchBias/ThirdOrderTerm.lean) | The third-order term of the palindromic step (paper: `thm:minibatch`) | `BiasTerm` |
| [MiniBatchBiasFormula](RTS/Directional/MiniBatchBias/MiniBatchBiasFormula.lean) | The bias of the mini-batch step (paper: `thm:minibatch`) | `BiasFormula` |
| [TargetIntegrationByParts](RTS/Directional/MiniBatchBias/TargetIntegrationByParts.lean) | Integration by parts for the target (paper: `thm:minibatch`) | `TargetLaw` |
| [MiniBatchTheorem](RTS/Directional/MiniBatchBias/MiniBatchTheorem.lean) | The mini-batch bias (paper: `thm:minibatch`) | `MinibatchTheorem` |
| [MiniBatchTorusSpace](RTS/Directional/MiniBatchBias/MiniBatchTorusSpace.lean) | The targets of the bias theorem on the whole space (paper: `thm:minibatch`) | `MinibatchInstances` |
| [MiniBatchSecondOrder](RTS/Directional/MiniBatchBias/MiniBatchSecondOrder.lean) | The bias of the mini-batch step to second order (paper: `thm:minibatch`) | `MinibatchBias` |
| [MiniBatchOnePoisson](RTS/Directional/MiniBatchBias/MiniBatchOnePoisson.lean) | One solution of the Poisson equation for both chains (paper: `thm:minibatch`) | `NfxBias` |
| [LogisticRegressionBias](RTS/Directional/MiniBatchBias/LogisticRegressionBias.lean) | Logistic regression satisfies the assumptions of the mini-batch bias theorem (paper: text after `thm:minibatch`) | `LogisticBias` |

## Bias

The stationary law of the ray tracer with exact gradients and with weak noise.

### Shadow: the density that one step preserves to leading order

| file | content | former name |
|---|---|---|
| [FlowCompositionsThirdOrder](RTS/Bias/Shadow/FlowCompositionsThirdOrder.lean) | Compositions of two flows to third order (paper: `prop:palindromic`, `thm:shadow`) | `ShadowWord` |
| [UniformTaylorExpansions](RTS/Bias/Shadow/UniformTaylorExpansions.lean) | Uniform Taylor expansions on compact sets (paper: `thm:shadow`, `prop:palindromic`, `rem:h4`) | `ShadowTaylor` |
| [CompositionSmoothness](RTS/Bias/Shadow/CompositionSmoothness.lean) | Smoothness of a composition and uniform expansions (paper: `thm:shadow`, `prop:palindromic`) | `ShadowSmooth` |
| [RayTracerFlows](RTS/Bias/Shadow/RayTracerFlows.lean) | The two flows of the ray tracer (paper: `thm:shadow`, `prop:palindromic`) | `ShadowDensity` |
| [ModifiedDensity](RTS/Bias/Shadow/ModifiedDensity.lean) | The shadow density (paper: `thm:shadow`, `prop:palindromic`) | `ShadowMain` |
| [ShadowStatements](RTS/Bias/Shadow/ShadowStatements.lean) | Shadow density: the statements of the paper (paper: `thm:shadow`, `prop:palindromic`) | `ShadowThm` |
| [ShadowEnergyThirdOrder](RTS/Bias/Shadow/ShadowEnergyThirdOrder.lean) | The leading energy error of one step (paper: proof of `thm:shadow`, the function `F₃`) | `ShadowThird` |
| [ShadowGaussianFourthOrder](RTS/Bias/Shadow/ShadowGaussianFourthOrder.lean) | The score, the Hessian and `φ^DKD` on the Gaussian | `ShadowGauss` |
| [GaussianStepsRate](RTS/Bias/Shadow/GaussianStepsRate.lean) | Taylor's formula of order three | `ShadowRate` |
| [GaussianEnergyVariance](RTS/Bias/Shadow/GaussianEnergyVariance.lean) | The field of the Gaussian | `ShadowEnergy` |

### RadialTargets: one stationary law and its first-order bias for radial targets

| file | content | former name |
|---|---|---|
| [RegularTargets](RTS/Bias/RadialTargets/RegularTargets.lean) | Targets with a Lipschitz score and a confining drift (paper: `def:tame`) | `BiasTame` |
| [RefreshedChainKernel](RTS/Bias/RadialTargets/RefreshedChainKernel.lean) | The refreshed chain as a kernel, and its adjoint (paper: `eq:Pop`, `lem:gc-identity`) | `BiasKernel` |
| [NoisyTrajectoryBounds](RTS/Bias/RadialTargets/NoisyTrajectoryBounds.lean) | Noisy trajectories (paper: `lem:gc-drift`, `prop:gc-ergodic`) | `BiasPath` |
| [FreshBatchTrajectories](RTS/Bias/RadialTargets/FreshBatchTrajectories.lean) | Trajectories with a fresh batch in every step (paper: `eq:kick`, `sec:weak`) | `BiasRun` |
| [UniformDrift](RTS/Bias/RadialTargets/UniformDrift.lean) | A drift condition that is uniform in the step size and in the noise (paper: `lem:gc-drift`(i)) | `BiasDrift` |
| [RotationInvariantLaws](RTS/Bias/RadialTargets/RotationInvariantLaws.lean) | Laws that are invariant under rotations (paper: `lem:gc-reduction`, `prop:gc-ergodic`) | `BiasIso` |
| [RotationEquivariantKernels](RTS/Bias/RadialTargets/RotationEquivariantKernels.lean) | Kernels that commute with rotations (paper: `lem:gc-reduction`, `prop:gc-ergodic`) | `BiasEqui` |
| [RadialTargetSymmetry](RTS/Bias/RadialTargets/RadialTargetSymmetry.lean) | Radial targets (paper: `lem:gc-reduction`, `prop:gc-ergodic`) | `BiasRadial` |
| [DoeblinEquivariant](RTS/Bias/RadialTargets/DoeblinEquivariant.lean) | A Doeblin condition for kernels that commute with rotations (paper: `prop:gc-ergodic`) | `BiasMinor` |
| [DoeblinFromShape](RTS/Bias/RadialTargets/DoeblinFromShape.lean) | A Doeblin condition from the shape of the trajectories (paper: `lem:gc-tv`, `prop:gc-ergodic`) | `BiasShoot` |
| [DoeblinRadial](RTS/Bias/RadialTargets/DoeblinRadial.lean) | The Doeblin condition for radial targets (paper: `lem:gc-tv`, `prop:gc-ergodic`) | `BiasDoeblin` |
| [ErgodicityRadial](RTS/Bias/RadialTargets/ErgodicityRadial.lean) | Uniform geometric ergodicity for radial targets (paper: `thm:gauss-clean`(i), `prop:gc-ergodic`) | `BiasErgodic` |
| [BiasFromAdjoint](RTS/Bias/RadialTargets/BiasFromAdjoint.lean) | The bias of a stationary law from the adjoint of the kernel (paper: `lem:gc-identity`, `thm:gauss-clean`) | `BiasAbstract` |
| [BiasSourceTerm](RTS/Bias/RadialTargets/BiasSourceTerm.lean) | The density and the adjoint of the discrete chain to first order (paper: `prop:gc-source`, `lem:gc-identity`) | `BiasSource` |
| [BiasPotential](RTS/Bias/RadialTargets/BiasPotential.lean) | The potential of the leading bias (paper: `prop:gc-source`, `prop:gc-regularity`) | `BiasPot` |
| [BiasFirstOrder](RTS/Bias/RadialTargets/BiasFirstOrder.lean) | The first-order bias in the limit of small steps (paper: `thm:gauss-clean`(iii), `res:poisson`) | `BiasLimit` |
| [BiasTheoremFamily](RTS/Bias/RadialTargets/BiasTheoremFamily.lean) | The bias theorem for a family of refreshed chains (paper: `thm:gauss-clean`(iii), `thm:gauss`) | `BiasMain` |
| [CleanBiasRadial](RTS/Bias/RadialTargets/CleanBiasRadial.lean) | The leading bias of the chain without noise (paper: `thm:gauss-clean`, `prop:gc-source`) | `BiasClean` |
| [CleanBiasGaussian](RTS/Bias/RadialTargets/CleanBiasGaussian.lean) | The bias of the discrete chain without noise for radial targets and the Gaussian (paper: `thm:gauss-clean`) | `BiasGauss` |
| [KdkStepEnergy](RTS/Bias/RadialTargets/KdkStepEnergy.lean) | The one-step energy error of the splitting that starts with a kick (paper: `thm:shadow`, scheme KDK) | `BiasKdk`, namespace `RTS.BiasTame` |
| [BiasIdentityClauses](RTS/Bias/RadialTargets/BiasIdentityClauses.lean) | The exact identity for the bias (paper: `lem:gc-identity`) | `RevBClean` |

### SmallArcs: the series of the clean bias at small trajectory length on the Gaussian

| file | content | former name |
|---|---|---|
| [SmallArcBias](RTS/Bias/SmallArcs/SmallArcBias.lean) | The clean bias at small trajectory length (paper: `res:clean-series`) | `CleanSeries` |
| [SmallArcChain](RTS/Bias/SmallArcs/SmallArcChain.lean) | The series for the chain (paper: `res:clean-series`, `prop:reduction`) | `CleanSeriesChain` |
| [SmallArcGap](RTS/Bias/SmallArcs/SmallArcGap.lean) | The spectral gap of the refreshed Gaussian flow at small arcs (paper: `res:clean-series`) | `CleanSeriesGap` |
| [SmallArcContraction](RTS/Bias/SmallArcs/SmallArcContraction.lean) | The refreshed Gaussian flow contracts a weighted Lipschitz seminorm (paper: `res:clean-series`, resolvent bound) | `CleanSeriesLip` |
| [SmallArcRaysBounded](RTS/Bias/SmallArcs/SmallArcRaysBounded.lean) | Two Gaussian rays with the same initial direction, on a bounded region (paper: `res:clean-series`, resolvent bound) | `CleanSeriesLocal` |
| [SmallArcRaysFar](RTS/Bias/SmallArcs/SmallArcRaysFar.lean) | Two Gaussian rays with the same initial angle, away from the origin (paper: `res:clean-series`, resolvent bound) | `CleanSeriesRadial` |
| [SmallArcMoments](RTS/Bias/SmallArcs/SmallArcMoments.lean) | Moments of `(R, q)` under `π ⊗ unif` (paper: `res:clean-series`) | `CleanSeriesMoments` |
| [SmallArcPolynomials](RTS/Bias/SmallArcs/SmallArcPolynomials.lean) | The polynomial identities behind the series of the clean bias (paper: `res:clean-series`) | `CleanSeriesPoly` |
| [SmallArcPoisson](RTS/Bias/SmallArcs/SmallArcPoisson.lean) | The Poisson equation of the refreshed Gaussian flow has a solution at small arcs (paper: `res:clean-series`) | `CleanSeriesSource` |
| [SmallArcTaylor](RTS/Bias/SmallArcs/SmallArcTaylor.lean) | Taylor expansion of the Gaussian flow on polynomials in `(R, q)` (paper: `res:clean-series`) | `CleanSeriesTaylor` |

### ShortTrajectories: regular targets, short trajectories, with exact and noisy gradients

| file | content | former name |
|---|---|---|
| [RegularTargetExamples](RTS/Bias/ShortTrajectories/RegularTargetExamples.lean) | Examples of regular targets (paper: `def:tame`) | `GapClass` |
| [MixturesLogisticRegular](RTS/Bias/ShortTrajectories/MixturesLogisticRegular.lean) | Mixtures of Gaussians and logistic regression are regular targets (paper: `def:tame`) | `GapMix` |
| [ShortTrajectoryBounds](RTS/Bias/ShortTrajectories/ShortTrajectoryBounds.lean) | Short trajectories of a regular target (paper: `thm:clean-general`, regular targets) | `GapInward` |
| [ShortDoeblin](RTS/Bias/ShortTrajectories/ShortDoeblin.lean) | Conditions on short trajectories for a Doeblin condition (paper: `thm:clean-general`, regular targets) | `GapSteer` |
| [ShortTwoTrajectories](RTS/Bias/ShortTrajectories/ShortTwoTrajectories.lean) | Two short trajectories spread the mass (paper: `thm:clean-general`, regular targets) | `GapTwo` |
| [ShortErgodicity](RTS/Bias/ShortTrajectories/ShortErgodicity.lean) | The radius of the ball that carries the common part (used for `thm:clean-general`) | `GapErg` |
| [ShortFlow](RTS/Bias/ShortTrajectories/ShortFlow.lean) | The flow inherits the properties of the short discrete trajectories (paper: `prop:short`) | `GapFlow` |
| [ShortLengthsFromOne](RTS/Bias/ShortTrajectories/ShortLengthsFromOne.lean) | Inequalities in `L²` | `GapSmall` |
| [FlowContractsL2](RTS/Bias/ShortTrajectories/FlowContractsL2.lean) | The refreshed flow is reversible (paper: `thm:gauss-clean`(i), `thm:clean-general`) | `GapL2` |
| [ShortExpansions](RTS/Bias/ShortTrajectories/ShortExpansions.lean) | Functions with at most exponential growth in the position (paper: `thm:clean-general`) | `GapExp` |
| [SplittingStepBound](RTS/Bias/ShortTrajectories/SplittingStepBound.lean) | The one-step bound for every palindromic splitting (paper: last sentence of `thm:clean-general`) | `GapWord` |
| [ShortNoisyChains](RTS/Bias/ShortTrajectories/ShortNoisyChains.lean) | Noise vectors and noise levels of a trajectory (used for `res:tempering`(i), `res:state-noise`, `thm:gauss`, `prop:detemper`) | `GapNoise` |
| [ShortNoisyDoeblin](RTS/Bias/ShortTrajectories/ShortNoisyDoeblin.lean) | A Doeblin condition for short trajectories with noise (paper: `res:tempering`, `res:state-noise`, `thm:gauss`) | `GapNoiseDoeblin` |
| [ShortNoisyTrajectories](RTS/Bias/ShortTrajectories/ShortNoisyTrajectories.lean) | Short trajectories with noise (paper: `res:tempering`, `res:state-noise`, `thm:gauss`) | `GapNoisePath` |

### EveryLength: regular targets, every trajectory length

| file | content | former name |
|---|---|---|
| [ReachablePoints](RTS/Bias/EveryLength/ReachablePoints.lean) | One class of points that reach each other (paper: `thm:every-length`, access) | `ClasReach` |
| [VisitOpenSets](RTS/Bias/EveryLength/VisitOpenSets.lean) | Chains near a flow visit every open set (paper: `thm:every-length`, access) | `ClasVisit` |
| [TwoTrajectoriesNearFlow](RTS/Bias/EveryLength/TwoTrajectoriesNearFlow.lean) | Two trajectories near a flow (paper: `thm:every-length`, common part) | `ClasPair` |
| [AlmostLinearMaps](RTS/Bias/EveryLength/AlmostLinearMaps.lean) | Maps that are almost linear on a ball (paper: `thm:every-length`, common part) | `ClasSlice` |
| [TwoTrajectoriesCommonPart](RTS/Bias/EveryLength/TwoTrajectoriesCommonPart.lean) | Two trajectories with fresh directions have a common part (paper: `thm:every-length`, common part) | `ClasLocal` |
| [DoeblinAccessRank](RTS/Bias/EveryLength/DoeblinAccessRank.lean) | Two trajectories from a point of full rank cover an open set (paper: `thm:every-length`, common part) | `ClasDoeb` |
| [FixedLengthInputs](RTS/Bias/EveryLength/FixedLengthInputs.lean) | Two inputs for the chain with a fixed length (paper: `thm:every-length`) | `ClasNear` |
| [CompositionTrajectories](RTS/Bias/EveryLength/CompositionTrajectories.lean) | Trajectories of compositions with nonnegative arcs (paper: `thm:every-length`) | `ClasWord` |
| [ErgodicEveryLength](RTS/Bias/EveryLength/ErgodicEveryLength.lean) | Geometric ergodicity at every trajectory length (paper: `thm:every-length`) | `ClasErg` |
| [UniformErgodicEveryLength](RTS/Bias/EveryLength/UniformErgodicEveryLength.lean) | Uniform ergodicity at every trajectory length (paper: `thm:every-length`) | `ClasUErg` |
| [BiasEveryLength](RTS/Bias/EveryLength/BiasEveryLength.lean) | The results on the leading bias at every trajectory length (paper: `res:poisson`, `thm:gauss`, `res:tempering`, `prop:random-length`) | `ClasMain` |
| [EveryLengthStatements](RTS/Bias/EveryLength/EveryLengthStatements.lean) | The results at every trajectory length in the words of the paper (paper: `thm:every-length`, `prop:noisy-records`) | `ClasPaper` |
| [LeastEnergyPolygons](RTS/Bias/EveryLength/LeastEnergyPolygons.lean) | Polygons of least energy in a ball | `LeavPoly` |
| [PolygonEdgeAgainstFlow](RTS/Bias/EveryLength/PolygonEdgeAgainstFlow.lean) | One edge of a polygon against the flow | `LeavStep` |
| [RayLeavesBall](RTS/Bias/EveryLength/RayLeavesBall.lean) | From every point and for every ball some ray leaves the ball | `LeavMain` |
| [RaysStrongField](RTS/Bias/EveryLength/RaysStrongField.lean) | Two rays in a strong and almost constant field (paper: `thm:every-length`, far points) | `OntoRay` |
| [PairsStrongField](RTS/Bias/EveryLength/PairsStrongField.lean) | Two trajectories in a strong field cover an open set (paper: `thm:every-length`, far points) | `OntoPair` |
| [PairsCoverOpenSet](RTS/Bias/EveryLength/PairsCoverOpenSet.lean) | Two trajectories cover an open set at far points of a regular target (paper: `thm:every-length`) | `OntoMain` |
| [CommonPartOfChain](RTS/Bias/EveryLength/CommonPartOfChain.lean) | A common part for the positions of the noisy sampler and of the refreshed motion | namespace `RTS.CommonPartOfChain` |

### RandomLength: random trajectory lengths and random schemes

| file | content | former name |
|---|---|---|
| [NearShortLength](RTS/Bias/RandomLength/NearShortLength.lean) | Trajectories with a length near a short reference length (paper: `prop:random-length`) | `VaryShort` |
| [RandomLengthDrift](RTS/Bias/RandomLength/RandomLengthDrift.lean) | The drift condition for a random number of steps (paper: `prop:random-length`) | `VaryDrift` |
| [RandomNumberTrajectories](RTS/Bias/RandomLength/RandomNumberTrajectories.lean) | Trajectories with a random number of steps (paper: `prop:random-length`) | `VaryMix` |
| [RandomLengthErgodic](RTS/Bias/RandomLength/RandomLengthErgodic.lean) | Uniform geometric ergodicity for random trajectory lengths, every bound `S` of the lengths (paper: `prop:random-length`(i)) | `VaryErg` |
| [LengthMeans](RTS/Bias/RandomLength/LengthMeans.lean) | Means over the length of a trajectory (paper: `prop:random-length`(ii)) | `VaryAvg` |
| [RandomLengthBias](RTS/Bias/RandomLength/RandomLengthBias.lean) | The chain with a random number of steps as a family for the first-order theorem (paper: `prop:random-length`(ii)) | `VaryBias` |
| [RefreshAsReversal](RTS/Bias/RandomLength/RefreshAsReversal.lean) | The law of a perturbed direction (paper: `prop:random-length`) | `ZigRev` |
| [TrajectorySecondDifferences](RTS/Bias/RandomLength/TrajectorySecondDifferences.lean) | Second differences of trajectories (paper: `prop:random-length`) | `ZigSec` |
| [OppositeDirections](RTS/Bias/RandomLength/OppositeDirections.lean) | Two trajectories in almost opposite directions (paper: `prop:random-length`) | `ZigLan` |
| [NoisyNearClean](RTS/Bias/RandomLength/NoisyNearClean.lean) | Noisy trajectories near clean ones, uniformly on bounded sets (paper: `prop:random-length`) | `ZigNoise` |
| [ErgodicInfiniteSupport](RTS/Bias/RandomLength/ErgodicInfiniteSupport.lean) | Laws of the number of steps and pairs of exact trajectories (paper: `prop:random-length`(i)) | `ZigErg` |
| [RandomLengthBiasGeneral](RTS/Bias/RandomLength/RandomLengthBiasGeneral.lean) | The bias of the chain with random lengths, from its ergodicity alone (paper: `prop:random-length`(ii)) | `ZigBias` |
| [JitterWindowTempering](RTS/Bias/RandomLength/JitterWindowTempering.lean) | Random lengths and a constant noise level (paper: `prop:random-length`(iii)) | `ZigTemper` |
| [UniformIntegerLengths](RTS/Bias/RandomLength/UniformIntegerLengths.lean) | The uniform law on the integers between two bounds (paper: `prop:random-length`, the example) | `ZigRound` |
| [MixedSchemeTrajectories](RTS/Bias/RandomLength/MixedSchemeTrajectories.lean) | Trajectories whose steps use different schemes (paper: `prop:random-scheme`) | `MixtWord` |
| [MixedSchemeEnergy](RTS/Bias/RandomLength/MixedSchemeEnergy.lean) | The energy error of steps with different schemes to first order (paper: `prop:random-scheme`) | `MixtLimit` |
| [MixedSchemeBias](RTS/Bias/RandomLength/MixedSchemeBias.lean) | The Poisson equation for the mean of several schemes (paper: `prop:random-scheme`) | `MixtBias` |
| [RandomSchemeEveryTarget](RTS/Bias/RandomLength/RandomSchemeEveryTarget.lean) | The function of a composition, for every regular target (paper: `prop:random-scheme`) | `NanyMix` |

### Overdamped: the Poisson equation of the overdamped Langevin generator

| file | content | former name |
|---|---|---|
| [OverdampedEulerChain](RTS/Bias/Overdamped/OverdampedEulerChain.lean) | The Euler chain of the overdamped Langevin equation and its shift formula (paper: `prop:langevin-poisson`) | `OverChain` |
| [OverdampedMoments](RTS/Bias/Overdamped/OverdampedMoments.lean) | Exponential moments and the semigroup property (paper: `prop:langevin-poisson`) | `OverDrift` |
| [OverdampedDensityBounds](RTS/Bias/Overdamped/OverdampedDensityBounds.lean) | Uniform bounds for the density of a moved start (paper: `prop:langevin-poisson`) | `OverBounds` |
| [OverdampedDecay](RTS/Bias/Overdamped/OverdampedDecay.lean) | Geometric decay of the chain, uniformly in the step (paper: `prop:langevin-poisson`) | `OverDecay` |
| [OverdampedStartDerivatives](RTS/Bias/Overdamped/OverdampedStartDerivatives.lean) | Derivatives of all orders of the chain in its start (paper: `prop:langevin-poisson`) | `OverSmooth` |
| [OverdampedDerivativesAllTimes](RTS/Bias/Overdamped/OverdampedDerivativesAllTimes.lean) | Derivatives of the chain's expectations at all times (paper: `prop:langevin-poisson`) | `OverDeriv` |
| [OverdampedOneStep](RTS/Bias/Overdamped/OverdampedOneStep.lean) | One step against the generator (paper: `prop:langevin-poisson`) | `OverStep` |
| [OverdampedDecaySum](RTS/Bias/Overdamped/OverdampedDecaySum.lean) | The sum of the decaying expectations (paper: `prop:langevin-poisson`) | `OverPotential` |
| [OverdampedPoisson](RTS/Bias/Overdamped/OverdampedPoisson.lean) | The Poisson equation of the overdamped Langevin diffusion (paper: `prop:langevin-poisson`) | `OverLimit` |

### AveragedStep: one step with noisy gradients, averaged over the noise

| file | content | former name |
|---|---|---|
| [KickRapidityVector](RTS/Bias/AveragedStep/KickRapidityVector.lean) | The kick as a smooth function of the rapidity vector (paper: `thm:averaged`, `lem:onestep-reg`) | `AvgKick` |
| [KickRapidityExpansion](RTS/Bias/AveragedStep/KickRapidityExpansion.lean) | Expansion of the kick in its rapidity vector (paper: `thm:averaged`, `lem:onestep-reg`, `lem:g4`) | `AvgExpand` |
| [TaylorChains](RTS/Bias/AveragedStep/TaylorChains.lean) | Taylor expansions with uniform constants (paper: `thm:averaged`, `lem:onestep-noise`) | `AvgTaylor` |
| [GaussianSecondDifferences](RTS/Bias/AveragedStep/GaussianSecondDifferences.lean) | Gaussian averages of second differences (paper: `thm:averaged`, `lem:onestep-noise`) | `AvgGauss` |
| [NoisyKickMean](RTS/Bias/AveragedStep/NoisyKickMean.lean) | Mean effect of isotropic noise in one kick (paper: `thm:averaged`, `lem:onestep-noise`, `lem:g4`) | `AvgRay` |
| [NoisyKickMeanContinued](RTS/Bias/AveragedStep/NoisyKickMeanContinued.lean) | Mean effect of isotropic noise in one kick, continued (paper: `thm:averaged`, `lem:onestep-noise`) | `AvgMean` |
| [NoisyKickExpansions](RTS/Bias/AveragedStep/NoisyKickExpansions.lean) | Mean effect of isotropic noise in one kick, the three expansions | `AvgKickMean` |
| [NoisyKickOnDensities](RTS/Bias/AveragedStep/NoisyKickOnDensities.lean) | The noise part of a kick acting on densities (paper: `thm:averaged`, `lem:onestep-noise`) | `AvgNoise` |
| [AveragedSplittingNoise](RTS/Bias/AveragedStep/AveragedSplittingNoise.lean) | Averaged noise in a splitting step (paper: `thm:averaged`(ii), `res:schemes`, `prop:detemper`(i)) | `AvgWord` |
| [AveragedStepLaw](RTS/Bias/AveragedStep/AveragedStepLaw.lean) | The density of a step with averaged gradient noise (paper: `eq:onestep-G`, `thm:averaged`, `res:schemes`) | `AvgStep` |
| [GaussianLaplacian](RTS/Bias/AveragedStep/GaussianLaplacian.lean) | Gaussian averages to second order (paper: `thm:averaged`(i), `prop:friction`) | `AvgLap` |
| [SphericalLaplacian](RTS/Bias/AveragedStep/SphericalLaplacian.lean) | The spherical Laplacian of linear and quadratic functions (paper: `thm:onestep`, `prop:friction`) | `AvgLapQ` |
| [AveragedStepOnFunctions](RTS/Bias/AveragedStep/AveragedStepOnFunctions.lean) | The averaged DKD step on functions (paper: `thm:averaged`(i), `prop:friction`) | `AvgFriction` |
| [NoiseSource](RTS/Bias/AveragedStep/NoiseSource.lean) | The noise source of a splitting step (paper: `thm:averaged`(ii), `res:schemes`, `prop:detemper`(i)) | `AvgSource` |
| [NoiseSourceDkd](RTS/Bias/AveragedStep/NoiseSourceDkd.lean) | The initial density of the averaged step (paper: `thm:averaged`) | `AvgG4` |
| [NoiseSourceFourthOrder](RTS/Bias/AveragedStep/NoiseSourceFourthOrder.lean) | The noise source to fourth order (paper: `lem:g4`, `lem:onestep-noise`, `thm:averaged`(iii)) | `AvgFourth` |
| [BackwardFlowEnergy](RTS/Bias/AveragedStep/BackwardFlowEnergy.lean) | The energy along the inverse step (paper: `thm:averaged`(iii), `lem:g4`, `thm:onestep`) | `AvgFlow` |
| [ShadowNoiseTerm](RTS/Bias/AveragedStep/ShadowNoiseTerm.lean) | The noise term of the modified density (paper: `lem:onestep-noise`) | `AvgShadowNoise` |
| [TemperedOneStep](RTS/Bias/AveragedStep/TemperedOneStep.lean) | One averaged DKD step on the tempered modified density (paper: `lem:onestep-noise`, `thm:onestep`) | `AvgOneStep` |
| [TemperedLeadingOrder](RTS/Bias/AveragedStep/TemperedLeadingOrder.lean) | The averaged density after a word is linear in the start density (paper: `res:schemes`, `thm:averaged`(iii)) | `AvgTemper` |
| [SchemeNoiseConstants](RTS/Bias/AveragedStep/SchemeNoiseConstants.lean) | The noise constants of a sequence of steps (paper: `res:schemes`) | `AvgSchemes` |
| [AveragedStepGaussian](RTS/Bias/AveragedStep/AveragedStepGaussian.lean) | The averaged step under friction scaling (paper: `prop:friction`) | `AvgInst` |
| [AveragedStepExamples](RTS/Bias/AveragedStep/AveragedStepExamples.lean) | One averaged step on the standard Gaussian (paper: `thm:onestep`) | `AvgExample` |
| [NoisePartUniformBound](RTS/Bias/AveragedStep/NoisePartUniformBound.lean) | The noise part of a turn for all functions with bounded derivatives | namespace `RTS.NoisePartUniformBound` |
| [NoisyTurnMeans](RTS/Bias/AveragedStep/NoisyTurnMeans.lean) | The mean velocity and the mean square of its components after one noisy step | namespace `RTS.NoisyTurnMeans` |

### NoisyChain: the stationary law with weak gradient noise (tempering)

| file | content | former name |
|---|---|---|
| [NoisyStepUniform](RTS/Bias/NoisyChain/NoisyStepUniform.lean) | One noisy DKD step, uniformly in the start (paper: `thm:averaged`(ii), `lem:onestep-noise`) | `BiasOne` |
| [NoisyStepMeanWeight](RTS/Bias/NoisyChain/NoisyStepMeanWeight.lean) | The mean weight of one noisy step (paper: `thm:averaged`(ii), `lem:onestep-noise`) | `BiasMean`, namespace `RTS.BiasOne` |
| [NoisyStepThirdOrder](RTS/Bias/NoisyChain/NoisyStepThirdOrder.lean) | The mean weight of one noisy step to third order (paper: `thm:averaged`(ii), `res:state-noise`(i)) | `BiasLocal`, namespace `RTS.BiasOne` |
| [TrajectoryWeights](RTS/Bias/NoisyChain/TrajectoryWeights.lean) | Weights along noisy trajectories (paper: `thm:gauss`, `res:tempering`) | `BiasExp` |
| [WeightedTrajectoryMean](RTS/Bias/NoisyChain/WeightedTrajectoryMean.lean) | Noisy trajectories follow the flow in the weighted mean (paper: `thm:gauss`, `res:tempering`) | `BiasAvg`, namespace `RTS.BiasExp` |
| [RescaledWeight](RTS/Bias/NoisyChain/RescaledWeight.lean) | The rescaled weight of a noisy trajectory (paper: `thm:gauss`, `res:tempering`, `res:state-noise`) | `BiasConv`, namespace `RTS.BiasExp` |
| [NoisyBiasSource](RTS/Bias/NoisyChain/NoisyBiasSource.lean) | The source of the bias of a noisy chain (paper: `thm:gauss`, `res:tempering`, `res:state-noise`) | `BiasNsrc`, namespace `RTS.BiasExp` |
| [NoisyChainDensity](RTS/Bias/NoisyChain/NoisyChainDensity.lean) | Density and adjoint of the chain with noise (paper: `thm:gauss`, `res:tempering`, `res:state-noise`) | `BiasDens`, namespace `RTS.BiasExp` |
| [NoisyChainBias](RTS/Bias/NoisyChain/NoisyChainBias.lean) | The bias of the chain with noisy scores (paper: `thm:gauss`, `res:tempering`, `res:state-noise`, `prop:detemper`) | `BiasNoise` |
| [NoiseTempers](RTS/Bias/NoisyChain/NoiseTempers.lean) | The leading bias with weak score noise (paper: `thm:gauss`, `res:tempering`(i), `res:state-noise`, `prop:detemper`) | `BiasSigma`, namespace `RTS.BiasNoise` |
| [EveryStepRecords](RTS/Bias/NoisyChain/EveryStepRecords.lean) | Every-step records (paper: `res:tempering`(i), `res:poisson`, `res:state-noise`(ii)) | `BiasStep`, namespace `RTS.BiasNoise` |
| [TemperingEveryRecord](RTS/Bias/NoisyChain/TemperingEveryRecord.lean) | Weak score noise tempers the target at every record (paper: `thm:gauss`, `res:tempering`(i), `prop:detemper`, `res:poisson`) | `BiasTemper`, namespace `RTS.BiasNoise` |
| [NoiseTheoremWording](RTS/Bias/NoisyChain/NoiseTheoremWording.lean) | Links between the wording of the paper and the statements of the noise theorems (paper: `thm:gauss`, `res:tempering`(i)) | `BiasMatch`, namespace `RTS.BiasNoise` |
| [NoiseStatements](RTS/Bias/NoisyChain/NoiseStatements.lean) | The noise theorems in the words of the paper (paper: `lem:noisy-weights`(ii), `prop:noisy-records`) | `BiasWords`, namespace `RTS.BiasNoise` |
| [NoRefreshChain](RTS/Bias/NoisyChain/NoRefreshChain.lean) | The chain without partial refreshment (tool for `res:finiteD`(i)) | `FinDBase` |
| [KickedDirectionNullSets](RTS/Bias/NoisyChain/KickedDirectionNullSets.lean) | Null sets of the kicked direction (part of `res:finiteD`(i)) | `FinDNull` |

### GaussianRemainder: the flow on the Gaussian in two variables

| file | content | former name |
|---|---|---|
| [BiasDensityRegularity](RTS/Bias/GaussianRemainder/BiasDensityRegularity.lean) | The flow on the Gaussian in the variables `\|x\|²` and `x·u` (paper: `thm:gauss-clean`) | `CausticSol` |

### NoisySchemes: the noise shift of KDK, RDKD and random splittings

| file | content | former name |
|---|---|---|
| [NoisyWords](RTS/Bias/NoisySchemes/NoisyWords.lean) | Words with independent noise at every kick (paper: `prop:noisy-scheme`) | `NmixWord` |
| [NoisyWordsNearFlow](RTS/Bias/NoisySchemes/NoisyWordsNearFlow.lean) | Noisy trajectories and the flow (paper: `prop:noisy-scheme`) | `NmixNear` |
| [NoisyWordWeight](RTS/Bias/NoisySchemes/NoisyWordWeight.lean) | The effect of the noise on the mean weight of a word (paper: `prop:noisy-scheme`) | `NmixGrow` |
| [NoisyWordOneStep](RTS/Bias/NoisySchemes/NoisyWordOneStep.lean) | The change of the mean weight by one step to third order (paper: `prop:noisy-scheme`) | `NmixLocal` |
| [NoisyWordTrajectoryWeight](RTS/Bias/NoisySchemes/NoisyWordTrajectoryWeight.lean) | The mean weight of a trajectory to second order (paper: `prop:noisy-scheme`(ii), (iii)) | `NmixSum` |
| [MergedKicks](RTS/Bias/NoisySchemes/MergedKicks.lean) | Trajectories in which the end kicks of adjacent steps merge (paper: `prop:noisy-scheme`) | `NmixMerge` |
| [LongTrajectoryNoiseConstant](RTS/Bias/NoisySchemes/LongTrajectoryNoiseConstant.lean) | The noise constant of a long trajectory (paper: `prop:noisy-scheme`(iii)) | `NmixConst` |
| [NoisyRandomStepChain](RTS/Bias/NoisySchemes/NoisyRandomStepChain.lean) | The refreshed chain with noisy scores and random steps (paper: `prop:noisy-scheme`, compare `lem:gc-identity`) | `NmixChain` |
| [NoisyRandomStepDensity](RTS/Bias/NoisySchemes/NoisyRandomStepDensity.lean) | The density and the adjoint of the chain with noisy scores and random steps (paper: `prop:noisy-scheme`, compare | `NmixLimit` |
| [NoisyRandomStepMinorization](RTS/Bias/NoisySchemes/NoisyRandomStepMinorization.lean) | The path length of a word with noisy scores (paper: `prop:noisy-scheme`(i)) | `NmixMinor` |
| [NoisyRandomStepErgodic](RTS/Bias/NoisySchemes/NoisyRandomStepErgodic.lean) | A drift condition for the chain with noisy scores and random steps (paper: `prop:noisy-scheme`(i), compare `lem:gc-drift`) | `NmixErg` |
| [NoiseShiftSplittings](RTS/Bias/NoisySchemes/NoiseShiftSplittings.lean) | The noise shift of other splittings (paper: `prop:noisy-scheme`) | `NmixMain` |
| [NoiseShiftRecords](RTS/Bias/NoisySchemes/NoiseShiftRecords.lean) | The noise shift of the records (paper: `prop:noisy-scheme`(iv)) | `NmixShift` |
| [RecordsInsideTrajectory](RTS/Bias/NoisySchemes/RecordsInsideTrajectory.lean) | Records inside a trajectory (paper: `prop:noisy-scheme`(iv)) | `NmixRecord` |
| [ScoreEvaluationMean](RTS/Bias/NoisySchemes/ScoreEvaluationMean.lean) | The mean over all score evaluations of RDKD (paper: `prop:noisy-scheme`(iv)) | `NmixReads` |
| [NoiseShiftWithRecords](RTS/Bias/NoisySchemes/NoiseShiftWithRecords.lean) | The noise shift of the records for other splittings (paper: `prop:noisy-scheme`) | `NmixScheme` |
| [NoisyTrajectoryDifferences](RTS/Bias/NoisySchemes/NoisyTrajectoryDifferences.lean) | Differences of noisy trajectories with random steps (paper: `prop:noisy-scheme`(i), compare `thm:every-length`) | `NanyReg` |
| [NoisyErgodicEveryTarget](RTS/Bias/NoisySchemes/NoisyErgodicEveryTarget.lean) | Uniform ergodicity with noisy scores and random steps for every regular target (paper: `prop:noisy-scheme`(i)) | `NanyErg` |
| [NoiseShiftEveryTarget](RTS/Bias/NoisySchemes/NoiseShiftEveryTarget.lean) | The noise shift of other splittings for every regular target (paper: `prop:noisy-scheme`) | `NanyScheme` |
| [RandomVersionsOfTheStep](RTS/Bias/NoisySchemes/RandomVersionsOfTheStep.lean) | A random choice of the version of the step, for every probability | namespace `RTS.RandomVersions` |

### ReferenceSamplers: noisy ULA, HMC and SGHMC on the Gaussian, and noise that grows too fast

| file | content | former name |
|---|---|---|
| [NoisyUla](RTS/Bias/ReferenceSamplers/NoisyUla.lean) | Noisy ULA as a chain with two noise terms (paper: `thm:ula`) | `UlaNoise` |
| [SghmcStationaryLaw](RTS/Bias/ReferenceSamplers/SghmcStationaryLaw.lean) | The stationary law of SGHMC (paper: `prop:sghmc`, `prop:reference`(iii), `tab:baselines`) | `Sghmc` |
| [HmcResonance](RTS/Bias/ReferenceSamplers/HmcResonance.lean) | Linear functions are square integrable on the Gaussian (used for `thm:hmc`) | `Resonance` |
| [NoisyHmcSmallStep](RTS/Bias/ReferenceSamplers/NoisyHmcSmallStep.lean) | Noisy HMC at small steps and at resonance (paper: `thm:hmc`) | `HmcSmallStep` |
| [ConstantFrictionBias](RTS/Bias/ReferenceSamplers/ConstantFrictionBias.lean) | Bias of SGHMC with a constant friction under a noise level that varies in space (paper: `res:const-friction`) | `ConstFriction` |
| [ConstantFrictionChain](RTS/Bias/ReferenceSamplers/ConstantFrictionChain.lean) | SGHMC with a position-dependent noise level (paper: `res:const-friction`) | `ConstFrictionChain` |
| [ConstantFrictionMoments](RTS/Bias/ReferenceSamplers/ConstantFrictionMoments.lean) | The moment hierarchy of SGHMC with a position-dependent noise level (paper: `res:const-friction`) | `ConstFrictionMoments` |
| [ConstantFrictionUniform](RTS/Bias/ReferenceSamplers/ConstantFrictionUniform.lean) | Uniform constants in `res:const-friction` | `RevWCf` |
| [OneDatumNoise](RTS/Bias/ReferenceSamplers/OneDatumNoise.lean) | The noise level of one datum (paper: `def:noise`, `res:varsigma`, `eq:whitening-J`) | `OneDatum` |
| [FastGrowingNoise](RTS/Bias/ReferenceSamplers/FastGrowingNoise.lean) | Levels without mass under a stationary law (used for `app:state` and `res:state-noise`) | `TextDirEscape` |
| [StrongNoiseDirection](RTS/Bias/ReferenceSamplers/StrongNoiseDirection.lean) | The direction after a kick with strong noise (used for `app:state`) | `TextDirFar` |
| [ExponentialNoiseOneDirection](RTS/Bias/ReferenceSamplers/ExponentialNoiseOneDirection.lean) | A criterion for no stationary law when the noise level grows exponentially in one direction (used for `app:state`) | `TextDirHalf` |
| [ExponentialNoiseWithRefreshes](RTS/Bias/ReferenceSamplers/ExponentialNoiseWithRefreshes.lean) | The ray tracer with refreshes has no stationary law when the noise grows exponentially in one direction (`prop:f-unbounded`) | `TextDirRefresh` |
| [GaussianGrowthNoise](RTS/Bias/ReferenceSamplers/GaussianGrowthNoise.lean) | Noise that grows like `exp(b \|x\|²)` leaves no second moment (paper: Section 9.3 and `app:state`) | `TextDirRadial` |
| [SghmcNoStationaryLaw](RTS/Bias/ReferenceSamplers/SghmcNoStationaryLaw.lean) | SGHMC has no stationary law for large steps | namespace `RTS.SghmcNoStationaryLaw` |
| [SghmcUnboundedNoise](RTS/Bias/ReferenceSamplers/SghmcUnboundedNoise.lean) | SGHMC has no stationary distribution when the noise grows exponentially in one direction (paper: `prop:f-unbounded`) | `SghmcUnbounded` |

### BiasRemarks: claims of the running text on the step, the flow, tempering and the noise of HMC and SGHMC

| file | content | former name |
|---|---|---|
| [OneStepDefect](RTS/Bias/BiasRemarks/OneStepDefect.lean) | The normalizer of a kick is continuous | `TextCleanDefect` |
| [FlowRemarks](RTS/Bias/BiasRemarks/FlowRemarks.lean) | Claims about the flow in the running text (paper: Section 2.1) | `TextCleanFlow` |
| [IntroductionClaims](RTS/Bias/BiasRemarks/IntroductionClaims.lean) | Claims of the introduction about noisy kicks (paper: Section 1) | `TextCleanIntro` |
| [KickRemarks](RTS/Bias/BiasRemarks/KickRemarks.lean) | The direction along a kick (paper: Section 2.2, caption of `fig:kick`) | `TextCleanKick` |
| [UnrefreshedStayInPlane](RTS/Bias/BiasRemarks/UnrefreshedStayInPlane.lean) | Unrefreshed trajectories on spherically symmetric targets (paper: Section 2.2, after `def:chain`, and Section 2.4) | `TextCleanPlane` |
| [DiscreteAutocorrelation](RTS/Bias/BiasRemarks/DiscreteAutocorrelation.lean) | Discrete autocorrelation times of the reference samplers (paper: `app:cost-table`) | `TextNoiseAR` |
| [NoisyHmcEnergy](RTS/Bias/BiasRemarks/NoisyHmcEnergy.lean) | Noisy HMC: energy along a trajectory (paper: `sec:weak`) | `TextNoiseHmc` |
| [TemperingFirstOrder](RTS/Bias/BiasRemarks/TemperingFirstOrder.lean) | First-order shift under tempering (paper: `ss:gauss`, `ss:behroozi`) | `TextNoiseTemper` |
| [FreeParticle](RTS/Bias/BiasRemarks/FreeParticle.lean) | The free particle under noisy kicks: unconstrained momentum (paper: Section 2.2 and the caption of `fig:mechanism`) | `FreeParticle` |
| [FreeParticleRay](RTS/Bias/BiasRemarks/FreeParticleRay.lean) | The free particle under noisy kicks: constant speed (paper: Section 2.2 and the caption of `fig:mechanism`) | `FreeParticleRay` |
| [HmcNoiseVariance](RTS/Bias/BiasRemarks/HmcNoiseVariance.lean) | The variance that noise adds in HMC with quarter turns (paper: text before `eq:f-line-hmc`, Online Supplement) | `HmcNoiseVariance` |

## Cost

Information bounds for noisy scores and the cost of an effective sample.

### AdaptiveRuns: samplers that ask a sequence of questions, and shifts of a density

| file | content | former name |
|---|---|---|
| [GaussianOracle](RTS/Cost/AdaptiveRuns/GaussianOracle.lean) | Samplers that ask a sequence of questions (paper: `sec:cost-bound`, `lem:chi2`, `prop:cramer-rao`(i)) | `OracleModel`, namespace `RTS.Oracle` |
| [EquivariantSamplerBound](RTS/Cost/AdaptiveRuns/EquivariantSamplerBound.lean) | Shifts of a density (paper: `prop:cramer-rao`(ii),(iii)) | `OracleBounds`, namespace `RTS.Oracle` |

### Subsampling: information bounds for sequential subsampling and finite data

| file | content | former name |
|---|---|---|
| [GeneralOracleBound](RTS/Cost/Subsampling/GeneralOracleBound.lean) | Lower bounds for sequential subsampling with a general oracle (paper: `thm:floor`(i) and `thm:price`) | `CostOracle` |
| [SequentialSubsampling](RTS/Cost/Subsampling/SequentialSubsampling.lean) | The information bound for sequential subsampling (paper: `thm:floor`(i) and `thm:price`) | `CostSequential` |
| [RandomParameterBound](RTS/Cost/Subsampling/RandomParameterBound.lean) | A random parameter and stopping times (paper: `thm:floor`(i) and `thm:price`) | `CostBayes` |
| [GaussianPriorBound](RTS/Cost/Subsampling/GaussianPriorBound.lean) | The information bound with a Gaussian prior, and Gaussian score noise of any covariance (paper: `thm:floor`(i) and `thm:price`) | `CostGaussian` |
| [FiniteDataReading](RTS/Cost/Subsampling/FiniteDataReading.lean) | Reading a finite data set (paper: `prop:f-finite-data`) | `CostFinite` |
| [SingleGradientSamplers](RTS/Cost/Subsampling/SingleGradientSamplers.lean) | Samplers that evaluate gradients of single data (paper: `prop:f-finite-data`) | `CostGrad` |
| [FiniteDataRegression](RTS/Cost/Subsampling/FiniteDataRegression.lean) | Linear regression with a finite data set (paper: `prop:f-finite-data`) | `CostPass` |
| [NonGaussianNoiseBound](RTS/Cost/Subsampling/NonGaussianNoiseBound.lean) | Score noise that is not Gaussian (paper: `prop:f-laws`) | `CostLocation` |
| [BoundAttainedOneDirection](RTS/Cost/Subsampling/BoundAttainedOneDirection.lean) | The lower bound on the cost is attained (paper: `thm:price`) | `CostSharp` |
| [FloorForErrorDistributions](RTS/Cost/Subsampling/FloorForErrorDistributions.lean) | The floor for other error distributions | namespace `RTS.FloorForErrors` |
| [BatchMethods](RTS/Cost/Subsampling/BatchMethods.lean) | Adaptive methods that question a noisy oracle | `BatchMethods` |
| [BoundForBatchMethods](RTS/Cost/Subsampling/BoundForBatchMethods.lean) | The lower bound for adaptive methods with any oracle | `BatchBound` |

### CostLaw: the cost of an effective sample

| file | content | former name |
|---|---|---|
| [EstimatedCovarianceExcess](RTS/Cost/CostLaw/EstimatedCovarianceExcess.lean) | The excess of the midpoint step with an estimated covariance (paper: text after `thm:midpoint`(iii)) | `MidpointOrder` |
| [RandomRecursionMoments](RTS/Cost/CostLaw/RandomRecursionMoments.lean) | Second moments of a random linear recursion (paper: `thm:control`) | `CostDecay` |
| [RandomRecursionAverages](RTS/Cost/CostLaw/RandomRecursionAverages.lean) | Averages along a random linear recursion (paper: `prop:recursion`) | `CostLinear` |
| [BatchDampingCost](RTS/Cost/CostLaw/BatchDampingCost.lean) | The cost of an average for a damping from the batch (paper: `thm:cost-law`) | `CostStep` |
| [CostUnderStepRule](RTS/Cost/CostLaw/CostUnderStepRule.lean) | Two lemmas for the cost law under the step rule of the algorithm (paper: `thm:cost-law`) | `CostRule` |
| [CostTwoHalves](RTS/Cost/CostLaw/CostTwoHalves.lean) | The cost law of the algorithm with the damping from two halves of the batch (paper: `thm:cost-law`) | `CostHalves` |
| [EffectiveSampleCost](RTS/Cost/CostLaw/EffectiveSampleCost.lean) | The cost of one effective sample in datum-gradients (paper: the cost `c(w)` of `thm:price`) | `CostLaw` |
| [LeverageRegression](RTS/Cost/CostLaw/LeverageRegression.lean) | Effective dimension and control variates in linear regression (paper: `prop:deff`) | `CostRegression` |
| [CostLawNumbers](RTS/Cost/CostLaw/CostLawNumbers.lean) | Special cases in the text on the cost law (paper: the text after `thm:cost-law` and `prop:deff`) | `CostText` |
| [CurvatureOfBatchChain](RTS/Cost/CostLaw/CurvatureOfBatchChain.lean) | The mini-batch chain with the curvature of the batch (paper: `thm:control`) | `CostChain` |
| [ControlVariateCost](RTS/Cost/CostLaw/ControlVariateCost.lean) | The cost of an average with a control variate (paper: `thm:control`) | `CostControl` |
| [StateDependentNoiseCost](RTS/Cost/CostLaw/StateDependentNoiseCost.lean) | The setting of a noise that depends on the state (paper: `thm:control`(v)) | `CostState` |
| [ReferencePointRegression](RTS/Cost/CostLaw/ReferencePointRegression.lean) | Linear regression with reference points, from end to end (paper: `prop:reference-points`) | `CostReference` |
| [KickErrorCovariance](RTS/Cost/CostLaw/KickErrorCovariance.lean) | The covariance of the kick error in the invariant state (paper: `thm:control`(i)) | `RevCCov` |
| [SecondMomentBoundedError](RTS/Cost/CostLaw/SecondMomentBoundedError.lean) | The second moment of a sum along a random linear recursion with a bounded error (paper: `prop:recursion`(ii)) | `RvDRate` |
| [ProjectionRemarks](RTS/Cost/CostLaw/ProjectionRemarks.lean) | Control variates (paper: running text) | `TextDirPlane` |
| [ScalarFrictionRemark](RTS/Cost/CostLaw/ScalarFrictionRemark.lean) | SGHMC with a scalar friction under anisotropic noise (paper: Sections 7 and 10, running text) | `TextDirScalar` |

### Sghmc: the average of a run of SGHMC for every distribution of the errors

| file | content | former name |
|---|---|---|
| [SghmcLongRun](RTS/Cost/Sghmc/SghmcLongRun.lean) | A long run of SGHMC, part 2: the mean squared error of the average (paper on the ray tracer, online appendix: `prop:f-sghmc`(ii)) | namespace `RTS.SghmcCost` |
| [SghmcMoments](RTS/Cost/Sghmc/SghmcMoments.lean) | A long run of SGHMC, part 1: second moments (paper on the ray tracer, online appendix: `prop:f-sghmc`) | namespace `RTS.SghmcCost` |
| [SghmcOneLaw](RTS/Cost/Sghmc/SghmcOneLaw.lean) | SGHMC has exactly one stationary law at small steps (paper on the ray tracer, online appendix: `prop:f-sghmc`(i)) | namespace `RTS.SghmcCost` |

## HighDim

Exact gradients in high dimension.

### ExactGradients: radius and coordinates of the refreshed chain with exact gradients

| file | content | former name |
|---|---|---|
| [TemperingHighDim](RTS/HighDim/ExactGradients/TemperingHighDim.lean) | The limit map for noise at a fixed variance and full refreshes (paper: `res:tempering`(ii)) | `RadiusTemper` |
| [CleanLimitStability](RTS/HighDim/ExactGradients/CleanLimitStability.lean) | The derivative of the limit map at its fixed point (paper: `thm:limit-chain`(i)) | `LimitStability` |
| [ReducedFlowNoReturn](RTS/HighDim/ExactGradients/ReducedFlowNoReturn.lean) | The reduced flow does not return to `Q = 0` up to time `π/√2` (paper: `hyp:L`, first step) | `RadiusFlow` |
| [LimitMapFollowsFlow](RTS/HighDim/ExactGradients/LimitMapFollowsFlow.lean) | Trajectories of the limit map follow the limit flow (paper: `hyp:L`) | `RadiusMap` |
| [LimitMapAllNoise](RTS/HighDim/ExactGradients/LimitMapAllNoise.lean) | One step of the limit map for all noise levels `σ ≥ 0` (paper: `hyp:L`, `ass:C`) | `RadiusStep` |
| [TrajectoryFromLargeRadius](RTS/HighDim/ExactGradients/TrajectoryFromLargeRadius.lean) | A trajectory from a large radius ends at a smaller one (paper: `hyp:L`, `ass:C`) | `RadiusFar` |
| [RefreshedMapAttraction](RTS/HighDim/ExactGradients/RefreshedMapAttraction.lean) | Global attraction of the refreshed limit map (paper: `hyp:L`, `thm:limit-chain`, `ass:C`) | `RadiusAttract` |
| [TrajectoryCoordinates](RTS/HighDim/ExactGradients/TrajectoryCoordinates.lean) | The coordinates along a trajectory (paper: `thm:limit-chain`(iii)) | `RadiusTraj` |
| [StatisticConcentration](RTS/HighDim/ExactGradients/StatisticConcentration.lean) | Concentration of a one-dimensional statistic from attraction and a drift (paper: `hyp:L`, `ass:C`) | `RadiusRate` |
| [CleanRadiusChain](RTS/HighDim/ExactGradients/CleanRadiusChain.lean) | The refreshed chain with exact gradients: concentration of the radius (paper: `hyp:L`) | `RadiusChain` |
| [CleanRadiusConcentration](RTS/HighDim/ExactGradients/CleanRadiusConcentration.lean) | Radius concentration for the refreshed chain with exact gradients (paper: `hyp:L`) | `RadiusExact` |
| [CleanStationaryLaws](RTS/HighDim/ExactGradients/CleanStationaryLaws.lean) | Stationary laws of the refreshed chain with exact gradients | `RadiusMean` |
| [CleanRadiusStatement](RTS/HighDim/ExactGradients/CleanRadiusStatement.lean) | Radius concentration with exact gradients (paper: `hyp:L`, `ass:C`(i)) | `RadiusHyp` |
| [HighDimBias](RTS/HighDim/ExactGradients/HighDimBias.lean) | The refreshed chain as the clean chain of `BiasGauss` (paper: `res:largeD-bias`) | `RadiusBias` |
| [SmallArcBiasEveryDimension](RTS/HighDim/ExactGradients/SmallArcBiasEveryDimension.lean) | The bias of the refreshed chain on `N(0, I_D)` at small arcs in every dimension `D ≥ 2` (paper: `res:largeD-bias`(ii)) | `RevJDim` |
| [LimitScalars](RTS/HighDim/ExactGradients/LimitScalars.lean) | Scalars of the refreshed chain in high dimension (paper: `ass:C`(i), `thm:limit-chain`) | `RadiusLimit` |
| [PolarLaws](RTS/HighDim/ExactGradients/PolarLaws.lean) | Rotation-invariant laws and the refreshed chain (paper: `hyp:L`, `thm:limit-chain`) | `RadiusPolar` |
| [MarginalsTotalVariation](RTS/HighDim/ExactGradients/MarginalsTotalVariation.lean) | Marginals of rotation-invariant laws in total variation (paper: `thm:limit-chain`(ii)) | `RadiusMarginal` |
| [RadialMapTotalVariation](RTS/HighDim/ExactGradients/RadialMapTotalVariation.lean) | A radial map close to a multiple of the identity, in total variation (paper: `thm:limit-chain`(ii)) | `RadiusTV` |
| [GaussianHighDim](RTS/HighDim/ExactGradients/GaussianHighDim.lean) | Standard normal vectors in growing dimension (paper: `thm:limit-chain`(ii), (iii)) | `RadiusGauss` |
| [LinearProcesses](RTS/HighDim/ExactGradients/LinearProcesses.lean) | Processes that are asymptotically linear with independent noise (paper: `res:radial`, `thm:limit-chain`, `thm:unadjusted`) | `RadiusProcess` |
| [RefreshedCoordinates](RTS/HighDim/ExactGradients/RefreshedCoordinates.lean) | The coordinate process of the refreshed chain in high dimension (paper: `thm:limit-chain`(ii), (iii)) | `RadiusCoord` |
| [CorrelationLimits](RTS/HighDim/ExactGradients/CorrelationLimits.lean) | Correlations under convergence in law (paper: `thm:limit-chain`(iii), `thm:unadjusted`) | `RadiusCorr` |
| [ObservableAutocorrelations](RTS/HighDim/ExactGradients/ObservableAutocorrelations.lean) | Scalar autoregressions with normal noise (paper: `thm:limit-chain`(iii), `thm:unadjusted`) | `RadiusPair` |
| [LimitMapDerivative](RTS/HighDim/ExactGradients/LimitMapDerivative.lean) | The derivative of the limit map, jointly in the step and the state (paper: `thm:limit-chain`(i), `thm:unadjusted`) | `RadiusJac` |
| [RefreshedRadiusFluctuations](RTS/HighDim/ExactGradients/RefreshedRadiusFluctuations.lean) | Fluctuations of the radius of the refreshed chain (paper: `thm:limit-chain`(iv), `thm:unadjusted`) | `RadiusFluct` |
| [RefreshedAutocorrelations](RTS/HighDim/ExactGradients/RefreshedAutocorrelations.lean) | Autocorrelations of the refreshed chain in high dimension (paper: `thm:limit-chain`, `thm:unadjusted`) | `RadiusLag` |
| [LimitChainRange](RTS/HighDim/ExactGradients/LimitChainRange.lean) | The limit chain over the range of trajectories (paper: `thm:limit-chain`(ii)-(iv), `ass:C`(i)) | `RadiusRange` |
| [UnadjustedHmc](RTS/HighDim/ExactGradients/UnadjustedHmc.lean) | Moments of a standard normal momentum (paper: `thm:unadjusted`) | `RadiusHmc` |
| [VarianceAtFixedStep](RTS/HighDim/ExactGradients/VarianceAtFixedStep.lean) | The variance on a standard normal target at a fixed step | namespace `RTS.FixedStepVariance` |
| [RadialMapSlope](RTS/HighDim/ExactGradients/RadialMapSlope.lean) | The slope of the radial map at the typical shell (paper: `sec:s-mode`, `sec:f-equilibrium`) | `RadialMapSlope` |
| [RescaledScores](RTS/HighDim/ExactGradients/RescaledScores.lean) | Rescaled scores on a standard normal target (paper: `eq:f-rescaled`) | `RescaledScores` |

### MeanField: the collective mode of a product target

| file | content | former name |
|---|---|---|
| [ProductStationaryLaw](RTS/HighDim/MeanField/ProductStationaryLaw.lean) | The stationary law of the ray tracer on a product target (paper: `res:mean-field`) | `MeanStart` |
| [CoordinateAverages](RTS/HighDim/MeanField/CoordinateAverages.lean) | Averages over the coordinates under the stationary law (paper: `res:mean-field`) | `MeanLln` |
| [FreeCoordinateMotion](RTS/HighDim/MeanField/FreeCoordinateMotion.lean) | The free motion of one coordinate (paper: `res:mean-field`) | `MeanFree` |
| [LinearResponse](RTS/HighDim/MeanField/LinearResponse.lean) | The linear response of one coordinate (paper: `res:mean-field`) | `MeanResponse` |
| [DuhamelIdentity](RTS/HighDim/MeanField/DuhamelIdentity.lean) | The ray in coordinates and the Duhamel identity (paper: `res:mean-field`) | `MeanDuhamel` |
| [RayCovariances](RTS/HighDim/MeanField/RayCovariances.lean) | Covariances along the ray for product targets (paper: `res:mean-field`) | `MeanCorrelation` |
| [CollectiveMode](RTS/HighDim/MeanField/CollectiveMode.lean) | The collective mode of a product target (paper: `res:mean-field`) | `MeanField` |
| [CollectiveModeExamples](RTS/HighDim/MeanField/CollectiveModeExamples.lean) | The collective mode: the quartic target (paper: `res:mean-field`) | `MeanGauss` |

### ProductQuartic: the product quartic in high dimension

| file | content | former name |
|---|---|---|
| [ProductShadowModifier](RTS/HighDim/ProductQuartic/ProductShadowModifier.lean) | The shadow modifier of a product target (paper: `res:product-quartic`) | `MeanPhi` |
| [ProductEnergySmallStep](RTS/HighDim/ProductQuartic/ProductEnergySmallStep.lean) | The energy error of a product target as the step goes to zero (paper: `res:product-quartic`) | `MeanSmall` |
| [ProductEnergyHighDim](RTS/HighDim/ProductQuartic/ProductEnergyHighDim.lean) | The energy error of a product target at large dimension (paper: `res:product-quartic`) | `MeanShadow` |
| [ProductEnergyVariance](RTS/HighDim/ProductQuartic/ProductEnergyVariance.lean) | The variance of the energy error of a product target (paper: `res:product-quartic`(i)) | `MeanVar` |
| [ProductVarianceLowerBound](RTS/HighDim/ProductQuartic/ProductVarianceLowerBound.lean) | Lower bound of the limiting variance (paper: `res:product-quartic`(i)) | `MeanPositive` |
| [QuarticVariancePositive](RTS/HighDim/ProductQuartic/QuarticVariancePositive.lean) | Positivity of the limiting variance for the product quartic (paper: `res:product-quartic`(i)) | `MeanAmplitude` |
| [ProductJumpAngle](RTS/HighDim/ProductQuartic/ProductJumpAngle.lean) | The expected squared jump and the choice of the angle (paper: `res:product-quartic`(iii)) | `MeanJump` |
| [QuarticBestAngle](RTS/HighDim/ProductQuartic/QuarticBestAngle.lean) | The best angle of the adjusted sampler for the product quartic (paper: `res:product-quartic`(iii)) | `MeanTune` |
| [QuarticStatements](RTS/HighDim/ProductQuartic/QuarticStatements.lean) | The product quartic at large `D` (paper: `res:product-quartic`) | `MeanQuartic` |

## Collapse

Noise of low rank: the small-step limit and the collapse.

### LimitProcess: the small-step limit under anisotropic noise and its invariant laws

| file | content | former name |
|---|---|---|
| [GeneratorCovarianceForm](RTS/Collapse/LimitProcess/GeneratorCovarianceForm.lean) | The generator in terms of the covariance (paper: `thm:aniso`, eq. (sphsde)) | `AnisoForm` |
| [EulerSchemes](RTS/Collapse/LimitProcess/EulerSchemes.lean) | Euler schemes with bounded Lipschitz coefficients (tool for `thm:aniso`) | `AnisoEuler` |
| [PhaseSpaceSchemes](RTS/Collapse/LimitProcess/PhaseSpaceSchemes.lean) | Chains on phase space and Euler schemes (tool for `thm:aniso`) | `AnisoScheme` |
| [NoisyStepScheme](RTS/Collapse/LimitProcess/NoisyStepScheme.lean) | The noisy step is a scheme with locally Lipschitz coefficients (paper: `thm:aniso`, `prop:directional`) | `AnisoPlain` |
| [TwoSchemesCompared](RTS/Collapse/LimitProcess/TwoSchemesCompared.lean) | Two schemes with the same coefficients (tool for `thm:aniso`) | `AnisoChains` |
| [EulerStepSizes](RTS/Collapse/LimitProcess/EulerStepSizes.lean) | Euler schemes with different step sizes (tool for `thm:aniso`) | `AnisoCauchy` |
| [ChainComparison](RTS/Collapse/LimitProcess/ChainComparison.lean) | Comparing two Markov chains through one step (tool for `thm:aniso`) | `AnisoCompare` |
| [FiniteDimensionalLaws](RTS/Collapse/LimitProcess/FiniteDimensionalLaws.lean) | Finite-dimensional distributions (paper: `thm:aniso`(ii)) | `AnisoFdd` |
| [LimitSemigroup](RTS/Collapse/LimitProcess/LimitSemigroup.lean) | The limit semigroup of a scheme (paper: `thm:aniso`) | `AnisoSemigroup` |
| [LimitSemigroupKernels](RTS/Collapse/LimitProcess/LimitSemigroupKernels.lean) | The limit semigroup as Markov kernels (paper: `thm:aniso`) | `AnisoKernel` |
| [SemigroupGenerator](RTS/Collapse/LimitProcess/SemigroupGenerator.lean) | The generator of the limit semigroup (paper: `thm:aniso`) | `AnisoGenEq` |
| [NoisyChainSemigroup](RTS/Collapse/LimitProcess/NoisyChainSemigroup.lean) | The noisy chain and its limit semigroup (paper: `thm:aniso`, `prop:directional`) | `AnisoProcess` |
| [LimitInvariantLaws](RTS/Collapse/LimitProcess/LimitInvariantLaws.lean) | Which laws the limit semigroup keeps (paper: `thm:aniso`(iv)) | `AnisoLimitLaw` |
| [UniformPreservingKick](RTS/Collapse/LimitProcess/UniformPreservingKick.lean) | A kick that preserves the uniform law (tool for `thm:aniso`(iii)) | `AnisoMetro` |
| [ExactDirectionalScheme](RTS/Collapse/LimitProcess/ExactDirectionalScheme.lean) | A scheme that preserves `π ⊗ Unif` exactly (paper: `thm:aniso`(iii), `prop:directional`(ii)) | `AnisoBalance` |

### IsotropicNoise: isotropic noise: covariance and normalized law

| file | content | former name |
|---|---|---|
| [StateNoiseFriction](RTS/Collapse/IsotropicNoise/StateNoiseFriction.lean) | The noise matrix of isotropic score noise whose level depends on the position (paper: `res:state-noise`(i)) | `BiasFriction`, namespace `RTS.BiasNoise` |
| [IsotropicGenerator](RTS/Collapse/IsotropicNoise/IsotropicGenerator.lean) | The covariance of isotropic noise and the normalized law (paper: `prop:collapse`(ii), (iii)) | `AnisoIso` |
| [ManifoldUniqueness](RTS/Collapse/IsotropicNoise/ManifoldUniqueness.lean) | The trace of a projection and the total mass of `ρ` (paper: `prop:collapse`(iii)) | `AnisoRestrict` |

### LowRankNoise: the invariant manifold under noise of low rank

| file | content | former name |
|---|---|---|
| [RankKCollapse](RTS/Collapse/LowRankNoise/RankKCollapse.lean) | Collapse under rank-`k` noise (paper: `prop:collapse`) | `AnisoCollapse` |
| [CollapseLimitSemigroup](RTS/Collapse/LowRankNoise/CollapseLimitSemigroup.lean) | The low-rank manifold under the limit semigroup (paper: `prop:collapse`, `res:collapse`) | `AnisoLimitCollapse` |
| [CollapseLimitAdditions](RTS/Collapse/LowRankNoise/CollapseLimitAdditions.lean) | Weak limits of stationary laws of the chain (paper: `res:collapse`(i)) | `ExAnisoLimit` |
| [CollapsedLaw](RTS/Collapse/LowRankNoise/CollapsedLaw.lean) | The law on `𝓜`, and the factors of an example (paper: `prop:collapse`, `res:collapse`) | `AnisoCollapsed` |
| [StationaryOnManifold](RTS/Collapse/LowRankNoise/StationaryOnManifold.lean) | Every stationary law of the limit is carried by `𝓜` (paper: `res:collapse`) | `AnisoCarried` |
| [TransverseCollapse](RTS/Collapse/LowRankNoise/TransverseCollapse.lean) | The weight for the collapse of the stationary laws onto `𝓜` (paper: `res:collapse`) | `AnisoTransverse` |
| [TransverseModes](RTS/Collapse/LowRankNoise/TransverseModes.lean) | The generator on transverse modes (paper: `res:collapse`) | `AnisoModes` |

### RankTwoThree: collapse at rank two, rank three and for unbounded scores

| file | content | former name |
|---|---|---|
| [SecondOrderCalculus](RTS/Collapse/RankTwoThree/SecondOrderCalculus.lean) | Calculus for a second order operator at a point (paper: `res:collapse-three`, ranks below four) | `RankJet` |
| [OneSidedTestFunctions](RTS/Collapse/RankTwoThree/OneSidedTestFunctions.lean) | Test functions with a one-sided generator bound (paper: `res:collapse-three`, ranks below four) | `RankTest` |
| [VanishingErrorTests](RTS/Collapse/RankTwoThree/VanishingErrorTests.lean) | Test functions with an error that tends to zero pointwise (paper: `res:collapse-three`, unbounded data scores) | `RankFamily` |
| [GeneratorOnPosition](RTS/Collapse/RankTwoThree/GeneratorOnPosition.lean) | The generator on functions of the position, `u·v(x)`, `c u·s` and `\|P_{V^⊥} u\|²` (paper: `res:collapse-three`) | `RankFrame` |
| [RankThreeInequality](RTS/Collapse/RankTwoThree/RankThreeInequality.lean) | The inequality behind the collapse for `k ≥ 3` and a small data score (paper: `res:collapse-three`) | `RankReal` |
| [RankThreeTestFunction](RTS/Collapse/RankTwoThree/RankThreeTestFunction.lean) | Collapse for noise of rank `k ≥ 3` and a small data score (paper: `res:collapse-three`) | `RankThree` |
| [CollapseRankThree](RTS/Collapse/RankTwoThree/CollapseRankThree.lean) | Collapse for noise of rank `k ≥ 3` and a small data score, main theorems (paper: `res:collapse-three`) | `RankCollapse` |
| [CollapseRankThreeSemigroup](RTS/Collapse/RankTwoThree/CollapseRankThreeSemigroup.lean) | Collapse for noise of rank `k ≥ 3` and a small data score, limit semigroup (paper: `res:collapse-three`) | `RankSemigroup` |
| [CollapseGaussianFactors](RTS/Collapse/RankTwoThree/CollapseGaussianFactors.lean) | Gaussian factors with general precision matrices (paper: example after `res:collapse-three`) | `RankExample` |
| [StrongScoreInequalities](RTS/Collapse/RankTwoThree/StrongScoreInequalities.lean) | The real inequalities for noise of rank `k ≥ 3` and an unbounded data score (paper: `res:collapse-three`) | `RankStrongReal` |
| [StrongScoreFactors](RTS/Collapse/RankTwoThree/StrongScoreFactors.lean) | Bounds for the factors of the target (paper: `res:collapse-three`, unbounded data scores) | `RankStrongFactor` |
| [StrongScoreGenerator](RTS/Collapse/RankTwoThree/StrongScoreGenerator.lean) | The generator in units of `γ` (paper: `res:collapse-three`, unbounded data scores) | `RankStrongFrame` |
| [StrongScoreFunctions](RTS/Collapse/RankTwoThree/StrongScoreFunctions.lean) | The functions `U` and `Ψ` for a product target (paper: `res:collapse-three`, unbounded data scores) | `RankStrongGen` |
| [StrongScoreCombined](RTS/Collapse/RankTwoThree/StrongScoreCombined.lean) | The combined inequality for noise of rank `k ≥ 3` and an unbounded data score (paper: `res:collapse-three`) | `RankStrongStar` |
| [StrongScoreWeight](RTS/Collapse/RankTwoThree/StrongScoreWeight.lean) | The weight for noise of rank `k ≥ 3` and an unbounded data score (paper: `res:collapse-three`) | `RankStrongWeight` |
| [StrongScoreNullPart](RTS/Collapse/RankTwoThree/StrongScoreNullPart.lean) | The null part for noise of rank `k ≥ 3` and an unbounded data score (paper: `res:collapse-three`) | `RankStrongNull` |
| [StrongScoreTestInequality](RTS/Collapse/RankTwoThree/StrongScoreTestInequality.lean) | The inequality for the test function (paper: `res:collapse-three`, unbounded data scores) | `RankStrongMain` |
| [StrongScoreModel](RTS/Collapse/RankTwoThree/StrongScoreModel.lean) | The test function for a product target (paper: `res:collapse-three`, unbounded data scores) | `RankStrongModel` |
| [StrongScoreBoundedTest](RTS/Collapse/RankTwoThree/StrongScoreBoundedTest.lean) | The bounded test function (paper: `res:collapse-three`, unbounded data scores) | `RankStrongTest` |
| [StrongScoreCollapse](RTS/Collapse/RankTwoThree/StrongScoreCollapse.lean) | Collapse for noise of rank `k ≥ 3` and an unbounded data score (paper: `res:collapse-three`) | `RankStrongCollapse` |
| [StrongScoreSemigroup](RTS/Collapse/RankTwoThree/StrongScoreSemigroup.lean) | Collapse for noise of rank `k ≥ 3` and an unbounded data score, limit semigroup (paper: `res:collapse-three`) | `RankStrongSemigroup` |
| [RankTwoInequalities](RTS/Collapse/RankTwoThree/RankTwoInequalities.lean) | Real inequalities for noise of rank two, weak noise and a small data score (paper: `res:collapse-two`) | `RankTwoReal` |
| [RankTwoTestFunction](RTS/Collapse/RankTwoThree/RankTwoTestFunction.lean) | The test function for noise of rank two (paper: `res:collapse-two`) | `RankTwoTest` |
| [CollapseRankTwo](RTS/Collapse/RankTwoThree/CollapseRankTwo.lean) | Collapse for noise of rank two, weak noise and a small data score (paper: `res:collapse-two`) | `RankTwoCollapse` |
| [CollapseRankTwoSemigroup](RTS/Collapse/RankTwoThree/CollapseRankTwoSemigroup.lean) | Collapse for noise of rank two, limit semigroup, and examples at fixed `c` and `τ` (paper: `res:collapse-two`, `res:collapse-three`) | `RankTwoSemigroup` |

## Accuracy

How fast and how accurate the mini-batch chain is.

### Contraction: speed of convergence on strongly log-concave targets

| file | content | former name |
|---|---|---|
| [StronglyLogConcave](RTS/Accuracy/Contraction/StronglyLogConcave.lean) | Strongly log-concave targets (paper: `thm:contraction`) | `RateTarget` |
| [TwistedDistance](RTS/Accuracy/Contraction/TwistedDistance.lean) | The twisted distance of two coupled copies (paper: `thm:contraction`) | `RateForm` |
| [CoupledMiniBatchStep](RTS/Accuracy/Contraction/CoupledMiniBatchStep.lean) | One coupled step of the mini-batch chain (paper: `thm:contraction`) | `RatePair` |
| [ChainAsRandomMap](RTS/Accuracy/Contraction/ChainAsRandomMap.lean) | The random map of the chain (paper: `thm:contraction`) | `RateKernel` |
| [DriftTowardsMode](RTS/Accuracy/Contraction/DriftTowardsMode.lean) | The drift towards the mode (paper: `thm:contraction`) | `RateDrift` |
| [EnergyExponentialMoment](RTS/Accuracy/Contraction/EnergyExponentialMoment.lean) | An exponential moment of the energy (paper: `thm:contraction`) | `RateEnergy` |
| [OneStationaryLawReached](RTS/Accuracy/Contraction/OneStationaryLawReached.lean) | One stationary law, reached from every start (paper: `thm:contraction`) | `RateStationary` |
| [CoupledChainsLaw](RTS/Accuracy/Contraction/CoupledChainsLaw.lean) | Coupled chains and the stationary law (paper: `thm:contraction`) | `RateTransport` |
| [MiniBatchMixing](RTS/Accuracy/Contraction/MiniBatchMixing.lean) | Mixing of the mini-batch chain on strongly log-concave targets (paper: `thm:contraction`) | `RateMixing` |
| [MiniBatchConvergence](RTS/Accuracy/Contraction/MiniBatchConvergence.lean) | The stationary law of the mini-batch chain and the convergence to it (paper: `thm:contraction`) | `RateLaw` |
| [BatchConstants](RTS/Accuracy/Contraction/BatchConstants.lean) | The constants of a batch (paper: `thm:contraction`, `alg:directional`) | `RateBatch` |
| [TwoHalvesContraction](RTS/Accuracy/Contraction/TwoHalvesContraction.lean) | The damping from two halves of the batch satisfies the conditions of the contraction (paper: `thm:contraction`, `alg:directional`) | `RateCut` |
| [AlgorithmContracts](RTS/Accuracy/Contraction/AlgorithmContracts.lean) | The mini-batch algorithm contracts (paper: `thm:contraction`, `alg:directional`) | `RateAlgo` |
| [PositionDependentErrors](RTS/Accuracy/Contraction/PositionDependentErrors.lean) | The mini-batch algorithm with errors that depend on the position (paper: `thm:contraction`, `alg:directional`) | `RateGeneral` |
| [CleanContractionFactor](RTS/Accuracy/Contraction/CleanContractionFactor.lean) | An inequality for the contraction factor (paper: `thm:contraction`) | `RateSharp` |
| [ContractionAutocorrelation](RTS/Accuracy/Contraction/ContractionAutocorrelation.lean) | The autocorrelation time of the mini-batch chain (paper: `thm:contraction`(ii)) | `RateEss` |
| [LogisticContraction](RTS/Accuracy/Contraction/LogisticContraction.lean) | Logistic regression satisfies the conditions of the mixing theorems (paper: `thm:contraction`) | `RateExample` |

### LowFriction: speed of convergence at low friction

| file | content | former name |
|---|---|---|
| [LowFrictionForm](RTS/Accuracy/LowFriction/LowFrictionForm.lean) | A quadratic form that contracts at low friction (paper: `prop:low-friction`) | `ExplCircle` |
| [LowFrictionNumbers](RTS/Accuracy/LowFriction/LowFrictionNumbers.lean) | The numbers at low friction (paper: `prop:low-friction`) | `ExplNum` |
| [LowFrictionStep](RTS/Accuracy/LowFriction/LowFrictionStep.lean) | One step at low friction with a batch (paper: `prop:low-friction`) | `ExplStep` |
| [LowFrictionChain](RTS/Accuracy/LowFriction/LowFrictionChain.lean) | The chain at low friction (paper: `prop:low-friction`) | `ExplLow` |
| [LowFrictionAlgorithm](RTS/Accuracy/LowFriction/LowFrictionAlgorithm.lean) | The batch of the algorithm at low friction (paper: `prop:low-friction`, `alg:directional`) | `ExplLowAlgo` |
| [LowFrictionErrorsGeneral](RTS/Accuracy/LowFriction/LowFrictionErrorsGeneral.lean) | Errors that depend on the position, at low friction (paper: `prop:low-friction`) | `ExplLowGen` |
| [LowFrictionAlgorithmGeneral](RTS/Accuracy/LowFriction/LowFrictionAlgorithmGeneral.lean) | The mini-batch algorithm at low friction with errors that depend on the position (paper: `prop:low-friction`) | `ExplLowFull` |
| [SquaredDistanceMixing](RTS/Accuracy/LowFriction/SquaredDistanceMixing.lean) | Mixing in a squared distance (paper: `prop:low-friction`) | `ExplMix` |
| [LowFrictionClean](RTS/Accuracy/LowFriction/LowFrictionClean.lean) | Bounds for the form and for the rate at low friction (paper: `prop:low-friction`) | `ExplClean` |

### BiasSize: explicit bounds for the bias coefficient

| file | content | former name |
|---|---|---|
| [PoissonVelocityGradient](RTS/Accuracy/BiasSize/PoissonVelocityGradient.lean) | The gradients of a function and the mean of the generator (paper: `prop:bias-size`) | `ExplGrad` |
| [NoiseTermGradient](RTS/Accuracy/BiasSize/NoiseTermGradient.lean) | The noise term as a velocity gradient (paper: `prop:bias-size`) | `ExplNoise` |
| [FullGradientTermGradient](RTS/Accuracy/BiasSize/FullGradientTermGradient.lean) | The full-gradient term as a velocity gradient (paper: `prop:bias-size`) | `ExplFull` |
| [IndependentDrawsField](RTS/Accuracy/BiasSize/IndependentDrawsField.lean) | The field of the noise term for independent draws (paper: `prop:bias-size`) | `ExplThird` |
| [AlgorithmNoiseField](RTS/Accuracy/BiasSize/AlgorithmNoiseField.lean) | The field of the noise term for Algorithm 2 (paper: `prop:bias-size`) | `ExplAlgo` |
| [BiasCoefficientBound](RTS/Accuracy/BiasSize/BiasCoefficientBound.lean) | The second moment of the field of the bias coefficient (paper: `prop:bias-size`) | `ExplBound` |
| [BiasCoefficientAlgorithm](RTS/Accuracy/BiasSize/BiasCoefficientAlgorithm.lean) | Test functions for the bias coefficient on strongly log-concave targets (paper: `prop:bias-size`) | `ExplSize` |
| [BochnerPoincare](RTS/Accuracy/BiasSize/BochnerPoincare.lean) | The overdamped generator, Bochner's formula and the Poincaré inequality (paper: `prop:bias-size`) | `HypoBoch` |
| [PoissonGradientEveryFriction](RTS/Accuracy/BiasSize/PoissonGradientEveryFriction.lean) | The velocity gradient of the solution of the Poisson equation at every friction (paper: `prop:bias-size`) | `HypoGrad` |
| [BiasSizeEveryFriction](RTS/Accuracy/BiasSize/BiasSizeEveryFriction.lean) | The size of the bias coefficient at every friction (paper: `prop:bias-size`) | `HypoSize` |
| [PoissonUniqueGaussian](RTS/Accuracy/BiasSize/PoissonUniqueGaussian.lean) | Uniqueness of the solution, and Gaussian targets satisfy the hypotheses (paper: `prop:bias-size`) | `HypoEq` |
| [PerturbedPoincare](RTS/Accuracy/BiasSize/PerturbedPoincare.lean) | Targets that are not log-concave (paper: text after `prop:bias-size`) | `HypoFlip` |
| [PoissonGradientBetter](RTS/Accuracy/BiasSize/PoissonGradientBetter.lean) | The velocity gradient of the solution of the Poisson equation with a better constant (paper: `prop:bias-size`) | `DuoConst` |
| [BiasSizeBetter](RTS/Accuracy/BiasSize/BiasSizeBetter.lean) | The size of the bias coefficient with the better constant (paper: `prop:bias-size`) | `DuoSize` |

### ExplicitBias: the distance to the target at a given step

| file | content | former name |
|---|---|---|
| [TargetMoments](RTS/Accuracy/ExplicitBias/TargetMoments.lean) | Moments of the target (paper: `thm:explicit-bias`) | `NearMom` |
| [HamiltonianMotion](RTS/Accuracy/ExplicitBias/HamiltonianMotion.lean) | The motion `x' = v, v' = s(x)` (paper: `thm:explicit-bias`) | `NearFlow` |
| [HamiltonianPreservesTarget](RTS/Accuracy/ExplicitBias/HamiltonianPreservesTarget.lean) | The motion preserves the target with a normal velocity (paper: `thm:explicit-bias`) | `NearLiou` |
| [LocalPathError](RTS/Accuracy/ExplicitBias/LocalPathError.lean) | The local error along one path (paper: `thm:explicit-bias`) | `NearPath` |
| [StepSizeMeans](RTS/Accuracy/ExplicitBias/StepSizeMeans.lean) | Means of the size of a step under the target (paper: `thm:explicit-bias`) | `NearAvg` |
| [MeanLocalError](RTS/Accuracy/ExplicitBias/MeanLocalError.lean) | The mean local error of a step (paper: `thm:explicit-bias`) | `NearErr` |
| [GaussianMeansSmooth](RTS/Accuracy/ExplicitBias/GaussianMeansSmooth.lean) | Gaussian means of a smooth test function (paper: `thm:explicit-bias`) | `NearGauss` |
| [NormalMixture](RTS/Accuracy/ExplicitBias/NormalMixture.lean) | A mixture of normal laws against one normal law (paper: `thm:explicit-bias`) | `NearMix` |
| [NormalMixtureLipschitz](RTS/Accuracy/ExplicitBias/NormalMixtureLipschitz.lean) | The mixture lemma for Lipschitz test functions (paper: `thm:explicit-bias`) | `NearMol` |
| [NormalMixtureWeighted](RTS/Accuracy/ExplicitBias/NormalMixtureWeighted.lean) | The mixture lemma for test functions with a Gaussian weight (paper: `thm:explicit-bias`) | `NearWgt` |
| [TwoHalvesNoiseStep](RTS/Accuracy/ExplicitBias/TwoHalvesNoiseStep.lean) | The noise step of a batch from two halves (paper: `thm:explicit-bias`) | `NearOp` |
| [AlgorithmBatch](RTS/Accuracy/ExplicitBias/AlgorithmBatch.lean) | The batch of the algorithm (paper: `thm:explicit-bias`, `alg:directional`) | `NearBatch` |
| [StepAgainstTarget](RTS/Accuracy/ExplicitBias/StepAgainstTarget.lean) | One step of the algorithm against the target (paper: `thm:explicit-bias`) | `NearStep` |
| [StepErrorsToBias](RTS/Accuracy/ExplicitBias/StepErrorsToBias.lean) | From the error of one step to the bias (paper: `thm:explicit-bias`) | `NearTele` |
| [StationaryBiasExplicit](RTS/Accuracy/ExplicitBias/StationaryBiasExplicit.lean) | From one step to the stationary law (paper: `thm:explicit-bias`) | `NearBias` |
| [ExplicitBiasAdditive](RTS/Accuracy/ExplicitBias/ExplicitBiasAdditive.lean) | The bias of the algorithm when the errors do not depend on the position (paper: `thm:explicit-bias`, setting of `thm:contraction`(i)) | `NearAdd` |
| [ExplicitBiasPosition](RTS/Accuracy/ExplicitBias/ExplicitBiasPosition.lean) | The bias of the algorithm when the errors depend on the position (paper: `thm:explicit-bias`, setting of `thm:contraction`(iii)) | `NearWtd` |
| [ExplicitBiasLowFriction](RTS/Accuracy/ExplicitBias/ExplicitBiasLowFriction.lean) | The bias of the algorithm at lower frictions (paper: `thm:explicit-bias`, setting of `prop:low-friction`(iv)) | `NearLow` |
| [ExplicitBiasSharp](RTS/Accuracy/ExplicitBias/ExplicitBiasSharp.lean) | The order of the bias cannot be improved (paper: `thm:explicit-bias`(iii)) | `NearSharp` |
| [StepsForAccuracy](RTS/Accuracy/ExplicitBias/StepsForAccuracy.lean) | The number of steps for a given accuracy (paper: `thm:explicit-bias`) | `NearSteps` |
| [ExplicitBiasLogistic](RTS/Accuracy/ExplicitBias/ExplicitBiasLogistic.lean) | The bias for logistic regression (paper: `thm:explicit-bias`) | `NearEx` |
| [BiasAtGivenStep](RTS/Accuracy/ExplicitBias/BiasAtGivenStep.lean) | Speed of convergence and bias at a given step, under the printed conditions | namespace `RTS.BiasAtGivenStep` |
| [LogisticAtGivenStep](RTS/Accuracy/ExplicitBias/LogisticAtGivenStep.lean) | Examples for the speed of convergence and the bias at a given step | namespace `RTS.LogisticAtGivenStep` |

### GrowingNoise: score noise of linear growth, clipped scores, regression

| file | content | former name |
|---|---|---|
| [GrowthWeight](RTS/Accuracy/GrowingNoise/GrowthWeight.lean) | The weight `(1 + h V) ^ (θ / h)` and the energy with a decreasing cross term (paper: `thm:minibatch`) | `GrowWeight` |
| [LinearGrowthForces](RTS/Accuracy/GrowingNoise/LinearGrowthForces.lean) | Fields with bounded derivatives from the first on (paper: `thm:minibatch`) | `GrowForce` |
| [GrowthWeightDrift](RTS/Accuracy/GrowingNoise/GrowthWeightDrift.lean) | The drift of the weight in one step, for score noise of linear growth (paper: `thm:minibatch`) | `GrowEnergy` |
| [GrowthOneStepDrift](RTS/Accuracy/GrowingNoise/GrowthOneStepDrift.lean) | The one-step drift of the weight, with all constants (paper: `thm:minibatch`) | `GrowStep` |
| [GrowthMidpointEnergy](RTS/Accuracy/GrowingNoise/GrowthMidpointEnergy.lean) | One step of the mini-batch chain with score noise that grows with the state (paper: `thm:minibatch`) | `GrowDrift` |
| [RefreshBatchAverages](RTS/Accuracy/GrowingNoise/RefreshBatchAverages.lean) | The averages over the refresh and the batch (paper: `thm:minibatch`) | `GrowAverage` |
| [GrowthExpansion](RTS/Accuracy/GrowingNoise/GrowthExpansion.lean) | The expansion of the step for score noise of linear growth (paper: `thm:minibatch`) | `GrowExpand` |
| [GrowthBiasFormula](RTS/Accuracy/GrowingNoise/GrowthBiasFormula.lean) | The bias formula for score noise of any slow growth (paper: `thm:minibatch`) | `GrowTerm` |
| [GrowthKernels](RTS/Accuracy/GrowingNoise/GrowthKernels.lean) | The kernels of the chain for score noise that is only measurable and of linear growth (paper: `thm:minibatch`) | `GrowKernel` |
| [GrowthMinorization](RTS/Accuracy/GrowingNoise/GrowthMinorization.lean) | A common part of the two-step kernel, from conditions on a ball (paper: `thm:minibatch`) | `GrowMinor` |
| [GrowthStationaryLaw](RTS/Accuracy/GrowingNoise/GrowthStationaryLaw.lean) | The stationary law for score noise of linear growth (paper: `thm:minibatch`) | `GrowLaw` |
| [PolynomialMomentBias](RTS/Accuracy/GrowingNoise/PolynomialMomentBias.lean) | The bias of the stationary law when only polynomial moments are bounded (paper: `thm:minibatch`) | `GrowBias` |
| [GrowthTheorem](RTS/Accuracy/GrowingNoise/GrowthTheorem.lean) | The mini-batch bias for score noise of linear growth (paper: `thm:minibatch`) | `GrowTheorem` |
| [GrowthAlgorithm](RTS/Accuracy/GrowingNoise/GrowthAlgorithm.lean) | The algorithm with score noise of linear growth (paper: `thm:minibatch`) | `GrowMain` |
| [HalfBatchCovariance](RTS/Accuracy/GrowingNoise/HalfBatchCovariance.lean) | The estimate of the noise covariance from one half of a batch (paper: `thm:minibatch`) | `GrowBatch` |
| [CutEstimatesDamping](RTS/Accuracy/GrowingNoise/CutEstimatesDamping.lean) | The damping from two cut estimates as a function of the estimates (paper: `thm:minibatch`) | `GrowCut` |
| [CutEstimatesEnergy](RTS/Accuracy/GrowingNoise/CutEstimatesEnergy.lean) | The damping from two cut estimates in terms of the estimates (paper: `thm:minibatch`) | `GrowScores` |
| [ScoresToConditions](RTS/Accuracy/GrowingNoise/ScoresToConditions.lean) | From the scores of the single data points to the conditions of the bias theorem (paper: `thm:minibatch`) | `GrowData` |
| [ClippedScores](RTS/Accuracy/GrowingNoise/ClippedScores.lean) | Clipped scores of single-index models (paper: `thm:minibatch`) | `GrowClip` |
| [SlowGrowthNoise](RTS/Accuracy/GrowingNoise/SlowGrowthNoise.lean) | Score noise that grows more slowly than the force (paper: `thm:minibatch`) | `GrowSlow` |
| [CutClipRare](RTS/Accuracy/GrowingNoise/CutClipRare.lean) | The cut acts rarely (paper: `thm:minibatch`) | `GrowRare` |
| [SmallBatchRuns](RTS/Accuracy/GrowingNoise/SmallBatchRuns.lean) | Runs of the algorithm with small batches (paper: `thm:growth`) | `GrowRuns` |
| [BayesianRegression](RTS/Accuracy/GrowingNoise/BayesianRegression.lean) | Bayesian linear regression (paper: `thm:minibatch`) | `GrowRegression` |
| [ClippedGlm](RTS/Accuracy/GrowingNoise/ClippedGlm.lean) | Generalized linear models with clipped scores (paper: `thm:minibatch`) | `GrowGlm` |
| [ClippedGlmBias](RTS/Accuracy/GrowingNoise/ClippedGlmBias.lean) | The bias of the algorithm for generalized linear models (paper: `thm:minibatch`) | `GrowGlmBias` |

### Epochs: batches from shuffled data

| file | content | former name |
|---|---|---|
| [FixedBatchStep](RTS/Accuracy/Epochs/FixedBatchStep.lean) | One step with a given batch (paper: `thm:epochs`) | `EpoStep` |
| [WordsOfKernels](RTS/Accuracy/Epochs/WordsOfKernels.lean) | Words of kernels and their mixtures (paper: `thm:epochs`) | `EpoWord` |
| [EpochEnergy](RTS/Accuracy/Epochs/EpochEnergy.lean) | The energy decreases in every step of an epoch (paper: `thm:epochs`) | `EpoDrift` |
| [FixedBatchMinorization](RTS/Accuracy/Epochs/FixedBatchMinorization.lean) | Two steps with given batches have a common part (paper: `thm:epochs`) | `EpoMinor` |
| [TranslationHarris](RTS/Accuracy/Epochs/TranslationHarris.lean) | One stationary law for a kernel with the translations of the target (paper: `thm:epochs`) | `EpoHarris` |
| [EpochStationaryLaw](RTS/Accuracy/Epochs/EpochStationaryLaw.lean) | The stationary law of the chain of epochs (paper: `thm:epochs`) | `EpoLaw` |
| [EpochExpansions](RTS/Accuracy/Epochs/EpochExpansions.lean) | Expansions of an epoch in the step size (paper: `thm:epochs`) | `EpoExp` |
| [GeneratorBetweenErrors](RTS/Accuracy/Epochs/GeneratorBetweenErrors.lean) | The generator between two errors (paper: `thm:epochs`) | `EpoCoef` |
| [WordSecondOrderAlgebra](RTS/Accuracy/Epochs/WordSecondOrderAlgebra.lean) | The second-order coefficient of a word of batches (paper: `thm:epochs`) | `EpoAlg` |
| [EpochSecondOrder](RTS/Accuracy/Epochs/EpochSecondOrder.lean) | The second-order coefficient of an epoch (paper: `thm:epochs`) | `EpoCoeff` |
| [WordThirdOrder](RTS/Accuracy/Epochs/WordThirdOrder.lean) | The third-order coefficient of a word of batches (paper: `thm:epochs`) | `EpoThird` |
| [BiasFirstTwoOrders](RTS/Accuracy/Epochs/BiasFirstTwoOrders.lean) | The first two orders of the bias (paper: `thm:epochs`) | `EpoFirst` |
| [EpochBiasMean](RTS/Accuracy/Epochs/EpochBiasMean.lean) | The bias of an epoch (paper: `thm:epochs`) | `EpoMean` |
| [EpochBiasMoments](RTS/Accuracy/Epochs/EpochBiasMoments.lean) | The bias of the chain of epochs, for a chain with moments (paper: `thm:epochs`) | `EpoBias` |
| [EpochTheorem](RTS/Accuracy/Epochs/EpochTheorem.lean) | The stationary law of a sampler that passes through the data in epochs (paper: `thm:epochs`) | `EpoMain` |
| [IndependentBatchesCase](RTS/Accuracy/Epochs/IndependentBatchesCase.lean) | Independent batches are epochs of one step (paper: `thm:epochs`) | `EpoOne` |
| [StatesInsideEpoch](RTS/Accuracy/Epochs/StatesInsideEpoch.lean) | The states inside an epoch (paper: `thm:epochs`) | `EpoRec` |
| [RandomOrderBias](RTS/Accuracy/Epochs/RandomOrderBias.lean) | Batches in random order: the bias with its coefficient (paper: `thm:epochs`) | `EpoRand` |
| [UniformOrderBias](RTS/Accuracy/Epochs/UniformOrderBias.lean) | Data in uniformly random order, without damping (paper: `thm:epochs`) | `EpoShuffle` |
| [AlgorithmShuffledData](RTS/Accuracy/Epochs/AlgorithmShuffledData.lean) | The algorithm on shuffled data (paper: `thm:epochs`) | `EpoData` |
| [DataPasses](RTS/Accuracy/Epochs/DataPasses.lean) | Passing through the data (paper: `thm:epochs`) | `EpoCases` |
| [ShuffledDampingExample](RTS/Accuracy/Epochs/ShuffledDampingExample.lean) | The damping cools shuffled data: the standard normal target (paper: `thm:epochs`) | `EpoEx` |
| [ShuffledBayesian](RTS/Accuracy/Epochs/ShuffledBayesian.lean) | Bayesian models on shuffled data (paper: `thm:epochs`) | `EpoBayes` |
| [CostDoubleEpoch](RTS/Accuracy/Epochs/CostDoubleEpoch.lean) | The price of symmetric epochs, part 4: the steps of the sampler (paper: `app:epochs`, online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostDraws](RTS/Accuracy/Epochs/CostDraws.lean) | The price of shuffled epochs, part 4: the time for an effective draw (paper: `eq:epoch-cost`, online appendix: `prop:f-epoch-price`) | namespace `RTS.EpochCost` |
| [CostExcess](RTS/Accuracy/Epochs/CostExcess.lean) | The price of shuffled epochs, part 1: the excess of the variance (paper: `app:epochs`, online appendix: `prop:f-epoch-price`) | namespace `RTS.EpochCost` |
| [CostLongDesign](RTS/Accuracy/Epochs/CostLongDesign.lean) | The price of symmetric epochs, part 11: designs with a very large friction (online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostLongLargeFriction](RTS/Accuracy/Epochs/CostLongLargeFriction.lean) | The price of symmetric epochs, part 8: long epochs with a large friction (online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostLongSmallFriction](RTS/Accuracy/Epochs/CostLongSmallFriction.lean) | The price of symmetric epochs, part 10: long epochs with a small friction (online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostLongWindow](RTS/Accuracy/Epochs/CostLongWindow.lean) | The price of symmetric epochs, part 9: long epochs, a window at the turning point (online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostPrice](RTS/Accuracy/Epochs/CostPrice.lean) | The price of shuffled epochs, part 2: the best friction and duration (paper: `eq:epoch-cost`, online appendix: `prop:f-epoch-price`) | namespace `RTS.EpochCost` |
| [CostResponses](RTS/Accuracy/Epochs/CostResponses.lean) | The price of symmetric epochs, part 5: responses for small steps (paper: `app:epochs`, online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostShuffled](RTS/Accuracy/Epochs/CostShuffled.lean) | The price of shuffled epochs, part 3: the steps of the sampler (paper: `eq:epoch-excess`, online appendix: `prop:f-epoch-price`) | namespace `RTS.EpochCost` |
| [CostSpread](RTS/Accuracy/Epochs/CostSpread.lean) | The price of symmetric epochs, part 1: the spread of a function over an interval (paper: `app:epochs`, online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostSymmetric](RTS/Accuracy/Epochs/CostSymmetric.lean) | The price of symmetric epochs, part 2: the excess of the variance (paper: `app:epochs`, online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostSymmetricBest](RTS/Accuracy/Epochs/CostSymmetricBest.lean) | The price of symmetric epochs, part 12: the best design (paper: `app:epochs`, online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostSymmetricDraws](RTS/Accuracy/Epochs/CostSymmetricDraws.lean) | The price of symmetric epochs, part 7: draws at the ends of the double epochs, and an example (online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostSymmetricLimit](RTS/Accuracy/Epochs/CostSymmetricLimit.lean) | The price of symmetric epochs, part 6: small steps (paper: `app:epochs`, online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [CostSymmetricPrice](RTS/Accuracy/Epochs/CostSymmetricPrice.lean) | The price of symmetric epochs, part 3: designs with short epochs (paper: `app:epochs`, online appendix: `prop:f-symmetric`) | namespace `RTS.EpochCost` |
| [HeatLaws](RTS/Accuracy/Epochs/HeatLaws.lean) | Heat of shuffled epochs, part 4: the variance of the position after many steps (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatLeft](RTS/Accuracy/Epochs/HeatLeft.lean) | Heat of shuffled epochs, part 7: how much heat is left (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatLimit](RTS/Accuracy/Epochs/HeatLimit.lean) | Heat of shuffled epochs, part 9: the share that is left for small steps (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatMeaning](RTS/Accuracy/Epochs/HeatMeaning.lean) | Heat of shuffled epochs, part 11: the meaning of the autocorrelation `r` (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatMoments](RTS/Accuracy/Epochs/HeatMoments.lean) | Heat of shuffled epochs, part 2: second moments through steps and epochs (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatOtherTargets](RTS/Accuracy/Epochs/HeatOtherTargets.lean) | Heat of shuffled epochs, part 12: other targets, one direction at a time (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatResponse](RTS/Accuracy/Epochs/HeatResponse.lean) | Heat of shuffled epochs, part 1: the response of the position to one error (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatShortLong](RTS/Accuracy/Epochs/HeatShortLong.lean) | Heat of shuffled epochs, part 10: short and long epochs (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatShuffled](RTS/Accuracy/Epochs/HeatShuffled.lean) | Heat of shuffled epochs, part 5: the errors of the batches (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatSmallSteps](RTS/Accuracy/Epochs/HeatSmallSteps.lean) | Heat of shuffled epochs, part 8: the autocorrelation for small steps (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatStationary](RTS/Accuracy/Epochs/HeatStationary.lean) | Heat of shuffled epochs, part 6: the stationary law for every stable step size (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [HeatWindows](RTS/Accuracy/Epochs/HeatWindows.lean) | Heat of shuffled epochs, part 3: the errors inside an epoch, and averages over windows (paper: `prop:epoch-heat`) | namespace `RTS.EpoHeat` |
| [ExcessBelow](RTS/Accuracy/Epochs/ExcessBelow.lean) | The price of shuffled epochs: a lower bound of the excess for every design (paper: `prop:f-epoch-price`) | `EpoExcessBelow` |
| [HeatLeftBound](RTS/Accuracy/Epochs/HeatLeftBound.lean) | The heat that shuffling leaves, at every step size (paper: `prop:epochs`) | `EpoHeatBound` |
| [SameCoefficientInside](RTS/Accuracy/Epochs/SameCoefficientInside.lean) | The same coefficient of `h²` after every step of an epoch (paper: `thm:s-epochs`) | `EpoSame` |

### Blocks: functions of a few parameters and weakly interacting blocks

| file | content | former name |
|---|---|---|
| [BlockGeometry](RTS/Accuracy/Blocks/BlockGeometry.lean) | The hypotheses on a factor of a product target (paper: `cor:blocks`) | `BlkGeom` |
| [BlockPoisson](RTS/Accuracy/Blocks/BlockPoisson.lean) | The bias coefficient and the velocity gradient (paper: `cor:blocks`) | `BlkAlgo` |
| [BlockOwnErrors](RTS/Accuracy/Blocks/BlockOwnErrors.lean) | The errors of uniform draws from finitely many data (paper: `cor:blocks`) | `BlkOwn` |
| [BlockExample](RTS/Accuracy/Blocks/BlockExample.lean) | Bounded scores and a Gaussian prior (for `cor:blocks`) | `BlkEx` |
| [WeaklyInteractingBlocks](RTS/Accuracy/Blocks/WeaklyInteractingBlocks.lean) | Weakly interacting blocks (paper: `thm:delocal`) | `BlkWeight` |
| [SeminormCoupling](RTS/Accuracy/Blocks/SeminormCoupling.lean) | Two copies of the chain in a seminorm (paper: `thm:delocal`) | `BlkCouple` |
| [SeminormGradient](RTS/Accuracy/Blocks/SeminormGradient.lean) | The velocity gradient of a solution in a seminorm (paper: `thm:delocal`) | `BlkGrad` |
| [DelocalizedBias](RTS/Accuracy/Blocks/DelocalizedBias.lean) | The leading bias in terms of the blocks (paper: `thm:delocal`) | `BlkDeloc` |
| [DelocalizedEntries](RTS/Accuracy/Blocks/DelocalizedEntries.lean) | Blocks of one coordinate: explicit constants (paper: `thm:delocal`) | `BlkEntry` |
| [SparseLogisticChain](RTS/Accuracy/Blocks/SparseLogisticChain.lean) | Sparse logistic regression (paper: text after `thm:delocal`) | `BlkChain` |
| [SparseRegression](RTS/Accuracy/Blocks/SparseRegression.lean) | Sparse regression: the conditions for every dimension (paper: text after `thm:delocal`) | `BlkSparse` |

### ErrorOfAverages: the error of an average along the mini-batch chain

| file | content | former name |
|---|---|---|
| [MarkovChainAverages](RTS/Accuracy/ErrorOfAverages/MarkovChainAverages.lean) | Averages along a Markov chain (paper: `thm:averages`) | `TavgChain` |
| [AlgorithmAsChain](RTS/Accuracy/ErrorOfAverages/AlgorithmAsChain.lean) | The recursion of the algorithm as a Markov chain (paper: `thm:averages`) | `TavgRun` |
| [AverageErrorMoments](RTS/Accuracy/ErrorOfAverages/AverageErrorMoments.lean) | The error of an average in terms of the moments of the chain (paper: `thm:averages`) | `TavgCore` |
| [CorrectedPoisson](RTS/Accuracy/ErrorOfAverages/CorrectedPoisson.lean) | The corrected solution of the Poisson equation (paper: `thm:averages`) | `TavgExpand` |
| [AverageErrorAnyStart](RTS/Accuracy/ErrorOfAverages/AverageErrorAnyStart.lean) | The error of an average for a stationary start and for every start (paper: `thm:averages`) | `TavgMain` |
| [AverageSetting](RTS/Accuracy/ErrorOfAverages/AverageSetting.lean) | The setting of the mini-batch theorem along a chain (paper: `thm:averages`) | `TavgPack` |
| [MiniBatchAverages](RTS/Accuracy/ErrorOfAverages/MiniBatchAverages.lean) | The error of averages of the mini-batch chain (paper: `thm:averages`) | `TavgSpace` |
| [AlgorithmAverages](RTS/Accuracy/ErrorOfAverages/AlgorithmAverages.lean) | Runs of the algorithm (paper: `thm:averages`) | `TavgAlgo` |
| [AverageConstants](RTS/Accuracy/ErrorOfAverages/AverageConstants.lean) | The likelihood of logistic regression (paper: `thm:averages`) | `TavgCor` |
| [AverageErrorLowerOrder](RTS/Accuracy/ErrorOfAverages/AverageErrorLowerOrder.lean) | The error of an average is at least its leading term, up to terms of lower order (paper: `thm:averages`) | `DuoChain` |

### TwoSided: identities for the Poisson equation, a bound at every friction, and the variance of a Gaussian target

| file | content | former name |
|---|---|---|
| [PoissonThreeTests](RTS/Accuracy/TwoSided/PoissonThreeTests.lean) | The Poisson equation of kinetic Langevin dynamics against three test functions (paper: `prop:two-sided`) | `DuoForm` |
| [TwoSidedEveryFriction](RTS/Accuracy/TwoSided/TwoSidedEveryFriction.lean) | The velocity gradient at every friction (paper: `prop:two-sided`) | `DuoBound` |
| [TwoSidedWholeSpace](RTS/Accuracy/TwoSided/TwoSidedWholeSpace.lean) | The lower bound of the two-sided bound as a maximum (paper: `prop:two-sided`) | `DuoSpace` |
| [TwoSidedValue](RTS/Accuracy/TwoSided/TwoSidedValue.lean) | The lower bound `V(f)` for every test function (paper: `prop:two-sided`) | `DuoValue` |
| [TwoSidedGaussian](RTS/Accuracy/TwoSided/TwoSidedGaussian.lean) | The square of a coordinate of a Gaussian target (paper: `prop:two-sided`, `prop:bias-size`) | `DuoGauss` |
| [TwoSidedMeanVariance](RTS/Accuracy/TwoSided/TwoSidedMeanVariance.lean) | The variance of a Gaussian target (paper: `prop:two-sided` and the text after it) | `DuoEx` |
| [FrictionMatrixDynamics](RTS/Accuracy/TwoSided/FrictionMatrixDynamics.lean) | Kinetic Langevin dynamics with a friction matrix that depends on the position (paper: `prop:two-sided`) | `DuoMatrix` |

## Models

Regression, networks and hierarchical models.

### PoissonModels: models with a descent field and their Poisson equation

| file | content | former name |
|---|---|---|
| [ModelDefs](RTS/Models/PoissonModels/ModelDefs.lean) | Families of kinetic chains with common constants, and models with a descent field | `MdlDefs` |
| [DescentFieldPaper](RTS/Models/PoissonModels/DescentFieldPaper.lean) | The definition of a descent field (paper: `eq:descent-field`) | `MdlNetPaper` |
| [FamilyPathMoments](RTS/Models/PoissonModels/FamilyPathMoments.lean) | Moments along the path, for a family of kinetic chains (paper: `lem:poisson`) | `MdlDrvMoment` |
| [FamilyNoiseShift](RTS/Models/PoissonModels/FamilyNoiseShift.lean) | The shift of the noise at `w = 0` (paper: `lem:poisson`) | `MdlDrvEta` |
| [FamilyLogDensityMoments](RTS/Models/PoissonModels/FamilyLogDensityMoments.lean) | Moments of the derivatives of the log-density at `w = 0` (paper: `lem:poisson`) | `MdlDrvLam` |
| [FamilyMovedStart](RTS/Models/PoissonModels/FamilyMovedStart.lean) | Derivatives of the expectation from a moved start, for a family (paper: `lem:poisson`) | `MdlDrvDiff` |
| [FamilySemigroupDerivatives](RTS/Models/PoissonModels/FamilySemigroupDerivatives.lean) | Derivatives of the semigroup, uniformly over a family of kinetic chains (paper: `lem:poisson`) | `MdlDrv` |
| [FamilyFosterDrift](RTS/Models/PoissonModels/FamilyFosterDrift.lean) | Moments and the semigroup of the chain for a drift in the form of Foster (first part of `MdlDec`) | `MdlDecFoster` |
| [FamilyOverlap](RTS/Models/PoissonModels/FamilyOverlap.lean) | Overlap of the laws after unit time, uniform over a family (second part of `MdlDec`) | `MdlDecOver` |
| [FamilyHarris](RTS/Models/PoissonModels/FamilyHarris.lean) | Geometric decay, uniform over a family (third part of `MdlDec`) | `MdlDecHarris` |
| [FamilyDecaySums](RTS/Models/PoissonModels/FamilyDecaySums.lean) | Derivatives of the normalized sums, uniform over a family (fourth part of `MdlDec`) | `MdlDecPot` |
| [FamilyOneStep](RTS/Models/PoissonModels/FamilyOneStep.lean) | One step against the generator at a fixed state (fifth part of `MdlDec`) | `MdlDecGen` |
| [SmoothLimits](RTS/Models/PoissonModels/SmoothLimits.lean) | Limits of smooth functions and of Poisson equations (sixth part of `MdlDec`) | `MdlDecLim` |
| [FamilyPoisson](RTS/Models/PoissonModels/FamilyPoisson.lean) | The Poisson equation for a family of kinetic chains (steps for `thm:minibatch` and `thm:averages` on general models) | `MdlDec` |
| [SmoothTruncation](RTS/Models/PoissonModels/SmoothTruncation.lean) | Growth relative to a potential, and a smooth truncation (first module of the family `MdlCut*`) | `MdlCutTrunc` |
| [TruncatedPotentials](RTS/Models/PoissonModels/TruncatedPotentials.lean) | Truncated potentials (family `MdlCut*`, see `MdlCutTrunc`) | `MdlCutPot` |
| [PotentialFamilies](RTS/Models/PoissonModels/PotentialFamilies.lean) | Families of potentials (family `MdlCut*`, see `MdlCutTrunc`) | `MdlCutMem` |
| [PotentialEnergyStep](RTS/Models/PoissonModels/PotentialEnergyStep.lean) | The energy after one step (family `MdlCut*`, see `MdlCutTrunc`) | `MdlCutDrift` |
| [ModelTargetIntegrals](RTS/Models/PoissonModels/ModelTargetIntegrals.lean) | Integrals under the target of a model (family `MdlCut*`, see `MdlCutTrunc`) | `MdlCutLaw` |
| [PoissonUnboundedDerivatives](RTS/Models/PoissonModels/PoissonUnboundedDerivatives.lean) | The Poisson equation for models (paper: `thm:minibatch`, potentials whose derivatives need not be bounded) | `MdlCut` |
| [PoissonEveryModel](RTS/Models/PoissonModels/PoissonEveryModel.lean) | The Poisson equation for models without a further hypothesis (last module of the family `MdlCut*`, see `MdlCutTrunc`) | `MdlCutAll` |

### ModelAlgorithm: the algorithm on general models, with and without a check

| file | content | former name |
|---|---|---|
| [ModelEnergyBalance](RTS/Models/ModelAlgorithm/ModelEnergyBalance.lean) | The energy balance of one step on a model (paper: `thm:models`) | `MdlRunWeight` |
| [ModelDataScores](RTS/Models/ModelAlgorithm/ModelDataScores.lean) | The scores of the data points of a model (paper: `thm:models`) | `MdlRunBatch` |
| [ModelRegion](RTS/Models/ModelAlgorithm/ModelRegion.lean) | The region on which one step of the algorithm is small (paper: `thm:models`) | `MdlRunRegion` |
| [ModelRegionLevel](RTS/Models/ModelAlgorithm/ModelRegionLevel.lean) | The level of the region (paper: `thm:models`) | `MdlRunLevel` |
| [CheckedRegionDrift](RTS/Models/ModelAlgorithm/CheckedRegionDrift.lean) | The drift of the second chain (paper: `thm:models`) | `MdlRunDrift` |
| [CheckedDrift](RTS/Models/ModelAlgorithm/CheckedDrift.lean) | The drift of the second chain, on the region and on the whole space (paper: `thm:models`) | `MdlRunFall` |
| [CheckedChain](RTS/Models/ModelAlgorithm/CheckedChain.lean) | The second chain and its expansion (paper: `thm:models`) | `MdlRunChain` |
| [ResetExpansion](RTS/Models/ModelAlgorithm/ResetExpansion.lean) | The expansion of a random step after a restart (paper: `thm:models`) | `MdlRunReset` |
| [ModelStepAlgebra](RTS/Models/ModelAlgorithm/ModelStepAlgebra.lean) | The algebra of one step for potentials of any growth (paper: `thm:models`) | `MdlRunAlg` |
| [ModelVelocityRefresh](RTS/Models/ModelAlgorithm/ModelVelocityRefresh.lean) | The refresh of the velocity for potentials of any growth (paper: `thm:models`) | `MdlRunVel` |
| [CheckedExpansion](RTS/Models/ModelAlgorithm/CheckedExpansion.lean) | The expansion of the second chain (paper: `thm:models`) | `MdlRunExpand` |
| [CheckedStationaryLaw](RTS/Models/ModelAlgorithm/CheckedStationaryLaw.lean) | The stationary law of the second chain (paper: `thm:models`) | `MdlRunLaw` |
| [CheckedBias](RTS/Models/ModelAlgorithm/CheckedBias.lean) | Bias of the second chain, and the conditions for its averages (paper: `thm:models`) | `MdlRunKit` |
| [BiasAnyPoisson](RTS/Models/ModelAlgorithm/BiasAnyPoisson.lean) | The bias of a stationary law for any Poisson equation (paper: `thm:models`) | `MdlRunBias` |
| [CheckedAverages](RTS/Models/ModelAlgorithm/CheckedAverages.lean) | Averages along the second chain (paper: `thm:models`) | `MdlRunAve` |
| [CheckedAgainstUnchecked](RTS/Models/ModelAlgorithm/CheckedAgainstUnchecked.lean) | The algorithm with and without the check, with the same random numbers (paper: `thm:models`) | `MdlRunSame` |
| [CheckedAlgorithm](RTS/Models/ModelAlgorithm/CheckedAlgorithm.lean) | The algorithm with a check on general models (paper: `thm:models`) | `MdlRunMain` |
| [RadiusCheck](RTS/Models/ModelAlgorithm/RadiusCheck.lean) | An explicit check (paper: `thm:models`) | `MdlRunRadius` |
| [ModelsTheorem](RTS/Models/ModelAlgorithm/ModelsTheorem.lean) | Algorithm 2 on general models (paper: `thm:models`) | `MdlRun` |
| [ModelsTwoSidedAverages](RTS/Models/ModelAlgorithm/ModelsTwoSidedAverages.lean) | Two-sided error of averages on general models (paper: `thm:models`(ii)) | `MdlRunTwo` |
| [UncheckedAverages](RTS/Models/ModelAlgorithm/UncheckedAverages.lean) | Averages of the algorithm without a check (paper: `thm:models`) | `MdlRunCor` |
| [LinearGrowthModels](RTS/Models/ModelAlgorithm/LinearGrowthModels.lean) | Scores of linear growth (paper: `thm:models`) | `MdlRunLin` |
| [ExponentialGrowthPosteriors](RTS/Models/ModelAlgorithm/ExponentialGrowthPosteriors.lean) | Posteriors with exponential growth (paper: `thm:models`) | `MdlRunGrow` |
| [AlgorithmModelExamples](RTS/Models/ModelAlgorithm/AlgorithmModelExamples.lean) | Growth of predictors and losses (paper: `thm:models`) | `MdlRunEx` |
| [AlgorithmUnknownNoise](RTS/Models/ModelAlgorithm/AlgorithmUnknownNoise.lean) | Growth of the loss with an unknown noise level (paper: `thm:models`) | `MdlRunNoise` |
| [ModelBiasField](RTS/Models/ModelAlgorithm/ModelBiasField.lean) | The coefficient of the bias as the mean of a field, for general models (paper: `thm:bias`, `thm:coefficient`) | `MdlRunField` |

### Posteriors: regression, networks and hierarchical models as instances

| file | content | former name |
|---|---|---|
| [ModelTools](RTS/Models/Posteriors/ModelTools.lean) | Tools for models: slow functions, and four facts that give `MdlDefs.Model` | `MdlNetBase` |
| [TriangularDescentField](RTS/Models/Posteriors/TriangularDescentField.lean) | A descent field for potentials with a triangular block structure | `MdlNetBlock` |
| [TriangularBlockModels](RTS/Models/Posteriors/TriangularBlockModels.lean) | Potentials with a triangular block structure are models | `MdlNetField` |
| [PosteriorPotentials](RTS/Models/Posteriors/PosteriorPotentials.lean) | Posteriors: the potential `c + ∑ s, ℓ s (η s x) + R x` | `MdlNetPost` |
| [NormalPriorBlocks](RTS/Models/Posteriors/NormalPriorBlocks.lean) | Independent normal priors, and blocks of coordinates | `MdlNetPrior` |
| [LossFunctions](RTS/Models/Posteriors/LossFunctions.lean) | Loss functions | `MdlNetLoss` |
| [ClassificationRobustLosses](RTS/Models/Posteriors/ClassificationRobustLosses.lean) | More loss functions: classification with several classes, and robust regression | `MdlNetMore` |
| [ActivationFunctions](RTS/Models/Posteriors/ActivationFunctions.lean) | Activation functions of networks | `MdlNetAct` |
| [NetworkLayers](RTS/Models/Posteriors/NetworkLayers.lean) | Feed-forward networks: the derivative along one layer of weights | `MdlNetLayer` |
| [LayeredPosteriors](RTS/Models/Posteriors/LayeredPosteriors.lean) | Posteriors of layered models | `MdlNetData` |
| [NeuralNetworks](RTS/Models/Posteriors/NeuralNetworks.lean) | Bayesian neural networks are models (paper: `prop:models`) | `MdlNet` |
| [SharedWeights](RTS/Models/Posteriors/SharedWeights.lean) | Networks with shared weights (paper: `prop:models`) | `MdlNetShare` |
| [UnknownNoiseModels](RTS/Models/Posteriors/UnknownNoiseModels.lean) | Unknown noise levels (paper: `prop:models`) | `MdlNetSigma` |
| [UnknownNoiseField](RTS/Models/Posteriors/UnknownNoiseField.lean) | A descent field for unknown noise levels | `MdlNetSigmaField` |
| [UnknownNoiseRegression](RTS/Models/Posteriors/UnknownNoiseRegression.lean) | Regression with unknown noise levels: linear models and networks (paper: `prop:models`) | `MdlNetNoise` |
| [RescaledModels](RTS/Models/Posteriors/RescaledModels.lean) | Models in other coordinates (paper: `prop:models`) | `MdlNetScale` |
| [PosteriorScores](RTS/Models/Posteriors/PosteriorScores.lean) | The scores of the data points of a posterior (paper: `prop:models`, used in `thm:models`) | `MdlNetScore` |
| [PosteriorAlgorithm](RTS/Models/Posteriors/PosteriorAlgorithm.lean) | Algorithm 2 for posteriors of the proposition on models (paper: `prop:models`, `cor:models-examples`) | `MdlNetRun` |
| [HierarchicalField](RTS/Models/Posteriors/HierarchicalField.lean) | The descent field of hierarchical models | `MdlHierField` |
| [HierarchicalNonCentered](RTS/Models/Posteriors/HierarchicalNonCentered.lean) | Hierarchical models in non-centered form are models (paper: `prop:models`) | `MdlHier` |
| [HierarchicalCentered](RTS/Models/Posteriors/HierarchicalCentered.lean) | The hierarchical linear model in centered form is a model (paper: `prop:models`) | `MdlHierCentered` |
| [HierarchicalUnknownNoise](RTS/Models/Posteriors/HierarchicalUnknownNoise.lean) | Hierarchical linear models with unknown noise levels (paper: `prop:models`) | `MdlHierScatter` |
| [LogScaleHalfNormal](RTS/Models/Posteriors/LogScaleHalfNormal.lean) | Half-normal priors on a scale, with the logarithm of the scale as coordinate (paper: `prop:funnel`) | `MdlHierLog` |
| [FunnelNotCovered](RTS/Models/Posteriors/FunnelNotCovered.lean) | The centered funnel without observations is not covered (paper: `prop:funnel`) | `MdlHierFunnel` |
| [FunnelLaw](RTS/Models/Posteriors/FunnelLaw.lean) | The law of the funnel (for `MdlHierFunnel`) | `MdlHierFunnelLaw` |
| [TwoSidedAveragesExamples](RTS/Models/Posteriors/TwoSidedAveragesExamples.lean) | Examples for the two-sided error of averages (paper: `cor:models-examples`) | `MdlRunTwoEx` |
| [ModelsAveragesBlocksExamples](RTS/Models/Posteriors/ModelsAveragesBlocksExamples.lean) | Networks with the Poisson likelihood (paper: `cor:models`) | `RvBEx` |
| [ModelsWithDescentField](RTS/Models/Posteriors/ModelsWithDescentField.lean) | Models with a descent field, for predictors with any number of values | namespace `RTS.ModelsWithDescentField` |
| [FunnelNotRegular](RTS/Models/Posteriors/FunnelNotRegular.lean) | A hierarchical model with an unknown scale is not regular (paper: Online Supplement, the examples after `thm:s-weak`) | `FunnelNotRegular` |

## Langevin

Strong noise and small steps: the Langevin limit.

### GaussianLangevin: the kinetic Langevin limit on the Gaussian and the choice of the damping

| file | content | former name |
|---|---|---|
| [NoiseFrictionCost](RTS/Langevin/GaussianLangevin/NoiseFrictionCost.lean) | Noise friction and temperature error (paper: running text of `sec:weak`, `sec:strong`) | `TextNoiseCost` |
| [LangevinLimitWhole](RTS/Langevin/GaussianLangevin/LangevinLimitWhole.lean) | The only stationary law of the limit linear chain (paper: `thm:limit`) | `LimitWhole` |
| [OptimalDamping](RTS/Langevin/GaussianLangevin/OptimalDamping.lean) | The choice of the damping (paper: `prop:damping`) | `DampingChoice` |
| [CostOfFriction](RTS/Langevin/GaussianLangevin/CostOfFriction.lean) | The larger cost as a function of the total friction (paper on constant-speed samplers, online appendix, `thm:s-refreshes`(i)) | namespace `RTS.CostOfFriction` |
| [StepRegimes](RTS/Langevin/GaussianLangevin/StepRegimes.lean) | The three limits of the step (paper: `eq:step-choice` and "The Three Limits of the Step" in the Online Supplement) | `StepRegimes` |

### CoordinateTimes: autocorrelation time of a coordinate of the chain

| file | content | former name |
|---|---|---|
| [FixedDirectionStep](RTS/Langevin/CoordinateTimes/FixedDirectionStep.lean) | One step of a fixed direction (paper: `thm:chain-times`) | `IatNear` |
| [MeanPositionDecay](RTS/Langevin/CoordinateTimes/MeanPositionDecay.lean) | Decay of the mean of the position (paper: `thm:chain-times`) | `IatDecay` |
| [MeanPositionFromState](RTS/Langevin/CoordinateTimes/MeanPositionFromState.lean) | The mean of the position from a fixed state (paper: `thm:chain-times`) | `IatSpan` |
| [FixedLagCovariances](RTS/Langevin/CoordinateTimes/FixedLagCovariances.lean) | The chain for small steps and its step in one direction (paper: `thm:chain-times`) | `IatLag` |
| [AutocorrelationSums](RTS/Langevin/CoordinateTimes/AutocorrelationSums.lean) | Sums of autocorrelations (paper: `thm:chain-times`) | `IatMean` |
| [CoordinateAutocorrelation](RTS/Langevin/CoordinateTimes/CoordinateAutocorrelation.lean) | Covariances of a coordinate under a rotation-invariant stationary law (paper: `thm:chain-times`) | `IatCorr` |
| [GeneralStart](RTS/Langevin/CoordinateTimes/GeneralStart.lean) | The noisy chain from a general start (paper: `thm:chain-times`) | `IatStart` |
| [GeneralStartStaysNear](RTS/Langevin/CoordinateTimes/GeneralStartStaysNear.lean) | The chain from a general start stays near the fixed point (paper: `thm:chain-times`) | `IatFar` |
| [RunAverageVariance](RTS/Langevin/CoordinateTimes/RunAverageVariance.lean) | The variance of the average from a general start (paper: `thm:chain-times`(v)) | `IatRun` |
| [RunAverageCost](RTS/Langevin/CoordinateTimes/RunAverageCost.lean) | The variance of the average over a run (paper: `thm:chain-times`(v)) | `IatAttain` |
| [RunAverageAnyCenter](RTS/Langevin/CoordinateTimes/RunAverageAnyCenter.lean) | The average over a run for a target with any center (paper: `cor:attained`) | `RevFCenter` |
| [LimitChainAutocorrelationTime](RTS/Langevin/CoordinateTimes/LimitChainAutocorrelationTime.lean) | The autocorrelation time of the limit linear chain at every step (addition to `thm:chain-times`(iv) and `cor:attained`) | `RevFExact` |

### SquareTimes: autocorrelation times of the squares

| file | content | former name |
|---|---|---|
| [FourObservables](RTS/Langevin/SquareTimes/FourObservables.lean) | The four observables of a state (paper: `thm:observable-times`(i)) | `ObsState` |
| [ObservableMarkov](RTS/Langevin/SquareTimes/ObservableMarkov.lean) | Observables of a chain that are Markov chains (paper: `thm:observable-times`(i)) | `ObsLump` |
| [ObservableStepUniform](RTS/Langevin/SquareTimes/ObservableStepUniform.lean) | The one-step comparison with the limit map, uniformly in the refresh (paper: `thm:observable-times`(i)) | `ObsUnif` |
| [FluctuationWeight](RTS/Langevin/SquareTimes/FluctuationWeight.lean) | A weight with a drift at the scale of the fluctuations (paper: `thm:observable-times`(i)) | `ObsWeight` |
| [FluctuationDrift](RTS/Langevin/SquareTimes/FluctuationDrift.lean) | Drift at the scale of the fluctuations (paper: `thm:observable-times`(i)) | `ObsDrift` |
| [NoiseTwoCoordinates](RTS/Langevin/SquareTimes/NoiseTwoCoordinates.lean) | Two coordinates of the noise (paper: `thm:observable-times`(i), minorization) | `ObsNoise` |
| [StateNoiseFrame](RTS/Langevin/SquareTimes/StateNoiseFrame.lean) | A frame for the state, the direction and the noise (paper: `thm:observable-times`(i), minorization) | `ObsFrame` |
| [KickedVelocityLaw](RTS/Langevin/SquareTimes/KickedVelocityLaw.lean) | The law of the velocity after one kick (paper: `thm:observable-times`(i), minorization) | `ObsKick` |
| [KickStrictDerivative](RTS/Langevin/SquareTimes/KickStrictDerivative.lean) | The kick is strictly differentiable at the fixed point (paper: `thm:observable-times`(i), minorization) | `ObsStrict` |
| [KickTwoCoordinates](RTS/Langevin/SquareTimes/KickTwoCoordinates.lean) | The kick as a function of two coordinates of the noise (paper: `thm:observable-times`(i), minorization) | `ObsClose` |
| [RefreshedVelocityPair](RTS/Langevin/SquareTimes/RefreshedVelocityPair.lean) | The velocity pair after a partial refresh (paper: `thm:observable-times`(i), minorization) | `ObsRefr` |
| [SmallRefreshLevels](RTS/Langevin/SquareTimes/SmallRefreshLevels.lean) | Refresh levels that tend to zero (paper: `thm:observable-times`(i), minorization) | `ObsSmall` |
| [TwoStepCommonPart](RTS/Langevin/SquareTimes/TwoStepCommonPart.lean) | A common part of the laws after two steps (paper: `thm:observable-times`(i), minorization) | `ObsMinor` |
| [TwoStepCommonPartRefresh](RTS/Langevin/SquareTimes/TwoStepCommonPartRefresh.lean) | A common part of the laws after two steps, with refresh (paper: `thm:observable-times`(i), minorization) | `ObsCommon` |
| [ObservableErgodicity](RTS/Langevin/SquareTimes/ObservableErgodicity.lean) | Geometric ergodicity of the four observables, uniformly in the dimension (paper: `thm:observable-times`(i)) | `ObsErg` |
| [ObservableAutocorrelationTimes](RTS/Langevin/SquareTimes/ObservableAutocorrelationTimes.lean) | Autocorrelation times of functions of the four observables (paper: `thm:observable-times`(ii)) | `ObsTimes` |
| [SquareAutocorrelationLimits](RTS/Langevin/SquareTimes/SquareAutocorrelationLimits.lean) | The limits of the autocorrelations of `x₁²` and `\|x\|²` (paper: `thm:observable-times`(ii)) | `ObsLim` |
| [SquareAutocorrelationTimes](RTS/Langevin/SquareTimes/SquareAutocorrelationTimes.lean) | The autocorrelation times of `x₁²` and `\|x\|²` (paper: `thm:observable-times`) | `ObsMain` |
| [EveryStationaryLawTimes](RTS/Langevin/SquareTimes/EveryStationaryLawTimes.lean) | The coordinate itself under every stationary law (paper: `thm:observable-times`(ii), (iii)) | `ObsAll` |
| [SquareObservableCost](RTS/Langevin/SquareTimes/SquareObservableCost.lean) | The costs of `x₁²` and `\|x\|²` (paper: `thm:observable-times`(iii)) | `ObsCost` |
| [JointFluctuationLimit](RTS/Langevin/SquareTimes/JointFluctuationLimit.lean) | The linear recursion of the four fluctuations (ray tracer paper, online appendix, lemma on the linear recursion, part (i)) | namespace `RTS.JointFluctuationLimit` |
| [JointFluctuationNoise](RTS/Langevin/SquareTimes/JointFluctuationNoise.lean) | The noise of one step along a vector (ray tracer paper, online appendix, lemma on the linear recursion, part (i)) | namespace `RTS.JointFluctuationNoise` |
| [JointFluctuationSmallSteps](RTS/Langevin/SquareTimes/JointFluctuationSmallSteps.lean) | The linear recursion for small steps (ray tracer paper, online appendix, lemma on the linear recursion, part (ii)) | namespace `RTS.JointFluctuationSmallSteps` |
| [JointFluctuationStep](RTS/Langevin/SquareTimes/JointFluctuationStep.lean) | One step of the four fluctuations (ray tracer paper, online appendix, lemma on the linear recursion, part (i)) | namespace `RTS.JointFluctuationStep` |

### RadialOscillator: the radius as a damped oscillator

| file | content | former name |
|---|---|---|
| [FixedPointDerivative](RTS/Langevin/RadialOscillator/FixedPointDerivative.lean) | The derivative of one noisy step at the fixed point (paper: `res:radial`) | `RadiusKick` |
| [NoisyStepNormal](RTS/Langevin/RadialOscillator/NoisyStepNormal.lean) | The noise of one step of the noisy chain (paper: `res:radial`) | `RadiusNormal` |
| [RadialFluctuationStep](RTS/Langevin/RadialOscillator/RadialFluctuationStep.lean) | One step of the radial fluctuations of the noisy chain (paper: `res:radial`) | `RadiusOsc` |
| [RadialLinearChain](RTS/Langevin/RadialOscillator/RadialLinearChain.lean) | The limit chain of the radial fluctuations as a linear chain (paper: `res:radial`) | `RadiusLinPath` |
| [RadialLimitFixedStep](RTS/Langevin/RadialOscillator/RadialLimitFixedStep.lean) | The limit chain of the radial fluctuations at fixed step (paper: `res:radial`) | `RadiusOscLaw` |
| [RadialFluctuationsHighDim](RTS/Langevin/RadialOscillator/RadialFluctuationsHighDim.lean) | The radial fluctuations for `D → ∞` at fixed step (paper: `res:radial`) | `RadiusOscDim` |
| [RadialLimitSmallSteps](RTS/Langevin/RadialOscillator/RadialLimitSmallSteps.lean) | The limit chain of the radial fluctuations for small steps (paper: `res:radial`) | `RadiusOscSmall` |
| [RadialLangevinLimit](RTS/Langevin/RadialOscillator/RadialLangevinLimit.lean) | Parameters and chains for the radial fluctuations in the Langevin limit (paper: `res:radial`) | `RadiusRadial` |

### FixedDimension: the stationary variance at fixed dimension

| file | content | former name |
|---|---|---|
| [ControlledPaths](RTS/Langevin/FixedDimension/ControlledPaths.lean) | Controlled paths in the coordinates `(ψ, R)` (part of `res:finiteD`(i)) | `FinDPath` |
| [TwoParameterControls](RTS/Langevin/FixedDimension/TwoParameterControls.lean) | Two-parameter controls and the end point of the path (part of `res:finiteD`(i)) | `FinDCtrl` |
| [NearIdentityPlaneMaps](RTS/Langevin/FixedDimension/NearIdentityPlaneMaps.lean) | Maps of the plane close to the identity (part of `res:finiteD`(i)) | `FinDArea` |
| [SmoothFamilies](RTS/Langevin/FixedDimension/SmoothFamilies.lean) | Uniform estimates for smooth functions of a step size, a state and a noise (part of `res:finiteD`(i)) | `FinDSmooth` |
| [BoundedStepExpansion](RTS/Langevin/FixedDimension/BoundedStepExpansion.lean) | First-order expansion of one step at bounded positions (part of `res:finiteD`(i)) | `FinDExpand` |
| [AngleRadiusCoordinates](RTS/Langevin/FixedDimension/AngleRadiusCoordinates.lean) | Angle and squared radius as coordinates of the pair (part of `res:finiteD`(i)) | `FinDCoord` |
| [GoodNoise](RTS/Langevin/FixedDimension/GoodNoise.lean) | The good noise (part of `res:finiteD`(i)) | `FinDGood` |
| [ShiftedNoisePath](RTS/Langevin/FixedDimension/ShiftedNoisePath.lean) | The pair chain driven by shifted noise (part of `res:finiteD`(i)) | `FinDShift` |
| [PairLocalLowerBound](RTS/Langevin/FixedDimension/PairLocalLowerBound.lean) | Local lower bound for the law of the pair (part of `res:finiteD`(i)) | `FinDLocal` |
| [PairLocalBoxes](RTS/Langevin/FixedDimension/PairLocalBoxes.lean) | The pair chain satisfies the local bounds on boxes away from the poles (part of `res:finiteD`(i)) | `FinDLoc` |
| [LocalBoundChains](RTS/Langevin/FixedDimension/LocalBoundChains.lean) | Chains of local lower bounds (part of `res:finiteD`(i)) | `FinDChain` |
| [LeavesPoles](RTS/Langevin/FixedDimension/LeavesPoles.lean) | The chain leaves the poles (part of `res:finiteD`(i)) | `FinDPole` |
| [ReachOneBall](RTS/Langevin/FixedDimension/ReachOneBall.lean) | From any start to one ball (part of `res:finiteD`(i)) | `FinDReach` |
| [PairMinorization](RTS/Langevin/FixedDimension/PairMinorization.lean) | The uniform lower bound for the pair (part of `res:finiteD`(i)) | `FinDMinor` |
| [StrongFieldKick](RTS/Langevin/FixedDimension/StrongFieldKick.lean) | One kick with a strong field (tool for `res:finiteD`(i)) | `FinDKick` |
| [StrongFieldMean](RTS/Langevin/FixedDimension/StrongFieldMean.lean) | Mean effect of a kick with a strong field (tool for `res:finiteD`(i)) | `FinDFar` |
| [ModerateFieldMean](RTS/Langevin/FixedDimension/ModerateFieldMean.lean) | Mean effect of a kick with a weak or moderate field (tool for `res:finiteD`(i)) | `FinDNear` |
| [FarDriftChain](RTS/Langevin/FixedDimension/FarDriftChain.lean) | The drift of the chain far from the origin (part of `res:finiteD`(i)) | `FinDDrift` |
| [PairDrift](RTS/Langevin/FixedDimension/PairDrift.lean) | The drift for the pair `(\|x\|², x·u)` (part of `res:finiteD`(i)) | `FinDPair` |
| [DirectionSumsFillBall](RTS/Langevin/FixedDimension/DirectionSumsFillBall.lean) | Sums of two directions fill a ball (part of `res:finiteD`(i)) | `FinDSum` |
| [AbsorbingSets](RTS/Langevin/FixedDimension/AbsorbingSets.lean) | Two stationary laws give two absorbing sets (part of `res:finiteD`(i)) | `FinDAbsorb` |
| [OneStationaryLaw](RTS/Langevin/FixedDimension/OneStationaryLaw.lean) | One stationary law on the full state space (part of `res:finiteD`(i)) | `FinDUniq` |
| [StationaryLawExists](RTS/Langevin/FixedDimension/StationaryLawExists.lean) | Existence of a stationary law for the chain without refreshment (part of `res:finiteD`(i)) | `FinDExist` |
| [EvenTaylor](RTS/Langevin/FixedDimension/EvenTaylor.lean) | Taylor expansion of even functions (tool for `res:finiteD`(i)) | `FinDTay` |
| [DefectCoefficients](RTS/Langevin/FixedDimension/DefectCoefficients.lean) | The weighted expansion of the defect integrand (tool for `res:finiteD`(i)) | `FinDCoef` |
| [TemperedLaw](RTS/Langevin/FixedDimension/TemperedLaw.lean) | The tempered law and its defect (tool for `res:finiteD`(i)) | `FinDLaw` |
| [TemperedDefectOneKick](RTS/Langevin/FixedDimension/TemperedDefectOneKick.lean) | The defect of the tempered law, one kick (tool for `res:finiteD`(i)) | `FinDDefect` |
| [TemperedDefect](RTS/Langevin/FixedDimension/TemperedDefect.lean) | The defect of the tempered law in weighted norm (`res:finiteD`(i)) | `FinDTemper` |
| [SmallStepFamilyBias](RTS/Langevin/FixedDimension/SmallStepFamilyBias.lean) | Bias of a family of chains with step size `h` (tool for `res:finiteD`(i)) | `FinDErg` |
| [StationaryVariance](RTS/Langevin/FixedDimension/StationaryVariance.lean) | The stationary variance at fixed dimension (`res:finiteD`(i)) | `FinDMain` |
| [FixedDimensionSampler](RTS/Langevin/FixedDimension/FixedDimensionSampler.lean) | `res:finiteD`(i) in the coordinates of the sampler | `FinDSampler` |
| [FixedDimensionStatement](RTS/Langevin/FixedDimension/FixedDimensionStatement.lean) | `res:finiteD`(i) | `FinDThm` |

### GeneralTargets: the ray tracer follows Langevin dynamics on every target with a Lipschitz score

| file | content | former name |
|---|---|---|
| [EuclideanBrownianMotion](RTS/Langevin/GeneralTargets/EuclideanBrownianMotion.lean) | Brownian motion in a Euclidean space (paper: `thm:langevin-general`) | `GelBm` |
| [NormalVectorMeans](RTS/Langevin/GeneralTargets/NormalVectorMeans.lean) | Means over one normal vector (paper: `thm:langevin-general`) | `GelNoise` |
| [LipschitzScoreSize](RTS/Langevin/GeneralTargets/LipschitzScoreSize.lean) | The size of a Lipschitz score in high dimension (paper: `thm:langevin-general`) | `GelScore` |
| [KickThirdOrder](RTS/Langevin/GeneralTargets/KickThirdOrder.lean) | The kick to third order (paper: `thm:langevin-general`) | `GelKick` |
| [ReferenceChain](RTS/Langevin/GeneralTargets/ReferenceChain.lean) | The reference chain (paper: `thm:langevin-general`) | `GelRef` |
| [StepVelocity](RTS/Langevin/GeneralTargets/StepVelocity.lean) | The velocity in one step (paper: `thm:langevin-general`) | `GelVel` |
| [StepInequalities](RTS/Langevin/GeneralTargets/StepInequalities.lean) | The sizes of the terms of one step (paper: `thm:langevin-general`) | `GelStep` |
| [CoupledOneStep](RTS/Langevin/GeneralTargets/CoupledOneStep.lean) | One step of both chains (paper: `thm:langevin-general`) | `GelOne` |
| [CoupledRun](RTS/Langevin/GeneralTargets/CoupledRun.lean) | Both chains on a fixed time interval (paper: `thm:langevin-general`) | `GelRun` |
| [RayTracerFollowsReference](RTS/Langevin/GeneralTargets/RayTracerFollowsReference.lean) | The ray tracer follows Langevin dynamics on every target with a Lipschitz score (paper: `thm:langevin-general`) | `GelMain` |
| [RayTracerAndReference](RTS/Langevin/GeneralTargets/RayTracerAndReference.lean) | The ray tracer next to the reference chain (paper: `thm:langevin-general`) | `GelRay` |
| [SymmetricCoordinate](RTS/Langevin/GeneralTargets/SymmetricCoordinate.lean) | One coordinate of a symmetric target (paper: `thm:langevin-general`) | `GelProd` |
| [ProductCoordinates](RTS/Langevin/GeneralTargets/ProductCoordinates.lean) | Product targets: the coordinates of the reference chain (paper: `thm:langevin-general`) | `GelCoord` |
| [LangevinAlongPath](RTS/Langevin/GeneralTargets/LangevinAlongPath.lean) | The Langevin equation along a continuous path (paper: `thm:langevin-general`) | `GelOde` |
| [ReferenceAgainstLangevin](RTS/Langevin/GeneralTargets/ReferenceAgainstLangevin.lean) | The reference chain and the Langevin equation along one path (paper: `thm:langevin-general`) | `GelPath` |
| [ReferencePathError](RTS/Langevin/GeneralTargets/ReferencePathError.lean) | The error of the reference chain along one path (paper: `thm:langevin-general`) | `GelErr` |
| [ReferenceMeanError](RTS/Langevin/GeneralTargets/ReferenceMeanError.lean) | The mean error of the reference chain for a Brownian path (paper: `thm:langevin-general`) | `GelMean` |
| [RayTracerFollowsLangevin](RTS/Langevin/GeneralTargets/RayTracerFollowsLangevin.lean) | The ray tracer follows the kinetic Langevin equation (paper: `thm:langevin-general`) | `GelLang` |
| [LangevinComparisonExamples](RTS/Langevin/GeneralTargets/LangevinComparisonExamples.lean) | The comparison with the Langevin equation on examples (paper: `thm:langevin-general`) | `GelLangEx` |
| [LangevinInvariantLaw](RTS/Langevin/GeneralTargets/LangevinInvariantLaw.lean) | The invariant law of the Langevin equation (paper: `thm:langevin-general`) | `GelStat` |
| [LangevinIndependentCoordinates](RTS/Langevin/GeneralTargets/LangevinIndependentCoordinates.lean) | The coordinates of the Langevin equation on a product target are independent copies (paper: `thm:langevin-general`) | `GelIndep` |
| [LangevinEachCoordinate](RTS/Langevin/GeneralTargets/LangevinEachCoordinate.lean) | Each coordinate has its own Langevin equation on a product target (paper: `thm:langevin-general`) | `GelMany` |
| [LangevinBatchExamples](RTS/Langevin/GeneralTargets/LangevinBatchExamples.lean) | A Gaussian target and logistic regression (paper: `thm:langevin-general`) | `GelEx` |
| [PartialRefreshOne](RTS/Langevin/GeneralTargets/PartialRefreshOne.lean) | One partial refresh (paper: `thm:langevin-general`) | `GelPrKick` |
| [PartialRefreshMean](RTS/Langevin/GeneralTargets/PartialRefreshMean.lean) | The mean over the normal vector of a partial refresh (paper: `thm:langevin-general`) | `GelPrMean` |
| [PartialRefreshVelocity](RTS/Langevin/GeneralTargets/PartialRefreshVelocity.lean) | The kick against a reference step with a larger friction (paper: `thm:langevin-general`) | `GelPrVel` |
| [PartialRefreshInequality](RTS/Langevin/GeneralTargets/PartialRefreshInequality.lean) | One step with a partial refresh, the inequality (paper: `thm:langevin-general`) | `GelPrStep` |
| [PartialRefreshCoupledStep](RTS/Langevin/GeneralTargets/PartialRefreshCoupledStep.lean) | One step with a partial refresh (paper: `thm:langevin-general`) | `GelPrOne` |
| [GeneralPairRun](RTS/Langevin/GeneralTargets/GeneralPairRun.lean) | Many steps, for a general pair of chains (paper: `thm:langevin-general`) | `GelPrRun` |
| [PartialRefreshRayTracer](RTS/Langevin/GeneralTargets/PartialRefreshRayTracer.lean) | The ray tracer with partial refreshes (paper: `thm:langevin-general`) | `GelPrRay` |
| [PartialRefreshProduct](RTS/Langevin/GeneralTargets/PartialRefreshProduct.lean) | Partial refreshes, every single coordinate of a product target (paper: `thm:langevin-general`) | `GelPrProd` |
| [PartialRefreshLangevin](RTS/Langevin/GeneralTargets/PartialRefreshLangevin.lean) | The ray tracer with partial refreshes follows the Langevin equation (paper: `thm:langevin-general`) | `GelPrLang` |
| [PartialRefreshExamples](RTS/Langevin/GeneralTargets/PartialRefreshExamples.lean) | Partial refreshes in equilibrium (paper: `thm:langevin-general`) | `GelPrEx` |
| [QuadraticPartMoments](RTS/Langevin/GeneralTargets/QuadraticPartMoments.lean) | The expansions of the turn and of the refresh, and the means of their quadratic parts | namespace `RTS.QuadraticPartMoments` |

## Adjusted

Metropolis tests, trees, acceptance.

### Exactness: the adjusted chain, refreshes, windows and doubling trees as Markov kernels

| file | content | former name |
|---|---|---|
| [AdjustedKernel](RTS/Adjusted/Exactness/AdjustedKernel.lean) | The adjusted chain as a Markov kernel (paper: `thm:exactness`, `thm:general`(i)) | `ExactChain` |
| [ExactnessInstances](RTS/Adjusted/Exactness/ExactnessInstances.lean) | An instance of the general theorem (paper: `lem:words`, last claim of `thm:general`) | `Leapfrog`, namespace `RTS` |
| [FullPartialRefresh](RTS/Adjusted/Exactness/FullPartialRefresh.lean) | The full and the partial refresh (paper: `thm:refresh`) | `Refreshes` |
| [TestedPathWithRefreshes](RTS/Adjusted/Exactness/TestedPathWithRefreshes.lean) | A path with refreshes inside and one test, as a Markov kernel (paper: `thm:general`(iii), `thm:refresh`(ii)) | `TestedPath` |
| [WindowsAndTrees](RTS/Adjusted/Exactness/WindowsAndTrees.lean) | Orbits and doubling trees (paper: `prop:tree-exactness`) | `Windows`, namespace `RTS` |
| [DoublingAlgorithm](RTS/Adjusted/Exactness/DoublingAlgorithm.lean) | The open blocks of the doubling algorithm (paper: `prop:tree-exactness`(ii), `thm:general`(iv)) | `TreeAlgorithm` |
| [MeanOverDependentInputs](RTS/Adjusted/Exactness/MeanOverDependentInputs.lean) | One test after a list of operations with random inputs (paper on constant-speed samplers, online appendix, `prop:f-warm`(i)) | namespace `RTS.DependentInputs` |
| [ReversedInputs](RTS/Adjusted/Exactness/ReversedInputs.lean) | Exactness for general random inputs (paper on constant-speed samplers, online appendix, `thm:s-test`(i)) | namespace `RTS.ReversedInputs` |
| [TestedPathDependentErrors](RTS/Adjusted/Exactness/TestedPathDependentErrors.lean) | Trajectories with refreshes inside, one test and dependent errors (paper on constant-speed samplers, online appendix, `prop:f-warm`(i)) | namespace `RTS.DependentErrors` |

### Jitter: the autocorrelation of `x²` under random trajectory angles

| file | content | former name |
|---|---|---|
| [JitterAutocorrelation](RTS/Adjusted/Jitter/JitterAutocorrelation.lean) | The autocorrelation of `x²` under random trajectory angles (paper: `prop:jitter`(ii)) | `JitterLaw` |

### RadialLimit: the limit chain of the radius for the adjusted samplers

| file | content | former name |
|---|---|---|
| [RadialStepNoise](RTS/Adjusted/RadialLimit/RadialStepNoise.lean) | The noise of one step in high dimension (paper: `res:radial-chain`) | `LargeNoise` |
| [TaggedCoordinate](RTS/Adjusted/RadialLimit/TaggedCoordinate.lean) | A tagged coordinate along a trajectory (paper: `res:radial-chain`) | `LargeTag` |
| [AdjustedLimitKernel](RTS/Adjusted/RadialLimit/AdjustedLimitKernel.lean) | The limit chain (paper: `res:radial-chain`) | `LargeLimitChain` |
| [AdjustedLimitConvergence](RTS/Adjusted/RadialLimit/AdjustedLimitConvergence.lean) | Convergence of one step to the limit chain (paper: `res:radial-chain`) | `LargeRadialLimit` |
| [AdjustedLimitChain](RTS/Adjusted/RadialLimit/AdjustedLimitChain.lean) | The pair of a position in the limit of large `D` (paper: `res:radial-chain`) | `LargeRadialChain` |
| [JointLimitOfEnergyError](RTS/Adjusted/RadialLimit/JointLimitOfEnergyError.lean) | The start, the energy error and the proposal together (paper on constant-speed samplers, online appendix, `thm:f-tested`) | namespace `RTS.JointLimit` |
| [LimitOfTheTestedChain](RTS/Adjusted/RadialLimit/LimitOfTheTestedChain.lean) | The limit of the tested chain (paper on constant-speed samplers, online appendix, `thm:f-tested`) | namespace `RTS.TestedLimit` |
| [TrajectoryWithAnyLength](RTS/Adjusted/RadialLimit/TrajectoryWithAnyLength.lean) | A trajectory in high dimensions with any number of steps (paper on constant-speed samplers, online appendix, `thm:f-tested`) | namespace `RTS.AnyLength` |
| [QuarterTurnTimes](RTS/Adjusted/RadialLimit/QuarterTurnTimes.lean) | Autocorrelation times of the tested chain with quarter turns (paper: `sec:f-acceptance`, the cost with Metropolis adjustment) | `QuarterTurnTimes` |

### FarStarts: starts far from the mode and geometric ergodicity with a first KDK step

| file | content | former name |
|---|---|---|
| [FarTrajectories](RTS/Adjusted/FarStarts/FarTrajectories.lean) | Trajectories that start far from the mode (paper: `prop:f-far`) | `FarStep` |
| [FarEnergyErrors](RTS/Adjusted/FarStarts/FarEnergyErrors.lean) | Energy errors far from the mode (paper: `prop:f-far`) | `FarWord` |
| [FarListRuns](RTS/Adjusted/FarStarts/FarListRuns.lean) | Trajectories from states far from the mode (paper: `prop:f-far`) | `FarRun` |
| [FarRandomLists](RTS/Adjusted/FarStarts/FarRandomLists.lean) | Starts far from the mode: random lists of steps (paper: `prop:f-far`) | `FarMix` |
| [FarAdjustedChain](RTS/Adjusted/FarStarts/FarAdjustedChain.lean) | The adjusted chain far from the mode (paper: `prop:f-far`) | `FarChain` |
| [FarStartStatements](RTS/Adjusted/FarStarts/FarStartStatements.lean) | Starts far from the mode, fixed lists of steps (paper: `prop:f-far`) | `FarMain` |
| [FarAcceptanceRates](RTS/Adjusted/FarStarts/FarAcceptanceRates.lean) | Acceptance rates far from the mode (paper: `prop:f-far`) | `FarRate` |
| [KdkDriftMinorization](RTS/Adjusted/FarStarts/KdkDriftMinorization.lean) | Drift and minorization of an adjusted chain (paper: `prop:kdk-ergodic`) | `KergAcc` |
| [KdkErgodicCases](RTS/Adjusted/FarStarts/KdkErgodicCases.lean) | A case in which the adjusted chain is geometrically ergodic (paper: `prop:kdk-ergodic`) | `KergCase` |
| [KdkAdjustedErgodic](RTS/Adjusted/FarStarts/KdkAdjustedErgodic.lean) | Geometric ergodicity of the adjusted chain, from a common part of the unadjusted chain (paper: `prop:kdk-ergodic`) | `KergErg` |
| [KdkFarTrajectories](RTS/Adjusted/FarStarts/KdkFarTrajectories.lean) | Trajectories that start far from the mode with a kick (paper: `prop:kdk-ergodic`) | `KergFar` |
| [KdkErgodicity](RTS/Adjusted/FarStarts/KdkErgodicity.lean) | The adjusted chain with DKD and KDK steps (paper: `prop:kdk-ergodic`) | `KergMain` |
| [CommonPartEveryLength](RTS/Adjusted/FarStarts/CommonPartEveryLength.lean) | A common part of a few steps at every trajectory length, any lists of sub-moves (paper: `prop:kdk-ergodic`, `thm:every-length`) | `KergPair` |
| [RandomListInvariance](RTS/Adjusted/FarStarts/RandomListInvariance.lean) | The target is stationary for the adjusted chain with a random list of steps (paper: `prop:kdk-ergodic`, `thm:exactness`) | `KergRev` |
| [CommonPartShort](RTS/Adjusted/FarStarts/CommonPartShort.lean) | Lists of sub-moves with exact scores (paper: `prop:kdk-ergodic`) | `KergShort` |

### OffShell: starts off the typical shell, and the noise constant of random splittings

| file | content | former name |
|---|---|---|
| [OffShellPlane](RTS/Adjusted/OffShell/OffShellPlane.lean) | Trajectories on the Gaussian and the plane (paper: `prop:off-shell`(i)) | `ShelPlane` |
| [OffShellEnergy](RTS/Adjusted/OffShell/OffShellEnergy.lean) | The energy error in the plane, and the acceptance rate (paper: `prop:off-shell`(i)) | `ShelLim` |
| [TurningPointFlow](RTS/Adjusted/OffShell/TurningPointFlow.lean) | The flow in the plane from a turning point (paper: `prop:off-shell`(ii), `lem:plane-flow`) | `ShelFlow` |
| [OffShellSign](RTS/Adjusted/OffShell/OffShellSign.lean) | The energy error in the plane for small steps (paper: `prop:off-shell`(ii)) | `ShelSign` |
| [OffShellJointLimit](RTS/Adjusted/OffShell/OffShellJointLimit.lean) | The acceptance rate if `W/h²` is close to a constant (paper: `prop:off-shell`(iii)) | `ShelJoint` |
| [OffShellCompositions](RTS/Adjusted/OffShell/OffShellCompositions.lean) | Small steps in high dimension for every list of compositions (paper: `prop:off-shell`(iii)) | `ShelList` |
| [OffShellRandomSteps](RTS/Adjusted/OffShell/OffShellRandomSteps.lean) | The mean constant of independent choices of the steps (paper: `prop:off-shell`(iii)) | `ShelRand` |
| [OffShellAdjustedChain](RTS/Adjusted/OffShell/OffShellAdjustedChain.lean) | The adjusted chain with a random choice of the scheme (paper: `prop:off-shell`(iii), (v)) | `ShelChain` |
| [FollowLimitUntilRejection](RTS/Adjusted/OffShell/FollowLimitUntilRejection.lean) | The end of a trajectory and the rejections off the shell (paper: `prop:off-shell`(v)) | `ShelNext` |
| [OffShellLimitPath](RTS/Adjusted/OffShell/OffShellLimitPath.lean) | The chain follows the limit map until it is rejected (paper: `prop:off-shell`(v)) | `ShelPath` |
| [AdjustedChainFromMode](RTS/Adjusted/OffShell/AdjustedChainFromMode.lean) | The first trajectory from the mode (paper: `prop:off-shell`(v)) | `ShelMode` |
| [QuarterTurnsFromMode](RTS/Adjusted/OffShell/QuarterTurnsFromMode.lean) | Quarter turns from the mode (paper: `prop:off-shell`(v)) | `ShelQuarter` |
| [UntestedReachShell](RTS/Adjusted/OffShell/UntestedReachShell.lean) | Trajectories without the test bring the chain to the shell (paper: `prop:off-shell`(vi)) | `ShelWarm` |
| [OffShellSchemes](RTS/Adjusted/OffShell/OffShellSchemes.lean) | The mean constant of DKD and KDK, and the sign of `r² - m(θ)` (paper: `prop:off-shell`) | `ShelMain` |
| [BlockConstants](RTS/Adjusted/OffShell/BlockConstants.lean) | The noise constant of random splittings (paper: `tab:integrators`) | `ShelConst` |

### NoisyTests: accept tests on a noisy log ratio

| file | content | former name |
|---|---|---|
| [NoisyTestChain](RTS/Adjusted/NoisyTests/NoisyTestChain.lean) | Chains with an accept test (paper: `prop:s-batch-test`) | `TestChain` |
| [PenaltyTest](RTS/Adjusted/NoisyTests/PenaltyTest.lean) | Penalty tests (paper: `prop:f-batch-tests`, part (ii)) | `Penalty` |
| [PenaltyEveryProposal](RTS/Adjusted/NoisyTests/PenaltyEveryProposal.lean) | Noisy accept tests for every proposal kernel and every target | `AnyProposal` |
| [AnyNoisyRule](RTS/Adjusted/NoisyTests/AnyNoisyRule.lean) | Any acceptance rule that uses a noisy log ratio (paper: `prop:s-batch-test`, part (i)) | `AnyRule` |
| [PenaltyExample](RTS/Adjusted/NoisyTests/PenaltyExample.lean) | An example for `prop:f-batch-tests`(ii) | `ExPenalty` |
| [SequentialInformation](RTS/Adjusted/NoisyTests/SequentialInformation.lean) | The information bound for sequential rules (paper: `prop:f-batch-tests`, first step) | `SeqInfo` |
| [SequentialPair](RTS/Adjusted/NoisyTests/SequentialPair.lean) | One pair and its swap for sequential rules (paper: `prop:f-batch-tests`, second step) | `SeqPair` |
| [SequentialBound](RTS/Adjusted/NoisyTests/SequentialBound.lean) | Rules that choose their batch size: the information bound (paper: `prop:f-batch-tests`) | `SeqRule` |
| [SequentialChain](RTS/Adjusted/NoisyTests/SequentialChain.lean) | The chain with a sequential accept test (paper: `prop:f-batch-tests`, part (ii), averaging and cost) | `SeqChain` |
| [SequentialGaussian](RTS/Adjusted/NoisyTests/SequentialGaussian.lean) | Sequential rules on normal terms (paper: `prop:f-batch-tests`, part (ii)) | `SeqGauss` |
| [SequentialExample](RTS/Adjusted/NoisyTests/SequentialExample.lean) | An example for sequential rules (paper: `prop:f-batch-tests`, part (ii)) | `SeqExample` |
| [SequentialConstantSharp](RTS/Adjusted/NoisyTests/SequentialConstantSharp.lean) | The constant of the pair bound for sequential rules cannot be lowered (paper: `prop:f-batch-tests`, part (ii)) | `SeqSharp` |
| [SequentialTwoValues](RTS/Adjusted/NoisyTests/SequentialTwoValues.lean) | Terms with two values (paper: text of `sec:f-batch-tests`) | `SeqTwoValues` |
| [WhitenedNumbers](RTS/Adjusted/NoisyTests/WhitenedNumbers.lean) | Numbers behind the bound for an effective sample (paper: `prop:s-batch-test` and `prop:f-batch-tests`) | `WhiteScalar` |
| [WhitenedTests](RTS/Adjusted/NoisyTests/WhitenedTests.lean) | The cost of noisy accept tests (paper: `prop:s-batch-test`, part (ii)) | `WhitePenalty` |
| [WhitenedCost](RTS/Adjusted/NoisyTests/WhitenedCost.lean) | The cost of an effective sample of a coordinate (paper: `prop:s-batch-test`, part (ii)) | `WhiteFloor` |
| [WhitenedInformation](RTS/Adjusted/NoisyTests/WhitenedInformation.lean) | Few rejections need many terms (paper: `prop:f-batch-tests`, part (i)) | `WhiteInfo` |
| [WhitenedSequential](RTS/Adjusted/NoisyTests/WhitenedSequential.lean) | Rules that choose their batch size (paper: `prop:f-batch-tests`, part (i)) | `WhiteSeq` |
| [WhitenedEither](RTS/Adjusted/NoisyTests/WhitenedEither.lean) | Either a transition or an effective sample is expensive (paper: `prop:f-batch-tests`, part (ii)) | `WhiteEither` |
| [WhitenedExample](RTS/Adjusted/NoisyTests/WhitenedExample.lean) | The bound for noisy tests on two points (paper: `prop:s-batch-test`) | `WhiteExample` |
| [NoisyTreesFloor](RTS/Adjusted/NoisyTests/NoisyTreesFloor.lean) | Windows and doubling trees with noisy weights (paper: text of `sec:f-batch-tests`) | `TextAdjFloor` |
| [PenaltyAnisotropicNoise](RTS/Adjusted/NoisyTests/PenaltyAnisotropicNoise.lean) | Penalty tests under anisotropic gradient noise (paper: `prop:f-batch-tests`, part (ii), for noise of any covariance) | `TextCleanPenalty` |
| [CostBoundExamples](RTS/Adjusted/NoisyTests/CostBoundExamples.lean) | Examples for the cost bounds (paper: text around `prop:cramer-rao` and `prop:f-batch-tests`) | `OracleExamples` |
| [PenaltyConstant](RTS/Adjusted/NoisyTests/PenaltyConstant.lean) | Numbers of the penalty test (paper: `prop:f-batch-tests`) | `PenaltyConst` |

### AdjustedRemarks: a coordinate along the flow, resonances, and the mean acceptance rate

| file | content | former name |
|---|---|---|
| [QuarterTurnRemarks](RTS/Adjusted/AdjustedRemarks/QuarterTurnRemarks.lean) | One coordinate along the flow on the Gaussian (paper: running text of section 4) | `TextAdjGauss` |
| [FixedHorizonResonance](RTS/Adjusted/AdjustedRemarks/FixedHorizonResonance.lean) | Resonances of a fixed horizon (paper: running text of section 4 before `prop:jitter`) | `TextAdjJitter` |
| [MeanAcceptanceRemark](RTS/Adjusted/AdjustedRemarks/MeanAcceptanceRemark.lean) | The mean acceptance rate and the mean of `\|W\|` (paper: text after `alg:tuner`) | `AcceptMean` |

### GeneralAcceptance: the acceptance rate on general targets

| file | content | former name |
|---|---|---|
| [AcceptanceDefs](RTS/Adjusted/GeneralAcceptance/AcceptanceDefs.lean) | The acceptance rate of the ray tracer on general targets: definitions | `AccDefs` |
| [AcceptanceRidge](RTS/Adjusted/GeneralAcceptance/AcceptanceRidge.lean) | Ridge functions: derivatives of the potential (paper: `thm:test`, examples) | `AccExRidge` |
| [FrobeniusNorm](RTS/Adjusted/GeneralAcceptance/FrobeniusNorm.lean) | The Frobenius norm of linear maps (paper: `thm:acceptance`) | `AccFro` |
| [KickDerivative](RTS/Adjusted/GeneralAcceptance/KickDerivative.lean) | The derivative of the kick on the unit sphere (paper: `thm:acceptance`) | `AccKick` |
| [KickRadialPart](RTS/Adjusted/GeneralAcceptance/KickRadialPart.lean) | The radial part of the energy error at a midpoint (paper: `thm:acceptance`) | `AccKickRad` |
| [MidpointScoreLaw](RTS/Adjusted/GeneralAcceptance/MidpointScoreLaw.lean) | The score at the midpoint of a step in the stationary law (paper: `thm:acceptance`, step 5 of the proof) | `AccMainMid` |
| [OneStepRejection](RTS/Adjusted/GeneralAcceptance/OneStepRejection.lean) | The rejection rate of one step in the stationary law (paper: `thm:acceptance`, step 5 of the proof) | `AccMainOne` |
| [MidpointSumInequalities](RTS/Adjusted/GeneralAcceptance/MidpointSumInequalities.lean) | Inequalities between real numbers for the sum over the midpoints (paper: `thm:acceptance`, step 5 of the proof) | `AccMainReal` |
| [TrajectoryRejection](RTS/Adjusted/GeneralAcceptance/TrajectoryRejection.lean) | The rejection bound in the units of the target (paper: `thm:acceptance`) | `AccMainRun` |
| [StepFromMidpoint](RTS/Adjusted/GeneralAcceptance/StepFromMidpoint.lean) | One DKD step seen from its midpoint | `AccMid` |
| [RejectionAtMidpoint](RTS/Adjusted/GeneralAcceptance/RejectionAtMidpoint.lean) | The rejection rate of one step at a fixed midpoint (paper: `thm:acceptance`) | `AccPoint` |
| [DirectionGradients](RTS/Adjusted/GeneralAcceptance/DirectionGradients.lean) | Gradients on the sphere of directions at a midpoint (paper: `thm:acceptance`) | `AccPointGrad` |
| [MidpointKeyEstimate](RTS/Adjusted/GeneralAcceptance/MidpointKeyEstimate.lean) | The key estimate at a midpoint (paper: `thm:acceptance`) | `AccPointKey` |
| [ScoreSecondDifference](RTS/Adjusted/GeneralAcceptance/ScoreSecondDifference.lean) | The second difference of the score at a midpoint (paper: `thm:acceptance`) | `AccPointSeg` |
| [SphereCalculus](RTS/Adjusted/GeneralAcceptance/SphereCalculus.lean) | Calculus on the unit sphere (paper: `thm:acceptance`) | `AccSphere` |
| [SphereExtension](RTS/Adjusted/GeneralAcceptance/SphereExtension.lean) | Extension of a function from the unit sphere to the whole space (paper: `thm:acceptance`) | `AccSphereExt`, namespace `RTS.AccSphere` |
| [GaussianPoincare](RTS/Adjusted/GeneralAcceptance/GaussianPoincare.lean) | The Gaussian Poincaré inequality for `C¹` functions (paper: `thm:acceptance`) | `AccSphereGauss`, namespace `RTS.AccSphere` |
| [RejectionTelescoping](RTS/Adjusted/GeneralAcceptance/RejectionTelescoping.lean) | A trajectory is rejected at most `K` times as often as one step | `AccTele` |
| [WarmStartRayTracer](RTS/Adjusted/GeneralAcceptance/WarmStartRayTracer.lean) | Warm starts and refreshes for the ray tracer | `AccTeleChain` |
| [RejectionExamples](RTS/Adjusted/GeneralAcceptance/RejectionExamples.lean) | Partial refreshes inside a trajectory, and an example | `AccTeleEx` |
| [WarmStartUntested](RTS/Adjusted/GeneralAcceptance/WarmStartUntested.lean) | Warm starts: the chain without the test, and the summary | `AccTeleFree` |
| [RejectionOverSegments](RTS/Adjusted/GeneralAcceptance/RejectionOverSegments.lean) | The rejection rate of a tested path is at most the sum over its segments | `AccTelePath` |
| [WarmStartRejections](RTS/Adjusted/GeneralAcceptance/WarmStartRejections.lean) | Rejections of a chain from a start with a bounded density | `AccTeleWarm` |
| [AcceptanceGeneralTargets](RTS/Adjusted/GeneralAcceptance/AcceptanceGeneralTargets.lean) | The acceptance rate of the exact sampler on general targets (paper: `thm:acceptance`) | `AccMain` |
| [AcceptanceFromPotential](RTS/Adjusted/GeneralAcceptance/AcceptanceFromPotential.lean) | The assumptions of the acceptance theorem in terms of the potential (paper: `thm:acceptance`) | `AccMainClass` |
| [AcceptanceNormalLimit](RTS/Adjusted/GeneralAcceptance/AcceptanceNormalLimit.lean) | How far the constant of the acceptance theorem is from the limit on the normal law (paper: text after `thm:acceptance`) | `AccExLimit` |
| [RejectionAtMidpointNormal](RTS/Adjusted/GeneralAcceptance/RejectionAtMidpointNormal.lean) | The standard normal law in the class of targets (paper: `thm:acceptance`) | `AccPointEx` |
| [AcceptanceWarmStart](RTS/Adjusted/GeneralAcceptance/AcceptanceWarmStart.lean) | Refreshes and warm starts with the bound of `thm:acceptance` | `AccTeleMain` |
| [AcceptanceWarmRefreshed](RTS/Adjusted/GeneralAcceptance/AcceptanceWarmRefreshed.lean) | Refreshes and warm starts with either bound of `thm:acceptance` | `RvAWarm` |
| [RidgeLinearTerm](RTS/Adjusted/GeneralAcceptance/RidgeLinearTerm.lean) | Ridge functions with a linear term (paper on constant-speed samplers, online appendix, `thm:s-test`(iii)) | namespace `RTS.RidgeLinearTerm` |
| [LogisticRejection](RTS/Adjusted/GeneralAcceptance/LogisticRejection.lean) | The rejection rate for logistic regression with a normal prior (paper: text after `thm:test`, and text after `thm:s-test`) | `LogisticRejection` |

## Optimality

The lower bound for averages on every target, and that Algorithm 2 attains it.

### FrictionMatrix: the Poisson equation with a friction matrix that depends on the position

| file | content | former name |
|---|---|---|
| [FrictionMatrixDefs](RTS/Optimality/FrictionMatrix/FrictionMatrixDefs.lean) | Langevin dynamics with a friction matrix that depends on the position: definitions (paper: `thm:friction-matrix`) | `FricDefs` |
| [FrictionMatrixEnergy](RTS/Optimality/FrictionMatrix/FrictionMatrixEnergy.lean) | An energy for the chain with a friction matrix (paper: `lem:friction-matrix`) | `FricEnergy` |
| [FrictionMatrixStepDerivative](RTS/Optimality/FrictionMatrix/FrictionMatrixStepDerivative.lean) | The derivative of one step (paper: `lem:friction-matrix`) | `FricChain` |
| [FrictionMatrixCoefficients](RTS/Optimality/FrictionMatrix/FrictionMatrixCoefficients.lean) | Small coefficients of the derivatives of one step (paper: `lem:friction-matrix`) | `FricCoef` |
| [FrictionMatrixFamilies](RTS/Optimality/FrictionMatrix/FrictionMatrixFamilies.lean) | Families of functions along the chain, and their derivatives (paper: `lem:friction-matrix`) | `FricJet` |
| [FrictionMatrixNoiseIntegrals](RTS/Optimality/FrictionMatrix/FrictionMatrixNoiseIntegrals.lean) | Integrals over the noise of one step (paper: `lem:friction-matrix`) | `FricLight` |
| [FrictionMatrixQuadraticForm](RTS/Optimality/FrictionMatrix/FrictionMatrixQuadraticForm.lean) | The quadratic form in the derivatives (paper: `lem:friction-matrix`) | `FricLam` |
| [FrictionMatrixManySteps](RTS/Optimality/FrictionMatrix/FrictionMatrixManySteps.lean) | One step, and the product of many steps (paper: `lem:friction-matrix`) | `FricOne` |
| [BernsteinSmoothing](RTS/Optimality/FrictionMatrix/BernsteinSmoothing.lean) | Smoothing in one unit of time, by the method of Bernstein (paper: `lem:friction-matrix`) | `FricBern` |
| [FrictionMatrixUnitTime](RTS/Optimality/FrictionMatrix/FrictionMatrixUnitTime.lean) | Families of functions over a unit of time (paper: `lem:friction-matrix`) | `FricTime` |
| [FrictionMatrixDerivatives](RTS/Optimality/FrictionMatrix/FrictionMatrixDerivatives.lean) | Derivatives of the expectations of the chain, uniform in the step (paper: `lem:friction-matrix`) | `FricMain` |
| [FrictionMatrixBoundsInstance](RTS/Optimality/FrictionMatrix/FrictionMatrixBoundsInstance.lean) | The bounds for every friction matrix, and one instance (paper: `lem:friction-matrix`, `thm:friction-matrix`) | `FricEx` |
| [FrictionPoissonExpectation](RTS/Optimality/FrictionMatrix/FrictionPoissonExpectation.lean) | The Poisson equation for a friction matrix, part 1: the expectation after many steps (paper: `thm:friction-matrix`) | `FripOp` |
| [FrictionPoissonDerivatives](RTS/Optimality/FrictionMatrix/FrictionPoissonDerivatives.lean) | The Poisson equation for a friction matrix, part 2: derivatives of the expectation at all times (paper: `thm:friction-matrix`) | `FripUnif` |
| [FrictionPoissonDiscounted](RTS/Optimality/FrictionMatrix/FrictionPoissonDiscounted.lean) | The Poisson equation for a friction matrix, part 3: discounted sums (paper: `thm:friction-matrix`) | `FripSum` |
| [FrictionPoissonSize](RTS/Optimality/FrictionMatrix/FrictionPoissonSize.lean) | The Poisson equation for a friction matrix, part 4: the discounted sum against its size (paper: `thm:friction-matrix`) | `FripSize` |
| [FrictionPoissonOneStep](RTS/Optimality/FrictionMatrix/FrictionPoissonOneStep.lean) | The Poisson equation for a friction matrix, part 5: one step against the generator (paper: `thm:friction-matrix`) | `FripTaylor` |
| [FrictionPoissonUnique](RTS/Optimality/FrictionMatrix/FrictionPoissonUnique.lean) | The Poisson equation for a friction matrix, part 6: uniqueness (paper: `thm:friction-matrix`) | `FripLiouville` |
| [FrictionPoissonSolution](RTS/Optimality/FrictionMatrix/FrictionPoissonSolution.lean) | The Poisson equation for a friction matrix, part 7: the solution (paper: `thm:friction-matrix`) | `FripSolve` |
| [FrictionPoissonExamples](RTS/Optimality/FrictionMatrix/FrictionPoissonExamples.lean) | The Poisson equation for a friction matrix, part 8: which friction matrices are covered (paper: `thm:friction-matrix`) | `FripEx` |
| [FrictionPoissonEveryMatrix](RTS/Optimality/FrictionMatrix/FrictionPoissonEveryMatrix.lean) | The Poisson equation for a friction matrix, part 9: every friction matrix (paper: `thm:friction-matrix`) | `FripRoot` |
| [FrictionPoissonTheorem](RTS/Optimality/FrictionMatrix/FrictionPoissonTheorem.lean) | The Poisson equation for a friction matrix, part 10: the theorem (paper: `thm:friction-matrix`) | `FripMain` |

### StrongBatchNoise: averages when the batches supply the friction

| file | content | former name |
|---|---|---|
| [StrongNoiseBatches](RTS/Optimality/StrongBatchNoise/StrongNoiseBatches.lean) | Batches with a noise of order `h ^ (-1/2)` (paper: `thm:strong-general`) | `StrnBatch` |
| [StrongNoiseOneStep](RTS/Optimality/StrongBatchNoise/StrongNoiseOneStep.lean) | One step with score noise of order `h ^ (-1/2)` (paper: `thm:strong-general`) | `StrnExpand` |
| [StrongNoiseThirdOrder](RTS/Optimality/StrongBatchNoise/StrongNoiseThirdOrder.lean) | The mean of the third-order term (paper: `thm:strong-general`) | `StrnThird` |
| [StrongNoiseStepExpansion](RTS/Optimality/StrongBatchNoise/StrongNoiseStepExpansion.lean) | The third-order term of a step in the regime of strong noise (paper: `thm:strong-general`) | `StrnStep` |
| [StrongNoiseEnergy](RTS/Optimality/StrongBatchNoise/StrongNoiseEnergy.lean) | The energy in the regime of strong noise (paper: `thm:strong-general`) | `StrnDrift` |
| [StrongNoiseEnergyChain](RTS/Optimality/StrongBatchNoise/StrongNoiseEnergyChain.lean) | The size of the kick with strong noise (paper: `thm:strong-general`) | `StrnKick` |
| [StrongNoiseTruncated](RTS/Optimality/StrongBatchNoise/StrongNoiseTruncated.lean) | One step on truncated functions (paper: `thm:strong-general`) | `StrnCut` |
| [StrongNoiseMinorization](RTS/Optimality/StrongBatchNoise/StrongNoiseMinorization.lean) | A common part of the two-step kernel when the noise grows as the step decreases (paper: `thm:strong-general`) | `StrnMinor` |
| [StrongNoiseExistence](RTS/Optimality/StrongBatchNoise/StrongNoiseExistence.lean) | Existence of a stationary law with strong noise (paper: `thm:strong-general`) | `StrnStat` |
| [StrongNoiseUnique](RTS/Optimality/StrongBatchNoise/StrongNoiseUnique.lean) | One stationary law from a weight and a common part (paper: `thm:strong-general`) | `StrnUniq` |
| [StrongNoiseWeightAverages](RTS/Optimality/StrongBatchNoise/StrongNoiseWeightAverages.lean) | Averages along a chain whose energy has only a weight as a moment (paper: `thm:strong-general`) | `StrnMean` |
| [StrongNoiseAverages](RTS/Optimality/StrongBatchNoise/StrongNoiseAverages.lean) | The order of the error with score noise of order `h ^ (-1/2)` (paper: `thm:strong-general`) | `StrnSpace` |
| [StrongNoiseLeadingBias](RTS/Optimality/StrongBatchNoise/StrongNoiseLeadingBias.lean) | The leading term of the bias with strong noise (paper: `thm:strong-general`) | `StrnLead` |
| [StrongNoiseAlgorithm](RTS/Optimality/StrongBatchNoise/StrongNoiseAlgorithm.lean) | Score noise of order `h ^ (-1/2)` for Algorithm 2 (paper: `thm:strong-general`) | `StrnAlgo` |
| [StrongNoiseLogistic](RTS/Optimality/StrongBatchNoise/StrongNoiseLogistic.lean) | Data for the examples with strong noise (paper: `thm:strong-general`, `cor:strong-cost`) | `StrnCase` |
| [StrongNoiseCost](RTS/Optimality/StrongBatchNoise/StrongNoiseCost.lean) | The cost in gradients of single data points (paper: `cor:strong-cost`) | `StrnCost` |

### PositionCovariance: the same for errors whose covariance depends on the position

| file | content | former name |
|---|---|---|
| [FrictionMatricesEnergy](RTS/Optimality/PositionCovariance/FrictionMatricesEnergy.lean) | One energy for all friction matrices between two bounds (paper: `thm:strong-general`) | `CovaEnergy` |
| [PositionCovDrift](RTS/Optimality/PositionCovariance/PositionCovDrift.lean) | The energy with a friction matrix from the batches (paper: `thm:strong-general`) | `CovaDrift` |
| [PositionCovEnergyChain](RTS/Optimality/PositionCovariance/PositionCovEnergyChain.lean) | The energy along the chain when the covariance of the batch noise depends on the position (paper: `thm:strong-general`) | `CovaKick` |
| [PositionCovExpansion](RTS/Optimality/PositionCovariance/PositionCovExpansion.lean) | The expansion of the step when the covariance of the batch noise depends on the position (paper: `thm:strong-general`) | `CovaStep` |
| [PositionCovExistence](RTS/Optimality/PositionCovariance/PositionCovExistence.lean) | Existence of a stationary law when the covariance of the errors depends on the position (paper: `thm:strong-general`) | `CovaStat` |
| [PositionCovUnique](RTS/Optimality/PositionCovariance/PositionCovUnique.lean) | The stationary law is unique when there is a refresh, for every covariance of the errors (paper: `thm:strong-general`) | `CovaUniq` |
| [PositionCovAverages](RTS/Optimality/PositionCovariance/PositionCovAverages.lean) | Averages of the chain when the covariance of the batch noise depends on the position (paper: `thm:strong-general`) | `CovaKit` |
| [PositionCovBias](RTS/Optimality/PositionCovariance/PositionCovBias.lean) | The leading term of the bias when the covariance of the errors depends on the position (paper: `thm:strong-general`) | `CovaBias` |
| [PositionCovAlgorithm](RTS/Optimality/PositionCovariance/PositionCovAlgorithm.lean) | Algorithm 2 when the covariance of the score errors depends on the position (paper: `thm:strong-general`) | `CovaAlgo` |
| [PositionCovCost](RTS/Optimality/PositionCovariance/PositionCovCost.lean) | The cost of Algorithm 2 when the covariance of the errors depends on the position (paper: `cor:strong-cost`, `thm:optimal`) | `CovaCost` |
| [PositionCovInstances](RTS/Optimality/PositionCovariance/PositionCovInstances.lean) | Instances of the theorem for errors with a covariance that depends on the position (paper: `thm:strong-general`, `cor:strong-cost`) | `CovaInst` |
| [PositionCovStatements](RTS/Optimality/PositionCovariance/PositionCovStatements.lean) | Friction from the batches: the final statements (paper: `thm:strong-general`, `cor:strong-cost`) | `CovaMain` |

### LowerBound: the information bound for averages on every target

| file | content | former name |
|---|---|---|
| [TiltedMeans](RTS/Optimality/LowerBound/TiltedMeans.lean) | Means under tilted targets (paper: `thm:info`) | `InfoTilt` |
| [NoisyScoreFamily](RTS/Optimality/LowerBound/NoisyScoreFamily.lean) | Noisy scores of a one-parameter family of targets (paper: `thm:info`) | `InfoOracle` |
| [RunScoreSecondMoment](RTS/Optimality/LowerBound/RunScoreSecondMoment.lean) | The second moment of the score of a run (paper: `thm:info`) | `InfoScore`, namespace `RTS.InfoOracle` |
| [VanTreesRun](RTS/Optimality/LowerBound/VanTreesRun.lean) | The van Trees inequality for a run (paper: `thm:info`) | `InfoTrees`, namespace `RTS.InfoOracle` |
| [WholeRunBound](RTS/Optimality/LowerBound/WholeRunBound.lean) | The information bound for a whole run (paper: `thm:info`) | `InfoRun`, namespace `RTS.InfoOracle` |
| [InformationBudget](RTS/Optimality/LowerBound/InformationBudget.lean) | A method with an information budget (paper: `thm:info`) | `InfoStop`, namespace `RTS.InfoOracle` |
| [LocalMinimax](RTS/Optimality/LowerBound/LocalMinimax.lean) | The local minimax bound for one direction (paper: `thm:info`) | `InfoMinimax`, namespace `RTS.InfoOracle` |
| [BoundOnePerturbation](RTS/Optimality/LowerBound/BoundOnePerturbation.lean) | Noisy scores along one perturbation of the target, and their information (paper: `thm:info`) | `InfoDirection` |
| [BoundEveryTarget](RTS/Optimality/LowerBound/BoundEveryTarget.lean) | The constant of the information bound for posterior averages on every target (paper: `thm:info`) | `InfoMain` |
| [BoundTypicalInformation](RTS/Optimality/LowerBound/BoundTypicalInformation.lean) | The information bound with a condition at the target itself (paper: `thm:info`) | `InfoTypical`, namespace `RTS.InfoMain` |
| [NonCompactPerturbations](RTS/Optimality/LowerBound/NonCompactPerturbations.lean) | Perturbations without compact support (paper: `thm:info`) | `InfoCutoff` |
| [BoundValue](RTS/Optimality/LowerBound/BoundValue.lean) | The value of the information bound (paper: `thm:info`) | `InfoValue` |
| [BoundGaussianLinear](RTS/Optimality/LowerBound/BoundGaussianLinear.lean) | The information bound for linear functions on Gaussian targets (paper: `thm:info`, `thm:cost-law`(iv)) | `InfoGauss` |
| [BoundSequences](RTS/Optimality/LowerBound/BoundSequences.lean) | The largest error for sequences of methods (paper: `thm:info`) | `InfoLimit` |
| [IndependentPoints](RTS/Optimality/LowerBound/IndependentPoints.lean) | Methods with independent points (paper: `thm:info`, the text after it) | `InfoDesign` |
| [IndependentPointsAttain](RTS/Optimality/LowerBound/IndependentPointsAttain.lean) | The information bound is attained, and other points can do better (paper: the text after `thm:info`) | `InfoSharp` |
| [BoundSmallestNoise](RTS/Optimality/LowerBound/BoundSmallestNoise.lean) | The value of the information bound is the smallest noise along a field (paper: `thm:optimal`) | `OptField` |
| [BoundMatchesCost](RTS/Optimality/LowerBound/BoundMatchesCost.lean) | The cost of Algorithm 2 and the lower bound contain the same number (paper: `thm:optimal`) | `OptAll` |
| [BoundConstantFriction](RTS/Optimality/LowerBound/BoundConstantFriction.lean) | The constant of the lower bound at every friction (paper: `prop:optimal-constant`(ii)) | `OptConst` |
| [BoundEveryNoiseLevel](RTS/Optimality/LowerBound/BoundEveryNoiseLevel.lean) | A lower bound that holds at every level of the noise (paper: `thm:optimal`(iii)) | `OptUnif` |

### BoundAttained: the algorithm attains the information bound

| file | content | former name |
|---|---|---|
| [NearTargetsDefs](RTS/Optimality/BoundAttained/NearTargetsDefs.lean) | The algorithm at all targets near a given one: definitions (paper: `thm:optimal`) | `LamDefs` |
| [NearTargetsEnergy](RTS/Optimality/BoundAttained/NearTargetsEnergy.lean) | The energy at all targets near a given one (paper: `thm:optimal`) | `LamEn` |
| [NearTargetsWeight](RTS/Optimality/BoundAttained/NearTargetsWeight.lean) | The weight contracts in the mean along one step (paper: `thm:optimal`) | `LamDrift` |
| [NearTargetsEnergyChange](RTS/Optimality/BoundAttained/NearTargetsEnergyChange.lean) | The change of the energy in one step (paper: `thm:optimal`) | `LamDriftSize` |
| [NearTargetsWeightExample](RTS/Optimality/BoundAttained/NearTargetsWeightExample.lean) | An example for the energy and the contraction of the weight (paper: `thm:optimal`) | `LamDriftEx` |
| [NearTargetsMoments](RTS/Optimality/BoundAttained/NearTargetsMoments.lean) | One step with random kicks: exponential moments of the energy (paper: `thm:optimal`) | `LamTame` |
| [NearTargetsKernelExpansion](RTS/Optimality/BoundAttained/NearTargetsKernelExpansion.lean) | One step with random kicks: the expansion of the kernel (paper: `thm:optimal`) | `LamStep` |
| [NearTargetsTaylor](RTS/Optimality/BoundAttained/NearTargetsTaylor.lean) | One step with random kicks: the Taylor formula (paper: `thm:optimal`) | `LamStepForm` |
| [NearTargetsTaylorMeans](RTS/Optimality/BoundAttained/NearTargetsTaylorMeans.lean) | One step with random kicks: the means of the terms of the Taylor formula (paper: `thm:optimal`) | `LamStepMean` |
| [NearTargetsAverages](RTS/Optimality/BoundAttained/NearTargetsAverages.lean) | Averages along a chain at all targets near a given one (paper: `thm:optimal`) | `LamKit` |
| [NearTargetsTruncated](RTS/Optimality/BoundAttained/NearTargetsTruncated.lean) | One step on truncated functions at all targets near a given one (paper: `thm:optimal`) | `LamKitCut` |
| [NearTargetsSums](RTS/Optimality/BoundAttained/NearTargetsSums.lean) | Sums along a chain at all targets near a given one (paper: `thm:optimal`) | `LamKitSum` |
| [NearTargetsMean](RTS/Optimality/BoundAttained/NearTargetsMean.lean) | The mean at a target near a given one (paper: `thm:optimal`) | `LamLocal` |
| [RandomKickConditions](RTS/Optimality/BoundAttained/RandomKickConditions.lean) | The conditions of the averages theorem for a step with random kicks (paper: `thm:optimal`) | `LamGo` |
| [NormalErrorKicks](RTS/Optimality/BoundAttained/NormalErrorKicks.lean) | The kicks of the algorithm with normal errors (paper: `thm:optimal`) | `LamNorm` |
| [NormalErrorKickFunction](RTS/Optimality/BoundAttained/NormalErrorKickFunction.lean) | The kick of the algorithm as a function of the normal errors (paper: `thm:optimal`) | `LamNormCut` |
| [NormalErrorLaw](RTS/Optimality/BoundAttained/NormalErrorLaw.lean) | The law of the normal errors of one step (paper: `thm:optimal`) | `LamNormLaw` |
| [NormalErrorDamping](RTS/Optimality/BoundAttained/NormalErrorDamping.lean) | The mean of the damping (paper: `thm:optimal`) | `LamNormMean` |
| [NormalErrorMoments](RTS/Optimality/BoundAttained/NormalErrorMoments.lean) | Moments of a kick from its even and its odd part (paper: `thm:optimal`) | `LamNormMom` |
| [NormalErrorRuns](RTS/Optimality/BoundAttained/NormalErrorRuns.lean) | Runs of the algorithm with normal errors (paper: `thm:optimal`) | `LamRun` |
| [AlgorithmAsMethod](RTS/Optimality/BoundAttained/AlgorithmAsMethod.lean) | Algorithm 2 with normal errors as a method that asks an oracle (paper: `thm:optimal`) | `LamMeth` |
| [AlgorithmAsMethodNumbers](RTS/Optimality/BoundAttained/AlgorithmAsMethodNumbers.lean) | The random numbers of the algorithm with normal errors (paper: `thm:optimal`) | `LamMethRun` |
| [AttainedUpperBound](RTS/Optimality/BoundAttained/AttainedUpperBound.lean) | The upper bound for the algorithm with normal errors (paper: `thm:optimal`) | `LamUp` |
| [AttainedUpperCore](RTS/Optimality/BoundAttained/AttainedUpperCore.lean) | The mean squared error at all targets near a given one (paper: `thm:optimal`) | `LamUpCore` |
| [AttainedMinimax](RTS/Optimality/BoundAttained/AttainedMinimax.lean) | Algorithm 2 with normal errors is locally minimax (paper: `thm:optimal`) | `LamMain` |
| [AttainedAverages](RTS/Optimality/BoundAttained/AttainedAverages.lean) | Averages of the algorithm with normal errors at every friction (paper: `thm:optimal`) | `LamMainRate` |
| [AttainedQuestions](RTS/Optimality/BoundAttained/AttainedQuestions.lean) | The questions of the algorithm follow the target (paper: `thm:optimal`) | `LamMainUsed` |
| [AttainedConstantPositive](RTS/Optimality/BoundAttained/AttainedConstantPositive.lean) | The constant of the information bound is positive (paper: `thm:optimal`) | `LamMainVal` |
| [AttainedInstances](RTS/Optimality/BoundAttained/AttainedInstances.lean) | Instances of the final theorem (paper: `thm:optimal`) | `LamEx` |
| [AttainedInstancesData](RTS/Optimality/BoundAttained/AttainedInstancesData.lean) | Data for the instances of the final theorem (paper: `thm:optimal`) | `LamExData` |

## LargeData

Targets near a Gaussian, the warm-up, many data, long runs.

### GaussianRates: rates at every friction on and near Gaussian targets

| file | content | former name |
|---|---|---|
| [EveryFrictionForm](RTS/LargeData/GaussianRates/EveryFrictionForm.lean) | A quadratic form that contracts at every friction (paper: `prop:gauss-rate`) | `GsrForm` |
| [ContractingDistance](RTS/LargeData/GaussianRates/ContractingDistance.lean) | A squared distance that contracts in one step (paper: `prop:gauss-rate`) | `GsrWeight` |
| [GaussianCoupling](RTS/LargeData/GaussianRates/GaussianCoupling.lean) | Coupling and autocorrelations of the chain on a Gaussian target (paper: `prop:gauss-rate`) | `GsrCore` |
| [GaussianTwoCopies](RTS/LargeData/GaussianRates/GaussianTwoCopies.lean) | Two copies of the chain on a Gaussian target (paper: `prop:gauss-rate`) | `GsrPair` |
| [GaussianStationaryLaw](RTS/LargeData/GaussianRates/GaussianStationaryLaw.lean) | The stationary law on a Gaussian target (paper: `prop:gauss-rate`) | `GsrLaw` |
| [LaggedAutocorrelation](RTS/LargeData/GaussianRates/LaggedAutocorrelation.lean) | Autocorrelations from a bound after `k` steps (paper: `prop:gauss-rate`) | `GsrEss` |
| [AlgorithmRateHypotheses](RTS/LargeData/GaussianRates/AlgorithmRateHypotheses.lean) | The algorithm satisfies the hypotheses of the rate (paper: `prop:gauss-rate`, `alg:directional`) | `GsrStep` |
| [GaussianRate](RTS/LargeData/GaussianRates/GaussianRate.lean) | The kernels of the algorithm on Gaussian targets (paper: `prop:gauss-rate`) | `GsrMain` |
| [GaussianRateExample](RTS/LargeData/GaussianRates/GaussianRateExample.lean) | The step rule in an example for `prop:gauss-rate` | `GsrEx` |
| [StateBatchRefreshLaw](RTS/LargeData/GaussianRates/StateBatchRefreshLaw.lean) | The law of a state, a batch and a refresh vector (paper: `prop:near-gauss`) | `GsrStat` |
| [EnergyOneStep](RTS/LargeData/GaussianRates/EnergyOneStep.lean) | One step of the energy (paper: `prop:near-gauss`) | `GsrWork` |
| [EnergyMeanStep](RTS/LargeData/GaussianRates/EnergyMeanStep.lean) | The mean energy after one step (paper: `prop:near-gauss`) | `GsrMean` |
| [EnergySquaredCut](RTS/LargeData/GaussianRates/EnergySquaredCut.lean) | The square of the energy, cut at a level (paper: `prop:near-gauss`) | `GsrPhi` |
| [NearGaussianExistence](RTS/LargeData/GaussianRates/NearGaussianExistence.lean) | A stationary law exists (paper: `prop:near-gauss`) | `GsrDrift` |
| [NearGaussianAlgorithmLaw](RTS/LargeData/GaussianRates/NearGaussianAlgorithmLaw.lean) | The algorithm near a Gaussian target has a stationary law (paper: `prop:near-gauss`, `alg:directional`) | `GsrExist` |
| [VelocityFourthMoment](RTS/LargeData/GaussianRates/VelocityFourthMoment.lean) | The fourth moment of the velocity (paper: `prop:near-gauss`) | `GsrFour` |
| [VelocityBeforeRefresh](RTS/LargeData/GaussianRates/VelocityBeforeRefresh.lean) | The velocity before the refresh and the move of the midpoint (paper: `prop:near-gauss`) | `GsrVel` |
| [NearGaussianSizes](RTS/LargeData/GaussianRates/NearGaussianSizes.lean) | Sizes of the state in a stationary law (paper: `prop:near-gauss`) | `GsrSize` |
| [BatchCloseToMode](RTS/LargeData/GaussianRates/BatchCloseToMode.lean) | The batch of the algorithm is close to the batch at the mode (paper: `prop:near-gauss`, `alg:directional`) | `GsrBatch` |
| [DampingForcing](RTS/LargeData/GaussianRates/DampingForcing.lean) | The mean forcing of the damping (paper: `prop:near-gauss`) | `GsrCorr` |
| [MeanDampingLowerBound](RTS/LargeData/GaussianRates/MeanDampingLowerBound.lean) | An explicit lower bound of the mean damping (paper: `prop:near-gauss`, `alg:directional`) | `GsrMargin` |
| [EnergyLikeForm](RTS/LargeData/GaussianRates/EnergyLikeForm.lean) | A form that is comparable with the energy, and small changes of the recursion (paper: `prop:near-gauss`) | `GsrLoss` |
| [SecondMomentsClose](RTS/LargeData/GaussianRates/SecondMomentsClose.lean) | The second moments of a chain that is close to the reference chain (paper: `prop:near-gauss`) | `GsrClose` |
| [SecondMomentsNear](RTS/LargeData/GaussianRates/SecondMomentsNear.lean) | The second moments of a chain that is close to the reference chain (paper: `prop:near-gauss`) | `GsrDef` |
| [ForcingConstants](RTS/LargeData/GaussianRates/ForcingConstants.lean) | The constants, and the size of the forcing (paper: `prop:near-gauss`) | `GsrNear` |
| [CloseToReferenceChain](RTS/LargeData/GaussianRates/CloseToReferenceChain.lean) | Every stationary law is close to the one of the reference chain (paper: `prop:near-gauss`) | `GsrThm` |
| [NearGaussianCore](RTS/LargeData/GaussianRates/NearGaussianCore.lean) | The step rule near a Gaussian target (paper: `prop:near-gauss`, `alg:directional`) | `GsrAlg` |
| [NearGaussianExplicit](RTS/LargeData/GaussianRates/NearGaussianExplicit.lean) | The step rule near a Gaussian target, with every constant explicit (paper: `prop:near-gauss`, `alg:directional`) | `GsrRule` |
| [ConditionsNearMode](RTS/LargeData/GaussianRates/ConditionsNearMode.lean) | Scores that satisfy the conditions only near the mode (paper: `prop:near-gauss`, `alg:directional`) | `GsrLocal` |
| [ModeDistanceWeight](RTS/LargeData/GaussianRates/ModeDistanceWeight.lean) | A weight for the distance from the mode | `GsrLyap` |
| [WeightStepGrowth](RTS/LargeData/GaussianRates/WeightStepGrowth.lean) | The weight grows by a multiple of `h²` in one step | `GsrHop` |
| [WeightMeanStep](RTS/LargeData/GaussianRates/WeightMeanStep.lean) | The mean of the weight after one step | `GsrMove` |
| [ChainsCoincideOnSet](RTS/LargeData/GaussianRates/ChainsCoincideOnSet.lean) | Two chains that coincide on a set, compared through a weight | `GsrExit` |
| [ScoresAgreeNearMode](RTS/LargeData/GaussianRates/ScoresAgreeNearMode.lean) | Scores that agree with the changed ones near the mode | `GsrFree` |
| [TwoChainsExample](RTS/LargeData/GaussianRates/TwoChainsExample.lean) | An example for the comparison of two chains | `GsrFar` |
| [NearGaussianExample](RTS/LargeData/GaussianRates/NearGaussianExample.lean) | An example for `prop:near-gauss` | `GsrWit` |
| [NearGaussianConvexExample](RTS/LargeData/GaussianRates/NearGaussianConvexExample.lean) | Convex potentials, and an example for scores that satisfy the conditions only near the mode (paper: `prop:near-gauss`(ii) and (iii)) | `RvDNear` |
| [RateFromCutMean](RTS/LargeData/GaussianRates/RateFromCutMean.lean) | The rate on normal targets from the mean of the cut estimate (paper: `lem:s-rate` and `prop:f-memory` of the mini-batch paper) | namespace `RTS.RateFromCutMean` |

### NearMode: conditions that hold only near the mode

| file | content | former name |
|---|---|---|
| [ChainNearMode](RTS/LargeData/NearMode/ChainNearMode.lean) | The algorithm when the conditions hold only near the mode | namespace `RTS.NearMode` |
| [ChangedCurvature](RTS/LargeData/NearMode/ChangedCurvature.lean) | Changed scores that satisfy the conditions on the whole space | namespace `RTS.NearMode` |
| [ChangedErrors](RTS/LargeData/NearMode/ChangedErrors.lean) | Changed errors: the value at the closest point of a ball | namespace `RTS.NearMode` |
| [ChangedScores](RTS/LargeData/NearMode/ChangedScores.lean) | Changed scores: the construction and its first derivatives | namespace `RTS.NearMode` |
| [Cutoff](RTS/LargeData/NearMode/Cutoff.lean) | The cutoff for the changed scores | namespace `RTS.NearMode` |
| [QuarticExample](RTS/LargeData/NearMode/QuarticExample.lean) | An example for conditions that hold only near the mode | namespace `RTS.NearMode` |

### WarmUp: the step that the warm-up picks

| file | content | former name |
|---|---|---|
| [WarmUpCurvature](RTS/LargeData/WarmUp/WarmUpCurvature.lean) | The curvature from power iteration in the warm-up (paper: `thm:warm-up`, `lem:power`) | `WarmPower` |
| [WarmUpTails](RTS/LargeData/WarmUp/WarmUpTails.lean) | Averages of independent nonnegative variables (paper: `thm:warm-up`) | `WarmTail` |
| [WarmUpStep](RTS/LargeData/WarmUp/WarmUpStep.lean) | The step that the warm-up picks (paper: `thm:warm-up`, `alg:directional`) | `WarmRule` |
| [WarmUpRuleBounds](RTS/LargeData/WarmUp/WarmUpRuleBounds.lean) | The bounds of the step rule for any curvature and any thresholds (paper: `thm:warm-up`) | `WarmBounds` |
| [WarmUpTheorem](RTS/LargeData/WarmUp/WarmUpTheorem.lean) | The random numbers of the warm-up and the step that it picks (paper: `thm:warm-up`) | `WarmUp` |
| [WarmUpExample](RTS/LargeData/WarmUp/WarmUpExample.lean) | An example for `thm:warm-up` | `WarmEx` |
| [WarmUpSampleCost](RTS/LargeData/WarmUp/WarmUpSampleCost.lean) | The cost of an effective sample for two halves (paper: `thm:warm-up`(iii)) | `RevTCost` |
| [WarmUpOneDirection](RTS/LargeData/WarmUp/WarmUpOneDirection.lean) | The moments of the largest eigenvalue for errors along one direction (paper: `thm:warm-up`) | `RevTSpread` |
| [HeatAboveCap](RTS/LargeData/WarmUp/HeatAboveCap.lean) | The heat above the cap has the eigenvectors of the friction | namespace `RTS.SafeStep` |
| [SafeStepExample](RTS/LargeData/WarmUp/SafeStepExample.lean) | Two opposite errors: the largest eigenvalues of the estimates | namespace `RTS.SafeStep` |
| [WarmUpFailure](RTS/LargeData/WarmUp/WarmUpFailure.lean) | How often the automatic step is too long | namespace `RTS.SafeStep` |
| [AnyErrorBand](RTS/LargeData/WarmUp/AnyErrorBand.lean) | The step rule for errors with any law (paper: `thm:rule`, `thm:automatic`) | `AnyErrorBand`, namespace `RTS.AnyError` |
| [AnyErrorLaw](RTS/LargeData/WarmUp/AnyErrorLaw.lean) | The stationary law of the algorithm when the errors have any law (paper: `thm:rule`, `thm:automatic`) | `AnyErrorLaw`, namespace `RTS.AnyError` |

### ReferencePath: the algorithm stays close to a Gaussian reference chain

| file | content | former name |
|---|---|---|
| [LargeDataDefs](RTS/LargeData/ReferencePath/LargeDataDefs.lean) | Large data sets with a fixed batch size: definitions (paper: `thm:large-data`) | `BigDefs` |
| [TwoRunMeans](RTS/LargeData/ReferencePath/TwoRunMeans.lean) | Means along two runs, and the mean over one step (paper: `thm:large-data`) | `BigIter` |
| [CorrectedPosition](RTS/LargeData/ReferencePath/CorrectedPosition.lean) | The corrected position (paper: `thm:large-data`) | `BigCorr` |
| [FourthMomentStep](RTS/LargeData/ReferencePath/FourthMomentStep.lean) | Fourth moments in one step (paper: `thm:large-data`) | `BigMomStep` |
| [FourthMomentsRun](RTS/LargeData/ReferencePath/FourthMomentsRun.lean) | Fourth moments along a run (paper: `thm:large-data`) | `BigMom` |
| [PairOneStep](RTS/LargeData/ReferencePath/PairOneStep.lean) | The pair of chains: one step (paper: `thm:large-data`) | `BigPairStep` |
| [PairVelocity](RTS/LargeData/ReferencePath/PairVelocity.lean) | The pair of chains: averages and the velocity (paper: `thm:large-data`) | `BigPairVel` |
| [PairCorrectedPosition](RTS/LargeData/ReferencePath/PairCorrectedPosition.lean) | The pair of chains: the corrected position (paper: `thm:large-data`) | `BigPairPos` |
| [StaysCloseToReference](RTS/LargeData/ReferencePath/StaysCloseToReference.lean) | The chain stays close to its reference chain (paper: `thm:large-data`) | `BigPath` |
| [ChainsCloseAlongPath](RTS/LargeData/ReferencePath/ChainsCloseAlongPath.lean) | The two chains stay close along the whole path (paper: `thm:large-data`) | `BigAlgoCore` |
| [RunMaximum](RTS/LargeData/ReferencePath/RunMaximum.lean) | The largest value of a function along a run (paper: `thm:large-data`) | `BigAlgoMax` |
| [AlgorithmLargeData](RTS/LargeData/ReferencePath/AlgorithmLargeData.lean) | Algorithm 2 on a large data set stays close to the reference chain (paper: `thm:large-data`, part (i)) | `BigAlgo` |

### DataSets: assumptions on the data and on the loss

| file | content | former name |
|---|---|---|
| [DataNearMode](RTS/LargeData/DataSets/DataNearMode.lean) | A data set near the mode (paper: `thm:large-data`) | `BigDataBall` |
| [DataToComparison](RTS/LargeData/DataSets/DataToComparison.lean) | From the data set to the comparison of the chains (paper: `thm:large-data`) | `BigDataCmp` |
| [MeanDampingShare](RTS/LargeData/DataSets/MeanDampingShare.lean) | The mean damping removes a fixed share of the velocity (paper: `thm:large-data`, `alg:directional`) | `BigDataGap` |
| [ReferenceStepsNeeded](RTS/LargeData/DataSets/ReferenceStepsNeeded.lean) | The number of steps that the reference chain needs (paper: the text after `thm:large-data`) | `BigDataRate` |
| [CauchyLocationModel](RTS/LargeData/DataSets/CauchyLocationModel.lean) | A data set with a loss that is not convex (paper: `thm:large-data`) | `BigDataEx` |
| [CauchyLocationWarmUp](RTS/LargeData/DataSets/CauchyLocationWarmUp.lean) | The derivatives of the loss of the Cauchy location model (paper: `thm:large-data`) | `BigDataHessEx` |

### Window: the algorithm samples a law close to the posterior

| file | content | former name |
|---|---|---|
| [WindowDefs](RTS/LargeData/Window/WindowDefs.lean) | Large data sets: the conclusion about the stationary law (paper: `thm:large-data`) | `BigWinDefs`, namespace `RTS.BigWin` |
| [ReferenceApproachesLaw](RTS/LargeData/Window/ReferenceApproachesLaw.lean) | The reference chain approaches its stationary law (paper: `thm:large-data`) | `BigWinRef` |
| [ReferenceNoiseRate](RTS/LargeData/Window/ReferenceNoiseRate.lean) | The noise and the rate of the reference chain (paper: `thm:large-data`) | `BigWinNoise` |
| [ReferenceFullRank](RTS/LargeData/Window/ReferenceFullRank.lean) | The Gaussian chain when the noise has full rank (paper: `thm:large-data`, `prop:gauss-rate`) | `BigWinRate` |
| [JoinCouplings](RTS/LargeData/Window/JoinCouplings.lean) | Joining two couplings (paper: `thm:large-data`) | `BigWinGlue` |
| [AlgorithmToReferenceLaw](RTS/LargeData/Window/AlgorithmToReferenceLaw.lean) | The algorithm samples the stationary law of the reference chain (paper: `thm:large-data`) | `BigWinOf` |
| [StepRuleManyData](RTS/LargeData/Window/StepRuleManyData.lean) | The step rule for many data (paper: `thm:large-data`, `thm:step-rule`) | `BigWinSoft` |
| [PosteriorUnitsStart](RTS/LargeData/Window/PosteriorUnitsStart.lean) | The start of a run in the units of the posterior (paper: `thm:large-data`) | `BigWinStart` |
| [WindowTheorem](RTS/LargeData/Window/WindowTheorem.lean) | The algorithm samples a stationary law close to the posterior (paper: `thm:large-data`, part (ii)) | `BigWin` |
| [LargeDataWarmUp](RTS/LargeData/Window/LargeDataWarmUp.lean) | The warm-up for large data sets (paper: `thm:large-data`, part (iii), `thm:warm-up`) | `BigWarm` |
| [WarmUpNearMode](RTS/LargeData/Window/WarmUpNearMode.lean) | The warm-up at a point near the mode: the size of the estimates and the start (paper: `thm:large-data`) | `BigWarmData` |
| [MeasuredRuleExcess](RTS/LargeData/Window/MeasuredRuleExcess.lean) | The measured rule and a fixed bound of the mean excess (paper: `thm:large-data`, `thm:warm-up`) | `BigWarmRule` |
| [PickedStepManyData](RTS/LargeData/Window/PickedStepManyData.lean) | The picked step for many data (paper: `thm:large-data`, `thm:warm-up`) | `BigWarmStep` |
| [WarmUpAndWindow](RTS/LargeData/Window/WarmUpAndWindow.lean) | The warm-up and the window theorem (paper: `thm:large-data`, `thm:warm-up`) | `BigWarmOf` |
| [WarmUpWindowExample](RTS/LargeData/Window/WarmUpWindowExample.lean) | The window for a loss that is not convex (paper: `thm:large-data`) | `BigWarmEx` |
| [CloseDensitiesMeans](RTS/LargeData/Window/CloseDensitiesMeans.lean) | Means under two laws with close densities (paper: `thm:large-data`, the posterior) | `BigPostLaw` |
| [PotentialNearMinimum](RTS/LargeData/Window/PotentialNearMinimum.lean) | A potential near its minimum and its quadratic approximation (paper: `thm:large-data`, the posterior) | `BigPostPot` |
| [PosteriorNearNormal](RTS/LargeData/Window/PosteriorNearNormal.lean) | The posterior for large data sets is close to a normal law (paper: `thm:large-data`(iv)) | `BigPost` |
| [PosteriorLargeData](RTS/LargeData/Window/PosteriorLargeData.lean) | The posterior for large data sets (paper: `thm:large-data`, the posterior) | `BigPostGen` |
| [PosteriorCovariance](RTS/LargeData/Window/PosteriorCovariance.lean) | The covariance of the posterior for large data sets, in relative terms (paper: `thm:large-data`(iv)) | `BigPostCov`, namespace `RTS.BigPost` |
| [StationaryCovPosterior](RTS/LargeData/Window/StationaryCovPosterior.lean) | The stationary law and the covariance of the posterior (paper: `thm:large-data`(iv)) | `BigPostWin`, namespace `RTS.BigPost` |
| [PosteriorRelativeRate](RTS/LargeData/Window/PosteriorRelativeRate.lean) | The covariance matrix of the posterior for many data, with a rate | namespace `RTS.PosteriorRelativeRate` |

### Logistic: convex losses and logistic regression

| file | content | former name |
|---|---|---|
| [LogisticLargeData](RTS/LargeData/Logistic/LogisticLargeData.lean) | Logistic regression with many data (paper: `thm:large-data`, examples) | `BigLogit` |
| [GlmLargeData](RTS/LargeData/Logistic/GlmLargeData.lean) | Generalized linear models with many data (paper: `thm:large-data`, examples) | `BigLogitGlm` |
| [LogisticIndependentData](RTS/LargeData/Logistic/LogisticIndependentData.lean) | Logistic regression with independent data (paper: `thm:large-data`, examples) | `BigLogitIid` |
| [LogisticWarmUp](RTS/LargeData/Logistic/LogisticWarmUp.lean) | The Hessian for the warm-up in logistic regression (paper: `thm:large-data`(iii), `prop:ld-logistic`) | `BigLogitWarm`, namespace `RTS.BigLogit` |
| [LogisticExample](RTS/LargeData/Logistic/LogisticExample.lean) | An example of data sets for logistic regression (paper: `prop:ld-logistic`) | `BigLogitEx` |
| [LogisticRegularData](RTS/LargeData/Logistic/LogisticRegularData.lean) | Logistic regression satisfies the condition for many data | namespace `RTS.LogisticRegularData` |

### LongRuns: long runs with a safeguard

| file | content | former name |
|---|---|---|
| [LongRunTheorem](RTS/LargeData/LongRuns/LongRunTheorem.lean) | Long runs of the algorithm (paper: `prop:long-runs`) | `BigLong` |
| [LongRunsEveryNumber](RTS/LargeData/LongRuns/LongRunsEveryNumber.lean) | The algorithm with a safeguard, for every number of steps (paper: `prop:long-runs`) | `BigLongAll` |
| [LongRunDrift](RTS/LargeData/LongRuns/LongRunDrift.lean) | A drift inequality of every order (paper: `prop:long-runs`) | `BigLongDrift` |
| [SafeguardTheorem](RTS/LargeData/LongRuns/SafeguardTheorem.lean) | The theorem on the algorithm with a safeguard (paper: `prop:long-runs`) | `BigLongEver` |
| [LongRunsCauchy](RTS/LargeData/LongRuns/LongRunsCauchy.lean) | Long runs for a loss that is not convex (paper: `prop:long-runs`) | `BigLongEx` |
| [GuardedChain](RTS/LargeData/LongRuns/GuardedChain.lean) | A chain that is guarded against excursions (paper: `prop:long-runs`) | `BigLongGuard` |
| [LongRunEnergyStep](RTS/LargeData/LongRuns/LongRunEnergyStep.lean) | The energy of the corrected position after one step (paper: `prop:long-runs`) | `BigLongPoint` |
| [LongRunPosition](RTS/LargeData/LongRuns/LongRunPosition.lean) | One step of the corrected position near the mode (paper: `prop:long-runs`) | `BigLongPos` |
| [LongRunPowers](RTS/LargeData/LongRuns/LongRunPowers.lean) | Powers of sums, and moments of every order in one step (paper: `prop:long-runs`) | `BigLongPow` |
| [LongRunRestart](RTS/LargeData/LongRuns/LongRunRestart.lean) | The last part of a long run (paper: `prop:long-runs`) | `BigLongRestart` |
| [GuardedChainEveryNumber](RTS/LargeData/LongRuns/GuardedChainEveryNumber.lean) | The ball of the safeguard (paper: `prop:long-runs`) | `BigLongRun` |
| [SafeguardChain](RTS/LargeData/LongRuns/SafeguardChain.lean) | The chain with a safeguard (paper: `prop:long-runs`) | `BigLongSafe` |
| [SafeguardStationaryLaw](RTS/LargeData/LongRuns/SafeguardStationaryLaw.lean) | The stationary law of the chain with a safeguard (paper: `prop:long-runs`) | `BigLongStat` |
| [LongRunWarmUp](RTS/LargeData/LongRuns/LongRunWarmUp.lean) | The warm-up and long runs (paper: `prop:long-runs`) | `BigLongWarm` |
| [LongRunWarmUpCauchy](RTS/LargeData/LongRuns/LongRunWarmUpCauchy.lean) | The warm-up and long runs for a loss that is not convex (paper: `prop:long-runs`(iii)) | `BigLongWarmEx` |

### CostLargeData: the cost law for large data sets

| file | content | former name |
|---|---|---|
| [CostLargeDataFullRank](RTS/LargeData/CostLargeData/CostLargeDataFullRank.lean) | The cost law when the noise has full rank (paper: `cor:ld-cost`, `thm:cost-law`) | `BigCostBound` |
| [CostOverRuns](RTS/LargeData/CostLargeData/CostOverRuns.lean) | The cost of an average as a mean over runs (paper: `cor:ld-cost`) | `BigCostLaw` |
| [SumSecondMoment](RTS/LargeData/CostLargeData/SumSecondMoment.lean) | The second moment of a sum along a run (paper: `cor:ld-cost`) | `BigCostPath` |
| [CostFiniteAverages](RTS/LargeData/CostLargeData/CostFiniteAverages.lean) | The cost of the average of finitely many positions (paper: `cor:ld-cost`) | `BigCostRate` |
| [CostReferenceUniform](RTS/LargeData/CostLargeData/CostReferenceUniform.lean) | The cost law of the reference chain with constants that do not depend on the data set (paper: `cor:ld-cost`) | `BigCostRef` |
| [CostSizeLargeData](RTS/LargeData/CostLargeData/CostSizeLargeData.lean) | The size of the cost for large data sets (paper: `cor:ld-cost`) | `BigCostSize` |
| [SumFromCovariances](RTS/LargeData/CostLargeData/SumFromCovariances.lean) | The second moment of a sum from the covariances of its terms (paper: `cor:ld-cost`) | `BigCostSum` |
| [AverageCostDefinitions](RTS/LargeData/CostLargeData/AverageCostDefinitions.lean) | Averages along a run (paper: `cor:ld-cost`) | `BigCostAvg`, namespace `RTS.BigCost` |
| [AverageErrorAlgorithm](RTS/LargeData/CostLargeData/AverageErrorAlgorithm.lean) | The error of the average of the algorithm (paper: `cor:ld-cost`) | `BigCostErr`, namespace `RTS.BigCost` |
| [CostLargeDataTheorem](RTS/LargeData/CostLargeData/CostLargeDataTheorem.lean) | The cost of averages on large data sets (paper: `cor:ld-cost`) | `BigCost` |
| [CostPosteriorMean](RTS/LargeData/CostLargeData/CostPosteriorMean.lean) | The cost of averages in units of the posterior (paper: `cor:ld-cost`) | `BigCostPost` |
| [CostInPasses](RTS/LargeData/CostLargeData/CostInPasses.lean) | The cost of an effective sample in passes through the data (paper: `cor:ld-cost`) | `BigCostPass` |
| [CostWarmUpStep](RTS/LargeData/CostLargeData/CostWarmUpStep.lean) | The step of the warm-up for many data (paper: `cor:ld-cost`, `thm:warm-up`) | `BigCostWarm` |
| [CostWarmUpAllParts](RTS/LargeData/CostLargeData/CostWarmUpAllParts.lean) | All parts for the step of the warm-up (paper: `cor:ld-cost`) | `BigCostWarmAll` |
| [CostInPassesExamples](RTS/LargeData/CostLargeData/CostInPassesExamples.lean) | Logistic regression with the step of the warm-up (paper: `cor:ld-cost`) | `BigCostPassEx` |
| [AverageCostRate](RTS/LargeData/CostLargeData/AverageCostRate.lean) | The cost of an average with an error of `C / k`: general lemmas | `BigCostAny` |
| [CostLawRate](RTS/LargeData/CostLargeData/CostLawRate.lean) | The cost law with an error of `C / k` for every step (paper: `thm:cost-law`(i)) | `BigCostAnyLaw` |
| [ControlVariateCostRate](RTS/LargeData/CostLargeData/ControlVariateCostRate.lean) | The rate `C / k` of the cost with control variates (paper: `thm:control`(ii) and `prop:reference-points`) | `BigCostAnyRef` |
| [AnyErrorCost](RTS/LargeData/CostLargeData/AnyErrorCost.lean) | The cost of an average when the errors have any law (paper: `thm:cost`(i)) | `AnyErrorCost`, namespace `RTS.AnyError` |

### AllTimes: long runs on strongly log-concave targets

| file | content | former name |
|---|---|---|
| [LongLangevinDefinitions](RTS/LargeData/AllTimes/LongLangevinDefinitions.lean) | Long runs on strongly log-concave targets: the definitions (paper: `thm:long-langevin`) | `LngDefs` |
| [EquilibriumSmallTerms](RTS/LargeData/AllTimes/EquilibriumSmallTerms.lean) | Small terms under the invariant law (paper: `thm:long-langevin`) | `LngMom` |
| [ShrinkingWhileSmall](RTS/LargeData/AllTimes/ShrinkingWhileSmall.lean) | A function that shrinks as long as it is small (paper: `thm:long-langevin`) | `LngRec` |
| [LongLangevinLyapunov](RTS/LargeData/AllTimes/LongLangevinLyapunov.lean) | The coefficients of the Lyapunov function (paper: `thm:long-langevin`) | `LngForm` |
| [LongLangevinDrift](RTS/LargeData/AllTimes/LongLangevinDrift.lean) | The drift of the Lyapunov function (paper: `thm:long-langevin`) | `LngDrift` |
| [OneStepErrorInEquilibrium](RTS/LargeData/AllTimes/OneStepErrorInEquilibrium.lean) | The error of one step in equilibrium (paper: `thm:long-langevin`) | `LngMean` |
| [LangevinCopiesContract](RTS/LargeData/AllTimes/LangevinCopiesContract.lean) | Two copies of the reference chain come together (paper: `thm:long-langevin`) | `LngTwo` |
| [AllTimesFromOneStep](RTS/LargeData/AllTimes/AllTimesFromOneStep.lean) | From one step to all times (paper: `thm:long-langevin`) | `LngClose` |
| [LongLangevinTheorem](RTS/LargeData/AllTimes/LongLangevinTheorem.lean) | Long runs on strongly log-concave targets (paper: `thm:long-langevin`) | `LngMain` |
| [LyapunovPowersOneStep](RTS/LargeData/AllTimes/LyapunovPowersOneStep.lean) | Powers of the Lyapunov function in one step (paper: `thm:long-langevin`) | `LngPow` |
| [OneStepRandomParts](RTS/LargeData/AllTimes/OneStepRandomParts.lean) | The sizes of the random parts of one step (paper: `thm:long-langevin`) | `LngFluc` |
| [LongLangevinKick](RTS/LargeData/AllTimes/LongLangevinKick.lean) | The changes in one step of the ray tracer and of the reference chain (paper: `thm:long-langevin`) | `LngKick` |
| [LongLangevinOneStep](RTS/LargeData/AllTimes/LongLangevinOneStep.lean) | The Lyapunov function after one step (paper: `thm:long-langevin`) | `LngInc` |
| [ReferenceForgetsStart](RTS/LargeData/AllTimes/ReferenceForgetsStart.lean) | The reference chain forgets its start (paper: `thm:long-langevin`) | `LngFor` |
| [BiasFromAnyStart](RTS/LargeData/AllTimes/BiasFromAnyStart.lean) | The bias from any start (paper: `thm:long-langevin`) | `LngCor` |
| [LongLangevinAverages](RTS/LargeData/AllTimes/LongLangevinAverages.lean) | Averages along a run (paper: `thm:long-langevin`) | `LngAvg` |
| [DiscountedBrownianSums](RTS/LargeData/AllTimes/DiscountedBrownianSums.lean) | Discounted sums of the increments of a Brownian motion (paper: `thm:long-langevin`) | `LngDisc` |
| [StronglyLogConcaveTargets](RTS/LargeData/AllTimes/StronglyLogConcaveTargets.lean) | Which targets are strongly log-concave (paper: `thm:long-langevin`) | `LngEx` |
| [LangevinLongTimes](RTS/LargeData/AllTimes/LangevinLongTimes.lean) | The ray tracer follows the Langevin equation for a long time (paper: `thm:long-langevin`) | `LngLang` |
| [NormalVectorsOneStep](RTS/LargeData/AllTimes/NormalVectorsOneStep.lean) | The two normal vectors of one step (paper: `thm:long-langevin`) | `LngNoise` |
| [LangevinReferenceOnePath](RTS/LargeData/AllTimes/LangevinReferenceOnePath.lean) | The Langevin equation and the reference chain along one path, with the contraction (paper: `thm:long-langevin`) | `LngPath` |
| [ReferenceNearLangevinAllTimes](RTS/LargeData/AllTimes/ReferenceNearLangevinAllTimes.lean) | The reference chain stays close to the Langevin equation for all times (paper: `thm:long-langevin`) | `LngSde` |
| [OneStepUnits](RTS/LargeData/AllTimes/OneStepUnits.lean) | One step in units of `√D` (paper: `thm:long-langevin`) | `LngUnit` |
| [OneStepChanges](RTS/LargeData/AllTimes/OneStepChanges.lean) | One step has the changes that are needed (paper: `thm:long-langevin`) | `LngStp` |
| [OneStepNearReference](RTS/LargeData/AllTimes/OneStepNearReference.lean) | One step close to the reference chain (paper: `thm:long-langevin`) | `LngStep` |
| [StationaryRunSums](RTS/LargeData/AllTimes/StationaryRunSums.lean) | Sums along a stationary run (paper: `thm:long-langevin`) | `LngSum` |
| [LongRunsTheorem](RTS/LargeData/AllTimes/LongRunsTheorem.lean) | Long runs on strongly log-concave targets (paper: `thm:long-langevin`) | `LngTop` |
| [OneStepAllStarts](RTS/LargeData/AllTimes/OneStepAllStarts.lean) | One step of the ray tracer and of the comparison chain, for every start | namespace `RTS.OneStepAllStarts` |
| [PrintedCoefficients](RTS/LargeData/AllTimes/PrintedCoefficients.lean) | Strong noise with the printed coefficients of the Lyapunov function | namespace `RTS.PrintedCoefficients` |
| [LongLangevinHighFriction](RTS/LargeData/AllTimes/LongLangevinHighFriction.lean) | The drift of the Lyapunov function for a large friction (paper: `thm:long-langevin`) | `LngHigh` |
| [FrictionThreshold](RTS/LargeData/AllTimes/FrictionThreshold.lean) | The friction condition in numbers (paper: text after `thm:strong`, and `eq:s-friction`) | `FrictionThreshold` |
