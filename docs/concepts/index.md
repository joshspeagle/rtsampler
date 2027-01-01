# Concepts Overview

Stochastic gradient MCMC faces one recurring physical problem: zero-mean mini-batch gradient errors inject net kinetic energy at every step and inflate posterior variances. The two companion papers in `rtsampler` solve this problem in sequence. Paper 1 studies what happens when velocity speed stays fixed on the sphere $|v| = \sqrt{D}$. Paper 2 releases that global speed constraint into unconstrained Gaussian velocities $v \sim \mathcal{N}(0, I_D)$ so friction can act independently along every noisy direction.

## Starting Puzzle: Why Fixed Speed Resists Isotropic Noise

Before introducing the geometry, read the two axes of the figure below. Both axes are logarithmic: the horizontal axis shows the step size $h$, and the vertical axis shows the maximum isotropic Gaussian gradient noise standard deviation $\sigma_{\mathrm{c}}$ that each unadjusted sampler tolerates before the median of $\log \pi$ drops by one ($1.4\%$ of its posterior standard deviation). Steeply falling lines mean smaller steps tolerate much more noise.

<figure class="rts-figure">
  <img src="../assets/figures/paper1/puzzle.png" alt="Log-log plot of tolerated isotropic gradient noise versus step size comparing the constant-speed ray tracer and unadjusted HMC on a 10,000-dimensional standard Gaussian target.">
  <figcaption>Maximum isotropic Gaussian gradient noise tolerated without Metropolis adjustment on a 10,000-dimensional standard Gaussian target, reproduced with the unmodified code of Behroozi (2026). Tolerated noise scales as $1/h$ for the constant-speed ray tracer (blue circles) and as $1/\sqrt{h}$ for unadjusted HMC (orange squares), matching parameter-free theoretical predictions (black dashed lines). At $h = 0.0075$, fixed speed tolerates 32.6(3) times more noise than HMC, dropping to 8.15(3) times at $h = 0.12$.</figcaption>
</figure>

The gap arises because unconstrained momentum absorbs random kicks radially and heats up across every step until the next refresh. Constraining $|v| = \sqrt{D}$ blocks radial growth, converting orthogonal gradient errors into angular rotation and automatic scalar drag at rate $\gamma_n = \sigma^2 h / 2$.

## Six Mirror Pairs Linking Paper 1 and Paper 2

Because $|v| = \sqrt{D}$ regulates only the total squared speed, it behaves like a single scalar thermostat. Real Bayesian posteriors generate strongly anisotropic gradient noise, and when parameter dimension $D$ exceeds observation count $N$, at least $D - N + 1$ directions receive zero mini-batch noise. Paper 2 begins at that exact boundary and replaces scalar sphere projection with matrix-free directional friction built from two disjoint mini-batch halves.

Six structural mirror correspondences (**M1** through **M6**) connect every core result across both manuscripts and their Lean 4 proof archives:

| Pair | Paper 1 (Constant-Speed Ray Tracer) | Paper 2 (Directional Thermostat) | Shared Physical or Statistical Principle |
|---|---|---|---|
| **M1** | **Geometric fluctuation-dissipation:** sphere projection converts orthogonal noise into scalar drag $\gamma_n = \sigma^2 h / 2$. | **Engineered fluctuation-dissipation:** matched directional friction turns Gaussian batch noise into an exact partial velocity refresh. | Both turn gradient errors into an Ornstein-Uhlenbeck velocity refresh, automatically via scalar projection in Paper 1 and direction by direction in Paper 2. |
| **M2** | **Strong-noise Langevin limit:** constant-speed dynamics under $\rho = \pi \otimes \mathrm{Unif}(\sqrt{D}\,\mathbb{S}^{D-1})$ converge to kinetic Langevin dynamics as $D \to \infty$ and $h \to 0$. | **Free-velocity equilibrium:** dynamics evolve directly under $\rho = \pi \otimes \mathcal{N}(0, I_D)$ with unconstrained velocity $v$. | Equivalence of ensembles connects the sphere to unconstrained momentum, motivating Paper 2's direct free-velocity setting. |
| **M3** | **Anisotropic directional temperatures:** each axis equilibrates at $T_i = (\gamma_r + \gamma_n C_i)/(\gamma_r + \gamma_n)$. | **Scalar-friction distortion:** symplectic-Euler SGHMC with a fixed friction converges to $S = (1 - \theta)I_D + \theta \Sigma / \bar{\sigma}^2$. | One scalar friction can hold the global average temperature at one while hiding severe directional variance distortion. |
| **M4** | **Subspace collapse:** when $D > N$, $\gamma_r = 0$, and the noise is strong, noiseless directions in $\mathcal{S}^\perp$ lose all velocity and freeze. | **Dimension-free covariance band:** automatic split-batch damping keeps every axis inside a certified variance band around $H^{-1}$. | Collapse gives way to containment once friction matches the noise covariance matrix instead of its trace. |
| **M5** | **Weak-noise tempering:** cosine contraction minus hyperbolic turn saturation leaves residual tempering $\eta = c_D \gamma_n h / 6$. | **Two-half cancellation:** splitting each batch cancels leading-order Jensen fluctuation heat to recover $O(h^2)$ weak error. | Paper 1 isolates the $O(\gamma_n h)$ finite-step residual; Paper 2 removes first-order heating and single-batch variance blow-up. |
| **M6** | **Isotropic minimax Fisher floor:** mean estimation requires at least $\sigma_1^2$ observation gradients per effective sample. | **Anisotropic directional floor:** well-specified posteriors match a directional van Trees bound $c(w)$ with decoupled estimator design. | Sequential Cramér-Rao (van Trees) Fisher-information additivity sets the sampling ceiling in both papers. |

## Reading Paths

<div class="rts-grid">
  <div class="rts-card rts-card-accent-ray">
    <h3><a href="ray-tracing-physics/">Constant-Speed Ray Tracing Physics</a></h3>
    <p>Covers spherical Liouville focusing, eikonal optics, the hyperbolic turn, weak-noise tempering, strong-noise Langevin mixing, optimal partial refresh, directional temperatures, and subspace collapse.</p>
    <p><a href="../proofs/paper1/">Paper 1 Lean Wrappers</a></p>
  </div>
  <div class="rts-card rts-card-accent-thermo">
    <h3><a href="directional-thermostat/">Directional Thermostat &amp; Split Batches</a></h3>
    <p>Covers scalar-friction failure, the noise-aligned thermometer, two-half fluctuation cancellation, pre-kick skewness protection, matrix-free Gram solves, automatic step calibration, and empirical benchmarks.</p>
    <p><a href="../proofs/paper2/">Paper 2 Lean Wrappers</a></p>
  </div>
</div>

For practical selection across `raytrace.sample`, `directional.sample`, and Metropolis-adjusted samplers, see [Choosing a Sampler](../guide/choosing-a-sampler.md). For complete symbol conventions shared by both papers, see [Shared Notation](../reference/notation.md).
