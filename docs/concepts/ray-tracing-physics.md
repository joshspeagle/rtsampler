# Constant-Speed Ray Tracing Physics

In Hamiltonian Monte Carlo (HMC), momentum varies freely to conserve total energy. Steep posterior tails or noisy mini-batch kicks can push velocity norms arbitrarily high unless step sizes shrink or Metropolis checks intervene. The constant-speed ray tracer of Behroozi (2026) enforces a fixed speed $|v| = \sqrt{D}$ across the phase space $\mathcal{M} = \mathbb{R}^D \times (\sqrt{D}\,\mathbb{S}^{D-1})$, where each velocity component stays near unit scale.

For full theorem hypotheses and Lean 4 proofs, follow the wrapper links next to each result or browse the [Paper 1 wrapper index](../proofs/paper1/index.md). Shared symbols match [Shared Notation](../reference/notation.md).

## Geometry of a Single Constant-Speed Step

To keep $|v| = \sqrt{D}$ fixed during continuous motion, acceleration acts strictly orthogonal to $v$. Projecting the score $s(x) = -\nabla L(x)$ (for negative log posterior $L$) onto the tangent hyperplane perpendicular to $v$ gives the isokinetic equations of motion:

$$\dot{x} = v, \qquad \dot{v} = c_D \Bigl(I_D - \frac{vv^\top}{D}\Bigr) s(x), \qquad c_D = \frac{D}{D - 1}.$$

Two complementary geometric views explain why the prefactor $c_D = D/(D-1)$ preserves the product stationary distribution $\pi \otimes \mathrm{Unif}(\sqrt{D}\,\mathbb{S}^{D-1})$:

- **Spherical Liouville focusing:** Because speed cannot slow in the tails, the flow compresses velocity directions toward high-density regions on the sphere. The spherical divergence equals $-\frac{D-1}{D}(v \cdot s)$, so multiplying by $c_D$ cancels the spatial density term $\pi(v \cdot s)$ pointwise.
- **Eikonal geometric optics:** Parameterizing by arc length $\mathrm{d}\tau = \sqrt{D}\,\mathrm{d}t$ with unit direction $\hat{v} = v/\sqrt{D}$ and refractive index $n(x) = \pi(x)^{1/(D-1)}$ yields $\frac{\mathrm{d}}{\mathrm{d}\tau}(n(x)\hat{v}) = \nabla n(x)$. Trajectories refract like light rays bending into denser regions of $\pi$.

The discrete drift-kick-drift step evaluates one exact or noisy score $g = \hat{s}(y)$ at the midpoint $y = x + \frac{h}{2}v$. Under constant $g$, integrating the velocity equation over step size $h$ yields the closed-form hyperbolic turn $\mathcal{K}_h(v; g)$, with unit vector $u = v/\sqrt{D}$, score direction $e = g/|g|$, and dimensionless turn strength $\delta = \sqrt{D}\,h\,|g|/(D-1)$:

$$\mathcal{K}_h(v; g) = \sqrt{D}\,\frac{u + \bigl[\sinh\delta + (\cosh\delta - 1)(u \cdot e)\bigr]e}{z_h}, \qquad z_h = \cosh\delta + (u \cdot e)\sinh\delta.$$

The scalar normalizer $z_h > 0$ keeps $|v'| = \sqrt{D}$ exact and gives the exact phase-space volume Jacobian $z_h^{-(D-1)}$ for every $h > 0$. Even if $|g|$ grows arbitrarily large, the velocity rotates smoothly toward $\sqrt{D}\,e$ without diverging.

To read the schematic below, compare the arrow lengths in panel (a) against the black circle of radius $\sqrt{D}$, and compare the outer gray ticks against the inner blue ticks around the circle in panel (b).

<figure class="rts-figure">
  <img src="../../assets/figures/paper1/ray_geometry.png" alt="Two-panel schematic comparing an HMC velocity kick against the constant-speed hyperbolic turn and showing angular compression on the velocity sphere.">
  <figcaption>Geometric mechanics of one constant-speed turn. Panel (a) contrasts an HMC push $v + hg$ (orange arrow, leaving the circle $|v| = \sqrt{D}$) with the ray-tracer turn $v' = \mathcal{K}_h(v; g)$ (blue arrow), which removes the radial component via $I_D - vv^\top/D$ and rotates $v$ along the sphere with turn strength $\delta$ (the rotation angle is at most $\delta$). Panel (b) maps 24 uniform pre-kick directions (outer gray ticks) onto post-kick directions (inner blue ticks) for $D = 3$, showing angular bunching toward $e = g/|g|$ and the exact phase-space volume factor $z_h^{-(D-1)}$ (shaded blue band).</figcaption>
</figure>

The discrete step is time-reversible under momentum flip and satisfies the exact Jacobian formula for any measurable score map $\hat{s}$ ([Prop. 1: One Step](../proofs/paper1/step.md), [Alg. 1: Algorithm](../proofs/paper1/algorithm.md)).

## Implicit Noise Friction from Sphere Projection

Consider isotropic, state-independent gradient errors $\hat{s}(y) = s(y) + \sigma \zeta$ with zero mean and $\mathrm{Cov}(\zeta) = I_D$. For a free particle ($s \equiv 0$), an unconstrained HMC kick $h\sigma\zeta$ adds expected squared length $Dh^2\sigma^2$, so mean kinetic energy per coordinate grows linearly as $1 + 2\gamma_n t$ with integration time $t = nh$.

On the sphere $|v| = \sqrt{D}$, radial growth disappears. The tangential component of $h\sigma\zeta$ has squared length approximately $Dh^2\sigma^2$ in high dimensions, and restoring $|v'| = \sqrt{D}$ multiplies the old velocity direction by the cosine factor $(1 + h^2\sigma^2)^{-1/2} \approx 1 - h^2\sigma^2/2$ per step. Over $1/h$ steps (one unit of integration time), velocity memory decays exponentially at the implicit **noise friction** rate:

$$\gamma_n = \frac{\sigma^2 h}{2}.$$

The same quantity $\gamma_n$ measures the unconstrained heating rate and the constant-speed angular drag rate at zero lag. Because every noisy kick supplies its own restoring contraction inside the same step, sphere projection enforces a geometric fluctuation-dissipation relation without estimating $\sigma$.

To read the three panels below, panel (a) overlays 2D velocity tips after 1, 10, and 100 kicks against dashed radius rings (1, 1.5, 2), panel (b) tracks normalized kinetic energy $|v|^2/D$ against dimensionless noise time $\gamma_n t$, and panel (c) plots directional memory $\cos\angle(v_0, v_t)$ on a logarithmic vertical scale.

<figure class="rts-figure">
  <img src="../../assets/figures/paper1/mechanism.png" alt="Three-panel free-particle simulation comparing HMC and constant-speed velocity tips, kinetic energy growth, and directional decorrelation under isotropic Gaussian kicks.">
  <figcaption>Free-particle response ($s \equiv 0$, $D = 400$) to isotropic Gaussian gradient kicks. Panel (a) shows HMC velocity tips (orange squares) drifting outward across radius rings while ray-tracer tips (blue circles) remain on the unit sphere. Panel (b) tracks normalized kinetic energy $|v|^2/D$ against noise time $\gamma_n t$: HMC climbs linearly along $1 + 2\gamma_n t$ (reaching 6.99 at $\gamma_n t = 3$), whereas the ray tracer remains fixed at 1. Panel (c) shows directional memory decaying algebraically as $(1 + 2\gamma_n t)^{-1/2}$ for HMC (0.378 at $\gamma_n t = 3$) and exponentially as $e^{-\gamma_n t}$ for the ray tracer (0.050 at $\gamma_n t = 3$), matching all closed-form black dashed laws.</figcaption>
</figure>

### Interactive Comparison: Noise Resilience vs. Variable-Norm Samplers

The interactive chart below evaluates exact closed-form Gaussian stationary variances (matching `rtsampler.laws`). On load, the controls start at $\sigma = 2.50$ and $h = 0.20$. In the left panel, the horizontal axis varies gradient noise $\sigma$, the vertical axis shows stationary variance (clipped at 4.0, with the dashed green target at 1), and the amber cursor marks the active $\sigma$. In the right panel, the schematic shows how an orthogonal noise kick rotates $u$ on the sphere $|v| = \sqrt{D}$ and produces horizontal drag proportional to $\gamma_n$.

- **`Exact (σ = 0)`** sets $\sigma = 0$ and $h = 0.20$, where implicit friction vanishes ($\gamma_n = 0$) and both the ray tracer and unadjusted HMC sit near 1 with small $O(h^2)$ step bias.
- **`Moderate Noise (σ = 1.5)`** sets $\sigma = 1.5$ and $h = 0.20$, showing HMC rising steeply while sphere projection holds the ray tracer near the target line.
- **`Strong Noise (σ = 4)`** sets $\sigma = 4.0$ and $h = 0.20$, raising HMC to about 3.6 while the ray tracer stays controlled near 1.

Use the sliders **`Gradient noise σ`** and **`Step size h`** to inspect how each curve responds to noise level and discretization step.

<div class="rts-widget" data-widget="ray-noise"><noscript>Interactive chart requires JavaScript; see the static figures below.</noscript></div>

## Weak-Noise Tempering

When $\gamma_n \ll 1$, a small finite-step discrepancy remains between the first half-drift and the hyperbolic turn. In the one-step log-density balance along $v \cdot s(x)$, exact scores cancel as $-\frac{h}{2} + h - \frac{h}{2} = 0$. Isotropic noise shrinks the initial negative half-drift by cosine contraction ($1 - \sigma^2 h^2 / 2$, restoring $+\frac{1}{4}\sigma^2 h^3$) and shrinks turn focusing by hyperbolic saturation ($1 - \sigma^2 h^2 / 3$, removing $-\frac{1}{3}\sigma^2 h^3$). Their net residual is $-\sigma^2 h^3 / 12$ times $v \cdot s(x)$, or with the finite-dimension factor $c_D = D/(D-1)$:

$$\eta = c_D\,\frac{\sigma^2 h^2}{12} = c_D\,\frac{\gamma_n h}{6}.$$

Because this residual is proportional to the step change in negative log posterior $\Delta L \approx -h(v \cdot s)$, weak noise shifts the stationary distribution from $\pi$ toward the tempered density $\pi^{1 - \eta}$. For every measurable function $f$ of at most exponential growth on a regular target with full refreshment, the stationary expectation shifts by $h^2\,\mathbb{E}_\pi[a f] + \eta\,\mathrm{Cov}_\pi(f, L) + o(h^2)$. One continuous function $a$ describes the discretization bias of the noiseless chain for all $f$, and it does not depend on the noise ([Thm. 2: Weak Noise](../proofs/paper1/weak-noise.md)).

By contrast, on $\mathcal{N}(0, I_D)$ unadjusted HMC (refreshed every quarter turn) inflates coordinate variance to leading order by $\frac{\pi}{4}\sigma^2 h$, and uncalibrated SGHMC adds $\frac{\sigma^2 h}{2\gamma}$, both proportional to $\gamma_n$ without the extra factor of $h$ ([Prop. 3: Other Samplers](../proofs/paper1/other-samplers.md)). Unadjusted Langevin (SGLD) shares the $O(\sigma^2 h^2)$ order with a three-times-larger constant $\sigma^2 h^2 / 4$, at diffusive mixing cost.

To read the two panels below, panel (a) plots simulated shifts against theoretical predictions $\eta\,\mathrm{Cov}_\pi(f, L)$ along the dashed equality line (with an inset zooming to $[-1.15, 1.15]\%$), and panel (b) uses log-log axes to compare excess variance scaling slopes ($1:1$ for $O(h)$ versus $1:2$ for $O(h^2)$) across four step sizes.

<figure class="rts-figure">
  <img src="../../assets/figures/paper1/weak_noise.png" alt="Two-panel plot verifying weak-noise tempering predictions across 20 expectations on four targets and comparing excess variance scaling slopes across four samplers.">
  <figcaption>Stationary bias under weak isotropic Gaussian noise. Panel (a) compares measured noisy-minus-noiseless shifts (normalized by posterior standard deviation, $\pm 1$ SE) against $\eta\,\mathrm{Cov}_\pi(f, L)$ for five observables across four targets ($\sigma^2 = 12$, $h = 0.1$), agreeing within 2.8 standard errors across all 20 expectations. Panel (b) plots excess variance on $\mathcal{N}(0, I_{1000})$ against step size $h$: HMC (orange squares) and uncalibrated SGHMC at $\gamma = 1$ (orange diamonds) follow slope 1 ($O(h)$), whereas Langevin (gray triangles) and the ray tracer (blue circles) follow slope 2 ($O(h^2)$), with the ray tracer roughly three times smaller than Langevin.</figcaption>
</figure>

## Strong-Noise Kinetic Langevin Limit and Minimax Cost

When $\gamma_n = O(1)$ while $D \to \infty$ and $h \to 0$, ensemble equivalence (the uniform distribution on the sphere $|v| = \sqrt{D}$ matching independent $\mathcal{N}(0, 1)$ coordinates in finite marginals) turns isotropic gradient noise into an implicit underdamped kinetic Langevin heat bath with total friction $\gamma = \gamma_r + \gamma_n$ ([Thm. 4: Strong Noise](../proofs/paper1/strong-noise.md)). On a standard Gaussian target, linear means and squared coordinates exhibit exact limiting integrated autocorrelation times in integration time $t = nh$ ([Prop. 5: Times](../proofs/paper1/times.md)):

$$\tau(x_1) = 2\gamma, \qquad \tau(x_1^2) = \gamma + \frac{1}{\gamma}, \qquad \tau(|x|^2) = \gamma.$$

To read both panels below, note the log-log axes plotting integrated autocorrelation time $\tau$ against noise friction $\gamma_n$ with zero explicit refreshment ($\gamma_r = 0$). Smaller $\tau$ means faster mixing per unit integration time; the vertical gray line in panel (a) marks $\gamma_n = 1$, and the insets display marginal densities of $x_1$.

<figure class="rts-figure">
  <img src="../../assets/figures/paper1/strong_noise.png" alt="Log-log plots of integrated autocorrelation times versus noise friction for a standard Gaussian target and a bimodal mixture target without explicit velocity refreshment.">
  <figcaption>Integrated autocorrelation times $\tau$ (in integration time units $nh$) of the unrefreshed ray tracer ($\gamma_r = 0$, $D = 400$, 16 chains) against noise friction $\gamma_n = \sigma^2 h / 2$. Panel (a) tracks $x_1$ (filled circles), $x_1^2$ (open squares), and $|x|^2$ (open triangles) on $\mathcal{N}(0, I_D)$ alongside exact Langevin limits (black dashed), minimizing $\max\{\tau(x_1), \tau(x_1^2)\} = 2$ at $\gamma_n = 1$. Panel (b) evaluates a 400-dimensional product of bimodal mixtures $\frac{1}{2}\mathcal{N}(-2, 1) + \frac{1}{2}\mathcal{N}(2, 1)$, matching numerical spectral Langevin solutions (black dashed) within 1.8%.</figcaption>
</figure>

For mini-batches of $B$ observations with single-observation score variance $\sigma_1^2$, one unit of integration time costs $B/h = \sigma_1^2 / (2\gamma_n)$ observation gradients. Multiplying by $\tau(x_1)$ and $\tau(x_1^2)$ cancels $B$ and $h$ identically when $\gamma_n \ge 1$, giving cost $\sigma_1^2$ per effective sample (one data pass on well-specified unit-scale posteriors).

When $\gamma_n < 1$, partial refreshment restores optimal damping at zero extra gradient cost ([Prop. 6: Refreshes](../proofs/paper1/refreshes.md)):

- **High noise ($\gamma_n \ge 1$):** Set $\gamma_r = 0$. The unrefreshed chain attains cost $\sigma_1^2$, and any positive refresh friction increases cost.
- **Low noise ($\gamma_n < 1$):** Set $\gamma_r = 1 - \gamma_n$ (so total friction satisfies $\gamma_r + \gamma_n = 1$). This choice uniquely minimizes the worst-case gradient cost across $x_1$ and $x_1^2$ at $\sigma_1^2 / \gamma_n$.

At $\gamma_n = 1$ with $\sigma_1^2 = N$, weak-noise tempering equals $B/(3N)$, so every mini-batch up to $B = 3\epsilon N$ (about $3\%$ of the dataset for $1\%$ variance bias) stays on the minimum-cost plateau. A sequential Cramér-Rao (van Trees) lower bound proves that no adaptive noisy-score estimator can beat $\sigma_1^2$ observations per effective sample for posterior mean estimation ([Thm. 7: Floor](../proofs/paper1/floor.md)).

## Anisotropic Noise, Directional Temperatures, and Subspace Collapse

Because $|v| = \sqrt{D}$ reacts only to the trace of the squared kick norm, anisotropic gradient errors break ensemble equivalence. Suppose coordinate $i$ has Gaussian gradient error variance $\sigma^2 C_i$, where the directional noise shares $C_i \ge 0$ average to one. Every coordinate experiences the same scalar drag $\gamma_r + \gamma_n$ while absorbing different forcing $\gamma_r + \gamma_n C_i$, equilibrating at an unequal directional temperature ([Prop. 8: Temperatures](../proofs/paper1/temperatures.md)):

$$T_i = \frac{\gamma_r + \gamma_n C_i}{\gamma_r + \gamma_n}.$$

For a general noise covariance $\sigma^2 C$ with $\operatorname{tr}(C) = D$, the same formula holds along any unit vector $w$ with noise share $w \cdot Cw$ in place of $C_i$. In high dimensions, at a finite step and without refreshment, the variance of $w \cdot x$ is its noise share times the common factor $1 + \gamma_n h/6 + O(h^2)$.

The global average temperature $\frac{1}{D}\sum_{i=1}^D T_i = 1$ stays exact regardless of how strongly hot directions overheat or quiet directions cool.

To read the two panels below, panel (a) plots sampled temperature $T$ against noise share $C$ relative to the light-gray horizontal baseline $T = 1$, while panel (b) tracks coordinate position over integration time $t = nh$ against the shaded $\pm 1$ standard deviation band.

<figure class="rts-figure">
  <img src="../../assets/figures/paper1/directions.png" alt="Two-panel plot showing unequal directional temperatures versus noise share and a coordinate trace where noiseless directions freeze at zero while noisy directions fluctuate excessively.">
  <figcaption>Anisotropic Gaussian noise on $\mathcal{N}(0, I_{2000})$ ($\gamma_n = 1$, $h = 0.02$). Panel (a) shows directional temperature $T$ against noise share $C$: without refreshment (filled blue circles), temperatures follow $T = C$ from 0 to 4.99(2) while the average stays at 1.0034(6), and equal partial refreshment ($\gamma_r = \gamma_n$, open circles) only reduces the range to 0.4981(6) through 3.018(13). Panel (b) contrasts a noisy coordinate (blue) exceeding the $\pm 1$ SD band against a noiseless coordinate (orange) that freezes at zero.</figcaption>
</figure>

When $D > N$, the $N$ per-observation gradients span a proper noisy subspace $\mathcal{S} \subset \mathbb{R}^D$ of dimension $k < D$, leaving the orthogonal complement $\mathcal{S}^\perp$ strictly noiseless. Without refreshment ($\gamma_r = 0$), every kick adds velocity strictly inside $\mathcal{S}$, and restoring $|v| = \sqrt{D}$ shrinks $v_\perp$ proportionally at every step. With at least four noisy directions, a bounded score inside $\mathcal{S}$, and strong enough noise, the velocity share $|v_\perp|^2 / |v|^2$ goes to zero in the small-step limit, confining motion to $\mathcal{S}$, freezing $x_\perp$ at a stationary point, and overheating the $k$ active axes to temperature $(D - 1)/(k - 1)$ ([Thm. 9: Collapse](../proofs/paper1/collapse.md)).

To read the figure below, panel (a) traces one kick-and-renormalize cycle with horizontal share bars reporting $|v_\perp|^2/|v|^2$, and panel (b) plots that velocity share on a logarithmic vertical axis against integration time $t = nh$ across 32 replicate chains.

<figure class="rts-figure">
  <img src="../../assets/figures/paper1/collapse_mechanism.png" alt="Schematic of velocity collapse into a noisy subspace alongside 32 simulated chains showing exponential decay of noiseless velocity share without refreshment versus a steady plateau with partial refreshment.">
  <figcaption>Mechanism and dynamics of rank-deficient subspace collapse. Panel (a) illustrates how a kick $\Delta v \in \mathcal{S}$ pushes $|v|$ above $\sqrt{D}$, so renormalization shrinks $v_\perp$ (share falling from 0.50 to 0.36 to 0.00) and locks $x_\perp$. Panel (b) tracks $|v_\perp|^2/|v|^2$ on $\mathcal{N}(0, I_{10})$ with $k = 5$ noisy directions ($\gamma_n = 1$, $h = 0.02$): unrefreshed chains (thin gray curves, bold median) fall through the median freeze time $t = 14$ (dotted vertical line), whereas partial refreshment ($\gamma_r = 0.5$, blue points) sustains a nonzero plateau.</figcaption>
</figure>

Any positive refresh $\gamma_r > 0$ prevents total collapse, yet unequal directional temperatures remain unless friction matches the noise covariance direction by direction.

## Where Constant Speed Retains Unique Strengths

Scalar speed control survives **spatially varying isotropic noise** $\sigma(x)\zeta$ in the small-step limit without requiring an Itô-Stratonovich divergence correction $\nabla \cdot D(x)$, because each step balances forcing and angular drag locally at $\sigma(x)$. For errors with a general position-dependent covariance, the limit process preserves the target if and only if the noise is isotropic at every position ([Prop. 10: Noise by Position](../proofs/paper1/noise-by-position.md)). Under the same spatially varying profile, average-calibrated SGHMC develops an $O(\beta)$ skewness shift even as $h \to 0$.

Under **exact gradients** with Metropolis adjustment after an unadjusted warm-up, spherical concentration yields $D^{1/4}$ scaling for dependent targets, and the adjusted chain satisfies detailed balance up to a velocity reversal ([Thm. 11: Exact-Gradient Test](../proofs/paper1/test.md)). Under plain **mini-batches**, Gaussian Metropolis acceptance faces a $D$-pass barrier, making unadjusted sampling structurally necessary under subsampling ([Prop. 12: Mini-Batch Test](../proofs/paper1/batch-test.md)).

To handle anisotropic, rotating, or rank-deficient ($D > N$) noise without dense $D \times D$ matrices, continue to [Directional Thermostat & Split Batches](directional-thermostat.md).
