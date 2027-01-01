# Directional Thermostat & Split Batches

Mini-batch noise in Bayesian regressions, hierarchical models, and neural networks is rarely isotropic. Global parameters informed by all $N$ observations absorb large stochastic kicks at every step, whereas sparse group effects or prior-dominated weights receive almost none. Whenever parameter dimension $D$ exceeds observation count $N$, at least $D - N + 1$ directions receive zero noise.

Releasing the constant-speed sphere $|v| = \sqrt{D}$ into unconstrained Gaussian velocity space ($v \sim \mathcal{N}(0, I_D)$) lets friction operate as a local matrix matched to the mini-batch noise covariance. Splitting each mini-batch into two disjoint halves constructs that operator before each kick, cancels leading-order fluctuation heating, supplies a free directional temperature diagnostic, and scales linearly in $D$.

For full formal statements and Lean 4 proofs, follow the wrapper links throughout or visit the [Paper 2 wrapper index](../proofs/paper2/index.md). Shared symbols match [Shared Notation](../reference/notation.md).

## Why Any Scalar Friction Fails Silently

Consider $N$ observations contributing negative log posterior $L(x) = \sum_{i=1}^N L_i(x)$. Drawing a mini-batch of $B$ independent observations gives single-observation score estimates $g_j(x) = -N\nabla L_{i_j}(x)$ and their unbiased batch mean $\bar{g}(x) = \frac{1}{B}\sum_{j=1}^B g_j(x)$, with error covariance $\Sigma(x) = \Sigma_1(x)/B$. In kinetic Langevin dynamics with leapfrog step size $h$ and explicit Ornstein-Uhlenbeck (OU) refresh friction $\gamma_r > 0$, one noisy kick adds variance

$$z_u(y) = u^\top Z(y)\,u, \qquad Z(y) = \frac{h^2}{B}\,\Sigma_1(y)$$

along any unit vector $u \in \mathbb{R}^D$. Scalar thermostats such as SGHMC, SGNHT, and constant-speed normalization adjust a single scalar drag $\gamma$ to keep the average kinetic energy $\frac{1}{D}\sum_{k=1}^D v_k^2$ equal to one. On $\mathcal{N}(0, I_D)$ with constant batch-error covariance $\Sigma$, average variance $\bar{\sigma}^2 = \operatorname{tr}(\Sigma)/D$, and scalar symplectic-Euler friction $\gamma \ge h\bar{\sigma}^2/2$, the midpoint covariance converges to ([Prop. 1: One Friction](../proofs/paper2/one-friction.md)):

$$S = (1 - \theta)I_D + \theta\,\frac{\Sigma}{\bar{\sigma}^2}, \qquad \theta = \frac{h\bar{\sigma}^2}{2\gamma} \in (0, 1].$$

Because $\operatorname{tr}(S) = D$ identically, the average variance stays at one while individual axes overheat or freeze in proportion to their noise share. Global kinetic temperature takes the same value for every $\Sigma$, which tends to one as $h \to 0$, so it does not reveal the distortion. The same failure occurs on every Gaussian posterior $\mathcal{N}(x_\star, H^{-1})$. At the exact average noise level $\operatorname{tr}(HS) = D$, so the variances in posterior units average to one along the eigenvectors of $H$, while each direction is off by its own ratio of noise to friction. To see this silent failure on a real posterior, read the two panels below: both axes are logarithmic, the horizontal axis orders all 1,170 principal axes of Amazon Access by directional mini-batch noise relative to average noise, and the vertical axis shows sampled variance divided by true variance (the shaded gray band marks $[0.716, 1.267]$ around the dashed target at 1).

<figure class="rts-figure">
  <img src="../../assets/figures/paper2/average.png" alt="Two-panel scatter plot of sampled-to-true variance ratios versus relative directional noise across 1,170 principal axes on Amazon Access comparing SGNHT against directional friction.">
  <figcaption>Principal-axis posterior variance ratios on Amazon Access ($D = 1{,}170$ parameters, $N = 32{,}769$ observations, $B = 16$). Panel (a) shows scalar control (SGNHT, orange) keeping the global average near unity (0.92) while individual axes span 0.52 to 14.0. Panel (b) shows matrix-free directional friction (blue) at the identical step size and gradient budget holding the average at 1.01 and keeping every axis inside 0.91 to 1.12, inside the shaded $\pm 27\%$ target band.</figcaption>
</figure>

To detect directional overheating online at one inner product per step, split each even mini-batch into two disjoint halves with means $\bar{g}_1$ and $\bar{g}_2$. Their difference $\bar{g}_1 - \bar{g}_2$ cancels the unknown exact score identically, leaving a pure noise unit vector $\hat{u} = (\bar{g}_1 - \bar{g}_2)/|\bar{g}_1 - \bar{g}_2|$ independent of pre-kick velocity $v$. Averaging squared pre-kick velocity along $\hat{u}$ defines the noise-aligned thermometer $\hat{T} = \langle (v \cdot \hat{u})^2 \rangle$, which targets 1 and flags noisy-axis overheating immediately.

The analytic 2D comparison below clarifies how $T$ and $\hat{T}$ behave. In each panel, the dashed circle marks $\mathcal{N}(0, I_2)$, the filled ellipse marks stationary midpoint standard deviations when noise acts solely along axis 1 ($\Sigma/\bar{\sigma}^2 = \operatorname{diag}(2, 0)$), and the bottom boxes report global temperature $T$ alongside noise-aligned $\hat{T}$.

<figure class="rts-figure">
  <img src="../../assets/figures/paper2/scalar_vs_directional.png" alt="Three-panel analytic covariance ellipse comparison on a 2D standard Gaussian with noise only along axis one, comparing no friction, scalar friction, and directional friction.">
  <figcaption>Analytic stationary covariance ellipses on $\mathcal{N}(0, I_2)$ under Proposition 1 with pure axis-1 noise $\Sigma/\bar{\sigma}^2 = \operatorname{diag}(2, 0)$ and $h\bar{\sigma}^2/(2\gamma_r) = 1$ as $h \to 0$, overlaid on the target circle (black dashed). Omitting noise friction (panel (a), gray) inflates axis 1 to variance 3. Scalar friction at $\theta = 1/2$ (panel (b), orange) restores global $T = 1.00$ while distorting variances to $(3/2, 1/2)$ and raising the thermometer to $\hat{T} = 1.50$. Directional friction (panel (c), blue) matches the target on both axes ($T = \hat{T} = 1.00$).</figcaption>
</figure>

### Interactive Comparison: Scalar Distortion vs. Directional Calibration

The interactive figure below computes the exact Proposition 1 covariance matrix $S = (1 - \theta)I_2 + \theta \Sigma/\bar{\sigma}^2$. On load, the sliders start at noise ratio $9.0$ and noise-heat share $\theta = 0.50$. The left panel plots midpoint standard-deviation ellipses ($S^{1/2}$) against the violet target circle $I_2$ and the green annulus for the certified directional variance band $[0.716, 1.267]$. The right panel groups bars for the hot axis, quiet axis, and global average, keeping red (scalar friction) beside violet (exact target 1.00).

- **`Isotropic (1:1)`** sets ratio 1 and $\theta = 0.50$, so scalar friction matches the target on every axis.
- **`Paper 2 Example (1:0, θ = 0.5)`** puts all noise on coordinate 1 at $\theta = 0.50$, reproducing the analytic distortion $(1.50, 0.50)$ with average $1.00$.
- **`Severe Anisotropy (15:1)`** sets ratio 15 and $\theta = 0.75$, stretching the hot axis to about 1.66 and compressing the quiet axis to about 0.34 while the global average still reads 1.00.

Adjust **`Noise variance ratio Σ₁₁ / Σ₂₂`** and **`Noise-heat share θ = hσ̄²/(2γ)`** to see how both anisotropy and batch-heat fraction amplify the hidden spread.

<div class="rts-widget" data-widget="thermo-aniso"><noscript>Interactive chart requires JavaScript; see the static figures below.</noscript></div>

## Engineered Directional Friction and Two Half-Batches

When the kick-noise covariance $Z(y) = (h^2/B)\Sigma_1(y)$ is known, scaling velocity along each eigenvector of $Z(y)$ by $1 - z/2$ cancels first-order heating: $(1 - z/2)^2 + z = 1 + z^2/4$. Defining directional noise friction $\Gamma_n(y) = \frac{1}{2h}Z(y)$ and total friction matrix $\Gamma(y) = \gamma_r I_D + \Gamma_n(y)$ restores directional fluctuation-dissipation balance. With implicit midpoint damping, Gaussian batch noise becomes identically equivalent in distribution to an exact-score half kick, a partial Gaussian refresh, and a second half kick ([Prop. 2: Refresh](../proofs/paper2/refresh.md)).

When $Z(y)$ is unknown, plugging a single empirical batch covariance $\hat{Z}$ into $I_D - \frac{1}{2}\hat{Z}$ leaves secondary fluctuation heat. Because $(1 - \frac{1}{2}\hat{Z})^2$ is strictly convex, Jensen's inequality guarantees that estimation variance around $Z$ always injects extra energy equal to $\frac{1}{4}\operatorname{Var}(\hat{Z})$, which grows as $(D + 1)/(B - 1)$ relative to $\frac{1}{4}Z^2$ under isotropic Gaussian noise.

Splitting the batch of even size $B \ge 4$ into the same two disjoint halves ($a \in \{1, 2\}$) used for $\hat{T}$ cancels that leading-order fluctuation heat with zero extra gradient evaluations. Each half forms an unbiased covariance estimate $X_a$ of $Z(y)$:

$$X_a = \frac{2h^2}{B(B - 2)}\sum_{j \in a}(g_j - \bar{g}_a)(g_j - \bar{g}_a)^\top, \qquad a = 1, 2.$$

Because $X_1$ and $X_2$ are conditionally independent with mean $Z$, their squared difference directly measures the estimation variance of their average ([Prop. 3: Two Halves](../proofs/paper2/halves.md)):

$$\mathbb{E}\!\left[\Bigl(I_D - \tfrac{1}{4}(X_1 + X_2)\Bigr)^2\right] = \Bigl(I_D - \tfrac{1}{2}Z\Bigr)^2 + \tfrac{1}{16}\,\mathbb{E}\!\left[(X_1 - X_2)^2\right].$$

Subtracting $\frac{1}{32}(X_1 - X_2)^2$ inside the damping operator cancels the $+\frac{1}{16}\mathbb{E}[(X_1 - X_2)^2]$ term at leading order. The remainder is of third order in $X_1$ and $X_2$, which is $O(h^6)$ for a fixed error distribution. Clipping every eigenvalue of $X_1$ and $X_2$ above $c = 3/2$ to form $\hat{X}_1$ and $\hat{X}_2$ ensures non-reversing damping (every eigenvalue of the damping operator lies in $[1/4, 1]$) before the kick ([Alg. 1: Algorithm](../proofs/paper2/algorithm.md)):

$$v^+ = \Bigl(I_D - \tfrac{1}{4}(\hat{X}_1 + \hat{X}_2) - \tfrac{1}{32}(\hat{X}_1 - \hat{X}_2)^2\Bigr)v + h\,\bar{g}(y).$$

To read the figure below, panel (a) diagrams the split into halves $X_1$ and $X_2$ yielding both mean friction and disagreement damping, and panel (b) compares post-kick velocity variance against the dashed target at 1 across four estimators.

<figure class="rts-figure">
  <img src="../../assets/figures/paper2/two_halves_mechanism.png" alt="Two-panel schematic and bar chart comparing post-kick velocity variance for undamped kicks, single-estimate friction, two-half friction, and known covariance Z.">
  <figcaption>Split-batch fluctuation cancellation. Panel (a) splits a batch of $B = 8$ gradients into two disjoint halves whose sample covariances $X_1$ and $X_2$ supply average friction $\frac{1}{2}(X_1 + X_2)$ while $X_1 - X_2$ measures and cancels fluctuation heat. Panel (b) evaluates the exact analytic variance ladder for isotropic Gaussian noise $Z = 0.4\,I_D$ ($D = 16$, $B = 16$): two halves lower post-kick variance from 1.085 (single estimate) to 1.064, removing 46% of the empirical gap above known $Z$ (1.040), compared with 1.400 undamped.</figcaption>
</figure>

## Pre-Kick Placement Removes Skewness Bias

Applying empirical friction across or after the kick multiplies the noisy covariance estimate $\hat{Z}$ by the same batch's score error $\bar{\zeta}(y)$. Whenever per-observation gradients are skewed, $\mathbb{E}[\hat{Z}\bar{\zeta} \mid y] \ne 0$, creating an $O(h^2)$ stationary mean shift.

Our update applies $\hat{K} = I_D - \frac{1}{4}(\hat{X}_1 + \hat{X}_2) - \frac{1}{32}(\hat{X}_1 - \hat{X}_2)^2$ strictly to the pre-kick velocity $v$, which is conditionally independent of the fresh mini-batch given midpoint $y$. That decoupling eliminates the $\hat{Z}\bar{\zeta}$ cross-term completely and preserves zero leading-order mean shift under arbitrary skewness.

To read the figure below, panel (a) compares operator ordering from midpoint $y$ to next position $x'$, and panel (b) plots exact stationary mean shift (in posterior SDs) against gradient skewness $\mathbb{E}[\zeta^3]/\sigma_1^3$ on a 1D skewed-noise toy model.

<figure class="rts-figure">
  <img src="../../assets/figures/paper2/prekick_skew_mechanism.png" alt="Two-panel schematic and toy-model plot contrasting pre-kick directional friction against post-kick and same-batch empirical dampers across gradient skewness.">
  <figcaption>Pre-kick skewness protection versus same-batch empirical dampers. Panel (a) contrasts pre-kick placement (top blue), where $\hat{K}$ acts strictly on $v$ independent of the fresh batch, against post-kick and midpoint dampers (bottom green), where damping $v + h\bar{g}$ creates a nonzero cross-term $\mathbb{E}[\hat{Z}\bar{\zeta}]$. Panel (b) plots exact stationary mean shift on a 1D $\mathcal{N}(0, 1)$ toy model with Bernoulli noise ($B = 16$, $h = 0.04$, $\sigma_1 = 22$, $\gamma_r = 0.7$): pre-kick friction (blue) remains zero at every skewness while mCCAdL and NOGIN (green) follow their $O(h^2)$ predictions (black dashed).</figcaption>
</figure>

Across generalized linear models, smooth neural networks, and Gaussian-prior hierarchical models, pointwise generator cancellation restores $O(h^2)$ weak error with an explicit coefficient ([Thm. 4: Second-Order Bias](../proofs/paper2/bias.md), [Thm. 11: Bias Coefficient](../proofs/paper2/coefficient.md)). Conversely, switching to shuffled epochs reverses the correlation structure: negative correlation across steps cancels short-epoch kicks automatically, flipping undamped and damped chains into an exact $O(h)$ versus $O(h^2)$ mirror duality ([Prop. 5: Shuffled Epochs](../proofs/paper2/epochs.md)).

## Linear-in-D Gram Dual and Neural-Network Backpropagation

Every nonzero eigenvector of $X_a$ lies inside the span of its $B/2$ centered half-batch gradients $G_a = [g_j - \bar{g}_a]_{j \in a} \in \mathbb{R}^{D \times (B/2)}$. Instead of forming a $D \times D$ matrix, each step eigendecomposes the small $(B/2) \times (B/2)$ dual Gram matrix:

$$M_a = \frac{2h^2}{B(B - 2)}\,G_a^\top G_a \in \mathbb{R}^{(B/2) \times (B/2)}.$$

Eigenvalue clipping $\hat{\lambda} = \min(\lambda, 3/2)$ runs directly on the $B/2$ eigenvalues of $M_a$. Evaluating $(\hat{X}_1 - \hat{X}_2)^2 v = \hat{X}_1(\hat{X}_1 v - \hat{X}_2 v) - \hat{X}_2(\hat{X}_1 v - \hat{X}_2 v)$ uses only matrix-vector products, keeping per-step work at $O(B^2 D + B^3)$ operations and $O(BD)$ memory.

For multilayer neural networks, dense-layer per-example gradients factor as outer products $\delta_j^{(\ell)}(a_j^{(\ell)})^\top$ of sensitivity and input activation. Summing $(\delta_j^{(\ell)} \cdot \delta_k^{(\ell)})(a_j^{(\ell)} \cdot a_k^{(\ell)})$ across layers builds $M_a$ in one backward pass without materializing $B$ full-parameter gradient vectors.

## Automatic Step Calibration and Non-Asymptotic Bands

Three spectral conditions govern finite-step accuracy on a constant-noise Gaussian posterior $\mathcal{N}(x_\star, H^{-1})$ with largest half-batch eigenvalue $\lambda_1$ and average-half largest eigenvalue $\bar{\lambda}$ ([Thm. 6: Step Rule](../proofs/paper2/step-rule.md)):

1. **Curvature stability:** $h^2 \lambda_{\max}(H) \le 0.16$ keeps leapfrog integration well inside the stability limit $h\sqrt{\lambda_{\max}(H)} < 2$.
2. **Mean damping:** $\mathbb{E}[\bar{\lambda}] \le 0.4$ keeps second-order $O(z^2)$ residuals small and shrinks $h$ automatically when $D \gg B$.
3. **Excess tail heat:** $\mathbb{E}[\max\{\lambda_1 - \tfrac{3}{2}, 0\}] \le 0.41 \tanh(\gamma_r h / 2)$ keeps outlier heat clipped above $c = 3/2$ inside the explicit OU refresh budget.

Whenever all three hold, the chain has exactly one stationary distribution, and the means and covariances of the chain converge geometrically to those of this distribution. The stationary mean is exact, and its position covariance satisfies $0.841\,H^{-1} \preceq S \preceq 1.146\,H^{-1}$ in any dimension $D$ for every gradient-error distribution with finite second moments. Conditions 1 and 2 share one budget. The theorem also holds under $\tfrac{19}{16}\mathbb{E}[\bar{\lambda}] + h^2\lambda_{\max}(H) \le 0.636$ together with $\mathbb{E}[\max\{\lambda_1 - \tfrac{3}{2}, 0\}] \le 0.413\tanh(\gamma_r h/2)$. Because all three scale cleanly with $h^2$, warm-up evaluates candidate steps from $R$ mini-batches and a randomized Hessian power estimate $\hat{\Lambda}$ using the measurable rules ([Alg. 2 & Thm. 7: Automatic Step](../proofs/paper2/automatic-step.md)):

$$h \le 0.4\,\hat{\Lambda}^{-1/2}, \qquad h^2 \langle \bar{\lambda} \rangle \le 0.4, \qquad \bigl\langle \max\{h^2 \lambda_a - \tfrac{3}{2}, 0\} \bigr\rangle \le 0.41 \tanh\!\left(\frac{\gamma_r h}{2}\right).$$

Allowing finite-$R$ sampling slack guarantees the wider non-asymptotic position-covariance band $0.716\,H^{-1} \preceq S \preceq 1.267\,H^{-1}$ (keeping every directional posterior SD within $16\%$ of truth), while the diagnostic noise-aligned thermometer checks the wider velocity-variance band $[0.716, 1.767]$ recorded in [defaults](../reference/defaults.md). Large-sample extensions recover $[0.841, 1.146]$ on regular posteriors ([Thm. 8: Many Data](../proofs/paper2/many-data.md)).

To read the figure below, both panels plot each constraint divided by its threshold (logarithmic vertical axis) against relative step size $h/h_{\mathrm{auto}}$. The shaded blue zone below 1 marks feasible steps, and the first curve crossing 1 sets $h_{\mathrm{auto}}$.

<figure class="rts-figure">
  <img src="../../assets/figures/paper2/step_constraints.png" alt="Two-panel plot of warm-up step-size constraint ratios versus relative step size showing mean noise binding on 200D logistic regression and rare-batch exceedance binding on Doctor Visits.">
  <figcaption>Measured warm-up constraint curves ($R = 4{,}000$ batches across four chains, $B = 16$, $\gamma_r = 0.7$) plotted as ratios to each threshold against $h/h_{\mathrm{auto}}$. On 200D simulated logistic regression (panel (a)), smooth mean noise (blue) crosses 1 first just before rare-batch exceedance (orange) turns sharply upward. On heavy-tailed Doctor Visits (panel (b)), rare-batch exceedance binds nearly two orders of magnitude below mean noise while curvature (dashed gray) sits far below 1 in both models.</figcaption>
</figure>

On well-specified large-sample posteriors, directional friction matches an anisotropic sequential van Trees lower bound ([Thm. 9: Lower Bound](../proofs/paper2/price.md)) at roughly one effective sample per data pass up to high condition numbers $\kappa \approx N/(40B)$ ([Thm. 10: Cost](../proofs/paper2/cost.md)), and control variates reduce variance orthogonally.

## Empirical Calibration and Cold-Start Comparisons

To read the benchmark figure below, each row shows the min-to-max range of sampled-over-true variance ratios across mode-Hessian principal axes for one posterior (left panel on a wide log scale, right panel zoomed linearly). Gray bars mark ideal unbiased Monte Carlo scatter, and dashed vertical lines mark the certified $[0.716, 1.267]$ band.

<figure class="rts-figure">
  <img src="../../assets/figures/paper2/bands.png" alt="Two-panel horizontal interval plot comparing principal-axis variance ratio ranges across eleven posteriors (1,801 directions) for directional friction, SGNHT, mCCAdL, and NOGIN.">
  <figcaption>Principal-axis variance accuracy at $h_{\mathrm{auto}}$ across eleven posteriors (1,801 directions, $B = 16$). Panel (a) contrasts tuning-free directional friction (blue circles) against SGNHT (orange squares) on a log scale, where SGNHT spans 0.05 to 14.0 despite global averages near unity. Panel (b) zooms to a linear scale against same-batch mCCAdL (filled green) and NOGIN (open green; daggers mark models where neither ran): directional friction keeps every axis inside 0.91 to 1.12, within the certified $[0.716, 1.267]$ band, whereas skewed targets push mCCAdL up to 4.21 and NOGIN up to 1.81.</figcaption>
</figure>

Next, the cold-start race below plots end-of-budget variance RMSE (panel (a)) and mean RMSE in posterior SDs (panel (b)) on logarithmic horizontal axes, so lower-left points win. The dotted horizontal line separates tuning-free samplers and NUTS references (top, counting warm-up inside the budget) from oracle-tuned 200-pass rivals (bottom, excluding tuning passes).

<figure class="rts-figure">
  <img src="../../assets/figures/paper2/race.png" alt="Two-panel dot plot comparing variance RMSE and mean RMSE in posterior standard deviations across California Housing, Doctor Visits, and Amazon Access for tuning-free samplers, NUTS, and oracle-tuned rivals.">
  <figcaption>End-of-budget cold-start accuracy across California Housing ($D = 9$, circles), Doctor Visits ($D = 10$, squares), and Amazon Access ($D = 1{,}170$, diamonds, with $\pm 1$ SE bars). Plain directional friction (filled blue) beats oracle-tuned scalar controls (orange) two- to threefold in variance without the skewness mean shifts of same-batch mCCAdL and NOGIN (green, reaching 0.30 to 0.47 SD on skewed targets). Automatic control variates (open blue) match or beat oracle SGLD-CV (dark gray) on concentrated targets.</figcaption>
</figure>

On large-$N$ Forest Covertype ($N = 581{,}012$, $D = 11$, $B = 64$, 60 passes), tuning-free directional friction runs twice as fast in single-thread CPU wall-clock time as default NUTS (101.0 s/chain versus 201.2 s/chain) with lower variance RMSE (0.060 versus 0.113). On Bayesian neural networks (two-hidden-layer $\tanh$ networks on digits, $D = 17{,}610$ at width 100 and $D = 110{,}410$ at width 300), directional friction keeps $\hat{T}$ near 1 while SGNHT overheats the noisy subspace to 17.7 at width 300 behind a global temperature of 1.000.

For the scalar special case where static score whitening keeps all eigenvalues near 1, see [Constant-Speed Ray Tracing Physics](ray-tracing-physics.md) and [Choosing a Sampler](../guide/choosing-a-sampler.md).
