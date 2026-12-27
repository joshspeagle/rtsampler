# Shared Notation

Both companion papers, both online supplements, and the `rtsampler` package share one mathematical notation contract (stored in `papers/common/macros_common.tex`). Symbols below use standard LaTeX so they match the published PDFs and the Lean 4 formalization.

## Core Spaces, Targets, and Parameters

| Symbol | Paper | Meaning |
|---|---|---|
| $D$ | Both | Number of model parameters (dimension of position $x$). |
| $N$ | Both | Number of observations in the dataset. |
| $B$ | Both | Mini-batch size (number of observations per step; even $B \ge 4$ for `directional.sample`, even $B \ge 2$ for `raytrace.sample`). |
| $n$ | Paper 2 | Number of steps in a sampling run (denoted `n_steps` or $T$ in code docstrings). |
| $K$ | Paper 1 | Number of steps in a constant-speed trajectory between full refreshes. |
| $\vartheta = Kh$ | Paper 1 | Duration of a constant-speed trajectory in orbital time. |
| $h$ | Both | Step size per coordinate (equivalently `step_size`). |
| $x, y$ | Both | Position vector in $\mathbb{R}^D$ ($y$ appears in state-dependent Paper 2 matrix operators). |
| $v$ | Both | Velocity vector; Gaussian $v \sim \mathcal{N}(0, I_D)$ in Paper 2, constant speed $\lvert v \rvert = \sqrt{D}$ in Paper 1. |
| $x_\star$ | Both | Mode or center of the target distribution. |
| $\mu$ | Both | Posterior mean vector. |
| $L(x) = \sum_{i=1}^N L_i(x)$ | Both | Negative log posterior density up to an additive constant, where each $L_i$ holds $1/N$ of the negative log prior. |
| $\pi(x) \propto e^{-L(x)}$ | Both | Target posterior density. |
| $s(x) = -\nabla L(x)$ | Both | Exact score function (negative gradient of $L$). |
| $W_t$ | Both | Standard Brownian motion ($B$ is reserved for mini-batch size). |
| $r(t)$ | Paper 2 | Autocorrelation function at lag $t$. |
| $\tau$ | Both | Integrated autocorrelation time, $\tau = 1 + 2\sum_{k \ge 1} r(k)$, in kept samples. |
| $\eta$ | Paper 1 | Leading weak-noise tempering shift, $\eta = c_D \sigma^2 h^2 / 12 = c_D \gamma_n h / 6$. |
| $\theta$ | Paper 2 | Noise-heat share in scalar symplectic-Euler friction, $\theta = h\bar{\sigma}^2 / (2\gamma) \in (0, 1]$. |
| $\kappa$ | Paper 2 | Condition number of the posterior Hessian $H$ (ratio of largest to smallest eigenvalue). |
| $\sigma_c$ | Paper 1 | Maximum isotropic Gaussian gradient noise standard deviation tolerated before median $\log \pi$ drops by $1$. |
| $\lambda_{\max}(H)$ | Both | Largest eigenvalue of the negative log posterior Hessian $H$. |

## Friction, Noise, and Thermostat Operators

| Symbol | Paper | Meaning |
|---|---|---|
| $\gamma_r$ | Both | Explicit velocity refresh friction (`friction` in `directional.sample`). |
| $\gamma_n = \sigma^2 h / 2$ | Both | Implicit noise friction caused by gradient-error variance $\sigma^2$ per coordinate at step size $h$. |
| $\gamma = \gamma_r + \gamma_n$ | Both | Total scalar friction coefficient. |
| $\Sigma_1(y)$ | Both | Covariance of single-observation score estimates $-N\nabla L_i(y)$ at position $y$. |
| $J = \Sigma_1(x_\star) / N$ | Paper 1 | Mean scatter matrix of single-observation scores at the mode $x_\star$ used by `whitening.whiten`. |
| $\Gamma(y)$ | Paper 2 | Total directional friction matrix $\gamma_r I_D + \frac{h}{2B}\Sigma_1(y)$. |
| $Z(y)$ | Paper 2 | Kick-noise covariance matrix $\frac{h^2}{B}\Sigma_1(y)$ added by one mini-batch kick. |
| $\bar{\zeta}_1, \bar{\zeta}_2$ | Paper 2 | Independent score-error averages from the first and second halves of a split mini-batch. |
| $\hat{u}$ | Paper 2 | Unit vector along the half-batch score difference $\bar{g}_1(y) - \bar{g}_2(y)$, used by the noise-aligned thermometer. |
| $\hat{T}$ | Paper 2 | Noise-aligned kinetic temperature diagnostic, $\hat{T} = (v \cdot \hat{u})^2$, with expectation $1$ at target temperature. |
| $c$ (cap) | Paper 2 | Eigenvalue cap `kicks.CUT` above which directional damping attenuates noise; value recorded in [defaults](defaults.md). |

## Constant-Speed Ray Tracing Geometry (Paper 1)

| Symbol | Paper | Meaning |
|---|---|---|
| $\mathbb{S}^{D-1}$ | Paper 1 | Unit sphere in $\mathbb{R}^D$. |
| $\mathcal{M} = \mathbb{R}^D \times \sqrt{D}\,\mathbb{S}^{D-1}$ | Paper 1 | Constant-speed phase space of states $(x, v)$ with $\lvert v \rvert = \sqrt{D}$. |
| $z_h$ | Paper 1 | Normalizer (Jacobian factor) of the hyperbolic velocity turn $\mathcal{K}_h(v; g)$ (`log Z` returned by `kicks.kick`). Internal supplement prose in `Step.lean` writes $\mathsf{T}_w$ for the same turn operator. |
| $c_D = D / (D - 1)$ | Paper 1 | Finite-dimension factor multiplying the noise excess term for $D \ge 2$. |
| $\mathcal{S}$ | Paper 1 | Noisy subspace spanned by centered per-observation score errors. |
| $P_{\mathcal{S}}$ | Paper 1 | Orthogonal projection onto $\mathcal{S}$. |
| $\Delta E$ | Paper 1 | Energy error of a constant-speed trajectory (used in the Metropolis accept/reject step). |
| $\omega^2$ | Paper 1 | Largest eigenvalue of the Hessian of $L$ at the mode in whitened coordinates. |
| $\nu$ | Paper 1 | Partial refresh strength per step (`RayParams.refresh`). |

## Generators and Paper Cross-References

| Symbol | Paper | Meaning |
|---|---|---|
| $\mathcal{L}$ | Both | Infinitesimal generator of the kinetic Langevin equation. |
| $\mathcal{G}$ | Paper 1 | Directional derivative generator along constant-speed ray-tracing motion. |
| $\mathcal{N}(m, C)$ | Both | Gaussian distribution with mean $m$ and covariance $C$. |
| $\mathrm{Unif}$ | Both | Uniform distribution. |
| $\mathbb{E}, \mathbb{P}, \mathrm{Var}, \mathrm{Cov}$ | Both | Expectation, probability, variance, and covariance. |
| `M-` prefix | Supplements | Cross-reference from an online supplement to a numbered item in its main paper. |
| `S-` prefix | Main papers | Cross-reference from a main paper to a numbered item in its online supplement. |

## Lean 4 Formalization Conventions

The Lean 4 archive under `proofs/lean/RTS/` uses three conventions that relate cleanly to the paper notation:

- **Abstract inner product spaces:** Results stated on $\mathbb{R}^D$ hold in any finite-dimensional real inner product space. Proofs use the maximum norm on $(x, v)$ pairs, equivalent to the Euclidean norm up to $\sqrt{2}$.
- **Unit-speed ray-tracer scaling:** Internal ray-tracer modules scale velocities to unit length $\lvert u \rvert = 1$ and measure step length by arc length $\sqrt{D}\,h$. The wrapper `RTS/Paper/RayTracer/Algorithm.lean` proves exact equivalence with the $\lvert v \rvert = \sqrt{D}$ convention used in Paper 1.
- **Noise factors, limits, and SDEs:** Noise with covariance $C$ is written $K\zeta$ for any factor with $KK^\top = C$. Sequential limits use ultrafilters, and continuous-time stochastic differential equation limits state the limit semigroup and generator directly.

See the [Proof Explorer](../proofs/index.md) and [core definitions](../proofs/core-definitions.md) for the exact Lean signatures.
