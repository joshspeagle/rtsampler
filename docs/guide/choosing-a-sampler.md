# Choosing a Sampler

Pick a sampler from your model dimension $D$, dataset size $N$, gradient cost, and accuracy target. See [shared notation](../reference/notation.md) for symbols and [defaults](../reference/defaults.md) for exact parameter defaults.

## Decision Table

| Sampler | Gradient Type | Suited Regime | Parameter Scaling | Variance Accuracy |
|---|---|---|---|---|
| `directional.sample` | Mini-batch (unadjusted) | Hierarchical models, regressions, and neural networks, including $D > N$. | Priors with standard deviations near $1$ (if prior SDs share a scale $a \ne 1$, set `friction = 0.7/a` so the dimensionless product $\gamma_r / \sqrt{\lambda}$ matches unit-scale calibration). | Theory allows $-28\%$ to $+27\%$ on Gaussian targets. Across 1,801 directions in eleven posteriors in Paper 2, empirical variances were $0.91$ to $1.12\times$ exact values (statistical errors included). |
| `raytrace.sample` | Mini-batch (unadjusted) | Tall data ($N \gg D$) up to about $D \approx 1{,}000$, because whitening costs $O(D^2)$ per step. | Units differing by at most about $100\times$ for mode finding; whitening rescales coordinates automatically. | Reports predicted Gaussian bias from noise and step size (near $+1\%$ each under default budgets). |
| `raytrace.sample_tested` | Exact (Metropolis-adjusted) | Smooth targets with cheap full gradients and $D \ge 2$ where exact asymptotic distribution is required. | Posterior standard deviations near $1$ (or transform with `raytrace.warm_up(..., pilot=False)`). | Zero asymptotic bias for any step size; pass `jitter > 0` when standard deviations differ across axes. |
| `adjusted.sample_nuts` | Exact (Metropolis-adjusted) | Small to moderate $N$ when full gradients are cheap and exact posterior samples are required. | Adapted automatically by NumPyro (requires the `.[nuts]` extra and `float64`). | Zero asymptotic bias (up to NUTS divergence checks). |

If `raytrace.sample` detects anisotropic noise or a singular score scatter matrix during warm-up, it switches to `directional.sample`. The printed report states the reason.

## Batch Size, Step Count, and Chains

- **Choose mini-batch size for `directional.sample`:** Start with $B = 16$ or $B = 32$ (must be even and at least $4$). Across $B \in [4, 128]$, total gradient cost per effective sample stays roughly flat until curvature limits the step size.
- **Choose mini-batch size for `raytrace.sample`:** Keep $B / N \le 0.03$ (must be even and at least $2$). Larger batches increase total gradient evaluations without reducing bias beyond the configured noise budget.
- **Set run length (`n_steps`):** Diagnostics require about $320$ effective samples per chain (block thresholds are listed in [defaults](../reference/defaults.md)). Start with roughly $1{,}000\,N / B$ steps and adjust if `effective size` warns.
- **Keep multiple chains (`n_chains`):** Use at least four chains so split $\hat{R}$ is informative. Multiple chains also supply enough warm-up batches for step calibration.
- **Control memory with `observe` or `thin`:** `result.draws` stores `(chains, steps // thin, quantities)` in host memory. For high-dimensional models, pass a summary function to `observe` or increase `thin`.

## When to Avoid Mini-Batch Sampling

- **Cheap full gradients:** If one full gradient costs little wall-clock time, use `adjusted.sample_nuts` or `raytrace.sample_tested` for zero asymptotic noise and discretization bias.
- **Separated modes:** Mini-batch chains do not cross high-energy barriers between isolated modes. Combine multiple independent initializations or tempered methods when multimodality is suspected.
- **Heavy-tailed high-dimensional Poisson models:** Exponential links with hundreds of parameters can force very short step sizes and trigger lost-chain warnings during warm-up descent. Rescale predictors and check `descent` warnings in [Diagnostics & Troubleshooting](diagnostics.md).

## Related Concepts

- Read [Constant-Speed Ray Tracing Physics](../concepts/ray-tracing-physics.md) for the $O(D^2)$ whitening condition and implicit friction mechanism.
- Read [Directional Thermostat & Split Batches](../concepts/directional-thermostat.md) for the $O(B^2 + BD)$ Gram-dual scaling and split-batch bias cancellation.
