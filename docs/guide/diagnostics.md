# Diagnostics and Troubleshooting

Every high-level sampler prints a plain-language diagnostic report with `print(result)`, and `diagnostics.summary(result.draws, result.cost, names)` prints posterior statistics and Monte Carlo errors. Thresholds and block counts live in [defaults](../reference/defaults.md).

## Reading the Diagnostic Summary

Each check ends with one of three verdicts:

- **`ok`:** The metric fell inside its allowed interval with no action needed.
- **`not clear`:** No check failed, yet one condition warrants a quick sensitivity check (such as `excess noise` above the theoretical limit or `constant draws` alongside varying quantities).
- **`FAILED`:** Do not rely on the samples until the underlying cause is resolved and the check passes.

Below the checks, `diagnostics.summary` prints `mean`, `sd`, Monte Carlo `error`, autocorrelation time `tau`, `ESS`, `R-hat`, and `cost/ES`. Large tables list the slowest quantities (cap in [defaults](../reference/defaults.md)).

## Check-by-Check Interpretation and Recovery

| Check | Observable Signal | Recovery Action |
|---|---|---|
| **`finite draws`** | One or more chains produced `NaN` or infinite values. | Check data for non-finite inputs, rescale priors toward unit standard deviation, and inspect for numerical overflow in `datum_loss`. Discard the run. |
| **`constant draws`** | Some observed quantities never changed across all chains and steps. | If a quantity is intentionally constant, omit it from `observe`. Otherwise inspect step size and gradients to verify chains are moving. |
| **`split R-hat`** | Split $\hat{R}$ exceeds the allowed limit in [defaults](../reference/defaults.md). | Increase `n_steps` first. If disagreement persists, inspect for separated modes or pass starting positions near the posterior bulk via `start`. |
| **`effective size`** | Fewer kept samples or shorter blocks than required to estimate $\tau$ reliably. | Increase `n_steps` by the factor suggested in the printed message, or reduce `thin` if thinning discarded needed samples. |
| **`thermometer`** | Mean noise-aligned kinetic temperature $\hat{T}$ falls outside the allowed band. | For `directional.sample`, lengthen warm-up (`phase_length`, `n_phases`) or halve the step size (below). For `raytrace.sample`, switch to `directional.sample` because batch noise is anisotropic. |
| **`excess noise`** | Verdict `not clear` when mean excess noise exceeds the theoretical limit from Paper 2 Theorem 7. | Repeat the run with half the step size (below) and compare posterior standard deviations. Increasing `batch_size` (for example doubling $B$) also reduces excess noise. |
| **`restarts`** | Warm-up restart rule triggered at least once because $\lvert x \rvert^2 + \lvert v \rvert^2$ exceeded its threshold. | Lengthen warm-up (`phase_length`, `n_phases`) so the radius calibration sees the full equilibrium bulk. |
| **`descent`** | Chains failed to reach the posterior bulk even after the automatic short-step retry descent. | Increase `n_descent`, rescale predictors and priors, or supply starting points near the bulk via `start`. |
| **`anisotropy`** | Printed by `raytrace.sample` when pilot noise covariance is non-isotropic (reported as a percentage of the noise alongside its threshold). | If anisotropy exceeds the allowed limit, `raytrace.sample` switches automatically to `directional.sample`, or you can call `directional.sample` directly. |
| **`acceptance` / `failed paths`** | In `adjusted` or `raytrace.sample_tested`, acceptance dropped below target or trajectories hit large energy errors. | Lengthen warm-up (`phase_length` or `n_warm_up`), raise `target_acceptance`, or rescale parameters toward unit posterior standard deviation. |

## Halving the Step Size After an `excess noise` Warning

A batch exceeding the damping cap `kicks.CUT` also injects friction along the same direction, so an `excess noise` warning can be harmless. Test step-size sensitivity without repeating warm-up by passing `step_factor=0.5` to `directional.run`:

```python
second = directional.run(
    model,
    jax.random.key(1),
    result.warm_up,
    n_steps=100_000,
    step_factor=0.5,
    observe=population_means,
)
print(second)
print(diagnostics.summary(second.draws, second.cost, ["intercept", "slope"]))
```

Compare posterior means and standard deviations between `result` and `second`. If standard deviations agree within Monte Carlo error, the original step size is adequate; if they shift materially, keep `second` or double `batch_size`.

## Terminology Note

See [glossary](../reference/glossary.md) for definitions of `excess noise`, `noise-aligned thermometer`, and `subspace collapse`.
