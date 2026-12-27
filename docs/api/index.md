# API Reference Overview

The `rtsampler` package (v0.2.1) exports 13 public modules from `rtsampler/__init__.py`. The `rtsampler.models` subpackage bundles four model builders for fast matrix-free mini-batch evaluation.

## Primary Sampling Modules

- **[`rtsampler.directional`](samplers.md#rtsampler.directional):** Self-tuning directional thermostat (`sample`, `warm_up`, `run`, `curvature`, `noise_eigenvalues`, `largest_step`).
- **[`rtsampler.raytrace`](samplers.md#rtsampler.raytrace):** Self-tuned constant-speed ray tracer (`sample`, `warm_up`, `run`, `choose_settings`, `sample_tested`, `quarter_turns`).
- **[`rtsampler.adjusted`](samplers.md#rtsampler.adjusted):** Metropolis-adjusted exact-gradient baselines (`hmc`, `mala`, `sample_mams`, `sample_nuts`, `run`, `uniform_lengths`, `report_acceptance`).
- **[`rtsampler.baselines`](samplers.md#rtsampler.baselines):** Published mini-batch baseline kernels (`sgld`, `sghmc`, `sgnht`, `mccadl`, `nogin`, `nc_sglm`).

## Core Infrastructure, Kernels, and Models

- **[`rtsampler.core`](core-and-models.md#rtsampler.core):** `Model`, `Batch`, `Info`, `from_losses`, `dense_batch`, `with_reference_point`, `full_precision`, batch index generators, `compiled`, and single-chain `run`.
- **[`rtsampler.chains`](core-and-models.md#rtsampler.chains):** Multi-chain execution (`run_chains`, `start_positions`, `descend`, `batch_indices`, `check_lengths`, `Trace`).
- **[`rtsampler.steps`](core-and-models.md#rtsampler.steps):** Pure single-step kernels (`ray`, `trajectory`, `directional`, `score_position`, `check_acts`) and state/parameter records (`Check`, `Safeguard`).
- **[`rtsampler.kicks`](core-and-models.md#rtsampler.kicks):** Exact spherical turn `kick`, `partial_refresh`, `mean_score`, half-batch `thermometer`, `centered_gram`, and Gram-dual `damping_weights`.
- **[`rtsampler.models`](core-and-models.md#rtsampler.models):** Matrix-free posterior builders across `gaussian`, `regression`, `hierarchical`, and `networks`.
- **[`rtsampler.whitening`](core-and-models.md#rtsampler.whitening):** Linear coordinate transforms (`Coordinates`, `transformed`), mode score whitening (`whiten`), and `largest_curvature`.

## Diagnostics, Theory Formulas, and Pilot Runs

- **[`rtsampler.diagnostics`](diagnostics-and-laws.md#rtsampler.diagnostics):** Monte Carlo diagnostics (`autocorrelation_time`, `effective_size`, `split_rhat`, `diverged`, `summary`, `check_draws`, `report`).
- **[`rtsampler.laws`](diagnostics-and-laws.md#rtsampler.laws):** Closed-form variance, energy error, amplification, temperature, refresh, and cost formulas used in Paper 1, Paper 2, and unit tests.
- **[`rtsampler.pilot_run`](diagnostics-and-laws.md#rtsampler.pilot_run):** Short exact-gradient pilot chain (`find_positions`) and covariance estimator (`measure_noise`) used by `raytrace.warm_up`.

For default parameter values and internal tuning thresholds, see [defaults](../reference/defaults.md). For mathematical symbols referenced inside docstrings, see [shared notation](../reference/notation.md).
