# Experiment and Figure Reproduction

This directory contains all simulation scripts, figure-drawing scripts, LaTeX number macros (`*/numbers/*.tex`), and shared plotting utilities (`common/`) required to reproduce every figure and table in both companion papers using the repository's `rtsampler` package (`src/`, v0.2.1).

## Setup and Downloading Datasets

Install the package with experiment dependencies from the repository root, then fetch and verify the public benchmark datasets:

```bash
python -m pip install ".[experiments]"
python experiments/download_data.py
```

Three datasets are fetched on demand by scikit-learn and cached locally:

- California Housing (`sklearn.datasets.fetch_california_housing()`)
- Forest Covertype (`sklearn.datasets.fetch_covtype()`)
- Amazon Employee Access (`sklearn.datasets.fetch_openml(data_id=46905)`)

All remaining regression, classification, and hierarchical datasets ship directly with `scikit-learn` and `statsmodels`.

## Running Scripts

Both helper scripts put the repository's `src/` package (`rtsampler` v0.2.1) first on `PYTHONPATH` and default to single-threaded CPU execution in double precision (`JAX_ENABLE_X64=1`, `JAX_PLATFORMS=cpu`, `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`):

```bash
# 1. Run a simulation (writes data/ outputs and logs to experiments/<paper>/logs/)
bash experiments/common/run.sh thermostat bands.py doctor

# 2. Draw a figure and regenerate LaTeX number macros from stored data/
bash experiments/common/draw.sh raytracer puzzle.py
```

Set `RTS_PYTHON=/path/to/python` if your environment is not `python3`, and set `JAX_PLATFORMS=cuda` for GPU benchmarks. Generated simulation arrays under `experiments/*/data/` and logs under `experiments/*/logs/` are excluded from Git via `.gitignore`.

For provenance, the earliest manuscript drafts ran core benchmarks on `rtsampler` v0.2.0; as detailed in [CHANGELOG.md](../CHANGELOG.md), v0.2.1 preserves core sampler kernels up to floating-point rounding while fixing ray-tracer default step/refresh settings and improving thermostat speed.

---

## Paper 1 (`raytracer/`): Constant-Speed Ray Tracing MCMC

Scripts live in `experiments/raytracer/scripts/`, generated LaTeX macros in `experiments/raytracer/numbers/`.

### Unmodified Behroozi (2026) C Comparison (Figure 1)

`experiments/raytracer/scripts/published_driver/` contains the unmodified `raytrace.c` and `raytrace.h` from Peter Behroozi's Ray Tracing Sampler (commit `0184db2`, Copyright 2025 Peter Behroozi, **Apache License, Version 2.0**, full text in [LICENSE-APACHE-2.0](raytracer/scripts/published_driver/LICENSE-APACHE-2.0)) alongside our lockstep comparison harness. To compile and reproduce Figure 1:

```bash
bash experiments/raytracer/scripts/published_driver/build.sh
bash experiments/raytracer/scripts/published_driver/run_queue.sh
bash experiments/common/draw.sh raytracer puzzle.py
```

### Main Paper 1 Scripts

| Output | Drawing script | Upstream simulation script(s) |
|---|---|---|
| Fig. 1 (`puzzle.pdf`) | `puzzle.py` | `published_driver/run_queue.sh`, `puzzle_runs.py` |
| Geometry schematics | `ray_geometry.py`, `sphere_geometry.py`, `noise_phase_diagram.py`, `collapse_schematic.py` | Analytic / schematic (`collapse_velocity_runs.py` for velocity panel) |
| Mechanism & noise friction | `mechanism.py` | `mechanism_runs.py` |
| Weak / strong noise & Langevin limit | `weak_noise.py`, `strong_noise.py`, `langevin_line.py` | `weak_noise_runs.py`, `weak_noise_excess.py`, `strong_noise_runs.py`, `langevin_runs.py` |
| Anisotropic directions & collapse | `directions.py` | `directions_runs.py`, `collapse_runs.py`, `correlation_runs.py` |
| Exact gradients & Metropolis adjustment | `exact_gradients.py`, `exact_highd.py`, `metropolis.py` | `exact_gradients_runs.py`, `exact_gradients_hmc.py`, `exact_gradients_nuts.py`, `exact_highd_runs.py`, `metropolis_runs.py` |
| Mini-batch whitening & price | `batches.py`, `price.py`, `robust.py` | `batches_runs.py`, `price_runs.py`, `robust_runs.py`, `robust_sgnht.py` |
| Supplement diagnostics | `supp_mode_overshoot.py`, `supp_refresh_resonance.py`, `supp_spectral_guard.py` | Self-contained / stored `data/` |

---

## Paper 2 (`thermostat/`): Directional Friction for SG-MCMC

Scripts live in `experiments/thermostat/scripts/`, generated LaTeX macros in `experiments/thermostat/numbers/`. Below, `POSTERIOR` is any entry in `problems.ALL`.

| Figure or table | Drawing script | Upstream runs |
|---|---|---|
| Fig. 1 (`average.pdf`) | `average_figure.py` | `bands.py amazon` |
| Fig. 2 (`scalar_vs_directional.pdf`) | `scalar_vs_directional.py` | Analytic (`diag(2, 0)`) |
| Fig. 3 (`two_halves.pdf`) | `two_halves_mechanism.py` | Schematic + exact ladder (`numbers/two_halves_bars.tex`) |
| Fig. 4 (`prekick_skew.pdf`) | `prekick_skew_mechanism.py` | Schematic + 1D skewed-noise toy model |
| Fig. 5 (`order.pdf`) | `order.py` | `order_runs.py`, `order_checks.py` |
| Fig. 6 (`step_constraints.pdf`) | `step_constraints.py` | 4-chain warm-up ($R = 4{,}000$) |
| Fig. 7 (`bands.pdf`) | `bands_figure.py` | `bands.py POSTERIOR` |
| Fig. 8 (`multiples.pdf`) | `multiples_figure.py` | `multiples.py POSTERIOR` |
| Fig. 9 (`price.pdf`) | `price_figure.py` | `price.py POSTERIOR` after `bands.py` |
| Fig. 10 (`scaling.pdf`) | `scaling.py` | `scaling_runs.py lines`, `crossing`, `friction`, `ours`, `undamped`, `ubu`, `nuts` |
| Fig. 11 (`race.pdf`) & `tab:race` | `race_figure.py` | `race.py POSTERIOR ours`, `ours_cv`, `race_search.py`, `race_friction.py`, `race_nuts.py`, `race_nuts_short.py` |
| Fig. 12 (`means.pdf`) | `means_figure.py` | `skew.py POSTERIOR` after `race.py` |
| Fig. 13 (`network.pdf`) & `tab:network-overhead` | `network.py` | `network_runs.py`, `network_numbers.py`, GPU timing |
| `tab:wallclock` & Supp. Covertype race | `covertype_race.py` | `covertype_race_runs.py` ($B = 64$, 60 passes) |
| `tab:posteriors` | `posteriors_table.py` | `seeds.py POSTERIOR`, `safe_step.py POSTERIOR` |
| Supp. batch-size invariance | `batch_size.py` | `bands.py POSTERIOR --batch-size B --samplers ours`, `price.py POSTERIOR 1 B` |
| Supp. theory / diagnostic schematics | `supp_epoch_kernel.py`, `supp_reset_skew.py`, `supp_matrix_sandwich.py` | `order_checks.npz` / analytic |
| Text macros & sensitivity | `facts.py`, `one_figure_numbers.py`, `compute.py` | `one_estimate.py`, `reference_points.py`, `second_batch.py`, `seeds.py covertype_all`, `race_sensitivity_runs.py` |

### GPU Bayesian Neural Network Timing Notes

To run the step-time overhead benchmark comparing Algorithm 1 against plain mini-batch kinetic Langevin:

```bash
# CPU timing benchmark (single-threaded float64)
bash experiments/common/run.sh thermostat network_runs.py timing

# GPU timing benchmark (requires CUDA-enabled JAX)
JAX_PLATFORMS=cuda bash experiments/common/run.sh thermostat network_runs.py timing

# Draw Fig. 13, Supplement timing figure, and numbers/network_overhead_table.tex
bash experiments/common/draw.sh thermostat network.py
```

Reference Langevin-normalized step-time ratios at batch size $B = 32$ (from `experiments/thermostat/numbers/network_overhead_table.tex`, measured on desktop CPU and NVIDIA RTX 5080 GPU in `float64`):

| Network width | Parameters $D$ | CPU step ratio (overhead) | GPU step ratio (overhead) |
|---:|---:|---:|---:|
| 100 | 17,610 | $1.41(8)\times$ (+41%) | $4.03(5)\times$ (+303%) |
| 300 | 112,810 | $1.18(6)\times$ (+18%) | $2.13(1)\times$ (+113%) |
| 1,000 | 1,076,010 | $1.09(3)\times$ (+9%) | $1.32(1)\times$ (+32%) |

As parameter count $D$ grows, the two $B/2 \times B/2$ Gram eigendecompositions amortize against the $O(B D)$ neural-network gradient evaluations, bringing overhead down to $+9\%$ on CPU and $+32\%$ on GPU at $D \approx 10^6$.
