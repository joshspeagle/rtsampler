# Reproducing the Papers

All simulation scripts, figure-drawing scripts, LaTeX number macros, and the dataset downloader live under `experiments/` and execute directly against `src/` (`rtsampler` v0.2.1). Complete per-figure tables are maintained in `experiments/README.md`.

## Setup and Benchmark Datasets

Install the experiment extras from the repository root and download the public datasets:

```bash
python -m pip install ".[experiments]"
python experiments/download_data.py
```

Three datasets are fetched on demand by scikit-learn and cached locally:

- California Housing (`sklearn.datasets.fetch_california_housing()`)
- Forest Covertype (`sklearn.datasets.fetch_covtype()`)
- Amazon Employee Access (`sklearn.datasets.fetch_openml(data_id=46905)`)

Remaining regression, classification, and hierarchical datasets ship directly with `scikit-learn` and `statsmodels`.

## Running Simulation and Figure Scripts

Two wrapper scripts place `src/` first on `PYTHONPATH` and default to single-threaded CPU execution in `float64` (`JAX_ENABLE_X64=1`, `JAX_PLATFORMS=cpu`, `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`):

```bash
# Run a simulation (writes data/ arrays and logs/ under experiments/<paper>/)
bash experiments/common/run.sh thermostat bands.py doctor

# Render a figure and update LaTeX number macros from stored data/
bash experiments/common/draw.sh raytracer puzzle.py
```

Set `RTS_PYTHON=/path/to/python` to select a custom interpreter. Set `JAX_PLATFORMS=cuda` for GPU benchmarks such as `experiments/thermostat/scripts/network_runs.py timing`. Generated `experiments/*/data/` and `experiments/*/logs/` directories are ignored by Git.

Earlier manuscript drafts ran core benchmarks on `rtsampler` v0.2.0; [CHANGELOG.md](https://github.com/joshspeagle/rtsampler/blob/main/CHANGELOG.md) documents the v0.2.1 updates to ray-tracer step/refresh selection and thermostat speed.

## Paper 1 and Paper 2 Script Layout

| Paper | Scripts Directory | Number Macros | Representative Workflows |
|---|---|---|---|
| **Paper 1 (Ray Tracer)** | `experiments/raytracer/scripts/` | `experiments/raytracer/numbers/` | `puzzle.py`, `mechanism.py`, `weak_noise.py`, `strong_noise.py`, `langevin_line.py`, `directions.py`, `exact_gradients.py`, `exact_highd.py`, `metropolis.py`, `batches.py`, `price.py`, `robust.py`, plus `supp_*.py`. |
| **Paper 2 (Thermostat)** | `experiments/thermostat/scripts/` | `experiments/thermostat/numbers/` | `average_figure.py`, `scalar_vs_directional.py`, `two_halves_mechanism.py`, `prekick_skew_mechanism.py`, `order.py`, `step_constraints.py`, `bands_figure.py`, `multiples_figure.py`, `price_figure.py`, `scaling.py`, `race_figure.py`, `means_figure.py`, `network.py`, `covertype_race.py`, `posteriors_table.py`, plus `supp_*.py`. |

## Unmodified Behroozi (2026) C Comparison Driver

`experiments/raytracer/scripts/published_driver/` stores the unmodified `raytrace.c` and `raytrace.h` from Peter Behroozi's Ray Tracing Sampler (commit `0184db2`, Copyright 2025, **Apache License 2.0**). It also holds the MIT-licensed lockstep harness (`ubdriver.c`) for Paper 1 Figure 1.

Compile and run the comparison (requires `gcc`):

```bash
bash experiments/raytracer/scripts/published_driver/build.sh
bash experiments/raytracer/scripts/published_driver/run_queue.sh
bash experiments/common/draw.sh raytracer puzzle.py
```

See [Papers, Licenses & Citing](../reference/papers-and-citing.md) for the full three-license breakdown.

## Checking the Formal Proofs

Install [elan](https://github.com/leanprover/elan) and the `.[proofs]` extra, then run the verification scripts from the repository root:

```bash
# Fast cross-check of LaTeX statements, ledgers, Lean tags, and SymPy files
python3 proofs/check_ledger.py

# Full Lean build, axiom audit (Audit.lean), 18 SymPy suites, and ledger check
bash proofs/check.sh

# Optional independent kernel re-check (nanoda, con-ron, con-leche; 1-2 hours, ~9 GB RAM)
bash proofs/recheck.sh
```

The first `check.sh` run fetches the pinned Lean toolchain and Mathlib caches (about 8 GB) into `${RTS_LEAN_BUILD:-$HOME/.cache/rts-verify/lean}`. Full compilation takes a few hours. For a 30-minute manual inspection path, follow the [30-Minute Audit Guide](../proofs/audit-guide.md).
