# Installation

`rtsampler` (v0.2.1) requires Python 3.12 or later and runs on JAX, NumPy, and SciPy.

## Core Install

Clone the repository and install from the repository root:

```bash
git clone https://github.com/joshspeagle/rtsampler.git
cd rtsampler
python -m pip install .
```

The base installation pulls `jax>=0.11`, `numpy>=2.1`, and `scipy>=1.15`. Verify the installation and list available modules with:

```bash
python -c "import rtsampler; print(rtsampler.__version__)"
```

## Optional Extras

Install optional dependency groups as needed for baselines, testing, paper reproduction, proofs, or documentation builds:

| Extra | Command | Installed Packages | Purpose |
|---|---|---|---|
| `nuts` | `python -m pip install ".[nuts]"` | `numpyro>=0.22` | Enables `adjusted.sample_nuts` baselines. |
| `test` | `python -m pip install ".[test]"` | `pytest>=9.0`, `numpyro>=0.22` | Runs the unit test suite (`python -m pytest`). |
| `experiments` | `python -m pip install ".[experiments]"` | `matplotlib>=3.9`, `numpyro>=0.22`, `pandas>=2.2`, `scikit-learn>=1.5`, `statsmodels>=0.14` | Reproduces paper benchmarks, tables, and figures. |
| `proofs` | `python -m pip install ".[proofs]"` | `mpmath>=1.3`, `pytest>=9.0`, `sympy>=1.13` | Runs the 18 SymPy suites under `proofs/sympy/`. |
| `docs` | `python -m pip install ".[docs]"` | `mkdocs-material>=9.6`, `mkdocstrings[python]>=0.29` | Builds this documentation site locally (`mkdocs build --strict`). |

## Double Precision (`float64`) in JAX

JAX defaults to 32-bit floating point unless 64-bit mode is enabled before array creation. Turn on `float64` at the start of your script:

```python
import jax

jax.config.update("jax_enable_x64", True)
```

- **Metropolis-adjusted samplers (`adjusted`, `raytrace.sample_tested`):** Always require `float64` mode and raise `RuntimeError` if it is disabled.
- **Self-tuned ray tracer (`raytrace.sample`):** Enable `float64` for large $N$ or poorly scaled units. Mode whitening checks the score against the threshold in [defaults](../reference/defaults.md).
- **Directional thermostat (`directional.sample`):** Supports `float32` and `float64`; `core.full_precision` forces full operand precision in matrix products on GPUs so residual scores stay accurate.

## Next Step

Run the two end-to-end models in [Quickstart](quickstart.md).
