# Defaults and Tuning Constants

Every default argument and internal constant below is read directly from `src/rtsampler/` (v0.2.1). Other documentation pages link here instead of repeating these values.

## Directional Thermostat (`rtsampler.directional`)

### Public Function Defaults

| Function | Parameter | Default | Role |
|---|---|---:|---|
| `sample`, `warm_up` | `n_chains` | `4` | Parallel chains sharing warm-up batches and step size. |
| `sample`, `warm_up` | `friction` | `0.7` | Refresh friction $\gamma_r$ (use $0.7/a$ for prior SD $a$). |
| `sample`, `warm_up` | `start` | `None` | Initial positions; `None` starts near the prior center and runs descent. |
| `sample`, `warm_up` | `n_descent` | `None` | Descent steps; resolves to $4R$ with default start, `0` when `start` is given. |
| `sample`, `warm_up` | `n_phases` | `5` | Number of warm-up step-calibration phases. |
| `sample`, `warm_up` | `phase_length` | `None` | Steps $R$ per phase; resolves to $\max(1000, \lceil N / (2B) \rceil)$. |
| `sample`, `warm_up` | `replace` | `True` | Independent batch sampling (`False` uses `core.split_halves`). |
| `sample`, `warm_up` | `check` | `True` | Enables far-away restart rule when $h < 1$. |
| `sample`, `warm_up` | `curvature_data` | `10_000` | Maximum observations subsampled for Hessian power iteration. |
| `sample`, `run` | `thin` | `1` | Steps per kept sample (must divide `n_steps`). |
| `run` | `step_factor` | `1.0` | Multiplier on the warm-up step size (`0 < step_factor <= 1`). |

### Internal Constants (`directional.py`)

| Constant | Value | Role |
|---|---:|---|
| `_MAX_TURN` | `0.4` | Curvature bound: $h \sqrt{\lambda_{\max}(H)} \le 0.4$. |
| `_MAX_NOISE` | `0.4` | Mean noise-eigenvalue bound: $h^2\,\text{mean}(\ell) \le 0.4$. |
| `_MAX_EXCESS` | `0.41` | Cap-exceedance bound: mean excess $\le 0.41 \tanh(\gamma_r h / 2)$ during tuning. |
| `_EXCESS_MARGIN` | `4 / 3` | Diagnostic tolerance factor on `_MAX_EXCESS * tanh(gamma_r * h / 2)`. |
| `_VELOCITY_BAND` | `(0.716, 1.767)` | Allowed mean range for the noise-aligned thermometer check. |
| `_N_PRODUCTS` | `11` | Hessian-vector products in a restarted power iteration. |
| `_N_MORE_PRODUCTS` | `2` | Continuation Hessian-vector products on intermediate phases. |
| `_DATA_AT_ONCE` | `250` | Chunk size for subsampled gradient evaluations. |
| `_CHECK_MARGIN` | `10.0` | Multiplier in the restart threshold $10 \max(\lvert x \rvert^2 + \lvert v \rvert^2) / \log(1/h)^{3/2}$. |
| `_START_SCALE` | `0.1` | Scale applied to standard Gaussian prior samples at default start. |
| `_DESCENT_PHASES` | `4` | Descent length in multiples of phase length $R$. |
| `_MIN_PHASE_LENGTH` | `1000` | Floor on automatic phase length $R$. |
| `_LOST_PER_PARAMETER` | `2.0` | Per-parameter term $2D$ in the lost-chain threshold. |
| `_LOST_PER_DATUM` | `0.25` | Per-observation term $N/4$ in the lost-chain threshold. |
| `_LOST_PART` | `0.25` | Fraction of the best chain's descent drop allowed above minimum. |
| `_SHORT_STEP` | `0.02` | Maximum step length during the automatic retry descent. |

## Self-Tuned Ray Tracer (`rtsampler.raytrace`)

### Public Function Defaults

| Function | Parameter | Default | Role |
|---|---|---:|---|
| `sample`, `warm_up` | `n_chains` | `4` | Parallel chains. |
| `sample`, `warm_up`, `choose_settings` | `noise_budget` | `0.01` | Target relative variance inflation $\epsilon$ from batch noise ($0 < \epsilon < 1$). |
| `sample`, `warm_up`, `choose_settings` | `step_budget` | `0.01` | Target relative variance change $\epsilon_0$ from step size ($0 < \epsilon_0 < 2/3$). |
| `sample`, `warm_up` | `pilot` | `True` | Runs pilot chain and anisotropy guard (`False` assumes $\sigma_1^2 = N$). |
| `sample`, `warm_up` | `mode` | `None` | Known posterior mode; `None` optimizes from the origin. |
| `choose_settings` | `largest_curvature` | `1.0` | Largest Hessian eigenvalue $\omega^2$ in whitened coordinates. |
| `sample_tested` | `n_chains` | `4` | Parallel chains for Metropolis-adjusted ray tracing. |
| `sample_tested` | `start` | `None` | Initial positions (defaults to standard Gaussian samples). |
| `sample_tested` | `step_budget` | `0.01` | Initial step size is $\sqrt{6\epsilon_0}$. |
| `sample_tested` | `scheme` | `"dkd"` | Integrator splitting scheme passed to `steps.trajectory`. |
| `sample_tested`, `quarter_turns` | `jitter` | `0.0` | Relative half-width $w \in [0, 1)$ of uniform trajectory-length window. |
| `sample_tested` | `phase_length` | `50` | Even number of trajectories per step-halving warm-up phase. |
| `sample`, `run`, `sample_tested` | `thin` | `1` | Steps or trajectories per kept sample. |

### Internal Constants (`raytrace.py`)

| Constant | Value | Role |
|---|---:|---|
| `_MAX_HEAT` | `0.05` | Base thermometer tolerance (plus $4\sqrt{2 / n_{\text{readings}}}$). |
| `_MAX_ERROR` | `1.0` | Mean $\lvert \Delta E \rvert$ threshold in `sample_tested` warm-up (implies $\ge e^{-1}$ acceptance). |
| `_MAX_STEPS` | `1023` | Maximum steps per quarter-turn trajectory before raising `RuntimeError`. |
| `_MAX_DISTANCE` | `4.0` | Initial distance cap $4 / \omega$ when $\omega > 4$. |
| Refresh threshold | `1 - 1e-12` | Switches from partial refresh to `refresh="none"` when $\gamma_n > 1 - 10^{-12}$. |
| Run block length | `1000` | Default steps per compiled block in `raytrace.run`. |

## Diagnostics (`rtsampler.diagnostics`)

| Constant | Value | Role |
|---|---:|---|
| `_BLOCKS_PER_CHAIN` | `16` | Default blocks per chain in `autocorrelation_time` and `summary` (also minimum kept values per chain). |
| `_MIN_TIMES_PER_BLOCK` | `20` | Minimum block length in units of $\tau$ (requires about `320` effective samples per chain). |
| `_MAX_ROWS` | `20` | Maximum quantities printed by `Summary.__str__` (slowest first). |
| `_MAX_RHAT` | `1.01` | Maximum allowed split $\hat{R}$ in `check_draws`. |
| Minimum `split_rhat` length | `4` | Minimum kept samples per chain accepted by `split_rhat`. |

## Shared Primitives, Kicks, and Baselines

| Module | Constant or Parameter | Value | Role |
|---|---|---:|---|
| `kicks.py` | `CUT` | `1.5` | Eigenvalue cap above which directional damping attenuates noise. |
| `chains.py` | `_FIRST_DECAY`, `_SECOND_DECAY`, `_SMALL` | `0.9`, `0.999`, `1e-8` | Adam momentum, variance decay, and stabilizer inside `descend`. |
| `chains.py` | `_FIRST_RATE`, `_LAST_RATE` | `0.03`, `0.001` | Starting and ending Adam step rates inside `descend`. |
| `chains.py` | `start_positions(..., scale)` | `1.0` | Default scale for standard Gaussian starting points. |
| `chains.py` | `run_chains(..., block_length)` | `1000` | Default iterations per compiled block. |
| `pilot_run.py` | `N_STEPS`, `_N_POSITIONS`, `_THIN` | `500`, `50`, `8` | Exact-gradient pilot length, stored positions, and thinning interval. |
| `pilot_run.py` | `_ROWS_AT_ONCE` | `256` | Batch chunk size when accumulating noise covariance. |
| `whitening.py` | `_MAX_SCORE` | `0.1` | Maximum whitened score component accepted at the mode. |
| `whitening.py` | `_MIN_EIGENVALUE` | `1e-12` | Correlation-matrix floor below which scatter $J$ counts as singular. |
| `whitening.py` | `_MAX_RESIDUAL`, `_MAX_PRODUCTS` | `1e-3`, `20` | Stopping criteria for `largest_curvature`. |
| `adjusted.py` | `_SHRINKAGE`, `_DELAY`, `_DECAY` | `0.05`, `10.0`, `0.75` | Dual-averaging constants (Hoffman and Gelman, 2014). |
| `adjusted.py` | `_FIRST_STEP`, `_FIRST_LENGTH`, `_LENGTH_FACTOR` | `0.2`, `1.0`, `0.3` | Initial settings and length factor for `sample_mams`. |
| `adjusted.py` | `sample_mams` defaults | `phase_length=200`, `target_acceptance=0.9` | Warm-up phase length and target acceptance rate for MAMS. |
| `adjusted.py` | `sample_nuts` defaults | `n_warm_up=1000`, `target_acceptance=0.8` | Warm-up steps and target acceptance rate for NumPyro NUTS. |
| `adjusted.py` | `_MAX_STEPS`, `_MAX_ERROR` | `1023`, `1000.0` | NUTS tree-step cap ($2^{10} - 1$) and divergence energy-error threshold. |
| `core.py` | `full_precision` matmul precision | `"highest"` | Forces full operand precision in JAX matrix products (avoids `float32` truncation on GPUs). |
