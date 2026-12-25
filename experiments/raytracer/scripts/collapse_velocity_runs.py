"""Fast velocity-share traces for Paper 1 collapse mechanism (P1-N2).

Uses the exact same D = 10, k = 5, h = 0.02, gamma_n = 1.0 target and rtsampler
0.2.0 ray kernel as `collapse_runs.py`, recording the orthogonal velocity
energy share |v_perp|^2 / |v|^2 across 32 replicate chains for:
  1. gamma_r = 0.0 (no refresh -> exponential collapse onto S)
  2. gamma_r = 0.5 (partial refresh -> plateau preventing collapse)

Writes `data/collapse_velocity.npz` with package version provenance.
"""

from __future__ import annotations

import pathlib
import time

import jax
import jax.numpy as jnp
import numpy as np
import rtsampler
from rtsampler import kicks
from rtsampler import laws
from rtsampler import steps

import uneven_noise

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

DIM, NOISY = 10, 5
STEP_SIZE = 0.02
NOISE_FRICTION = 1.0
REFRESH_FRICTION = 0.5
N_CHAINS = 32
N_STEPS = 2_500   # t = 50.0
THIN = 5          # spacing = 0.1


def run_velocity_shares(refresh_friction: float, seed: int) -> np.ndarray:
    """Record |v_perp|^2 / |v|^2 over N_CHAINS chains."""
    shares = np.repeat([DIM / NOISY, 0.0], [NOISY, DIM - NOISY])
    model = uneven_noise.model(DIM, 2.0 * NOISE_FRICTION / STEP_SIZE, shares)
    kernel = steps.ray(model)
    strength = (
        0.0
        if refresh_friction == 0.0
        else float(laws.refresh_strength(refresh_friction, STEP_SIZE, DIM))
    )
    params = steps.RayParams(STEP_SIZE, strength)

    key = jax.random.key(seed)
    k_pos, k_dir, k_run = jax.random.split(key, 3)
    pos0 = jax.random.normal(k_pos, (N_CHAINS, DIM))
    dir0 = jax.vmap(kicks.unit)(jax.random.normal(k_dir, (N_CHAINS, DIM)))
    init_states = steps.RayState(pos0, dir0)
    n_records = N_STEPS // THIN

    def one_chain(state: steps.RayState, chain_key: jax.Array) -> jax.Array:
        def block(
            cur: steps.RayState, block_key: jax.Array
        ) -> tuple[steps.RayState, jax.Array]:
            step_keys = jax.random.split(block_key, THIN)

            def inner(
                st: steps.RayState, sk: jax.Array
            ) -> tuple[steps.RayState, None]:
                kb, kr = jax.random.split(sk)
                indices = jax.random.randint(
                    kb, (uneven_noise.BATCH_SIZE,), 0, model.n_data
                )
                nxt, _ = kernel(st, params, indices, kr)
                return nxt, None

            nxt, _ = jax.lax.scan(inner, cur, step_keys)
            perp_share = jnp.sum(nxt.direction[NOISY:] ** 2)
            return nxt, perp_share

        block_keys = jax.random.split(chain_key, n_records)
        _, shares_rec = jax.lax.scan(block, state, block_keys)
        return shares_rec

    chain_keys = jax.random.split(k_run, N_CHAINS)
    init_share = np.asarray(jnp.sum(dir0[:, NOISY:] ** 2, axis=1), dtype=np.float64)
    recorded = np.asarray(
        jax.jit(jax.vmap(one_chain))(init_states, chain_keys), dtype=np.float64
    )
    return np.concatenate([init_share[:, None], recorded], axis=1)


def main() -> None:
    """Run both arms and save data/collapse_velocity.npz."""
    begin = time.perf_counter()
    no_refresh = run_velocity_shares(0.0, seed=7110)
    with_refresh = run_velocity_shares(REFRESH_FRICTION, seed=7111)
    times = np.arange(no_refresh.shape[1], dtype=np.float64) * (THIN * STEP_SIZE)
    elapsed = time.perf_counter() - begin
    np.savez(
        DATA / "collapse_velocity.npz",
        times=times,
        no_refresh=no_refresh,
        with_refresh=with_refresh,
        dim=DIM,
        noisy=NOISY,
        step_size=STEP_SIZE,
        noise_friction=NOISE_FRICTION,
        refresh_friction=REFRESH_FRICTION,
        n_chains=N_CHAINS,
        package=PACKAGE,
        wall_seconds=elapsed,
    )
    print(
        f"collapse_velocity: {elapsed:.1f} s | "
        f"median no_refresh(t=20)={np.median(no_refresh[:, 200]):.2e}, "
        f"with_refresh(t=20)={np.median(with_refresh[:, 200]):.3f}"
    )


if __name__ == "__main__":
    main()
