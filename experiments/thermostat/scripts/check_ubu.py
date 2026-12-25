"""Check the free flow of `rivals.sms_ubu` against the exact covariances.

The flow is linear in the two normal vectors, so its coefficients follow from
unit vectors. They are compared with the exact variances of the position and
the velocity and their covariance, computed with 60 digits, for gamma h / 2
from 1e-10 to 10.
"""

import inspect
import textwrap

import jax
import jax.numpy as jnp
import mpmath as mp
import numpy as np

import rivals

mp.mp.dps = 60
source = inspect.getsource(rivals.sms_ubu)
body = textwrap.dedent(
    source[source.index("    def half(") : source.index("    def step(")]
)
body = body.replace(
    "first, second = jax.random.normal(key, (2, *position.shape))",
    "first, second = key",
)
space = {"jax": jax, "jnp": jnp, "UbuParams": rivals.UbuParams}
exec(body, space)  # noqa: S102 (the source is our own module)
half = space["half"]
worst = 0.0
for exponent in np.arange(-10, 1.01, 0.5):
    for friction in (0.01, 1.0, 50.0):
        time = 10.0**exponent / friction
        params = rivals.UbuParams(step_size=2 * time, friction=friction)
        zero, one = jnp.zeros(1), jnp.ones(1)
        columns = [
            half(zero, zero, params, pair)
            for pair in ((one, zero), (zero, one))
        ]
        x = np.array([float(c[0][0]) for c in columns])
        v = np.array([float(c[1][0]) for c in columns])
        moved, slowed = half(zero, one, params, (zero, zero))
        g, t = mp.mpf(friction), mp.mpf(time)
        d = mp.e ** (-g * t)
        exact = {
            "var x": (2 / g) * (t - 2 * (1 - d) / g + (1 - d**2) / (2 * g)),
            "var v": 1 - d**2,
            "cov": (1 - d) ** 2 / g,
            "drift": (1 - d) / g,
            "decay": d,
        }
        found = {
            "var x": x @ x,
            "var v": v @ v,
            "cov": x @ v,
            "drift": float(moved[0]),
            "decay": float(slowed[0]),
        }
        for name, value in exact.items():
            error = abs(float(mp.mpf(found[name]) / value - 1))
            worst = max(worst, error)
            if not error < 1e-5:
                print(f"gamma t {10.0**exponent:.1e}, {name}: {error:.2e}")
print(f"largest relative error {worst:.2e}")
assert worst < 1e-5
