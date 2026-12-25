r"""Exact autocorrelation times of one coordinate of the noisy ray tracer.

The target is a product of equal even densities exp(-U). In many dimensions the
length of the score and its part along the velocity become constants, and every
coordinate is a Markov chain of its own,

    y = x + h v / 2,    v' = (v - p U'(y) + p sigma zeta) / s,
    x' = y + h v' / 2.

The numbers p and s depend on two averages over the stationary law of this
chain. The operator P of one step acts on products of polynomials in x that are
orthonormal for exp(-U) and Hermite polynomials in v. There a drift shifts a
polynomial exactly. The matrix d of the derivative and its transpose add up to
the matrix of U', and the kick uses this sum, so that integration by parts holds
exactly as in `langevin_line`. With the stationary law r and the solution of
(1 - P) phi = f the autocorrelation time of a centered function f(x) is
h (2 <r, f phi> / <r, f^2> - 1).
"""

from __future__ import annotations

from collections.abc import Callable
import math

import numpy as np
import numpy.typing as npt
from scipy import linalg

import langevin_line

Array = npt.NDArray[np.float64]
Function = Callable[[Array], Array]


class LineChain:
    """One coordinate of the sampler in the limit of many dimensions.

    Attributes:
        step_size: Step h.
        noise_variance: Variance sigma^2 of the errors of the score.
        law: Coefficients of the stationary density relative to the product of
            exp(-U) and the standard normal law, shape (M + 1, N + 1).
        speed: Mean square of v under this law. It is 1 at the fixed point.
        kick: The numbers p and s.
    """

    def __init__(
        self,
        potential: Function,
        reach: float,
        step_size: float,
        noise_variance: float,
        degree: int,
        n_hermite: int,
    ) -> None:
        """Find the stationary law.

        Args:
            potential: The function U, even.
            reach: The density is negligible outside [-reach, reach].
            step_size: Step h.
            noise_variance: Variance sigma^2 of the errors of the score.
            degree: Largest degree M of the polynomials in x.
            n_hermite: Largest degree N of the Hermite polynomials in v.
        """
        self.step_size, self.noise_variance = step_size, noise_variance
        grid = np.linspace(-reach, reach, 8001)
        basis, derivative = langevin_line.polynomials(potential, degree, grid)
        self._position = basis @ (grid * basis).T
        self._force, self._to_nodes = np.linalg.eigh(derivative + derivative.T)
        self._lower = np.diag(np.sqrt(np.arange(1.0, n_hermite + 1)), 1)
        speeds, self._to_speeds = np.linalg.eigh(self._lower + self._lower.T)
        self._shifts = linalg.expm(
            step_size / 2 * speeds[:, None, None] * derivative
        )
        parity = np.add.outer(np.arange(degree + 1), np.arange(n_hermite + 1))
        self._odd = np.flatnonzero(parity.ravel() % 2 == 1)
        # The constant function has the index 0 and is left out.
        self._even = np.flatnonzero(parity.ravel() % 2 == 0)[1:]
        self.law = np.zeros(parity.shape)
        self.law[0, 0] = 1.0
        self._find_law()

    def _drift(self, values: Array, transpose: bool = False) -> Array:
        """Apply phi(x + h v / 2, v), for the shape (M + 1, N + 1, n)."""
        shifts = self._shifts.transpose(0, 2, 1) if transpose else self._shifts
        moved = np.einsum("mnk,nj->jmk", values, self._to_speeds, optimize=True)
        return np.einsum(
            "jmk,nj->mnk", shifts @ moved, self._to_speeds, optimize=True
        )

    def _set_kick(self) -> None:
        """Compute p, s and the kick for every eigenvalue of U'."""
        middle = self._drift(self.law[..., None], transpose=True)[..., 0]
        root = self._to_nodes[0]
        square = middle[:, 0] @ self._to_nodes @ (self._force**2 * root)
        along = middle[:, 1] @ self._to_nodes @ (self._force * root)
        length = math.sqrt(square + self.noise_variance)
        cosine, angle = -along / length, self.step_size * length
        push = math.sinh(angle) + cosine * (math.cosh(angle) - 1)
        push /= length
        scale = math.cosh(angle) + cosine * math.sinh(angle)
        self.kick = push, scale
        spread = (1 + push**2 * self.noise_variance) / scale**2 - 1
        generator = (
            -push / scale * self._force[:, None, None] * self._lower
            + spread / 2 * self._lower @ self._lower
        )
        powers = scale ** -np.arange(float(self._lower.shape[0]))
        self._kicks = powers[:, None] * linalg.expm(generator)

    def _operator(self, indices: Array) -> Array:
        """Build the matrix 1 - P for the basis functions `indices`."""
        shape = self.law.shape
        unit = np.zeros((indices.size, math.prod(shape)))
        unit[np.arange(indices.size), indices] = 1.0
        values = self._drift(unit.T.reshape(*shape, -1))
        values = np.einsum("mi,mnk->ink", self._to_nodes, values, optimize=True)
        values = self._kicks @ values
        values = np.einsum("mi,ink->mnk", self._to_nodes, values, optimize=True)
        values = self._drift(values).reshape(math.prod(shape), -1)
        self._to_constant = values[0]
        return np.eye(indices.size) - values[indices]

    def _find_law(self) -> None:
        """Iterate the constants of the kick and the stationary law."""
        for _ in range(20):
            self._set_kick()
            self._factors = linalg.lu_factor(self._operator(self._even))
            rest = linalg.lu_solve(self._factors, self._to_constant, trans=1)
            change = np.abs(rest - self.law.ravel()[self._even]).max()
            self.law.ravel()[self._even] = rest
            if change < 1e-9:
                self.speed = 1 + math.sqrt(2) * self.law[0, 2]
                return
        raise RuntimeError(f"no stationary law: {self.step_size=}")

    def times(self) -> tuple[float, float]:
        """Give the autocorrelation times of x and x^2 in units of time."""
        square = self._position @ self._position
        square -= (self.law[:, 0] @ square[:, 0]) * np.eye(len(square))
        first = np.zeros(self.law.size)
        first[self._odd] = np.linalg.solve(
            self._operator(self._odd), self._column(self._position)[self._odd]
        )
        second = np.zeros(self.law.size)
        second[self._even] = linalg.lu_solve(
            self._factors, self._column(square)[self._even]
        )
        return self._time(self._position, first), self._time(square, second)

    def _column(self, function: Array) -> Array:
        """Expand f(x) from the matrix of the multiplication by f."""
        values = np.zeros(self.law.shape)
        values[:, 0] = function[:, 0]
        return values.ravel()

    def _time(self, function: Array, solution: Array) -> float:
        """Evaluate h (2 <r, f phi> / <r, f^2> - 1)."""
        weighted = (function.T @ self.law).ravel()
        ratio = (weighted @ solution) / (weighted @ self._column(function))
        return float(self.step_size * (2 * ratio - 1))
