r"""Exact autocorrelation times of the Langevin equation on the line.

The equation is dX = V dt, dV = -U'(X) dt - g V dt + sqrt(2 g) dW with the
equilibrium law exp(-U(x) - v^2 / 2). The autocorrelation time of f(X) is

    tau = 2 <f, phi> / <f, f>,    -A phi = f,    f centered,

with the generator A. In normalized Hermite polynomials of v the generator is
tridiagonal: with the derivative d and its adjoint d* = -d + U',

    (A phi)_n = sqrt(n) d phi_{n-1} - sqrt(n + 1) d* phi_{n+1} - g n phi_n.

The functions of x are expanded in the polynomials that are orthonormal for
exp(-U), in which d and d* are exact matrices.
"""

from __future__ import annotations

from collections.abc import Callable

import numpy as np
import numpy.typing as npt

Array = npt.NDArray[np.float64]
Function = Callable[[Array], Array]


def polynomials(
    potential: Function, degree: int, grid: Array
) -> tuple[Array, Array]:
    """Build orthonormal polynomials for exp(-U) and their derivatives.

    Args:
        potential: The function U.
        degree: Largest degree M.
        grid: Uniform grid that covers the density, shape (n,).

    Returns:
        The values p_m(x) times the root of the node weights, shape
        (M + 1, n), and the matrix <p_j, p_k'>, shape (M + 1, M + 1).
    """
    energy = potential(grid)
    weights = np.exp(energy.min() - energy)
    root = np.sqrt(weights / weights.sum())
    # The recursion of Stieltjes, with a second orthogonalization.
    values, slopes = [root], [np.zeros_like(root)]
    for _ in range(degree):
        new, slope = grid * values[-1], grid * slopes[-1] + values[-1]
        basis, changes = np.array(values), np.array(slopes)
        for _ in range(2):
            overlap = basis @ new
            new, slope = new - overlap @ basis, slope - overlap @ changes
        size = np.sqrt(new @ new)
        values.append(new / size)
        slopes.append(slope / size)
    basis = np.array(values)
    return basis, basis @ np.array(slopes).T


class Line:
    """The Langevin equation for one potential.

    Attributes:
        grid: Nodes in x.
        basis: Weighted polynomials at the nodes, see `polynomials`.
        derivative: Matrix of d/dx in the basis.
        n_hermite: Number of Hermite polynomials in v.
    """

    def __init__(
        self,
        potential: Function,
        reach: float,
        degree: int = 60,
        n_hermite: int = 200,
    ) -> None:
        """Prepare the basis.

        Args:
            potential: The function U.
            reach: The grid covers [-reach, reach].
            degree: Largest degree of the polynomials in x.
            n_hermite: Number of Hermite polynomials in v.
        """
        self.grid = np.linspace(-reach, reach, 8001)
        self.basis, self.derivative = polynomials(potential, degree, self.grid)
        self.n_hermite = n_hermite

    def time(self, function: Function, friction: float) -> float:
        """Give the autocorrelation time of f(X).

        Args:
            function: The function f.
            friction: Friction g.

        Returns:
            The integrated autocorrelation time in units of time.
        """
        goal = self.basis @ (function(self.grid) * self.basis[0])
        goal[0] = 0.0
        d = self.derivative
        identity = np.eye(d.shape[0])
        # Eliminate the Hermite coefficients from the last one to the first.
        ratio = np.zeros_like(d)
        for n in range(self.n_hermite, 0, -1):
            block = friction * n * identity
            block = block + np.sqrt(n + 1) * d.T @ ratio
            ratio = np.sqrt(n) * np.linalg.solve(block, d)
        operator = (d.T @ ratio)[1:, 1:]
        answer = np.linalg.solve(operator, goal[1:])
        return float(2 * goal[1:] @ answer / (goal[1:] @ goal[1:]))
