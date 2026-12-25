"""Known autocorrelation times next to the runs of the normal target.

Where the exact chain in four numbers was run (`reduced_chain.py`), it gives the
times at the dimension of the runs with a small error. At stronger friction the
limit of many dimensions at the same step takes its place.
"""

from __future__ import annotations

import pathlib

import numpy as np
import numpy.typing as npt

Array = npt.NDArray[np.float64]


def known_times(data: pathlib.Path) -> tuple[Array, Array]:
    """Read the known times for the runs in strong_noise_normal.npz.

    Args:
        data: Folder of the stored data.

    Returns:
        The times of x_1, x_1^2 and |x|^2 in units of time and their standard
        errors, both with the shape (n_frictions, 3).
    """
    with np.load(data / "strong_noise_normal.npz") as stored:
        frictions, dim = stored["noise_friction"], int(stored["dim"][0])
        known = stored["finite_step"].copy()
    error = np.zeros_like(known)
    with np.load(data / "strong_noise_reference.npz") as stored:
        exact = dict(stored)
    for row in np.flatnonzero(exact["dim"] == dim):
        place = np.flatnonzero(frictions == exact["friction"][row])
        for column, name in enumerate(("first", "square", "radius")):
            known[place, column], error[place, column] = exact[name][row]
    return known, error
