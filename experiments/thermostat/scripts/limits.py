"""Numbers that the text uses as limits, rounded to the safe side."""

from __future__ import annotations

import math


def at_most(value: float, decimals: int = 0) -> str:
    """Write a number rounded up, for a limit that no value exceeds."""
    scale = 10**decimals
    return f"{math.ceil(value * scale) / scale:.{decimals}f}"


def at_least(value: float, decimals: int = 0) -> str:
    """Write a number rounded down, for a limit that no value falls below."""
    scale = 10**decimals
    return f"{math.floor(value * scale) / scale:.{decimals}f}"
