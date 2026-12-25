"""Numbers with uncertainties, and the number macros of a figure."""

from __future__ import annotations

from collections.abc import Mapping
import math
import pathlib

NUMBERS = pathlib.Path(__file__).resolve().parent.parent / "numbers"


def uncertain(value: float, error: float) -> str:
    """Write a value with its standard error, as in 1.007(4).

    The bracket holds the error in units of the last digit of the value. It has
    two digits if the first one is a 1, and otherwise one digit.

    Args:
        value: The number.
        error: Its standard error, positive.

    Returns:
        The text.

    Raises:
        ValueError: If the error is not a positive finite number.
    """
    if not 0 < error < math.inf:
        raise ValueError(f"need a positive finite error: {error=}")
    decimals = -math.floor(math.log10(error))
    if round(error * 10**decimals) == 1:
        decimals += 1
    if decimals > 0:
        bracket = round(error * 10**decimals)
        return f"{value:.{decimals}f}({bracket})"
    unit = 10**-decimals
    return f"{round(value / unit) * unit:d}({round(error / unit) * unit:d})"


def at_most(value: float, decimals: int = 0) -> str:
    """Write a number rounded up, for a limit that no value exceeds."""
    return f"{math.ceil(value * 10**decimals) / 10**decimals:.{decimals}f}"


def at_least(value: float, decimals: int = 0) -> str:
    """Write a number rounded down, for a limit that no value falls below."""
    return f"{math.floor(value * 10**decimals) / 10**decimals:.{decimals}f}"


def write(name: str, macros: Mapping[str, str]) -> None:
    r"""Write numbers/NAME.tex with one \newcommand for each number.

    Args:
        name: Name of the figure, for example "exact_gradients". The macros
            begin with its camel-case form, here "ExactGradients".
        macros: Rest of the name of each macro and its value.

    Raises:
        ValueError: If a macro name contains other characters than letters.
    """
    prefix = name.title().replace("_", "")
    lines = [f"% Written by scripts/{name}.py from the stored data."]
    for suffix, value in macros.items():
        macro = prefix + suffix
        if not (macro.isascii() and macro.isalpha()):
            raise ValueError(f"a macro name needs letters only: {macro}")
        lines.append(f"\\newcommand{{\\{macro}}}{{{value}}}")
    NUMBERS.mkdir(exist_ok=True)
    text = "\n".join(lines) + "\n"
    (NUMBERS / f"{name}.tex").write_text(text, encoding="utf-8")
