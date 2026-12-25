r"""Table of the posteriors, of what the warm-up finds, and of the cost.

Reads the files bands_*, seeds_*, safe_step_* and price_* in `data` for batches
of 16 data, and writes numbers/posteriors.tex with the macro `\tabposteriors`
and the numbers of the text about these posteriors. The columns are the numbers
N and D, the automatic step h and the condition that limits it, the largest over
the smallest step of ten warm-ups with four chains, the probability p_+ that
such a warm-up exceeds the largest safe step h_+ (`safe_step.py`), its passes
per chain, and the median and the largest measured cost of an effective draw
over all principal directions in passes.
"""

from __future__ import annotations

import pathlib

import numpy as np

import labels
import limits

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIMITS = {"curvature": "curvature", "noise": "noise", "cut": "rare batches"}
N_CHAINS = 4
HEAD = (
    r" & & & \multicolumn{4}{c}{automatic step} & warm-up"
    r" & \multicolumn{2}{c}{cost per ESS} \\",
    r"\cmidrule(lr){4-7}\cmidrule(lr){8-8}\cmidrule(l){9-10}",
    r"Posterior & $N$ & $D$ & $h$ & limit & spread & $p_+$ & passes"
    r" & median & largest \\",
)


def load(kind: str, name: str) -> dict[str, np.ndarray] | None:
    """Load a data file of a posterior, or return None if it is missing."""
    endings = {
        "bands": "_B16_s1",
        "price": "_B16_s1",
        "seeds": "_B16",
        "safe_step": "",
    }
    path = ROOT / "data" / f"{kind}_{name}{endings[kind]}.npz"
    if not path.exists():
        return None
    with np.load(path) as run:
        return dict(run)


def scientific(value: float) -> str:
    """Write a number as 1.2 times a power of ten."""
    mantissa, exponent = f"{value:.1e}".split("e")
    return rf"${mantissa}\cdot10^{{{int(exponent)}}}$"


def two_digits(value: float) -> str:
    """Write a number with two digits, and all digits before the point."""
    if value >= 10:
        return f"{float(f'{value:.2g}'):,.0f}"
    return f"{value:.2g}" if value < 1 else f"{value:.1f}"


def percent(chance: float) -> str:
    """Write a probability in percent, and small ones as a bound."""
    return r"$<0.1\%$" if chance < 0.001 else rf"${100 * chance:.1f}\%$"


def make_row(name: str, text: str) -> list[str] | None:
    """Return the cells of a posterior, or None if it has not run yet."""
    run, seeds = load("bands", name), load("seeds", name)
    if run is None or seeds is None:
        return None
    sizes = seeds["step_sizes"]
    cells = [
        text,
        labels.count(int(run["n_data"])),
        labels.count(int(run["dim"])),
        scientific(float(run["step_size"])),
        LIMITS[str(run["limit"])],
        f"{sizes.max() / sizes.min():.2f}",
    ]
    safe, cost = load("safe_step", name), load("price", name)
    cells.append("--" if safe is None else percent(float(safe["chance_four"])))
    cells.append(two_digits(float(seeds["passes"].mean()) / N_CHAINS))
    if cost is None:
        return [*cells, "--", "--"]
    passes = cost["measured_passes"]
    return [
        *cells,
        two_digits(float(np.median(passes))),
        two_digits(float(passes.max())),
    ]


def text_macros() -> dict[str, str]:
    """Return the numbers of the text on the largest safe step h_+."""
    runs = [load("safe_step", name) for name, _ in labels.ROWS]
    known = [run for run in runs if run is not None]
    seeds = [load("seeds", name) for name, _ in labels.ROWS]
    shares = [
        float(np.median(steps["step_sizes"]) / run["largest_step"])
        for run, steps in zip(runs, seeds, strict=True)
        if run is not None and steps is not None
    ]
    n_above = {
        name: int(run["n_above"])
        for (name, _), run in zip(labels.ROWS, runs, strict=True)
        if run is not None and run["n_above"] > 0
    }
    print("warm-ups with a step above h_+:", n_above)
    return {
        "SafeMost": limits.at_most(
            100 * max(float(run["chance_four"]) for run in known), 1
        ),
        "SafeMostSingle": limits.at_most(
            100 * max(float(run["chance_one"]) for run in known)
        ),
        "SafeWarmUps": str(sum(int(run["n_warm_ups"]) for run in known)),
        "SafeShareLeast": limits.at_least(100 * min(shares)),
        "SafeShareMost": limits.at_most(100 * max(shares)),
    }


def main() -> None:
    """Write the table and the macros."""
    lines = []
    for name, text in labels.ROWS:
        text = text.replace("Normal,", "Gaussian,")
        cells = make_row(name, text)
        if cells is None:
            print(f"{name}: no data")
            continue
        lines.append(" & ".join(cells) + r" \\")
        print("  ".join(cells))
    macros = text_macros()
    output = [
        "% Written by scripts/posteriors_table.py. Do not edit.",
        *(rf"\newcommand{{\{k}}}{{{v}}}" for k, v in macros.items()),
        r"\newcommand{\tabposteriors}{%",
        r"\footnotesize\setlength{\tabcolsep}{3.2pt}%",
        r"\begin{tabular}{@{}lrrrlrrrrr@{}}",
        r"\toprule",
        *HEAD,
        r"\midrule",
        *lines,
        r"\bottomrule",
        r"\end{tabular}}",
    ]
    path = ROOT / "numbers" / "posteriors.tex"
    path.write_text("\n".join(output) + "\n")
    for name, value in macros.items():
        print(name, value)


if __name__ == "__main__":
    main()
