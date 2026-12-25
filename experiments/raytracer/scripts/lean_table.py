r"""Table of the formal statements in the appendix on machine-checked proofs.

Usage: lean_table.py MAP.json

The map has one entry for each numbered statement of the paper, with its label,
the name of the file, the number of definitions that a reader has to read, and
a short note on differences from the text. The script writes the macro
\tablean in numbers/lean_table.tex. The other paper uses a copy of this file.
"""

from __future__ import annotations

import json
import pathlib
import sys

NUMBERS = pathlib.Path(__file__).parents[1] / "numbers"

# Parts of the notes that need mathematical type.
SYMBOLS = {
    "X_a": "$X_a$",
    "(b = 0)": "($b = 0$)",
    "h < 2": "$h<2$",
    "all R batches": "all $R$ batches",
    "matrix S for all k": "matrix $S$ for all $k$",
    "at m suffices": "at $m$ suffices",
    "bound on h does not depend on f": "bound on $h$ does not depend on $f$",
    "f in the class": "$f$ in the class",
    "o(h²)": "$o(h^2)$",
    "ϑ₀/h": r"$\vartheta_0/h$",
    "x₀": "$x_0$",
    "1 - min{1, e^{-W}}": r"$1 - \min\{1, e^{-\Delta E}\}$",
    "1 - min{1, e^{-ΔE}}": r"$1 - \min\{1, e^{-\Delta E}\}$",
    "the time τ": r"the time $\tau$",
    "log π": r"$\log\pi$",
}


def typeset(note: str) -> str:
    """Return a note with its symbols in mathematical type."""
    for plain, tex in SYMBOLS.items():
        note = note.replace(plain, tex)
    if not note.isascii():
        raise ValueError(f"symbol without a translation: {note}")
    return note[0].upper() + note[1:] if note[0] != "$" else note


def row(entry: dict[str, object]) -> str:
    """Return one line of the table."""
    name = pathlib.PurePosixPath(str(entry["file"])).stem
    cells = [
        rf"\Cref{{{entry['label']}}}",
        rf"\texttt{{{name}}}",
        str(entry["definitions"]),
        typeset(str(entry["note"])),
    ]
    return " & ".join(cells) + r" \\"


def main() -> None:
    """Write the macro."""
    source = pathlib.Path(sys.argv[1])
    entries = json.loads(source.read_text(encoding="utf-8"))
    lines = [
        "% Written by scripts/lean_table.py. Do not edit.",
        r"\newcommand{\tablean}{%",
        r"\begin{tabular}{@{}llr>{\raggedright\arraybackslash}p{0.47\textwidth}@{}}",
        r"\toprule",
        r"Statement & File & Definitions & Differences from the text \\",
        r"\midrule",
        *(row(entry) for entry in entries),
        r"\bottomrule",
        r"\end{tabular}}",
        "",
    ]
    target = NUMBERS / "lean_table.tex"
    target.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"{len(entries)} statements in {target.name}")


if __name__ == "__main__":
    main()
