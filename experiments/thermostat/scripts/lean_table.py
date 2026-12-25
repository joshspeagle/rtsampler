r"""Table of the formal statements in the appendix on machine-checked proofs.

Usage: lean_table.py MAP.json

The map has one entry for each statement, with its label, the name of the file,
the number of definitions that a reader has to read, and a short note on
differences from the text. The table contains the entries whose key ``place``
is "paper" or missing. Sentences of the text without a number and statements of
the online appendices have other values. The script writes the macro \\tablean
in numbers/lean_table.tex. The other paper uses a copy of an earlier version.
"""

from __future__ import annotations

import json
import pathlib
import sys

NUMBERS = pathlib.Path(__file__).parents[1] / "numbers"

# Parts of the notes that need mathematical type or a reference.
SYMBOLS = {
    "matrices X_a": "matrices $X_a$",
    "with b = 0": "with $b = 0$",
    "calculation of h": "calculation of $h$",
    "all R batches": "all $R$ batches",
    "at m suffices": r"at $x_\star$ suffices",
    "at x_* suffices": r"at $x_\star$ suffices",
    "row of Table 1": r"row of \cref{tab:models}",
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
    entries = [
        entry for entry in entries if entry.get("place", "paper") == "paper"
    ]
    lines = [
        "% Written by scripts/lean_table.py. Do not edit.",
        r"\newcommand{\tablean}{%",
        r"\begin{tabular}{@{}l@{\hspace{0.26in}}l@{\hspace{0.26in}}r@{\hspace{0.26in}}l@{}}",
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
