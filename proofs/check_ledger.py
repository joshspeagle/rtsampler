"""Checks that the two ledgers match the papers and the proof files.

Every labelled statement of a paper has exactly one row in its ledger, and every Lean theorem
or SymPy test that a row names exists. Both ledgers also have rows for the algorithms.
Their rows stand in printed order and begin with the printed number, and every name in
``\\lean{...}`` in the LaTeX files of these papers exists. A name with the remark "(definition)"
behind it must be a Lean definition or structure. The first part of a name `Module.name` is the
key of a file: lean/modules.tsv lists the file for each key, and a file that is not listed there
has its own name as its key. Every Lean file is reached by the imports of RTS.lean, which the
axiom audit reads. No Lean name listed in lean/names.txt has disappeared, which catches a module
that was overwritten by mistake. After a deliberate removal or a new module, run this script with
--update-names and read what it prints.
"""

import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
PAPERS = HERE.parent / "papers"
PARTS = ("paper/main.tex", "supplement/supplement.tex")
# Every ledger with the documents whose statements it lists. If a paper moves, change it here.
LEDGERS = {
    "LEDGER_thermostat.md": [PAPERS / "thermostat" / part for part in PARTS],
    "LEDGER_raytracer.md": [PAPERS / "raytracer" / part for part in PARTS],
}
NAMES = HERE / "lean" / "names.txt"
MODULES = HERE / "lean" / "modules.tsv"
DECLARATION = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected )*"
                         r"(?:theorem|lemma|def|structure|abbrev|class|inductive)\s+(\S+)", re.M)
KINDS = ("theorem|lemma|proposition|corollary|result|definition|assumption|"
         "conjecture|hypothesis")
ANY = "theorem|lemma|def|structure|abbrev|class|inductive"


def paper_labels(path: pathlib.Path, root: pathlib.Path, algorithms: bool = False) -> list[str]:
    """Lists statement labels in reading order, following \\input relative to the folder ``root``."""
    text = re.sub(r"(?<!\\)%.*", "", path.read_text(encoding="utf8"))
    pattern = (r"\\(?:input|include)\{([^}]+)\}|\\begin\{(?:" + KINDS + r")\}"
               r"(?:\[(?:[^\[\]]|\[[^\]]*\])*\])?\s*(?:\\label\{([^}]+)\})?")
    if algorithms:  # the label follows the caption
        pattern += r"|\\begin\{algorithm\}(?:(?!\\label|\\end\{algorithm\})[\s\S])*(?:\\label\{([^}]+)\})?"
    out = []
    for match in re.finditer(pattern, text):
        if match[1]:
            child = root / (match[1].removesuffix(".tex") + ".tex")
            if child.exists():
                out += paper_labels(child, root, algorithms)
        else:
            out.append(match[2] or algorithms and match[3] or f"unlabelled statement in {path.name}")
    return out


def printed_numbers(documents: list[list[str]]) -> dict[str, int]:
    """Printed numbers of the statements of a paper and its two online appendices.

    The algorithms have a counter of their own, and the second appendix continues the first.
    """
    paper, *appendices = documents
    lists = [[x for x in paper if x.startswith("alg:")], [x for x in paper if not x.startswith("alg:")], sum(appendices, [])]
    return {label: i for labels in lists for i, label in enumerate(labels, 1)}


def quoted_names(path: pathlib.Path, root: pathlib.Path) -> set[str]:
    """Names in ``\\lean{...}`` in a LaTeX file and in the files that it reads, except the placeholder."""
    text = re.sub(r"(?<!\\)%.*", "", path.read_text(encoding="utf8"))
    out = {name.replace("\\_", "_") for name in re.findall(r"\\lean\{([^}]+)\}", text)}
    for child in re.findall(r"\\(?:input|include)\{([^}]+)\}", text):
        if (file := root / (child.removesuffix(".tex") + ".tex")).exists():
            out |= quoted_names(file, root)
    return out - {"Module.theorem"}


def bare(name: str) -> str:
    """Removes the universe parameters of a Lean name, so ``value.{u}`` becomes ``value``."""
    return name.split(".{")[0].rstrip(".")


def theorems(text: str, kinds: str = "theorem", whole: bool = False) -> set[str]:
    """Names of the theorems in a Lean file, relative to the outer namespace (``RTS.Name``) or whole.

    A theorem ``mean`` inside a nested ``namespace Pair`` is listed as ``Pair.mean``.
    ``kinds`` is a pattern for the declarations to list, for example ``def|structure``.
    """
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), text, flags=re.S)
    first = re.search(r"^namespace\s+(\S+)", text, re.M)
    base = first[1] + "." if first and not whole else ""
    out, stack = set(), []
    for line in text.splitlines():
        if match := re.match(r"(?:noncomputable )?(namespace|section)\b\s*(\S*)", line):
            stack.append(match[2] if match[1] == "namespace" else "")
        elif re.match(r"end\b", line) and stack:
            stack.pop()
        elif match := re.match(r"(?:@\[[^\]]*\]\s*)?(?:noncomputable |protected )*(?:" + kinds + r")\s+([^\s:({\[]+)", line):
            full = ".".join([part for part in stack if part] + [bare(match[1])])
            out.add(full.removeprefix(base) if full.startswith(base) else re.sub(r"^RTS\.(?:Paper\.)?\w+\.", "", full))
    return out


def lean_files() -> tuple[dict[str, pathlib.Path], list[str]]:
    """Files of the archive by their keys, and the problems with keys and imports.

    ``RTS/<Topic>.lean`` only imports the files of a topic, so it has no key. The same is true of every
    file that stands beside a folder of the same name. A file is audited if the imports of ``RTS.lean`` lead to it.
    """
    root = HERE / "lean"
    files = {".".join(p.relative_to(root).with_suffix("").parts): p for p in (root / "RTS").rglob("*.lean")}
    listed = dict(line.split("\t")[:2] for line in MODULES.read_text(encoding="utf8").splitlines() if line)
    former = {path: key for key, path in listed.items()}
    problems = [f"in modules.tsv, but there is no such file: {path}" for path in former if path not in files]
    index = {m for m, p in files.items() if m.count(".") == 1 or p.with_suffix("").is_dir()}
    keys = {m: former.get(m, m.rsplit(".", 1)[1]) for m in files if m not in index}
    lower = [k.lower() for k in keys.values()]
    problems += [f"two files have the key {k}" for k in sorted(set(lower)) if lower.count(k) > 1]
    problems += [f"declarations in the index file {m}" for m, p in files.items()
                 if m in index and DECLARATION.search(p.read_text(encoding="utf8"))]
    imports = {m: re.findall(r"^import (RTS[\w.]*)", p.read_text(encoding="utf8"), re.M)
               for m, p in (files | {"RTS": root / "RTS.lean"}).items()}
    reached, todo = set(), ["RTS"]
    while todo:
        if (m := todo.pop()) not in reached:
            reached.add(m)
            todo += imports.get(m, [])
    problems += [f"not reached from RTS.lean, so not audited: {m}" for m in sorted(files) if m not in reached]
    problems += [f"an import without a file: {m}" for m in sorted(reached - set(files) - {"RTS"})]
    return {key: files[m] for m, key in keys.items()}, problems


def update_names(found: set[str]) -> None:
    """Rewrites names.txt and prints every name that it drops."""
    old = set(NAMES.read_text(encoding="utf8").split()) if NAMES.exists() else set()
    for name in sorted(old - found):
        print(f"dropped: {name}")
    print(f"{len(found - old)} names added, {len(old - found)} dropped, {len(found)} in total")
    NAMES.write_text("\n".join(sorted(found)) + "\n", encoding="utf8", newline="\n")


def check(name: str, documents: list[pathlib.Path], lean: dict[str, str], paths: dict[str, pathlib.Path],
          sympy: str) -> tuple[list[str], str]:
    """Compares one ledger with its documents and with the proof files. Returns the problems and a summary."""
    missing = [p for p in [HERE / name, *documents] if not p.exists()]
    if missing:
        return [f"{name}: there is no file {p}" for p in missing], ""
    ledger = (HERE / name).read_text(encoding="utf8")
    rows = re.findall(r"^\| `([a-z]+:[^`]+)` \|", ledger, re.M)
    labels = [paper_labels(p, p.parent, len(documents) > 1) for p in documents]
    paper = sum(labels, [])
    problems = [f"in the paper, not in the ledger: {x}" for x in paper if x not in rows]
    problems += [f"in the ledger, not in the paper: {x}" for x in rows if x not in paper]
    problems += [f"listed twice: {x}" for x in set(rows) if rows.count(x) > 1]

    named = re.findall(r"`([A-Z]\w+)\.([\w.]+)`( \(definition\))?", ledger)
    known = {(module, bool(mark)): theorems(lean.get(module, ""), "def|abbrev|structure|inductive" if mark else "theorem")
             for module, _, mark in named}
    problems += [f"no Lean {'definition' if mark else 'theorem'} {module}.{name}"
                 for module, name, mark in named if name not in known[module, bool(mark)]]
    tests = re.findall(r"`(test_\w+)`", ledger)
    problems += [f"no SymPy test {t}" for t in tests if f"def {t}(" not in sympy]
    quoted = set()
    if len(documents) > 1:
        printed = printed_numbers(labels)
        first = re.findall(r"^\| `([a-z]+:[^`]+)` \| (?:[A-Z][a-z]+ |S)(\d+)[,.] ", ledger, re.M)
        problems += [f"not the printed number: {x}" for x in rows if x in printed and (x, str(printed[x])) not in first]
        problems += ["the rows are not in printed order"] if rows != paper and sorted(rows) == sorted(paper) else []
        quoted = set().union(*(quoted_names(p, p.parent) for p in documents))
        whole = {x for key, p in paths.items() if p.parts[-3] == "Paper" for x in theorems(lean[key], ANY, True)}
        for x in sorted(quoted):
            module, _, rest = x.partition(".")
            if not (x in whole if module == "RTS" else rest in theorems(lean.get(module, ""), ANY)):
                problems.append(f"no Lean name for \\lean{{{x}}}")
    if not (paper and named and (quoted if len(documents) > 1 else tests)):
        problems.append("nothing was checked")
    counts = len(paper), len({n[:2] for n in named if not n[2]}), len(set(tests)), len(quoted)
    return [f"{name}: {x}" for x in problems], (f"{name}: %d statements, %d Lean theorems, %d SymPy tests "
                                                "and %d Lean names in the text cross-checked" % counts)


def main() -> int:
    paths, problems = lean_files()
    lean = {key: p.read_text(encoding="utf8") for key, p in paths.items()}
    sympy = "".join(p.read_text(encoding="utf8") for p in (HERE / "sympy").glob("test_*.py"))
    summaries = []
    for name, documents in LEDGERS.items():
        trouble, summary = check(name, documents, lean, paths, sympy)
        problems += trouble
        summaries.append(summary)
    found = {f"{m}.{bare(name)}" for m, text in lean.items() for name in DECLARATION.findall(text)}
    if "--update-names" in sys.argv:
        update_names(found)
    listed = set(NAMES.read_text(encoding="utf8").split())
    problems += [f"a Lean name has disappeared: {x}" for x in sorted(listed - found)]
    if not listed:
        problems.append("nothing was checked: names.txt is empty")
    print("\n".join(problems or summaries))
    return bool(problems)


if __name__ == "__main__":
    sys.exit(main())
