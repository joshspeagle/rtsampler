r"""Check of the typed references from the paper to its two online appendices.

Usage: check_references.py PROOFS.aux FURTHER.aux

The paper is built without the online appendices, so that their numbers are
typed in its sources, for example "Section S7". The script reads the types and
numbers of all labels from the .aux files of the appendices and tests that

1. every typed number exists and has the type that the text names, and that it
   belongs to the online appendix that its sentence names,
2. the sections of Online Appendix 1 prove all numbered statements of the paper
   in the order of the paper,
3. every section number in Appendix A belongs to the statement that the text
   names together with it.

A section proves a statement if its source says "We prove \cref{C-...}". The
script lists all references that it has found, and its exit code is one if a
test fails.
"""

from __future__ import annotations

from collections.abc import Iterator
import dataclasses
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).parents[1]
PAPER = ROOT / "paper"
PROOFS = ROOT / "supplement" / "proofs.tex"
GUIDE = PAPER / "appendix" / "A_proofs.tex"

# Types of labels in an .aux file that a word of the text can stand for.
TYPES = {
    "Section": ("section", "subsection"),
    "Theorem": ("theorem",),
    "Proposition": ("proposition",),
    "Lemma": ("lemma",),
    "Table": ("table",),
    "Figure": ("figure",),
    "Equation": ("equation",),
}
NUMBER = r"S\d+(?:\.\d+)*"
REFERENCE = re.compile(
    rf"\b({'|'.join(TYPES)})s?[~\s]+"
    rf"({NUMBER}(?:(?:,|,?[~\s]+(?:and|to))[~\s]+{NUMBER})*)"
)
APPENDIX = re.compile(r"Online Appendix[~\s]+(\d+)")
STATEMENT = re.compile(r"\b(?:thm|prop):[\w-]+")

# Number and appendix of every label, for each type.
Numbers = dict[str, dict[str, int]]


@dataclasses.dataclass(frozen=True)
class Section:
    """A section of Online Appendix 1 and the statement that it proves."""

    title: str
    label: str
    statement: str | None


@dataclasses.dataclass(frozen=True)
class Reference:
    """Typed numbers in the text, with their sentence and paragraph."""

    word: str
    numbers: str
    before: str  # Beginning of the sentence, up to the reference.
    sentence: str
    after: str  # Rest of the paragraph, from the reference on.
    paragraph: str

    def expand(self) -> list[str]:
        """Return all numbers of a list such as "S4, S6 to S8 and S10"."""
        found: list[str] = []
        for part in re.split(r",?[~\s]+and[~\s]+|,[~\s]+", self.numbers):
            ends = re.findall(NUMBER, part)
            if len(ends) == 2:
                first, last = (int(end[1:]) for end in ends)
                ends = [f"S{k}" for k in range(first, last + 1)]
            found += ends
        return found


def read_source(path: pathlib.Path) -> str:
    """Return a source without its comments."""
    return re.sub(r"(?<!\\)%.*", "", path.read_text(encoding="utf-8"))


def read_document(main_file: pathlib.Path) -> str:
    """Return a main file together with the files that it reads."""

    def insert(match: re.Match[str]) -> str:
        return read_source(main_file.parent / f"{match[1]}.tex")

    return re.sub(r"\\input\{([^}]*)\}", insert, read_source(main_file))


def read_labels(path: pathlib.Path) -> dict[str, tuple[str, str]]:
    """Return the type and the number of every label in an .aux file."""
    entry = r"\\newlabel\{([^}]+)@cref\}\{\{\[(\w+)\](?:\[[^]]*\]){2}([^}]*)\}"
    found = re.findall(entry, path.read_text(encoding="utf-8"))
    return {label: (kind, number) for label, kind, number in found}


def read_sections(document: str) -> list[Section]:
    """Return the sections of Online Appendix 1 in the order of its sources."""
    parts = re.split(r"\\section\{(.*)\}\\label\{([^}]*)\}", document)[1:]
    sections = []
    titles, names, texts = parts[::3], parts[1::3], parts[2::3]
    for title, label, text in zip(titles, names, texts, strict=True):
        proved = re.search(r"We prove \\cref\{C-([^}]*)\}", text)
        sections.append(Section(title, label, proved[1] if proved else None))
    return sections


def find_references(text: str) -> Iterator[Reference]:
    """Find all typed numbers of the online appendices in a source."""
    for paragraph in re.split(r"\n\s*\n", text):
        ends = [match.end() for match in re.finditer(r"[.?!]\s+", paragraph)]
        for match in REFERENCE.finditer(paragraph):
            first = max((k for k in ends if k <= match.start()), default=0)
            last = min((k for k in ends if k >= match.end()), default=None)
            yield Reference(
                word=match[1],
                numbers=match[2],
                before=paragraph[first : match.start()],
                sentence=paragraph[first:last],
                after=paragraph[match.end() :],
                paragraph=paragraph,
            )


def check_sections(
    sections: list[Section], labels: dict[str, tuple[str, str]], paper: str
) -> list[str]:
    """Compare Online Appendix 1 with its .aux file and with the paper.

    Args:
        sections: Sections in the order of the sources.
        labels: Type and number of every label in the .aux file.
        paper: Text of the paper.

    Returns:
        A message for every difference.
    """
    problems = []
    for k, section in enumerate(sections, start=1):
        _, number = labels.get(section.label, ("", "missing"))
        if number != f"S{k}":
            problems.append(
                f"{section.label} is S{k} in the sources, but {number} in the"
                " .aux file, which may be out of date"
            )
    stated = re.findall(r"\\label\{((?:thm|prop):[^}]*)\}", paper)
    proved = [section.statement for section in sections if section.statement]
    if not stated or stated != proved:
        problems.append(f"the paper states {stated}, but S1 ff. prove {proved}")
    return problems


def check_number(reference: Reference, numbers: Numbers) -> list[str]:
    """Test that the numbers of a reference exist in the right appendix."""
    found = reference.expand()
    if not found:
        return [f"{reference.numbers} is an empty range"]
    named = {int(k) for k in APPENDIX.findall(reference.sentence)}
    problems = []
    for number in found:
        homes = {
            numbers[kind][number]
            for kind in TYPES[reference.word]
            if number in numbers.get(kind, {})
        }
        if not homes:
            problems.append(f"there is no {reference.word} {number}")
        elif named and not homes & named:
            problems.append(f"{number} is in Online Appendix {homes.pop()}")
    return problems


def check_guide(
    reference: Reference, sections: dict[str, Section]
) -> list[str]:
    """Test that a section number in Appendix A fits the text around it.

    A single number belongs to the last statement before it in the sentence,
    or else to the next one in the paragraph. If there is none, the section
    must prove no statement of the paper, and the paragraph must contain a word
    of its title. A range must contain all sections that prove a statement.

    Args:
        reference: The reference with its context.
        sections: Sections of Online Appendix 1 by number.

    Returns:
        A message for every difference.
    """
    found = reference.expand()
    unknown = [number for number in found if number not in sections]
    if reference.word != "Section" or unknown:
        return [f"{reference.numbers} is no section of Online Appendix 1"]
    if len(found) > 1:
        left_out = [
            number
            for number, section in sections.items()
            if section.statement and number not in found
        ]
        return [f"the range leaves out {left_out}"] if left_out else []
    section = sections[found[0]]
    before = STATEMENT.findall(reference.before)
    after = STATEMENT.findall(reference.after)
    named = before[-1] if before else after[0] if after else None
    if named != section.statement:
        return [
            f"the text names {named or 'no statement'}, but {found[0]} proves"
            f" {section.statement or 'no statement'}"
        ]
    words = re.findall(r"\w{4,}", section.title.lower())
    if named is None and not any(
        re.search(rf"\b{word}\b", reference.paragraph.lower()) for word in words
    ):
        return [f'the paragraph does not mention "{section.title}"']
    return []


def main() -> None:
    """Run all tests and print the references."""
    labels = [read_labels(pathlib.Path(name)) for name in sys.argv[1:3]]
    numbers: Numbers = {}
    for appendix, entries in enumerate(labels, start=1):
        for kind, number in entries.values():
            numbers.setdefault(kind, {})[number] = appendix
    sections = read_sections(read_document(PROOFS))
    by_number = {f"S{k}": item for k, item in enumerate(sections, start=1)}

    problems = check_sections(
        sections, labels[0], read_document(PAPER / "main.tex")
    )
    counts = {"numbers": 0, "appendices": 0, "guide": 0}
    for path in sorted(PAPER.rglob("*.tex")):
        text = read_source(path)
        found = []
        for appendix in APPENDIX.findall(text):
            counts["appendices"] += 1
            if appendix not in ("1", "2"):
                found.append(f"there is no Online Appendix {appendix}")
        for number in re.findall(rf"\b{NUMBER}\b", REFERENCE.sub("", text)):
            found.append(f"{number} stands without its type")
        for reference in find_references(text):
            counts["numbers"] += 1
            errors = check_number(reference, numbers)
            if path == GUIDE:
                counts["guide"] += 1
                errors = errors or check_guide(reference, by_number)
            found += errors
            place = f"{reference.word} {reference.numbers.replace('~', ' ')}"
            section = by_number.get(reference.numbers)
            proved = section.statement or section.title if section else "-"
            print(f"{path.name}: {place}: {proved}")
        problems += [f"{path.name}: {message}" for message in found]

    if not counts["guide"]:
        problems.append("Appendix A contains no typed number")
    print(
        f"{len(sections)} sections, {counts['numbers']} typed references"
        f" ({counts['guide']} in Appendix A), {counts['appendices']} mentions"
        f" of an online appendix, {len(problems)} problems"
    )
    for problem in problems:
        print(f"PROBLEM: {problem}")
    sys.exit(bool(problems))


if __name__ == "__main__":
    main()
