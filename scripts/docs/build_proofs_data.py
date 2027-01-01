# SPDX-License-Identifier: MIT
"""Generate docs pages and Explorer JSON directly from the proof archive.

Reads canonical data from ``proofs/``, ``proofs/lean/``, ``proofs/sympy/``,
and ``papers/*/supplement/proofs/*.tex`` so the MkDocs site cannot drift from
the Lean 4 library or statement ledgers.
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import asdict
from dataclasses import dataclass
import json
import pathlib
import re
import sys

GITHUB_BLOB = "https://github.com/joshspeagle/rtsampler/blob/main"
DOCS_BASE = "https://joshspeagle.com/rtsampler"

PAPER1_MAIN_FILES = [
    ("Algorithm", "algorithm", "alg:raytracer", "02_step.tex"),
    ("Step", "step", "prop:step", "02_step.tex"),
    ("WeakNoise", "weak-noise", "thm:weak", "03_weak_noise.tex"),
    ("OtherSamplers", "other-samplers", "prop:others", "04_other_samplers.tex"),
    ("StrongNoise", "strong-noise", "thm:strong", "05_strong_noise.tex"),
    ("Times", "times", "prop:times", "06_times.tex"),
    ("Refreshes", "refreshes", "prop:refreshes", "07_refreshes.tex"),
    ("Floor", "floor", "thm:floor", "08_floor.tex"),
    (
        "Temperatures",
        "temperatures",
        "prop:temperatures",
        "09_temperatures.tex",
    ),
    ("Collapse", "collapse", "thm:collapse", "10_collapse.tex"),
    (
        "NoiseByPosition",
        "noise-by-position",
        "prop:position",
        "14_position.tex",
    ),
    ("Test", "test", "thm:test", "11_test.tex"),
    ("BatchTest", "batch-test", "prop:batch-test", "12_batch_test.tex"),
]

PAPER1_APPENDIX_FILES = [
    "LongRuns",
    "RefreshCorrelations",
    "FullRefreshes",
    "StartAtMode",
    "StepBias",
    "UnboundedNoise",
]

PAPER2_MAIN_FILES = [
    ("Algorithm", "algorithm", "alg:thermostat", "04_halves.tex"),
    ("OneFriction", "one-friction", "prop:one-friction", "02_one_friction.tex"),
    ("Refresh", "refresh", "prop:refresh", "03_refresh.tex"),
    ("Halves", "halves", "prop:halves", "04_halves.tex"),
    ("Bias", "bias", "thm:bias", "05_bias.tex"),
    ("Epochs", "epochs", "prop:epochs", "07_epochs.tex"),
    ("StepRule", "step-rule", "thm:rule", ""),
    ("AutomaticStep", "automatic-step", "thm:automatic", "08_automatic.tex"),
    ("ManyData", "many-data", "thm:many", "09_many_data.tex"),
    ("Price", "price", "thm:price", "10_price.tex"),
    ("Cost", "cost", "thm:cost", "11_cost.tex"),
    ("Coefficient", "coefficient", "thm:coefficient", "05_bias.tex"),
]

PAPER2_APPENDIX_FILES = [
    "SkewedErrors",
    "Table",
    "OneParameter",
    "WarmUpRisk",
    "AutomaticStepExample",
]

# Verified Python implementations paired with main-paper Lean wrappers.
_CODE_LINKS: dict[tuple[int, str], tuple[str, str]] = {
    (1, "Algorithm"): (
        "src/rtsampler/steps.py",
        "steps.ray / steps.trajectory",
    ),
    (1, "Step"): ("src/rtsampler/kicks.py", "kicks.kick"),
    (1, "WeakNoise"): ("src/rtsampler/laws.py", "laws.noise_excess"),
    (1, "OtherSamplers"): ("src/rtsampler/laws.py", "laws.hmc_variance"),
    (1, "StrongNoise"): ("src/rtsampler/laws.py", "laws.ray_variance"),
    (1, "Times"): ("src/rtsampler/laws.py", "laws.autocorrelation_times"),
    (1, "Refreshes"): ("src/rtsampler/laws.py", "laws.refresh_angle"),
    (1, "Floor"): ("src/rtsampler/laws.py", "laws.energy_profile"),
    (1, "Temperatures"): ("src/rtsampler/laws.py", "laws.temperature"),
    (1, "Collapse"): ("src/rtsampler/raytrace.py", "raytrace.sample"),
    (1, "Test"): ("src/rtsampler/raytrace.py", "raytrace.sample_tested"),
    (1, "BatchTest"): ("src/rtsampler/whitening.py", "whitening.whiten"),
    (2, "Algorithm"): ("src/rtsampler/steps.py", "steps.directional"),
    (2, "OneFriction"): ("src/rtsampler/baselines.py", "baselines.sghmc"),
    (2, "Refresh"): ("src/rtsampler/kicks.py", "kicks.partial_refresh"),
    (2, "Halves"): ("src/rtsampler/kicks.py", "kicks.damping_weights"),
    (2, "StepRule"): ("src/rtsampler/laws.py", "laws.thermostat_variance"),
    (2, "AutomaticStep"): (
        "src/rtsampler/directional.py",
        "directional.largest_step",
    ),
    (2, "ManyData"): ("src/rtsampler/directional.py", "directional.sample"),
    (2, "Cost"): ("src/rtsampler/directional.py", "directional.warm_up"),
}

# Curated figure plates paired with headline Lean wrappers.
_FIGURE_LINKS: dict[tuple[int, str], tuple[str, str]] = {
    (1, "Step"): (
        "paper1/ray_geometry.png",
        "Geometry of one constant-speed step and hyperbolic turn on the "
        "velocity sphere.",
    ),
    (1, "Algorithm"): (
        "paper1/mechanism.png",
        "Implicit velocity friction from isotropic gradient noise across "
        "constant-speed trajectories.",
    ),
    (1, "WeakNoise"): (
        "paper1/weak_noise.png",
        "Leading weak-noise tempering shift compared with the analytical "
        "expansion.",
    ),
    (1, "StrongNoise"): (
        "paper1/strong_noise.png",
        "Strong-noise convergence toward kinetic Langevin dynamics.",
    ),
    (1, "Temperatures"): (
        "paper1/directions.png",
        "Per-direction stationary temperatures under anisotropic gradient "
        "noise.",
    ),
    (1, "Collapse"): (
        "paper1/collapse_mechanism.png",
        "Mechanism of subspace collapse when noise acts only on a "
        "low-dimensional subspace.",
    ),
    (2, "OneFriction"): (
        "paper2/scalar_vs_directional.png",
        "Scalar friction preserves the average variance while distorting "
        "individual directions.",
    ),
    (2, "Halves"): (
        "paper2/two_halves_mechanism.png",
        "Split-batch cross-fitting cancels isotropic Jensen heating using "
        "two halves of each mini-batch.",
    ),
    (2, "Bias"): (
        "paper2/prekick_skew_mechanism.png",
        "Pre-kick directional damping avoids the second-order skewness shift "
        "of same-batch post-kick damping.",
    ),
    (2, "AutomaticStep"): (
        "paper2/step_constraints.png",
        "The three measured constraints that determine the automatic step "
        "size in Algorithm 2.",
    ),
    (2, "ManyData"): (
        "paper2/bands.png",
        "Empirical coordinate variance ratios inside the certified "
        "theoretical band across eleven posteriors.",
    ),
    (2, "Cost"): (
        "paper2/race.png",
        "Effective-sample gradient cost comparison across mini-batch "
        "samplers.",
    ),
}

# Zero-argument LaTeX macros from macros_common.tex and paper/supp macros.
_ZERO_ARG_MACROS: dict[str, str] = {
    r"\E": r"\mathbb{E}",
    r"\R": r"\mathbb{R}",
    r"\N": r"\mathbb{N}",
    r"\Prob": r"\mathbb{P}",
    r"\Normal": r"\mathcal{N}",
    r"\Unif": r"\mathrm{Unif}",
    r"\dd": r"\mathrm{d}",
    r"\cpi": r"\pi",
    r"\Var": r"\operatorname{Var}",
    r"\Cov": r"\operatorname{Cov}",
    r"\tr": r"\operatorname{tr}",
    r"\diag": r"\operatorname{diag}",
    r"\artanh": r"\operatorname{artanh}",
    r"\gr": r"\gamma_r",
    r"\gn": r"\gamma_n",
    r"\Lang": r"\mathcal{L}",
    r"\GenRay": r"\mathcal{G}",
    r"\zh": r"z_h",
    r"\PhaseSpace": r"\mathcal{M}",
    r"\PhaseM": r"\mathcal{M}",
    r"\NoisySub": r"\mathcal{S}",
    r"\SubS": r"\mathcal{S}",
    r"\PNoisy": r"P_{\mathcal{S}}",
    r"\DeltaE": r"\Delta E",
    r"\dE": r"\Delta E",
    r"\cD": r"c_D",
    r"\Sph": r"\mathbb{S}^{D-1}",
    r"\xstar": r"x_\star",
    r"\postmean": r"\mu",
    r"\uhat": r"\hat{u}",
    r"\zbar": r"\bar{\zeta}",
    r"\That": r"\hat{T}",
    r"\cost": r"\mathrm{cost}",
    r"\Turn": r"\mathsf{T}",
    r"\Rflip": r"\mathsf{R}",
    r"\flow": r"\Phi",
    r"\Smooth": r"\mathcal{S}",
}

_FORBIDDEN_MACROS = (
    r"\RoleHead",
    r"\IntuitionHead",
    r"\MirrorHead",
    r"\ArchitectureHead",
    r"\leancorr",
    r"\cD",
    r"\gn",
    r"\gr",
    r"\zh",
    r"\PhaseSpace",
    r"\NoisySub",
    r"\PNoisy",
    r"\xstar",
    r"\postmean",
    r"\Lang",
    r"\GenRay",
    r"\zbar",
    r"\uhat",
    r"\That",
    r"\Turn",
    r"\Rflip",
    r"\Smooth",
    r"\Cref",
    r"\cref",
    r"\eqref",
    r"\citep",
    r"\citealp",
    r"\citet",
    r"\lean{",
    r"\leanfile{",
    r"\DeltaE",
    r"\PhaseM",
    r"\SubS",
    r"\dE",
    r"\Normal",
    r"\Unif",
    r"\artanh",
    r"\Prob",
    r"\cpi",
)

_REF_NAMES: dict[str, str] = {
    "M-prop:step": "Paper 1 Prop. 1",
    "M-alg:raytracer": "Paper 1 Alg. 1",
    "M-thm:weak": "Paper 1 Thm. 2",
    "M-prop:others": "Paper 1 Prop. 3",
    "M-thm:strong": "Paper 1 Thm. 4",
    "M-prop:times": "Paper 1 Prop. 5",
    "M-prop:refreshes": "Paper 1 Prop. 6",
    "M-thm:floor": "Paper 1 Thm. 7",
    "M-prop:temperatures": "Paper 1 Prop. 8",
    "M-thm:collapse": "Paper 1 Thm. 9",
    "M-prop:position": "Paper 1 Prop. 10",
    "M-thm:test": "Paper 1 Thm. 11",
    "M-prop:batch-test": "Paper 1 Prop. 12",
    "M-alg:batches": "Paper 1 Alg. 2",
    "M-prop:one-friction": "Paper 2 Prop. 1",
    "M-prop:refresh": "Paper 2 Prop. 2",
    "M-prop:halves": "Paper 2 Prop. 3",
    "M-alg:thermostat": "Paper 2 Alg. 1",
    "M-thm:bias": "Paper 2 Thm. 4",
    "M-prop:epochs": "Paper 2 Prop. 5",
    "M-thm:rule": "Paper 2 Thm. 6",
    "M-alg:step": "Paper 2 Alg. 2",
    "M-thm:automatic": "Paper 2 Thm. 7",
    "M-thm:many": "Paper 2 Thm. 8",
    "M-thm:price": "Paper 2 Thm. 9",
    "M-thm:cost": "Paper 2 Thm. 10",
    "M-thm:coefficient": "Paper 2 Thm. 11",
    "M-sec:sampler": "Paper 1 Sec. 2",
    "M-sec:motion": "Paper 1 Sec. 2",
    "M-sec:weak": "Paper 1 Sec. 3",
    "M-sec:strong": "Paper 1 Sec. 4",
    "M-sec:price": "Paper 1 Sec. 5",
    "M-sec:directions": "Paper 1 Sec. 6",
    "M-sec:metropolis": "Paper 1 Sec. 7",
    "M-sec:practice": "Paper 1 Sec. 8",
    "M-sec:heating": "Paper 2 Sec. 2",
    "M-sec:thermostat": "Paper 2 Sec. 3",
    "M-sec:bias": "Paper 2 Sec. 4",
    "M-sec:step": "Paper 2 Sec. 5",
    "M-sec:cost": "Paper 2 Sec. 6",
    "M-sec:many": "Paper 2 Sec. 5",
    "M-sec:automatic": "Paper 2 Sec. 5",
    "M-sec:epochs": "Paper 2 Sec. 4",
    "M-sec:cancellation": "Paper 2 Sec. 4",
    "M-sec:relation": "Paper 2 Sec. 3",
    "M-app:rule": "Paper 2 App. A",
    "M-app:bias": "Paper 2 App. B",
    "M-sec:exact-test": "Paper 1 Sec. 7.1",
    "M-sec:refreshes": "Paper 1 Sec. 4.3",
    "M-sec:robust": "Paper 1 Sec. 6",
    "M-sec:warm-up": "Paper 1 Sec. 8",
    "M-tab:models": "Paper 2 Table 1",
    "M-fig:puzzle": "Paper 1 Fig. 1",
    "M-fig:ray-geometry": "Paper 1 Fig. 2",
    "M-fig:mechanism": "Paper 1 Fig. 3",
    "M-fig:weak-noise": "Paper 1 Fig. 4",
    "M-fig:weak": "Paper 1 Fig. 4",
    "M-fig:strong-noise": "Paper 1 Fig. 5",
    "M-fig:strong": "Paper 1 Fig. 5",
    "M-fig:directions": "Paper 1 Fig. 7",
    "M-fig:collapse-mech": "Paper 1 Fig. 8",
    "M-fig:collapse": "Paper 1 Fig. 9",
    "M-fig:robust": "Paper 1 Fig. 10",
    "M-fig:metropolis": "Paper 1 Fig. 11",
    "M-fig:coldstart": "the main-paper cold-start figure",
    "M-fig:average": "Paper 2 Fig. 1",
    "M-fig:scalar-vs-dir": "Paper 2 Fig. 2",
    "M-fig:scalar-vs-directional": "Paper 2 Fig. 2",
    "M-fig:two-halves": "Paper 2 Fig. 3",
    "M-fig:prekick-skew": "Paper 2 Fig. 4",
    "M-fig:means": "the main-paper mean-shift figure",
    "M-fig:step-constraints": "Paper 2 Fig. 6",
    "M-fig:bands": "Paper 2 Fig. 7",
    "M-fig:multiples": "the main-paper step-multiples figure",
    "M-fig:order": "the main-paper convergence-order figure",
    "M-fig:scaling": "the main-paper scaling figure",
    "tab:s-cross-paper": "Cross-paper table (Paper 1/2 Supp. Part I)",
}

_SUPP_SEC_LINKS: dict[tuple[int, str], tuple[str, str]] = {
    (1, "step"): ("One Step", "step.md"),
    (1, "weak"): ("Weak Noise", "weak-noise.md"),
    (1, "strong"): ("Strong Noise", "strong-noise.md"),
    (1, "times"): ("Times", "times.md"),
    (1, "refreshes"): ("Refreshes", "refreshes.md"),
    (1, "floor"): ("Floor", "floor.md"),
    (1, "temperatures"): ("Temperatures", "temperatures.md"),
    (1, "collapse"): ("Collapse", "collapse.md"),
    (1, "position"): ("Noise by Position", "noise-by-position.md"),
    (1, "test"): ("Exact-Gradient Test", "test.md"),
    (1, "batch-test"): ("Batch Test", "batch-test.md"),
    (2, "refresh"): ("Refresh", "refresh.md"),
    (2, "price"): ("Lower Bound", "price.md"),
    (2, "cost"): ("Thermostat Cost", "cost.md"),
}

_CITE_LABELS: dict[str, str] = {
    "speagle_2026thermostat": "Speagle (2026, Paper 2)",
    "speagle_2026raytracer": "Speagle (2026, Paper 1)",
    "behroozi_2025": "Behroozi (2026)",
    "behroozi_2026": "Behroozi (2026)",
    "deMouraUllrich_2021": "de Moura & Ullrich (2021)",
    "mathlib_2020": "mathlib Community (2020)",
    "chen_2014": "Chen et al. (2014)",
    "ding_2014": "Ding et al. (2014)",
    "robnik_2023": "Robnik et al. (2023)",
    "sommer_2026": "Sommer et al. (2026)",
    "harris_1956": "Harris (1956)",
    "hairer_mattingly_2011": "Hairer & Mattingly (2011)",
    "gill_levit_1995": "Gill & Levit (1995)",
    "duane_1987": "Duane et al. (1987)",
    "hoffman_gelman_2014": "Hoffman & Gelman (2014)",
    "welling_teh_2011": "Welling & Teh (2011)",
}


@dataclass(frozen=True)
class LeanRef:
    """Resolved reference to a Lean declaration."""

    symbol: str
    path: str
    line: int | None
    url: str


@dataclass(frozen=True)
class StatementRow:
    """One row from a statement ledger."""

    paper: str
    paper_num: int
    section: str
    label: str
    number: str
    title: str
    kind: str
    status: str
    checked_by_md: str
    checked_by_plain: str
    still_on_trust: str
    lean_refs: list[LeanRef]
    sympy_tests: list[str]
    wrapper_page: str | None


@dataclass(frozen=True)
class DeclInfo:
    """One extracted Lean declaration header."""

    kind: str
    name: str
    line: int
    signature: str
    url: str


@dataclass(frozen=True)
class WrapperDoc:
    """Parsed content from a paper-facing Lean wrapper file."""

    paper: str
    paper_num: int
    module_name: str
    slug: str
    label: str
    rel_path: str
    title: str
    paper_quote: str
    where_to_look: str
    notation: str
    differences: str
    definitions: list[DeclInfo]
    main_theorems: list[DeclInfo]
    examples: list[DeclInfo]
    supp_role: str
    supp_intuition: str
    supp_mirror: str
    supp_architecture: str
    supp_source: str
    n_lines: int
    github_url: str


@dataclass(frozen=True)
class TopicInfo:
    """Summary metadata and modules for one Lean topic."""

    name: str
    description: str
    module_count: int
    line_count: int
    layer: int


@dataclass(frozen=True)
class ModuleEntry:
    """One module entry from proofs/lean/INDEX.md."""

    topic: str
    name: str
    key: str
    description: str
    rel_path: str
    url: str


@dataclass(frozen=True)
class SympySuite:
    """Metadata for one SymPy symbolic verification script."""

    name: str
    rel_path: str
    summary: str
    tests: list[str]
    url: str


@dataclass(frozen=True)
class CoreDefGroup:
    """One row from the Core Definitions table in proofs/README.md."""

    description: str
    files: list[dict[str, object]]


def _extract_braced(text: str, start: int) -> tuple[str, int]:
    """Extract balanced ``{...}`` content starting at ``text[start] == '{'``."""
    depth = 0
    i = start
    while i < len(text):
        ch = text[i]
        if ch == "\\" and i + 1 < len(text):
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[start + 1 : i], i + 1
        i += 1
    return text[start + 1 :], len(text)


def _replace_cmd_arg(
    text: str,
    cmd: str,
    fn: object,
    n_args: int = 1,
) -> str:
    r"""Replace ``\cmd{a}`` (or ``\cmd{a}{b}``) handling nested braces."""
    out: list[str] = []
    pos = 0
    pat = re.compile(re.escape(cmd) + r"(?![A-Za-z])")
    while True:
        match = pat.search(text, pos)
        if match is None:
            out.append(text[pos:])
            break
        out.append(text[pos : match.start()])
        cur = match.end()
        args: list[str] = []
        ok = True
        for _ in range(n_args):
            while cur < len(text) and text[cur].isspace():
                cur += 1
            if cur >= len(text) or text[cur] != "{":
                ok = False
                break
            arg, cur = _extract_braced(text, cur)
            args.append(arg)
        if not ok:
            out.append(match.group(0))
            pos = match.end()
            continue
        out.append(fn(*args))  # type: ignore[operator]
        pos = cur
    return "".join(out)


def _format_ref(
    label_str: str,
    paper_num: int | None = None,
    *,
    is_eq: bool = False,
) -> str:
    """Convert comma-separated LaTeX labels into readable English labels."""
    parts = [p.strip() for p in label_str.split(",") if p.strip()]
    out: list[str] = []
    for p in parts:
        if p == "M-fig:price":
            out.append("Paper 1 Fig. 6" if paper_num == 1 else "Paper 2 Fig. 8")
        elif p in _REF_NAMES:
            out.append(_REF_NAMES[p])
        elif p.startswith("M-eq:"):
            out.append(
                "main-paper equation" if is_eq else "the main-paper equation"
            )
        elif p.startswith("eq:"):
            out.append(
                "supplement equation" if is_eq else "the supplement equation"
            )
        elif p.startswith("M-fig:"):
            short = p[6:].replace("-", " ")
            out.append(f"the main-paper {short} figure")
        elif p.startswith("M-sec:"):
            short = p[6:].replace("-", " ")
            out.append(f"the main-paper {short} section")
        elif p.startswith("M-tab:"):
            short = p[6:].replace("-", " ")
            out.append(f"the main-paper {short} table")
        elif p.startswith("M-"):
            short = p[2:].split(":", 1)[-1].replace("-", " ")
            out.append(f"the main-paper {short} result")
        elif p.startswith("sec:s-"):
            slug = p[6:]
            if paper_num is not None and (paper_num, slug) in _SUPP_SEC_LINKS:
                title, md_file = _SUPP_SEC_LINKS[(paper_num, slug)]
                out.append(f"[{title}]({md_file})")
            else:
                short = slug.replace("-", " ")
                out.append(f"the supplement's {short} subsection")
        elif p.startswith("sec:f-"):
            short = p[6:].replace("-", " ")
            out.append(f"Supplement Part III, {short}")
        elif p.startswith("lem:s-"):
            short = p[6:].replace("-", " ")
            out.append(f"Supplement Lemma ({short})")
        elif p.startswith("prop:s-"):
            short = p[7:].replace("-", " ")
            out.append(f"Supplement Proposition ({short})")
        elif p.startswith("thm:s-"):
            short = p[6:].replace("-", " ")
            out.append(f"Supplement Theorem ({short})")
        elif p.startswith("cor:s-"):
            short = p[6:].replace("-", " ")
            out.append(f"Supplement Corollary ({short})")
        elif p.startswith("prop:f-"):
            short = p[7:].replace("-", " ")
            out.append(f"Supplement Part III Proposition ({short})")
        elif p.startswith("thm:f-"):
            short = p[6:].replace("-", " ")
            out.append(f"Supplement Part III Theorem ({short})")
        elif p.startswith("fig:s-"):
            short = p[6:].replace("-", " ")
            out.append(f"the supplement {short} figure")
        elif p.startswith("prop:"):
            short = p[5:].replace("-", " ")
            out.append(f"Proposition ({short})")
        elif p.startswith("thm:"):
            short = p[4:].replace("-", " ")
            out.append(f"Theorem ({short})")
        else:
            out.append(p.split(":", 1)[-1].replace("-", " "))
    return ", ".join(out)


def _format_cite(keys_str: str, parens: bool) -> str:
    """Convert BibTeX keys into plain readable citations."""
    labels = [
        _CITE_LABELS.get(k.strip(), k.strip().replace("_", " "))
        for k in keys_str.split(",")
        if k.strip()
    ]
    joined = "; ".join(labels)
    return f"({joined})" if parens else joined


def _tex_to_markdown(
    text: str,
    modules_map: dict[str, pathlib.Path] | None = None,
    proofs_root: pathlib.Path | None = None,
    paper_num: int | None = None,
) -> str:
    """Expand repository LaTeX macros into KaTeX-safe Markdown."""
    s = re.sub(r"(?<!\\)%.*", "", text)
    s = s.replace("\r\n", "\n")
    s = s.replace(r"\^o", "ô").replace(r"\^{o}", "ô")
    s = s.replace(r"\'{e}", "é").replace(r"\'e", "é")
    s = s.replace(r'\"o', "ö").replace(r'\"u', "ü")
    s = re.sub(r"\\emph\{", lambda _m: "\\emph{", s)
    s = _replace_cmd_arg(s, r"\textbf", lambda a: f"**{a}**")
    s = _replace_cmd_arg(s, r"\emph", lambda a: f"*{a}*")
    s = _replace_cmd_arg(s, r"\textit", lambda a: f"*{a}*")
    s = _replace_cmd_arg(
        s, r"\texttt", lambda a: f"`{a.replace(chr(92) + '_', '_')}`"
    )
    s = _replace_cmd_arg(
        s,
        r"\leanfile",
        lambda a: _format_leanfile(a, proofs_root),
    )
    s = _replace_cmd_arg(
        s,
        r"\lean",
        lambda a: _format_lean_sym(a, modules_map, proofs_root),
    )
    s = _replace_cmd_arg(
        s, r"\Cref", lambda a: _format_ref(a, paper_num=paper_num)
    )
    s = _replace_cmd_arg(
        s, r"\cref", lambda a: _format_ref(a, paper_num=paper_num)
    )
    s = _replace_cmd_arg(
        s, r"\ref", lambda a: _format_ref(a, paper_num=paper_num)
    )
    s = _replace_cmd_arg(
        s,
        r"\eqref",
        lambda a: f"({_format_ref(a, paper_num=paper_num, is_eq=True)})",
    )
    s = _replace_cmd_arg(s, r"\citep", lambda a: _format_cite(a, True))
    s = _replace_cmd_arg(s, r"\citealp", lambda a: _format_cite(a, False))
    s = _replace_cmd_arg(s, r"\citet", lambda a: _format_cite(a, False))
    s = _replace_cmd_arg(s, r"\norm", lambda a: rf"\lVert {a}\rVert")
    s = _replace_cmd_arg(s, r"\abs", lambda a: rf"\lvert {a}\rvert")
    s = _replace_cmd_arg(
        s,
        r"\inner",
        lambda a, b: rf"\langle {a}, {b}\rangle",
        n_args=2,
    )

    for macro in sorted(_ZERO_ARG_MACROS, key=len, reverse=True):
        repl = _ZERO_ARG_MACROS[macro]
        s = re.sub(
            re.escape(macro) + r"(?![A-Za-z])",
            lambda _m, r=repl: r,  # type: ignore[misc]
            s,
        )

    s = re.sub(
        r"\bin \((supplement|main-paper) equation\)",
        r"in the \1 equation",
        s,
    )
    s = s.replace("~", " ").replace(" -- ", ", ").replace("--", "-")
    s = s.replace(r"\%", "%").replace(r"\&", "&").replace(r"\$", "$")
    s = s.replace(r"\ ", " ")
    s = re.sub(r"\s+", " ", s).strip()
    return s


def _format_leanfile(raw: str, proofs_root: pathlib.Path | None) -> str:
    clean = raw.replace(r"\_", "_").strip()
    if proofs_root is not None:
        rel = clean if clean.startswith("proofs/") else f"proofs/lean/{clean}"
        if (proofs_root.parent / rel).exists():
            return f"[`{clean}`]({GITHUB_BLOB}/{rel})"
    return f"`{clean}`"


def _format_lean_sym(
    raw: str,
    modules_map: dict[str, pathlib.Path] | None,
    proofs_root: pathlib.Path | None,
) -> str:
    clean = raw.replace(r"\_", "_").strip()
    if modules_map is not None and proofs_root is not None and "." in clean:
        key = clean.split(".", 1)[0]
        if key in modules_map:
            rel = modules_map[key].relative_to(proofs_root.parent).as_posix()
            line = _find_decl_line(modules_map[key], clean.split(".", 1)[1])
            anchor = f"#L{line}" if line is not None else ""
            return f"[`{clean}`]({GITHUB_BLOB}/{rel}{anchor})"
    return f"`{clean}`"


def _normalize_inline_prose(text: str) -> str:
    """Fix minor punctuation artifacts and avoid em-dashes in generated copy."""
    text = text.replace("\u2014", ", ")
    text = re.sub(r"\s+\.", ".", text)
    text = re.sub(r"\s+,", ",", text)
    return text.strip()


_ABBREV_END_RE = re.compile(
    r"(?<!\bProp)(?<!\bThm)(?<!\bAlg)(?<!\bLem)(?<!\bCor)(?<!\bSec)"
    r"(?<!\bFig)(?<!\bEq)(?<!\bApp)(?<!\bSupp)(?<!\bDef)(?<!\bPart)"
    r"(?<!\bNo)(?<!\bvs)(?<!\bal)\.(?=\s|$)"
)


def _first_sentence(text: str, max_len: int = 130) -> str:
    """Extract the first complete sentence, skipping common abbreviations."""
    s = text.strip()
    if not s:
        return ""
    match = _ABBREV_END_RE.search(s)
    if match is not None:
        s = s[: match.start() + 1].strip()
    s = re.sub(r"^This section proves (?:Paper [12] )?", "Proves ", s)
    if len(s) > max_len:
        s = s[: max_len - 3].rsplit(" ", 1)[0] + "..."
    return s


def _append_indented(lines: list[str], prefix: str, text: str) -> None:
    """Append a multi-line block indented 4 spaces without triggering code."""
    raw_lines = text.splitlines()
    for idx, raw in enumerate(raw_lines):
        if not raw.strip():
            lines.append("")
            continue
        if idx == 0:
            lines.append(f"    {prefix}{raw.lstrip()}")
            continue
        leading = len(raw) - len(raw.lstrip(" "))
        extra = "  " if leading >= 2 else ""
        lines.append(f"    {extra}{raw.lstrip()}")


def _format_code_scripts(code: str) -> str:
    """Convert ``^{...}`` and ``_{...}`` in inline code to HTML tags."""
    out = code.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    pat = re.compile(r"([\^_])\{([^{}]+)\}")
    while pat.search(out):
        out = pat.sub(
            lambda m: (
                f"<sup>{m.group(2)}</sup>"
                if m.group(1) == "^"
                else f"<sub>{m.group(2)}</sub>"
            ),
            out,
        )
    return f"<code>{out}</code>"


def _format_quote_math(quote: str) -> str:
    """Clean ``^{...}``/``_{...}`` inside backtick spans of paper quotes."""
    cleaned = re.sub(
        r"`([^`\n]+)`",
        lambda m: (
            _format_code_scripts(m.group(1))
            if ("^{" in m.group(1) or "_{" in m.group(1))
            else m.group(0)
        ),
        quote,
    )
    return re.sub(r" +\.(\s|$)", r".\1", cleaned)


def _parse_modules_map(proofs_root: pathlib.Path) -> dict[str, pathlib.Path]:
    """Build ``ModuleKey -> path`` matching ``proofs/check_ledger.py``."""
    lean_root = proofs_root / "lean"
    files = {
        ".".join(p.relative_to(lean_root).with_suffix("").parts): p
        for p in (lean_root / "RTS").rglob("*.lean")
    }
    tsv = lean_root / "modules.tsv"
    listed = {
        line.split("\t")[0]: line.split("\t")[1]
        for line in tsv.read_text(encoding="utf-8").splitlines()
        if line.strip()
    }
    key_to_path: dict[str, pathlib.Path] = {}
    for mod, path in files.items():
        if mod.count(".") == 1 or path.with_suffix("").is_dir():
            continue
        key_to_path.setdefault(mod.rsplit(".", 1)[1], path)
    for key, mod in listed.items():
        if mod in files:
            key_to_path[key] = files[mod]
    return key_to_path


def _find_decl_line(path: pathlib.Path, decl_name: str) -> int | None:
    """Locate the 1-indexed line number of ``decl_name`` in a Lean file."""
    target = decl_name.rsplit(".", 1)[-1]
    pat = re.compile(
        r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected )*"
        r"(?:theorem|lemma|def|structure|abbrev|class|inductive)\s+"
        + re.escape(target)
        + r"(?=[\s:({\[]|$)",
    )
    lines = path.read_text(encoding="utf-8", errors="ignore").splitlines()
    for idx, line in enumerate(lines, start=1):
        if pat.match(line):
            return idx
    return None


def _parse_topics_and_modules(
    repo_root: pathlib.Path,
) -> tuple[list[TopicInfo], list[ModuleEntry], list[dict[str, object]], int]:
    """Parse ``INDEX.md``, count lines in ``RTS/``, and extract import DAG."""
    lean_rts = repo_root / "proofs" / "lean" / "RTS"
    all_lean = sorted(lean_rts.rglob("*.lean"))
    total_lines = 0
    topic_lines: dict[str, int] = {}
    edges: dict[tuple[str, str], int] = {}

    import_pat = re.compile(r"^import\s+RTS\.([A-Za-z]+)", re.M)
    for fpath in all_lean:
        rel = fpath.relative_to(lean_rts)
        topic = rel.parts[0].removesuffix(".lean")
        raw_bytes = fpath.read_bytes()
        total_lines += raw_bytes.count(b"\n")
        topic_lines[topic] = topic_lines.get(topic, 0) + raw_bytes.count(b"\n")
        txt = raw_bytes.decode("utf-8", errors="ignore")
        for match in import_pat.finditer(txt):
            dst = match.group(1)
            if dst != topic:
                key = (topic, dst)
                edges[key] = edges.get(key, 0) + 1

    # Parse topic descriptions from proofs/README.md.
    readme_txt = (repo_root / "proofs" / "README.md").read_text(
        encoding="utf-8"
    )
    topic_desc: dict[str, str] = {}
    in_topics = False
    for line in readme_txt.splitlines():
        if line.startswith("## Topics"):
            in_topics = True
            continue
        if in_topics and line.startswith("## "):
            break
        if in_topics and line.startswith("| `"):
            cols = [c.strip() for c in line.strip("|").split("|")]
            if len(cols) == 3:
                name = cols[0].strip("`")
                topic_desc[name] = cols[1]

    # Parse proofs/lean/INDEX.md descriptions/keys, then enumerate all
    # 1,673 non-index filesystem modules so none are silently omitted.
    index_txt = (repo_root / "proofs" / "lean" / "INDEX.md").read_text(
        encoding="utf-8"
    )
    idx_meta: dict[str, tuple[str, str, str]] = {}
    row_pat = re.compile(
        r"^\|\s*\[([^\]]+)\]\((RTS/[^)]+\.lean)\)\s*\|\s*([^|]*)\|\s*([^|]*)\|$"
    )
    for line in index_txt.splitlines():
        m = row_pat.match(line.strip())
        if not m:
            continue
        name, rts_rel, desc, key_col = m.groups()
        full_rel = f"proofs/lean/{rts_rel}"
        key_raw = key_col.strip().strip("`")
        key_clean = re.sub(r",.*$", "", key_raw).strip().strip("`")
        idx_meta[full_rel] = (name.strip(), desc.strip(), key_clean)

    modules: list[ModuleEntry] = []
    topic_mod_count: dict[str, int] = {}
    for fpath in all_lean:
        rel = fpath.relative_to(lean_rts)
        if len(rel.parts) == 1 or fpath.with_suffix("").is_dir():
            continue
        topic = rel.parts[0]
        topic_mod_count[topic] = topic_mod_count.get(topic, 0) + 1
        full_rel = f"proofs/lean/RTS/{rel.as_posix()}"
        if full_rel in idx_meta:
            name_s, desc_s, key_s = idx_meta[full_rel]
        else:
            name_s = fpath.stem
            key_s = fpath.stem
            doc = _extract_module_docstring(
                fpath.read_text(encoding="utf-8", errors="ignore")
            )
            desc_s = doc.splitlines()[0].lstrip("# ").strip() if doc else ""
        modules.append(
            ModuleEntry(
                topic=topic,
                name=name_s,
                key=key_s,
                description=desc_s.replace("\u2014", ", "),
                rel_path=full_rel,
                url=f"{GITHUB_BLOB}/{full_rel}",
            )
        )

    # Ordered layers matching the DAG architecture (0 = base, 4 = paper layer).
    layer_map = {
        "Basics": 0,
        "Dynamics": 0,
        "Extras": 1,
        "Concentration": 1,
        "Bias": 2,
        "Langevin": 2,
        "Directional": 2,
        "HighDim": 2,
        "Collapse": 2,
        "Accuracy": 2,
        "Models": 2,
        "Adjusted": 2,
        "Cost": 3,
        "Optimality": 3,
        "LargeData": 3,
        "Paper": 4,
    }
    topic_order = [
        "Basics",
        "Dynamics",
        "Concentration",
        "Bias",
        "Langevin",
        "HighDim",
        "Collapse",
        "Directional",
        "Accuracy",
        "Models",
        "Adjusted",
        "Cost",
        "Optimality",
        "LargeData",
        "Extras",
        "Paper",
    ]
    topics = [
        TopicInfo(
            name=name,
            description=topic_desc.get(name, ""),
            module_count=topic_mod_count.get(name, 0),
            line_count=topic_lines.get(name, 0),
            layer=layer_map.get(name, 2),
        )
        for name in topic_order
        if name in topic_mod_count or name in topic_lines
    ]
    edge_list: list[dict[str, object]] = [
        {"from": src, "to": dst, "count": cnt}
        for (src, dst), cnt in sorted(edges.items())
    ]
    return topics, modules, edge_list, total_lines


def _infer_kind(label: str, number: str) -> str:
    if label.startswith("alg:") or number.startswith("Algorithm"):
        return "Algorithm"
    if label.startswith("thm:") or number.startswith("Theorem"):
        return "Theorem"
    if label.startswith("prop:") or number.startswith("Proposition"):
        return "Proposition"
    if label.startswith("lem:") or number.startswith("Lemma"):
        return "Lemma"
    if label.startswith("cor:") or number.startswith("Corollary"):
        return "Corollary"
    return "Result"


def _wrapper_page_for_lean_refs(
    paper_num: int,
    label: str,
    lean_refs: list[LeanRef],
) -> str | None:
    """Map a statement row to its generated wrapper doc page if one exists."""
    table = PAPER1_MAIN_FILES if paper_num == 1 else PAPER2_MAIN_FILES
    for mod, slug, lbl, _supp in table:
        if lbl == label:
            return f"proofs/paper{paper_num}/{slug}/"
        if paper_num == 2 and label == "alg:step" and mod == "AutomaticStep":
            return f"proofs/paper2/{slug}/"
    for ref in lean_refs:
        for mod, slug, _lbl, _supp in table:
            prefix = f"Ray{mod}." if paper_num == 1 else f"Thermo{mod}."
            if ref.symbol.startswith(prefix):
                return f"proofs/paper{paper_num}/{slug}/"
    return None


def _parse_ledger(
    repo_root: pathlib.Path,
    filename: str,
    paper_name: str,
    paper_num: int,
    modules_map: dict[str, pathlib.Path],
) -> list[StatementRow]:
    """Parse one ``LEDGER_*.md`` into structured ``StatementRow`` objects."""
    path = repo_root / "proofs" / filename
    lines = path.read_text(encoding="utf-8").splitlines()
    section = "Main Paper"
    rows: list[StatementRow] = []

    sym_pat = re.compile(r"`([A-Za-z][A-Za-z0-9_]*\.[A-Za-z0-9_.]+)`")
    sympy_pat = re.compile(r"`(test_[a-zA-Z0-9_]+)`")

    for line in lines:
        if line.startswith("## The paper"):
            section = "Main Paper"
            continue
        if line.startswith("## Online Supplement (Part II"):
            section = "Supplement Part II"
            continue
        if line.startswith("## Online Supplement (Part III"):
            section = "Supplement Part III"
            continue
        if not line.startswith("| `"):
            continue
        cols = [c.strip() for c in line.strip("|").split("|")]
        if len(cols) != 3:
            continue
        label = cols[0].strip("`")
        raw_checked = cols[1]
        trust = cols[2]

        # Split leading number and title ("Proposition 1, One step. ...").
        head_match = re.match(
            r"^([A-Za-z]+\s+\d+|S\d+),\s*([^.]+)\.\s*(.*)$",
            raw_checked,
        )
        if head_match:
            number = head_match.group(1).strip()
            title = head_match.group(2).strip()
        else:
            number = label
            title = raw_checked.split(".", 1)[0].strip()

        status = "Definition" if label.startswith("alg:") else "Proved"
        kind = _infer_kind(label, number)

        lean_refs: list[LeanRef] = []
        seen_syms: set[str] = set()
        for sym in sym_pat.findall(raw_checked):
            if sym in seen_syms:
                continue
            seen_syms.add(sym)
            mod_key, decl = sym.split(".", 1)
            fpath = modules_map.get(mod_key)
            if fpath is not None:
                rel = fpath.relative_to(repo_root).as_posix()
                line_no = _find_decl_line(fpath, decl)
                anchor = f"#L{line_no}" if line_no is not None else ""
                lean_refs.append(
                    LeanRef(
                        symbol=sym,
                        path=rel,
                        line=line_no,
                        url=f"{GITHUB_BLOB}/{rel}{anchor}",
                    )
                )
        sympy_tests = sorted(set(sympy_pat.findall(raw_checked)))
        plain = re.sub(r"`([^`]+)`", r"\1", raw_checked)
        plain = plain.replace("\u2014", ", ")

        rows.append(
            StatementRow(
                paper=paper_name,
                paper_num=paper_num,
                section=section,
                label=label,
                number=number,
                title=title,
                kind=kind,
                status=status,
                checked_by_md=raw_checked.replace("\u2014", ", "),
                checked_by_plain=plain,
                still_on_trust=trust.replace("\u2014", ", "),
                lean_refs=lean_refs,
                sympy_tests=sympy_tests,
                wrapper_page=_wrapper_page_for_lean_refs(
                    paper_num, label, lean_refs
                ),
            )
        )
    return rows


def _extract_module_docstring(text: str) -> str:
    """Return the first ``/-! ... -/`` block in a Lean file."""
    match = re.search(r"/-!([\s\S]*?)-/", text)
    return match.group(1).strip() if match else ""


def _parse_wrapper_docstring(doc: str) -> dict[str, str]:
    """Split a paper wrapper module docstring into named sections."""
    lines = doc.splitlines()
    title = ""
    if lines and lines[0].startswith("# "):
        title = lines[0][2:].strip()
        body = "\n".join(lines[1:]).strip()
    else:
        body = doc.strip()

    markers = [
        "**Where to look.**",
        "**Notation.**",
        "**Differences from the paper.**",
        "**The conditions can hold**",
    ]
    positions: list[tuple[int, str]] = []
    for mk in markers:
        idx = body.find(mk)
        if idx >= 0:
            positions.append((idx, mk))
    positions.sort()

    first_end = positions[0][0] if positions else len(body)
    quote = body[:first_end].strip()
    sections = {"title": title, "quote": quote}
    for i, (pos, mk) in enumerate(positions):
        end = positions[i + 1][0] if i + 1 < len(positions) else len(body)
        chunk = body[pos + len(mk) : end].strip()
        sections[mk] = chunk
    return sections


def _extract_lean_decls(
    fpath: pathlib.Path,
    repo_root: pathlib.Path,
) -> tuple[list[DeclInfo], list[DeclInfo], list[DeclInfo]]:
    """Extract definitions, main theorems, and example/instance theorems."""
    lines = fpath.read_text(encoding="utf-8").splitlines()
    rel = fpath.relative_to(repo_root).as_posix()
    defs: list[DeclInfo] = []
    thms: list[DeclInfo] = []
    examples: list[DeclInfo] = []

    decl_pat = re.compile(
        r"^(?:noncomputable |protected )*"
        r"(def|structure|abbrev|theorem)\s+([A-Za-z0-9_.']+)"
    )
    in_defs_section = False
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("section Definitions"):
            in_defs_section = True
        elif line.startswith("end Definitions"):
            in_defs_section = False
        m = decl_pat.match(line)
        if not m:
            i += 1
            continue
        kind, name = m.group(1), m.group(2)
        start_line = i + 1
        sig_lines = [line]
        j = i + 1
        end_pat = r":=\s*(?:by\b|$)|^\s*where\s*$|\bwhere\s*$"
        capped = False
        while not re.search(end_pat, sig_lines[-1]) and j < len(lines):
            if j - i >= 45:
                capped = True
                break
            nxt = lines[j]
            if not nxt.strip():
                break
            sig_lines.append(nxt)
            j += 1
        if capped:
            sig_lines.append("  -- ...")
        sig = "\n".join(sig_lines)
        # Keep declaration header cleanly clipped before proof body.
        sig = re.sub(r":=\s*by\b[\s\S]*$", ":= by ...", sig)
        info = DeclInfo(
            kind=kind,
            name=name,
            line=start_line,
            signature=sig,
            url=f"{GITHUB_BLOB}/{rel}#L{start_line}",
        )
        if kind in {"def", "structure", "abbrev"} and (
            in_defs_section or len(defs) < 6
        ):
            defs.append(info)
        elif kind == "theorem":
            if "example" in name.lower() or name in {
                "two_directions",
                "regular_normal",
                "regular_logistic",
                "regular_mixture",
                "regular_signs",
                "regression_example",
                "network_example",
                "field_example",
                "two_directions_setting",
                "two_directions_step",
                "small_steps",
                "coefficient_logistic",
                "strong_noise_normal",
            }:
                examples.append(info)
            else:
                thms.append(info)
        i = j
    return defs[:8], thms, examples[:6]


def _extract_supp_heads(
    tex_path: pathlib.Path,
    modules_map: dict[str, pathlib.Path],
    proofs_root: pathlib.Path,
    paper_num: int | None = None,
) -> dict[str, str]:
    """Extract the four prose signpost blocks from a supplement TeX file."""
    if not tex_path.exists():
        return {}
    txt = tex_path.read_text(encoding="utf-8", errors="ignore")
    out: dict[str, str] = {}
    for key, cmd in (
        ("role", r"\RoleHead"),
        ("intuition", r"\IntuitionHead"),
        ("mirror", r"\MirrorHead"),
        ("architecture", r"\ArchitectureHead"),
    ):
        pat = re.compile(
            re.escape(cmd)
            + r"\s+([\s\S]*?)(?=\n\\(?:RoleHead|IntuitionHead|MirrorHead|"
            r"ArchitectureHead|leancorr|subsection|section)\b|\n\n)"
        )
        m = pat.search(txt)
        if m:
            raw = m.group(1).strip()
            out[key] = _normalize_inline_prose(
                _tex_to_markdown(raw, modules_map, proofs_root, paper_num)
            )
    return out


def _pick_featured_theorems(
    module_name: str,
    paper_num: int,
    all_thms: list[DeclInfo],
    examples: list[DeclInfo],
) -> tuple[list[DeclInfo], list[DeclInfo]]:
    """Prioritize headline theorems from the paper wrapper tables."""
    headline: dict[tuple[int, str], set[str]] = {
        (1, "Step"): {"one_step"},
        (1, "WeakNoise"): {"weak_noise"},
        (1, "OtherSamplers"): {"other_samplers"},
        (1, "StrongNoise"): {"strong_noise"},
        (1, "Times"): {"times"},
        (1, "Refreshes"): {"refreshes"},
        (1, "Floor"): {"floor"},
        (1, "Temperatures"): {"temperatures"},
        (1, "Collapse"): {"collapse"},
        (1, "NoiseByPosition"): {
            "noise_by_position",
            "noise_by_position_general",
        },
        (1, "Test"): {"test"},
        (1, "BatchTest"): {"batch_test"},
        (1, "Algorithm"): {"turn_solves", "refresh_zero", "turn_zero"},
        (2, "OneFriction"): {"one_friction_posterior", "one_friction"},
        (2, "Refresh"): {"refresh", "balancedKick_iff"},
        (2, "Halves"): {"halves", "halves_of_batch", "friction_eigenvalues"},
        (2, "Bias"): {
            "bias_linear",
            "bias_network",
            "bias_nonCentered",
            "bias_centered",
            "bias_noise_linear",
            "bias_noise_nonCentered",
            "bias_noise_network",
        },
        (2, "Epochs"): {
            "plain_kick",
            "plain_shuffled",
            "friction_shuffled",
            "friction_shuffled_normal",
            "shuffled_heat",
            "shuffled_heat_bound",
            "shuffled_heat_limit",
            "plain_independent",
        },
        (2, "StepRule"): {
            "step_rule_separate",
            "step_rule",
            "stable_every_noise",
        },
        (2, "AutomaticStep"): {
            "automatic_step",
            "automaticStep_largest",
            "exists_largest_step",
        },
        (2, "ManyData"): {"many_data"},
        (2, "Price"): {"price", "answer_error"},
        (2, "Cost"): {"cost_normal", "cost_many_data"},
        (2, "Coefficient"): {"bias_coefficient"},
    }
    wanted = headline.get((paper_num, module_name), set())
    featured = [t for t in all_thms if t.name in wanted]
    if not featured and all_thms:
        featured = [all_thms[-1]]
    return featured, examples


def _parse_wrappers(
    repo_root: pathlib.Path,
    modules_map: dict[str, pathlib.Path],
) -> list[WrapperDoc]:
    """Build ``WrapperDoc`` objects for all 25 main-paper Lean wrappers."""
    proofs_root = repo_root / "proofs"
    wrappers: list[WrapperDoc] = []
    specs = [
        (1, "RayTracer", "raytracer", PAPER1_MAIN_FILES),
        (2, "Thermostat", "thermostat", PAPER2_MAIN_FILES),
    ]
    for pnum, subdir, paper_dir, entries in specs:
        for mod, slug, label, supp_file in entries:
            fpath = (
                proofs_root / "lean" / "RTS" / "Paper" / subdir / f"{mod}.lean"
            )
            txt = fpath.read_text(encoding="utf-8")
            doc_raw = _extract_module_docstring(txt)
            parsed = _parse_wrapper_docstring(doc_raw)
            defs, all_thms, examples = _extract_lean_decls(fpath, repo_root)
            # A long example may stand in a file of its own.
            example_path = fpath.with_name(f"{mod}Example.lean")
            if example_path.exists():
                examples += _extract_lean_decls(example_path, repo_root)[2]
            featured, ex_list = _pick_featured_theorems(
                mod, pnum, all_thms, examples
            )
            supp_heads: dict[str, str] = {}
            supp_source = ""
            if supp_file:
                supp_path = (
                    repo_root
                    / "papers"
                    / paper_dir
                    / "supplement"
                    / "proofs"
                    / supp_file
                )
                supp_heads = _extract_supp_heads(
                    supp_path, modules_map, proofs_root, pnum
                )
                supp_source = supp_path.relative_to(repo_root).as_posix()

            rel = fpath.relative_to(repo_root).as_posix()
            title = parsed["title"].replace("\u2014", ", ")
            quote = parsed["quote"].replace("\u2014", ", ")
            where = parsed.get("**Where to look.**", "").replace("\u2014", ", ")
            notation = parsed.get("**Notation.**", "").replace("\u2014", ", ")
            diffs = parsed.get("**Differences from the paper.**", "").replace(
                "\u2014", ", "
            )
            wrappers.append(
                WrapperDoc(
                    paper=f"Paper {pnum}",
                    paper_num=pnum,
                    module_name=mod,
                    slug=slug,
                    label=label,
                    rel_path=rel,
                    title=title,
                    paper_quote=quote,
                    where_to_look=where,
                    notation=notation,
                    differences=diffs,
                    definitions=defs,
                    main_theorems=featured,
                    examples=ex_list,
                    supp_role=supp_heads.get("role", ""),
                    supp_intuition=supp_heads.get("intuition", ""),
                    supp_mirror=supp_heads.get("mirror", ""),
                    supp_architecture=supp_heads.get("architecture", ""),
                    supp_source=supp_source,
                    n_lines=txt.count("\n"),
                    github_url=f"{GITHUB_BLOB}/{rel}",
                )
            )
    return wrappers


def _parse_appendix_wrappers(
    repo_root: pathlib.Path,
) -> list[dict[str, str]]:
    """Collect metadata for the appendix/shared Lean wrapper files."""
    out: list[dict[str, str]] = []
    for pnum, subdir, names in (
        (1, "RayTracer", PAPER1_APPENDIX_FILES),
        (2, "Thermostat", PAPER2_APPENDIX_FILES),
    ):
        for mod in names:
            fpath = (
                repo_root
                / "proofs"
                / "lean"
                / "RTS"
                / "Paper"
                / subdir
                / f"{mod}.lean"
            )
            txt = fpath.read_text(encoding="utf-8")
            doc = _parse_wrapper_docstring(_extract_module_docstring(txt))
            rel = fpath.relative_to(repo_root).as_posix()
            out.append(
                {
                    "paper": f"Paper {pnum}",
                    "module": mod,
                    "title": doc["title"].replace("\u2014", ", "),
                    "rel_path": rel,
                    "url": f"{GITHUB_BLOB}/{rel}",
                }
            )
    return out


def _parse_core_definitions(repo_root: pathlib.Path) -> list[CoreDefGroup]:
    """Parse the 12 core definition rows from ``proofs/README.md``."""
    readme_txt = (repo_root / "proofs" / "README.md").read_text(
        encoding="utf-8"
    )
    in_table = False
    groups: list[CoreDefGroup] = []
    for line in readme_txt.splitlines():
        if line.startswith("### Core Definitions to Inspect"):
            in_table = True
            continue
        if in_table and line.startswith("### "):
            break
        if not in_table or not line.startswith("| `"):
            continue
        cols = [c.strip() for c in line.strip("|").split("|")]
        if len(cols) != 2:
            continue
        file_rels = re.findall(r"`([^`]+\.lean)`", cols[0])
        file_items: list[dict[str, object]] = []
        for rel_under_rts in file_rels:
            full = repo_root / "proofs" / "lean" / "RTS" / rel_under_rts
            repo_rel = full.relative_to(repo_root).as_posix()
            if not full.exists():
                file_items.append(
                    {
                        "rel_under_rts": rel_under_rts,
                        "repo_rel": repo_rel,
                        "summary": "",
                        "decls": [],
                        "url": f"{GITHUB_BLOB}/{repo_rel}",
                    }
                )
                continue
            txt = full.read_text(encoding="utf-8")
            doc = _extract_module_docstring(txt)
            summary = doc.splitlines()[0].lstrip("# ").strip() if doc else ""
            summary = summary.replace("\u2014", ", ")
            defs, _thms, _ex = _extract_lean_decls(full, repo_root)
            file_items.append(
                {
                    "rel_under_rts": rel_under_rts,
                    "repo_rel": repo_rel,
                    "summary": summary,
                    "decls": [asdict(d) for d in defs[:4]],
                    "url": f"{GITHUB_BLOB}/{repo_rel}",
                }
            )
        groups.append(
            CoreDefGroup(
                description=cols[1].replace("\u2014", ", "),
                files=file_items,
            )
        )
    return groups


def _parse_sympy_suites(repo_root: pathlib.Path) -> list[SympySuite]:
    """Parse docstrings and test names from ``proofs/sympy/test_*.py``."""
    suites: list[SympySuite] = []
    for fpath in sorted((repo_root / "proofs" / "sympy").glob("test_*.py")):
        src = fpath.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(fpath))
        doc = ast.get_docstring(tree) or ""
        first_line = doc.strip().splitlines()[0] if doc.strip() else ""
        first_line = first_line.replace("\u2014", ", ")
        tests = [
            node.name
            for node in tree.body
            if isinstance(node, ast.FunctionDef)
            and node.name.startswith("test_")
        ]
        rel = fpath.relative_to(repo_root).as_posix()
        suites.append(
            SympySuite(
                name=fpath.name,
                rel_path=rel,
                summary=first_line,
                tests=tests,
                url=f"{GITHUB_BLOB}/{rel}",
            )
        )
    return suites


def _render_wrapper_md(
    w: WrapperDoc,
    rows: list[StatementRow],
    prev_w: WrapperDoc | None = None,
    next_w: WrapperDoc | None = None,
) -> str:
    """Render one scannable Lean wrapper page with progressive disclosure."""
    matched = [r for r in rows if r.label == w.label]
    if w.paper_num == 2 and w.module_name == "AutomaticStep":
        matched = [r for r in rows if r.label in {"alg:step", "thm:automatic"}]

    pill_cls = "rts-pill-ray" if w.paper_num == 1 else "rts-pill-thermo"
    meta_items = [
        f'<span class="rts-pill {pill_cls}">{w.paper}</span>',
        f'<a href="{w.github_url}"><code>{w.module_name}.lean</code> '
        f"({w.n_lines} lines)</a>",
    ]
    if matched:
        for r in matched:
            meta_items.append(
                '<span class="rts-pill rts-pill-good">'
                f"<code>{r.label}</code> ({r.status})</span>"
            )
    code_pair = _CODE_LINKS.get((w.paper_num, w.module_name))
    if code_pair is not None:
        py_rel, py_sym = code_pair
        meta_items.append(
            '<span class="rts-meta-item">Python: '
            f'<a href="{GITHUB_BLOB}/{py_rel}">'
            f"<code>{py_sym}</code></a></span>"
        )

    lines: list[str] = [
        f"# {w.title}",
        "",
        '<div class="rts-meta-bar">' + " · ".join(meta_items) + "</div>",
        "",
    ]
    if matched:
        trust_notes = [
            f"`{r.label}` ({r.number}): *{r.still_on_trust}*"
            for r in matched
        ]
        lines.append("**Still on trust:** " + "; ".join(trust_notes))
        lines.append("")

    if w.supp_intuition:
        lines.append('!!! tip "Intuition"')
        _append_indented(lines, "", w.supp_intuition)
        lines.append("")

    if w.paper_quote:
        lines.append("## Paper Statement")
        lines.append("")
        quote_fmt = _format_quote_math(w.paper_quote)
        for qline in quote_fmt.splitlines():
            lines.append(f"> {qline}" if qline.strip() else ">")
        lines.append("")

    fig_pair = _FIGURE_LINKS.get((w.paper_num, w.module_name))
    if fig_pair is not None:
        fig_rel, fig_cap = fig_pair
        lines.append('<figure class="rts-figure">')
        lines.append(
            f'  <img src="../../../assets/figures/{fig_rel}" alt="{fig_cap}">'
        )
        lines.append(f"  <figcaption>{fig_cap}</figcaption>")
        lines.append("</figure>")
        lines.append("")

    if w.main_theorems:
        lines.append("## Headline Lean 4 Signature")
        lines.append("")
        for thm in w.main_theorems:
            lines.append(
                f"**[`{thm.name}`]({thm.url})** (line {thm.line})"
            )
            lines.append("")
            lines.append("```lean")
            lines.append(thm.signature)
            lines.append("```")
            lines.append("")

    has_tabs = any(
        (
            w.differences,
            w.where_to_look,
            w.notation,
            w.supp_role,
            w.supp_mirror,
            w.supp_architecture,
        )
    )
    if has_tabs:
        lines.append("## Reference Details")
        lines.append("")
        if w.differences:
            lines.append('=== "Paper vs. Lean Differences"')
            lines.append("")
            _append_indented(lines, "", w.differences)
            lines.append("")
        if w.where_to_look or w.notation:
            lines.append('=== "Where to Look & Notation"')
            lines.append("")
            if w.where_to_look:
                _append_indented(
                    lines, "**Where to look.** ", w.where_to_look
                )
                lines.append("")
            if w.notation:
                _append_indented(lines, "**Lean notation.** ", w.notation)
                lines.append("")
        if w.supp_role or w.supp_mirror or w.supp_architecture:
            lines.append('=== "Supplement Roadmap & Mirror Link"')
            lines.append("")
            if w.supp_role:
                _append_indented(
                    lines, "**Role in the paper.** ", w.supp_role
                )
                lines.append("")
            if w.supp_mirror:
                _append_indented(
                    lines, "**Mirror viewpoint.** ", w.supp_mirror
                )
                lines.append("")
            if w.supp_architecture:
                _append_indented(
                    lines, "**Proof architecture.** ", w.supp_architecture
                )
                lines.append("")
            if w.supp_source:
                lines.append(
                    f"    *Source supplement section:* [`{w.supp_source}`]"
                    f"({GITHUB_BLOB}/{w.supp_source})."
                )
                lines.append("")

    if w.definitions:
        lines.append(
            f'??? note "Local Lean Definitions ({len(w.definitions)})"'
        )
        lines.append("")
        for df in w.definitions:
            lines.append(
                f"    **[`{df.name}`]({df.url})** (line {df.line})"
            )
            lines.append("")
            lines.append("    ```lean")
            for sline in df.signature.splitlines():
                lines.append(f"    {sline}")
            lines.append("    ```")
            lines.append("")

    if w.examples:
        lines.append(
            f'??? tip "Non-Vacuity Examples ({len(w.examples)})"'
        )
        lines.append("")
        lines.append(
            "    These Lean theorems instantiate the hypotheses on concrete "
            "models so the statement cannot hold vacuously:"
        )
        lines.append("")
        for ex in w.examples:
            lines.append(f"    - [`{ex.name}`]({ex.url}) (line {ex.line})")
        lines.append("")

    prev_link = (
        f'<a href="../{prev_w.slug}/">&larr; {prev_w.module_name}</a>'
        if prev_w is not None
        else "<span></span>"
    )
    next_link = (
        f'<a href="../{next_w.slug}/">{next_w.module_name} &rarr;</a>'
        if next_w is not None
        else "<span></span>"
    )
    lines.append('<nav class="rts-pager" aria-label="Wrapper navigation">')
    lines.append(f"  {prev_link}")
    lines.append('  <a href="../">Paper Index</a>')
    lines.append('  <a href="../../explorer/">Explorer</a>')
    lines.append(f"  {next_link}")
    lines.append("</nav>")
    lines.append("")
    return "\n".join(lines)


def _render_paper_index(
    paper_num: int,
    paper_title: str,
    wrappers: list[WrapperDoc],
    appendix_wrappers: list[dict[str, str]],
    rows: list[StatementRow],
    ledger_rel: str,
) -> str:
    """Render ``proofs/paper1/index.md`` or ``proofs/paper2/index.md``."""
    p_rows = [r for r in rows if r.paper_num == paper_num]
    proved = sum(1 for r in p_rows if r.status == "Proved")
    algos = sum(1 for r in p_rows if r.status == "Definition")
    mermaid_block = (
        [
            "```mermaid",
            "flowchart TD",
            '  step["Alg. 1 & Prop. 1: One Step"]',
            '  weak["Thm. 2: Weak Noise"]',
            '  others["Prop. 3: Other Samplers"]',
            '  strong["Thm. 4: Strong Noise"]',
            '  times["Prop. 5: Times"]',
            '  ref["Prop. 6: Refreshes"]',
            '  floor["Thm. 7: Floor"]',
            '  temps["Prop. 8: Temperatures"]',
            '  col["Thm. 9: Collapse"]',
            '  pos["Prop. 10: Noise by Position"]',
            '  test["Thm. 11: Exact-Gradient Test"]',
            '  btest["Prop. 12: Batch Test"]',
            "  step --> weak",
            "  step --> others",
            "  step --> strong",
            "  strong --> times",
            "  times --> ref",
            "  ref --> floor",
            "  step --> temps",
            "  temps --> col",
            "  temps --> pos",
            "  step --> test",
            "  test --> btest",
            "```",
        ]
        if paper_num == 1
        else [
            "```mermaid",
            "flowchart TD",
            '  kick["Alg. 1 & Prop. 1-3: Kick and Halves"]',
            '  bias["Thm. 4 & 11: Second-Order Bias"]',
            '  ep["Prop. 5: Shuffled Epochs"]',
            '  rule["Thm. 6: Step Rule"]',
            '  auto["Alg. 2 & Thm. 7: Automatic Step"]',
            '  many["Thm. 8: Many Data"]',
            '  price["Thm. 9: Lower Bound"]',
            '  cost["Thm. 10: Thermostat Cost"]',
            "  kick --> bias",
            "  kick --> ep",
            "  kick --> rule",
            "  rule --> auto",
            "  auto --> many",
            "  kick --> price",
            "  rule --> cost",
            "  price --> cost",
            "```",
        ]
    )

    lines = [
        f"# Paper {paper_num} Lean 4 Wrappers",
        "",
        f"*{paper_title}*",
        "",
        f"This index covers **{len(wrappers)} main-paper wrapper files** "
        f"mapping every numbered statement in Paper {paper_num} to its Lean 4 "
        f"specification. Across Paper {paper_num} and its online supplement, "
        f"the ledger [`{ledger_rel}`]({GITHUB_BLOB}/{ledger_rel}) tracks "
        f"**{len(p_rows)} statements** ({proved} proved in full, {algos} "
        "algorithm definitions, 0 left on trust).",
        "",
        "## Proof-Dependency Roadmap",
        "",
        *mermaid_block,
        "",
        "## Main-Paper Wrappers",
        "",
        "| Wrapper | Label | Python Code | Lean Lines | Supplement Role |",
        "|---|---|---|---:|---|",
    ]
    for w in wrappers:
        short_role = _first_sentence(w.supp_role) if w.supp_role else w.title
        code_pair = _CODE_LINKS.get((w.paper_num, w.module_name))
        py_cell = (
            f"[`{code_pair[1]}`]({GITHUB_BLOB}/{code_pair[0]})"
            if code_pair is not None
            else "theory"
        )
        lines.append(
            f"| [`{w.module_name}.lean`]({w.slug}.md) | `{w.label}` | "
            f"{py_cell} | {w.n_lines} | {short_role} |"
        )
    lines.extend(
        [
            "",
            "## Appendix & Shared Wrapper Files",
            "",
            "These additional files under `proofs/lean/RTS/Paper/` state "
            "online-appendix results or shared definitions imported by the "
            "main wrappers:",
            "",
            "| File | Description |",
            "|---|---|",
        ]
    )
    for app in appendix_wrappers:
        if app["paper"] == f"Paper {paper_num}":
            lines.append(
                f"| [`{app['module']}.lean`]({app['url']}) | {app['title']} |"
            )
    lines.extend(
        [
            "",
            "Read the [30-minute audit guide](../audit-guide.md) for the "
            "recommended review order, or filter all 129 statements in the "
            "[Interactive Proof Explorer](../explorer.md).",
            "",
        ]
    )
    return "\n".join(lines)


def _render_core_defs_md(groups: list[CoreDefGroup]) -> str:
    """Render ``proofs/core-definitions.md``."""
    lines = [
        "# Core Definitions to Inspect",
        "",
        "A proof checker confirms that every theorem follows from Lean's "
        "axioms, but a human reader confirms that the definitions match the "
        "intended mathematics. The table below comes directly from "
        f"[`proofs/README.md`]({GITHUB_BLOB}/proofs/README.md) and lists all "
        f"**{len(groups)} core definition groups** behind the 25 main-paper "
        "wrappers.",
        "",
    ]
    for idx, grp in enumerate(groups, start=1):
        lines.append(f"## {idx}. {grp.description}")
        lines.append("")
        for item in grp.files:
            rel_rts = str(item["rel_under_rts"])
            url = str(item["url"])
            summary = str(item["summary"])
            lines.append(f"**[`RTS/{rel_rts}`]({url})**")
            if summary:
                lines.append(f": {summary}")
            lines.append("")
            decls = item["decls"]
            if isinstance(decls, list) and decls:
                for d in decls:
                    if isinstance(d, dict):
                        lines.append("```lean")
                        lines.append(str(d["signature"]))
                        lines.append("```")
                        lines.append("")
    lines.extend(
        [
            "---",
            "",
            "Continue to the [Interactive Proof Explorer](explorer.md) or "
            "return to the [30-minute audit guide](audit-guide.md).",
            "",
        ]
    )
    return "\n".join(lines)


def _render_sympy_md(suites: list[SympySuite]) -> str:
    """Render ``proofs/sympy-suites.md``."""
    total_tests = sum(len(s.tests) for s in suites)
    lines = [
        "# SymPy Symbolic Verification Suites",
        "",
        "Lean proves defining equations, inequalities, and convergence "
        "limits, while these "
        f"**{len(suites)} SymPy suites** ({total_tests} test functions) under "
        f"[`proofs/sympy/`]({GITHUB_BLOB}/proofs/sympy) check exact algebraic "
        "expansions, rational coefficients, and numerical digits printed in "
        "the manuscripts.",
        "",
        "Run all suites locally after installing `pip install \".[proofs]\"`:",
        "",
        "```bash",
        "python -m pytest proofs/sympy",
        "```",
        "",
        "| Suite | Tests | Summary |",
        "|---|---:|---|",
    ]
    for s in suites:
        lines.append(
            f"| [`{s.name}`]({s.url}) | {len(s.tests)} | {s.summary} |"
        )
    lines.extend(["", "## Test Functions by Suite", ""])
    for s in suites:
        lines.append(f"### [`{s.name}`]({s.url})")
        lines.append("")
        if s.summary:
            lines.append(s.summary)
            lines.append("")
        if s.tests:
            joined = ", ".join(f"`{t}`" for t in s.tests)
            lines.append(f"Functions: {joined}")
        else:
            lines.append("Script executes checks directly at module level.")
        lines.append("")
    return "\n".join(lines)


def render_all(
    repo_root: pathlib.Path,
) -> tuple[dict[str, str], dict[str, object]]:
    """Build every generated docs file and the Explorer summary dict."""
    proofs_root = repo_root / "proofs"
    modules_map = _parse_modules_map(proofs_root)
    topics, modules, edges, total_lines = _parse_topics_and_modules(repo_root)
    p1_rows = _parse_ledger(
        repo_root,
        "LEDGER_raytracer.md",
        "Paper 1",
        1,
        modules_map,
    )
    p2_rows = _parse_ledger(
        repo_root,
        "LEDGER_thermostat.md",
        "Paper 2",
        2,
        modules_map,
    )
    all_rows = p1_rows + p2_rows
    wrappers = _parse_wrappers(repo_root, modules_map)
    appendix_wrappers = _parse_appendix_wrappers(repo_root)
    core_defs = _parse_core_definitions(repo_root)
    sympy_suites = _parse_sympy_suites(repo_root)

    total_files = len(list((proofs_root / "lean" / "RTS").rglob("*.lean")))
    summary: dict[str, object] = {
        "lean_files": total_files,
        "non_index_modules": len(modules),
        "lean_lines": total_lines,
        "audited_declarations": 21916,
        "explicit_theorems": 18423,
        "sorry_count": 0,
        "external_checkers": ["nanoda", "con-ron", "con-leche"],
        "ledger_total": len(all_rows),
        "ledger_proved": sum(1 for r in all_rows if r.status == "Proved"),
        "ledger_algos": sum(1 for r in all_rows if r.status == "Definition"),
        "ledger_on_trust": sum(
            1
            for r in all_rows
            if r.still_on_trust.rstrip(".").lower()
            not in {"nothing", "definition"}
        ),
        "paper1_total": len(p1_rows),
        "paper2_total": len(p2_rows),
        "main_wrappers": len(wrappers),
        "paper1_wrappers": sum(1 for w in wrappers if w.paper_num == 1),
        "paper2_wrappers": sum(1 for w in wrappers if w.paper_num == 2),
        "appendix_wrappers": len(appendix_wrappers),
        "core_definitions": len(core_defs),
        "sympy_suites": len(sympy_suites),
    }

    explorer_payload = {
        "summary": summary,
        "statements": [asdict(r) for r in all_rows],
        "topics": [asdict(t) for t in topics],
        "edges": edges,
        "modules": [asdict(m) for m in modules],
        "sympy": [asdict(s) for s in sympy_suites],
        "appendix_wrappers": appendix_wrappers,
    }

    files: dict[str, str] = {
        "assets/data/proofs_index.json": json.dumps(
            explorer_payload, ensure_ascii=False, separators=(",", ":")
        ),
        "proofs/paper1/index.md": _render_paper_index(
            1,
            "Constant-Speed Ray Tracing MCMC: Implicit Friction, Scaling "
            "Limits, and Boundaries Under Exact and Noisy Gradients",
            [w for w in wrappers if w.paper_num == 1],
            appendix_wrappers,
            all_rows,
            "proofs/LEDGER_raytracer.md",
        ),
        "proofs/paper2/index.md": _render_paper_index(
            2,
            "Self-Tuning Matrix-Free Directional Friction for Stochastic "
            "Gradient MCMC",
            [w for w in wrappers if w.paper_num == 2],
            appendix_wrappers,
            all_rows,
            "proofs/LEDGER_thermostat.md",
        ),
        "proofs/core-definitions.md": _render_core_defs_md(core_defs),
        "proofs/sympy-suites.md": _render_sympy_md(sympy_suites),
    }
    for pnum in (1, 2):
        group = [w for w in wrappers if w.paper_num == pnum]
        for idx, w in enumerate(group):
            prev_w = group[idx - 1] if idx > 0 else None
            next_w = group[idx + 1] if idx + 1 < len(group) else None
            uri = f"proofs/paper{w.paper_num}/{w.slug}.md"
            files[uri] = _render_wrapper_md(w, all_rows, prev_w, next_w)
    return files, summary


def render_home_stats_html(summary: dict[str, object]) -> str:
    """Render the generated archive KPI ribbon for ``docs/index.md``."""
    return (
        '<div class="rts-stats" role="region" '
        'aria-label="Formal verification archive summary">\n'
        f'  <div class="rts-stat"><strong>{summary["lean_files"]:,}</strong>'
        '<span>Lean 4 files</span></div>\n'
        f'  <div class="rts-stat"><strong>{summary["lean_lines"]:,}</strong>'
        '<span>Lines of Lean</span></div>\n'
        f'  <div class="rts-stat">'
        f'<strong>{summary["audited_declarations"]:,}</strong>'
        '<span>Audited declarations</span></div>\n'
        f'  <div class="rts-stat">'
        f'<strong>{summary["ledger_proved"]} + '
        f'{summary["ledger_algos"]}</strong>'
        '<span>Proved + alg. defs</span></div>\n'
        f'  <div class="rts-stat">'
        f'<strong>{summary["main_wrappers"]} + '
        f'{summary["core_definitions"]}</strong>'
        '<span>Wrappers + core defs</span></div>\n'
        f'  <div class="rts-stat"><strong>{summary["sorry_count"]}</strong>'
        '<span>sorries (3 checkers)</span></div>\n'
        "</div>\n"
    )


def _check_outputs(
    files: dict[str, str],
    summary: dict[str, object],
) -> list[str]:
    """Validate counts and verify zero leaked custom LaTeX macros."""
    errors: list[str] = []
    expected = {
        "paper1_total": 77,
        "paper2_total": 52,
        "ledger_total": 129,
        "ledger_on_trust": 0,
        "main_wrappers": 25,
        "paper1_wrappers": 13,
        "paper2_wrappers": 12,
        "core_definitions": 12,
        "lean_files": 1691,
        "non_index_modules": 1673,
        "lean_lines": 409425,
        "sympy_suites": 18,
    }
    for key, exp in expected.items():
        got = summary.get(key)
        if got != exp:
            errors.append(f"summary[{key!r}] expected {exp}, got {got}")

    for uri, content in files.items():
        if uri.endswith(".json"):
            # Skip raw LaTeX notation inside Lean paper ledger excerpts.
            continue
        for macro in _FORBIDDEN_MACROS:
            if macro in content:
                idx = content.find(macro)
                snippet = content[max(0, idx - 25) : idx + 35].replace(
                    "\n", " "
                )
                errors.append(
                    f"unexpanded macro {macro!r} in {uri}: {snippet!r}"
                )
        if "\u2014" in content:
            errors.append(f"em-dash found in generated file {uri}")
        if "/mnt/d/" in content or "/home/joshspeagle/" in content:
            errors.append(f"local path leak in generated file {uri}")
        pill_re = r'<span class="rts-pill[^"]*">[^<]*</span>'
        for pill in re.findall(pill_re, content):
            if "`" in pill:
                errors.append(f"literal backtick inside pill in {uri}: {pill}")
        for bad in (
            "Supp. (",
            "main paper (",
            "Ornstein to Uhlenbeck",
            r"It\^o",
            "This section proves Paper 1 Prop |",
            "This section proves Paper 2 Prop |",
            "Prop |",
            "Thm |",
        ):
            if bad in content:
                errors.append(f"bad generated text {bad!r} in {uri}")
    return errors


def main() -> int:
    """CLI entry point for validation and optional local preview export."""
    parser = argparse.ArgumentParser(
        description="Build or validate generated proof-archive docs."
    )
    parser.add_argument(
        "--repo-root",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parents[2],
        help="Repository root directory.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Validate counts and macro expansion without writing files.",
    )
    parser.add_argument(
        "--write-json",
        type=pathlib.Path,
        default=None,
        help="Optional path to write proofs_index.json for debugging.",
    )
    args = parser.parse_args()

    files, summary = render_all(args.repo_root.resolve())
    print(
        f"Generated {len(files)} files: "
        f"{summary['ledger_total']} ledger rows "
        f"({summary['paper1_total']} Paper 1 + "
        f"{summary['paper2_total']} Paper 2), "
        f"{summary['main_wrappers']} main wrappers, "
        f"{summary['core_definitions']} core defs, "
        f"{summary['lean_files']} Lean files "
        f"({summary['lean_lines']:,} lines), "
        f"{summary['sympy_suites']} SymPy suites."
    )
    if args.write_json is not None:
        args.write_json.parent.mkdir(parents=True, exist_ok=True)
        args.write_json.write_text(
            files["assets/data/proofs_index.json"], encoding="utf-8"
        )
    if args.check:
        errors = _check_outputs(files, summary)
        if errors:
            for err in errors:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        print("check: OK (all counts match, 0 unexpanded macros, 0 leaks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
