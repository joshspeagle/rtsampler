# SPDX-License-Identifier: MIT
"""MkDocs hooks that generate proof-archive pages and Explorer JSON at build.

No generated proof-explorer pages are committed to ``docs/``; every build
reads ``proofs/`` and ``papers/*/supplement/proofs/*.tex`` directly so the
published site matches the repository snapshot.
"""

from __future__ import annotations

import pathlib
import sys
from typing import Any

from mkdocs.config.defaults import MkDocsConfig
from mkdocs.structure.files import File
from mkdocs.structure.files import Files
from mkdocs.structure.pages import Page

try:
    import build_proofs_data
except ModuleNotFoundError:  # pragma: no cover
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    import build_proofs_data

INDEX_URI = "index.md"
STATS_BEGIN = "<!-- BEGIN GENERATED ARCHIVE STATS -->"
STATS_END = "<!-- END GENERATED ARCHIVE STATS -->"
_STATE: dict[str, Any] = {}


def on_files(files: Files, config: MkDocsConfig) -> Files:
    """Inject generated proof pages and JSON into the MkDocs file set."""
    repo_root = pathlib.Path(str(config.config_file_path)).resolve().parent
    generated, summary = build_proofs_data.render_all(repo_root)
    _STATE["summary"] = summary
    for uri, content in generated.items():
        stale = files.get_file_from_path(uri)
        if stale is not None:
            files.remove(stale)
        files.append(File.generated(config, uri, content=content))
    return files


def on_page_markdown(
    markdown: str,
    page: Page,
    config: MkDocsConfig,
    files: Files,
) -> str:
    """Replace the archive stats placeholder on the home page."""
    del config, files
    if page.file.src_uri != INDEX_URI or "summary" not in _STATE:
        return markdown
    if STATS_BEGIN not in markdown or STATS_END not in markdown:
        return markdown
    start = markdown.index(STATS_BEGIN)
    end = markdown.index(STATS_END) + len(STATS_END)
    block = (
        f"{STATS_BEGIN}\n"
        f"{build_proofs_data.render_home_stats_html(_STATE['summary'])}"
        f"{STATS_END}"
    )
    return markdown[:start] + block + markdown[end:]
