# SPDX-License-Identifier: MIT
"""MkDocs hooks that generate proof-archive pages and Explorer JSON at build.

No generated proof-explorer pages are committed to ``docs/``; every build
reads ``proofs/`` and ``papers/*/supplement/proofs/*.tex`` directly so the
published site matches the repository snapshot.
"""

from __future__ import annotations

from html.parser import HTMLParser
import json
import logging
import pathlib
import sys
from typing import Any
import urllib.parse

from mkdocs.config.defaults import MkDocsConfig
from mkdocs.structure.files import File
from mkdocs.structure.files import Files
from mkdocs.structure.pages import Page

LOG = logging.getLogger("mkdocs.hooks.rtsampler")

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


class _InternalRefParser(HTMLParser):
    """Collect ``href`` and ``src`` attributes from HTML elements."""

    def __init__(self) -> None:
        super().__init__()
        self.refs: list[tuple[str, str, str]] = []

    def handle_starttag(
        self, tag: str, attrs: list[tuple[str, str | None]]
    ) -> None:
        attr_map = dict(attrs)
        for attr in ("href", "src"):
            val = attr_map.get(attr)
            if tag in {"a", "img", "script", "link"} and val is not None:
                self.refs.append((tag, attr, val))


def on_post_build(config: MkDocsConfig) -> None:
    """Verify every internal HTML link, asset, and Explorer wrapper URL."""
    site_dir = pathlib.Path(str(config.site_dir)).resolve()
    site_url = str(config.site_url or "https://localhost/")
    if not site_url.endswith("/"):
        site_url += "/"
    parsed_site = urllib.parse.urlparse(site_url)
    site_netloc = parsed_site.netloc
    site_prefix = parsed_site.path

    broken: list[str] = []
    checked = 0
    html_files = sorted(site_dir.rglob("*.html"))
    for html_path in html_files:
        rel = html_path.relative_to(site_dir).as_posix()
        base_url = site_url + ("" if rel == "index.html" else rel)
        parser = _InternalRefParser()
        parser.feed(html_path.read_text(encoding="utf-8", errors="ignore"))
        for tag, attr, target in parser.refs:
            if not target or target.startswith(
                ("#", "mailto:", "javascript:", "data:")
            ):
                continue
            resolved = urllib.parse.urlparse(
                urllib.parse.urljoin(base_url, target)
            )
            if resolved.netloc != site_netloc or not resolved.path.startswith(
                site_prefix
            ):
                continue
            checked += 1
            sub = urllib.parse.unquote(resolved.path[len(site_prefix) :])
            if not sub or sub.endswith("/"):
                ok = (site_dir / sub / "index.html").is_file()
            else:
                cand = site_dir / sub
                ok = cand.is_file() or (cand / "index.html").is_file()
            if not ok:
                broken.append(
                    f"{rel}: <{tag} {attr}={target!r}> -> {resolved.path}"
                )

    index_json = site_dir / "assets" / "data" / "proofs_index.json"
    if index_json.is_file():
        payload = json.loads(index_json.read_text(encoding="utf-8"))
        for row in payload.get("statements", []):
            wp = row.get("wrapper_page")
            if wp:
                checked += 1
                if not (site_dir / wp / "index.html").is_file():
                    broken.append(
                        f"proofs_index.json: {row.get('label')} -> {wp}"
                    )

    if broken:
        details = "\n  ".join(broken)
        raise RuntimeError(
            f"Found {len(broken)} broken internal reference(s):\n  {details}"
        )
    LOG.info(
        "Verified %d internal references across %d HTML files (0 broken).",
        checked,
        len(html_files),
    )
