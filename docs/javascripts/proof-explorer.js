/* Interactive Lean 4 Proof Archive Explorer.
 * Loads assets/data/proofs_index.json relative to the site root so it works
 * identically under /, /rtsampler/, or local preview subpaths.
 */
(function () {
  "use strict";

  const SVG_NS = "http://www.w3.org/2000/svg";

  function siteRootUrl() {
    const script = document.querySelector('script[src*="proof-explorer.js"]');
    if (script && script.src) {
      return new URL("../", script.src);
    }
    return new URL("../../", window.location.href);
  }

  function svgEl(parent, tag, attrs, text) {
    const node = document.createElementNS(SVG_NS, tag);
    if (attrs) {
      Object.keys(attrs).forEach((k) => node.setAttribute(k, String(attrs[k])));
    }
    if (text !== undefined) {
      node.textContent = text;
    }
    if (parent) {
      parent.appendChild(node);
    }
    return node;
  }

  function esc(str) {
    return String(str || "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function renderExplorer(host, data) {
    const rootUrl = siteRootUrl();
    const state = {
      q: "",
      paper: "all",
      section: "all",
      kind: "all",
      expanded: null,
      topic: "Paper",
      modQ: "",
    };

    host.innerHTML = [
      '<h2>Statement Ledger Search (' + data.summary.ledger_total + ' Statements)</h2>',
      '<div class="rts-presets" role="group" aria-label="Statement quick filters">' +
        '<button type="button" class="rts-btn" data-quick="all">All (' + data.summary.ledger_total + ')</button>' +
        '<button type="button" class="rts-btn" data-quick="main">Main Paper (' + data.statements.filter((r) => r.section === "Main Paper").length + ')</button>' +
        '<button type="button" class="rts-btn" data-quick="algo">Algorithms (' + data.summary.ledger_algos + ')</button>' +
        '<button type="button" class="rts-btn" data-quick="sympy" title="Ledger rows explicitly citing a SymPy test function (see SymPy Suites tab for all 18 suites)">With SymPy (' + data.statements.filter((r) => (r.sympy_tests || []).length > 0).length + ')</button>' +
        '<button type="button" class="rts-btn" data-quick="p1">Paper 1 (' + data.summary.paper1_total + ')</button>' +
        '<button type="button" class="rts-btn" data-quick="p2">Paper 2 (' + data.summary.paper2_total + ')</button>' +
      '</div>',
      '<div class="rts-explorer-filters">',
      '  <input type="search" data-f="q" placeholder="Search label, title, theorem..." aria-label="Search statements">',
      '  <select data-f="paper" aria-label="Filter by paper">',
      '    <option value="all">All papers</option>',
      '    <option value="Paper 1">Paper 1 (Ray Tracer)</option>',
      '    <option value="Paper 2">Paper 2 (Thermostat)</option>',
      '  </select>',
      '  <select data-f="section" aria-label="Filter by section">',
      '    <option value="all">All sections</option>',
      '    <option value="Main Paper">Main Paper</option>',
      '    <option value="Supplement Part II">Supplement Part II</option>',
      '    <option value="Supplement Part III">Supplement Part III</option>',
      '  </select>',
      '  <select data-f="kind" aria-label="Filter by statement kind">',
      '    <option value="all">All kinds</option>',
      '    <option value="Theorem">Theorem</option>',
      '    <option value="Proposition">Proposition</option>',
      '    <option value="Lemma">Lemma</option>',
      '    <option value="Corollary">Corollary</option>',
      '    <option value="Algorithm">Algorithm</option>',
      '  </select>',
      '</div>',
      '<div class="rts-count-line" data-stmt-count></div>',
      '<div class="rts-table-wrap"><table class="rts-table">',
      '  <thead><tr><th>Paper</th><th>Statement</th><th>Label</th><th>Kind</th><th>Status</th><th>Links</th></tr></thead>',
      '  <tbody data-stmt-body></tbody>',
      '</table></div>',
      '<h2>16-Topic Archive Dependency Graph (' + data.summary.non_index_modules.toLocaleString() + ' Non-Index Modules)</h2>',
      '<p>Select any topic box to highlight its direct Lean import dependencies and browse every module inside that topic.</p>',
      '<div class="rts-dag-legend">' +
        '<span><i class="rts-swatch rts-swatch-sel"></i>Selected topic</span>' +
        '<span><i class="rts-swatch rts-swatch-ray"></i>Imports from</span>' +
        '<span><i class="rts-swatch rts-swatch-amber"></i>Imported by</span>' +
        '<span>Layer 0 (top): Foundations &rarr; Layer 4 (bottom): Paper Wrappers</span>' +
      '</div>',
      '<div class="rts-dag-wrap"><svg viewBox="0 0 920 350" role="img" aria-label="Lean topic import dependency graph" data-dag></svg></div>',
      '<div class="rts-count-line" data-topic-meta></div>',
      '<input type="search" data-f="modQ" placeholder="Filter modules in selected topic..." aria-label="Filter modules" style="width:100%;max-width:420px;padding:0.42rem 0.65rem;border:1px solid var(--rt-border);border-radius:6px;background:var(--rt-bg);color:var(--rt-ink);font-size:0.76rem;">',
      '<div class="rts-module-list" data-mod-list></div>',
    ].join("");

    const qIn = host.querySelector('[data-f="q"]');
    const pSel = host.querySelector('[data-f="paper"]');
    const sSel = host.querySelector('[data-f="section"]');
    const kSel = host.querySelector('[data-f="kind"]');
    const quickBtns = Array.from(host.querySelectorAll("[data-quick]"));
    const countEl = host.querySelector("[data-stmt-count]");
    const tbody = host.querySelector("[data-stmt-body]");
    const dagSvg = host.querySelector("[data-dag]");
    const topicMeta = host.querySelector("[data-topic-meta]");
    const modQIn = host.querySelector('[data-f="modQ"]');
    const modList = host.querySelector("[data-mod-list]");

    state.sympyOnly = false;
    state.quick = "all";

    function renderStatements() {
      const q = state.q.trim().toLowerCase();
      quickBtns.forEach((b) => {
        b.setAttribute("aria-pressed", String(b.dataset.quick === state.quick));
      });
      const filtered = data.statements.filter((r) => {
        if (state.paper !== "all" && r.paper !== state.paper) return false;
        if (state.section !== "all" && r.section !== state.section) return false;
        if (state.kind !== "all" && r.kind !== state.kind) return false;
        if (state.sympyOnly && !(r.sympy_tests || []).length) return false;
        if (!q) return true;
        const hay = [
          r.paper, r.section, r.label, r.number, r.title,
          r.checked_by_plain, r.still_on_trust,
          (r.sympy_tests || []).join(" "),
        ].join(" ").toLowerCase();
        return hay.includes(q);
      });

      const sympyHref = new URL("proofs/sympy-suites/", rootUrl).href;
      countEl.innerHTML =
        `Showing ${filtered.length} of ${data.statements.length} statements ` +
        `(${data.summary.ledger_proved} proved in full, ${data.summary.ledger_algos} algorithm definitions, ` +
        `${data.summary.ledger_on_trust} left on trust; <a href="${esc(sympyHref)}">${data.summary.sympy_suites} SymPy suites</a>).`;
      const parts = [];
      filtered.forEach((r) => {
        const paperPill = r.paper_num === 1 ? "rts-pill-ray" : "rts-pill-thermo";
        const key = `${r.paper_num}:${r.label}`;
        const isOpen = state.expanded === key;
        const wrapHref = r.wrapper_page ? new URL(r.wrapper_page, rootUrl).href : "";
        const linkBits = [];
        if (wrapHref) {
          linkBits.push(`<a href="${esc(wrapHref)}">Wrapper</a>`);
        }
        if (r.lean_refs && r.lean_refs.length) {
          linkBits.push(`<a href="${esc(r.lean_refs[0].url)}" target="_blank" rel="noopener">Lean</a>`);
        }
        parts.push(
          `<tr>` +
            `<td><span class="rts-pill ${paperPill}">${esc(r.paper)}</span></td>` +
            `<td><button type="button" class="rts-stmt-btn" data-expand="${esc(key)}" aria-expanded="${isOpen}">${esc(r.number)}: ${esc(r.title)}</button><br><span style="color:var(--rt-ink-2);font-size:0.68rem;">${esc(r.section)}</span></td>` +
            `<td><code>${esc(r.label)}</code></td>` +
            `<td>${esc(r.kind)}</td>` +
            `<td><span class="rts-pill rts-pill-good">${esc(r.status)}</span></td>` +
            `<td>${linkBits.join(" · ")}</td>` +
          `</tr>`
        );
        if (isOpen) {
          const refsHtml = (r.lean_refs || []).map((lr) =>
            `<a href="${esc(lr.url)}" target="_blank" rel="noopener"><code>${esc(lr.symbol)}</code></a>`
          ).join(", ") || "None listed.";
          const sympyHtml = (r.sympy_tests || []).map((t) => `<code>${esc(t)}</code>`).join(", ");
          parts.push(
            `<tr><td colspan="6" class="rts-detail">` +
              `<p><strong>Checked by:</strong> ${esc(r.checked_by_plain)}</p>` +
              `<p><strong>Lean declarations:</strong> ${refsHtml}</p>` +
              (sympyHtml ? `<p><strong>SymPy tests:</strong> ${sympyHtml}</p>` : "") +
              `<p><strong>Still on trust:</strong> ${esc(r.still_on_trust)}</p>` +
            `</td></tr>`
          );
        }
      });
      if (!filtered.length) {
        parts.push('<tr><td colspan="6" style="color:var(--rt-ink-2);">No matching statements. Try clearing a filter.</td></tr>');
      }
      tbody.innerHTML = parts.join("");
      tbody.querySelectorAll("[data-expand]").forEach((btn) => {
        btn.addEventListener("click", () => {
          const k = btn.dataset.expand;
          state.expanded = state.expanded === k ? null : k;
          renderStatements();
        });
      });
    }

    // Group topics by layer for a clean deterministic layered SVG DAG.
    const layers = [[], [], [], [], []];
    data.topics.forEach((t) => {
      layers[Math.min(4, Math.max(0, t.layer))].push(t);
    });
    const pos = {};
    const nodeW = 104, nodeH = 42;
    const layerY = [36, 102, 168, 234, 300];
    layers.forEach((grp, li) => {
      if (!grp.length) return;
      const gap = grp.length > 1 ? Math.min(112, (880 - nodeW) / (grp.length - 1)) : 0;
      const totalW = (grp.length - 1) * gap + nodeW;
      const startX = (920 - totalW) / 2;
      grp.forEach((t, ti) => {
        pos[t.name] = { x: startX + ti * gap, y: layerY[li], cx: startX + ti * gap + nodeW / 2, cy: layerY[li] + nodeH / 2 };
      });
    });

    function renderDag() {
      dagSvg.textContent = "";
      const sel = state.topic;
      // Draw import arrows (importing topic -> imported topic).
      data.edges.forEach((e) => {
        const a = pos[e.from];
        const b = pos[e.to];
        if (!a || !b) return;
        const active = e.from === sel || e.to === sel;
        const color = e.from === sel ? "var(--rt-ray)" : e.to === sel ? "var(--rt-thermo)" : "var(--rt-border)";
        const sw = active ? Math.min(3.5, 1.2 + Math.log2(e.count + 1) * 0.5) : 0.9;
        const op = active ? 0.9 : 0.35;
        svgEl(dagSvg, "line", {
          x1: a.cx, y1: a.cy, x2: b.cx, y2: b.cy,
          stroke: color, "stroke-width": sw, opacity: op,
        });
      });

      data.topics.forEach((t) => {
        const p = pos[t.name];
        const isSel = t.name === sel;
        const g = svgEl(dagSvg, "g", { class: "rts-dag-node", role: "button", tabindex: "0", "aria-label": `Select topic ${t.name}` });
        svgEl(g, "rect", {
          x: p.x, y: p.y, width: nodeW, height: nodeH, rx: 6,
          fill: isSel ? "var(--rt-accent-fill)" : "var(--rt-surface)",
          stroke: isSel ? "var(--rt-accent-fill)" : "var(--rt-border)",
          "stroke-width": isSel ? 2 : 1.2,
        });
        svgEl(g, "text", {
          x: p.cx, y: p.y + 18, "text-anchor": "middle",
          fill: isSel ? "#0d1117" : "var(--rt-ink)",
          "font-size": 11.5, "font-weight": 700,
        }, t.name);
        svgEl(g, "text", {
          x: p.cx, y: p.y + 33, "text-anchor": "middle",
          fill: isSel ? "#1f2937" : "var(--rt-ink-2)",
          "font-size": 9.8,
        }, `${t.module_count} files`);
        const pick = () => {
          state.topic = t.name;
          renderDag();
          renderModules();
        };
        g.addEventListener("click", pick);
        g.addEventListener("keydown", (ev) => {
          if (ev.key === "Enter" || ev.key === " ") {
            ev.preventDefault();
            pick();
          }
        });
      });
    }

    function renderModules() {
      const info = data.topics.find((t) => t.name === state.topic);
      const mq = state.modQ.trim().toLowerCase();
      const imports = data.edges.filter((e) => e.from === state.topic).map((e) => `${e.to} (${e.count})`);
      const usedBy = data.edges.filter((e) => e.to === state.topic).map((e) => `${e.from} (${e.count})`);
      const mods = data.modules.filter((m) => {
        if (m.topic !== state.topic) return false;
        if (!mq) return true;
        return `${m.name} ${m.key} ${m.description}`.toLowerCase().includes(mq);
      });
      topicMeta.innerHTML =
        `<strong>${esc(state.topic)}</strong>: ${info ? esc(info.description) : ""} ` +
        `(${mods.length} shown, ${info ? info.line_count.toLocaleString() : 0} lines). ` +
        (imports.length ? `Imports from: ${esc(imports.join(", "))}. ` : "") +
        (usedBy.length ? `Imported by: ${esc(usedBy.join(", "))}.` : "");

      const rows = mods.slice(0, 250).map((m) =>
        `<div class="rts-module-row">` +
          `<a href="${esc(m.url)}" target="_blank" rel="noopener"><strong>${esc(m.name)}</strong></a>` +
          (m.key ? ` <code>${esc(m.key)}</code>` : "") +
          `<div style="color:var(--rt-ink-2);">${esc(m.description).replace(/`([^`]+)`/g, "<code>$1</code>")}</div>` +
        `</div>`
      );
      if (mods.length > 250) {
        rows.push(`<div class="rts-module-row" style="color:var(--rt-ink-2);">Showing first 250 of ${mods.length} modules. Narrow with the filter box above.</div>`);
      }
      if (!mods.length) {
        rows.push('<div class="rts-module-row" style="color:var(--rt-ink-2);">No modules match this filter.</div>');
      }
      modList.innerHTML = rows.join("");
    }

    quickBtns.forEach((btn) => {
      btn.addEventListener("click", () => {
        const mode = btn.dataset.quick;
        state.quick = mode;
        state.paper = "all";
        state.section = "all";
        state.kind = "all";
        state.sympyOnly = false;
        state.q = "";
        if (mode === "main") state.section = "Main Paper";
        else if (mode === "algo") state.kind = "Algorithm";
        else if (mode === "sympy") state.sympyOnly = true;
        else if (mode === "p1") state.paper = "Paper 1";
        else if (mode === "p2") state.paper = "Paper 2";
        qIn.value = state.q;
        pSel.value = state.paper;
        sSel.value = state.section;
        kSel.value = state.kind;
        renderStatements();
      });
    });
    qIn.addEventListener("input", () => { state.q = qIn.value; state.quick = "custom"; renderStatements(); });
    pSel.addEventListener("change", () => { state.paper = pSel.value; state.quick = "custom"; renderStatements(); });
    sSel.addEventListener("change", () => { state.section = sSel.value; state.quick = "custom"; renderStatements(); });
    kSel.addEventListener("change", () => { state.kind = kSel.value; state.quick = "custom"; renderStatements(); });
    modQIn.addEventListener("input", () => { state.modQ = modQIn.value; renderModules(); });

    renderStatements();
    renderDag();
    renderModules();
  }

  function mount(host) {
    if (host.dataset.mounted === "1") {
      return;
    }
    host.dataset.mounted = "1";
    host.textContent = "Loading proof archive index...";
    const dataUrl = new URL("assets/data/proofs_index.json", siteRootUrl()).href;
    fetch(dataUrl)
      .then((resp) => {
        if (!resp.ok) {
          throw new Error(`HTTP ${resp.status}`);
        }
        return resp.json();
      })
      .then((data) => renderExplorer(host, data))
      .catch((err) => {
        host.textContent = `Could not load proof archive index (${err.message}). Browse the generated Markdown pages under Paper 1 Wrappers and Paper 2 Wrappers instead.`;
      });
  }

  function init() {
    document.querySelectorAll("[data-proof-explorer]").forEach(mount);
  }

  if (typeof document$ !== "undefined" && document$.subscribe) {
    document$.subscribe(() => init());
  } else if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
