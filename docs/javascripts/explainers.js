/* Deterministic interactive physics widgets matching src/rtsampler/laws.py.
 * Runs in Node for numerical parity testing and in browsers under MkDocs SPA.
 */
(function (root) {
  "use strict";

  const SVG_NS = "http://www.w3.org/2000/svg";

  /* ---------- Exact closed-form laws (parity-tested with laws.py) ---------- */

  function bisectSolve(fn, low, high) {
    let a = low;
    let b = high;
    let fa = fn(a);
    let fb = fn(b);
    while (fa * fb > 0 && b < 1e8) {
      a = b;
      fa = fb;
      b *= 2;
      fb = fn(b);
    }
    // Bisection fallback for exact bracketed roots (100 iterations -> < 1e-15).
    for (let i = 0; i < 100; i += 1) {
      const mid = 0.5 * (a + b);
      const fm = fn(mid);
      if (Math.abs(fm) === 0 || Math.abs(b - a) <= 1e-14 * Math.max(1, Math.abs(mid))) {
        return mid;
      }
      if (fa * fm <= 0) {
        b = mid;
        fb = fm;
      } else {
        a = mid;
        fa = fm;
      }
    }
    return 0.5 * (a + b);
  }

  function rayVariance(h, sigmaSq) {
    const orbit = (rap) => {
      const slope = Math.tanh(0.5 * rap);
      const ratio = (h * h) / (2 * rap);
      return (0.5 * rap * (1 / slope - ratio)) / (1 - ratio * slope);
    };
    const mismatch = (rap) => (rap / h) * (rap / h) - orbit(rap) - sigmaSq;
    const guess = h * Math.sqrt(1 + sigmaSq);
    const rap = bisectSolve(mismatch, Math.max(1e-9, 0.5 * guess), Math.max(1e-6, guess));
    return orbit(rap) - (h * h) / 4;
  }

  function hmcVariance(h, nSteps, sigmaSq) {
    const phase = Math.acos(1 - (h * h) / 2);
    const kicks = 0.5 * nSteps - Math.sin(2 * nSteps * phase) / (4 * Math.sin(phase));
    const denom = Math.sin(nSteps * phase);
    const heating = (h * h * kicks) / (denom * denom);
    return 1 - (h * h) / 4 + sigmaSq * heating;
  }

  function sgldVariance(h, sigmaSq) {
    const h2 = h * h;
    return (4 + sigmaSq * h2) / (4 - h2);
  }

  function sghmcVariance(h, friction, sigmaSq, addedNoise) {
    const total = sigmaSq * h * h + addedNoise;
    return total / (2 * friction * h);
  }

  function scalarFrictionCov(ratio, theta) {
    // Paper 2 Prop. 1: S = (1 - theta) I + theta Sigma / sigma_bar^2.
    // With Sigma = diag(c_hot, c_quiet) and average sigma_bar^2 = (c_hot + c_quiet) / 2.
    const cHot = (2 * ratio) / (ratio + 1);
    const cQuiet = 2 / (ratio + 1);
    return {
      sHot: 1 - theta + theta * cHot,
      sQuiet: 1 - theta + theta * cQuiet,
      cHot,
      cQuiet,
      avg: 1.0,
    };
  }

  const API = {
    rayVariance,
    hmcVariance,
    sgldVariance,
    sghmcVariance,
    scalarFrictionCov,
  };

  if (typeof module !== "undefined" && module.exports) {
    module.exports = API;
  }
  if (!root || !root.document) {
    return;
  }

  function el(parent, tag, attrs, text) {
    const node = document.createElementNS(SVG_NS, tag);
    if (attrs) {
      Object.keys(attrs).forEach((k) => {
        node.setAttribute(k, String(attrs[k]));
      });
    }
    if (text !== undefined) {
      node.textContent = text;
    }
    if (parent) {
      parent.appendChild(node);
    }
    return node;
  }

  function fmt(x, d = 2) {
    return Number.isFinite(x) ? x.toFixed(d) : "n/a";
  }

  /* ---------- Widget 1: Constant-speed noise resilience vs HMC/SGLD/SGHMC ---------- */

  function mountRayNoise(host) {
    if (host.dataset.mounted === "1") {
      return;
    }
    host.dataset.mounted = "1";

    let state = { sigma: 2.5, h: 0.2, preset: "custom" };

    host.innerHTML = [
      '<div class="rts-widget-head">',
      '  <h3 class="rts-widget-title">Explore Implicit Noise Friction vs. Gradient Noise</h3>',
      '  <span class="rts-badge">Exact Gaussian Formulas</span>',
      '</div>',
      '<div class="rts-presets" role="group" aria-label="Noise regime presets">',
      '  <button type="button" class="rts-btn" data-preset="exact">Exact (σ = 0)</button>',
      '  <button type="button" class="rts-btn" data-preset="mod">Moderate Noise (σ = 1.5)</button>',
      '  <button type="button" class="rts-btn" data-preset="strong">Strong Noise (σ = 4)</button>',
      '</div>',
      '<div class="rts-controls">',
      '  <div class="rts-control">',
      '    <label for="rt-sigma"><span>Gradient noise σ</span><span id="rt-sigma-val">2.50</span></label>',
      '    <input id="rt-sigma" type="range" min="0" max="4" step="0.05" value="2.5">',
      '  </div>',
      '  <div class="rts-control">',
      '    <label for="rt-h"><span>Step size h</span><span id="rt-h-val">0.20</span></label>',
      '    <input id="rt-h" type="range" min="0.05" max="0.50" step="0.01" value="0.20">',
      '  </div>',
      '</div>',
      '<div class="rts-svg-grid">',
      '  <div class="rts-svg-wrap"><svg viewBox="0 0 480 280" role="img" aria-label="Stationary variance versus gradient noise" data-plot="curves"></svg></div>',
      '  <div class="rts-svg-wrap"><svg viewBox="0 0 340 280" role="img" aria-label="Unit-sphere tangent noise projection schematic" data-plot="sphere"></svg></div>',
      '</div>',
      '<div class="rts-readout" data-readout></div>',
    ].join("");

    const sigmaIn = host.querySelector("#rt-sigma");
    const hIn = host.querySelector("#rt-h");
    const sigmaVal = host.querySelector("#rt-sigma-val");
    const hVal = host.querySelector("#rt-h-val");
    const svgCurves = host.querySelector('[data-plot="curves"]');
    const svgSphere = host.querySelector('[data-plot="sphere"]');
    const readout = host.querySelector("[data-readout]");
    const buttons = Array.from(host.querySelectorAll("[data-preset]"));

    function render() {
      const sigma = state.sigma;
      const sigmaSq = sigma * sigma;
      const h = state.h;
      const kSteps = Math.max(2, Math.round(Math.PI / (2 * h)));

      sigmaVal.textContent = fmt(sigma, 2);
      hVal.textContent = fmt(h, 2);
      sigmaIn.value = String(sigma);
      hIn.value = String(h);
      buttons.forEach((b) => {
        b.setAttribute("aria-pressed", String(b.dataset.preset === state.preset));
      });

      // Left plot: stationary variance vs sigma in [0, 4], clipped at yMax = 4.0.
      svgCurves.textContent = "";
      const x0 = 54, x1 = 456, y0 = 236, y1 = 26;
      const sx = (s) => x0 + (s / 4) * (x1 - x0);
      const yMax = 4.0;
      const sy = (v) => y0 - (Math.min(yMax, Math.max(0, v)) / yMax) * (y0 - y1);

      // Grid and target line y = 1.
      [0, 1, 2, 3, 4].forEach((yv) => {
        const y = sy(yv);
        el(svgCurves, "line", {
          x1: x0, x2: x1, y1: y, y2: y,
          stroke: yv === 1 ? "var(--rt-good)" : "var(--rt-border)",
          "stroke-width": yv === 1 ? 1.5 : 1,
          "stroke-dasharray": yv === 1 ? "5 4" : "none",
        });
        el(svgCurves, "text", {
          x: x0 - 8, y: y + 4, "text-anchor": "end",
          fill: "var(--rt-ink-2)", "font-size": 11,
        }, String(yv));
      });
      [0, 1, 2, 3, 4].forEach((xv) => {
        const x = sx(xv);
        el(svgCurves, "text", {
          x, y: y0 + 18, "text-anchor": "middle",
          fill: "var(--rt-ink-2)", "font-size": 11,
        }, String(xv));
      });
      el(svgCurves, "line", { x1: x0, x2: x0, y1: y1, y2: y0, stroke: "var(--rt-ink-2)", "stroke-width": 1.2 });
      el(svgCurves, "line", { x1: x0, x2: x1, y1: y0, y2: y0, stroke: "var(--rt-ink-2)", "stroke-width": 1.2 });
      el(svgCurves, "text", {
        x: (x0 + x1) / 2, y: 272, "text-anchor": "middle",
        fill: "var(--rt-ink)", "font-size": 12,
      }, "Gradient noise σ");
      el(svgCurves, "text", {
        x: 16, y: (y0 + y1) / 2, "text-anchor": "middle",
        fill: "var(--rt-ink)", "font-size": 12,
        transform: `rotate(-90 16 ${(y0 + y1) / 2})`,
      }, "Stationary variance");
      el(svgCurves, "text", {
        x: x1 - 4, y: sy(1) - 8, "text-anchor": "end",
        fill: "var(--rt-good)", "font-size": 10.5,
      }, "Exact target = 1");

      const series = [
        { name: "Ray tracer", color: "var(--rt-ray)", dash: "none", fn: (s2) => rayVariance(h, s2) },
        { name: `HMC (K=${kSteps})`, color: "var(--rt-bad)", dash: "6 3", fn: (s2) => hmcVariance(h, kSteps, s2) },
        { name: "SGHMC (γ=1)", color: "var(--rt-thermo)", dash: "3 3", fn: (s2) => sghmcVariance(h, 1.0, s2, 2 * h) },
        { name: "SGLD", color: "var(--rt-neutral)", dash: "2 3", fn: (s2) => sgldVariance(h, s2) },
      ];

      series.forEach((ser) => {
        const pts = [];
        for (let i = 0; i <= 80; i += 1) {
          const s = (4 * i) / 80;
          const v = ser.fn(s * s);
          if (v <= yMax + 0.01) {
            pts.push(`${sx(s).toFixed(1)},${sy(v).toFixed(1)}`);
          } else {
            pts.push(`${sx(s).toFixed(1)},${sy(yMax).toFixed(1)}`);
            break;
          }
        }
        el(svgCurves, "polyline", {
          points: pts.join(" "),
          fill: "none",
          stroke: ser.color,
          "stroke-width": ser.name === "Ray tracer" ? 2.8 : 2.0,
          "stroke-dasharray": ser.dash,
        });
      });

      // Vertical cursor at active sigma.
      const cx = sx(sigma);
      el(svgCurves, "line", {
        x1: cx, x2: cx, y1: y1, y2: y0,
        stroke: "var(--rt-accent)", "stroke-width": 1.3, "stroke-dasharray": "4 3",
      });
      const vRay = rayVariance(h, sigmaSq);
      const vHmc = hmcVariance(h, kSteps, sigmaSq);
      const vSgld = sgldVariance(h, sigmaSq);
      const vSghmc = sghmcVariance(h, 1.0, sigmaSq, 2 * h);

      el(svgCurves, "circle", { cx, cy: sy(vRay), r: 5, fill: "var(--rt-ray)" });
      el(svgCurves, "circle", { cx, cy: sy(vHmc), r: 4.5, fill: "var(--rt-bad)" });
      if (vHmc > yMax) {
        el(svgCurves, "text", {
          x: Math.min(cx + 8, x1 - 92), y: y1 + 14,
          fill: "var(--rt-bad)", "font-size": 10.5, "font-weight": 600,
        }, `HMC off-scale (${fmt(vHmc, 1)})`);
      }

      // Legend top-left.
      series.forEach((ser, idx) => {
        const ly = 36 + idx * 17;
        el(svgCurves, "line", {
          x1: x0 + 12, x2: x0 + 34, y1: ly - 4, y2: ly - 4,
          stroke: ser.color, "stroke-width": 2.4, "stroke-dasharray": ser.dash,
        });
        el(svgCurves, "text", {
          x: x0 + 40, y: ly, fill: "var(--rt-ink)", "font-size": 11,
        }, ser.name);
      });

      // Right plot: unit-sphere velocity tangent projection schematic.
      svgSphere.textContent = "";
      const ox = 165, oy = 152, rad = 92;
      el(svgSphere, "text", {
        x: 170, y: 22, "text-anchor": "middle",
        fill: "var(--rt-ink)", "font-size": 12, "font-weight": 600,
      }, "Velocity Sphere |v| = √D");
      el(svgSphere, "circle", {
        cx: ox, cy: oy, r: rad,
        fill: "none", stroke: "var(--rt-border)", "stroke-width": 2,
      });
      // Initial velocity u pointing right.
      const ux = ox + rad, uy = oy;
      el(svgSphere, "line", {
        x1: ox, y1: oy, x2: ux, y2: uy,
        stroke: "var(--rt-ink-2)", "stroke-width": 2, "stroke-dasharray": "4 3",
      });
      el(svgSphere, "text", {
        x: ux + 8, y: uy + 4, fill: "var(--rt-ink-2)", "font-size": 11,
      }, "u");

      // Angle scales with sqrt(gamma_n * h) for a clear physical visual.
      const gammaN = 0.5 * sigmaSq * h;
      const eta = (sigmaSq * h * h) / 12;
      const ang = Math.min(1.15, Math.atan(Math.sqrt(2 * gammaN)));
      const tx = ox + rad * Math.cos(ang);
      const ty = oy - rad * Math.sin(ang);
      // Tangent orthogonal noise kick.
      const kickY = oy - rad * Math.tan(Math.min(0.85, ang));
      el(svgSphere, "line", {
        x1: ux, y1: uy, x2: ux, y2: kickY,
        stroke: "var(--rt-bad)", "stroke-width": 2.2,
      });
      el(svgSphere, "text", {
        x: ux + 8, y: 0.5 * (uy + kickY) + 4,
        fill: "var(--rt-bad)", "font-size": 10.5,
      }, "noise");
      // Projection back onto sphere.
      el(svgSphere, "line", {
        x1: ux, y1: kickY, x2: tx, y2: ty,
        stroke: "var(--rt-accent)", "stroke-width": 1.6, "stroke-dasharray": "3 3",
      });
      el(svgSphere, "line", {
        x1: ox, y1: oy, x2: tx, y2: ty,
        stroke: "var(--rt-ray)", "stroke-width": 2.8,
      });
      el(svgSphere, "circle", { cx: tx, cy: ty, r: 5, fill: "var(--rt-ray)" });
      el(svgSphere, "circle", { cx: ox, cy: oy, r: 3, fill: "var(--rt-ink)" });
      // Drag contraction marker along u.
      el(svgSphere, "line", {
        x1: tx, y1: ty, x2: tx, y2: oy,
        stroke: "var(--rt-ray)", "stroke-width": 1.4, "stroke-dasharray": "2 2",
      });
      el(svgSphere, "line", {
        x1: tx, y1: oy + 14, x2: ux, y2: oy + 14,
        stroke: "var(--rt-accent)", "stroke-width": 2.2,
      });
      el(svgSphere, "text", {
        x: 0.5 * (tx + ux), y: oy + 34, "text-anchor": "middle",
        fill: "var(--rt-accent)", "font-size": 10.5, "font-weight": 600,
      }, `drag γₙ=${fmt(gammaN, 2)}`);
      el(svgSphere, "text", {
        x: 170, y: 266, "text-anchor": "middle",
        fill: "var(--rt-ink-2)", "font-size": 10.8,
      }, "Orthogonal noise rotates v instead of raising speed");

      let verdict;
      if (sigma === 0) {
        verdict = `With exact gradients (σ = 0), implicit noise friction vanishes (γₙ = 0) and both the ray tracer (${fmt(vRay, 3)}) and unadjusted HMC (${fmt(vHmc, 3)}) sit close to 1 with small O(h²) step bias.`;
      } else {
        verdict = `At σ = ${fmt(sigma, 2)} and h = ${fmt(h, 2)}, the ray tracer settles at variance ${fmt(vRay, 3)} while unadjusted HMC (K = ${kSteps}) heats to ${fmt(vHmc, 2)} because isotropic orthogonal noise acts as automatic velocity friction γₙ = ${fmt(gammaN, 2)} on the sphere.`;
      }
      readout.innerHTML = [
        `<div>${verdict}</div>`,
        '<div class="rts-metrics">',
        `  <span><strong>Ray tracer:</strong> ${fmt(vRay, 3)}</span>`,
        `  <span><strong>HMC (K=${kSteps}):</strong> ${fmt(vHmc, 3)}</span>`,
        `  <span><strong>SGHMC (γ=1):</strong> ${fmt(vSghmc, 3)}</span>`,
        `  <span><strong>SGLD:</strong> ${fmt(vSgld, 3)}</span>`,
        `  <span><strong>γₙ = σ²h/2:</strong> ${fmt(gammaN, 3)}</span>`,
        `  <span><strong>Weak-noise η:</strong> ${fmt(eta, 4)}</span>`,
        '</div>',
      ].join("");
    }

    sigmaIn.addEventListener("input", () => {
      state.sigma = parseFloat(sigmaIn.value);
      state.preset = "custom";
      render();
    });
    hIn.addEventListener("input", () => {
      state.h = parseFloat(hIn.value);
      state.preset = "custom";
      render();
    });
    buttons.forEach((btn) => {
      btn.addEventListener("click", () => {
        const p = btn.dataset.preset;
        state.preset = p;
        if (p === "exact") {
          state.sigma = 0.0;
          state.h = 0.2;
        } else if (p === "mod") {
          state.sigma = 1.5;
          state.h = 0.2;
        } else {
          state.sigma = 4.0;
          state.h = 0.2;
        }
        render();
      });
    });

    render();
  }

  /* ---------- Widget 2: Scalar friction distortion vs directional thermostat ---------- */

  function mountThermoAniso(host) {
    if (host.dataset.mounted === "1") {
      return;
    }
    host.dataset.mounted = "1";

    let state = { ratio: 9, theta: 0.5, preset: "custom" };

    host.innerHTML = [
      '<div class="rts-widget-head">',
      '  <h3 class="rts-widget-title">Compare Scalar Friction vs. Directional Friction</h3>',
      '  <span class="rts-badge">Paper 2 Proposition 1</span>',
      '</div>',
      '<div class="rts-presets" role="group" aria-label="Anisotropy presets">',
      '  <button type="button" class="rts-btn" data-preset="iso">Isotropic (1:1)</button>',
      '  <button type="button" class="rts-btn" data-preset="p2">Paper 2 Example (1:0, θ = 0.5)</button>',
      '  <button type="button" class="rts-btn" data-preset="severe">Severe Anisotropy (15:1)</button>',
      '</div>',
      '<div class="rts-controls">',
      '  <div class="rts-control">',
      '    <label for="th-ratio"><span>Noise variance ratio Σ₁₁ / Σ₂₂</span><span id="th-ratio-val">9.0</span></label>',
      '    <input id="th-ratio" type="range" min="1" max="20" step="0.5" value="9">',
      '  </div>',
      '  <div class="rts-control">',
      '    <label for="th-theta"><span>Noise-heat share θ = hσ̄²/(2γ)</span><span id="th-theta-val">0.50</span></label>',
      '    <input id="th-theta" type="range" min="0.1" max="1.0" step="0.05" value="0.5">',
      '  </div>',
      '</div>',
      '<div class="rts-svg-grid">',
      '  <div class="rts-svg-wrap"><svg viewBox="0 0 360 280" role="img" aria-label="2D midpoint covariance ellipse comparison" data-plot="ellipse"></svg></div>',
      '  <div class="rts-svg-wrap"><svg viewBox="0 0 420 280" role="img" aria-label="Coordinate variances under scalar versus directional friction" data-plot="bars"></svg></div>',
      '</div>',
      '<div class="rts-readout" data-readout></div>',
    ].join("");

    const ratioIn = host.querySelector("#th-ratio");
    const thetaIn = host.querySelector("#th-theta");
    const ratioVal = host.querySelector("#th-ratio-val");
    const thetaVal = host.querySelector("#th-theta-val");
    const svgEllipse = host.querySelector('[data-plot="ellipse"]');
    const svgBars = host.querySelector('[data-plot="bars"]');
    const readout = host.querySelector("[data-readout]");
    const buttons = Array.from(host.querySelectorAll("[data-preset]"));

    function render() {
      const isP2Exact = state.preset === "p2";
      const cov = isP2Exact
        ? { sHot: 1.5, sQuiet: 0.5, cHot: 2.0, cQuiet: 0.0, avg: 1.0 }
        : scalarFrictionCov(state.ratio, state.theta);

      ratioVal.textContent = isP2Exact ? "∞ (1:0)" : fmt(state.ratio, 1);
      thetaVal.textContent = fmt(state.theta, 2);
      ratioIn.value = String(isP2Exact ? 20 : state.ratio);
      thetaIn.value = String(state.theta);
      buttons.forEach((b) => {
        b.setAttribute("aria-pressed", String(b.dataset.preset === state.preset));
      });

      // Left: 2D midpoint covariance ellipse (target circle r=1 vs scalar ellipse).
      svgEllipse.textContent = "";
      const cx = 180, cy = 148, unit = 74;
      el(svgEllipse, "text", {
        x: cx, y: 22, "text-anchor": "middle",
        fill: "var(--rt-ink)", "font-size": 12, "font-weight": 600,
      }, "Midpoint Std. Dev. (S^(1/2))");
      el(svgEllipse, "line", { x1: 30, x2: 330, y1: cy, y2: cy, stroke: "var(--rt-border)", "stroke-width": 1 });
      el(svgEllipse, "line", { x1: cx, x2: cx, y1: 36, y2: 260, stroke: "var(--rt-border)", "stroke-width": 1 });
      // Certified band annulus [sqrt(0.716), sqrt(1.267)].
      el(svgEllipse, "circle", {
        cx, cy, r: unit * Math.sqrt(1.267),
        fill: "var(--rt-good)", "fill-opacity": 0.12,
        stroke: "var(--rt-good)", "stroke-width": 1, "stroke-dasharray": "4 3",
      });
      el(svgEllipse, "circle", {
        cx, cy, r: unit * Math.sqrt(0.716),
        fill: "var(--rt-bg)", stroke: "var(--rt-good)", "stroke-width": 1, "stroke-dasharray": "4 3",
      });
      // Exact target I_2.
      el(svgEllipse, "circle", {
        cx, cy, r: unit, fill: "none",
        stroke: "var(--rt-thermo)", "stroke-width": 2.4,
      });
      // Scalar friction ellipse.
      el(svgEllipse, "ellipse", {
        cx, cy,
        rx: unit * Math.sqrt(cov.sHot),
        ry: unit * Math.sqrt(cov.sQuiet),
        fill: "var(--rt-bad)", "fill-opacity": 0.16,
        stroke: "var(--rt-bad)", "stroke-width": 2.4,
      });
      el(svgEllipse, "text", { x: 180, y: 270, "text-anchor": "middle", fill: "var(--rt-ink-2)", "font-size": 10.5 }, "Green band: Thm. 6/7 [0.716, 1.267] · Red: scalar friction");

      // Right: Bar chart showing hot axis, quiet axis, and average = 1.00.
      svgBars.textContent = "";
      const bx0 = 56, bx1 = 398, by0 = 228, by1 = 42, yMax = 2.1;
      const bsy = (v) => by0 - (Math.min(yMax, Math.max(0, v)) / yMax) * (by0 - by1);

      // Certified band shading.
      el(svgBars, "rect", {
        x: bx0, width: bx1 - bx0, y: bsy(1.267), height: bsy(0.716) - bsy(1.267),
        fill: "var(--rt-good)", "fill-opacity": 0.12,
      });
      [0, 0.5, 1.0, 1.5, 2.0].forEach((v) => {
        const y = bsy(v);
        el(svgBars, "line", {
          x1: bx0, x2: bx1, y1: y, y2: y,
          stroke: v === 1 ? "var(--rt-good)" : "var(--rt-border)",
          "stroke-width": v === 1 ? 1.5 : 1,
          "stroke-dasharray": v === 1 ? "5 4" : "none",
        });
        el(svgBars, "text", {
          x: bx0 - 8, y: y + 4, "text-anchor": "end",
          fill: "var(--rt-ink-2)", "font-size": 11,
        }, fmt(v, 1));
      });
      const groups = [
        { label: "Hot axis", scalar: cov.sHot, dir: 1.0 },
        { label: "Quiet axis", scalar: cov.sQuiet, dir: 1.0 },
        { label: "Average", scalar: 1.0, dir: 1.0 },
      ];
      const slot = (bx1 - bx0) / 3;
      groups.forEach((grp, idx) => {
        const gx = bx0 + idx * slot + slot * 0.18;
        const bw = slot * 0.28;
        // Scalar friction bar.
        const ys = bsy(grp.scalar);
        el(svgBars, "rect", {
          x: gx, width: bw, y: ys, height: by0 - ys, rx: 3,
          fill: "var(--rt-bad)", "fill-opacity": 0.82,
        });
        el(svgBars, "text", {
          x: gx + bw / 2, y: ys - 6, "text-anchor": "middle",
          fill: "var(--rt-bad)", "font-size": 10.5, "font-weight": 600,
        }, fmt(grp.scalar, 2));
        // Directional thermostat (exact target 1.00 inside [0.716, 1.267]).
        const yd = bsy(grp.dir);
        el(svgBars, "rect", {
          x: gx + bw + 6, width: bw, y: yd, height: by0 - yd, rx: 3,
          fill: "var(--rt-thermo)", "fill-opacity": 0.85,
        });
        el(svgBars, "text", {
          x: gx + bw + 6 + bw / 2, y: yd - 6, "text-anchor": "middle",
          fill: "var(--rt-thermo)", "font-size": 10.5, "font-weight": 600,
        }, fmt(grp.dir, 2));
        el(svgBars, "text", {
          x: gx + bw + 3, y: by0 + 18, "text-anchor": "middle",
          fill: "var(--rt-ink)", "font-size": 11,
        }, grp.label);
      });
      el(svgBars, "text", {
        x: (bx0 + bx1) / 2, y: 22, "text-anchor": "middle",
        fill: "var(--rt-ink)", "font-size": 12, "font-weight": 600,
      }, "Red: Scalar Friction · Violet: Exact Target (1.00)");

      const msg = isP2Exact
        ? "In the Paper 2 Proposition 1 example (noise only on coordinate 1, θ = 0.50), scalar friction reports average variance 1.00 while pushing coordinate 1 to 1.50 and shrinking coordinate 2 to 0.50."
        : `At noise ratio ${fmt(state.ratio, 1)}:1 and noise-heat share θ = ${fmt(state.theta, 2)}, scalar friction keeps the average at 1.00 while pushing the hot axis to ${fmt(cov.sHot, 2)} and compressing the quiet axis to ${fmt(cov.sQuiet, 2)}.`;
      readout.innerHTML = [
        `<div>${msg}</div>`,
        '<div class="rts-metrics">',
        `  <span><strong>Scalar hot axis:</strong> ${fmt(cov.sHot, 3)}</span>`,
        `  <span><strong>Scalar quiet axis:</strong> ${fmt(cov.sQuiet, 3)}</span>`,
        `  <span><strong>Average:</strong> ${fmt(cov.avg, 3)}</span>`,
        '  <span><strong>Directional band (Thm. 6/7):</strong> [0.716, 1.267]</span>',
        '</div>',
      ].join("");
    }

    ratioIn.addEventListener("input", () => {
      state.ratio = parseFloat(ratioIn.value);
      state.preset = "custom";
      render();
    });
    thetaIn.addEventListener("input", () => {
      state.theta = parseFloat(thetaIn.value);
      state.preset = "custom";
      render();
    });
    buttons.forEach((btn) => {
      btn.addEventListener("click", () => {
        const p = btn.dataset.preset;
        state.preset = p;
        if (p === "iso") {
          state.ratio = 1;
          state.theta = 0.5;
        } else if (p === "p2") {
          state.theta = 0.5;
        } else {
          state.ratio = 15;
          state.theta = 0.75;
        }
        render();
      });
    });

    render();
  }

  function init() {
    document.querySelectorAll('[data-widget="ray-noise"]').forEach(mountRayNoise);
    document.querySelectorAll('[data-widget="thermo-aniso"]').forEach(mountThermoAniso);
  }

  if (typeof document$ !== "undefined" && document$.subscribe) {
    document$.subscribe(() => init());
  } else if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})(typeof window !== "undefined" ? window : globalThis);
