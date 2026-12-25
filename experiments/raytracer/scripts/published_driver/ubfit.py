#!/usr/bin/env python3
"""Fits of the tolerated noise: sigma_c per (sampler or reading, integrator, refresh, dphi, record, statistic), from runs.jsonl
and the bootstrap/batch replicates saved by ubanalyze.py.  Reads runs.jsonl and raw/ in data/published_code and writes fits.json there.

For the noise part y_i = dev_noise(sigma_i) (paired with the sigma = 0 chain of the run; S1 runs: deviation from
the exact value) at the scan values sigma_i > 0:
  F1n : weighted least squares through the origin, y = a sigma^2 (Behroozi's law with the clean offset removed);
        sigma_c^2 = 1/|a|.  The fit is linear in y, so its SE is the standard deviation of the same linear
        combination over the bootstrap replicates (end, cyc) or over the batches / sqrt(number of batches) (pool).
  F4  : y = a sigma^2 + b sigma^4 (weighted), sigma_c^2 = 1/|a|, and the relative quartic term b sigma_max^2/a.
  PW  : |y| = A sigma^p over the points with |y| > 3 SE (weighted least squares in logs): the order p in sigma, and
        PW_sigma1 = A^(-1/p), the noise level where the fitted law gives |y| = 1 (equals sigma_c for p = 2);
        sigma1_interp: the same crossing interpolated between the measured noise parts.
  TOL : the noise level where |c0 + a sigma^2| = 1 with c0 the clean offset (sigma = 0 chain, control variate):
        Behroozi's tolerance |Delta ln L| = 1 applied to the deviation from the exact value; flag when |c0| > 1.
  DIR : the same crossing read off the measured total deviations c0 + y_i by interpolation in (log sigma, log|D|).
Exponents: weighted least squares of log sigma_c^2 on log dphi over the step sizes of a family; the exponent of
sigma_c is half the slope.  Ratios: sigma_c(A)/sigma_c(B) with independent errors (conservative for lockstep chains).
"""
import json, os, sys
import numpy as np

here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../data/published_code")
rows = [json.loads(l) for l in open(os.path.join(here, "runs.jsonl")) if l.strip()]
rows = [r for r in rows if r.get("tag") == "production"]
last = {}
for r in rows: last[(r["prefix"], r["record"], r["chain"])] = r   # latest analysis of each record
rows = list(last.values())

def family(r):
    if r["mode"] == "code": return f"{r['sampler']}|{r['integrator']}|full"
    rf = r["refresh"]; rs = "full" if rf == 0 else ("none" if rf < 0 else f"OU{rf:g}")
    rd = r["reading"] if not (r["reading"] == "NONE" and rf > 0) else "S3"
    return f"{rd if rd != 'NONE' else 'HMCmirror'}|{r['integrator']}|{rs}"

def load_reps(prefix, rec):
    f = os.path.join(here, "raw", f"{prefix}_boot_{rec}.npz")
    return np.load(f) if os.path.exists(f) else None

fits = []
groups = {}
for r in rows: groups.setdefault((r["prefix"], family(r), r["record"]), []).append(r)
for (prefix, fam, rec), rs in sorted(groups.items()):
    rs = sorted(rs, key=lambda r: r["sigma"])
    reps = load_reps(prefix, rec)
    base_rows = [r for r in rows if r["prefix"] == prefix and r["record"] == rec and r["sigma"] == 0.0 and r["reading"] in ("NONE", "RT", "HMC")]
    for st in ("median", "mean"):
        pts = [r for r in rs if r["sigma"] > 0]
        key = f"dev_{st}_noise"
        if pts and key not in pts[0]: key = f"dev_{st}_vs_exact"   # S1: no clean base chain
        pts = [r for r in pts if key in r and np.isfinite(r[key])]
        if len(pts) < 2: continue
        x = np.array([r["sigma"] ** 2 for r in pts]); y = np.array([r[key] for r in pts])
        se = np.array([r["se_" + key] for r in pts]); w = 1 / se ** 2
        coef = w * x / np.sum(w * x * x); a = float(np.sum(coef * y))
        # replicate SE of the linear combination
        se_a = float(1 / np.sqrt(np.sum(w * x * x)))
        if reps is not None and "noise" in key:
            ks = [r["chain"] for r in pts]; b0 = int(reps["base"])
            if rec == "pool":
                arr = reps["bmd" if st == "median" else "bmn"]; Y = arr[:, ks] - arr[:, [b0]]
                se_a = float(np.std(Y @ coef, ddof=1) / np.sqrt(arr.shape[0]))
            else:
                arr = reps["bmed" if st == "median" else "bmean"]; Y = arr[:, ks] - arr[:, [b0]]
                se_a = float(np.std(Y @ coef, ddof=1))
        sc2 = 1 / abs(a); se_sc2 = se_a / a ** 2
        f = dict(prefix=prefix, family=fam, record=rec, statistic=st, dphi=pts[0]["dphi"], N=pts[0]["N"], dt=pts[0]["dt"],
                 integrator=pts[0]["integrator"], sampler=pts[0]["sampler"], refresh=pts[0]["refresh"], ntraj=pts[0]["ntraj"],
                 sigmas=[r["sigma"] for r in pts], y=y.tolist(), se=se.tolist(), quantity=key,
                 F1n_a=a, F1n_se_a=se_a, sigma_c2=sc2, se_sigma_c2=se_sc2, sigma_c=sc2 ** 0.5, se_sigma_c=0.5 * se_sc2 / sc2 ** 0.5,
                 sign="cooling (+)" if a > 0 else "heating (-)", chi2_F1n=float(np.sum(w * (y - a * x) ** 2)), ndof_F1n=len(x) - 1)
        X = np.vstack([x, x * x]).T
        try:
            Wm = np.diag(w); cov = np.linalg.inv(X.T @ Wm @ X); ab = cov @ X.T @ Wm @ y
            f.update(F4_a=float(ab[0]), F4_b=float(ab[1]), F4_se_a=float(np.sqrt(cov[0, 0])), F4_se_b=float(np.sqrt(cov[1, 1])),
                     F4_sigma_c2=float(1 / abs(ab[0])), F4_rel_quartic_at_max=float(ab[1] * x.max() / ab[0]))
        except np.linalg.LinAlgError: pass
        good = np.abs(y) > 3 * se
        if good.sum() >= 2:
            lx = np.log(np.sqrt(x[good])); ly = np.log(np.abs(y[good])); ww = (y[good] / se[good]) ** 2
            A = np.vstack([np.ones_like(lx), lx]).T; cv = np.linalg.inv(A.T @ (ww[:, None] * A)); pp = cv @ A.T @ (ww * ly)
            f.update(PW_p=float(pp[1]), PW_se_p=float(np.sqrt(cv[1, 1])), PW_npts=int(good.sum()),
                     PW_chi2=float(np.sum(ww * (ly - A @ pp) ** 2)), PW_sigma1=float(np.exp(-pp[0] / pp[1])) if abs(pp[1]) > 0.3 else None)
        # clean offset and the tolerance crossing
        c0 = se0 = None
        if base_rows and "noise" in key:
            b = base_rows[0]; c0 = b.get(f"dev_{st}_vs_exact_adj", b.get(f"dev_{st}_vs_exact")); se0 = b.get(f"se_dev_{st}_vs_exact_adj", b.get(f"se_dev_{st}_vs_exact"))
        f.update(clean_offset=c0, se_clean_offset=se0)
        cc = c0 if c0 is not None else 0.0
        if a < 0: s2 = (1 + cc) / -a if cc > -1 else 0.0
        else: s2 = (1 - cc) / a if cc < 1 else 0.0
        f.update(sigma_tol=float(np.sqrt(max(s2, 0))), clean_exceeds_tol=bool(abs(cc) > 1))
        tot = cc + y if "noise" in key else y
        sg = np.sqrt(x); cross = None
        for i in range(len(tot)):
            if abs(tot[i]) > 1:
                if i == 0: cross = None
                else:
                    l0, l1 = np.log(max(abs(tot[i - 1]), 1e-6)), np.log(abs(tot[i]))
                    cross = float(np.exp(np.log(sg[i - 1]) + (0 - l0) / (l1 - l0) * (np.log(sg[i]) - np.log(sg[i - 1]))))
                break
        f.update(sigma_tol_direct=cross)
        # noise-only crossing |y| = 1 interpolated between the measured points (log-log), for laws that are not quadratic
        c1 = None
        for i in range(1, len(y)):
            if abs(y[i - 1]) < 1 <= abs(y[i]) and abs(y[i - 1]) > 0:
                l0, l1 = np.log(abs(y[i - 1])), np.log(abs(y[i]))
                c1 = float(np.exp(np.log(sg[i - 1]) + (0 - l0) / (l1 - l0) * (np.log(sg[i]) - np.log(sg[i - 1])))); break
        f.update(sigma1_interp=c1)
        fits.append(f)

out = dict(fits=fits, exponents=[], ratios=[])
by = {}
for f in fits: by.setdefault((f["family"], f["record"], f["statistic"]), []).append(f)
for (fam, rec, st), fs in sorted(by.items()):
    best = {}
    for f in fs:   # one fit per step size: the most precise when a family appears in several runs
        k = round(f["dphi"], 9)
        if k not in best or f["se_sigma_c2"] / f["sigma_c2"] < best[k]["se_sigma_c2"] / best[k]["sigma_c2"]: best[k] = f
    fs = sorted(best.values(), key=lambda f: f["dphi"])
    if len(fs) < 2: continue
    ld = np.log([f["dphi"] for f in fs]); ls = np.log([f["sigma_c2"] for f in fs]); ws = np.array([(f["sigma_c2"] / f["se_sigma_c2"]) ** 2 for f in fs])
    A = np.vstack([np.ones_like(ld), ld]).T; cv = np.linalg.inv(A.T @ (ws[:, None] * A)); pp = cv @ A.T @ (ws * ls)
    pair = [dict(dphi=(fs[i]["dphi"], fs[i + 1]["dphi"]), exponent=float(0.5 * (ls[i + 1] - ls[i]) / (ld[i + 1] - ld[i])),
                 se=float(0.5 * np.hypot(fs[i]["se_sigma_c2"] / fs[i]["sigma_c2"], fs[i + 1]["se_sigma_c2"] / fs[i + 1]["sigma_c2"]) / abs(ld[i + 1] - ld[i])))
            for i in range(len(fs) - 1)]
    out["exponents"].append(dict(family=fam, record=rec, statistic=st, dphis=[f["dphi"] for f in fs], sigma_c2=[f["sigma_c2"] for f in fs],
                                 exponent=float(pp[1] / 2), se=float(np.sqrt(cv[1, 1]) / 2), pairwise=pair,
                                 chi2=float(np.sum(ws * (ls - A @ pp) ** 2)), ndof=len(fs) - 2))
def find(fam, dphi, rec, st):
    c = [f for f in fits if f["family"] == fam and abs(f["dphi"] - dphi) < 1e-9 and f["record"] == rec and f["statistic"] == st]
    return min(c, key=lambda f: f["se_sigma_c2"] / f["sigma_c2"]) if c else None
for num, den in (("RT|RDKD|full", "HMC|RDKD|full"), ("RT|DKD|full", "HMC|DKD|full"), ("S5K|RDKD|full", "HMCmirror|RDKD|full"),
                 ("S4K|RDKD|full", "HMCmirror|RDKD|full"), ("S5E|RDKD|full", "HMCmirror|RDKD|full"), ("S5K|DKD|full", "HMCmirror|DKD|full"),
                 ("S4K|DKD|full", "HMCmirror|DKD|full"), ("S5K|KDK|full", "HMCmirror|KDK|full"), ("S4K|KDK|full", "HMCmirror|KDK|full"), ("S3|RDKD|OU5", "HMC|RDKD|full"), ("S3|RDKD|OU1", "HMC|RDKD|full"),
                 ("S5K|RDKD|full", "HMC|RDKD|full"), ("S4K|RDKD|full", "HMC|RDKD|full"), ("S5E|RDKD|full", "HMC|RDKD|full"),
                 ("S5K|DKD|full", "HMC|DKD|full"), ("S4K|DKD|full", "HMC|DKD|full")):
    for dphi in (0.06, 0.03, 0.015):
        for rec in ("end", "cyc", "pool"):
            for st in ("median", "mean"):
                fn, fd = find(num, dphi, rec, st), find(den, dphi, rec, st)
                if fn and fd:
                    rt = (fn["sigma_c2"] / fd["sigma_c2"]) ** 0.5
                    se = 0.5 * rt * np.hypot(fn["se_sigma_c2"] / fn["sigma_c2"], fd["se_sigma_c2"] / fd["sigma_c2"])
                    out["ratios"].append(dict(num=num, den=den, dphi=dphi, record=rec, statistic=st, ratio_sigma_c=float(rt), se=float(se)))
json.dump(out, open(os.path.join(here, "fits.json"), "w"), indent=1)
L = []
for f in fits:
    L.append(f"{f['family']:22s} dphi={f['dphi']:<6g} {f['record']:4s} {f['statistic']:6s} sigma_c^2={f['sigma_c2']:.5g}±{f['se_sigma_c2']:.2g} "
             f"({f['sign']}) chi2/ndof={f['chi2_F1n']:.1f}/{f['ndof_F1n']}  F4={f.get('F4_sigma_c2', float('nan')):.5g} rel4={f.get('F4_rel_quartic_at_max', float('nan')):+.3f} "
             f"p={f.get('PW_p', float('nan')):.3f}±{f.get('PW_se_p', float('nan')):.3f} c0={f['clean_offset'] if f['clean_offset'] is None else round(f['clean_offset'], 4)} "
             f"tol={f['sigma_tol']:.4g} direct={f['sigma_tol_direct']}")
L.append("EXPONENTS of sigma_c(dphi):")
for e in out["exponents"]:
    L.append(f"  {e['family']:22s} {e['record']:4s} {e['statistic']:6s} {e['exponent']:+.4f}±{e['se']:.4f} (chi2 {e['chi2']:.2f}/{e['ndof']}) pairwise "
             + ", ".join(f"{p['dphi']}: {p['exponent']:+.4f}±{p['se']:.4f}" for p in e["pairwise"]))
L.append("RATIOS sigma_c(num)/sigma_c(den):")
for q in out["ratios"]:
    L.append(f"  {q['num']:16s}/{q['den']:20s} dphi={q['dphi']:<6g} {q['record']:4s} {q['statistic']:6s} {q['ratio_sigma_c']:.4f}±{q['se']:.4f}")
print("\n".join(L))
