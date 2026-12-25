#!/usr/bin/env python3
"""Statistics of one run of ubdriver whose chains share their random numbers. Appends one record per (chain, record) to runs.jsonl.

Usage: ubanalyze.py <prefix> [--runs runs.jsonl] [--boot 400] [--tag text] [--base K]

Records:  end  = ln L at the trajectory end (one value per trajectory and chain);
          cyc  = ln L averaged over the positions where the gradient is evaluated, per trajectory;
          pool = every value of ln L at the evaluation positions, pooled over trajectories (pool=1 runs).
Estimators:
  dev_*_vs_exact      statistic minus its exact value: -D/2 (mean), -median(chi2_D)/2 (median of end and pool);
                      for the median of cyc the exact value is the median of the reference chain's cyc record;
  dev_*_vs_exact_adj  regression-adjusted control variate with the exact reference chain coupled through the
                      shared refresh draws, beta from the bootstrap (end, cyc) or batch (pool) covariance;
  dev_*_noise         statistic of the chain minus that of the base chain (sigma = 0, same reading family) of the
                      same run, paired (common refresh, coins and noise vectors);
  SEs: moving-block bootstrap over trajectories (all chains and the reference resampled jointly, block length
  max(25, n/100)) for end and cyc; 50 contiguous batches of trajectories for pool.
"""
import json, os, sys, time, argparse
import numpy as np
from scipy.special import gammaincinv

def tau_sokal(x, c=6.0, mmin=10):
    x = np.asarray(x, float) - np.mean(x); n = len(x)
    if n < 4 * mmin or np.var(x) == 0: return 1.0
    f = np.fft.rfft(x, 2 * n); acf = np.fft.irfft(f * np.conj(f))[:n] / np.arange(n, 0, -1); acf /= acf[0]
    cs = 1 + 2 * np.cumsum(acf[1:])
    for M in range(mmin, n - 1):
        if M >= c * cs[M - 1]: return max(float(cs[M - 1]), 1e-2)
    return max(float(cs[-1]), 1e-2)

def block_idx(n, b, rng):
    nb = int(np.ceil(n / b)); st = rng.integers(0, n - b + 1, size=nb)
    return (st[:, None] + np.arange(b)[None, :]).ravel()[:n]

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("prefix"); ap.add_argument("--runs", default=None)
    ap.add_argument("--boot", type=int, default=400); ap.add_argument("--tag", default="")
    ap.add_argument("--base", type=int, default=None, help="index of the base chain for noise parts")
    a = ap.parse_args()
    here = os.path.dirname(os.path.abspath(__file__))
    runs = a.runs or os.path.join(here, "../../data/published_code/runs.jsonl")
    meta = json.load(open(a.prefix + ".json"))
    D, nch = meta["D"], len(meta["chains"])
    nev = np.fromfile(a.prefix + "_nev.bin", dtype=np.int32)
    n = len(nev)
    sig = [c["sigma"] for c in meta["chains"]]; rdg = [c["reading"] for c in meta["chains"]]
    ex_mean = -D / 2.0; ex_med = -gammaincinv(D / 2.0, 0.5)
    # base chain: the sigma = 0 chain of reading NONE (S1 runs: none)
    base = a.base
    if base is None:
        cand = [k for k in range(nch) if sig[k] == 0.0 and rdg[k] in ("NONE", "RT", "HMC")]
        base = cand[0] if cand else None
    rng = np.random.default_rng(12345)
    blk = max(25, n // 100)
    out = []
    Rall = np.fromfile(a.prefix + "_ref.bin", dtype=np.float64).reshape(-1, 2)[:n]
    has_ref = bool(meta["ref"]) and np.all(np.isfinite(Rall))
    common = dict(prefix=os.path.basename(a.prefix), tag=a.tag, status="NUMERICAL", mode=meta["mode"], sampler=meta["sampler"],
                  integrator=meta["integrator"], D=D, dphi=meta["dphi"], N=meta["N"], dt=meta["dt"], Ndt=meta["Ndt"],
                  refresh=meta["refresh"], burn=meta["burn"], ntraj=int(n), seed=meta["seed"], build=meta["build"],
                  nev_mean=float(nev.mean()), nev_min=int(nev.min()), nev_max=int(nev.max()), nev_mismatch=meta["nev_mismatch"],
                  ref_replication_failures=meta["ref_replication_failures"], wall_s=meta["wall_s"])
    for rec, fn, rcol in (("end", "_end.bin", 0), ("cyc", "_cyc.bin", 1)):
        L = np.fromfile(a.prefix + fn, dtype=np.float64).reshape(-1, nch)[:n]
        cols = [L[:, k] for k in range(nch)] + ([Rall[:, rcol]] if has_ref else [])
        M = np.stack(cols, axis=1); nc = M.shape[1]
        bmean = np.empty((a.boot, nc)); bmed = np.empty((a.boot, nc))
        for b in range(a.boot):
            S = M[block_idx(n, blk, rng)]; bmean[b] = S.mean(axis=0); bmed[b] = np.median(S, axis=0)
        pmean = M.mean(axis=0); pmed = np.median(M, axis=0)
        np.savez(a.prefix + f"_boot_{rec}.npz", bmean=bmean, bmed=bmed, pmean=pmean, pmed=pmed, sig=np.array(sig),
                 rdg=np.array(rdg), base=-1 if base is None else base, has_ref=has_ref)
        exm = {"mean": ex_mean, "median": ex_med if rec == "end" else (pmed[nch] if has_ref else np.nan)}
        for k in range(nch):
            x = L[:, k]; tau = tau_sokal(x); sd = float(np.std(x))
            r = dict(common, run_id=f"{common['prefix']}_{rec}_{rdg[k]}_s{sig[k]:g}", chain=k, reading=rdg[k], sigma=sig[k],
                     record=rec, chain_time_s=meta["chains"][k]["time_s"], ke_clamped=meta["chains"][k]["ke_clamped"],
                     mean=float(pmean[k]), median=float(pmed[k]), sd=sd, tau_int=tau, se_mean_tau=sd * np.sqrt(tau / n),
                     se_mean_boot=float(bmean[:, k].std(ddof=1)), se_median_boot=float(bmed[:, k].std(ddof=1)),
                     exact_mean=ex_mean, exact_median=float(exm["median"]), boot_B=a.boot, boot_block=blk)
            for st, P, Bt in (("mean", pmean, bmean), ("median", pmed, bmed)):
                ex = exm[st]
                if rec == "cyc" and st == "median":
                    if has_ref:
                        r["dev_median_vs_exact"] = float(P[k] - P[nch]); r["se_dev_median_vs_exact"] = float((Bt[:, k] - Bt[:, nch]).std(ddof=1))
                else:
                    r[f"dev_{st}_vs_exact"] = float(P[k] - ex); r[f"se_dev_{st}_vs_exact"] = float(Bt[:, k].std(ddof=1))
                if has_ref:
                    cv = np.cov(Bt[:, k], Bt[:, nch]); beta = cv[0, 1] / cv[1, 1] if cv[1, 1] > 0 else 0.0
                    exr = P[nch] if (rec == "cyc" and st == "median") else ex
                    adj = P[k] - ex - beta * (P[nch] - exr) if not (rec == "cyc" and st == "median") else P[k] - P[nch]
                    badj = (Bt[:, k] - ex - beta * (Bt[:, nch] - exr)) if not (rec == "cyc" and st == "median") else Bt[:, k] - Bt[:, nch]
                    r[f"dev_{st}_vs_exact_adj"] = float(adj); r[f"se_dev_{st}_vs_exact_adj"] = float(badj.std(ddof=1)); r[f"beta_{st}"] = float(beta)
                    r[f"ref_{st}_dev"] = float(P[nch] - ex) if not (rec == "cyc" and st == "median") else 0.0
                if base is not None and k != base:
                    d = Bt[:, k] - Bt[:, base]
                    r[f"dev_{st}_noise"] = float(P[k] - P[base]); r[f"se_dev_{st}_noise"] = float(d.std(ddof=1))
            if base is not None and k != base:
                dd = x - L[:, base]; r["tau_int_paired"] = tau_sokal(dd); r["sd_paired"] = float(np.std(dd))
            out.append(r)
    if meta.get("pool"):
        nb = 50; tb = np.linspace(0, n, nb + 1).astype(int); offs = np.concatenate([[0], np.cumsum(nev.astype(np.int64))])
        P = [np.fromfile(a.prefix + f"_pool{k}.bin", dtype=np.float32).astype(np.float64) for k in range(nch)]
        PR = np.fromfile(a.prefix + "_poolref.bin", dtype=np.float32).astype(np.float64) if has_ref else None
        sets = P + ([PR] if PR is not None else [])
        bmd = np.empty((nb, len(sets))); bmn = np.empty((nb, len(sets)))
        for b in range(nb):
            lo, hi = offs[tb[b]], offs[tb[b + 1]]
            for j, s in enumerate(sets): seg = s[lo:hi]; bmd[b, j] = np.median(seg); bmn[b, j] = seg.mean()
        np.savez(a.prefix + "_boot_pool.npz", bmd=bmd, bmn=bmn, sig=np.array(sig), rdg=np.array(rdg), base=-1 if base is None else base,
                 has_ref=PR is not None, pmed=np.array([np.median(x) for x in sets]), pmean=np.array([x.mean() for x in sets]))
        for k in range(nch):
            assert len(P[k]) == offs[-1], "pool length mismatch"
            med = float(np.median(P[k])); mn = float(P[k].mean())
            r = dict(common, run_id=f"{common['prefix']}_pool_{rdg[k]}_s{sig[k]:g}", chain=k, reading=rdg[k], sigma=sig[k], record="pool",
                     chain_time_s=meta["chains"][k]["time_s"], n_values=int(len(P[k])), mean=mn, median=med, sd=float(P[k].std()),
                     exact_mean=ex_mean, exact_median=ex_med, batches=nb,
                     dev_mean_vs_exact=mn - ex_mean, se_dev_mean_vs_exact=float(bmn[:, k].std(ddof=1) / np.sqrt(nb)),
                     dev_median_vs_exact=med - ex_med, se_dev_median_vs_exact=float(bmd[:, k].std(ddof=1) / np.sqrt(nb)))
            if PR is not None:
                for st, bm, val, ex, refv in (("mean", bmn, mn, ex_mean, float(PR.mean())), ("median", bmd, med, ex_med, float(np.median(PR)))):
                    cv = np.cov(bm[:, k], bm[:, nch]); beta = cv[0, 1] / cv[1, 1] if cv[1, 1] > 0 else 0.0
                    r[f"dev_{st}_vs_exact_adj"] = float(val - ex - beta * (refv - ex))
                    r[f"se_dev_{st}_vs_exact_adj"] = float((bm[:, k] - beta * bm[:, nch]).std(ddof=1) / np.sqrt(nb)); r[f"beta_{st}"] = float(beta)
                    r[f"ref_{st}_dev"] = refv - ex
            if base is not None and k != base:
                for st, bm, val, v0 in (("mean", bmn, mn, float(P[base].mean())), ("median", bmd, med, float(np.median(P[base])))):
                    r[f"dev_{st}_noise"] = val - v0; r[f"se_dev_{st}_noise"] = float((bm[:, k] - bm[:, base]).std(ddof=1) / np.sqrt(nb))
            out.append(r)
    stamp = time.strftime("%Y-%m-%dT%H:%M:%S")
    with open(runs, "a") as f:
        for r in out:
            r["analyzed"] = stamp; f.write(json.dumps(r) + "\n")
        f.flush()
    print(f"{common['prefix']}: n={n} chains={nch} base={base} records={len(out)} -> {runs}")
    for r in out:
        if r["record"] == "end" or (r["record"] in ("cyc", "pool") and r["sigma"] in (0.0,)):
            s = f"  {r['record']:4s} {r['reading']:4s} s={r['sigma']:<7g} mean-ex={r.get('dev_mean_vs_exact_adj', r.get('dev_mean_vs_exact', np.nan)):+.4f}"
            s += f"±{r.get('se_dev_mean_vs_exact_adj', r.get('se_dev_mean_vs_exact', np.nan)):.4f}"
            if "dev_mean_noise" in r: s += f"  noise mean {r['dev_mean_noise']:+.4f}±{r['se_dev_mean_noise']:.4f} median {r['dev_median_noise']:+.3f}±{r['se_dev_median_noise']:.3f}"
            print(s)

if __name__ == "__main__":
    main()
