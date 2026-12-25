"""How large is the change of the variances by the steps with full refreshes and noise? Search over spectra at the refresh times of Algorithm 2."""
import importlib.util, math, sys
import numpy as np
spec = importlib.util.spec_from_file_location("uf", __file__.replace("unequal_search", "unequal_full")); uf = importlib.util.module_from_spec(spec); spec.loader.exec_module(uf)
rng = np.random.default_rng(11); th0 = lambda g: (math.pi / 2 + math.asin(g / 2)) / math.sqrt(1 - g * g / 4)
for lo, hi in ((.3, .638), (.1, .3), (.03, .1), (.003, .03)):
    for topmax in (1.5, 4., 25., 400.):
        R = []; worst = (0,)
        for trial in range(6000):
            n = rng.integers(2, 7); top = math.exp(rng.uniform(0, math.log(topmax))); w2 = top * np.exp(-rng.exponential(1.5, size=n)); w2[0] = top; wt = rng.dirichlet(np.full(n, .7)); g = rng.uniform(lo, hi)
            c = uf.change(w2, wt, g, th0(g)); r = np.abs(c).max() / (top / 4); R.append(r)
            if r > worst[0]: worst = (round(r, 3), round(g, 3), np.round(np.sqrt(w2), 2), np.round(wt, 3), np.round(c, 3))
        print(f"gamma_n in ({lo}, {hi}), omega^2 up to {topmax}: share above one {np.mean(np.array(R) > 1):.4f}, largest {worst}")
# one group with nearly all weight at omega = 1 and one coordinate with the frequency w: exact response, all w and gamma_n
best = (0,)
for g in np.linspace(.005, .638, 60):
    for w in np.linspace(.05, 8, 400):
        for w1 in (1., .5, .25):
            w2 = np.array([1., w * w * w1 * w1]) if False else np.array([w1**2, w * w]); c = uf.change(w2, np.array([1 - 1e-9, 1e-9]), g, th0(g)); r = np.abs(c).max() / (max(w2) / 4)
            if r > best[0]: best = (r, g, w, w1, c)
print("one stray direction:", best)
