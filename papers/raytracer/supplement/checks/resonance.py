"""In which cases does the change of the variances by the steps with full refreshes and noise exceed omega^2 h^2/4? Distance of omega_i theta_0/pi from an integer."""
import importlib.util, math
import numpy as np
spec = importlib.util.spec_from_file_location("uf", __file__.replace("resonance", "unequal_full")); uf = importlib.util.module_from_spec(spec); spec.loader.exec_module(uf)
rng = np.random.default_rng(12); th0 = lambda g: (math.pi / 2 + math.asin(g / 2)) / math.sqrt(1 - g * g / 4); out = []; N = 0
for lo, hi in ((.3, .638), (.1, .3), (.03, .1), (.003, .03)):
    for topmax in (25., 400.):
        for trial in range(20000):
            n = rng.integers(2, 7); top = math.exp(rng.uniform(0, math.log(topmax))); w2 = top * np.exp(-rng.exponential(1.5, size=n)); w2[0] = top; wt = rng.dirichlet(np.full(n, .7)); g = rng.uniform(lo, hi); N += 1
            c = uf.change(w2, wt, g, th0(g)); i = np.abs(c).argmax(); r = abs(c[i]) / (top / 4)
            if r > 1: q = math.sqrt(w2[i]) * th0(g) / math.pi; out.append((r, g, math.sqrt(top), q - round(q), wt[i]))
out = np.array(out); print(N, "sets,", len(out), "exceed; largest", out[:, 0].max(), " smallest omega", out[:, 2].min())
print("distance to a multiple of pi, quantiles 0, 50, 90, 100 percent:", np.quantile(np.abs(out[:, 3]), (0, .5, .9, 1)).round(3)); print("gamma_n quantiles:", np.quantile(out[:, 1], (0, .5, .9, 1)).round(3)); print("weight of the direction:", np.quantile(out[:, 4], (0, .5, .9, 1)).round(4))
