"""Section 4.1: which part of one step of the ray tracer has mean zero and is missing in the Langevin equation? Mean squares per coordinate of the difference to (12),
before and after the component of the push along the velocity and the fluctuation of |zeta|^2/D are taken out."""
import numpy as np
rng = np.random.default_rng(5)
def turn(v, g, h, D):
    a = np.linalg.norm(g, axis=1, keepdims=True); e = g / a; u = v / np.sqrt(D); d = np.sqrt(D) * h * a / (D - 1); q = (u * e).sum(1, keepdims=True)
    Z = np.cosh(d) + q * np.sinh(d); return np.sqrt(D) * (u + (np.sinh(d) + q * (np.cosh(d) - 1)) * e) / Z
for D in (100, 1000):
    for h in (.04, .01, .0025):
        gn = 1.; sig = np.sqrt(2 * gn / h); n = 4000 if D == 100 else 1000; r = []
        for rep in range(10):
            x = rng.normal(size=(n, D)); v = rng.normal(size=(n, D)); v *= np.sqrt(D) / np.linalg.norm(v, axis=1, keepdims=True); z = rng.normal(size=(n, D))
            w = turn(v, -x + sig * z, h, D); L = v - h * x - gn * h * v + np.sqrt(2 * gn * h) * z; d = w - L
            along = -np.sqrt(2 * gn * h) * (v * z).sum(1, keepdims=True) / D * v; fluct = -gn * h * ((z ** 2).sum(1, keepdims=True) / D - 1) * v
            r.append([(d ** 2).mean(), (along ** 2).mean(), (fluct ** 2).mean(), ((d - along) ** 2).mean(), ((d - along - fluct) ** 2).mean()])
        r = np.mean(r, 0); print(f"D={D} h={h}: difference {r[0]:.3e} = {r[0] * D / (2 * gn * h):.3f} * 2 gn h/D; component along v {r[1]:.3e}; fluctuation of |zeta|^2/D {r[2]:.3e} (2 gn^2 h^2/D = {2 * gn ** 2 * h ** 2 / D:.3e}); rest without the first {r[3]:.3e}, without both {r[4]:.3e}")
