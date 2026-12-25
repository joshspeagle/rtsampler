"""Exact stationary variances of Langevin, HMC and SGHMC with noisy scores on N(0, I), against a direct solution of the covariance equation."""
import numpy as np

def lyap(A, S, n=200000):
    # doubling algorithm for V = A V A^T + S
    V = S.copy(); B = A.copy()
    for _ in range(60):
        V = V + B @ V @ B.T
        B = B @ B
    return V

err = 0.0
for h in (0.1, 0.5, 1.1):
    for sig2 in (0.0, 2.0, 20.0):
        A = np.array([[1 - h*h/2]]); S = np.array([[h*h + sig2*h**4/4]])
        err = max(err, abs(lyap(A, S)[0, 0] - (4 + sig2*h*h)/(4 - h*h)))
print("Langevin", err)

err = 0.0
for h, K in ((0.1, 16), (0.3, 5), (1.1, 2), (0.05, 7)):
    for sig2 in (0.0, 2.0, 20.0):
        M = np.eye(2); C = np.zeros((2, 2))
        D1 = np.array([[1, h/2], [0, 1]]); Ki = np.array([[1, 0], [-h, 1]])
        for _ in range(K):
            step = D1 @ Ki @ D1; g = D1 @ np.array([[0], [h]])
            M = step @ M; C = step @ C @ step.T + sig2 * g @ g.T
        a = M[0, 0]; c2 = M[0, 1]**2 + C[0, 0]
        V = c2/(1 - a*a)
        Th = 2*K*np.arcsin(h/2); chi = np.sqrt(1 - h*h/4)
        F = 1 - h*h/4 + sig2*(K*h*h - h/chi*np.sin(Th)*np.cos(Th))/(2*np.sin(Th)**2)
        err = max(err, abs(V/F - 1))
        if (h, K, sig2) == (0.1, 16, 20.0): print("h=0.1 K=16 sig2=20:", V)
print("HMC", err)
K = 1000; vt = 1.2; h = vt/K; Th = 2*K*np.arcsin(h/2); chi = np.sqrt(1 - h*h/4)
print("small step ratio", (K*h*h - h/chi*np.sin(Th)*np.cos(Th))/(2*np.sin(Th)**2)/h/((2*vt - np.sin(2*vt))/(4*np.sin(vt)**2)))

err = 0.0
for h, g in ((0.1, 0.5), (0.4, 1.5), (0.9, 1.6), (1.2, 0.3)):
    for Q in (0.3, 2.0):
        assert h*h + 2*g*h < 4
        lam = 1 - g*h
        A = np.array([[1, h], [-h, lam - h*h]]); S = np.array([[0, 0], [0, Q]])
        V = lyap(A, S)
        m = np.array([1, h/2])
        err = max(err, abs(m @ V @ m - Q/(2*g*h)), abs(V[0, 0] - Q/(2*g*h)*(1 + h*h/(4 - h*h - 2*g*h))), abs(m @ V @ np.array([0, 1])))
print("SGHMC", err)
for h, g in ((0.9, 1.7), (0.9, 1.79), (1.9, 0.1)):
    A = np.array([[1, h], [-h, 1 - g*h - h*h]])
    print("h^2+2gh =", h*h + 2*g*h, " spectral radius", max(abs(np.linalg.eigvals(A))))
