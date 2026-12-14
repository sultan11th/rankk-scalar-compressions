"""E-direction certificate for the case p = k - c (block size p), m matrices.
Given traceless Hermitian p x p K_1..K_m, V = {(v_1..v_m) in (C^p)^m : sum_j K_j v_j = 0}.
Find V_1..V_r in V (not all zero) with sum_i v_a^{(i)*} K_l v_b^{(i)} = 0 for all a, b, l."""
import numpy as np, sys
from scipy.optimize import least_squares
p, m, r, seed, ntry = [int(x) for x in sys.argv[1:6]]
rng = np.random.default_rng(seed)
def tlh(d):
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); A = (A + A.conj().T) / 2
    return A - np.trace(A) / d * np.eye(d)
K = np.array([tlh(p) for _ in range(m)])
Kst = np.hstack(list(K))                       # p x pm
_, s, vh = np.linalg.svd(Kst); Bas = vh[p:].conj().T          # pm x (pm - p) basis of V
d = Bas.shape[1]
def res(x):
    c = (x[:r * d] + 1j * x[r * d:]).reshape(r, d)
    V = (c @ Bas.T).reshape(r, m, p)           # V[i, a, :] = v_a^{(i)}
    M = np.einsum('iax,lxy,iby->lab', V.conj(), K, V)
    return np.concatenate([M.real.ravel(), M.imag.ravel(), [np.sum(abs(c) ** 2) - 1]])
best = 1e9
for t in range(ntry):
    sol = least_squares(res, rng.normal(size=2 * r * d) / np.sqrt(r * d), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=3000)
    best = min(best, np.linalg.norm(sol.fun))
    if best < 1e-10: break
print(f'p={p} m={m} r={r} seed={seed}: dim V={d}, min residual {best:.3e}')
