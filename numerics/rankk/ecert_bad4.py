"""m = 4, p = 3 with K's having no common isotropic vector (perturbed). Search any-rank E-certificate."""
import numpy as np, sys
from scipy.optimize import least_squares
r, seed, eps = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
rng = np.random.default_rng(seed); p, m = 3, 4
def tlh(d):
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); A = (A + A.conj().T) / 2
    return A - np.trace(A) / d * np.eye(d)
K0 = [np.diag([1, 1, -2]).astype(complex), np.diag([1, -1, 0]).astype(complex),
      np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], complex), np.array([[0, -1j, 0], [1j, 0, 0], [0, 0, 0]])]
K = np.array([k + eps * tlh(3) for k in K0])
# check: min over unit f of sum_l (f^* K_l f)^2
def iso(x):
    f = x[:3] + 1j * x[3:]; f = f / np.linalg.norm(f); return np.array([(f.conj() @ k @ f).real for k in K])
bi = min(np.linalg.norm(least_squares(iso, rng.normal(size=6)).fun) for _ in range(30))
_, s, vh = np.linalg.svd(np.hstack(list(K))); Bas = vh[p:].conj().T; d = Bas.shape[1]
def res(x):
    c = (x[:r * d] + 1j * x[r * d:]).reshape(r, d); V = (c @ Bas.T).reshape(r, m, p)
    M = np.einsum('iax,lxy,iby->lab', V.conj(), K, V)
    return np.concatenate([M.real.ravel(), M.imag.ravel(), [np.sum(abs(c) ** 2) - 1]])
best = min(np.linalg.norm(least_squares(res, rng.normal(size=2 * r * d) / np.sqrt(r * d), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000).fun) for _ in range(10))
print(f'eps={eps} seed={seed} r={r}: min isotropy defect {bi:.3e}, min certificate residual {best:.3e}')
