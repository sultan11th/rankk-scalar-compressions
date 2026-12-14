import numpy as np, sys
from scipy.optimize import least_squares
p, m, r, seed = [int(x) for x in sys.argv[1:5]]
rng = np.random.default_rng(seed)
def tlh(d):
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); A = (A + A.conj().T) / 2
    return A - np.trace(A) / d * np.eye(d)
K = np.array([tlh(p) for _ in range(m)])
_, s, vh = np.linalg.svd(np.hstack(list(K))); Bas = vh[p:].conj().T; d = Bas.shape[1]
def unp(x):
    c = (x[:r * d] + 1j * x[r * d:]).reshape(r, d); return c, (c @ Bas.T).reshape(r, m, p)
def res(x):
    c, V = unp(x); M = np.einsum('iax,lxy,iby->lab', V.conj(), K, V)
    return np.concatenate([M.real.ravel(), M.imag.ravel(), [np.sum(abs(c) ** 2) - 1]])
np.set_printoptions(precision=4, suppress=True, linewidth=200)
for t in range(40):
    sol = least_squares(res, rng.normal(size=2 * r * d) / np.sqrt(r * d), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=3000)
    if np.linalg.norm(sol.fun) < 1e-10: break
print('residual', np.linalg.norm(sol.fun))
c, V = unp(sol.x)
for i in range(r):
    print(f'V_{i} (rows a=1..m, as m x p matrix): sing vals', np.linalg.svd(V[i], compute_uv=False))
allV = V.reshape(r * m, p); print('all v stacked: sing vals', np.linalg.svd(allV, compute_uv=False))
# Y_i^* = V_i^T-like map; rho as operator on C^m (x) C^p : row space in C^p, column space in C^m
big = np.transpose(V, (1, 0, 2)).reshape(m, r * p); print('C^m-side sing vals', np.linalg.svd(big, compute_uv=False))
# jacobian rank at solution (local dimension of the solution set)
J = sol.jac; sj = np.linalg.svd(J, compute_uv=False); print('unknowns', J.shape[1], 'jac rank', int((sj > 1e-8 * sj[0]).sum()))
