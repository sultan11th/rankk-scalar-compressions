"""Search for low-rank exact certificates in the reduced problem at n = 3m:
B_1..B_r in K' (unit total norm) with sum_i B_i T_l B_i^* = 0 for all l.  Prints min residual."""
import numpy as np, sys
from scipy.optimize import least_squares
seed, m, r = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
ntry = int(sys.argv[4]) if len(sys.argv) > 4 else 20
src = open('reduced.py').read().split("print('dim K\\' =', d)")[0]
sys.argv = ['reduced.py', str(seed), str(m)]
exec(src)
Bs = np.array(Bs)              # d x 3m x 3, real basis of K'
G = np.einsum('aij,bij->ab', Bs.conj(), Bs).real
L = np.linalg.cholesky(G); Linv = np.linalg.inv(L)
Bo = np.einsum('ab,bij->aij', Linv, Bs)   # orthonormal basis (real inner product)
def resid(y):
    Y = y.reshape(r, d); Y = Y / np.linalg.norm(Y)
    Bi = np.einsum('ra,aij->rij', Y, Bo)
    out = []
    for l in range(m):
        M = sum(Bi[i] @ T[l] @ Bi[i].conj().T for i in range(r))
        out += [M.real.ravel(), M.imag.ravel()]
    return np.concatenate(out)
best = np.inf
for t in range(ntry):
    sol = least_squares(resid, rng.normal(size=r * d), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
    best = min(best, np.linalg.norm(sol.fun))
print(f'seed {seed} m={m} rank {r}: dim K\'={d}, min residual over {ntry} starts = {best:.3e}')
