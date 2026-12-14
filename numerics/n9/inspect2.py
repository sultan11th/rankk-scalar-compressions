import numpy as np, sys
from scipy.optimize import least_squares
seed, m, r = int(sys.argv[1]), int(sys.argv[2]), 2
exec(open('lowrank_cert.py').read().split('best = np.inf')[0].replace("seed, m, r = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])", f"seed, m, r = {seed}, {m}, {r}").replace("ntry = int(sys.argv[4]) if len(sys.argv) > 4 else 20", "ntry=1"))
for t in range(60):
    sol = least_squares(resid, rng.normal(size=r * d), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
    if np.linalg.norm(sol.fun) < 1e-11: break
print('residual', np.linalg.norm(sol.fun), 'after', t + 1, 'starts')
Y = sol.x.reshape(r, d); Y /= np.linalg.norm(Y)
Bi = np.einsum('ra,aij->rij', Y, Bo)
# common row space R (2-dim in C^3)
Rows = np.vstack([B for B in Bi])               # rows of B_i: B_i is 3m x 3, row space in C^3 (as conj)
u, s, vh = np.linalg.svd(Rows); print('row-space singular values', np.round(s, 6))
R = vh[:2].conj().T                             # 3x2, B_i = B_i R R^*
rr = vh[2].conj()                               # unit normal
for i in range(2): print('|B_i - B_i R R^*| =', np.linalg.norm(Bi[i] - Bi[i] @ R @ R.conj().T))
tau = [R.conj().T @ T[l] @ R for l in range(m)]
beta = [R.conj().T @ T[l] @ rr for l in range(m)]
V = np.array([np.concatenate([t.real.ravel(), t.imag.ravel()]) for t in tau])
print('rank of span{tau_l} in Herm(2):', np.linalg.matrix_rank(V, 1e-8), ' traces:', np.round([np.trace(t).real for t in tau], 4))
print('|beta_l|:', np.round([np.linalg.norm(b) for b in beta], 4))
# reduced 2x2 blocks A_ij = R^* B_{i,j} R
A = [[R.conj().T @ Bi[i][3*j:3*j+3] @ R for j in range(m)] for i in range(2)]
for i in range(2):
    print(f'i={i}: blocks anti-hermitian?', all(np.allclose(a, -a.conj().T, atol=1e-9) for a in A[i]),
          ' |B_ij - R A_ij R^*|:', max(np.linalg.norm(Bi[i][3*j:3*j+3] - R @ A[i][j] @ R.conj().T) for j in range(m)))
# relation between family members: A_2j = A_1j N ?
Ast1 = np.vstack(A[0]); Ast2 = np.vstack(A[1])
N, res, rk, sv = np.linalg.lstsq(Ast1, Ast2, rcond=None)
print('A_2 = A_1 N residual:', np.linalg.norm(Ast1 @ N - Ast2), ' N =\n', np.round(N, 4))
Nl, *_ = np.linalg.lstsq(Ast1.conj().T, Ast2.conj().T, rcond=None)
for l in range(m):
    print('l', l, ' |N tau N^* + tau| =', round(np.linalg.norm(N @ tau[l] @ N.conj().T + tau[l]), 6), ' det tau =', round(np.linalg.det(tau[l]).real, 4))
