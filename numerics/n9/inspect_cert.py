import numpy as np, sys
from scipy.optimize import least_squares
seed, m, r = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
exec(open('lowrank_cert.py').read().split('best = np.inf')[0].replace("seed, m, r = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])", f"seed, m, r = {seed}, {m}, {r}").replace("ntry = int(sys.argv[4]) if len(sys.argv) > 4 else 20", "ntry=1"))
for t in range(20):
    sol = least_squares(resid, rng.normal(size=r * d), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
    if np.linalg.norm(sol.fun) < 1e-10: break
Y = sol.x.reshape(r, d); Y /= np.linalg.norm(Y)
# canonical: diagonalize Gram of the family so that B_i are orthogonal
Bi = np.einsum('ra,aij->rij', Y, Bo)
Gm = np.einsum('aij,bij->ab', Bi.conj(), Bi).real
w, V = np.linalg.eigh(Gm); Bi = np.einsum('ab,bij->aij', V.T, Bi)
print('residual', np.linalg.norm(sol.fun), ' family weights', np.round(w, 4))
for i, B in enumerate(Bi):
    sv = np.linalg.svd(B, compute_uv=False)
    blocks = [B[3*j:3*j+3] for j in range(m)]
    s_ = [np.trace(b).real / 3 for b in blocks]
    print(f'B_{i}: singular values {np.round(sv / sv[0], 4)}, s_j = {np.round(s_, 4)}')
    for l in range(m):
        print('   ||B T_l B^*|| =', round(np.linalg.norm(B @ T[l] @ B.conj().T), 4), end='')
    print()
    # B^* B and per-term
    print('   eig(B^*B):', np.round(np.linalg.eigvalsh(B.conj().T @ B), 4))
# do the B_i share a row space / column space?
U = np.hstack(list(Bi)); print('rank of [B_1 B_2 B_3] (columns):', np.linalg.matrix_rank(U, 1e-8))
R = np.vstack([B.conj().T for B in Bi]); print('rank of stacked B^*:', np.linalg.matrix_rank(R, 1e-8))
