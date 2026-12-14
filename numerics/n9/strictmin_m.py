"""General m: T from reduced.py seed (same RNG), n = 3m, C = s * Vperp^*, mu = 0.
Maximise lambda_min of h over Gamma and save the result."""
import numpy as np, sys
from scipy.optimize import minimize
seed, m = int(sys.argv[1]), int(sys.argv[2]); svals = [float(x) for x in sys.argv[3].split(',')]
rng = np.random.default_rng(seed)
k = 3; n = 3 * m; q = n - 3
def rand_tl(d):
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); A = (A + A.conj().T) / 2
    return A - np.trace(A) / d * np.eye(d)
T = [rand_tl(k) for _ in range(m)]
def herm_basis(d):
    B = []
    for a in range(d):
        E = np.zeros((d, d), complex); E[a, a] = 1; B.append(E)
    for a in range(d):
        for b in range(a + 1, d):
            E = np.zeros((d, d), complex); E[a, b] = E[b, a] = 1 / np.sqrt(2); B.append(E)
            E = np.zeros((d, d), complex); E[a, b] = 1j / np.sqrt(2); E[b, a] = -1j / np.sqrt(2); B.append(E)
    return B
tl = lambda A: A - np.trace(A) / A.shape[0] * np.eye(A.shape[0])
Wb = []
for a in range(q):
    for b in range(k):
        E = np.zeros((q, k), complex); E[a, b] = 1; Wb.append(E); Wb.append(1j * E)
N = len(Wb)
Wst = np.array(Wb)                                   # N x q x k
def gram_bilinear(f):   # f(Wi, Wj) symmetric real bilinear
    M = np.zeros((N, N))
    for i in range(N):
        for j in range(i, N):
            M[i, j] = M[j, i] = f(Wb[i], Wb[j])
    return M
Ast = np.vstack(T); U, s_, Vh = np.linalg.svd(Ast); Vperp = U[:, 3:]
S = sum(t @ t for t in T)
HB = herm_basis(q)
# Gamma term bilinear: 2 Re tr(T_j W_i^* G W_k)  (symmetrised)
Agam = []
for j in range(m):
    TW = np.einsum('ab,ncb->nca', T[j], Wst.conj())     # (W^* )... compute tr(T W_i^* G W_k) = sum G_{xy} (W_k T W_i^*)_{yx}
    for G in HB:
        GW = np.einsum('xy,nyb->nxb', G, Wst)            # G W_k
        # tr(T W_i^* G W_k) = sum_{a,b} T_{ab} (W_i^* G W_k)_{ba}
        M = np.einsum('ab,ixb,kxa->ik', T[j], Wst.conj(), GW)
        M = 2 * M.real; Agam.append((M + M.T) / 2)
Agam = np.array(Agam)
Hs = -2 * np.einsum('ab,ixb,kxa->ik', S, Wst.conj(), Wst).real; Hs = (Hs + Hs.T) / 2
F0 = sum(np.linalg.norm(t) ** 2 for t in T)
print('seed', seed, 'm', m, 'n', n, 'F =', round(F0, 4), flush=True)
x = np.zeros(len(Agam))
for sc in svals:
    Cbig = sc * Vperp.conj().T
    C = [Cbig[:, 3 * j:3 * j + 3] for j in range(m)]
    def Lmap(W):
        return [tl(C[j].conj().T @ W + W.conj().T @ C[j]) for j in range(m)]
    Ls = [Lmap(W) for W in Wb]
    Hc = np.array([[sum(np.vdot(Ls[i][j], Ls[kk][j]).real for j in range(m)) for kk in range(N)] for i in range(N)])
    H0 = Hc + Hs
    for beta in (3, 30, 300, 3000):
        def f(x):
            H = H0 + np.tensordot(x, Agam, 1)
            w, V = np.linalg.eigh(H)
            e = np.exp(-beta * (w - w[0])); p = e / e.sum()
            val = w[0] - np.log(e.sum()) / beta
            g = np.einsum('i,rab,ai,bi->r', p, Agam, V, V)
            return -val, -g
        x = minimize(f, x, jac=True, method='L-BFGS-B', options={'maxiter': 5000}).x
    lm = np.linalg.eigvalsh(H0 + np.tensordot(x, Agam, 1))[0]
    print(f'  s={sc:7.1f}  max lambda_min(h) = {lm:+.5f}', flush=True)
    np.savez(f'strict_m{m}_seed{seed}_s{sc:g}.npz', x=x, T=np.array(T), C=np.array(C), mu=np.zeros(m), lm=lm)
