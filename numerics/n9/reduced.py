"""Large-scale limit at n=3m, c=0, rank C = 3m-3.
K' = {B=[B_1;..;B_m] in C^{3m x 3}: B_j = s_j I + i K_j (K_j Herm, s_j real), sum_j T_j B_j = 0}.
Want rho >= 0 (nonzero) on K' with sum_i B_i T_l B_i^* = 0 for every l.
Prints dim K', dim of kernel of the linear map on Sym(K'), and best lambda_min/trace inside that kernel."""
import numpy as np, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
m = int(sys.argv[2]) if len(sys.argv) > 2 else 3
k = 3

def herm_basis(d):
    B = []
    for a in range(d):
        E = np.zeros((d, d), complex); E[a, a] = 1; B.append(E)
    for a in range(d):
        for b in range(a + 1, d):
            E = np.zeros((d, d), complex); E[a, b] = E[b, a] = 1; B.append(E)
            E = np.zeros((d, d), complex); E[a, b] = 1j; E[b, a] = -1j; B.append(E)
    return B

def rand_tl(d):
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); A = (A + A.conj().T) / 2
    return A - np.trace(A) / d * np.eye(d)

def realvec(M):
    return np.concatenate([M.real.ravel(), M.imag.ravel()])

def null_space(M, tol=1e-9):
    u, s, vh = np.linalg.svd(M)
    r = (s > tol * max(1, s[0])).sum()
    return vh[r:].conj().T

T = [rand_tl(k) for _ in range(m)]
HB = herm_basis(k)
# parameters: for each j, s_j (1) and K_j (9)
params = []
for j in range(m):
    E = [np.zeros((k, k), complex) for _ in range(m)]; E[j] = np.eye(k); params.append(E)
    for H in HB:
        E = [np.zeros((k, k), complex) for _ in range(m)]; E[j] = 1j * H; params.append(E)
P = len(params)
# constraint sum_j T_j B_j = 0
Mc = np.array([realvec(sum(T[j] @ E[j] for j in range(m))) for E in params]).T
Nb = null_space(Mc)                       # P x d
d = Nb.shape[1]
Bs = []
for c in Nb.T:
    Bs.append(np.vstack([sum(c[p] * params[p][j] for p in range(P)) for j in range(m)]))
print('dim K\' =', d)
# linear map Sym(d) -> (sum_i B_i T_l B_i^*)_l : bilinear sym in (a,b): (B_a T B_b^* + B_b T B_a^*)/2
cols = []
idx = []
for a in range(d):
    for b in range(a, d):
        v = []
        for l in range(m):
            X = Bs[a] @ T[l] @ Bs[b].conj().T
            X = (X + X.conj().T) / (2 if a != b else 2)
            v.append(realvec(X))
        cols.append(np.concatenate(v)); idx.append((a, b))
L = np.array(cols).T
Z = null_space(L)
print('dim Sym(K\') =', len(idx), ' rank of map =', len(idx) - Z.shape[1], ' kernel dim =', Z.shape[1])
# search for psd element in kernel: maximize lambda_min(rho)/tr(rho)
def tomat(z):
    R = np.zeros((d, d))
    for t, (a, b) in enumerate(idx):
        if a == b: R[a, a] = z[t]
        else: R[a, b] = R[b, a] = z[t] / 2
    return R
if Z.shape[1]:
    from scipy.optimize import minimize
    best = -np.inf
    for trial in range(20):
        x0 = rng.normal(size=Z.shape[1])
        def f(x):
            R = tomat(Z @ x); t = np.trace(R)
            if abs(t) < 1e-12: return 1e3
            w = np.linalg.eigvalsh(R / t)
            return -w[0]
        r = minimize(f, x0, method='Nelder-Mead', options={'maxiter': 20000, 'xatol': 1e-10, 'fatol': 1e-12})
        best = max(best, -r.fun)
    print('best lambda_min/trace over kernel:', best)
