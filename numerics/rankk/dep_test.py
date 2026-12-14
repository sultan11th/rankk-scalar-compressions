"""Two descent mechanisms for many matrices.
A (c = 0, n = km, T_m = 0): directions Y_A = Psi(iA), A over an orthonormal Hermitian basis; sum e2 = -2 F |Psi|^2.
B (c >= 1, K_j linearly dependent): directions [y f_a^*, z_a]; sum e2 = -2 F |y|^2."""
import numpy as np, sys
mode, k, m, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rng = np.random.default_rng(seed)
def crandn(*s): return rng.standard_normal(s) + 1j * rng.standard_normal(s)
def hermr(d): A = crandn(d, d); return (A + A.conj().T) / 2
def tl(A): d = A.shape[0]; return A - np.trace(A) / d * np.eye(d)
def herm_basis(d):
    B = []
    for a in range(d):
        E = np.zeros((d, d), complex); E[a, a] = 1; B.append(E)
    for a in range(d):
        for b in range(a + 1, d):
            E = np.zeros((d, d), complex); E[a, b] = E[b, a] = 1 / np.sqrt(2); B.append(E)
            E = np.zeros((d, d), complex); E[a, b] = 1j / np.sqrt(2); E[b, a] = -1j / np.sqrt(2); B.append(E)
    return B
def null(A, tol=1e-9):
    u, s, vh = np.linalg.svd(A); r = int((s > tol * s[0]).sum()); return vh[r:].conj().T
def makeF(H):
    def F(Y):
        q, _ = np.linalg.qr(Y); return sum(np.linalg.norm(tl(q.conj().T @ h @ q)) ** 2 for h in H)
    return F
def e2fd(F, X, Z, t=1e-3): return (F(X + t * Z) + F(X - t * Z) - 2 * F(X)) / (2 * t * t)
if mode == 'A':
    n = k * m; N = n - k; mu = rng.standard_normal(m)
    T = [tl(hermr(k)) for _ in range(m - 1)] + [np.zeros((k, k), complex)]
    C = [crandn(N, k) for _ in range(m - 2)]
    C.append(-sum(C[j] @ T[j] for j in range(m - 2)) @ np.linalg.inv(T[m - 2])); C.append(crandn(N, k))
    H = []
    for j in range(m):
        h = hermr(n); h[:k, :k] = mu[j] * np.eye(k) + T[j]; h[k:, :k] = C[j]; h[:k, k:] = C[j].conj().T; H.append(h)
    X = np.eye(n)[:, :k].astype(complex); F = makeF(H); F0 = F(X)
    Yb = null(np.hstack([X] + [H[j] @ X for j in range(m - 1)]).conj().T)          # basis of script-Y
    Phi = X.conj().T @ H[m - 1] @ Yb
    print(f'A: k={k} m={m} n={n}  dim Y = {Yb.shape[1]}  cond(Phi) = {np.linalg.cond(Phi):.2f}')
    Psi = Yb @ np.linalg.inv(Phi); tot = 0
    for A in herm_basis(k):
        Y = Psi @ (1j * A)
        for h in H: assert np.linalg.norm(Y.conj().T @ h @ X + X.conj().T @ h @ Y) < 1e-8
        tot += e2fd(F, X, Y)
    print(f'   sum e2 = {tot:.5f}    -2 F |Psi|^2 = {-2 * F0 * np.linalg.norm(Psi) ** 2:.5f}')
else:
    c = int(sys.argv[5]); n = int(sys.argv[6]); p = k - c; N = n - k; mu = rng.standard_normal(m)
    K = [tl(hermr(p)) for _ in range(m)]
    CQ = [crandn(N, p) for _ in range(m - 1)]
    CQ.append(-sum(CQ[j] @ K[j] for j in range(m - 1)) @ np.linalg.inv(K[m - 1]))
    H = []
    for j in range(m):
        h = hermr(n); h[:k, :k] = mu[j] * np.eye(k); h[:p, :p] += K[j]
        h[k:, :p] = CQ[j]; h[:p, k:] = CQ[j].conj().T; H.append(h)
    X = np.eye(n)[:, :k].astype(complex); Q = X[:, :p]; x = X[:, p:]; F = makeF(H); F0 = F(X)
    Mfull = np.hstack([X] + [h @ X for h in H])
    print(f'B: k={k} p={p} c={c} m={m} n={n}  rank M = {np.linalg.matrix_rank(Mfull)} (bound km+c = {k*m+c})')
    # real span of K: basis L_beta
    HB = herm_basis(p); coords = np.array([[np.trace(b @ kk).real for b in HB] for kk in K])   # m x p^2
    u, s, vh = np.linalg.svd(coords); dK = int((s > 1e-9).sum()); kap = (u[:, :dK] * s[:dK])      # K_j = sum_b kap[j,b] L_b
    rows = [X.conj().T] + [Q.conj().T @ h for h in H]
    for i in range(c):
        for b in range(dK):
            rows.append(sum(kap[j, b] * (x[:, i].conj() @ H[j]) for j in range(m)).reshape(1, n))
    ys = null(np.vstack(rows)); print(f'   d_K = {dK}, conditions {np.vstack(rows).shape[0]}, solutions y: {ys.shape[1]}')
    y = ys @ crandn(ys.shape[1]); tot = 0
    # real-linear system for z (n x c)
    def zcons(v):
        z = (v[:n * c] + 1j * v[n * c:]).reshape(n, c); out = []
        e = Q.conj().T @ z; out += [e.real.ravel(), e.imag.ravel()]
        e = x.conj().T @ z; e = e + e.conj().T; out += [e.real.ravel(), e.imag.ravel()]
        for h in H:
            e = Q.conj().T @ h @ z; out += [e.real.ravel(), e.imag.ravel()]
            e = x.conj().T @ h @ z; e = e + e.conj().T; out += [e.real.ravel(), e.imag.ravel()]
        return np.concatenate(out)
    Az = np.array([zcons(e) for e in np.eye(2 * n * c)]).T
    for a in range(p):
        f = np.eye(p)[a].astype(complex); rhs = []
        rhs += [np.zeros(p * c), np.zeros(p * c), np.zeros(c * c), np.zeros(c * c)]
        for h in H:
            e = -np.outer(f, y.conj() @ h @ x); rhs += [e.real.ravel(), e.imag.ravel(), np.zeros(c * c), np.zeros(c * c)]
        rhs = np.concatenate(rhs); v = np.linalg.lstsq(Az, rhs, rcond=None)[0]
        assert np.linalg.norm(Az @ v - rhs) < 1e-8, np.linalg.norm(Az @ v - rhs)
        z = (v[:n * c] + 1j * v[n * c:]).reshape(n, c); Z = np.hstack([np.outer(y, f.conj()), z])
        for h in H: assert np.linalg.norm(Z.conj().T @ h @ X + X.conj().T @ h @ Z) < 1e-7
        tot += e2fd(F, X, Z)
    print(f'   sum e2 = {tot:.5f}    -2 F |y|^2 = {-2 * F0 * np.linalg.norm(y) ** 2:.5f}')
