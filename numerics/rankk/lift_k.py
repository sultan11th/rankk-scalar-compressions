"""Rank-k check of the quaternion lift in the case c = k-2 (common kernel of the T_j of dimension k-2).
n = k(m+1)-2.  Build H_j with X = [e_0..e_{k-1}], T_j = K_j (+) 0_c, solve the linear conditions 1-5,
and compare sum_a (second-order coefficient of F along X + t Z_a) with -4 F |w|^2."""
import numpy as np, sys
k, m, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = np.random.default_rng(seed); c = k - 2; n = k * (m + 1) - 2
def crandn(*s): return rng.standard_normal(s) + 1j * rng.standard_normal(s)
def hermr(d): A = crandn(d, d); return (A + A.conj().T) / 2
def tl(A): d = A.shape[0]; return A - np.trace(A) / d * np.eye(d)
mu = rng.standard_normal(m); K = [tl(hermr(2)) for _ in range(m)]
H = []
for j in range(m):
    Hj = hermr(n)
    Hj[:k, :k] = mu[j] * np.eye(k); Hj[:2, :2] += K[j]
    H.append(Hj)
X = np.eye(n)[:, :k].astype(complex); Q = X[:, :2]; x = X[:, 2:]
def F(Y):
    q, _ = np.linalg.qr(Y); return sum(np.linalg.norm(tl(q.conj().T @ h @ q)) ** 2 for h in H)
F0 = F(X); assert abs(F0 - sum(np.linalg.norm(t) ** 2 for t in K)) < 1e-9
s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.diag([1.0 + 0j, -1])
u = [np.eye(2, dtype=complex), 1j * s1, 1j * s2, 1j * s3]
nu = 4 * n + 8 * n * c
def unpack(v):
    w = (v[:2 * n] + 1j * v[2 * n:4 * n]).reshape(n, 2)
    z = (v[4 * n:4 * n + 4 * n * c] + 1j * v[4 * n + 4 * n * c:]).reshape(4, n, c)
    return w, z
def cons(v):
    w, z = unpack(v); out = []
    for r in [-1j * h @ Q for h in H] + [Q, 1j * Q]:
        for uk in u: out.append([np.trace(w.conj().T @ r @ uk).real])
    for a in range(4):
        W = w @ u[a]
        e = Q.conj().T @ z[a] + W.conj().T @ x; out += [e.real.ravel(), e.imag.ravel()]
        e = x.conj().T @ z[a]; out += [e.real.ravel(), e.imag.ravel()]
        for h in H:
            lam = np.trace(W.conj().T @ h @ Q + Q.conj().T @ h @ W).real / 2
            e = Q.conj().T @ h @ z[a] + W.conj().T @ h @ x; out += [e.real.ravel(), e.imag.ravel()]
            e = x.conj().T @ h @ z[a] - lam / 2 * np.eye(c); out += [e.real.ravel(), e.imag.ravel()]
    return np.concatenate([np.ravel(o) for o in out])
A = np.array([cons(e) for e in np.eye(nu)]).T
neq_formula = 4 * m + 8 + 16 * c + 8 * c * c + 16 * m * c + 8 * m * c * c
sv = np.linalg.svd(A, compute_uv=False); rk = int((sv > 1e-9 * sv[0]).sum())
print(f'k={k} m={m} n={n}: unknowns {nu}, equations {A.shape[0]} (formula {neq_formula}), rank {rk}, kernel dim {nu - rk}')
_, _, vh = np.linalg.svd(A); ker = vh[rk:]
v = ker.T @ rng.standard_normal(len(ker)); w, z = unpack(v)
print('  |cons| =', np.linalg.norm(cons(v)), ' |w|^2 =', np.linalg.norm(w) ** 2)
tot = 0
for a in range(4):
    Z = np.hstack([w @ u[a], z[a]])
    for h in H:   # M1 scalar check
        M1 = Z.conj().T @ h @ X + X.conj().T @ h @ Z; assert np.linalg.norm(tl(M1)) < 1e-8
    t = 1e-3; e2 = (F(X + t * Z) + F(X - t * Z) - 2 * F0) / (2 * t * t); tot += e2
print(f'  sum_a e2 = {tot:.6f}   -4 F |w|^2 = {-4 * F0 * np.linalg.norm(w) ** 2:.6f}')
