"""Build actual 9x9 Hermitian H_j from saved data and test X=[e1,e2,e3] by finite differences of
F(X)=sum_j ||tl(X^* H_j X)||^2 on the Grassmannian chart X(W)=[I;W](I+W^*W)^{-1/2}."""
import numpy as np, sys
d = np.load(sys.argv[1])
x, T, C, mu = d['x'], d['T'], d['C'], d['mu']
k, m, q = 3, 3, 6
def herm_basis(dd):
    B = []
    for a in range(dd):
        E = np.zeros((dd, dd), complex); E[a, a] = 1; B.append(E)
    for a in range(dd):
        for b in range(a + 1, dd):
            E = np.zeros((dd, dd), complex); E[a, b] = E[b, a] = 1 / np.sqrt(2); B.append(E)
            E = np.zeros((dd, dd), complex); E[a, b] = 1j / np.sqrt(2); E[b, a] = -1j / np.sqrt(2); B.append(E)
    return B
HB = herm_basis(q)
H = []
for j in range(m):
    G = sum(x[36 * j + r] * HB[r] for r in range(36))
    Hj = np.zeros((9, 9), complex)
    Hj[:3, :3] = mu[j] * np.eye(3) + T[j]
    Hj[3:, :3] = C[j]; Hj[:3, 3:] = C[j].conj().T; Hj[3:, 3:] = G
    assert np.allclose(Hj, Hj.conj().T)
    H.append(Hj)
tl = lambda A: A - np.trace(A) / A.shape[0] * np.eye(A.shape[0])
def F(X): return sum(np.linalg.norm(tl(X.conj().T @ Hj @ X)) ** 2 for Hj in H)
def chart(W):
    Y = np.vstack([np.eye(3), W]); w, V = np.linalg.eigh(Y.conj().T @ Y)
    return Y @ V @ np.diag(w ** -0.5) @ V.conj().T
X0 = chart(np.zeros((q, k)))
F0 = F(X0)
# gradient check
R = (np.eye(9) - X0 @ X0.conj().T) @ sum(Hj @ X0 @ tl(X0.conj().T @ Hj @ X0) for Hj in H)
print('F0 =', F0, ' |grad| =', np.linalg.norm(R))
# finite-difference Hessian in real coordinates of W (36 dims)
Wb = []
for a in range(q):
    for b in range(k):
        E = np.zeros((q, k), complex); E[a, b] = 1; Wb.append(E); Wb.append(1j * E)
h = 1e-4
N = len(Wb); Hfd = np.zeros((N, N))
for i in range(N):
    for j in range(i, N):
        f = lambda a, b: F(chart(a * h * Wb[i] + b * h * Wb[j]))
        Hfd[i, j] = Hfd[j, i] = (f(1, 1) - f(1, -1) - f(-1, 1) + f(-1, -1)) / (4 * h * h)
ev = np.linalg.eigvalsh(Hfd)
print('finite-difference Hessian eigenvalues: min %.4f  max %.4f' % (ev[0], ev[-1]))
print('predicted min (2*lambda_min(h)) =', 2 * float(d['lm']))
rng = np.random.default_rng(0)
worst = np.inf
for t in [1e-1, 3e-2, 1e-2, 3e-3, 1e-3]:
    for _ in range(4000):
        W = rng.normal(size=(q, k)) + 1j * rng.normal(size=(q, k)); W *= t / np.linalg.norm(W)
        worst = min(worst, (F(chart(W)) - F0) / t ** 2)
    print(f'radius {t:g}: min (F-F0)/r^2 over 4000 random directions so far = {worst:.4f}')
