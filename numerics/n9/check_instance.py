import numpy as np, re, sys
from fractions import Fraction as Fr
lines = open('barrier_instance.txt').read().splitlines()
H = []; cur = None
for ln in lines:
    if ln.startswith('#'): continue
    if ln.startswith('H_'): cur = []; H.append(cur); continue
    row = []
    for tok in ln.split():
        mt = re.fullmatch(r'(-?[\d/]+)([+-])([\d/]+)i', tok)
        re_, sg, im_ = mt.groups()
        row.append(float(Fr(re_)) + (1 if sg == '+' else -1) * 1j * float(Fr(im_)))
    cur.append(row)
H = [np.array(h) for h in H]
assert all(np.allclose(h, h.conj().T) for h in H)
tl = lambda A: A - np.trace(A) / A.shape[0] * np.eye(A.shape[0])
def F(X): return sum(np.linalg.norm(tl(X.conj().T @ h @ X)) ** 2 for h in H)
def chart(W):
    Y = np.vstack([np.eye(3), W]); w, V = np.linalg.eigh(Y.conj().T @ Y)
    return Y @ V @ np.diag(w ** -0.5) @ V.conj().T
X0 = chart(np.zeros((6, 3))); F0 = F(X0)
G = 4 * (np.eye(9) - X0 @ X0.conj().T) @ sum(h @ X0 @ tl(X0.conj().T @ h @ X0) for h in H)
print('F0 =', F0, '|grad| =', np.linalg.norm(G))
Wb = []
for a in range(6):
    for b in range(3):
        E = np.zeros((6, 3), complex); E[a, b] = 1; Wb.append(E); Wb.append(1j * E)
hh = 1e-4; N = 36; Hfd = np.zeros((N, N))
for i in range(N):
    for j in range(i, N):
        f = lambda a, b: F(chart(a * hh * Wb[i] + b * hh * Wb[j]))
        Hfd[i, j] = Hfd[j, i] = (f(1, 1) - f(1, -1) - f(-1, 1) + f(-1, -1)) / (4 * hh * hh)
print('FD Hessian min eigenvalue:', np.linalg.eigvalsh(Hfd)[0])
rng = np.random.default_rng(5)
def grad(X):
    Ts = [tl(X.conj().T @ h @ X) for h in H]
    return 4 * (np.eye(9) - X @ X.conj().T) @ sum(h @ X @ t for h, t in zip(H, Ts))
best = []
for s in range(8):
    X, _ = np.linalg.qr(rng.normal(size=(9, 3)) + 1j * rng.normal(size=(9, 3))); f = F(X); eta = 1e-3
    for it in range(20000):
        g = grad(X); gn = np.linalg.norm(g) ** 2
        if gn < 1e-24 or f < 1e-20: break
        while True:
            Xn, _ = np.linalg.qr(X - eta * g); fn = F(Xn)
            if fn <= f - 1e-4 * eta * gn or eta < 1e-16: break
            eta *= 0.5
        X, f = Xn, fn; eta *= 2
    best.append(f)
print('global starts, final F:', ['%.1e' % b for b in best])
