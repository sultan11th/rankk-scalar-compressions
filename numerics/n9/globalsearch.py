"""Multistart Riemannian descent of F on Gr(3,C^9) for the H_j of a saved instance."""
import numpy as np, sys
exec(open('verify_strict.py').read().split('# gradient check')[0])
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
nstart = int(sys.argv[3]) if len(sys.argv) > 3 else 100
def grad(X):
    Ts = [tl(X.conj().T @ Hj @ X) for Hj in H]
    return 4 * (np.eye(9) - X @ X.conj().T) @ sum(Hj @ X @ Tj for Hj, Tj in zip(H, Ts))
def retr(X): Q, R = np.linalg.qr(X); return Q
res = []
for s in range(nstart):
    X = retr(rng.normal(size=(9, 3)) + 1j * rng.normal(size=(9, 3)))
    f = F(X); eta = 1e-3
    for it in range(20000):
        g = grad(X); gn = np.linalg.norm(g) ** 2
        if gn < 1e-24 or f < 1e-20: break
        while True:
            Xn = retr(X - eta * g); fn = F(Xn)
            if fn <= f - 1e-4 * eta * gn: break
            eta *= 0.5
            if eta < 1e-16: break
        X, f = Xn, fn; eta *= 2
    res.append(f)
    print(f'start {s:3d}: F = {f:.3e}  iters {it}', flush=True)
res = np.array(res)
print('min F found:', res.min(), '  count with F<1e-10:', (res < 1e-10).sum(), 'of', len(res))
