"""Rank-r scalar compressions: numerical landscape of f(Q) = sum_j ||tl(Q^* A_j Q)||_F^2
over n x r isometries Q (Q from QR of a free complex matrix).
Reports, per instance, the best value and how many starts end at a clearly positive local minimum.
Usage: python rank3.py n r m trials family [starts]
family: rand | diagpert<eps> | diag | spin"""
import torch, numpy as np, sys
torch.set_num_threads(2); torch.set_default_dtype(torch.float64)

def herm(n, g):
    X = torch.randn(n, n, dtype=torch.complex128, generator=g); return (X + X.conj().T) / 2

def spin(n):
    j = (n - 1) / 2; mvals = np.arange(j, -j - 1, -1)
    Jp = np.zeros((n, n), complex)
    for k in range(1, n):
        Jp[k - 1, k] = np.sqrt(j * (j + 1) - mvals[k] * (mvals[k] + 1))
    Jx = (Jp + Jp.conj().T) / 2; Jy = (Jp - Jp.conj().T) / 2j; Jz = np.diag(mvals)
    return torch.tensor(np.stack([Jx, Jy, Jz]))

def floss(Q, As):
    r = Q.shape[-1]
    M = torch.einsum('sia,kij,sjb->skab', Q.conj(), As, Q)
    tr = torch.diagonal(M, dim1=-2, dim2=-1).sum(-1).real / r
    T = M - tr[..., None, None] * torch.eye(r)
    return (T.abs() ** 2).sum((-1, -2)).sum(-1)

def minimize(As, r, starts, g, iters=500):
    n = As.shape[-1]
    Z = torch.randn(starts, n, r, dtype=torch.complex128, generator=g).requires_grad_(True)
    opt = torch.optim.LBFGS([Z], lr=1, max_iter=iters, line_search_fn='strong_wolfe',
                            tolerance_grad=1e-15, tolerance_change=1e-18, history_size=50)
    def closure():
        opt.zero_grad(); Q, _ = torch.linalg.qr(Z); L = floss(Q, As).sum(); L.backward(); return L
    for _ in range(4): opt.step(closure)
    with torch.no_grad():
        Q, _ = torch.linalg.qr(Z); return floss(Q, As).numpy(), Q

def instance(fam, n, m, g):
    if fam == 'rand': return torch.stack([herm(n, g) for _ in range(m)])
    if fam == 'spin': return spin(n)
    D = torch.stack([torch.diag(torch.randn(n, generator=g)).to(torch.complex128) for _ in range(m)])
    if fam == 'diag': return D
    eps = float(fam[len('diagpert'):])
    return D + eps * torch.stack([herm(n, g) for _ in range(m)])

if __name__ == '__main__':
    n, r, m, trials = map(int, sys.argv[1:5]); fam = sys.argv[5]
    starts = int(sys.argv[6]) if len(sys.argv) > 6 else 40
    g = torch.Generator().manual_seed(7)
    for t in range(trials):
        As = instance(fam, n, m, g)
        vals, _ = minimize(As, r, starts, g)
        scale = sum(float((A.abs() ** 2).sum()) for A in As)
        rel = vals / scale
        print(f'n={n} r={r} m={m} {fam} #{t}: best={rel.min():.2e}  '
              f'starts>1e-6: {(rel > 1e-6).sum()}/{starts}  median={np.median(rel):.2e}', flush=True)
