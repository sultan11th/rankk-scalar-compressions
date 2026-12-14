"""For m=4 traceless Hermitian 3x3 T_l, find 2-planes R in C^3 (R = r^perp, r in CP^2) where the
compression map V_T -> Herm(2), T -> R^*TR, has rank <= 2.  Report whether the image is spacelike
(all nonzero elements indefinite)."""
import numpy as np, sys
from scipy.optimize import least_squares
seed = int(sys.argv[1]); rng = np.random.default_rng(seed)
m = 4
def rand_tl(d):
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); A = (A + A.conj().T) / 2
    return A - np.trace(A) / d * np.eye(d)
T = [rand_tl(3) for _ in range(m)]
def frame(p):   # p in R^4 -> unit r in C^3 (chart with r_0 real >0 after normalisation)
    r = np.array([1.0, p[0] + 1j * p[1], p[2] + 1j * p[3]]); return r / np.linalg.norm(r)
def Rof(r):
    u, s, vh = np.linalg.svd(r.reshape(1, 3)); return vh[1:].conj().T
def herm_coords(t):
    return np.array([t[0, 0].real, t[1, 1].real, t[0, 1].real, t[0, 1].imag])
def compmat(r):
    R = Rof(r); return np.array([herm_coords(R.conj().T @ t @ R) for t in T]).T   # 4 x m
def res(p):
    s = np.linalg.svd(compmat(frame(p)), compute_uv=False); return s[2:] / s[0]
sols = []
for t in range(300):
    sol = least_squares(res, rng.normal(size=4) * 2, xtol=1e-14, ftol=1e-14, gtol=1e-14)
    if np.linalg.norm(sol.fun) < 1e-9:
        r = frame(sol.x)
        if not any(abs(abs(np.vdot(r, q)) - 1) < 1e-6 for q in sols): sols.append(r)
print(f'seed {seed}: {len(sols)} distinct 2-planes found')
for r in sols:
    M = compmat(r); u, s, vh = np.linalg.svd(M); P = u[:, :2]
    # quadratic form det on span: det(a P0 + b P1) for herm coords (d1,d2,re,im): d1*d2 - re^2 - im^2
    def det2(c):
        h = P @ c; return h[0] * h[1] - h[2] ** 2 - h[3] ** 2
    Gq = np.array([[det2(np.eye(2)[i] + np.eye(2)[j]) - det2(np.eye(2)[i]) - det2(np.eye(2)[j]) if i != j else 2 * det2(np.eye(2)[i]) for j in range(2)] for i in range(2)]) / 2
    ev = np.linalg.eigvalsh(Gq)
    print('   sing vals', np.round(s / s[0], 5), ' det-form eigenvalues on image', np.round(ev, 4), ' spacelike' if ev[1] < 0 else ' NOT spacelike')
