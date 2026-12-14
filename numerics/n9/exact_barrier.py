"""Exact certificate: X=[e1,e2,e3] is a nondegenerate critical point of F with F>0 and positive definite
Hessian (hence a strict local minimum) for explicit Gaussian-rational H_1,H_2,H_3 in M_9.
Hessian/2 at a critical point (Zhang v2, eq. full-hessian; rederived in barrier.md):
  h(W) = sum_j ||tl(C_j^*W+W^*C_j)||^2 + 2 sum_j tr(T_j W^* Gam_j W) - 2 tr(S W^* W),  S = sum_j G_j T_j.
"""
import numpy as np, sys
from fractions import Fraction as Fr
d = np.load(sys.argv[1]); x = d['x']; Tf = d['T']; Cf = d['C']
DEN = 2 ** 12
def fr(v): return Fr(round(v * DEN), DEN)
class CM:  # complex matrix with Fraction entries: re, im object arrays
    def __init__(s, re, im): s.re, s.im = re, im
    @staticmethod
    def from_float(M):
        f = np.vectorize(fr, otypes=[object]); return CM(f(M.real), f(M.imag))
    def __matmul__(s, o): return CM(s.re @ o.re - s.im @ o.im, s.re @ o.im + s.im @ o.re)
    def __add__(s, o): return CM(s.re + o.re, s.im + o.im)
    def __sub__(s, o): return CM(s.re - o.re, s.im - o.im)
    def scale(s, c): return CM(s.re * c, s.im * c)
    @property
    def H(s): return CM(s.re.T.copy(), -s.im.T.copy())
    def tr(s): return (sum(s.re.diagonal()), sum(s.im.diagonal()))
    def fro2(s): return sum((s.re * s.re).ravel()) + sum((s.im * s.im).ravel())
def zeros(a, b): return CM(np.full((a, b), Fr(0), object), np.full((a, b), Fr(0), object))
def eye(a):
    Z = zeros(a, a)
    for i in range(a): Z.re[i, i] = Fr(1)
    return Z
def herm(M):  # exact hermitian part
    return CM((M.re + M.re.T) / 2, (M.im - M.im.T) / 2)
def tl(M):
    k = M.re.shape[0]; t = M.tr(); Z = CM(M.re.copy(), M.im.copy())
    for i in range(k): Z.re[i, i] -= t[0] / k; Z.im[i, i] -= t[1] / k
    return Z
m, k, q = 3, 3, 6
# T_j: exact traceless hermitian
T = [tl(herm(CM.from_float(t))) for t in Tf]
A = CM(np.vstack([t.re for t in T]), np.vstack([t.im for t in T]))   # 9x3
# N: rounded Vperp projected exactly onto range(A)^perp
Ast = np.vstack(Tf); U, s_, Vh = np.linalg.svd(Ast); Vp = U[:, 3:]
N0 = CM.from_float(Vp)
AhA = A.H @ A
import sympy
M = sympy.Matrix(3, 3, lambda i, j: sympy.Rational(AhA.re[i, j].numerator, AhA.re[i, j].denominator)
                 + sympy.I * sympy.Rational(AhA.im[i, j].numerator, AhA.im[i, j].denominator))
Mi = M.inv()
inv = CM(np.array([[Fr(int(sympy.fraction(sympy.re(Mi[i, j]))[0]), int(sympy.fraction(sympy.re(Mi[i, j]))[1])) for j in range(3)] for i in range(3)], object),
         np.array([[Fr(int(sympy.fraction(sympy.im(Mi[i, j]))[0]), int(sympy.fraction(sympy.im(Mi[i, j]))[1])) for j in range(3)] for i in range(3)], object))
assert all(v == 0 for v in ((AhA @ inv) - eye(3)).re.ravel()) and all(v == 0 for v in ((AhA @ inv) - eye(3)).im.ravel())
N = N0 - A @ (inv @ (A.H @ N0))
sc = Fr(int(round(np.linalg.norm(Cf[0]) / np.linalg.norm(Vp.conj().T[:, :3]))))
Cbig = N.H.scale(sc)                                   # 6x9
C = [CM(Cbig.re[:, 3 * j:3 * j + 3], Cbig.im[:, 3 * j:3 * j + 3]) for j in range(m)]
# exact stationarity
st = zeros(q, k)
for j in range(m): st = st + C[j] @ T[j]
assert all(v == 0 for v in st.re.ravel()) and all(v == 0 for v in st.im.ravel()), 'stationarity fails'
print('scale s =', sc, '; stationarity sum_j C_j T_j = 0 holds exactly')
# Gamma_j from saved coefficients, rounded exactly hermitian
def hb(dd):
    B = []
    for a in range(dd):
        E = np.zeros((dd, dd), complex); E[a, a] = 1; B.append(E)
    for a in range(dd):
        for b in range(a + 1, dd):
            E = np.zeros((dd, dd), complex); E[a, b] = E[b, a] = 1 / np.sqrt(2); B.append(E)
            E = np.zeros((dd, dd), complex); E[a, b] = 1j / np.sqrt(2); E[b, a] = -1j / np.sqrt(2); B.append(E)
    return B
HB = hb(q)
Gam = [herm(CM.from_float(sum(x[36 * j + r] * HB[r] for r in range(36)))) for j in range(m)]
mu = [Fr(0)] * m
S = zeros(k, k)
for j in range(m): S = S + T[j] @ T[j]           # G_j = T_j since mu_j = 0
F = sum(t.fro2() for t in T)
print('F(X) =', F, '~', float(F))
# c = 0: rank A = 3 exactly (det A^*A != 0)
print('det(A^*A) != 0:', M.det() != 0)
# exact Hessian matrix
Wb = []
for a in range(q):
    for b in range(k):
        E = zeros(q, k); E.re[a, b] = Fr(1); Wb.append(E)
        E = zeros(q, k); E.im[a, b] = Fr(1); Wb.append(E)
def h(W):
    v = Fr(0)
    for j in range(m):
        L = C[j].H @ W + W.H @ C[j]
        v += tl(L).fro2()
        v += 2 * (T[j] @ W.H @ Gam[j] @ W).tr()[0]
    v -= 2 * (S @ W.H @ W).tr()[0]
    return v
n_ = len(Wb)
Hm = [[None] * n_ for _ in range(n_)]
for i in range(n_):
    for j in range(i, n_):
        Hm[i][j] = Hm[j][i] = (h(Wb[i] + Wb[j]) - h(Wb[i] - Wb[j])) / 4
# exact LDL^T
Mx = [row[:] for row in Hm]
piv = []
for i in range(n_):
    p = Mx[i][i]; piv.append(p)
    assert p > 0, f'pivot {i} not positive: {p}'
    for r in range(i + 1, n_):
        f = Mx[r][i] / p
        if f:
            for c in range(i, n_):
                Mx[r][c] -= f * Mx[i][c]
print('all', n_, 'LDL pivots positive: Hessian positive definite (exact).  min pivot ~', float(min(piv)))
# write instance
with open('barrier_instance.txt', 'w') as fh:
    fh.write('# H_j = [[T_j, C_j^*],[C_j, Gamma_j]] in M_9, X = [e1,e2,e3]; entries are exact rationals (re, im)\n')
    for j in range(m):
        Hj_re = np.full((9, 9), Fr(0), object); Hj_im = np.full((9, 9), Fr(0), object)
        Hj_re[:3, :3] = T[j].re; Hj_im[:3, :3] = T[j].im
        Hj_re[3:, :3] = C[j].re; Hj_im[3:, :3] = C[j].im
        Hj_re[:3, 3:] = C[j].re.T; Hj_im[:3, 3:] = -C[j].im.T
        Hj_re[3:, 3:] = Gam[j].re; Hj_im[3:, 3:] = Gam[j].im
        fh.write(f'H_{j+1}\n')
        for r in range(9):
            fh.write('  '.join(f'{Hj_re[r, c]}{"+" if Hj_im[r, c] >= 0 else "-"}{abs(Hj_im[r, c])}i' for c in range(9)) + '\n')
print('instance written to barrier_instance.txt')
