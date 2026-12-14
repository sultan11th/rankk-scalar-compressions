"""Can X be a strict local minimum with F>0 at n=9, m=3?

Critical data at X=[e1,e2,e3]: T_j (traceless Herm 3x3), mu_j, C_j (6x3) with sum C_j T_j = 0.
The X^perp blocks Gamma_j (Herm 6x6) are free. Hessian (Zhang eq. full-hessian, divided by 2):
  h(W) = sum_j ||tl(C_j^* W + W^* C_j)||^2 + 2 sum_j tr(T_j W^* Gamma_j W) - 2 tr(S W^* W),
with S = sum_j (T_j + mu_j I) T_j.  We maximise lambda_min over Gamma.
max > 0  -> strict local min with F>0 exists (local methods cannot prove n=9).
max < 0  -> a Gamma-independent averaging certificate exists (dual SDP).
"""
import numpy as np, sys
from scipy.optimize import minimize
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
k, q, m = 3, 6, 3

def herm_basis(d):
    B = []
    for a in range(d):
        E = np.zeros((d, d), complex); E[a, a] = 1; B.append(E)
    for a in range(d):
        for b in range(a + 1, d):
            E = np.zeros((d, d), complex); E[a, b] = E[b, a] = 1 / np.sqrt(2); B.append(E)
            E = np.zeros((d, d), complex); E[a, b] = 1j / np.sqrt(2); E[b, a] = -1j / np.sqrt(2); B.append(E)
    return B

def tl(A):
    return A - np.trace(A) / A.shape[0] * np.eye(A.shape[0])

def rand_tl(d):
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); A = (A + A.conj().T) / 2
    return tl(A)

# real basis of W in C^{6x3}
Wb = []
for a in range(q):
    for b in range(k):
        E = np.zeros((q, k), complex); E[a, b] = 1; Wb.append(E); Wb.append(1j * E)
N = len(Wb)

def gram(form):
    M = np.zeros((N, N))
    for i in range(N):
        for j in range(i, N):
            v = 0.25 * (form(Wb[i] + Wb[j]) - form(Wb[i] - Wb[j]))
            M[i, j] = M[j, i] = v
    return M

def setup(T, mu, C):
    S = sum((T[j] + mu[j] * np.eye(k)) @ T[j] for j in range(m))
    def h0(W):
        return sum(np.linalg.norm(tl(C[j].conj().T @ W + W.conj().T @ C[j])) ** 2 for j in range(m)) \
            - 2 * np.trace(S @ W.conj().T @ W).real
    H0 = gram(h0)
    A = []
    for j in range(m):
        for G in herm_basis(q):
            A.append(gram(lambda W, G=G, j=j: 2 * np.trace(T[j] @ W.conj().T @ G @ W).real))
    return H0, np.array(A), S

def best_lmin(H0, A, beta_list=(5, 20, 80, 320)):
    x = np.zeros(len(A))
    for beta in beta_list:
        def f(x):
            H = H0 + np.tensordot(x, A, 1)
            w, V = np.linalg.eigh(H)
            z = -beta * (w - w[0]); e = np.exp(z); p = e / e.sum()
            val = w[0] - np.log(e.sum()) / beta          # soft-min
            g = np.einsum('i,rab,ai,bi->r', p, A, V, V)
            return -val, -g
        res = minimize(f, x, jac=True, method='L-BFGS-B', options={'maxiter': 3000})
        x = res.x
    H = H0 + np.tensordot(x, A, 1)
    return np.linalg.eigvalsh(H)[0], x

def config_c0(scale):
    T = [rand_tl(k) for _ in range(m)]
    mu = rng.normal(size=m)
    Bst = np.vstack(T)                      # 9x3, C @ Bst = 0
    U, s, Vh = np.linalg.svd(Bst)
    Nperp = U[:, 3:]                        # 9x6, orthogonal to range(Bst)
    Z = rng.normal(size=(q, 6)) + 1j * rng.normal(size=(q, 6))
    Cbig = scale * Z @ Nperp.conj().T       # 6x9
    C = [Cbig[:, 3 * j:3 * j + 3] for j in range(m)]
    return T, mu, C

if __name__ == '__main__':
    for scale in [0.1, 0.3, 1.0, 3.0, 10.0]:
        for trial in range(3):
            T, mu, C = config_c0(scale)
            F = sum(np.linalg.norm(t) ** 2 for t in T)
            assert np.linalg.norm(sum(C[j] @ T[j] for j in range(m))) < 1e-9
            H0, A, S = setup(T, mu, C)
            lm, x = best_lmin(H0, A)
            print(f'scale {scale:5.1f} trial {trial}  F={F:6.2f}  max lambda_min = {lm:+.4f}', flush=True)
