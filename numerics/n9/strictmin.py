"""Use T from reduced.py seed (same RNG), C = s * Vperp^* (kernel = range A), mu = 0.
Maximise lambda_min of the Hessian over Gamma, then verify with finite differences of the true F."""
import numpy as np, sys
from scipy.optimize import minimize
seed = int(sys.argv[1]); svals = [float(x) for x in sys.argv[2].split(',')]
rng = np.random.default_rng(seed)
k, m, q, n = 3, 3, 6, 9
def rand_tl(d):
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); A = (A + A.conj().T) / 2
    return A - np.trace(A) / d * np.eye(d)
T = [rand_tl(k) for _ in range(m)]
mu = np.zeros(m)
def herm_basis(d):
    B = []
    for a in range(d):
        E = np.zeros((d, d), complex); E[a, a] = 1; B.append(E)
    for a in range(d):
        for b in range(a + 1, d):
            E = np.zeros((d, d), complex); E[a, b] = E[b, a] = 1 / np.sqrt(2); B.append(E)
            E = np.zeros((d, d), complex); E[a, b] = 1j / np.sqrt(2); E[b, a] = -1j / np.sqrt(2); B.append(E)
    return B
tl = lambda A: A - np.trace(A) / A.shape[0] * np.eye(A.shape[0])
Wb = []
for a in range(q):
    for b in range(k):
        E = np.zeros((q, k), complex); E[a, b] = 1; Wb.append(E); Wb.append(1j * E)
N = len(Wb)
def gram(form):
    M = np.zeros((N, N))
    for i in range(N):
        for j in range(i, N):
            M[i, j] = M[j, i] = 0.25 * (form(Wb[i] + Wb[j]) - form(Wb[i] - Wb[j]))
    return M
Ast = np.vstack(T); U, s_, Vh = np.linalg.svd(Ast); Vperp = U[:, 3:]
S = sum((T[j] + mu[j] * np.eye(k)) @ T[j] for j in range(m))
HB6 = herm_basis(q)
Agam = np.array([gram(lambda W, G=G, j=j: 2 * np.trace(T[j] @ W.conj().T @ G @ W).real) for j in range(m) for G in HB6])
Hs = gram(lambda W: -2 * np.trace(S @ W.conj().T @ W).real)
F0 = sum(np.linalg.norm(t) ** 2 for t in T)
print('seed', seed, 'F =', round(F0, 4), ' eig(Q) =', np.round(np.linalg.eigvalsh(sum(t @ t for t in T)), 3))
x = np.zeros(len(Agam))
for sc in svals:
    Cbig = sc * Vperp.conj().T
    C = [Cbig[:, 3 * j:3 * j + 3] for j in range(m)]
    Hc = gram(lambda W: sum(np.linalg.norm(tl(C[j].conj().T @ W + W.conj().T @ C[j])) ** 2 for j in range(m)))
    H0 = Hc + Hs
    for beta in (3, 30, 300, 3000):
        def f(x):
            H = H0 + np.tensordot(x, Agam, 1)
            w, V = np.linalg.eigh(H)
            e = np.exp(-beta * (w - w[0])); p = e / e.sum()
            val = w[0] - np.log(e.sum()) / beta
            g = np.einsum('i,rab,ai,bi->r', p, Agam, V, V)
            return -val, -g
        x = minimize(f, x, jac=True, method='L-BFGS-B', options={'maxiter': 5000}).x
    H = H0 + np.tensordot(x, Agam, 1)
    lm = np.linalg.eigvalsh(H)[0]
    print(f'  s={sc:7.1f}  max lambda_min(h) = {lm:+.5f}   |Gamma| = {np.linalg.norm(x):.2f}', flush=True)
    np.savez(f'strict_seed{seed}_s{sc:g}.npz', x=x, T=np.array(T), C=np.array(C), mu=mu, lm=lm)
