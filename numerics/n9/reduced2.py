import numpy as np, sys
exec(open('reduced.py').read().split("if Z.shape[1]:")[0])
from scipy.optimize import minimize
# orthonormalize kernel as symmetric matrices
mats = [tomat(z) for z in Z.T]
traces = np.array([np.trace(R) for R in mats])
def lmin_of(x):
    R = sum(xi * Mi for xi, Mi in zip(x, mats)); t = np.trace(R)
    return R / t
def obj(x, beta):
    R = sum(xi * Mi for xi, Mi in zip(x, mats)); t = np.trace(R)
    if t <= 1e-9: return 1e3
    w = np.linalg.eigvalsh(R / t)
    return -(w[0] - np.log(np.exp(-beta * (w - w[0])).sum()) / beta)
best = None
for trial in range(int(sys.argv[3]) if len(sys.argv) > 3 else 30):
    x = rng.normal(size=len(mats)); x *= np.sign(traces @ x + 1e-12)
    for beta in (10, 100, 1000, 10000):
        r = minimize(obj, x, args=(beta,), method='Powell', options={'maxiter': 20000, 'xtol': 1e-12, 'ftol': 1e-14})
        x = r.x
    w = np.linalg.eigvalsh(lmin_of(x))
    if best is None or w[0] > best[0]: best = (w[0], x, w)
print('max lambda_min/trace =', best[0])
print('spectrum:', np.round(best[2], 5))
np.save('kernel_rho_seed%s.npy' % sys.argv[1], lmin_of(best[1]))
