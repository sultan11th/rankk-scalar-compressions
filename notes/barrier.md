# A spurious local minimum at n = 9 (rank three, D = 4)

Date: 2026-12-13. Status: exact-arithmetic certificate (Python fractions), cross-checked by finite
differences and by a global search. Scripts and data are in `numerics/n9/`.

## Statement

There are Hermitian matrices H_1, H_2, H_3 ∈ M_9 with Gaussian-rational entries (listed in
`n9/barrier_instance.txt`) such that X = [e_1, e_2, e_3] is a critical point of

  F(X) = Σ_j ‖tl(X*H_jX)‖²

on the Grassmannian Gr(3, C^9) with F(X) = 383011667/25165824 ≈ 15.22 > 0 and a positive definite
Hessian. So X is a strict local minimizer of F with F(X) > 0. At X the traceless parts T_j have no
common kernel (the case c = 0 of our proof).

The same three matrices do have rank-three scalar compressions elsewhere: Riemannian descent from
random starts reaches F ≈ 1e-20 in 8 of 8 starts (`check_instance.py`) and in 39 of 40 starts for the
unrounded version (`globalsearch.py`). So the example does not contradict Weaver's conjecture. It is a
statement about proof methods.

## Consequence

Zhang's theorem (n ≥ Dk − 1) and our rank-three theorem (n ≥ 3D − 2) are proved the same way. At a
global minimizer of F the first- and second-order necessary conditions are shown to force F = 0. The
example shows that at (n, D, k) = (9, 4, 3) these conditions do not force F = 0. A proof of
T↓(9,2) = 5 therefore needs global information about F or about the system (for example topology, as in
Soga's rank-two proof), not only the behaviour of F near a minimizer. For m = 3 our threshold
n ≥ 3m + 1 = 10 is exactly where the second-order method starts to work.

## Second variation used

Complete X to a unitary [X, Y] and write H_j = [[G_j, C_j*], [C_j, Γ_j]] with G_j = μ_jI + T_j,
C_j = Y*H_jX ∈ C^{6×3} and Γ_j = Y*H_jY. A horizontal direction is Z = YW with W ∈ C^{6×3}. Along the
geodesic with X'(0) = YW we have X''(0) = −XW*W, so

  G_j' = W*C_j + C_j*W =: L_j,   G_j'' = 2W*Γ_jW − W*W G_j − G_j W*W.

Since F = Σ_j [tr(G_j²) − (tr G_j)²/3] and G_j commutes with T_j,

  F'' = 2 Σ_j ‖tl(L_j)‖² + 2 Σ_j tr(T_j G_j'') = 2 h(W),
  h(W) = Σ_j ‖tl(C_j*W + W*C_j)‖² + 2 Σ_j tr(T_j W*Γ_jW) − 2 tr(S W*W),   S = Σ_j G_jT_j.

This is Zhang's formula (v2, eq. "full-hessian"). The gradient is 4Y Σ_j C_jT_j, so X is critical
exactly when Σ_j C_jT_j = 0. At a critical point the Hessian on Gr(3, C^9) is the quadratic form 2h on
the 36-dimensional real space of W.

## Why such examples exist

Let A ∈ C^{9×3} be the column of blocks T_1, T_2, T_3 and C = [C_1, C_2, C_3] ∈ C^{6×9}. In the case c = 0, A has rank 3,
and stationarity says CA = 0, so rank C ≤ 6 = n − 3.

* If rank C < 6, there is a unit u with C_j*u = 0 for every j, and Zhang's rotation (our Lemma 1) gives
  negative curvature. This is the n ≥ 3m + 1 argument.
* If rank C = 6, no such u exists. Take C = s N* where the columns of N span range(A)^⊥, and let s be
  large. Directions with tl(C_j*W + W*C_j) ≠ 0 then have large positive curvature. On the real
  subspace K where all these traceless parts vanish (dimension 13 here), the middle term of h can be
  tuned freely through the Γ_j.

A negative direction is forced for every choice of Γ exactly when some nonzero positive semidefinite
family of directions W_i ∈ K satisfies Σ_i W_i T_j W_i* = 0 for each j. (Then the Γ-terms and the
μ_jT_j part of S cancel in the sum, and what remains is −2 tr(Q Σ_i W_i*W_i) < 0 with Q = Σ_j T_j².)
This is a small semidefinite feasibility problem. For random T the linear map has a 6-dimensional
kernel inside the 91-dimensional space Sym(K) (`reduced.py`). For some T the kernel contains a positive
definite element (seeds 2 and 3, barely), and for others it contains no nonzero positive semidefinite
element (seed 1 clearly, seed 4 marginally, `reduced2.py`). For seed 1 the dual problem supplies Γ_j that
make h positive definite on K. With s = 100 the Hessian is then positive definite everywhere
(`strictmin.py`: best λ_min(h) = +43.9).

## Certificate (`n9/exact_barrier.py`)

1. T_j: the seed-1 matrices rounded to multiples of 2^-12, made exactly traceless and Hermitian.
2. N: a rounded orthonormal basis of range(A)^⊥, projected exactly onto range(A)^⊥ with the exact
   inverse of A*A. Then C = 100 N*, so CA = 0 holds exactly (stationarity).
3. Γ_j: the optimized matrices rounded to multiples of 2^-12 and made exactly Hermitian. μ_j = 0.
4. det(A*A) ≠ 0 exactly, so the T_j have no common kernel.
5. The 36 × 36 real matrix of h is computed in exact rational arithmetic and factored as LDLᵀ. All 36
   pivots are positive (the smallest is about 64.9). So the Hessian is positive definite.

Output:

```
scale s = 100 ; stationarity sum_j C_j T_j = 0 holds exactly
F(X) = 383011667/25165824 ~ 15.219516237576803
det(A^*A) != 0: True
all 36 LDL pivots positive: Hessian positive definite (exact).  min pivot ~ 64.91864505685989
```

Independent check (`n9/check_instance.py`, reads only `barrier_instance.txt`): gradient norm 1e-13,
smallest eigenvalue of the finite-difference Hessian 86.8 (that is 2 λ_min(h)), and global descent
reaches F ≈ 1e-20 from every start.

## Scope

* The exact example is for m = 3. For m = 4 at n = 3m = 12 (the case that would give T↓(12,2) = 6) the
  same SDP is feasible for 29 of 30 random T (`n9/lowrank_cert.py`, `n9/survey_m4.txt`), often through
  a two-element family {W, WN} supported on a 2-plane of C^3 where the compressions of the T_l span a
  spacelike plane. Seed 12 is infeasible (SDP optimum −0.136), so the barrier is expected at m = 4 as
  well. The explicit construction `n9/strictmin_m.py 12 4 100` gives a frame with F = 27.3353 and reduced
  Hessian with smallest eigenvalue +52.22 at scale s = 100 (floating point only, the exact rational check
  done for n = 9 has not been repeated here). So for m = 4, n = 12 the barrier is numerical evidence, not
  a proof.
* It says nothing about whether T↓(9,2) = 5. Numerics (rank3.py, and the global searches here)
  support the conjecture at n = 9.
* The Hessian formula is derived above and matches finite differences to four digits. The positive
  definiteness is exact.
