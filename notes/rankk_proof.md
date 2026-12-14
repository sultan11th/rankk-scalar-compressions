# Rank-k scalar compressions below Zhang's bound, and new values of T↓

Draft, 2026-12-14. Status: every theorem and corollary in this note is formally verified in Lean 4
(library `lean/RankK/`, see the two sections on Lean below). They were also checked
numerically (`rankk/lift_k.py`, `rankk/dep_test.py`).

Summary of the bounds. An operator system of dimension D in M_n has a quantum k-anticlique when
 * n ≥ kD − 2, for D ≥ 4 and k ≥ 2 (first theorem below),
 * n ≥ kD − δ, for D ≥ δ² + 1 and k > δ (Theorem B),
 * n ≥ kD − k, for D ≥ k² + 1 (Theorem C).
So for D ≥ 4 and k ≥ 2 Zhang's kD − 1 improves to kD − max(2, min(k, ⌊√(D − 1)⌋)). Exact values that
follow:
T↓(kD − 2, k − 1) = D + 1 for 4 ≤ D ≤ k + 1, and T↓(kD − δ, k − 1) = D + 1 for
δ² + 1 ≤ D ≤ k + δ − 1.

## Statement

**Theorem.** Let k ≥ 3, m ≥ 3 and n ≥ k(m + 1) − 2. For any Hermitian H_1, …, H_m ∈ M_n there is a
rank-k orthogonal projection P and real λ_j with P H_j P = λ_j P for all j.

Equivalently, every operator system of dimension D ≥ 4 in M_n has a quantum k-anticlique once
n ≥ Dk − 2. Zhang's theorem needs n ≥ Dk − 1. (For D = 3 the bound 3k − 2 was already known, as Zhang
notes.)

**Corollary.** For k ≥ 3 and 4 ≤ D ≤ k + 1,  T↓(Dk − 2, k − 1) = D + 1.

Examples: T↓(10,2) = 5 (k = 3), T↓(14,3) = 5 and T↓(18,3) = 6 (k = 4), T↓(18,4) = 5, T↓(23,4) = 6 and
T↓(28,4) = 7 (k = 5).

Proof of the corollary. Put n = Dk − 2. Upper bound: split C^n into ⌈n/(k−1)⌉ coordinate blocks of size
at most k − 1 and take the span of the block projections p_b. If P has rank k and P p_b P = λ_b P, then
Σ λ_b = 1, so some λ_b > 0, and then k = rank P = rank(P p_b P) ≤ k − 1, a contradiction. So
T↓(n, k−1) ≤ ⌈n/(k−1)⌉, and ⌈(Dk − 2)/(k − 1)⌉ = D + ⌈(D − 2)/(k − 1)⌉ = D + 1 because
0 < D − 2 ≤ k − 1. Lower bound: a system of dimension at most D is spanned by I and at most D − 1
Hermitian matrices, and the theorem with m = D − 1 ≥ 3 gives a k-anticlique. ∎

## Proof of the theorem

Setup as in `rank3_proof.md` with frames X ∈ C^{n×k}: G_j = X*H_jX, μ_j = tr(G_j)/k, T_j = G_j − μ_j I,
F = Σ_j ‖T_j‖². Let X be a global minimizer and suppose F(X) > 0.

Stationarity gives MB = 0 with M = [X, H_1X, …, H_mX] ∈ C^{n×k(m+1)} and B the column of blocks −S, T_1, …, T_m. Let
c = dim ∩_j ker T_j. A nonzero traceless Hermitian matrix has rank at least two, so 0 ≤ c ≤ k − 2, and

  rank M ≤ k(m + 1) − (k − c) = km + c.

**Case c ≤ k − 3.** Then rank M ≤ km + k − 3 < n. A unit y orthogonal to the range of M has X*y = 0 and
X*H_jy = 0, and Zhang's rotation lemma (valid for every k, the sum over the k columns is −4F)
contradicts minimality.

**Case c = k − 2.** Rotate X so that the common kernel is spanned by the last c basis vectors. Then
X = [Q, x] with Q ∈ C^{n×2}, x ∈ C^{n×c}, and
Q*H_jx = 0, x*H_jx = μ_j I_c, T_j = K_j ⊕ 0_c with K_j = Q*H_jQ − μ_j I traceless 2×2, K_j² = c_j I,
F = Σ_j 2c_j.

Directions: w ∈ C^{n×2}, z_0, …, z_3 ∈ C^{n×c}, Z_a = [w u_a, z_a] with u_a the quaternion units.
Real-linear conditions:

1. Liu's conditions on w (4(m + 2) real equations). They give Q*w = 0 and
   (wu_a)*H_jQ + Q*H_j(wu_a) = λ_{a,j} I_2.
2. Q*z_a + (wu_a)*x = 0 (16c).
3. x*z_a = 0 (8c²).
4. Q*H_jz_a + (wu_a)*H_jx = 0 (16mc).
5. x*H_jz_a = (λ_{a,j}/2) I_c (8mc²).

Unknowns: 4n(1 + 2c). Equations: 4m + 8 + 16c + 8c² + 16mc + 8mc². At n = km + k − 2 = (c + 2)m + c,

  unknowns − equations = (4c + 4)m − 12c − 8,

which is positive for m ≥ 3 (it equals 4 at m = 3). Larger n only adds unknowns. So a nonzero solution
exists. The rest is word for word the rank-three argument:

* w ≠ 0, since otherwise every column of every z_a is a vector y as in the rotation lemma, so z = 0.
* Z_a is admissible (X*Z_a + Z_a*X = 0) and M1_j(Z_a) = λ_{a,j} I_k, so N(M1_j) = 0.
* Only the 2×2 block of M2_j − Z*Z M0_j meets K_j ⊕ 0, and x*H_jQ = 0 removes the z-terms, so
  e2(Z_a) = Σ_j 2 Re tr(K_j W*(H_j − μ_j)W) − F‖w‖² with W = wu_a.
* Σ_a u_a K_j u_a* = 2 tr(K_j) I = 0, hence Σ_a e2(Z_a) = −4F‖w‖² < 0, a contradiction. ∎

## Numerical check (`rankk/lift_k.py k m seed`)

For (k, m) = (3,3), (4,3), (4,4), (5,3), (6,3) at n = k(m+1) − 2: the equation count matches the
formula, the constraint matrix has full row rank, the kernel dimension is (4c+4)m − 12c − 8, every
M1_j is scalar, and the finite-difference value of Σ_a e2(Z_a) agrees with −4F‖w‖² to 5 digits
(for example k = 4, m = 3, n = 14: −13.60840 against −13.60845).

## Lean 4 verification (general k)

Library `lean/RankK/` (Lean v4.36.0, Mathlib v4.36.0). It is self-contained and depends only on Mathlib
(rewritten on 2026-12-14 so that it no longer imports B. Liu's `Anticlique` library, whose design it
follows for the rank-two ideas).

* `Loss.lean`: the loss, `exists_minimizer`, and `second_order` (first variation zero and second
  variation nonnegative at a global minimizer).
* `Minimizer.lean`: `no_common_orth` (Zhang's rotation lemma), `stationary`, `exists_common_kernel`.
* `Quat.lean`: quaternion units, the real inner product, `avg_term_zero`, `herm_part_scalar`,
  `orth_of_rip`.
* `OpSys.lean`: operator systems, rank-k projections, `exists_herm_family`.

* `Kernel.lean`: `dim_bound` (at a minimizer with positive loss, n ≤ mk + dim W for the common kernel W
  of the traceless compressions), `no_common_orth_mat`, and `exists_unitary_cols`.
* `Core.lean`: the quaternion lift with any number c of extra columns (`exists_liftG`, `e2_blocksG`,
  `core_contraG`).
* `Main.lean`: `exists_scalar_rank_k_compression`: for k ≥ 2, m ≥ 3 and k(m + 1) ≤ n + 2, any m
  Hermitian n×n matrices have an isometry X ∈ C^{n×k} with every X*H_jX scalar.
* `Turan.lean`: `anticlique_of_compressions`, `exists_anticliqueK`, the block-diagonal systems
  `blockSys`, and
  `lowerTuranK_eq : lowerTuranK k (D * k - 2) = D + 1` for 3 ≤ k and 4 ≤ D ≤ k + 1, where
  `lowerTuranK k n` is the least dimension of an operator system in M_n with no quantum k-anticlique
  (Weaver's T↓(n, k − 1)). Instances: `lowerTuran_14_3`, `lowerTuran_18_3`, `lowerTuran_10_2`.

`#print axioms` on `dim_bound`, `exists_scalar_rank_k_compression`, `exists_anticliqueK`,
`lowerTuranK_eq`, `lowerTuran_14_3` and `lowerTuran_18_3` reports only propext, Classical.choice and
Quot.sound (`checks/RankKAxioms.lean`). The library has no `sorry`.

## Stronger bounds for larger D (added 2026-12-14, second and third pass)

**Theorem B.** Let 0 ≤ δ < k, m ≥ δ² and n ≥ k(m + 1) − δ. Then any Hermitian H_1, …, H_m ∈ M_n have a
rank-k scalar compression. In terms of D = m + 1: n ≥ kD − δ suffices when D ≥ δ² + 1 and k > δ.

The case δ = k − 1 reads: m ≥ (k − 1)² and n ≥ km + 1. The case δ = 2 is the first theorem of this note
for m ≥ 4 (the quaternion argument there also covers m = 3). The case δ = 3 gives n ≥ kD − 3 for D ≥ 10
and k ≥ 4.

**Theorem C.** Let k ≥ 1, m ≥ k² and n ≥ km. Then the same conclusion holds. In terms of D:
n ≥ kD − k suffices when D ≥ k² + 1.

**Corollary 2 (more exact values).** Let k ≥ 2, δ < k, D ≥ δ² + 1 and kD − δ ≤ n ≤ (k − 1)(D + 1).
Then T↓(n, k − 1) = D + 1. The range of n is not empty exactly when D ≤ k + δ − 1. The new values are
those with n = kD − δ and δ ≥ 3, for example T↓(77,7) = 11 (k = 8, D = 10, δ = 3), T↓(87,8) = 11 and
T↓(96,8) = 12 (k = 9), and T↓(234,13) = 18 (k = 14, D = 17, δ = 4).

Proof of Corollary 2. The upper bound T↓(n, k − 1) ≤ ⌈n/(k − 1)⌉ ≤ D + 1 is the block-diagonal example
from the first corollary. For the lower bound, a system of dimension at most D is spanned by I and at
most D − 1 Hermitian matrices (pad with zeros to exactly D − 1 ≥ δ²), and Theorem B gives a
k-anticlique. ∎

For comparison: Zhang has kD − 1 and Weaver's conjecture is (k − 1)D + 1. For k = 2 these statements are
weaker than Liu's theorem.

Notation as before: X a global minimizer with F(X) > 0, c = dim ∩ ker T_j, p = k − c ≥ 2, and in the
normal form X = [Q, x] with T_j = K_j ⊕ 0_c, Q*H_jx = 0, x*H_jx = μ_j I_c. Stationarity reads
Σ_j H_jQK_j = QS_Q with S_Q = Σ_j (μ_jK_j + K_j²). Let 𝒩 = ker M ⊆ (C^k)^{m+1}. It contains the
p-dimensional space ℬ = {(−S_Qe ⊕ 0, K_1e ⊕ 0, …, K_me ⊕ 0)}. Put κ = dim 𝒩 − p, so
rank M = km + c − κ. If rank M < n the rotation lemma applies, so we may assume rank M ≥ n.

**Lemma B (c ≥ 1).** Let d be the dimension of the real span of K_1, …, K_m (so d ≤ min(m, p² − 1)).
If n > pm + c + cd + cpκ, then X is not a local minimizer.

Proof. Look for y ≠ 0 with
 (B1) X*y = 0 and Q*H_jy = 0 for all j,
 (B2) Σ_j (x_i*H_jy) v_j^Q = 0 for every v ∈ 𝒩 and every column x_i of x, where v_j^Q ∈ C^p is the
      Q-part of the j-th slot of v.
(B1) says y ⊥ range[X, H_1Q, …, H_mQ]. This matrix has k + pm columns and its kernel contains ℬ, so (B1)
is at most pm + c linear conditions. For v ∈ ℬ, (B2) says Σ_j (x_i*H_jy) K_j = 0, which is d conditions
for each i (expand the K_j in a basis of their real span, Hermitian matrices that are independent over
R are independent over C). A complement of ℬ in 𝒩 has dimension κ and gives p conditions per vector
and per i. In total at most pm + c + cd + cpκ complex-linear conditions on y ∈ C^n, so y ≠ 0 exists.

Fix f ∈ C^p. We claim there is z ∈ C^{n×c} with
 Q*z = 0,  x*z + z*x = 0,  Q*H_jz = −f (y*H_jx),  x*H_jz + z*H_jx = 0  (all j).
This is a real-linear system 𝓛z = r. A tuple (U_0, Λ_0, U_j, Λ_j) (U's in C^{p×c}, Λ's Hermitian) is
orthogonal to the image of 𝓛 exactly when QU_0 + 2xΛ_0 + Σ_j (H_jQU_j + 2H_jxΛ_j) = 0, that is when
each column i gives a vector v^{(i)} ∈ 𝒩 with Q-parts U_je_i. Its pairing with r is
−Σ_i Re[(Σ_j (x_i*H_jy) v^{(i)Q}_j)* f], which vanishes by (B2). So r lies in the image and z exists.

Take an orthonormal basis f_1, …, f_p of C^p, the corresponding z_a, and Z_a = [y f_a*, z_a]. Then
X*Z_a + Z_a*X = 0 and M1_j(Z_a) = 0 for all j (block by block from the equations above and (B1)). In e2
only the p×p block of M2_j − Z*Z M0_j meets K_j ⊕ 0, and x*H_jQ = 0, so
 e2(Z_a) = 2 Σ_j [ (y*H_jy − μ_j|y|²) f_a*K_jf_a − |y|² f_a*K_j²f_a ].
Summing over a and using tr K_j = 0 gives Σ_a e2(Z_a) = −2|y|²F < 0. ∎

**Lemma A (linearly dependent T_j).** Suppose T_1, …, T_m are linearly dependent over R (automatic when
m ≥ k²), c = 0 and n ≥ km. Then X is not a local minimizer.

Proof. F is invariant under real orthogonal changes of basis H_i' = Σ_j O_ij H_j, so we may assume
T_m = 0. Stationarity becomes Σ_{j<m} H_jXT_j = XS, so M' = [X, H_1X, …, H_{m−1}X] has rank at most
k(m − 1) (here c = 0 is used) and 𝒴 = (range M')^⊥ has dimension at least n − k(m − 1) ≥ k. Let
Φ: 𝒴 → C^k, Φy = X*H_my. If Φ has a kernel vector y, then y ⊥ range M and the rotation lemma applies.
Otherwise Φ is a bijection (so dim 𝒴 = k). Let Ψ ∈ C^{n×k} have columns in 𝒴 with X*H_mΨ = I. For a
Hermitian A put Y_A = iΨA. Then X*Y_A = 0, M1_j = 0 for j < m, and M1_m = (iA)* + iA = 0. With T_m = 0,
 e2(Y_A) = 2 Σ_{j<m} [ tr(Ψ*H_jΨ · A T_j A) − tr(Ψ*Ψ · A G_jT_j A) ].
For an orthonormal basis A_1, …, A_{k²} of the Hermitian matrices, Σ_i A_iBA_i = tr(B) I. Hence
Σ_i e2(Y_{A_i}) = −2 Σ_j ‖T_j‖² ‖Ψ‖² = −2F‖Ψ‖² < 0. ∎

**Proof of Theorem B.** We may assume rank M = n (otherwise the rotation lemma applies). Put
δ' = k(m + 1) − n ≤ δ, so dim 𝒩 = δ' and κ = δ' − p. The rank bound n ≤ km + c gives c ≥ k − δ' ≥ 1 and
p = k − c ≤ δ. With d ≤ p² − 1 the count of Lemma B is at most
pm + c + c(p² − 1) + cp(δ' − p) = pm + cpδ' ≤ pm + cδ² ≤ pm + cm = km < n. ∎

**Proof of Theorem C.** If c = 0, use Lemma A. If c ≥ 1 and rank M ≥ n = km then κ ≤ c, and the count of
Lemma B is at most pm + cp(p + c) = pm + cpk < pm + cm = km, because pk ≤ k(k − 1) < m. Larger n only
helps. ∎

Numerical check (`rankk/dep_test.py`): mechanism A for (k, m, n) = (3,3,9), (3,5,15), (4,3,12), (2,4,8)
with T_m = 0, and mechanism B for (k, c, m, n) = (3,1,4,13), (3,1,5,16), (4,1,9,37), (4,2,9,37),
(4,2,6,25). In every case M1_j = 0 to 1e-8 and the finite-difference sum of e2 matches the formula to
4 or 5 digits.

## Lean 4 verification of Theorems B and C

Same library, files added on 2026-12-14.

* `Blocks.lean`: the block identities for frames [Q, x] with any number of columns in each block.
* `LemmaB.lean`: `lemmaB`. The Lean statement takes a minimizer in normal form whose last columns span
  the full common kernel, and the count m·p + p·c·k(m + 1) < n + p·c·n (that is pm + pcδ' < n). The
  conditions (B2) are phrased with the quotient by the range of L y = (X*y, X*H_jy), and the two
  savings in the count are the stationarity relations (rank of [X, H_jQ] at most pm + c) and tr K_j = 0.
* `LemmaA.lean`: `lemmaA`, with the Hermitian family E_pq + E_qp, i(E_pq − E_qp) in place of an
  orthonormal basis, and `exists_real_dep` (k² traceless Hermitian k×k matrices are dependent over R).
* `Large.lean`: `exists_scalar_compression_gap` (Theorem B), `exists_scalar_compression_B` (the case
  δ = k − 1) and `exists_scalar_compression_C` (Theorem C).
* `Turan.lean`: `exists_anticliqueK_gap`, `exists_anticliqueK_C`, `lowerTuranK_eq_gap` (Corollary 2),
  `lowerTuranK_eq_range` (T↓(n, k − 1) = D + 1 for kD − 2 ≤ n ≤ (k − 1)(D + 1), D ≥ 4), and the
  instances `lowerTuran_77_7`, `lowerTuran_96_8`.

The whole library (12 files, 3481 lines) builds from a clean state with no errors and no `sorry`. `#print axioms` on all of the
statements above reports only propext, Classical.choice and Quot.sound (`checks/RankKAxioms.lean`).

## What does not work (small D)

For n = kD − 3 and k ≥ 4 the new case is p = 3. Its natural certificate (a vector α ∈ C^m and a state
σ on C³ with (Σ α_jK_j)σ = 0 and tr(σK_l) = 0) exists for m = 3 (convexity of the joint numerical range
of three Hermitian matrices), m = 6, 7 and m ≥ 9, but there is an open set of K_1, …, K_4 with no
certificate of any rank (`rankk/ecert_bad4.py`), and for m = 3 the p = 2 case is exactly borderline
(a square quaternionic system). So nothing came out of this for n = kD − 3 with 4 ≤ D ≤ 9. (For D ≥ 10
Theorem B covers n = kD − 3, in line with the certificates found for m ≥ 9.)

## Limits

The count of Lemma B is tight at p = δ and m = δ² − 1, so the condition D ≥ δ² + 1 is what this method
gives. For small D the cases c ≤ k − 3 are open below kD − 2. For k = 3 the note `barrier.md` shows that
n = Dk − 3 = 9 (D = 4) is out of reach of any second-order argument.
