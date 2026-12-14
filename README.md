# Rank-k scalar compressions below the kD − 1 threshold

Sultan Abylkairov (Astana IT University)

This repository contains the paper, the Lean 4 formalization and the numerical material for a
partial result on Weaver's lower quantum Turán conjecture (Physics Commons problem PC-862).

## Result

Let H_1, …, H_m be Hermitian n×n matrices and D = m + 1. A rank-k scalar compression is an isometry
X ∈ C^{n×k} with every X*H_jX a multiple of the identity. Weaver's conjecture says that one exists
when n ≥ (k − 1)D + 1. The best earlier bound for general k was n ≥ kD − 1 (Y. Zhang, 2026), and
the conjecture was known for k = 2 (B. Liu, 2026, and independently Physics Commons PC-273 issue 29).

**Theorem.** A rank-k scalar compression exists in each of the following cases.

* (a) k ≥ 2, D ≥ 4 and n ≥ kD − 2.
* (b) 0 ≤ δ < k, D ≥ δ² + 1 and n ≥ kD − δ.
* (c) D ≥ k² + 1 and n ≥ kD − k.

So for D ≥ 4 the bound kD − 1 improves to kD − max(2, min(k, ⌊√(D − 1)⌋)).

**Exact values.** In Weaver's notation, T↓(n, r) = D + 1 = ⌈n/r⌉ whenever
(r + 1)D − δ ≤ n ≤ r(D + 1), with either δ = 2 and D ≥ 4, or 0 ≤ δ ≤ r and D ≥ δ² + 1. Examples:
T↓(10,2) = 5, T↓(14,3) = 5, T↓(18,3) = 6, T↓(77,7) = 11, T↓(96,8) = 12.

**A limit of the method.** There are explicit Gaussian-rational H_1, H_2, H_3 ∈ M_9 for which a
3-frame is a strict local minimizer of the loss with positive value (exact certificate). So first-
and second-order conditions at a minimizer cannot settle the first open case T↓(9,2).

What is not proved: the conjecture itself for k ≥ 3. The first open case is n = 9, D = 4, k = 3.

## Layout

* `paper/` the paper (LaTeX source and PDF).
* `lean/` the Lean 4 library `RankK` (12 files, about 3500 lines). It depends only on Mathlib.
* `notes/rankk_proof.md` the working proof note, and `notes/barrier.md` the n = 9 example.
* `numerics/` scripts for the numerical checks and for the exact certificate.
* `log.md` the work log.
* `trace/` the redacted AI trajectory.

## Reproduce

Lean (toolchain v4.36.0, Mathlib v4.36.0, both pinned in `lean/`):

```
cd lean
lake exe cache get
lake build RankK
lake env lean checks/RankKAxioms.lean
```

The last command prints the axioms of 21 statements. Each line should list only `propext`,
`Classical.choice` and `Quot.sound`. The library has no `sorry`.

Main statements: `RankK.exists_scalar_rank_k_compression` (a), `RankK.exists_scalar_compression_gap`
(b), `RankK.exists_scalar_compression_C` (c), `RankK.exists_anticliqueK`, `RankK.exists_anticliqueK_gap`,
`RankK.exists_anticliqueK_C` (operator systems), `RankK.lowerTuranK_eq_range` and
`RankK.lowerTuranK_eq_gap` (exact values). Here `lowerTuranK k n` is T↓(n, k − 1).

Exact certificate for the n = 9 example (Python 3 with numpy, about 10 seconds):

```
cd numerics/n9
python3 exact_barrier.py strict_seed1_s100.npz
python3 check_instance.py
```

The first command checks stationarity and the 36 positive pivots in exact rational arithmetic and
writes `barrier_instance.txt`. The second is an independent floating-point check that reads only
that file.

## Credits and sources

The method (minimize the total traceless loss over frames and use the second-order condition at a
minimizer) is due to Y. Zhang, including the rotation lemma. The quaternion averaging on a 2×2
block is due to B. Liu. The Lean library here does not import Liu's formalization, but its design
follows it for the rank-two ideas.

* N. Weaver, The "quantum" Turán problem for operator systems, arXiv:1802.07394.
* N. Weaver, A "quantum" Ramsey theorem for operator systems, arXiv:1601.01259.
* A. L. Allen and A. Kornell, The quantum Ramsey numbers QR(2,k), arXiv:2507.04128.
* C.-K. Li, Y.-T. Poon and N.-S. Sze, Condition for the higher rank numerical range to be
  non-empty, arXiv:0706.1540.
* C.-K. Li and Y.-T. Poon, Generalized numerical ranges and quantum error correction,
  arXiv:0812.4772.
* Y. Zhang, Scalar compressions and asymptotically optimal tough error models, version 2.0 (2026),
  https://yuxuanzhang1995.github.io/agentic-research/tough-error-models/
* B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit,
  arXiv:2612.14414, and https://github.com/boweiliu0428/quantum-anticliques-lean
* Physics Commons PC-273, issue 29, https://github.com/OpenRSI-Foundation/physics-commons/issues/29

## AI use

The proofs, the Lean formalization, the numerical experiments and the first draft of the paper were
developed with Claude Code (Anthropic, models Claude Opus 5.5 and Claude Fable 5.2) under the author's direction. The
correctness of the theorems rests on the Lean verification. The n = 9 example rests on the exact
rational computation. The n = 12 remark in `notes/barrier.md` is floating-point evidence only.

## License

Code: Apache License 2.0 (see `LICENSE`). Copyright 2026 Sultan Abylkairov.
