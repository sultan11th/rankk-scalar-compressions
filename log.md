# PC-862 (Weaver's lower quantum Turán conjecture): work log

2026-12-13
- Rank-k form of the conjecture: every operator system V in M_n with dim V = d and n >= (k-1)d+1
  has a rank-k anticlique. Equivalently, the joint rank-k numerical range of m = d-1 Hermitian
  matrices is nonempty when n >= (m+1)k - m (this is the bound Lau-Li-Poon-Sze, arXiv:1710.09555,
  state for m = 1, 2, after their Prop. 2.4, with the general bound (k-1)(m+1)^2).
- Known: d <= 3 (Li-Poon-Sze 2009 via Allen-Kornell arXiv:2507.04128). For d = 4 the best bound
  is n > 6(k-1) (Allen-Kornell Thm 2.7(2)). First open cases: d = 4, k = 2, n = 5 and n = 6.
- probe.py: minimize the anticlique residual over 2-planes (torch L-BFGS, 40 starts).
  Calibration n=4, m=3 (generically no anticlique): worst residual 2.0e-1.
  n=5, m=3 (20 random triples): worst 9.6e-20. n=6, m=3: 2.1e-19.
- slice.py / diag_test.py / pert_test.py: test of a reduction for n=6 (find a real 2-dim slice
  with Lambda_3(A'+iB') nonempty, then Weaver Prop 2.7 in M_3). Holds in all tests, but for
  commuting (diagonal) triples the best slice margin is only barely positive (0.004 to 0.013),
  so this route needs a sharp argument.
- Topological obstruction check: the bundle ad(S) of traceless Hermitian endomorphisms of the
  tautological 2-plane bundle has w_3 = Sq^1 w_2 = 0 and its Euler class is 0 (torsion-free
  cohomology), so a plain characteristic-class argument cannot prove the k = 2 cases.
- No proof yet.

2026-12-13 (later): attempt at T(5,1) = 5 (three Hermitian 5x5 matrices have a rank-2 anticlique)
- Literature check (web search): no paper settles T(5,1) or the joint rank-2 numerical range of
  three 5x5 Hermitian matrices.
- Li-Poon-Sze (arXiv:0706.1540) proof = Li-Sze half-plane characterization + Helly + dimension count.
  The same Helly count works exactly at n = 5 for three matrices (4*4 - 3*5 = 1), so T(5,1) = 5 would
  follow from the joint analogue Lambda_2(A1,A2,A3) = K := {x : w.x <= lambda_2(w.A) for all w}.
- kset.py / verify_gap.py: that joint analogue is FALSE numerically at n = 5. Example: gap_inst4.npy,
  a point with K-margin +0.026 has best residual 0.118 over 1200 optimizer starts (unchanged from 60
  starts). The Chebyshev centre of K was in Lambda_2 in all 6 instances (residual ~1e-15).
  n = 4 control: K can be nonempty while Lambda_2 is empty (residuals 0.1 to 0.5).
- Consequence: a proof of T(5,1) = 5 cannot be a direct extension of the Li-Poon-Sze argument.
  Characteristic-class (Euler, Stiefel-Whitney) arguments also give nothing (all vanish).
- Status: no proof.

2026-12-13 (literature): built pc862/literature/ (README.md, src/ with LaTeX of 32 papers, _search/)
- IMPORTANT: T(n,1) = n for all n (so T(5,1) = 5) is already proved.
  (a) B. Liu, arXiv:2612.14414 (posted ~2026-12-10), Lean-verified. I read Sec. 3 line by line and
      found no gap (quaternionic dimension count + averaging the second variation over {I, i sigma_k}).
  (b) Physics Commons PC-273, issue #29 (Y. Soga), accepted 2026-12-12 as AI-checked. It states it
      "establishes the rank-two case of Weaver's lower quantum Turan conjecture".
- Our T(5,1) attempt is therefore superseded. A submission of it to PC-862 would not be new.
- Remaining open part of PC-862: rank r >= 3 with D >= 4. Zhang (2026, unrefereed) gives n >= D r - 1.
  The conjecture needs n >= D(r-1)+1. First open cases: D = 4, r = 3, n = 9, 10 (T(9,2) = T(10,2) = 5).
- 2026-12-13: drafted PC-862 challenge issue (challenge_issue.md, prefilled link in challenge_issue_url.txt).
  The user approved it, and they post it themselves from their own GitHub account (gh CLI not installed here).
- 2026-12-13 21:12 UTC: challenge posted by the user as issue #879
  (https://github.com/OpenRSI-Foundation/physics-commons/issues/879), label type:challenge, text as approved.

2026-12-13 (rank three, after posting #879)
- Physics Commons searched again: no rank-3 solution issue yet. Soga's PC-273 qutrit supplement
  (read in literature/src/soga2026-pc273/qutrit-stability/) covers only perturbations of diagonal
  tuples. Their rank-2 topology fails at rank 3 (odd cycle of off-diagonal pairs).
- arXiv recency search (Tverberg/quantum, scalar compression, anticlique, joint higher-rank numerical
  range, Sarkaria, Knill-Laflamme dimension guarantee): no rank-3 result. Hits were 2509.20545,
  1205.4517, 2308.10105, 1102.2542, 1112.5632, 1702.08170, 2607.24968 (none relevant to rank 3).
- Numerics (rank3.py, light runs): no spurious local minima at n = 9, D = 4, rank 3 (40 starts per
  instance, random, diagonal, perturbed diagonal, spin-4). n = 8 diagonal control stays at F > 0.
- NEW: proof draft rank3_proof.md. Rank-three scalar compressions exist when n >= 3D - 2 (m >= 3).
  Hence T(10,2) = 5. Method: Zhang's loss and stationarity MB = 0, sharpened by c = dim of the
  common kernel of the T_j. c = 0 gives rank M <= 3D - 3 < n and Zhang's rotation. c = 1 reduces to
  a rank-two stationary point, where Liu's quaternion averaging is lifted to the third column through
  a codimension-4 compatibility space (count needs n >= m + 6).
- Checks: c0_test.py (rotation sum = -4F), lift_test.py (3 seeds: dim N = 4, dim U = 8, admissible
  space dim 8, sum of q2 over the orbit = -4F exactly, lift residual 1e-14, F(t) - F ~ t^2 q2 < 0).
- Not done: independent review of the draft. T(9,2) = 5 still open (c = 0 with rank M = n = 9).

2026-12-13 (Lean 4 verification of the rank-three theorem)
- Installed elan (user-level, ~/.elan) and Lean v4.36.0. Cloned Liu's library
  github.com/boweiliu0428/quantum-anticliques-lean (commit 908936423a37e7db850e3c4e69bbde42cf187770)
  to pc862/lean/liu-rank2 and used the Mathlib cache (rev fc4f59e). Builds pinned to 8 cores
  (taskset -c 11-18), as agreed with the user.
- That repository has no LICENSE file. Our code (Rank3/, 1589 lines) imports it and does not copy
  it. The only change to Liu's files is a [[lean_lib]] Rank3 entry in lakefile.toml.
- Found a simpler c >= 1 argument for the formalization: one real dimension count
  (12n unknowns against 28m + 32 equations) produces w and four lifts z_a together, with no
  stationarity and no sub-cases. rank3_proof.md now describes this route. The older version is kept
  in rank3_proof_v1_subcases.md.
- Result: Rank3.exists_scalar_rank_three_compression (m >= 3, n >= 3m + 1) and
  Rank3.lowerTuran3_ten (T(10,2) = 5) are fully verified. The clean build of the library takes 42 s.
  #print axioms gives only propext, Classical.choice and Quot.sound for second_order,
  exists_scalar_rank_three_compression, exists_anticlique3, not_anticlique3_pairSys and
  lowerTuran3_ten. There is no sorry.
- Still to check by a human: that the Lean definitions (IsOperatorSystem, IsRankProj,
  IsAnticlique3, lowerTuran3) match Weaver's definitions. They follow Liu's rank-two definitions
  with 2 replaced by 3.

2026-12-13/14 (literature pass and attempts to go below n = 3m + 1)
- Read the abstracts and theorem statements of all 33 sources (extraction script in the session
  scratchpad, output lit/statements.txt). Read in depth: Soga's PC-273 proof.md and the
  qutrit-stability notes (ball.md, transversality.md), Zhang v2 Sections 4 to 6 (Hessian formula,
  quantitative bound, integer gap), Allen-Kornell Theorem "bounds" (induction through Li-Poon-Sze).
  No source goes below Zhang's 3D - 1 at rank three except our 3D - 2. The only sharp global tool
  is Soga's rank-two topology, and Soga notes it does not extend directly to rank three.
- NEW, rigorous (barrier.md, n9/exact_barrier.py): explicit Gaussian-rational H_1, H_2, H_3 in M_9
  for which X = [e1, e2, e3] is a strict local minimizer of F with F = 383011667/25165824 > 0
  (exact stationarity, exact LDL^T of the 36 x 36 Hessian with all pivots positive). The same
  system has scalar compressions elsewhere (global descent reaches F ~ 1e-20). So no argument of
  the type used by Zhang and by us (second-order conditions at a minimizer) can prove T(9,2) = 5.
- Mechanism: in case c = 0 with rank C = n - 3, a negative direction is forced for all X^perp blocks
  exactly when a small SDP in the T_j alone is feasible (reduced.py, reduced2.py). For m = 3 it is
  infeasible for an open set of T (seed 1 clearly).
- m = 4, n = 12 (would give T(12,2) = 6): the c = 1 case closes at n = 12 by recounting the old v1
  sub-case argument (worst case dim W >= 12n - 28m - 28 = 4 > 0, to be written out and checked).
  The c = 0 SDP is feasible for 29 of 30 random T (lowrank_cert.py, survey_m4.txt). Many
  certificates have a two-element form {W, WN} on a 2-plane R of C^3 where the compressions of the
  T_l span a spacelike plane (a two-element analogue of Liu's quaternion averaging). But seed 12 is
  infeasible (SDP optimum -0.136, rank-12 search residual 0.03). So the same barrier is expected at
  m = 4, n = 12. Explicit example: strictmin_m.py 12 4 100 gives F = 27.3353 and
  max lambda_min = +52.22 at s = 100 (floating point only, no exact check). The s = 1000 run hit
  its 90 minute limit (exit code 124) without printing a result.
- Light runs only: single-threaded, nice 19, each under 15 minutes.
- 2026-12-14. NEW (rankk_proof.md, rankk/lift_k.py): the c >= 1 argument extends to every rank k >= 3.
  Only the case c = k - 2 needs the quaternion lift (smaller c is covered by the rank count), and at
  n = Dk - 2 the count leaves (4c+4)m - 12c - 8 > 0 free parameters for m >= 3. Result: rank-k
  anticliques for n >= Dk - 2, D >= 4, one below Zhang at every rank, and
  T(Dk-2, k-1) = D + 1 for 4 <= D <= k + 1 (for example T(14,3) = 5, T(18,3) = 6). Numerically checked
  for k = 3..6. Lean covers k = 3 only so far.
- 2026-12-14 (second pass, rankk_proof.md). Theorem B: n >= k(D-1)+1 for D >= (k-1)^2+1. Theorem C:
  n >= k(D-1) for D >= k^2+1. Two new mechanisms: (A) if the T_j are linearly dependent, one matrix can
  be rotated to T_m = 0 and the directions i Psi A (A Hermitian) average to -2F|Psi|^2. (B) directions
  [y f^*, z] with z solving a linear system, solvable when sum_j (x^*H_j y) K_j = 0. Both checked by
  finite differences (rankk/dep_test.py). Attempts at n = kD-3 for small D failed: p = 3 certificate
  missing on an open set at m = 4 (rankk/ecert.py, ecert_bad4.py), p = 2 borderline at m = 3.
- 2026-12-14 (Lean). New library lean/liu-rank2/RankK (Kernel, Core, Main, Turan, 1053 lines). It proves
  the rank-k theorem n >= k(m+1) - 2 for all k >= 2, m >= 3, and lowerTuranK k (D*k-2) = D+1 for
  3 <= k, 4 <= D <= k+1. Builds with no errors and no sorry, axioms are the three standard ones
  (checks/RankKAxioms.lean). Next: Lean versions of Theorems B and C.
- 2026-12-14 (Lean, third pass). Theorems B and C are now formalized: RankK/Blocks.lean, LemmaB.lean,
  LemmaA.lean, Large.lean, Turan2.lean (library now 2586 lines, no errors, no sorry, standard axioms
  only). The Lean Lemma B uses the quotient by range L and gets the paper count pm + pc*delta' < n
  (savings: rank [X, H_jQ] <= pm + c from stationarity, and tr K_j = 0).
- 2026-12-14. NEW from the same Lemma B: Theorem B in general form. For delta < k, m >= delta^2 and
  n >= k(m+1) - delta there is a rank-k scalar compression (Lean: exists_scalar_compression_gap). So
  n >= kD - delta for D >= delta^2 + 1, k > delta. With Theorem C (n >= kD - k for D >= k^2 + 1) and
  the kD - 2 theorem: Zhang's kD - 1 improves to kD - max(2, min(k, floor(sqrt(D-1)))) for D >= 4.
  New exact values (Lean: lowerTuranK_eq_gap): T(n, k-1) = D + 1 for kD - delta <= n <= (k-1)(D+1),
  D >= delta^2 + 1. Examples T(77,7) = 11, T(87,8) = 11, T(96,8) = 12, T(234,13) = 18.
  The count is tight at m = delta^2 - 1, so small D below kD - 2 stays open.
- 2026-12-14 (novelty re-check for the kD - delta bound). Web searches (5 extended, 1 standard) on
  rank-k scalar compressions, Weaver's conjecture, joint higher-rank numerical ranges, follow-ups to
  Zhang and to Liu. GitHub issue search (no login) in OpenRSI-Foundation/physics-commons,
  Naixu-Guo/quantum-open-problems and jpbruneton/open_quantum_problems. arXiv API, newest first, for
  "anticlique" and "higher rank numerical range" (the queries "scalar compression" and "quantum Turan"
  were rate limited). Result: nothing beyond Zhang's n >= Dk - 1 for rank >= 3 and Liu's rank-2
  theorem. Issue #879 has one comment (the maintainers' acknowledgement). Zhang's latest version found
  is 2.0 (15 or 16 Nov 2026), which I did not reopen today. Search results only, no new paper was opened.
- 2026-12-14 (release preparation). arXiv API queries rerun with retries ("scalar compression(s)",
  "quantum Turan", "joint higher rank numerical range", "quantum graph" + anticlique): newest relevant
  entry is still Liu 2612.14414, nothing on rank >= 3. Reread theorem statements in Zhang v2
  (thm:compression, n >= Dk - 1) and Liu (thm:main, cor:turan) from the local sources. Liu's paper does
  not mention Soga. Liu's Lean repository has no license file, so our public repository must depend on
  it by reference and not redistribute the Anticlique files.
- Paper draft: paper/main.tex (8 pages, compiles with TinyTeX pdflatex).

2026-12-14 (standalone Lean library and release folder)
- Rewrote the Lean library so that it depends only on Mathlib: lean/rankk-standalone (12 files, 3481
  lines). New files written from the mathematics: Loss.lean (loss, exists_minimizer, second_order via
  the normalizer T with T*GT = 1 and a cubic remainder continuous at t = 0), Quat.lean (own quaternion
  units, real-span definition of IsQuat, sum_qu_conj, herm_part_scalar, orth_of_rip via the complex
  span of the units, K_sq by entries), OpSys.lean (operator systems, exists_herm_family through
  exists_linearIndependent on the Hermitian elements), Turan.lean (span induction in place of a
  submodule of scalar-compressed matrices, block systems via finProdFinEquiv, and a shorter sharpness
  proof: sum of the c_b equals 1, so some c_b is nonzero and rank P ≤ rank E_b). The hypothesis
  D(k-1) < n of lowerTuranK_eq_of turned out to be unnecessary and was dropped.
- Checks: rm -rf .lake/build, lake build RankK: "Build completed successfully (18276 jobs)".
  lake env lean checks/RankKAxioms.lean: 21 statements, each [propext, Classical.choice, Quot.sound].
  grep for sorry, admit, native_decide, axiom: none. No import of Anticlique or Rank3.
- Similarity to Liu's files (token runs of length ≥ 25 shared with any file of his repository):
  0 to 4 percent per file, except Quat.lean 6 percent and OpSys.lean 14 percent. What remains are
  type signatures and standard definitions (rank-k projection, traceless part, anticlique, the Turán
  number, Re tr(X*Y), the quaternion units). Before the rewrite Turan.lean had 23 percent.
- Release folder (local, nothing pushed): release/rankk-scalar-compressions with README.md, LICENSE
  (Apache 2.0), lean/, paper/, notes/, numerics/, log.md, trace/trajectory.md. The Lean build and the
  axiom check pass from that copy. numerics/n9/exact_barrier.py reruns in 6 s with the same output
  (F = 383011667/25165824, 36 positive pivots).
- trace/trajectory.md is produced by a redaction script (emails, tokens, session links, local paths,
  system reminders and all blocks about SSH or login setup removed, tool outputs cut to 4000
  characters). It must be regenerated at release time and read by the author before publication.
- Drafts: solution_issue.md (Physics Commons post, placeholders for repository link and DOI),
  explain.md (plain-language guide). Paper Lean section updated (library is self-contained).

2026-12-14 (release preparation)
- trace/trajectory.md regenerated with the redaction script and scanned (no emails, no tokens, no
  home paths). It covers the work on this problem only. Side discussions that are not part of the
  mathematical work and the context summaries are left out, and each gap is marked in the text.
- The session log shows two models: Claude Opus 5.5 until 2026-12-14T00:21 UTC and Claude Fable 5.2
  after that. README, .zenodo.json and the trajectory header name both.
- Paper rebuilt with the repository link in the bibliography. .zenodo.json and .gitignore added.

2026-12-14 (novelty check before release, about 10:30 UTC)
- Physics Commons issue search (PC-862, anticlique, scalar compression, Turan, PC-273): only our
  #879 and Soga's #29, no rank >= 3 submission. #879 has one comment (automatic intake message).
- Naixu-Guo/quantum-open-problems and jpbruneton/open_quantum_problems: nothing newer than
  2026-12-10, all on rank two or on Zhang's bounds.
- arXiv API, newest first (anticlique, scalar compression(s), quantum Turan, higher rank numerical
  range): newest relevant entry is still Liu 2612.14414 (2026-12-09). The first attempt returned
  empty feeds and was repeated. The query "tough error" returned nothing both times.
- Liu's Lean repository: last commit 2026-12-10. Soga's repository: commits on 2026-12-13, no
  PC-862 folder. Zhang's page: still version 2.0 with n >= Dk - 1.
- One web search: nothing on rank >= 3. Zenodo was not searched directly.
