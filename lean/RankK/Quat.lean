import RankK.Minimizer

/-!
# Quaternion units and the real inner product on `p × 2` matrices

The four matrices `qu a` (the identity and `i` times the three Pauli-type matrices) span
`M₂(ℂ)` over `ℂ`, and their real span is the quaternion algebra. This file collects the facts
about them that the averaging argument on a `2 × 2` block uses.

* `rip X Y = Re tr(Xᴴ Y)`, the real inner product.
* `sum_qu_conj`: `∑ₐ qₐ K qₐᴴ = 2 tr(K) · 1`, hence `avg_term_zero`.
* `herm_part_scalar`: orthogonality to all `R (-i qₐ)` makes `Yᴴ R + Rᴴ Y` a real multiple of
  the identity.
* `orth_of_rip`: orthogonality to all `Q qₐ` and `(iQ) qₐ` gives `Qᴴ w = 0`.
-/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RankK

variable {n m p : ℕ}

/-! ### Block identities -/

theorem fromBlocks_sub' {l o p q : Type} (A B C D A' B' C' D') :
    (fromBlocks A B C D : Matrix (l ⊕ o) (p ⊕ q) ℂ) - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> simp

theorem trace_fromBlocks' {l o : Type} [Fintype l] [Fintype o] (A : Matrix l l ℂ)
    (B : Matrix l o ℂ) (C : Matrix o l ℂ) (D : Matrix o o ℂ) :
    trace (fromBlocks A B C D) = trace A + trace D := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-! ### The real inner product -/

/-- `Re tr(Xᴴ Y)`. -/
noncomputable def rip (X Y : Matrix (Fin p) (Fin 2) ℂ) : ℝ := (trace (Xᴴ * Y)).re

theorem rip_add_left (X X' Y : Matrix (Fin p) (Fin 2) ℂ) :
    rip (X + X') Y = rip X Y + rip X' Y := by
  simp [rip, Matrix.add_mul, Matrix.trace_add]

theorem rip_add_right (X Y Y' : Matrix (Fin p) (Fin 2) ℂ) :
    rip X (Y + Y') = rip X Y + rip X Y' := by
  simp [rip, Matrix.mul_add, Matrix.trace_add]

theorem rip_smul_left (c : ℝ) (X Y : Matrix (Fin p) (Fin 2) ℂ) :
    rip (c • X) Y = c * rip X Y := by
  simp only [rip, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul]

/-- `X ↦ rip X Y` as a real-linear map. -/
noncomputable def ripLeft (Y : Matrix (Fin p) (Fin 2) ℂ) : Matrix (Fin p) (Fin 2) ℂ →ₗ[ℝ] ℝ where
  toFun X := rip X Y
  map_add' X X' := rip_add_left X X' Y
  map_smul' c X := by simp [rip_smul_left]

theorem rip_mul_right (X Y : Matrix (Fin p) (Fin 2) ℂ) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    rip (X * u) Y = rip X (Y * uᴴ) := by
  unfold rip
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem rip_self_pos {X : Matrix (Fin p) (Fin 2) ℂ} (hX : X ≠ 0) : 0 < rip X X :=
  lt_of_le_of_ne (re_trace_self_nonneg X) fun h => hX (eq_zero_of_re_trace_self h.symm)

/-! ### Quaternion units -/

/-- The quaternion units `1, i, j, k` as complex `2 × 2` matrices. -/
def qu : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![I, 0; 0, -I], !![0, 1; -1, 0], !![0, I; I, 0]]

theorem qu_mul_conjTranspose (a : Fin 4) : qu a * (qu a)ᴴ = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [qu, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- Complex coordinates of a `2 × 2` matrix in the basis `qu`. -/
noncomputable def quc (E : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![(E 0 0 + E 1 1) / 2, -(I * (E 0 0 - E 1 1)) / 2, (E 0 1 - E 1 0) / 2,
    -(I * (E 0 1 + E 1 0)) / 2]

theorem qu_span (E : Matrix (Fin 2) (Fin 2) ℂ) : E = ∑ a, quc E a • qu a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, qu, quc, Matrix.sum_apply] <;>
    (ring_nf; simp only [Complex.I_sq]; ring1)

/-- `∑ₐ qₐ K qₐᴴ = 2 tr(K) · 1`. -/
theorem sum_qu_conj (K : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a, qu a * K * (qu a)ᴴ = (2 * trace K) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, qu, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.trace] <;>
    (ring_nf; simp only [Complex.I_sq]; ring1)

/-- The averaged first-order term vanishes for traceless `K`. -/
theorem avg_term_zero (w : Matrix (Fin p) (Fin 2) ℂ) (P : Matrix (Fin p) (Fin p) ℂ)
    (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : trace K = 0) :
    ∑ a, trace (K * (w * qu a)ᴴ * P * (w * qu a)) = 0 := by
  have e : ∀ a, trace (K * (w * qu a)ᴴ * P * (w * qu a)) =
      trace (qu a * K * (qu a)ᴴ * (wᴴ * P * w)) := by
    intro a
    rw [Matrix.conjTranspose_mul]
    calc trace (K * ((qu a)ᴴ * wᴴ) * P * (w * qu a))
        = trace (K * (qu a)ᴴ * (wᴴ * P * w) * qu a) := by simp only [Matrix.mul_assoc]
      _ = trace (qu a * (K * (qu a)ᴴ * (wᴴ * P * w))) := Matrix.trace_mul_comm _ _
      _ = trace (qu a * K * (qu a)ᴴ * (wᴴ * P * w)) := by simp only [Matrix.mul_assoc]
  simp only [e]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_qu_conj, hK]
  simp

/-- The real span of the units. -/
def IsQuat (h : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ c : Fin 4 → ℝ, h = ∑ a, (c a : ℂ) • qu a

theorem isQuat_of_entries {h : Matrix (Fin 2) (Fin 2) ℂ} (h11 : h 1 1 = star (h 0 0))
    (h10 : h 1 0 = -star (h 0 1)) : IsQuat h := by
  refine ⟨![(h 0 0).re, (h 0 0).im, (h 0 1).re, (h 0 1).im], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, qu, Matrix.sum_apply, h11, h10, Complex.ext_iff]

theorem isQuat_qu_mul_conj (k a : Fin 4) : IsQuat (qu k * (qu a)ᴴ) := by
  fin_cases k <;> fin_cases a <;>
    (apply isQuat_of_entries <;>
      simp [qu, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])

/-- Orthogonality to `R qₐ` for all `a` extends to the real span. -/
theorem rip_of_units {R w : Matrix (Fin p) (Fin 2) ℂ} (h1 : ∀ a, rip w (R * qu a) = 0)
    {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : IsQuat h) : rip w (R * h) = 0 := by
  obtain ⟨c, rfl⟩ := hh
  have e : trace (wᴴ * (R * ∑ a, (c a : ℂ) • qu a)) =
      ∑ a, (c a : ℂ) * trace (wᴴ * (R * qu a)) := by
    simp [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul]
  unfold rip
  rw [e, Complex.re_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Complex.re_ofReal_mul]
  have := h1 a
  unfold rip at this
  rw [this, mul_zero]

/-- If `Y` is orthogonal to every `R (-i qₐ)`, then the Hermitian matrix `Yᴴ R + Rᴴ Y` is a real
multiple of the identity. -/
theorem herm_part_scalar {R Y : Matrix (Fin p) (Fin 2) ℂ}
    (h : ∀ k : Fin 4, rip Y (R * ((-I) • qu k)) = 0) :
    Yᴴ * R + Rᴴ * Y = ((((Yᴴ * R + Rᴴ * Y) 0 0).re : ℝ) : ℂ) • 1 := by
  have hG : Rᴴ * Y = (Yᴴ * R)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have e : ∀ k, (trace (Yᴴ * R * ((-I) • qu k))).re = 0 := fun k => by
    have := h k
    unfold rip at this
    rwa [← Matrix.mul_assoc] at this
  have h1 := e 1
  have h2 := e 2
  have h3 := e 3
  rw [hG]
  generalize Yᴴ * R = G at h1 h2 h3 ⊢
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, qu] at h1 h2 h3
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [Matrix.add_apply, Matrix.conjTranspose_apply] <;> linarith)

/-- For traceless Hermitian `K`, `K² = (|K₀₀|² + |K₀₁|²) · 1`. -/
theorem K_sq {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : Kᴴ = K) (ht : trace K = 0) :
    K * K = ((Complex.normSq (K 0 0) + Complex.normSq (K 0 1) : ℝ) : ℂ) • 1 := by
  have h10 : K 1 0 = star (K 0 1) := by
    have := congrFun (congrFun hK 1) 0
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have h11 : K 1 1 = -K 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht
    linear_combination ht
  have him : (K 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hK 0) 0)
    rw [Matrix.conjTranspose_apply] at this
    simp at this
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, Complex.normSq_apply, him] <;>
      try ring)

/-! ### Orthogonality from the real conditions -/

theorem rip_mul_all {Q w : Matrix (Fin p) (Fin 2) ℂ} (h1 : ∀ k, rip w (Q * qu k) = 0)
    (h2 : ∀ k, rip w ((I • Q) * qu k) = 0) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    rip w (Q * E) = 0 := by
  have hre : ∀ a, (trace (wᴴ * (Q * qu a))).re = 0 := fun a => h1 a
  have him : ∀ a, (trace (wᴴ * (Q * qu a))).im = 0 := by
    intro a
    have := h2 a
    unfold rip at this
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re] at this
    simpa using this
  rw [qu_span E]
  unfold rip
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, hre, him]
  ring

/-- `Qᴴ w = 0` from the conditions against `Q qₐ` and `(iQ) qₐ`. -/
theorem orth_of_rip {Q w : Matrix (Fin p) (Fin 2) ℂ} (h1 : ∀ k, rip w (Q * qu k) = 0)
    (h2 : ∀ k, rip w ((I • Q) * qu k) = 0) : Qᴴ * w = 0 := by
  apply eq_zero_of_re_trace_self
  have := rip_mul_all h1 h2 (Qᴴ * w)
  unfold rip at this
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  exact this

/-! ### The common diagonal value -/

/-- The common diagonal value of `Yᴴ A Q + Qᴴ A Y`. -/
noncomputable def lam (A : Matrix (Fin n) (Fin n) ℂ) (Q Y : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  ((Yᴴ * A * Q + Qᴴ * A * Y) 0 0).re

theorem lam_add (A : Matrix (Fin n) (Fin n) ℂ) (Q Y Y' : Matrix (Fin n) (Fin 2) ℂ) :
    lam A Q (Y + Y') = lam A Q Y + lam A Q Y' := by
  simp only [lam, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply,
    Complex.add_re]
  ring

theorem lam_smul (A : Matrix (Fin n) (Fin n) ℂ) (Q Y : Matrix (Fin n) (Fin 2) ℂ) (c : ℝ) :
    lam A Q (c • Y) = c * lam A Q Y := by
  simp only [lam, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  ring

end RankK
