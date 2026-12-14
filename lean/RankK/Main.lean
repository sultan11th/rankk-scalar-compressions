import RankK.Core

/-!
# Rank-k scalar compressions for `n ≥ k (m + 1) - 2`

**Theorem.** Let `k ≥ 2` and `m ≥ 3`. Any `m` Hermitian `n × n` matrices with `k (m + 1) ≤ n + 2`
have a common isometry `X : ℂᵏ → ℂⁿ` on which every one of them compresses to a scalar.

Proof: take a global minimizer of the loss. If the loss is positive, the rank bound gives a common
kernel of the traceless compressions of dimension at least `k - 2`. Rotating `k - 2` orthonormal
kernel vectors to the last basis vectors puts the frame in the decoupled form, which
`core_contraG` rules out.
-/

open Matrix Complex

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RankK


variable {n m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem trace_conjG {U : Matrix κ κ ℂ} (hU : U * Uᴴ = 1) (M : Matrix κ κ ℂ) :
    trace (Uᴴ * M * U) = trace M := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem Nk_conjG {U : Matrix κ κ ℂ} (hU : U * Uᴴ = 1) (M : Matrix κ κ ℂ) :
    Nk (Uᴴ * M * U) = Nk M := by
  have e : Uᴴ * M * U * (Uᴴ * M * U) = Uᴴ * (M * M) * U := by
    calc Uᴴ * M * U * (Uᴴ * M * U) = Uᴴ * M * (U * Uᴴ) * M * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * (M * M) * U := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold Nk
  rw [e, trace_conjG hU, trace_conjG hU]

theorem tl_conjG {U : Matrix κ κ ℂ} (hU' : Uᴴ * U = 1) (hU : U * Uᴴ = 1) (M : Matrix κ κ ℂ) :
    tl (Uᴴ * M * U) = Uᴴ * tl M * U := by
  unfold tl
  rw [trace_conjG hU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hU']

theorem obj_mul_unitaryG (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) κ ℂ)
    {U : Matrix κ κ ℂ} (hU : U * Uᴴ = 1) : obj A (X * U) = obj A X := by
  unfold obj
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (X * U)ᴴ * A j * (X * U) = Uᴴ * (Xᴴ * A j * X) * U by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], Nk_conjG hU]

/-- The dimension count of `core_contraG` in terms of `c = k - 2`. -/
theorem count_ok (c : ℕ) (hm : 3 ≤ m) (hn : (c + 2) * m + c ≤ n) :
    4 * (m + 2) + 16 * c + 8 * (c * c) + 16 * (m * c) + 8 * (m * (c * c))
      < 4 * n + 8 * (n * c) := by
  have h1 : (4 + 8 * c) * ((c + 2) * m + c) ≤ (4 + 8 * c) * n := Nat.mul_le_mul_left _ hn
  have h2 : 3 * (c + 1) ≤ m * (c + 1) := Nat.mul_le_mul_right _ hm
  nlinarith [h1, h2]

/-- The theorem for frames indexed by `Fin 2 ⊕ γ`. -/
theorem exists_scalar_compression_sum {γ : Type} [Fintype γ] [DecidableEq γ]
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j)ᴴ = A j) (hm : 3 ≤ m)
    (hn : (Fintype.card γ + 2) * m + Fintype.card γ ≤ n) :
    ∃ X : Matrix (Fin n) (Fin 2 ⊕ γ) ℂ, Xᴴ * X = 1 ∧ ∀ j, ∃ c : ℂ, Xᴴ * A j * X = c • 1 := by
  classical
  have hk : Fintype.card (Fin 2 ⊕ γ) ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hk
  obtain ⟨X, hX, hmin⟩ := exists_minimizer A emb
  by_contra hcon
  have hpos : 0 < obj A X := by
    apply obj_pos A hA X
    by_contra h
    push Not at h
    exact hcon ⟨X, hX, h⟩
  have hdim := dim_bound A hA X hX hmin hpos
  have hW : Fintype.card γ ≤ Module.finrank ℂ (comKer fun j => tl (M0 A X j)) := by
    simp only [Fintype.card_sum, Fintype.card_fin] at hdim
    nlinarith
  obtain ⟨U, hU', hUW⟩ := exists_unitary_cols _ hW
  have hU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'
  set X' := X * U with hX'
  have hX'u : X'ᴴ * X' = 1 := by
    rw [hX', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX,
      Matrix.one_mul, hU']
  have hobj' : obj A X' = obj A X := obj_mul_unitaryG A X hU
  have hT : ∀ j g, tl (M0 A X' j) *ᵥ Pi.single (Sum.inr g) 1 = 0 := by
    intro j g
    have e : M0 A X' j = Uᴴ * M0 A X j * U := by
      simp only [M0, hX', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hcol : U *ᵥ Pi.single (Sum.inr g) 1 = fun i => U i (Sum.inr g) := by
      rw [Matrix.mulVec_single_one]; rfl
    have hv := mem_comKer.mp (hUW g) j
    rw [e, tl_conjG hU' hU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol, hv,
      Matrix.mulVec_zero]
  have hX'eq : X' = fromCols X'.toCols₁ X'.toCols₂ := (fromCols_toCols X').symm
  rw [hX'eq] at hX'u hT
  refine core_contraG A hA X'.toCols₁ X'.toCols₂ hX'u ?_ ?_ hT (count_ok _ hm hn)
  · intro X'' hX''
    rw [← hX'eq, hobj']
    exact hmin X'' hX''
  · rw [← hX'eq, hobj']; exact hpos

/-- Reindexing the columns of a frame. -/
theorem reindex_frame {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι ≃ κ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (h : ∃ X : Matrix (Fin n) κ ℂ, Xᴴ * X = 1 ∧ ∀ j, ∃ c : ℂ, Xᴴ * A j * X = c • 1) :
    ∃ X : Matrix (Fin n) ι ℂ, Xᴴ * X = 1 ∧ ∀ j, ∃ c : ℂ, Xᴴ * A j * X = c • 1 := by
  obtain ⟨X, hX, hc⟩ := h
  refine ⟨X.submatrix id σ, ?_, fun j => ?_⟩
  · have : (X.submatrix id σ)ᴴ * X.submatrix id σ = (Xᴴ * X).submatrix σ σ := by
      rw [Matrix.conjTranspose_submatrix]
      ext i k
      simp [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [this, hX]
    ext i k
    simp [Matrix.one_apply]
  · obtain ⟨c, hcj⟩ := hc j
    refine ⟨c, ?_⟩
    have : (X.submatrix id σ)ᴴ * A j * X.submatrix id σ = (Xᴴ * A j * X).submatrix σ σ := by
      rw [Matrix.conjTranspose_submatrix]
      ext i k
      simp [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [this, hcj]
    ext i k
    simp [Matrix.one_apply]

/-- **Main theorem.** For `k ≥ 2` and `m ≥ 3`, any `m` Hermitian matrices of size
`n ≥ k (m + 1) - 2` have a common rank-`k` isometry with scalar compressions. -/
theorem exists_scalar_rank_k_compression (k : ℕ) (hk : 2 ≤ k)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j)ᴴ = A j) (hm : 3 ≤ m)
    (hn : k * (m + 1) ≤ n + 2) :
    ∃ X : Matrix (Fin n) (Fin k) ℂ, Xᴴ * X = 1 ∧ ∀ j, ∃ c : ℂ, Xᴴ * A j * X = c • 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, k = 2 + c := ⟨k - 2, by omega⟩
  refine reindex_frame (finSumFinEquiv (m := 2) (n := c)).symm A ?_
  apply exists_scalar_compression_sum A hA hm
  rw [Fintype.card_fin]
  nlinarith

end RankK
