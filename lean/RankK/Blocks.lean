import RankK.Core

/-!
# Block identities for frames `[Q, x]` with columns indexed by `α ⊕ γ`

General versions (any size of the first block) of the block lemmas in `RankK.Core`.
-/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RankK


variable {n m : ℕ} {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

theorem compress_blocksA (Q P : Matrix (Fin n) α ℂ) (x z : Matrix (Fin n) γ ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (fromCols Q x)ᴴ * B * fromCols P z =
      fromBlocks (Qᴴ * B * P) (Qᴴ * B * z) (xᴴ * B * P) (xᴴ * B * z) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]

theorem gram_blocksA (Q P : Matrix (Fin n) α ℂ) (x z : Matrix (Fin n) γ ℂ) :
    (fromCols Q x)ᴴ * fromCols P z = fromBlocks (Qᴴ * P) (Qᴴ * z) (xᴴ * P) (xᴴ * z) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]

theorem one_blocksA : (1 : Matrix (α ⊕ γ) (α ⊕ γ) ℂ) = fromBlocks 1 0 0 1 :=
  fromBlocks_one.symm

theorem trace_K_blocksA (K : Matrix α α ℂ) (P11 : Matrix α α ℂ)
    (P12 : Matrix α γ ℂ) (P21 : Matrix γ α ℂ) (P22 : Matrix γ γ ℂ) :
    trace (fromBlocks K 0 0 (0 : Matrix γ γ ℂ) * fromBlocks P11 P12 P21 P22) =
      trace (K * P11) := by
  rw [fromBlocks_multiply, trace_fromBlocks']
  simp

theorem block_termA (K : Matrix α α ℂ) (Y : Matrix (Fin n) α ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (B : Matrix α γ ℂ) :
    trace (K * (Yᴴ * A * Y - (Yᴴ * Y * (K + μ • 1) + B * (0 : Matrix γ α ℂ)))) =
      trace (K * Yᴴ * (A - μ • 1) * Y) - trace (K * K * (Yᴴ * Y)) := by
  have c1 : trace (K * (Yᴴ * Y * K)) = trace (K * K * (Yᴴ * Y)) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have c2 : trace (K * Yᴴ * (A - μ • 1) * Y) =
      trace (K * (Yᴴ * A * Y)) - μ * trace (K * (Yᴴ * Y)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  rw [c2, Matrix.mul_zero, add_zero, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub,
    Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, c1,
    smul_eq_mul]
  ring

theorem frame_partsA {Q : Matrix (Fin n) α ℂ} {x : Matrix (Fin n) γ ℂ}
    (hX : (fromCols Q x)ᴴ * fromCols Q x = 1) : Qᴴ * Q = 1 ∧ Qᴴ * x = 0 ∧ xᴴ * x = 1 := by
  rw [gram_blocksA, one_blocksA, fromBlocks_inj] at hX
  exact ⟨hX.1, hX.2.1, hX.2.2.2⟩

/-- If the traceless part kills the last basis vectors, the compression splits. -/
theorem decoupleA {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A) {Q : Matrix (Fin n) α ℂ}
    {x : Matrix (Fin n) γ ℂ}
    (hT : ∀ g, tl ((fromCols Q x)ᴴ * A * fromCols Q x) *ᵥ Pi.single (Sum.inr g) 1 = 0) :
    Qᴴ * A * x = 0 ∧ xᴴ * A * Q = 0 ∧
      xᴴ * A * x = (trace ((fromCols Q x)ᴴ * A * fromCols Q x) /
        (Fintype.card (α ⊕ γ) : ℂ)) • 1 ∧
      tl ((fromCols Q x)ᴴ * A * fromCols Q x) =
        fromBlocks (Qᴴ * A * Q - (trace ((fromCols Q x)ᴴ * A * fromCols Q x) /
          (Fintype.card (α ⊕ γ) : ℂ)) • 1) 0 0 0 := by
  set M := (fromCols Q x)ᴴ * A * fromCols Q x with hM
  set s := trace M / (Fintype.card (α ⊕ γ) : ℂ) with hs
  have hent : ∀ i g, tl M i (Sum.inr g) = 0 := by
    intro i g
    have := congrFun (hT g) i
    rw [Matrix.mulVec_single_one] at this
    simpa using this
  have hMb : M = fromBlocks (Qᴴ * A * Q) (Qᴴ * A * x) (xᴴ * A * Q) (xᴴ * A * x) :=
    compress_blocksA Q Q x x A
  have htl : ∀ i k, tl M i k = M i k - s * (1 : Matrix (α ⊕ γ) (α ⊕ γ) ℂ) i k := by
    intro i k; simp [tl, hs, Matrix.sub_apply, Matrix.smul_apply]
  have h1 : Qᴴ * A * x = 0 := by
    ext k g
    have := hent (Sum.inl k) g
    rw [htl, hMb] at this
    simpa using this
  have h2 : xᴴ * A * Q = 0 := by
    have e : xᴴ * A * Q = (Qᴴ * A * x)ᴴ := by
      simp [Matrix.conjTranspose_mul, hA, Matrix.mul_assoc]
    rw [e, h1, Matrix.conjTranspose_zero]
  have h3 : xᴴ * A * x = s • 1 := by
    ext g g'
    have := hent (Sum.inr g) g'
    rw [htl, hMb] at this
    simp only [fromBlocks_apply₂₂, Matrix.one_apply, Sum.inr.injEq] at this
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    linear_combination this
  refine ⟨h1, h2, h3, ?_⟩
  ext (i | i) (k | k)
  · rw [htl, hMb]; simp [Matrix.sub_apply, Matrix.one_apply]
  · rw [htl, hMb]; simp [h1]
  · rw [htl, hMb]; simp [h2]
  · rw [htl, hMb, h3]; simp [Matrix.one_apply]

/-- The second variation in a direction `[W, z]` with vanishing first variation. -/
theorem e2_blocksA (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (Q W : Matrix (Fin n) α ℂ)
    (x z : Matrix (Fin n) γ ℂ) (K : Fin m → Matrix α α ℂ) (μ : Fin m → ℂ)
    (hxAQ : ∀ j, xᴴ * A j * Q = 0)
    (htl : ∀ j, tl (M0 A (fromCols Q x) j) = fromBlocks (K j) 0 0 0)
    (hK : ∀ j, Qᴴ * A j * Q = K j + μ j • 1)
    (hM1 : ∀ j, M1 A (fromCols Q x) (fromCols W z) j = 0) :
    e2 A (fromCols Q x) (fromCols W z) =
      ∑ j, (2 * (trace (K j * Wᴴ * (A j - μ j • 1) * W) - trace (K j * K j * (Wᴴ * W)))).re := by
  unfold e2
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : trace (tl (M0 A (fromCols Q x) j) * (M2 A (fromCols W z) j -
      ((fromCols W z)ᴴ * fromCols W z) * M0 A (fromCols Q x) j)) =
      trace (K j * Wᴴ * (A j - μ j • 1) * W) - trace (K j * K j * (Wᴴ * W)) := by
    rw [← block_termA (K j) W (A j) (μ j) (Wᴴ * z), htl]
    simp only [M2, M0]
    rw [compress_blocksA, compress_blocksA, gram_blocksA, fromBlocks_multiply, fromBlocks_sub',
      trace_K_blocksA, hK, hxAQ]
  rw [hM1, Nk_zero, zero_add, e]

/-- A unitary on `ℂ^(α ⊕ γ)` whose last columns lie in a subspace of large enough dimension. -/
theorem exists_unitary_colsA (W : Submodule ℂ (α ⊕ γ → ℂ))
    (hW : Fintype.card γ ≤ Module.finrank ℂ W) :
    ∃ U : Matrix (α ⊕ γ) (α ⊕ γ) ℂ, Uᴴ * U = 1 ∧
      ∀ g, (fun i => U i (Sum.inr g)) ∈ W := by
  classical
  let ι := α ⊕ γ
  let eL : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let W' : Submodule ℂ (EuclideanSpace ℂ ι) := W.map (eL.symm : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ι)
  have hW' : Module.finrank ℂ W' = Module.finrank ℂ W := LinearEquiv.finrank_map_eq eL.symm W
  let b := stdOrthonormalBasis ℂ W'
  have hcard : Fintype.card γ ≤ Fintype.card (Fin (Module.finrank ℂ W')) := by
    rw [Fintype.card_fin, hW']; exact hW
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let u : γ → EuclideanSpace ℂ ι := fun g => (b (emb g) : EuclideanSpace ℂ ι)
  have hu : Orthonormal ℂ u :=
    (b.orthonormal.comp emb emb.injective).comp_linearIsometry W'.subtypeₗᵢ
  let v : ι → EuclideanSpace ℂ ι := Sum.elim (fun _ => 0) u
  have hon : Orthonormal ℂ ((Set.range (Sum.inr : γ → ι)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, g, rfl⟩ ⟨k, g', rfl⟩
    have := orthonormal_iff_ite.mp hu g g'
    simp only [Set.domRestrict_apply, v, Sum.elim_inr]
    rw [this]
    by_cases h : g = g'
    · simp [h]
    · have hne : ¬ ((⟨Sum.inr g, ⟨g, rfl⟩⟩ : Set.range (Sum.inr : γ → ι)) =
          ⟨Sum.inr g', ⟨g', rfl⟩⟩) := by
        intro he
        exact h (Sum.inr_injective (congrArg Subtype.val he))
      rw [if_neg h, if_neg hne]
  obtain ⟨b', hb'⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp [ι])
  refine ⟨Matrix.of fun i k => b' k i, ?_, ?_⟩
  · ext k l
    have := orthonormal_iff_ite.mp b'.orthonormal k l
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [Matrix.one_apply, ← this]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [mul_comm]
  · intro g
    have h1 : b' (Sum.inr g) = u g := hb' (Sum.inr g) ⟨g, rfl⟩
    have h2 : u g ∈ W' := (b (emb g)).2
    obtain ⟨w, hw, hwu⟩ := h2
    have : (fun i => (Matrix.of fun i k => b' k i) i (Sum.inr g)) = w := by
      funext i
      simp only [Matrix.of_apply, h1, ← hwu]
      rfl
    rw [this]
    exact hw

end RankK
