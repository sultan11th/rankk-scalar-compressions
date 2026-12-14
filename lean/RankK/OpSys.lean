import Mathlib

/-!
# Operator systems and rank-`k` projections

An operator system is a linear subspace of `Mₙ(ℂ)` that contains the identity and is closed under
the adjoint. `exists_herm_family` produces a family of Hermitian matrices, as many as the dimension
of the traceless part, that spans the traceless part.
-/

open Matrix

namespace RankK

variable {n : ℕ}

/-- Operator systems in `Mₙ(ℂ)`. -/
structure IsOperatorSystem (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop where
  one_mem : 1 ∈ V
  star_mem : ∀ X ∈ V, Xᴴ ∈ V

/-- Orthogonal projections of rank `k`. -/
def IsRankProj (k : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P ∧ P.rank = k

/-- The traceless elements of a subspace. -/
def tracelessPart (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | X ∈ V ∧ trace X = 0}
  add_mem' := by
    intro X Y hX hY
    exact ⟨V.add_mem hX.1 hY.1, by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨V.zero_mem, Matrix.trace_zero _ _⟩
  smul_mem' := by
    intro c X hX
    exact ⟨V.smul_mem c hX.1, by rw [Matrix.trace_smul, hX.2, smul_zero]⟩

theorem mem_tracelessPart {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    {X : Matrix (Fin n) (Fin n) ℂ} : X ∈ tracelessPart V ↔ X ∈ V ∧ trace X = 0 := Iff.rfl

theorem tracelessPart_le (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : tracelessPart V ≤ V :=
  fun _ h => h.1

/-- The traceless part of an operator system of dimension `d + 1` lies in the span of `d`
Hermitian matrices. -/
theorem exists_herm_family {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} (hV : IsOperatorSystem V) :
    ∃ A : Fin (Module.finrank ℂ (tracelessPart V)) → Matrix (Fin n) (Fin n) ℂ,
      (∀ j, (A j)ᴴ = A j) ∧ tracelessPart V ≤ Submodule.span ℂ (Set.range A) := by
  classical
  set W := tracelessPart V with hW
  let S : Set (Matrix (Fin n) (Fin n) ℂ) := {X | X ∈ W ∧ Xᴴ = X}
  have hstar : ∀ X ∈ W, Xᴴ ∈ W := fun X hX =>
    ⟨hV.star_mem X hX.1, by rw [Matrix.trace_conjTranspose, hX.2, star_zero]⟩
  have hS : Submodule.span ℂ S = W := by
    apply le_antisymm
    · exact Submodule.span_le.mpr fun X hX => hX.1
    · intro X hX
      have h1 : (1 / 2 : ℂ) • (X + Xᴴ) ∈ S := by
        refine ⟨W.smul_mem _ (W.add_mem hX (hstar X hX)), ?_⟩
        have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, hs, add_comm]
      have h2 : (-Complex.I / 2 : ℂ) • (X - Xᴴ) ∈ S := by
        refine ⟨W.smul_mem _ (W.sub_mem hX (hstar X hX)), ?_⟩
        have hs : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by simp
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, hs]
        module
      have e : X = (1 / 2 : ℂ) • (X + Xᴴ) + Complex.I • ((-Complex.I / 2 : ℂ) • (X - Xᴴ)) := by
        have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
          rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
        rw [smul_smul, hI]
        module
      rw [e]
      exact Submodule.add_mem _ (Submodule.subset_span h1)
        (Submodule.smul_mem _ _ (Submodule.subset_span h2))
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℂ S
  have hfin : b.Finite := hbli.setFinite
  letI : Fintype b := hfin.fintype
  have hcard : Fintype.card b = Module.finrank ℂ W := by
    have hc := finrank_span_eq_card hbli
    rw [Subtype.range_coe, hbspan, hS] at hc
    exact hc.symm
  let e := (Fintype.equivFinOfCardEq hcard).symm
  have hrange : Set.range (fun j => (e j : Matrix (Fin n) (Fin n) ℂ)) = b := by
    ext X
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).2
    · intro hX
      exact ⟨e.symm ⟨X, hX⟩, by simp⟩
  refine ⟨fun j => (e j : Matrix (Fin n) (Fin n) ℂ), fun j => (hbS (e j).2).2, ?_⟩
  rw [hrange, hbspan, hS]

end RankK
