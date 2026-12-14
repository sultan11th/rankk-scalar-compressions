import RankK.Minimizer

/-!
# The common kernel of the traceless parts, for frames of any size

* `dim_bound`: at a minimizer with positive loss, `n ≤ m k + dim W`, where `W` is the common kernel
  of the traceless compressions `Tⱼ`.
* `no_common_orth_mat`: the rotation lemma for several columns at once.
* `exists_unitary_cols`: a unitary on `ℂ^(2 ⊕ γ)` whose last `|γ|` columns lie in a given subspace
  of dimension at least `|γ|`.
-/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RankK


variable {n m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The common kernel of a family of square matrices. -/
noncomputable def comKer (T : Fin m → Matrix κ κ ℂ) : Submodule ℂ (κ → ℂ) :=
  ⨅ j, LinearMap.ker (T j).mulVecLin

theorem mem_comKer {T : Fin m → Matrix κ κ ℂ} {v : κ → ℂ} :
    v ∈ comKer T ↔ ∀ j, T j *ᵥ v = 0 := by
  simp [comKer, Submodule.mem_iInf]

/-- The rotation lemma for a matrix of columns. -/
theorem no_common_orth_mat [Nonempty κ] {γ : Type} [Fintype γ] [DecidableEq γ]
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j)ᴴ = A j) (X : Matrix (Fin n) κ ℂ) (hX : Xᴴ * X = 1)
    (hmin : ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X')
    (hpos : 0 < obj A X) (Y : Matrix (Fin n) γ ℂ) (h1 : Xᴴ * Y = 0)
    (h2 : ∀ j, Xᴴ * A j * Y = 0) : Y = 0 := by
  ext i g
  have h := no_common_orth A hA X hX hmin hpos (Y * (ea g)ᴴ)
    (by rw [← Matrix.mul_assoc, h1, Matrix.zero_mul])
    (fun j => by rw [← Matrix.mul_assoc, h2, Matrix.zero_mul])
  have := congrFun (congrFun h i) 0
  simpa [Matrix.mul_apply, ea] using this

/-- **The rank bound.** At a minimizer with positive loss, `n ≤ m k + dim W`. -/
theorem dim_bound [Nonempty κ] (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j)ᴴ = A j) (X : Matrix (Fin n) κ ℂ) (hX : Xᴴ * X = 1)
    (hmin : ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X')
    (hpos : 0 < obj A X) :
    n ≤ m * Fintype.card κ + Module.finrank ℂ (comKer fun j => tl (M0 A X j)) := by
  classical
  set T : Fin m → Matrix κ κ ℂ := fun j => tl (M0 A X j) with hTdef
  have hT : ∀ j, (T j)ᴴ = T j := fun j => tl_herm (compress_herm (hA j) X)
  set V := ∑ j, A j * X * T j with hV
  set S := Xᴴ * V with hS
  have hstat : V = X * S := stationary A hA X hX hmin
  let Bm : Matrix κ (Option (Fin m) × κ) ℂ := Matrix.of fun c p =>
    Option.elim p.1 (-(Sᴴ c p.2)) (fun j => T j c p.2)
  let L : (Fin n → ℂ) →ₗ[ℂ] (Option (Fin m) × κ → ℂ) :=
    { toFun := fun y p => Option.elim p.1 ((Xᴴ *ᵥ y) p.2) (fun j => ((Xᴴ * A j) *ᵥ y) p.2)
      map_add' := fun y z => by
        funext p; rcases p with ⟨_ | j, b⟩ <;> simp [Matrix.mulVec_add]
      map_smul' := fun c y => by
        funext p; rcases p with ⟨_ | j, b⟩ <;> simp [Matrix.mulVec_smul] }
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h0 : Xᴴ *ᵥ y = 0 := by
      funext b; have := congrFun hy (none, b); simpa [L] using this
    have hj : ∀ j, (Xᴴ * A j) *ᵥ y = 0 := by
      intro j; funext b; have := congrFun hy (some j, b); simpa [L] using this
    have hcol := no_common_orth A hA X hX hmin hpos (Matrix.replicateCol (Fin 1) y)
      (by rw [← Matrix.replicateCol_mulVec, h0]; simp)
      (fun j => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, ← Matrix.replicateCol_mulVec, hj];
                   simp)
    exact (Matrix.replicateCol_eq_zero y).mp hcol
  have hBL : ∀ y, Bm *ᵥ (L y) = 0 := by
    intro y
    have hmat : -(Sᴴ * Xᴴ) + ∑ j, T j * (Xᴴ * A j) = 0 := by
      have e : (V - X * S)ᴴ = -(Sᴴ * Xᴴ) + ∑ j, T j * (Xᴴ * A j) := by
        rw [hV, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
        simp only [Matrix.conjTranspose_mul, hT, hA, Matrix.mul_assoc]
        abel
      rw [← e, ← hstat, sub_self, Matrix.conjTranspose_zero]
    funext c
    have e2 : (Bm *ᵥ L y) c = (-(Sᴴ) *ᵥ (Xᴴ *ᵥ y)) c + ∑ j, (T j *ᵥ ((Xᴴ * A j) *ᵥ y)) c := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Bm, L,
        Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk, Option.elim, Matrix.neg_apply]
    have e3 : (-(Sᴴ) *ᵥ (Xᴴ *ᵥ y)) + ∑ j, (T j *ᵥ ((Xᴴ * A j) *ᵥ y)) =
        (-(Sᴴ * Xᴴ) + ∑ j, T j * (Xᴴ * A j)) *ᵥ y := by
      rw [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mul]
      simp only [Matrix.mulVec_mulVec]
    rw [e2, ← Finset.sum_apply, ← Pi.add_apply, e3, hmat, Matrix.zero_mulVec]
  -- the kernel of `B` lies in the common kernel
  have hker : LinearMap.ker (Bmᴴ).mulVecLin ≤ comKer T := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    rw [mem_comKer]
    intro j
    funext b
    have := congrFun hv (some j, b)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Bm,
      Matrix.of_apply, Option.elim, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := congrFun (congrFun (hT j) b) c
    rw [Matrix.conjTranspose_apply] at this
    rw [this]
  have hk1 := Submodule.finrank_mono hker
  have hk2 := LinearMap.finrank_range_add_finrank_ker (Bmᴴ).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hk2
  have hrankB : Module.finrank ℂ (LinearMap.range Bm.mulVecLin) =
      Module.finrank ℂ (LinearMap.range (Bmᴴ).mulVecLin) := by
    have := Matrix.rank_conjTranspose Bm
    exact this.symm
  have hrange : LinearMap.range L ≤ LinearMap.ker Bm.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hBL y
  have h1 : Module.finrank ℂ (LinearMap.range L) = n := by
    rw [LinearMap.finrank_range_of_inj hLinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have h2 := Submodule.finrank_mono hrange
  have h3 := LinearMap.finrank_range_add_finrank_ker Bm.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin] at h3
  rw [h1] at h2
  have h4 : (m + 1) * Fintype.card κ = m * Fintype.card κ + Fintype.card κ := by ring
  omega

/-- A unitary whose last columns lie in a subspace of large enough dimension. -/
theorem exists_unitary_cols {γ : Type} [Fintype γ] [DecidableEq γ]
    (W : Submodule ℂ (Fin 2 ⊕ γ → ℂ)) (hW : Fintype.card γ ≤ Module.finrank ℂ W) :
    ∃ U : Matrix (Fin 2 ⊕ γ) (Fin 2 ⊕ γ) ℂ, Uᴴ * U = 1 ∧
      ∀ g, (fun i => U i (Sum.inr g)) ∈ W := by
  classical
  let ι := Fin 2 ⊕ γ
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
    · have hne : ¬ ((⟨Sum.inr g, ⟨g, rfl⟩⟩ : Set.range (Sum.inr : γ → ι)) = ⟨Sum.inr g', ⟨g', rfl⟩⟩) := by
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
