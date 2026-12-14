import RankK.LemmaA
import RankK.Main

/-!
# Two stronger bounds for many matrices

* `exists_scalar_compression_gap`: `δ < k`, `m ≥ δ²` and `n ≥ k (m + 1) - δ` give a rank-`k`
  scalar compression.
* `exists_scalar_compression_B`: the case `δ = k - 1`, that is `m ≥ (k - 1)²` and `n ≥ k m + 1`.
* `exists_scalar_compression_C`: `m ≥ k²` and `n ≥ k m` give a rank-`k` scalar compression.

In terms of the operator system dimension `D = m + 1` these read `n ≥ k D - δ` for `D ≥ δ² + 1`
and `k > δ`, and `n ≥ k D - k` for `D ≥ k² + 1`.
-/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RankK


variable {n m : ℕ} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-! ### Rectangular unitaries (change of index type) -/

theorem trace_conjR {U : Matrix κ ι ℂ} (hU : U * Uᴴ = 1) (M : Matrix κ κ ℂ) :
    trace (Uᴴ * M * U) = trace M := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem Nk_conjR (hc : Fintype.card ι = Fintype.card κ) {U : Matrix κ ι ℂ} (hU : U * Uᴴ = 1)
    (M : Matrix κ κ ℂ) : Nk (Uᴴ * M * U) = Nk M := by
  have e : Uᴴ * M * U * (Uᴴ * M * U) = Uᴴ * (M * M) * U := by
    calc Uᴴ * M * U * (Uᴴ * M * U) = Uᴴ * M * (U * Uᴴ) * M * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * (M * M) * U := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold Nk
  rw [e, trace_conjR hU, trace_conjR hU, hc]

theorem tl_conjR (hc : Fintype.card ι = Fintype.card κ) {U : Matrix κ ι ℂ} (hU' : Uᴴ * U = 1)
    (hU : U * Uᴴ = 1) (M : Matrix κ κ ℂ) : tl (Uᴴ * M * U) = Uᴴ * tl M * U := by
  unfold tl
  rw [trace_conjR hU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hU', hc]

theorem obj_mul_unitaryR (hc : Fintype.card ι = Fintype.card κ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) κ ℂ)
    {U : Matrix κ ι ℂ} (hU : U * Uᴴ = 1) : obj A (X * U) = obj A X := by
  unfold obj
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (X * U)ᴴ * A j * (X * U) = Uᴴ * (Xᴴ * A j * X) * U by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], Nk_conjR hc hU]

/-- A unitary `ℂ^(α ⊕ γ) → ℂ^κ` whose last columns lie in a given subspace. -/
theorem exists_unitary_rect {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (hc : Fintype.card (α ⊕ γ) = Fintype.card κ) (W : Submodule ℂ (κ → ℂ))
    (hW : Fintype.card γ ≤ Module.finrank ℂ W) :
    ∃ U : Matrix κ (α ⊕ γ) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ g, (fun i => U i (Sum.inr g)) ∈ W := by
  classical
  let eL : EuclideanSpace ℂ κ ≃ₗ[ℂ] (κ → ℂ) := WithLp.linearEquiv 2 ℂ (κ → ℂ)
  let W' : Submodule ℂ (EuclideanSpace ℂ κ) := W.map (eL.symm : (κ → ℂ) →ₗ[ℂ] EuclideanSpace ℂ κ)
  have hW' : Module.finrank ℂ W' = Module.finrank ℂ W := LinearEquiv.finrank_map_eq eL.symm W
  let b := stdOrthonormalBasis ℂ W'
  have hcard : Fintype.card γ ≤ Fintype.card (Fin (Module.finrank ℂ W')) := by
    rw [Fintype.card_fin, hW']; exact hW
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let u : γ → EuclideanSpace ℂ κ := fun g => (b (emb g) : EuclideanSpace ℂ κ)
  have hu : Orthonormal ℂ u :=
    (b.orthonormal.comp emb emb.injective).comp_linearIsometry W'.subtypeₗᵢ
  let v : α ⊕ γ → EuclideanSpace ℂ κ := Sum.elim (fun _ => 0) u
  have hon : Orthonormal ℂ ((Set.range (Sum.inr : γ → α ⊕ γ)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, g, rfl⟩ ⟨k, g', rfl⟩
    have := orthonormal_iff_ite.mp hu g g'
    simp only [Set.domRestrict_apply, v, Sum.elim_inr]
    rw [this]
    by_cases h : g = g'
    · simp [h]
    · have hne : ¬ ((⟨Sum.inr g, ⟨g, rfl⟩⟩ : Set.range (Sum.inr : γ → α ⊕ γ)) =
          ⟨Sum.inr g', ⟨g', rfl⟩⟩) := by
        intro he
        exact h (Sum.inr_injective (congrArg Subtype.val he))
      rw [if_neg h, if_neg hne]
  obtain ⟨b', hb'⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace]; exact hc.symm)
  have hU' : (Matrix.of fun (i : κ) (k : α ⊕ γ) => b' k i)ᴴ *
      (Matrix.of fun (i : κ) (k : α ⊕ γ) => b' k i) = 1 := by
    ext k l
    have := orthonormal_iff_ite.mp b'.orthonormal k l
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [Matrix.one_apply, ← this]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [mul_comm]
  refine ⟨Matrix.of fun i k => b' k i, hU', ?_, ?_⟩
  · exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).mp hU'
  · intro g
    have h1 : b' (Sum.inr g) = u g := hb' (Sum.inr g) ⟨g, rfl⟩
    have h2 : u g ∈ W' := (b (emb g)).2
    obtain ⟨w, hw, hwu⟩ := h2
    have : (fun i => (Matrix.of fun (i : κ) (k : α ⊕ γ) => b' k i) i (Sum.inr g)) = w := by
      funext i
      simp only [Matrix.of_apply, h1, ← hwu]
      rfl
    rw [this]
    exact hw

/-! ### The normal form adapted to the full common kernel -/

/-- At a minimizer with positive loss whose traceless compressions have a common kernel of
dimension `c`, there is another minimizer `[Q, x]` with `x` of `c` columns spanning that kernel. -/
theorem exists_adapted [Nonempty κ] (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) κ ℂ) (hX : Xᴴ * X = 1)
    (hmin : ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X')
    (hpos : 0 < obj A X) (p c : ℕ) (hpc : p + c = Fintype.card κ)
    (hc : Module.finrank ℂ (comKer fun j => tl (M0 A X j)) = c) :
    ∃ (Q : Matrix (Fin n) (Fin p) ℂ) (x : Matrix (Fin n) (Fin c) ℂ),
      (fromCols Q x)ᴴ * fromCols Q x = 1 ∧
      (∀ X' : Matrix (Fin n) (Fin p ⊕ Fin c) ℂ, X'ᴴ * X' = 1 →
        obj A (fromCols Q x) ≤ obj A X') ∧
      0 < obj A (fromCols Q x) ∧
      (∀ j g, tl (M0 A (fromCols Q x) j) *ᵥ Pi.single (Sum.inr g) 1 = 0) ∧
      (∀ v : Fin p ⊕ Fin c → ℂ, (∀ j, tl (M0 A (fromCols Q x) j) *ᵥ v = 0) →
        ∀ a, v (Sum.inl a) = 0) := by
  classical
  have hcard : Fintype.card (Fin p ⊕ Fin c) = Fintype.card κ := by
    simp [Fintype.card_sum, hpc]
  set W := comKer fun j => tl (M0 A X j) with hWdef
  obtain ⟨U, hU', hU, hUW⟩ := exists_unitary_rect (α := Fin p) (γ := Fin c) hcard W
    (by rw [Fintype.card_fin, hc])
  set X' := X * U with hX'
  have hX'u : X'ᴴ * X' = 1 := by
    rw [hX', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX,
      Matrix.one_mul, hU']
  have hobj' : obj A X' = obj A X := obj_mul_unitaryR hcard A X hU
  have hmin' : ∀ X'' : Matrix (Fin n) (Fin p ⊕ Fin c) ℂ, X''ᴴ * X'' = 1 →
      obj A X' ≤ obj A X'' := by
    intro X'' hX''
    have h1 : (X'' * Uᴴ)ᴴ * (X'' * Uᴴ) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc X''ᴴ, hX'', Matrix.one_mul, hU]
    have h2 : obj A (X'' * Uᴴ) = obj A X'' :=
      obj_mul_unitaryR hcard.symm A X'' (U := Uᴴ)
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hU')
    rw [hobj', ← h2]
    exact hmin _ h1
  have hconj : ∀ j, tl (M0 A X' j) = Uᴴ * tl (M0 A X j) * U := by
    intro j
    have e : M0 A X' j = Uᴴ * M0 A X j * U := by
      simp only [M0, hX', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e, tl_conjR hcard hU' hU]
  have hT : ∀ j g, tl (M0 A X' j) *ᵥ Pi.single (Sum.inr g) 1 = 0 := by
    intro j g
    have hcol : U *ᵥ Pi.single (Sum.inr g) 1 = fun i => U i (Sum.inr g) := by
      rw [Matrix.mulVec_single_one]; rfl
    have hv := mem_comKer.mp (hUW g) j
    rw [hconj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol, hv, Matrix.mulVec_zero]
  -- the last columns of `U` span `W`
  let G : (Fin c → ℂ) →ₗ[ℂ] (κ → ℂ) :=
    U.mulVecLin.comp (LinearMap.pi fun i : Fin p ⊕ Fin c =>
      Sum.elim (fun _ => (0 : (Fin c → ℂ) →ₗ[ℂ] ℂ)) (fun g => LinearMap.proj g) i)
  have hG : ∀ lam : Fin c → ℂ, G lam = U *ᵥ (Sum.elim (0 : Fin p → ℂ) lam) := by
    intro lam
    show U *ᵥ _ = U *ᵥ _
    congr 1
    funext i
    rcases i with a | g <;> simp
  have hGinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro lam hlam
    rw [hG] at hlam
    have h1 : Uᴴ *ᵥ (U *ᵥ (Sum.elim (0 : Fin p → ℂ) lam)) = 0 := by
      rw [hlam, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec] at h1
    funext g
    have := congrFun h1 (Sum.inr g)
    simpa using this
  have hGW : LinearMap.range G ≤ W := by
    rintro _ ⟨lam, rfl⟩
    rw [hG]
    have e : U *ᵥ (Sum.elim (0 : Fin p → ℂ) lam) =
        ∑ g, lam g • (fun i => U i (Sum.inr g)) := by
      funext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
    rw [e]
    exact W.sum_mem fun g _ => W.smul_mem _ (hUW g)
  have hGeq : LinearMap.range G = W := by
    apply Submodule.eq_of_le_of_finrank_le hGW
    rw [LinearMap.finrank_range_of_inj hGinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, hc]
  have hfull : ∀ v : Fin p ⊕ Fin c → ℂ, (∀ j, tl (M0 A X' j) *ᵥ v = 0) →
      ∀ a, v (Sum.inl a) = 0 := by
    intro v hv a
    have hUv : U *ᵥ v ∈ W := by
      rw [hWdef, mem_comKer]
      intro j
      have h1 := hv j
      rw [hconj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
      have h2 : U *ᵥ (Uᴴ *ᵥ (tl (M0 A X j) *ᵥ (U *ᵥ v))) = 0 := by
        rw [h1, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at h2
    rw [← hGeq] at hUv
    obtain ⟨lam, hlam⟩ := hUv
    rw [hG] at hlam
    have h3 : Uᴴ *ᵥ (U *ᵥ (Sum.elim (0 : Fin p → ℂ) lam)) = Uᴴ *ᵥ (U *ᵥ v) := by rw [hlam]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec,
      Matrix.one_mulVec] at h3
    rw [← h3]
    rfl
  have hX'eq : X' = fromCols X'.toCols₁ X'.toCols₂ := (fromCols_toCols X').symm
  refine ⟨X'.toCols₁, X'.toCols₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hX'eq]; exact hX'u
  · rw [← hX'eq]; exact hmin'
  · rw [← hX'eq, hobj']; exact hpos
  · rw [← hX'eq]; exact hT
  · rw [← hX'eq]; exact hfull

/-! ### The two theorems -/

/-- **Theorem B (general form).** Let `δ < k` and `m ≥ δ²`. Any `m` Hermitian `n × n` matrices
with `n ≥ k (m + 1) - δ` have a common rank-`k` isometry with scalar compressions. -/
theorem exists_scalar_compression_gap (k δ : ℕ) (hδ : δ < k)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j)ᴴ = A j)
    (hm : δ * δ ≤ m) (hn : k * (m + 1) ≤ n + δ) :
    ∃ X : Matrix (Fin n) (Fin k) ℂ, Xᴴ * X = 1 ∧ ∀ j, ∃ c : ℂ, Xᴴ * A j * X = c • 1 := by
  classical
  have hk : 1 ≤ k := by omega
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkm : k * (m + 1) = k * m + k := by ring
  have hkn : Fintype.card (Fin k) ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have : δ = 0 := by
        by_contra h
        have : 1 ≤ δ := Nat.one_le_iff_ne_zero.mpr h
        nlinarith
      omega
    · have : k ≤ k * m := Nat.le_mul_of_pos_right k h0
      omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hkn
  obtain ⟨X, hX, hmin⟩ := exists_minimizer A emb
  by_contra hcon
  have hpos : 0 < obj A X := by
    apply obj_pos A hA X
    by_contra h
    push Not at h
    exact hcon ⟨X, hX, h⟩
  have hdim := dim_bound A hA X hX hmin hpos
  rw [Fintype.card_fin] at hdim
  set c := Module.finrank ℂ (comKer fun j => tl (M0 A X j)) with hc
  have hcle : c ≤ k := by
    have := Submodule.finrank_le (comKer fun j => tl (M0 A X j))
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  obtain ⟨p, hp⟩ : ∃ p, p + c = k := ⟨k - c, by omega⟩
  obtain ⟨Q, x, hX', hmin', hpos', hT, hfull⟩ :=
    exists_adapted A X hX hmin hpos p c (by rw [Fintype.card_fin]; exact hp) hc.symm
  have hmk : m * k = k * m := Nat.mul_comm _ _
  have hc1 : 1 ≤ c := by omega
  haveI : Nonempty (Fin p ⊕ Fin c) := ⟨Sum.inr ⟨0, hc1⟩⟩
  refine lemmaB A hA Q x hX' hmin' hpos' hT hfull ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [hp]
  have hpδ : p ≤ δ := by omega
  have h1 : p * c * δ ≤ c * m := by
    calc p * c * δ ≤ δ * c * δ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpδ)
      _ = c * (δ * δ) := by ring
      _ ≤ c * m := Nat.mul_le_mul_left _ hm
  have h2 : p * c * (k * (m + 1)) ≤ p * c * (n + δ) := Nat.mul_le_mul_left _ hn
  have e1 : p * c * ((m + 1) * k) = p * c * (k * (m + 1)) := by ring
  have e2 : m * p + c * m = k * m := by rw [← hp]; ring
  have e3 : p * c * (n + δ) = p * c * n + p * c * δ := by ring
  rw [e1]
  omega

/-- **Theorem B.** For `k ≥ 1`, `m ≥ (k - 1)²` and `n ≥ k m + 1`, any `m` Hermitian `n × n`
matrices have a common rank-`k` isometry with scalar compressions. -/
theorem exists_scalar_compression_B (k : ℕ) (hk : 1 ≤ k)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j)ᴴ = A j)
    (hm : (k - 1) * (k - 1) ≤ m) (hn : k * m + 1 ≤ n) :
    ∃ X : Matrix (Fin n) (Fin k) ℂ, Xᴴ * X = 1 ∧ ∀ j, ∃ c : ℂ, Xᴴ * A j * X = c • 1 := by
  refine exists_scalar_compression_gap k (k - 1) (by omega) A hA hm ?_
  have : k * (m + 1) = k * m + k := by ring
  omega

/-- **Theorem C.** For `k ≥ 1`, `m ≥ k²` and `n ≥ k m`, any `m` Hermitian `n × n` matrices have a
common rank-`k` isometry with scalar compressions. -/
theorem exists_scalar_compression_C (k : ℕ) (hk : 1 ≤ k)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j)ᴴ = A j)
    (hm : k * k ≤ m) (hn : k * m ≤ n) :
    ∃ X : Matrix (Fin n) (Fin k) ℂ, Xᴴ * X = 1 ∧ ∀ j, ∃ c : ℂ, Xᴴ * A j * X = c • 1 := by
  classical
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hm1 : 1 ≤ m := le_trans (Nat.mul_le_mul hk hk) hm
  have hkn : Fintype.card (Fin k) ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    nlinarith
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hkn
  obtain ⟨X, hX, hmin⟩ := exists_minimizer A emb
  by_contra hcon
  have hpos : 0 < obj A X := by
    apply obj_pos A hA X
    by_contra h
    push Not at h
    exact hcon ⟨X, hX, h⟩
  set c := Module.finrank ℂ (comKer fun j => tl (M0 A X j)) with hc
  rcases Nat.eq_zero_or_pos c with hc0 | hc1
  · -- no common kernel: the traceless parts are linearly dependent over `ℝ`
    have hker : comKer (fun j => tl (M0 A X j)) = ⊥ := Submodule.finrank_eq_zero.mp hc0
    obtain ⟨a, ha, hdep⟩ := exists_real_dep (fun j => tl (M0 A X j))
      (fun j => tl_herm (compress_herm (hA j) X)) (fun j => trace_tl _)
      (by rw [Fintype.card_fin]; exact hm)
    exact lemmaA A hA X hX hmin hpos hker a ha hdep
      (by rw [Fintype.card_fin, mul_comm]; exact hn)
  · have hcle : c ≤ k := by
      have := Submodule.finrank_le (comKer fun j => tl (M0 A X j))
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    obtain ⟨p, hp⟩ : ∃ p, p + c = k := ⟨k - c, by omega⟩
    obtain ⟨Q, x, hX', hmin', hpos', hT, hfull⟩ :=
      exists_adapted A X hX hmin hpos p c (by rw [Fintype.card_fin]; exact hp) hc.symm
    haveI : Nonempty (Fin p ⊕ Fin c) := ⟨Sum.inr ⟨0, hc1⟩⟩
    refine lemmaB A hA Q x hX' hmin' hpos' hT hfull ?_
    simp only [Fintype.card_sum, Fintype.card_fin]
    rw [hp]
    have hpk : p + 1 ≤ k := by omega
    have h0 : p * k + k ≤ k * k := by
      calc p * k + k = (p + 1) * k := by ring
        _ ≤ k * k := Nat.mul_le_mul_right _ hpk
    have h1 : p * k + 1 ≤ m := by omega
    have h2 : c * (p * k + 1) ≤ c * m := Nat.mul_le_mul_left _ h1
    have h3 : p * c * (k * m) ≤ p * c * n := Nat.mul_le_mul_left _ hn
    have e1 : p * c * ((m + 1) * k) = p * c * (k * m) + c * (p * k) := by ring
    have e2 : m * p + c * m = k * m := by rw [← hp]; ring
    rw [e1]
    nlinarith

end RankK
