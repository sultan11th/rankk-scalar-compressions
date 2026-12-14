import RankK.Blocks

/-!
# Lemma B: a rank-one direction with a lifted correction

Frames `X = [Q, x]` with columns indexed by `α ⊕ γ`, decoupled as before (`Tⱼ = Kⱼ ⊕ 0`).
Let `L y = (X† y, X† Aⱼ y)`. By the rotation lemma `L` is injective, so its range has codimension
`δ = (m + 1) k - n`. We look for `y ≠ 0` with `X† y = 0`, `Q† Aⱼ y = 0`, and such that for every
`a ∈ α` and `i ∈ γ` the vector `τ_{a,i}(y)` lies in the range of `L`. These are
`k + p m + p c δ` complex-linear conditions on the conjugate of `y`. The lifts `z_a` then give
directions `Z_a = [y e_a†, z_a]` with vanishing first variation, and the second variations sum to
`-2 ‖y‖² · loss < 0`.
-/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RankK


variable {n m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `y ↦ (X† y, X† Aⱼ y)`. -/
noncomputable def Lmap (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) κ ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Option (Fin m) × κ → ℂ) :=
  { toFun := fun y p => Option.elim p.1 ((Xᴴ *ᵥ y) p.2) (fun j => ((Xᴴ * A j) *ᵥ y) p.2)
    map_add' := fun y z => by
      funext p; rcases p with ⟨_ | j, b⟩ <;> simp [Matrix.mulVec_add]
    map_smul' := fun c y => by
      funext p; rcases p with ⟨_ | j, b⟩ <;> simp [Matrix.mulVec_smul] }

theorem Lmap_none (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) κ ℂ)
    (y : Fin n → ℂ) (b : κ) : Lmap A X y (none, b) = (Xᴴ *ᵥ y) b := rfl

theorem Lmap_some (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) κ ℂ)
    (y : Fin n → ℂ) (j : Fin m) (b : κ) : Lmap A X y (some j, b) = ((Xᴴ * A j) *ᵥ y) b := rfl

theorem Lmap_injective [Nonempty κ] (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j)ᴴ = A j) (X : Matrix (Fin n) κ ℂ) (hX : Xᴴ * X = 1)
    (hmin : ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X')
    (hpos : 0 < obj A X) : Function.Injective (Lmap A X) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have h0 : Xᴴ *ᵥ y = 0 := by
    funext b; have := congrFun hy (none, b); rwa [Lmap_none] at this
  have hj : ∀ j, (Xᴴ * A j) *ᵥ y = 0 := by
    intro j; funext b; have := congrFun hy (some j, b); rwa [Lmap_some] at this
  have hcol := no_common_orth A hA X hX hmin hpos (Matrix.replicateCol (Fin 1) y)
    (by rw [← Matrix.replicateCol_mulVec, h0]; simp)
    (fun j => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, ← Matrix.replicateCol_mulVec, hj];
                 simp)
  exact (Matrix.replicateCol_eq_zero y).mp hcol

/-- The stationarity relations, as a matrix annihilating the range of `Lmap`. -/
noncomputable def Bmat (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) κ ℂ) :
    Matrix κ (Option (Fin m) × κ) ℂ :=
  Matrix.of fun c p => Option.elim p.1
    (-((Xᴴ * ∑ j, A j * X * tl (M0 A X j))ᴴ c p.2)) (fun j => tl (M0 A X j) c p.2)

theorem Bmat_Lmap [Nonempty κ] (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j)ᴴ = A j) (X : Matrix (Fin n) κ ℂ) (hX : Xᴴ * X = 1)
    (hmin : ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X')
    (y : Fin n → ℂ) : Bmat A X *ᵥ Lmap A X y = 0 := by
  classical
  set T : Fin m → Matrix κ κ ℂ := fun j => tl (M0 A X j) with hTdef
  have hT : ∀ j, (T j)ᴴ = T j := fun j => tl_herm (compress_herm (hA j) X)
  set V := ∑ j, A j * X * T j with hV
  set S := Xᴴ * V with hS
  have hstat : V = X * S := stationary A hA X hX hmin
  have hmat : -(Sᴴ * Xᴴ) + ∑ j, T j * (Xᴴ * A j) = 0 := by
    have e : (V - X * S)ᴴ = -(Sᴴ * Xᴴ) + ∑ j, T j * (Xᴴ * A j) := by
      rw [hV, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
      simp only [Matrix.conjTranspose_mul, hT, hA, Matrix.mul_assoc]
      abel
    rw [← e, ← hstat, sub_self, Matrix.conjTranspose_zero]
  funext c
  have e2 : (Bmat A X *ᵥ Lmap A X y) c =
      (-(Sᴴ) *ᵥ (Xᴴ *ᵥ y)) c + ∑ j, (T j *ᵥ ((Xᴴ * A j) *ᵥ y)) c := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Bmat, Lmap,
      Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk, Option.elim, Matrix.neg_apply]
    rfl
  have e3 : (-(Sᴴ) *ᵥ (Xᴴ *ᵥ y)) + ∑ j, (T j *ᵥ ((Xᴴ * A j) *ᵥ y)) =
      (-(Sᴴ * Xᴴ) + ∑ j, T j * (Xᴴ * A j)) *ᵥ y := by
    rw [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mul]
    simp only [Matrix.mulVec_mulVec]
  rw [e2, ← Finset.sum_apply, ← Pi.add_apply, e3, hmat, Matrix.zero_mulVec]

theorem conj_dot (u η : Fin n → ℂ) (h : ∑ l, u l * η l = 0) :
    ∑ l, star (u l) * star (η l) = 0 := by
  have := congrArg star h
  simpa [star_sum] using this

theorem map_star_mulVec {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℂ) (η : Fin n → ℂ) :
    (M.map star) *ᵥ η = star (M *ᵥ star η) := by
  funext b
  simp [Matrix.mulVec, dotProduct, star_sum]

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

/-- The target vector `τ_{a,i}`: zero except in the slots `(j, a)`, where it is
`-∑ₗ ηₗ (Aⱼ x)ₗᵢ`. -/
noncomputable def τmap (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (x : Matrix (Fin n) γ ℂ)
    (a : α) (i : γ) : (Fin n → ℂ) →ₗ[ℂ] (Option (Fin m) × (α ⊕ γ) → ℂ) :=
  { toFun := fun η p => Option.elim p.1 0 (fun j =>
      Sum.elim (fun a' => if a' = a then -(∑ l, η l * (A j * x) l i) else 0) (fun _ => 0) p.2)
    map_add' := fun η η' => by
      funext p
      rcases p with ⟨_ | j, a' | g⟩ <;> simp
      split_ifs
      · simp [add_mul, Finset.sum_add_distrib]; ring
      · simp
    map_smul' := fun c η => by
      funext p
      rcases p with ⟨_ | j, a' | g⟩ <;> simp
      split_ifs
      · simp [mul_assoc, Finset.mul_sum]
      · simp }

/-- **Lemma B.** A decoupled minimizer with positive loss, in which the common kernel of the
traceless compressions is exactly the span of the last basis vectors, cannot exist when
`p m + p c ((m + 1) k - n) < n`. -/
theorem lemmaB [Nonempty (α ⊕ γ)] (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j)ᴴ = A j) (Q : Matrix (Fin n) α ℂ) (x : Matrix (Fin n) γ ℂ)
    (hX : (fromCols Q x)ᴴ * fromCols Q x = 1)
    (hmin : ∀ X' : Matrix (Fin n) (α ⊕ γ) ℂ, X'ᴴ * X' = 1 →
      obj A (fromCols Q x) ≤ obj A X')
    (hpos : 0 < obj A (fromCols Q x))
    (hT : ∀ j g, tl (M0 A (fromCols Q x) j) *ᵥ Pi.single (Sum.inr g) 1 = 0)
    (hfull : ∀ v : α ⊕ γ → ℂ, (∀ j, tl (M0 A (fromCols Q x) j) *ᵥ v = 0) →
      ∀ a, v (Sum.inl a) = 0)
    (hcount : m * Fintype.card α
        + Fintype.card α * Fintype.card γ * ((m + 1) * Fintype.card (α ⊕ γ))
        < n + Fintype.card α * Fintype.card γ * n) : False := by
  classical
  obtain ⟨hQ, hQx, hx⟩ := frame_partsA hX
  have hdec := fun j => decoupleA (hA j) (hT j)
  set X := fromCols Q x with hXdef
  have hXh : Xᴴ = fromRows Qᴴ xᴴ := conjTranspose_fromCols_eq_fromRows_conjTranspose Q x
  have hXA : ∀ j, Xᴴ * A j = fromRows (Qᴴ * A j) (xᴴ * A j) := fun j => by
    rw [hXh, fromRows_mul]
  let μ : Fin m → ℂ := fun j => trace (Xᴴ * A j * X) / (Fintype.card (α ⊕ γ) : ℂ)
  let K : Fin m → Matrix α α ℂ := fun j => Qᴴ * A j * Q - μ j • 1
  have htl : ∀ j, tl (M0 A X j) = fromBlocks (K j) 0 0 0 := fun j => (hdec j).2.2.2
  have hKt : ∀ j, trace (K j) = 0 := by
    intro j
    have := trace_tl (M0 A X j)
    rw [htl, trace_fromBlocks'] at this
    simpa using this
  have hKdef : ∀ j, Qᴴ * A j * Q = K j + μ j • 1 := fun j => by simp [K]
  have hobj : obj A X = ∑ j, (trace (K j * K j)).re := by
    unfold obj
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nk_eq_trace_tl_sq]
    change (trace (tl (M0 A X j) * tl (M0 A X j))).re = _
    rw [htl, fromBlocks_multiply, trace_fromBlocks']
    simp
  -- the range of `L` and its quotient
  let L := Lmap A X
  have hLinj : Function.Injective L := Lmap_injective A hA X hX hmin hpos
  let R : Submodule ℂ (Option (Fin m) × (α ⊕ γ) → ℂ) := LinearMap.range L
  have hR : Module.finrank ℂ R = n := by
    rw [LinearMap.finrank_range_of_inj hLinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hquot : Module.finrank ℂ ((Option (Fin m) × (α ⊕ γ) → ℂ) ⧸ R) + n =
      (m + 1) * Fintype.card (α ⊕ γ) := by
    have := Submodule.finrank_quotient_add_finrank R
    rw [hR, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_option,
      Fintype.card_fin] at this
    exact this
  -- (B1): `y ⊥ range [X, Aⱼ Q]`, a matrix of rank at most `p m + c`
  let NA : Matrix (Fin n) (Fin m × α) ℂ := Matrix.of fun l q => (A q.1 * Q) l q.2
  let Nmat : Matrix (Fin n) ((α ⊕ γ) ⊕ (Fin m × α)) ℂ := fromCols X NA
  set V := ∑ j, A j * X * tl (M0 A X j) with hV
  set S := Xᴴ * V with hS
  have hstat : V = X * S := stationary A hA X hX hmin
  let EK : Matrix (Fin m × α) α ℂ := Matrix.of fun q b => K q.1 q.2 b
  let Emat : Matrix ((α ⊕ γ) ⊕ (Fin m × α)) α ℂ := fromRows (-(S.submatrix id Sum.inl)) EK
  have hcolV : ∀ j, A j * X * tl (M0 A X j) = fromCols (A j * Q * K j) 0 := by
    intro j
    rw [htl, hXdef, Matrix.mul_fromCols, fromCols_mul_fromBlocks]
    simp
  have hNE : Nmat * Emat = 0 := by
    show fromCols X NA * fromRows (-(S.submatrix id Sum.inl)) EK = 0
    rw [fromCols_mul_fromRows]
    have e1 : NA * EK = ∑ j, A j * Q * K j := by
      ext l b
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, NA, EK,
        Matrix.of_apply]
    have e2 : X * S.submatrix id Sum.inl = ∑ j, A j * Q * K j := by
      ext l b
      have h1 : (X * S.submatrix id Sum.inl) l b = (X * S) l (Sum.inl b) := by
        simp [Matrix.mul_apply]
      rw [h1, ← hstat, hV]
      simp only [hcolV, Matrix.sum_apply, fromCols_apply_inl]
    rw [Matrix.mul_neg, e1, e2, neg_add_cancel]
  have hEinj : Function.Injective Emat.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    rw [Matrix.mulVecLin_apply] at he
    have hKe : ∀ j, K j *ᵥ e = 0 := by
      intro j
      funext a
      have h1 := congrFun he (Sum.inr (j, a))
      simp only [Emat, fromRows_mulVec, Sum.elim_inr, Pi.zero_apply] at h1
      simpa [Matrix.mulVec, dotProduct, EK] using h1
    have hv : ∀ j, tl (M0 A X j) *ᵥ (Sum.elim e (0 : γ → ℂ)) = 0 := by
      intro j
      rw [htl, fromBlocks_mulVec]
      simp [hKe]
    funext a
    exact hfull _ hv a
  have hEN : LinearMap.range Emat.mulVecLin ≤ LinearMap.ker Nmat.mulVecLin := by
    rintro _ ⟨e, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hNE, Matrix.zero_mulVec]
  have hE1 : Module.finrank ℂ (LinearMap.range Emat.mulVecLin) = Fintype.card α := by
    rw [LinearMap.finrank_range_of_inj hEinj, Module.finrank_fintype_fun_eq_card]
  have hN1 := LinearMap.finrank_range_add_finrank_ker Nmat.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hN1
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hN1
  have hN2 := Submodule.finrank_mono hEN
  rw [hE1] at hN2
  have hN3 : Module.finrank ℂ (LinearMap.range Nmatᵀ.mulVecLin) =
      Module.finrank ℂ (LinearMap.range Nmat.mulVecLin) := Matrix.rank_transpose Nmat
  -- (B2): the targets `τ_{a,i}` lie in the range of `L`, with one relation per `i`
  have hRB : R ≤ LinearMap.ker (Bmat A X).mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact Bmat_Lmap A hA X hX hmin y
  let Bq : ((Option (Fin m) × (α ⊕ γ) → ℂ) ⧸ R) →ₗ[ℂ] (α ⊕ γ → ℂ) :=
    R.liftQ (Bmat A X).mulVecLin hRB
  let φ : (α → (Option (Fin m) × (α ⊕ γ) → ℂ) ⧸ R) →ₗ[ℂ] ℂ :=
    ∑ a : α, (LinearMap.proj (Sum.inl a)).comp (Bq.comp (LinearMap.proj a))
  have hφ : ∀ w : α → (Option (Fin m) × (α ⊕ γ) → ℂ), φ (fun a => R.mkQ (w a)) =
      ∑ a, (Bmat A X *ᵥ w a) (Sum.inl a) := by
    intro w
    simp only [φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Bq,
      Submodule.mkQ_apply, Submodule.liftQ_apply, Matrix.mulVecLin_apply]
  have hτB : ∀ (i : γ) (η : Fin n → ℂ) (a : α), (Bmat A X *ᵥ τmap A x a i η) (Sum.inl a) =
      -(∑ j, K j a a * ∑ l, η l * (A j * x) l i) := by
    intro i η a
    have hKa : ∀ j (a' : α), tl (M0 A X j) (Sum.inl a) (Sum.inl a') = K j a a' := by
      intro j a'; rw [htl]; rfl
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option,
      Fintype.sum_sum_type, Bmat, τmap, Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Option.elim, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero,
      zero_add, mul_ite, mul_neg, Finset.sum_ite_eq', Finset.mem_univ, if_true, hKa,
      Finset.sum_neg_distrib]
  have hφτ : ∀ (i : γ) (η : Fin n → ℂ),
      (LinearMap.pi fun a : α => R.mkQ.comp (τmap A x a i)) η ∈ LinearMap.ker φ := by
    intro i η
    rw [LinearMap.mem_ker]
    have e : (LinearMap.pi fun a : α => R.mkQ.comp (τmap A x a i)) η =
        fun a => R.mkQ (τmap A x a i η) := rfl
    rw [e, hφ]
    simp only [hτB, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have : ∀ j, ∑ a, K j a a = 0 := hKt
    simp [this]
  have hφtop : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hK0 : ∀ j a b, K j a b = 0 := by
      intro j a b
      have hw : (fun a' => R.mkQ ((Pi.single a (Pi.single (some j, Sum.inl b) 1 :
          Option (Fin m) × (α ⊕ γ) → ℂ) : α → Option (Fin m) × (α ⊕ γ) → ℂ) a')) ∈
          LinearMap.ker φ := by rw [htop]; trivial
      rw [LinearMap.mem_ker, hφ, Finset.sum_eq_single a] at hw
      · rw [Pi.single_eq_same, Matrix.mulVec_single_one] at hw
        have h2 : Bmat A X (Sum.inl a) (some j, Sum.inl b) = K j a b := by
          simp only [Bmat, Matrix.of_apply, Option.elim]
          rw [htl]; rfl
        rw [← h2]
        exact hw
      · intro a' _ hne
        rw [Pi.single_eq_of_ne hne, Matrix.mulVec_zero]
        rfl
      · intro h; exact absurd (Finset.mem_univ a) h
    have : obj A X = 0 := by
      rw [hobj]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : K j = 0 := by ext a b; exact hK0 j a b
      rw [this]; simp
    exact absurd this (ne_of_gt hpos)
  have hφdim : Module.finrank ℂ (LinearMap.ker φ) <
      Fintype.card α * Module.finrank ℂ ((Option (Fin m) × (α ⊕ γ) → ℂ) ⧸ R) := by
    have := Submodule.finrank_lt hφtop
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  let Ψ1 : (Fin n → ℂ) →ₗ[ℂ] LinearMap.range Nmatᵀ.mulVecLin := Nmatᵀ.mulVecLin.rangeRestrict
  let Ψ3 : (Fin n → ℂ) →ₗ[ℂ] (γ → LinearMap.ker φ) :=
    LinearMap.pi fun i : γ =>
      (LinearMap.pi fun a : α => R.mkQ.comp (τmap A x a i)).codRestrict (LinearMap.ker φ)
        (hφτ i)
  let Ψ := Ψ1.prod Ψ3
  have hdim : Module.finrank ℂ (LinearMap.range Nmatᵀ.mulVecLin × (γ → LinearMap.ker φ)) <
      Module.finrank ℂ (Fin n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hN3]
    set δ := Module.finrank ℂ ((Option (Fin m) × (α ⊕ γ) → ℂ) ⧸ R) with hδ
    set r1 := Module.finrank ℂ (LinearMap.range Nmat.mulVecLin)
    set kN := Module.finrank ℂ (LinearMap.ker Nmat.mulVecLin)
    set f := Module.finrank ℂ (LinearMap.ker φ)
    set p := Fintype.card α
    set c := Fintype.card γ
    rw [← hquot] at hcount
    have h1 : c * (f + 1) ≤ c * (p * δ) := Nat.mul_le_mul_left _ hφdim
    have e : p * c * (δ + n) = c * (p * δ) + p * c * n := by ring
    rw [e] at hcount
    have h2 : c * (f + 1) = c * f + c := by ring
    omega
  obtain ⟨η, hη, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Ψ) hdim)
  rw [LinearMap.mem_ker] at hη
  have g1 : Nmatᵀ *ᵥ η = 0 := by
    have := congrArg (fun p => (p.1 : (α ⊕ γ) ⊕ (Fin m × α) → ℂ)) hη
    exact this
  have g4 : ∀ (a : α) (i : γ), R.mkQ (τmap A x a i η) = 0 := by
    intro a i
    have h3 := congrArg (fun p => ((p.2 i : LinearMap.ker φ) :
      α → (Option (Fin m) × (α ⊕ γ) → ℂ) ⧸ R) a) hη
    exact h3
  let y : Fin n → ℂ := star η
  have hy0 : y ≠ 0 := by
    intro h
    apply hη0
    have : star y = 0 := by rw [h, star_zero]
    simpa [y] using this
  have hηy : ∀ l, η l = star (y l) := fun l => by simp [y]
  have hXy : Xᴴ *ᵥ y = 0 := by
    funext b
    have h1 := congrFun g1 (Sum.inl b)
    rw [Matrix.mulVec_transpose] at h1
    have h2 : ∑ l, X l b * η l = 0 := by
      simpa [Matrix.vecMul, dotProduct, Nmat, mul_comm] using h1
    have := conj_dot _ _ h2
    simpa [Matrix.mulVec, dotProduct, y] using this
  have hQy : Qᴴ *ᵥ y = 0 := by
    rw [hXh, fromRows_mulVec] at hXy
    funext a
    have := congrFun hXy (Sum.inl a)
    simpa using this
  have hxy : xᴴ *ᵥ y = 0 := by
    rw [hXh, fromRows_mulVec] at hXy
    funext g
    have := congrFun hXy (Sum.inr g)
    simpa using this
  have hQAy : ∀ j, (Qᴴ * A j) *ᵥ y = 0 := by
    intro j
    funext a
    have h1 := congrFun g1 (Sum.inr (j, a))
    rw [Matrix.mulVec_transpose] at h1
    have h2 : ∑ l, (A j * Q) l a * η l = 0 := by
      simpa [Matrix.vecMul, dotProduct, Nmat, NA, mul_comm] using h1
    have h3 := conj_dot _ _ h2
    have e : (Qᴴ * A j) = (A j * Q)ᴴ := by rw [Matrix.conjTranspose_mul, hA j]
    rw [e]
    simpa [Matrix.mulVec, dotProduct, y] using h3
  set ycol : Matrix (Fin n) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y with hycol
  have hycol0 : ycol ≠ 0 := fun h => hy0 ((Matrix.replicateCol_eq_zero y).mp h)
  have cQy : Qᴴ * ycol = 0 := by rw [hycol, ← Matrix.replicateCol_mulVec, hQy]; simp
  have cxy : xᴴ * ycol = 0 := by rw [hycol, ← Matrix.replicateCol_mulVec, hxy]; simp
  have cQAy : ∀ j, Qᴴ * A j * ycol = 0 := fun j => by
    rw [hycol, ← Matrix.replicateCol_mulVec, hQAy]; simp
  -- the lifts
  have hlift : ∀ (a : α) (i : γ), ∃ ζ : Fin n → ℂ, L ζ = τmap A x a i η := by
    intro a i
    have h0 : R.mkQ (τmap A x a i η) = 0 := g4 a i
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  choose ζ hζ using hlift
  let z : α → Matrix (Fin n) γ ℂ := fun a => Matrix.of fun l i => ζ a i l
  have zQ : ∀ a, Qᴴ * z a = 0 := by
    intro a
    ext a' i
    have := congrFun (hζ a i) (none, Sum.inl a')
    rw [Lmap_none, hXh, fromRows_mulVec] at this
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, z, τmap] using this
  have zx : ∀ a, xᴴ * z a = 0 := by
    intro a
    ext g i
    have := congrFun (hζ a i) (none, Sum.inr g)
    rw [Lmap_none, hXh, fromRows_mulVec] at this
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, z, τmap] using this
  have zxA : ∀ a j, xᴴ * A j * z a = 0 := by
    intro a j
    ext g i
    have := congrFun (hζ a i) (some j, Sum.inr g)
    rw [Lmap_some, hXA, fromRows_mulVec] at this
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, z, τmap] using this
  have zQA : ∀ a j, Qᴴ * A j * z a = -((ea a)ᴴ * (ycolᴴ * (A j * x))) := by
    intro a j
    ext a' i
    have := congrFun (hζ a i) (some j, Sum.inl a')
    rw [Lmap_some, hXA, fromRows_mulVec] at this
    have e1 : (Qᴴ * A j * z a) a' i = ((Qᴴ * A j) *ᵥ ζ a i) a' := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, z]
    have e2 : (-((ea a)ᴴ * (ycolᴴ * (A j * x)))) a' i =
        if a' = a then -(∑ l, η l * (A j * x) l i) else 0 := by
      simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
        ea, Matrix.of_apply, hycol, Matrix.replicateCol_apply, hηy]
      split_ifs <;> simp
    rw [e1, e2]
    simpa [τmap] using this
  -- the directions
  let Z : α → Matrix (Fin n) (α ⊕ γ) ℂ := fun a => fromCols (ycol * ea a) (z a)
  have hXZ : ∀ a, Xᴴ * Z a = 0 := by
    intro a
    show (fromCols Q x)ᴴ * fromCols (ycol * ea a) (z a) = 0
    rw [gram_blocksA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cQy, cxy, zQ, zx,
      Matrix.zero_mul, Matrix.zero_mul]
    exact fromBlocks_zero
  have hM1 : ∀ a j, M1 A X (Z a) j = 0 := by
    intro a j
    set P := (ea a)ᴴ * (ycolᴴ * (A j * x)) with hP
    set Rm := xᴴ * A j * (ycol * ea a) with hRm
    have hRP : Rmᴴ = P := by
      simp only [hRm, hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA j,
        Matrix.mul_assoc]
    have hPR : Pᴴ = Rm := by rw [← hRP, Matrix.conjTranspose_conjTranspose]
    have e1 : Xᴴ * A j * Z a = fromBlocks 0 (-P) Rm 0 := by
      show (fromCols Q x)ᴴ * A j * fromCols (ycol * ea a) (z a) = _
      rw [compress_blocksA, zQA, zxA, ← Matrix.mul_assoc, cQAy, Matrix.zero_mul]
    have e2 : (Z a)ᴴ * A j * X = (Xᴴ * A j * Z a)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA j,
        Matrix.mul_assoc]
    unfold M1
    rw [e2, e1, fromBlocks_conjTranspose, fromBlocks_add, Matrix.conjTranspose_neg, hPR, hRP]
    simp
  have hge : ∀ a, 0 ≤ e2 A X (Z a) := fun a =>
    (second_order A X _ hX (skew_of_orth (hXZ a)) hmin).2
  -- the second variations
  set h : Fin m → Matrix (Fin 1) (Fin 1) ℂ := fun j => ycolᴴ * (A j - μ j • 1) * ycol with hh
  set s : Matrix (Fin 1) (Fin 1) ℂ := ycolᴴ * ycol with hs
  have he2 : ∀ a, e2 A X (Z a) = ∑ j, (2 * (trace (K j * ((ea a)ᴴ * h j * ea a)) -
      trace (K j * K j * ((ea a)ᴴ * s * ea a)))).re := by
    intro a
    rw [show Z a = fromCols (ycol * ea a) (z a) from rfl,
      e2_blocksA A Q (ycol * ea a) x (z a) K μ (fun j => (hdec j).2.1) htl hKdef (hM1 a)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hh, hs, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hsum : ∑ a, e2 A X (Z a) = -(2 * (s 0 0).re * obj A X) := by
    simp only [he2]
    rw [Finset.sum_comm, hobj, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.re_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Matrix.trace_sum,
      ← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.mul_sum, sum_ea, sum_ea, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, hKt, smul_zero, zero_sub, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hsim : (s 0 0).im = 0 := by
      have := im_trace_self ycol
      simpa [Matrix.trace, Fin.sum_univ_one, s] using this
    simp [Complex.mul_re, hsim]
    ring
  have hspos : 0 < (s 0 0).re := by
    have hnn := re_trace_self_nonneg ycol
    have hne : (trace (ycolᴴ * ycol)).re ≠ 0 := fun h0 => hycol0 (eq_zero_of_re_trace_self h0)
    have : (trace (ycolᴴ * ycol)).re = (s 0 0).re := by simp [Matrix.trace, s]
    rw [this] at hnn hne
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hge' : 0 ≤ ∑ a, e2 A X (Z a) := Finset.sum_nonneg fun a _ => hge a
  rw [hsum] at hge'
  nlinarith [mul_pos hspos hpos]

end RankK
