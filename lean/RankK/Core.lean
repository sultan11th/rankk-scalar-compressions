import RankK.Kernel
import RankK.Quat

/-!
# The degenerate case for frames of size `2 + |γ|`

Frames have columns indexed by `Fin 2 ⊕ γ`, written `X = [Q, x]`. Suppose `X` is a global minimizer
with positive loss and the traceless parts `Tⱼ` kill the last `|γ|` basis vectors, so that
`Tⱼ = Kⱼ ⊕ 0` with `Kⱼ` traceless Hermitian `2 × 2`. Four directions `Z_a = [w u_a, z_a]`
(`u_a` the quaternion units) have second variations summing to `-4 ‖w‖² · loss < 0`.
With `c = |γ|` the dimension count needs
`4(m+2) + 16c + 8c² + 16mc + 8mc² < 4n + 8nc`.
-/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RankK


variable {n m : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]

/-! ### Block identities -/

theorem compress_blocksG (Q P : Matrix (Fin n) (Fin 2) ℂ) (x z : Matrix (Fin n) γ ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (fromCols Q x)ᴴ * B * fromCols P z =
      fromBlocks (Qᴴ * B * P) (Qᴴ * B * z) (xᴴ * B * P) (xᴴ * B * z) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]

theorem gram_blocksG (Q P : Matrix (Fin n) (Fin 2) ℂ) (x z : Matrix (Fin n) γ ℂ) :
    (fromCols Q x)ᴴ * fromCols P z = fromBlocks (Qᴴ * P) (Qᴴ * z) (xᴴ * P) (xᴴ * z) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]

theorem one_blocks : (1 : Matrix (Fin 2 ⊕ γ) (Fin 2 ⊕ γ) ℂ) = fromBlocks 1 0 0 1 :=
  fromBlocks_one.symm

theorem Nk_scalarG (c : ℂ) : Nk (c • (1 : Matrix (Fin 2 ⊕ γ) (Fin 2 ⊕ γ) ℂ)) = 0 := by
  have hk : (Fintype.card (Fin 2 ⊕ γ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold Nk
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- `tr((K ⊕ 0) P) = tr(K P₁₁)`. -/
theorem trace_K_blocksG (K : Matrix (Fin 2) (Fin 2) ℂ) (P11 : Matrix (Fin 2) (Fin 2) ℂ)
    (P12 : Matrix (Fin 2) γ ℂ) (P21 : Matrix γ (Fin 2) ℂ) (P22 : Matrix γ γ ℂ) :
    trace (fromBlocks K 0 0 (0 : Matrix γ γ ℂ) * fromBlocks P11 P12 P21 P22) =
      trace (K * P11) := by
  rw [fromBlocks_multiply, trace_fromBlocks']
  simp

theorem block_termG (K : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin n) (Fin 2) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (B : Matrix (Fin 2) γ ℂ) :
    trace (K * (Yᴴ * A * Y - (Yᴴ * Y * (K + μ • 1) + B * (0 : Matrix γ (Fin 2) ℂ)))) =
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

/-- Unknowns of the dimension count. -/
abbrev UnkG (n : ℕ) (γ : Type) := Matrix (Fin n) (Fin 2) ℂ × (Fin 4 → Matrix (Fin n) γ ℂ)

noncomputable def φ2G (Q : Matrix (Fin n) (Fin 2) ℂ) (x : Matrix (Fin n) γ ℂ) :
    UnkG n γ →ₗ[ℝ] (Fin 4 → Matrix (Fin 2) γ ℂ) where
  toFun v a := Qᴴ * v.2 a + (v.1 * qu a)ᴴ * x
  map_add' v v' := by
    funext a
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.conjTranspose_add]
    abel
  map_smul' c v := by
    funext a
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply, smul_add]

noncomputable def φ3G (x : Matrix (Fin n) γ ℂ) :
    UnkG n γ →ₗ[ℝ] (Fin 4 → Matrix γ γ ℂ) where
  toFun v a := xᴴ * v.2 a
  map_add' v v' := by funext a; simp only [Prod.snd_add, Pi.add_apply, Matrix.mul_add]
  map_smul' c v := by
    funext a; simp only [Prod.smul_snd, Pi.smul_apply, Matrix.mul_smul, RingHom.id_apply]

noncomputable def φ4G (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin 2) ℂ)
    (x : Matrix (Fin n) γ ℂ) :
    UnkG n γ →ₗ[ℝ] (Fin 4 → Fin m → Matrix (Fin 2) γ ℂ) where
  toFun v a j := Qᴴ * A j * v.2 a + (v.1 * qu a)ᴴ * A j * x
  map_add' v v' := by
    funext a j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.conjTranspose_add]
    abel
  map_smul' c v := by
    funext a j
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply, smul_add]

noncomputable def φ5G (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin 2) ℂ)
    (x : Matrix (Fin n) γ ℂ) :
    UnkG n γ →ₗ[ℝ] (Fin 4 → Fin m → Matrix γ γ ℂ) where
  toFun v a j := xᴴ * A j * v.2 a - (((lam (A j) Q (v.1 * qu a)) / 2 : ℝ) : ℂ) • 1
  map_add' v v' := by
    funext a j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul,
      lam_add, add_div, Complex.ofReal_add, add_smul]
    abel
  map_smul' c v := by
    funext a j
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      lam_smul, RingHom.id_apply, smul_sub, mul_div_assoc, Complex.ofReal_mul]
    rw [← smul_smul, Complex.coe_smul]

noncomputable def φ1G (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin 2) ℂ) :
    UnkG n γ →ₗ[ℝ] ((Fin m ⊕ Fin 2) × Fin 4 → ℝ) :=
  LinearMap.pi fun p => (ripLeft (Sum.elim (fun j => (-I) • (A j * Q)) ![Q, I • Q] p.1 * qu p.2)).comp
    (LinearMap.fst ℝ _ _)

/-- The dimension count: a nonzero `w` with four lifts `z_a`. -/
theorem exists_liftG (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin 2) ℂ)
    (x : Matrix (Fin n) γ ℂ)
    (hcount : 4 * (m + 2) + 16 * Fintype.card γ + 8 * (Fintype.card γ * Fintype.card γ)
      + 16 * (m * Fintype.card γ) + 8 * (m * (Fintype.card γ * Fintype.card γ))
      < 4 * n + 8 * (n * Fintype.card γ)) :
    ∃ (w : Matrix (Fin n) (Fin 2) ℂ) (z : Fin 4 → Matrix (Fin n) γ ℂ), (w, z) ≠ 0 ∧
      (∀ (p : Fin m ⊕ Fin 2) (k : Fin 4),
        rip w (Sum.elim (fun j => (-I) • (A j * Q)) ![Q, I • Q] p * qu k) = 0) ∧
      (∀ a, Qᴴ * z a + (w * qu a)ᴴ * x = 0) ∧
      (∀ a, xᴴ * z a = 0) ∧
      (∀ a j, Qᴴ * A j * z a + (w * qu a)ᴴ * A j * x = 0) ∧
      (∀ a j, xᴴ * A j * z a - (((lam (A j) Q (w * qu a)) / 2 : ℝ) : ℂ) • 1 = 0) := by
  classical
  let Φ := (φ1G (γ := γ) A Q).prod ((φ2G Q x).prod ((φ3G x).prod ((φ4G A Q x).prod (φ5G A Q x))))
  have hdim : Module.finrank ℝ (((Fin m ⊕ Fin 2) × Fin 4 → ℝ) × (Fin 4 → Matrix (Fin 2) γ ℂ) ×
      (Fin 4 → Matrix γ γ ℂ) × (Fin 4 → Fin m → Matrix (Fin 2) γ ℂ) ×
      (Fin 4 → Fin m → Matrix γ γ ℂ)) < Module.finrank ℝ (UnkG n γ) := by
    simp only [UnkG, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
      Complex.finrank_real_complex, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_sum, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self]
    nlinarith
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim)
  obtain ⟨w, z⟩ := v
  rw [LinearMap.mem_ker] at hv
  have h1 : φ1G (γ := γ) A Q (w, z) = 0 := congrArg Prod.fst hv
  have h2 : φ2G Q x (w, z) = 0 := congrArg (fun p => p.2.1) hv
  have h3 : φ3G x (w, z) = 0 := congrArg (fun p => p.2.2.1) hv
  have h4 : φ4G A Q x (w, z) = 0 := congrArg (fun p => p.2.2.2.1) hv
  have h5 : φ5G A Q x (w, z) = 0 := congrArg (fun p => p.2.2.2.2) hv
  refine ⟨w, z, hv0, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k
    have := congrFun h1 (p, k)
    simpa [φ1G, ripLeft] using this
  · intro a; exact congrFun h2 a
  · intro a; exact congrFun h3 a
  · intro a j; exact congrFun (congrFun h4 a) j
  · intro a j; exact congrFun (congrFun h5 a) j

/-! ### Block structure at a decoupled frame -/

theorem frame_partsG {Q : Matrix (Fin n) (Fin 2) ℂ} {x : Matrix (Fin n) γ ℂ}
    (hX : (fromCols Q x)ᴴ * fromCols Q x = 1) : Qᴴ * Q = 1 ∧ Qᴴ * x = 0 ∧ xᴴ * x = 1 := by
  rw [gram_blocksG, one_blocks, fromBlocks_inj] at hX
  exact ⟨hX.1, hX.2.1, hX.2.2.2⟩

/-- If the traceless part kills the last basis vectors, the compression splits. -/
theorem decoupleG {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A) {Q : Matrix (Fin n) (Fin 2) ℂ}
    {x : Matrix (Fin n) γ ℂ}
    (hT : ∀ g, tl ((fromCols Q x)ᴴ * A * fromCols Q x) *ᵥ Pi.single (Sum.inr g) 1 = 0) :
    Qᴴ * A * x = 0 ∧ xᴴ * A * Q = 0 ∧
      xᴴ * A * x = (trace ((fromCols Q x)ᴴ * A * fromCols Q x) /
        (Fintype.card (Fin 2 ⊕ γ) : ℂ)) • 1 ∧
      tl ((fromCols Q x)ᴴ * A * fromCols Q x) =
        fromBlocks (Qᴴ * A * Q - (trace ((fromCols Q x)ᴴ * A * fromCols Q x) /
          (Fintype.card (Fin 2 ⊕ γ) : ℂ)) • 1) 0 0 0 := by
  set M := (fromCols Q x)ᴴ * A * fromCols Q x with hM
  set s := trace M / (Fintype.card (Fin 2 ⊕ γ) : ℂ) with hs
  have hent : ∀ i g, tl M i (Sum.inr g) = 0 := by
    intro i g
    have := congrFun (hT g) i
    rw [Matrix.mulVec_single_one] at this
    simpa using this
  have hMb : M = fromBlocks (Qᴴ * A * Q) (Qᴴ * A * x) (xᴴ * A * Q) (xᴴ * A * x) :=
    compress_blocksG Q Q x x A
  have htl : ∀ i k, tl M i k = M i k - s * (1 : Matrix (Fin 2 ⊕ γ) (Fin 2 ⊕ γ) ℂ) i k := by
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

/-- The second variation in a direction `[W, z]` with scalar first variation. -/
theorem e2_blocksG (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (Q W : Matrix (Fin n) (Fin 2) ℂ)
    (x z : Matrix (Fin n) γ ℂ) (K : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin m → ℂ)
    (hxAQ : ∀ j, xᴴ * A j * Q = 0)
    (htl : ∀ j, tl (M0 A (fromCols Q x) j) = fromBlocks (K j) 0 0 0)
    (hK : ∀ j, Qᴴ * A j * Q = K j + μ j • 1)
    (hM1 : ∀ j, ∃ c : ℂ, M1 A (fromCols Q x) (fromCols W z) j = c • 1) :
    e2 A (fromCols Q x) (fromCols W z) =
      ∑ j, (2 * (trace (K j * Wᴴ * (A j - μ j • 1) * W) - trace (K j * K j * (Wᴴ * W)))).re := by
  unfold e2
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := hM1 j
  have e : trace (tl (M0 A (fromCols Q x) j) * (M2 A (fromCols W z) j -
      ((fromCols W z)ᴴ * fromCols W z) * M0 A (fromCols Q x) j)) =
      trace (K j * Wᴴ * (A j - μ j • 1) * W) - trace (K j * K j * (Wᴴ * W)) := by
    rw [← block_termG (K j) W (A j) (μ j) (Wᴴ * z), htl]
    simp only [M2, M0]
    rw [compress_blocksG, compress_blocksG, gram_blocksG, fromBlocks_multiply, fromBlocks_sub',
      trace_K_blocksG, hK, hxAQ]
  rw [hc, Nk_scalarG, zero_add, e]

/-! ### The contradiction -/

/-- **The decoupled case is impossible.** -/
theorem core_contraG (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j)ᴴ = A j)
    (Q : Matrix (Fin n) (Fin 2) ℂ) (x : Matrix (Fin n) γ ℂ)
    (hX : (fromCols Q x)ᴴ * fromCols Q x = 1)
    (hmin : ∀ X' : Matrix (Fin n) (Fin 2 ⊕ γ) ℂ, X'ᴴ * X' = 1 →
      obj A (fromCols Q x) ≤ obj A X')
    (hpos : 0 < obj A (fromCols Q x))
    (hT : ∀ j g, tl (M0 A (fromCols Q x) j) *ᵥ Pi.single (Sum.inr g) 1 = 0)
    (hcount : 4 * (m + 2) + 16 * Fintype.card γ + 8 * (Fintype.card γ * Fintype.card γ)
      + 16 * (m * Fintype.card γ) + 8 * (m * (Fintype.card γ * Fintype.card γ))
      < 4 * n + 8 * (n * Fintype.card γ)) : False := by
  classical
  obtain ⟨hQ, hQx, hx⟩ := frame_partsG hX
  have hdec := fun j => decoupleG (hA j) (hT j)
  set X := fromCols Q x with hXdef
  let μ : Fin m → ℂ := fun j => trace (Xᴴ * A j * X) / (Fintype.card (Fin 2 ⊕ γ) : ℂ)
  let K : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun j => Qᴴ * A j * Q - μ j • 1
  have htl : ∀ j, tl (M0 A X j) = fromBlocks (K j) 0 0 0 := fun j => (hdec j).2.2.2
  have hxx : ∀ j, xᴴ * A j * x = μ j • 1 := fun j => (hdec j).2.2.1
  have hKh : ∀ j, (K j)ᴴ = K j := by
    intro j
    have := tl_herm (compress_herm (hA j) X)
    change (tl (M0 A X j))ᴴ = tl (M0 A X j) at this
    rw [htl, fromBlocks_conjTranspose, fromBlocks_inj] at this
    exact this.1
  have hKt : ∀ j, trace (K j) = 0 := by
    intro j
    have := trace_tl (M0 A X j)
    rw [htl, trace_fromBlocks'] at this
    simpa using this
  have hKdef : ∀ j, Qᴴ * A j * Q = K j + μ j • 1 := fun j => by simp [K]
  let c : Fin m → ℝ := fun j => Complex.normSq (K j 0 0) + Complex.normSq (K j 0 1)
  have hKsq : ∀ j, K j * K j = ((c j : ℝ) : ℂ) • 1 := fun j => K_sq (hKh j) (hKt j)
  have hobj : obj A X = ∑ j, 2 * c j := by
    unfold obj
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nk_eq_trace_tl_sq]
    change (trace (tl (M0 A X j) * tl (M0 A X j))).re = _
    rw [htl, fromBlocks_multiply, trace_fromBlocks', hKsq]
    simp [Matrix.trace_smul, Matrix.trace_one]
    ring
  obtain ⟨w, z, hwz, hrip, hz1, hz2, hz3, hz4⟩ := exists_liftG A Q x hcount
  have hQw : Qᴴ * w = 0 :=
    orth_of_rip (fun k => by simpa using hrip (Sum.inr 0) k)
      (fun k => by simpa using hrip (Sum.inr 1) k)
  have hwQ0 : wᴴ * Q = 0 := by
    have := congrArg Matrix.conjTranspose hQw
    simpa [Matrix.conjTranspose_mul] using this
  have hQW : ∀ a, Qᴴ * (w * qu a) = 0 := fun a => by
    rw [← Matrix.mul_assoc, hQw, Matrix.zero_mul]
  have hWQ : ∀ a, (w * qu a)ᴴ * Q = 0 := fun a => by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hwQ0, Matrix.mul_zero]
  -- `w ≠ 0`
  have hw0 : w ≠ 0 := by
    intro hw
    subst hw
    apply hwz
    have hz : ∀ a, z a = 0 := by
      intro a
      apply no_common_orth_mat A hA X hX hmin hpos (z a)
      · have h1 := hz1 a
        simp only [Matrix.zero_mul, Matrix.conjTranspose_zero, add_zero] at h1
        rw [hXdef, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, h1, hz2 a,
          fromRows_zero]
      · intro j
        have h3 := hz3 a j
        simp only [Matrix.zero_mul, Matrix.conjTranspose_zero, add_zero] at h3
        have h4 := hz4 a j
        simp only [lam, Matrix.zero_mul, Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero,
          Matrix.zero_apply, Complex.zero_re, zero_div, Complex.ofReal_zero, zero_smul,
          sub_zero] at h4
        rw [hXdef, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul,
          h3, h4, fromRows_zero]
    exact Prod.ext rfl (funext hz)
  -- admissibility of the four directions
  have hZ : ∀ a, Xᴴ * fromCols (w * qu a) (z a) + (fromCols (w * qu a) (z a))ᴴ * X = 0 := by
    intro a
    have e3 : Qᴴ * z a + (w * qu a)ᴴ * x = 0 := hz1 a
    have e4 : xᴴ * (w * qu a) + (z a)ᴴ * Q = 0 := by
      have := congrArg Matrix.conjTranspose e3
      simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_comm] using this
    have e5 : xᴴ * z a + (z a)ᴴ * x = 0 := by
      have := congrArg Matrix.conjTranspose (hz2 a)
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero] at this
      rw [hz2 a, this, add_zero]
    rw [hXdef, gram_blocksG, gram_blocksG, fromBlocks_add, hQW, hWQ, e3, e4, e5, add_zero]
    exact fromBlocks_zero
  -- the first variation is scalar
  have hM1 : ∀ a j, ∃ c : ℂ, M1 A X (fromCols (w * qu a) (z a)) j = c • 1 := by
    intro a j
    have hk : ∀ k : Fin 4, rip (w * qu a) (A j * Q * ((-I) • qu k)) = 0 := by
      intro k
      rw [rip_mul_right]
      have e : A j * Q * ((-I) • qu k) * (qu a)ᴴ = ((-I) • (A j * Q)) * (qu k * (qu a)ᴴ) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [e]
      exact rip_of_units (fun b => by simpa using hrip (Sum.inl j) b)
        (isQuat_qu_mul_conj k a)
    have hN := herm_part_scalar hk
    have e : (w * qu a)ᴴ * (A j * Q) + (A j * Q)ᴴ * (w * qu a) =
        (w * qu a)ᴴ * A j * Q + Qᴴ * A j * (w * qu a) := by
      simp only [Matrix.conjTranspose_mul, hA j, Matrix.mul_assoc]
    rw [e] at hN
    set ℓ : ℝ := lam (A j) Q (w * qu a) with hℓ
    have hN' : (w * qu a)ᴴ * A j * Q + Qᴴ * A j * (w * qu a) = (ℓ : ℂ) • 1 := hN
    have h12 : (w * qu a)ᴴ * A j * x + Qᴴ * A j * z a = 0 := by rw [add_comm]; exact hz3 a j
    have h21 : (z a)ᴴ * A j * Q + xᴴ * A j * (w * qu a) = 0 := by
      have := congrArg Matrix.conjTranspose h12
      simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hA j, Matrix.mul_assoc,
        add_comm] using this
    have hxz : xᴴ * A j * z a = ((ℓ / 2 : ℝ) : ℂ) • 1 := sub_eq_zero.mp (hz4 a j)
    have hzx : (z a)ᴴ * A j * x = ((ℓ / 2 : ℝ) : ℂ) • 1 := by
      have := congrArg Matrix.conjTranspose hxz
      simpa [Matrix.conjTranspose_mul, hA j, Matrix.mul_assoc, Matrix.conjTranspose_smul,
        Complex.conj_ofReal] using this
    have h22 : (z a)ᴴ * A j * x + xᴴ * A j * z a = (ℓ : ℂ) • 1 := by
      rw [hzx, hxz, ← add_smul, ← Complex.ofReal_add, add_halves]
    refine ⟨(ℓ : ℂ), ?_⟩
    unfold M1
    rw [hXdef, compress_blocksG, compress_blocksG, fromBlocks_add, hN', h12, h21, h22, one_blocks,
      fromBlocks_smul]
    simp
  -- the second variations
  have hterm : ∀ a j, (2 * (trace (K j * (w * qu a)ᴴ * (A j - μ j • 1) * (w * qu a)) -
      trace (K j * K j * ((w * qu a)ᴴ * (w * qu a))))).re =
      2 * (trace (K j * (w * qu a)ᴴ * (A j - μ j • 1) * (w * qu a))).re - 2 * c j * rip w w := by
    intro a j
    have hr : (trace ((w * qu a)ᴴ * (w * qu a))).re = rip w w := by
      show rip (w * qu a) (w * qu a) = rip w w
      rw [rip_mul_right, Matrix.mul_assoc, qu_mul_conjTranspose, Matrix.mul_one]
    have hi := im_trace_self (w * qu a)
    rw [hKsq, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hr, hi]
    norm_num
    ring
  have hsum : ∑ a, e2 A X (fromCols (w * qu a) (z a)) = -(4 * rip w w * obj A X) := by
    have he2 : ∀ a, e2 A X (fromCols (w * qu a) (z a)) = ∑ j,
        (2 * (trace (K j * (w * qu a)ᴴ * (A j - μ j • 1) * (w * qu a)) -
          trace (K j * K j * ((w * qu a)ᴴ * (w * qu a))))).re :=
      fun a => e2_blocksG A Q (w * qu a) x (z a) K μ (fun j => (hdec j).2.1) htl hKdef (hM1 a)
    simp only [he2, hterm]
    rw [Finset.sum_comm, hobj, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum,
      avg_term_zero w (A j - μ j • 1) (K j) (hKt j)]
    simp
    ring
  have hge : 0 ≤ ∑ a, e2 A X (fromCols (w * qu a) (z a)) :=
    Finset.sum_nonneg fun a _ => (second_order A X _ hX (hZ a) hmin).2
  rw [hsum] at hge
  have hr := rip_self_pos hw0
  nlinarith [mul_pos hr hpos]

end RankK
