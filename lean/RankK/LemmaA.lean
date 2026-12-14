import RankK.LemmaB

/-!
# Lemma A: linearly dependent traceless parts

Suppose the traceless compressions satisfy `∑ⱼ aⱼ Tⱼ = 0` with real `a ≠ 0`, they have no common
kernel vector, and `n ≥ m k`. Then the range of `L y = (X† y, X† Aⱼ y)` is the whole kernel of the
stationarity relation, so there is `Ψ` with `X† Ψ = 0` and `X† Aⱼ Ψ = aⱼ • 1`. The directions
`Ψ (i H)`, `H` Hermitian, have vanishing first variation, and over the Hermitian family
`E_pq + E_qp`, `i (E_pq - E_qp)` the second variations sum to `-8 ‖Ψ‖² · loss < 0`.
-/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RankK


variable {n m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-! ### The averaging identity over a Hermitian family -/

theorem sum_single_diag (c : ℂ) : ∑ p : κ, Matrix.single p p c = c • (1 : Matrix κ κ ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · have : ∀ p : κ, ¬ (p = i ∧ p = j) := fun p hp => h (hp.1.symm.trans hp.2)
    simp [h, this]

/-- The first Hermitian family. -/
def H1 (p q : κ) : Matrix κ κ ℂ := Matrix.single p q 1 + Matrix.single q p 1

/-- The second Hermitian family. -/
def H2 (p q : κ) : Matrix κ κ ℂ := I • (Matrix.single p q 1 - Matrix.single q p 1)

theorem H1_herm (p q : κ) : (H1 p q)ᴴ = H1 p q := by
  simp [H1, Matrix.conjTranspose_add, Matrix.conjTranspose_single, add_comm]

theorem H2_herm (p q : κ) : (H2 p q)ᴴ = H2 p q := by
  simp only [H2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_single,
    star_one]
  rw [show star I = -I from Complex.conj_I]
  rw [neg_smul, ← smul_neg, neg_sub]

theorem herm_avg (B : Matrix κ κ ℂ) :
    ∑ p, ∑ q, (H1 p q * B * H1 p q + H2 p q * B * H2 p q) = (4 * trace B) • 1 := by
  have key : ∀ E F : Matrix κ κ ℂ, (E + F) * B * (E + F) + (I • (E - F)) * B * (I • (E - F)) =
      (2 : ℂ) • (E * B * F) + (2 : ℂ) • (F * B * E) := by
    intro E F
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [two_smul]
    noncomm_ring
  have e1 : ∀ p q : κ, Matrix.single p q (1 : ℂ) * B * Matrix.single q p 1 =
      Matrix.single p p (B q q) := by
    intro p q
    rw [Matrix.single_mul_mul_single]; simp
  simp only [H1, H2, key, e1, Finset.sum_add_distrib, ← Finset.smul_sum]
  have s1 : ∑ p : κ, ∑ q : κ, Matrix.single p p (B q q) = trace B • (1 : Matrix κ κ ℂ) := by
    have : ∀ p : κ, ∑ q : κ, Matrix.single p p (B q q) = Matrix.single p p (trace B) := by
      intro p
      ext i j
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.trace, Matrix.diag]
      by_cases h : p = i ∧ p = j <;> simp [h]
    simp only [this, sum_single_diag]
  have s2 : ∑ p : κ, ∑ q : κ, Matrix.single q q (B p p) = trace B • (1 : Matrix κ κ ℂ) := by
    rw [Finset.sum_comm]; exact s1
  rw [s1, s2, smul_smul, ← add_smul]
  congr 1
  ring

/-! ### Real linear dependence of many traceless Hermitian matrices -/

theorem exists_real_dep [Nonempty κ] (T : Fin m → Matrix κ κ ℂ) (hT : ∀ j, (T j)ᴴ = T j)
    (ht : ∀ j, trace (T j) = 0) (hm : Fintype.card κ * Fintype.card κ ≤ m) :
    ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∑ j, ((a j : ℝ) : ℂ) • T j = 0 := by
  classical
  let Φ : ((Fin m → ℂ) × ℂ) →ₗ[ℂ] Matrix κ κ ℂ :=
    { toFun := fun v => ∑ j, v.1 j • T j + v.2 • 1
      map_add' := fun v w => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c v => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add, Finset.smul_sum] }
  have hdim : Module.finrank ℂ (Matrix κ κ ℂ) < Module.finrank ℂ ((Fin m → ℂ) × ℂ) := by
    simp only [Module.finrank_matrix, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Module.finrank_self, mul_one]
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim)
  obtain ⟨β, t⟩ := v
  rw [LinearMap.mem_ker] at hv
  have hv' : ∑ j, β j • T j + t • (1 : Matrix κ κ ℂ) = 0 := hv
  have hk : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht0 : t = 0 := by
    have h0 := congrArg trace hv'
    rw [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one,
      Matrix.trace_zero] at h0
    have h1 : ∑ j, trace (β j • T j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [Matrix.trace_smul, ht, smul_zero]
    rw [h1, zero_add, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right hk
  subst ht0
  have hβ : ∑ j, β j • T j = 0 := by simpa using hv'
  have hβ0 : β ≠ 0 := fun h => hv0 (by rw [h]; rfl)
  have hβs : ∑ j, star (β j) • T j = 0 := by
    have := congrArg Matrix.conjTranspose hβ
    simpa [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hT] using this
  have hre : ∑ j, (((β j).re : ℝ) : ℂ) • T j = 0 := by
    have e : ∀ j, (((β j).re : ℝ) : ℂ) • T j = (1 / 2 : ℂ) • (β j • T j + star (β j) • T j) := by
      intro j
      rw [← add_smul, smul_smul]
      congr 1
      apply Complex.ext <;> simp <;> ring
    simp only [e, ← Finset.smul_sum, Finset.sum_add_distrib, hβ, hβs, add_zero, smul_zero]
  have him : ∑ j, (((β j).im : ℝ) : ℂ) • T j = 0 := by
    have e : ∀ j, (((β j).im : ℝ) : ℂ) • T j =
        (-I / 2 : ℂ) • (β j • T j - star (β j) • T j) := by
      intro j
      rw [← sub_smul, smul_smul]
      congr 1
      apply Complex.ext <;> simp <;> ring
    simp only [e, ← Finset.smul_sum, Finset.sum_sub_distrib, hβ, hβs, sub_zero, smul_zero]
  by_cases h : (fun j => (β j).re) = 0
  · refine ⟨fun j => (β j).im, ?_, him⟩
    intro h2
    apply hβ0
    funext j
    exact Complex.ext (congrFun h j) (congrFun h2 j)
  · exact ⟨fun j => (β j).re, h, hre⟩

/-! ### Lemma A -/

/-- **Lemma A.** A minimizer with positive loss whose traceless compressions are real-linearly
dependent and have no common kernel vector cannot exist when `n ≥ m k`. -/
theorem lemmaA [Nonempty κ] (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j)ᴴ = A j) (X : Matrix (Fin n) κ ℂ) (hX : Xᴴ * X = 1)
    (hmin : ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X')
    (hpos : 0 < obj A X)
    (hker : comKer (fun j => tl (M0 A X j)) = ⊥)
    (a : Fin m → ℝ) (ha : a ≠ 0) (hdep : ∑ j, ((a j : ℝ) : ℂ) • tl (M0 A X j) = 0)
    (hn : m * Fintype.card κ ≤ n) : False := by
  classical
  set T : Fin m → Matrix κ κ ℂ := fun j => tl (M0 A X j) with hTdef
  have hT : ∀ j, (T j)ᴴ = T j := fun j => tl_herm (compress_herm (hA j) X)
  set V := ∑ j, A j * X * T j with hV
  set S := Xᴴ * V with hS
  have hstat : V = X * S := stationary A hA X hX hmin
  let Bm : Matrix κ (Option (Fin m) × κ) ℂ := Matrix.of fun c p =>
    Option.elim p.1 (-(Sᴴ c p.2)) (fun j => T j c p.2)
  let L := Lmap A X
  have hLinj : Function.Injective L := Lmap_injective A hA X hX hmin hpos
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
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Bm, L, Lmap,
        Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk, Option.elim, Matrix.neg_apply]
    have e3 : (-(Sᴴ) *ᵥ (Xᴴ *ᵥ y)) + ∑ j, (T j *ᵥ ((Xᴴ * A j) *ᵥ y)) =
        (-(Sᴴ * Xᴴ) + ∑ j, T j * (Xᴴ * A j)) *ᵥ y := by
      rw [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mul]
      simp only [Matrix.mulVec_mulVec]
    rw [e2, ← Finset.sum_apply, ← Pi.add_apply, e3, hmat, Matrix.zero_mulVec]
  have hkerB : LinearMap.ker (Bmᴴ).mulVecLin ≤ comKer T := by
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
  have hk0 : Module.finrank ℂ (LinearMap.ker (Bmᴴ).mulVecLin) = 0 := by
    have := Submodule.finrank_mono hkerB
    rw [hker, finrank_bot] at this
    omega
  have hk2 := LinearMap.finrank_range_add_finrank_ker (Bmᴴ).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, hk0, add_zero] at hk2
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
  have h3 := LinearMap.finrank_range_add_finrank_ker Bm.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin] at h3
  have h4 : (m + 1) * Fintype.card κ = m * Fintype.card κ + Fintype.card κ := by ring
  have hle : Module.finrank ℂ (LinearMap.ker Bm.mulVecLin) ≤
      Module.finrank ℂ (LinearMap.range L) := by omega
  have heq : LinearMap.range L = LinearMap.ker Bm.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hrange hle
  -- the columns of `Ψ`
  have hcol : ∀ c : κ, ∃ y : Fin n → ℂ, Xᴴ *ᵥ y = 0 ∧
      ∀ j, (Xᴴ * A j) *ᵥ y = ((a j : ℝ) : ℂ) • Pi.single c 1 := by
    intro c
    let t : Option (Fin m) × κ → ℂ := fun p =>
      Option.elim p.1 0 (fun j => ((a j : ℝ) : ℂ) * (Pi.single c 1 : κ → ℂ) p.2)
    have ht : t ∈ LinearMap.ker Bm.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext b
      have e : (Bm *ᵥ t) b = ((∑ j, ((a j : ℝ) : ℂ) • T j) *ᵥ (Pi.single c 1 : κ → ℂ)) b := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Bm, t,
          Matrix.of_apply, Option.elim, mul_zero, Finset.sum_const_zero, zero_add,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e, hdep, Matrix.zero_mulVec]
    rw [← heq] at ht
    obtain ⟨y, hy⟩ := ht
    refine ⟨y, ?_, fun j => ?_⟩
    · funext b
      have := congrFun hy (none, b)
      rwa [Lmap_none] at this
    · funext b
      have := congrFun hy (some j, b)
      rw [Lmap_some] at this
      rw [this]
      simp [t]
  choose ycol hy1 hy2 using hcol
  let Ψ : Matrix (Fin n) κ ℂ := Matrix.of fun l c => ycol c l
  have hXΨ : Xᴴ * Ψ = 0 := by
    ext b c
    have := congrFun (hy1 c) b
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Ψ] using this
  have hXAΨ : ∀ j, Xᴴ * A j * Ψ = ((a j : ℝ) : ℂ) • 1 := by
    intro j
    ext b c
    have := congrFun (hy2 c j) b
    have e : (Xᴴ * A j * Ψ) b c = ((Xᴴ * A j) *ᵥ ycol c) b := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Ψ]
    rw [e, this]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have hΨA : ∀ j, Ψᴴ * A j * X = ((a j : ℝ) : ℂ) • 1 := by
    intro j
    have := congrArg Matrix.conjTranspose (hXAΨ j)
    simpa [Matrix.conjTranspose_mul, hA j, Matrix.mul_assoc, Matrix.conjTranspose_smul] using this
  have hΨ0 : Ψ ≠ 0 := by
    intro h
    apply ha
    funext j
    have := hXAΨ j
    rw [h, Matrix.mul_zero] at this
    obtain ⟨b⟩ := ‹Nonempty κ›
    have h0 := congrFun (congrFun this b) b
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h0
    show a j = 0
    exact_mod_cast h0.symm
  -- directions `Ψ (i H)` for Hermitian `H`
  have hdir : ∀ H : Matrix κ κ ℂ, Hᴴ = H → 0 ≤ ∑ j, (2 * (trace (T j * (H * (Ψᴴ * A j * Ψ) * H)) -
      trace (T j * (H * (Ψᴴ * Ψ) * H * M0 A X j)))).re := by
    intro H hH
    set Y := Ψ * (I • H) with hY
    have hXY : Xᴴ * Y = 0 := by rw [hY, ← Matrix.mul_assoc, hXΨ, Matrix.zero_mul]
    have hYh : Yᴴ = (-I) • (H * Ψᴴ) := by
      rw [hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hH, Matrix.smul_mul]
      congr 1
    have hM1 : ∀ j, M1 A X Y j = 0 := by
      intro j
      unfold M1
      have e1 : Xᴴ * A j * Y = (((a j : ℝ) : ℂ) * I) • H := by
        rw [hY, ← Matrix.mul_assoc, hXAΨ, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      have e2 : Yᴴ * A j * X = (-(((a j : ℝ) : ℂ) * I)) • H := by
        rw [hYh, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc Ψᴴ, hΨA, Matrix.mul_smul, Matrix.mul_one, smul_smul]
        congr 1
        ring
      rw [e1, e2, ← add_smul]
      simp
    have hge := (second_order A X Y hX (skew_of_orth hXY) hmin).2
    have he : e2 A X Y = ∑ j, (2 * (trace (T j * (H * (Ψᴴ * A j * Ψ) * H)) -
        trace (T j * (H * (Ψᴴ * Ψ) * H * M0 A X j)))).re := by
      unfold e2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hM1, Nk_zero, zero_add]
      have c1 : M2 A Y j = H * (Ψᴴ * A j * Ψ) * H := by
        unfold M2
        rw [hYh, hY]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        rw [show I * -I = (1 : ℂ) by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
      have c2 : Yᴴ * Y = H * (Ψᴴ * Ψ) * H := by
        rw [hYh, hY]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        rw [show I * -I = (1 : ℂ) by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
      rw [c1, c2, Matrix.mul_sub, Matrix.trace_sub]
    rw [he] at hge
    exact hge
  -- sum over the Hermitian family
  have hfam : 0 ≤ ∑ p : κ, ∑ q : κ,
      ((∑ j, (2 * (trace (T j * (H1 p q * (Ψᴴ * A j * Ψ) * H1 p q)) -
        trace (T j * (H1 p q * (Ψᴴ * Ψ) * H1 p q * M0 A X j)))).re) +
       (∑ j, (2 * (trace (T j * (H2 p q * (Ψᴴ * A j * Ψ) * H2 p q)) -
        trace (T j * (H2 p q * (Ψᴴ * Ψ) * H2 p q * M0 A X j)))).re)) :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      add_nonneg (hdir _ (H1_herm p q)) (hdir _ (H2_herm p q))
  have hval : ∑ p : κ, ∑ q : κ,
      ((∑ j, (2 * (trace (T j * (H1 p q * (Ψᴴ * A j * Ψ) * H1 p q)) -
        trace (T j * (H1 p q * (Ψᴴ * Ψ) * H1 p q * M0 A X j)))).re) +
       (∑ j, (2 * (trace (T j * (H2 p q * (Ψᴴ * A j * Ψ) * H2 p q)) -
        trace (T j * (H2 p q * (Ψᴴ * Ψ) * H2 p q * M0 A X j)))).re)) =
      -(8 * (trace (Ψᴴ * Ψ)).re * obj A X) := by
    have hj : ∀ j, ∑ p : κ, ∑ q : κ,
        ((2 * (trace (T j * (H1 p q * (Ψᴴ * A j * Ψ) * H1 p q)) -
          trace (T j * (H1 p q * (Ψᴴ * Ψ) * H1 p q * M0 A X j)))) +
         (2 * (trace (T j * (H2 p q * (Ψᴴ * A j * Ψ) * H2 p q)) -
          trace (T j * (H2 p q * (Ψᴴ * Ψ) * H2 p q * M0 A X j))))) =
        -(8 * trace (Ψᴴ * Ψ) * Nk (M0 A X j)) := by
      intro j
      have r1 : ∀ (G H : Matrix κ κ ℂ), trace (T j * (H * G * H)) = trace (G * (H * T j * H)) := by
        intro G H
        rw [show T j * (H * G * H) = (T j * H) * (G * H) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        rw [show G * H * (T j * H) = G * (H * T j * H) by simp only [Matrix.mul_assoc]]
      have r2 : ∀ (G H : Matrix κ κ ℂ), trace (T j * (H * G * H * M0 A X j)) =
          trace (G * (H * (M0 A X j * T j) * H)) := by
        intro G H
        rw [show T j * (H * G * H * M0 A X j) = (T j * H) * (G * (H * M0 A X j)) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        rw [show G * (H * M0 A X j) * (T j * H) = G * (H * (M0 A X j * T j) * H) by
          simp only [Matrix.mul_assoc]]
      simp only [r1, r2]
      have s1 := herm_avg (T j)
      have s2 := herm_avg (M0 A X j * T j)
      have t1 : ∑ p : κ, ∑ q : κ, (trace ((Ψᴴ * A j * Ψ) * (H1 p q * T j * H1 p q)) +
          trace ((Ψᴴ * A j * Ψ) * (H2 p q * T j * H2 p q))) = 0 := by
        simp only [← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.trace_sum, ← Matrix.mul_sum]
        rw [s1, trace_tl, mul_zero, zero_smul, Matrix.mul_zero, Matrix.trace_zero]
      have t2 : ∑ p : κ, ∑ q : κ, (trace ((Ψᴴ * Ψ) * (H1 p q * (M0 A X j * T j) * H1 p q)) +
          trace ((Ψᴴ * Ψ) * (H2 p q * (M0 A X j * T j) * H2 p q))) =
          4 * Nk (M0 A X j) * trace (Ψᴴ * Ψ) := by
        simp only [← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.trace_sum, ← Matrix.mul_sum]
        rw [s2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
          Matrix.trace_mul_comm (M0 A X j), ← Nk_eq_trace_tl_mul]
      calc _ = 2 * (∑ p : κ, ∑ q : κ, (trace ((Ψᴴ * A j * Ψ) * (H1 p q * T j * H1 p q)) +
              trace ((Ψᴴ * A j * Ψ) * (H2 p q * T j * H2 p q)))) -
            2 * (∑ p : κ, ∑ q : κ, (trace ((Ψᴴ * Ψ) * (H1 p q * (M0 A X j * T j) * H1 p q)) +
              trace ((Ψᴴ * Ψ) * (H2 p q * (M0 A X j * T j) * H2 p q)))) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            ring
        _ = -(8 * trace (Ψᴴ * Ψ) * Nk (M0 A X j)) := by rw [t1, t2]; ring
    have him := im_trace_self Ψ
    calc _ = ∑ j, (∑ p : κ, ∑ q : κ,
          ((2 * (trace (T j * (H1 p q * (Ψᴴ * A j * Ψ) * H1 p q)) -
            trace (T j * (H1 p q * (Ψᴴ * Ψ) * H1 p q * M0 A X j)))) +
           (2 * (trace (T j * (H2 p q * (Ψᴴ * A j * Ψ) * H2 p q)) -
            trace (T j * (H2 p q * (Ψᴴ * Ψ) * H2 p q * M0 A X j)))))).re := by
          simp only [Complex.re_sum, Complex.add_re, ← Finset.sum_add_distrib]
          exact (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm
      _ = -(8 * (trace (Ψᴴ * Ψ)).re * obj A X) := by
          simp only [hj]
          unfold obj
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Complex.mul_re, him, M0]
  rw [hval] at hfam
  have hΨpos : 0 < (trace (Ψᴴ * Ψ)).re := by
    have hnn := re_trace_self_nonneg Ψ
    have hne : (trace (Ψᴴ * Ψ)).re ≠ 0 := fun h0 => hΨ0 (eq_zero_of_re_trace_self h0)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  nlinarith [mul_pos hΨpos hpos]

end RankK
