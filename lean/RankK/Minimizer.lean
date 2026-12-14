import RankK.Loss

/-!
# Consequences of minimality for rank-k frames

* `obj_pos`: the loss is positive unless every compression is scalar.
* `no_common_orth` (Zhang's rotation lemma): at a minimizer with positive loss, no nonzero `y` is
  orthogonal to the columns of `X` and of every `Aⱼ X`.
* `stationary`: `∑ⱼ Aⱼ X Tⱼ = X S` for `S = X† ∑ⱼ Aⱼ X Tⱼ`.
* `exists_common_kernel`: if moreover `n > m k`, the traceless parts `Tⱼ` have a common nonzero
  kernel vector.
-/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RankK

variable {n m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem re_star_mul (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [Complex.normSq_apply, Complex.mul_re]

theorem im_star_mul (z : ℂ) : (star z * z).im = 0 := by
  simp [Complex.mul_im]
  ring

theorem trace_tl [Nonempty κ] (M : Matrix κ κ ℂ) : trace (tl M) = 0 := by
  have hk : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold tl
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp
  ring

theorem Nk_eq_trace_tl_sq [Nonempty κ] (M : Matrix κ κ ℂ) : Nk M = trace (tl M * tl M) := by
  rw [Nk_eq_trace_tl_mul]
  conv_rhs => rw [show tl M * tl M = tl M * M - (trace M / (Fintype.card κ : ℂ)) • tl M by
    unfold tl; rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]]
  rw [Matrix.trace_sub, Matrix.trace_smul, trace_tl, smul_zero, sub_zero]

theorem tl_herm {M : Matrix κ κ ℂ} (hM : Mᴴ = M) : (tl M)ᴴ = tl M := by
  have htr : star (trace M) = trace M := by rw [← Matrix.trace_conjTranspose, hM]
  unfold tl
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hM,
    star_div₀, htr, star_natCast]

theorem trace_herm_sq_re {T : Matrix κ κ ℂ} (hT : Tᴴ = T) :
    (trace (T * T)).re = ∑ a, ∑ b, Complex.normSq (T a b) := by
  have e : ∀ a b, T b a = star (T a b) := fun a b => by
    have := congrFun (congrFun hT b) a
    simpa [Matrix.conjTranspose_apply] using this.symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [e a b, mul_comm, re_star_mul]

theorem Nk_re_nonneg [Nonempty κ] {M : Matrix κ κ ℂ} (hM : Mᴴ = M) : 0 ≤ (Nk M).re := by
  rw [Nk_eq_trace_tl_sq, trace_herm_sq_re (tl_herm hM)]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _

theorem Nk_re_pos [Nonempty κ] {M : Matrix κ κ ℂ} (hM : Mᴴ = M) (h : tl M ≠ 0) :
    0 < (Nk M).re := by
  rw [Nk_eq_trace_tl_sq, trace_herm_sq_re (tl_herm hM)]
  obtain ⟨a, b, hab⟩ : ∃ a b, tl M a b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (Matrix.ext hc)
  have hpos : 0 < Complex.normSq (tl M a b) := Complex.normSq_pos.mpr hab
  calc (0 : ℝ) < Complex.normSq (tl M a b) := hpos
    _ ≤ ∑ b', Complex.normSq (tl M a b') :=
        Finset.single_le_sum (f := fun b' => Complex.normSq (tl M a b'))
          (fun b' _ => Complex.normSq_nonneg _) (Finset.mem_univ b)
    _ ≤ ∑ a', ∑ b', Complex.normSq (tl M a' b') :=
        Finset.single_le_sum (f := fun a' => ∑ b', Complex.normSq (tl M a' b'))
          (fun a' _ => Finset.sum_nonneg fun b' _ => Complex.normSq_nonneg _) (Finset.mem_univ a)

theorem compress_herm {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A) (X : Matrix (Fin n) κ ℂ) :
    (Xᴴ * A * X)ᴴ = Xᴴ * A * X := by
  simp [Matrix.conjTranspose_mul, hA, Matrix.mul_assoc]

theorem obj_nonneg [Nonempty κ] (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j)ᴴ = A j)
    (X : Matrix (Fin n) κ ℂ) : 0 ≤ obj A X :=
  Finset.sum_nonneg fun j _ => Nk_re_nonneg (compress_herm (hA j) X)

theorem obj_pos [Nonempty κ] (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j)ᴴ = A j)
    (X : Matrix (Fin n) κ ℂ) (h : ∃ j, ∀ c : ℂ, Xᴴ * A j * X ≠ c • 1) : 0 < obj A X := by
  obtain ⟨j0, hj0⟩ := h
  have ht : tl (Xᴴ * A j0 * X) ≠ 0 := by
    intro h0
    apply hj0 (trace (Xᴴ * A j0 * X) / (Fintype.card κ : ℂ))
    unfold tl at h0
    exact sub_eq_zero.mp h0
  calc 0 < (Nk (Xᴴ * A j0 * X)).re := Nk_re_pos (compress_herm (hA j0) X) ht
    _ ≤ obj A X := Finset.single_le_sum (f := fun j => (Nk (Xᴴ * A j * X)).re)
        (fun j _ => Nk_re_nonneg (compress_herm (hA j) X)) (Finset.mem_univ j0)

/-! ### Zhang's rotation lemma -/

/-- The row vector `e_a`. -/
def ea (a : κ) : Matrix (Fin 1) κ ℂ := Matrix.of fun _ b => if b = a then 1 else 0

theorem sum_ea (c : Matrix (Fin 1) (Fin 1) ℂ) :
    ∑ a, (ea a)ᴴ * c * ea a = c 0 0 • (1 : Matrix κ κ ℂ) := by
  ext b b'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ea, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_one, Fin.isValue, smul_eq_mul]
  by_cases h : b = b'
  · subst h; simp [Finset.sum_ite_eq']
  · simp [h, apply_ite star]

theorem eq_zero_of_re_trace_self {p q : Type} [Fintype p] [Fintype q] {Y : Matrix p q ℂ}
    (h : (trace (Yᴴ * Y)).re = 0) : Y = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, re_star_mul] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun k _ =>
    Complex.normSq_nonneg _)).mp h
  ext i k
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp
    (h0 k (Finset.mem_univ _)) i (Finset.mem_univ _)
  simpa using h1

theorem re_trace_self_nonneg {p q : Type} [Fintype p] [Fintype q] (Y : Matrix p q ℂ) :
    0 ≤ (trace (Yᴴ * Y)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, re_star_mul]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _

theorem im_trace_self {p q : Type} [Fintype p] [Fintype q] (Y : Matrix p q ℂ) :
    (trace (Yᴴ * Y)).im = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.im_sum, im_star_mul, Finset.sum_const_zero]

theorem skew_of_orth {X Z : Matrix (Fin n) κ ℂ} (h : Xᴴ * Z = 0) : Xᴴ * Z + Zᴴ * X = 0 := by
  have e : Zᴴ * X = (Xᴴ * Z)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [e, h, Matrix.conjTranspose_zero, add_zero]

/-- **Zhang's rotation lemma.** At a minimizer with positive loss, a vector orthogonal to the
columns of `X` and of every `Aⱼ X` is zero. -/
theorem no_common_orth [Nonempty κ] (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j)ᴴ = A j) (X : Matrix (Fin n) κ ℂ) (hX : Xᴴ * X = 1)
    (hmin : ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X')
    (hpos : 0 < obj A X) (y : Matrix (Fin n) (Fin 1) ℂ) (h1 : Xᴴ * y = 0)
    (h2 : ∀ j, Xᴴ * A j * y = 0) : y = 0 := by
  by_contra hy
  have hXZ : ∀ a : κ, Xᴴ * (y * ea a) = 0 := fun a => by
    rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have hge : ∀ a : κ, 0 ≤ e2 A X (y * ea a) := fun a =>
    (second_order A X _ hX (skew_of_orth (hXZ a)) hmin).2
  have hM1 : ∀ (a : κ) j, M1 A X (y * ea a) j = 0 := by
    intro a j
    have e1 : Xᴴ * A j * (y * ea a) = 0 := by rw [← Matrix.mul_assoc, h2, Matrix.zero_mul]
    have e2' : (y * ea a)ᴴ * A j * X = (Xᴴ * A j * (y * ea a))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA j,
        Matrix.mul_assoc]
    unfold M1
    rw [e2', e1, Matrix.conjTranspose_zero, add_zero]
  set h : Fin m → Matrix (Fin 1) (Fin 1) ℂ := fun j => yᴴ * A j * y
  set s : Matrix (Fin 1) (Fin 1) ℂ := yᴴ * y
  have he2 : ∀ a : κ, e2 A X (y * ea a) = ∑ j, (2 * trace (tl (M0 A X j) *
      ((ea a)ᴴ * h j * ea a - (ea a)ᴴ * s * ea a * M0 A X j))).re := by
    intro a
    unfold e2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM1, Nk_zero, zero_add]
    congr 3
    unfold M2
    simp only [h, s, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hsum : ∑ a, e2 A X (y * ea a) = -(2 * (s 0 0).re * obj A X) := by
    simp only [he2]
    rw [Finset.sum_comm]
    have hj : ∀ j, ∑ a, (2 * trace (tl (M0 A X j) *
        ((ea a)ᴴ * h j * ea a - (ea a)ᴴ * s * ea a * M0 A X j))).re =
        -(2 * (s 0 0).re * (Nk (M0 A X j)).re) := by
      intro j
      rw [← Complex.re_sum, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
        Finset.sum_sub_distrib, ← Finset.sum_mul, sum_ea, sum_ea, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, trace_tl,
        smul_zero, zero_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.one_mul, ← Nk_eq_trace_tl_mul]
      have hs : (s 0 0).im = 0 := by
        have := im_trace_self y
        simpa [Matrix.trace, Fin.sum_univ_one, s] using this
      simp [Complex.mul_re, hs]
      ring
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rfl
  have hspos : 0 < (s 0 0).re := by
    have hnn := re_trace_self_nonneg y
    have hne : (trace (yᴴ * y)).re ≠ 0 := fun h0 => hy (eq_zero_of_re_trace_self h0)
    have : (trace (yᴴ * y)).re = (s 0 0).re := by simp [Matrix.trace, s]
    rw [this] at hnn hne
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hge' : 0 ≤ ∑ a, e2 A X (y * ea a) := Finset.sum_nonneg fun a _ => hge a
  rw [hsum] at hge'
  nlinarith [mul_pos hspos hpos]

/-! ### Stationarity -/

theorem re_trace_mul_herm {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A)
    {T : Matrix κ κ ℂ} (hT : Tᴴ = T) (X Y : Matrix (Fin n) κ ℂ) :
    (trace (T * (Xᴴ * A * Y))).re = (trace (Yᴴ * (A * X * T))).re := by
  have h1 : trace (T * (Xᴴ * A * Y)) = star (trace (Yᴴ * (A * X * T))) := by
    rw [← Matrix.trace_conjTranspose]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA, hT,
      Matrix.mul_assoc]
  rw [h1]
  exact Complex.conj_re _

theorem stationary (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j)ᴴ = A j)
    (X : Matrix (Fin n) κ ℂ) (hX : Xᴴ * X = 1)
    (hmin : ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X') :
    ∑ j, A j * X * tl (M0 A X j) = X * (Xᴴ * ∑ j, A j * X * tl (M0 A X j)) := by
  set V := ∑ j, A j * X * tl (M0 A X j) with hV
  have hT : ∀ j, (tl (M0 A X j))ᴴ = tl (M0 A X j) := fun j => tl_herm (compress_herm (hA j) X)
  have he1 : ∀ Y : Matrix (Fin n) κ ℂ, e1 A X Y = 4 * (trace (Yᴴ * V)).re := by
    intro Y
    unfold e1
    have hterm : ∀ j, (2 * trace (tl (M0 A X j) * M1 A X Y j)).re =
        4 * (trace (Yᴴ * (A j * X * tl (M0 A X j)))).re := by
      intro j
      unfold M1
      rw [Matrix.mul_add, Matrix.trace_add, Complex.mul_re, Complex.add_re,
        re_trace_mul_herm (hA j) (hT j) X Y]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, ← Complex.re_sum,
      ← Matrix.trace_sum, ← Matrix.mul_sum]
  set Y := V - X * (Xᴴ * V) with hYdef
  have hXY : Xᴴ * Y = 0 := by
    rw [hYdef, Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul, sub_self]
  have h0 : (trace (Yᴴ * V)).re = 0 := by
    have := (second_order A X Y hX (skew_of_orth hXY) hmin).1
    rw [he1] at this; linarith
  have h1 : (trace (Yᴴ * (X * (Xᴴ * V)))).re = 0 := by
    have e : Yᴴ * X = 0 := by
      have := congrArg Matrix.conjTranspose hXY
      simpa [Matrix.conjTranspose_mul] using this
    rw [← Matrix.mul_assoc, e, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  have hYY : (trace (Yᴴ * Y)).re = 0 := by
    conv_lhs => rw [hYdef]
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ← hYdef, h0, h1, sub_zero]
  have := eq_zero_of_re_trace_self hYY
  rw [hYdef, sub_eq_zero] at this
  exact this

/-! ### The rank argument -/

/-- If the traceless parts had no common kernel vector, the stationarity relation `M B = 0`
would bound `n ≤ m k`. -/
theorem exists_common_kernel [Nonempty κ] (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j)ᴴ = A j) (X : Matrix (Fin n) κ ℂ) (hX : Xᴴ * X = 1)
    (hmin : ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X')
    (hpos : 0 < obj A X) (hn : m * Fintype.card κ < n) :
    ∃ v : κ → ℂ, v ≠ 0 ∧ ∀ j, tl (M0 A X j) *ᵥ v = 0 := by
  classical
  by_contra hc
  push Not at hc
  set T : Fin m → Matrix κ κ ℂ := fun j => tl (M0 A X j) with hTdef
  have hT : ∀ j, (T j)ᴴ = T j := fun j => tl_herm (compress_herm (hA j) X)
  set V := ∑ j, A j * X * T j with hV
  set S := Xᴴ * V with hS
  have hstat : V = X * S := stationary A hA X hX hmin
  -- the matrix `B†` (columns indexed by `Option (Fin m) × κ`)
  let Bm : Matrix κ (Option (Fin m) × κ) ℂ := Matrix.of fun c p =>
    Option.elim p.1 (-(Sᴴ c p.2)) (fun j => T j c p.2)
  -- the map `y ↦ (X† y, X† Aⱼ y)`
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
  -- `B† ∘ L = 0`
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
  -- `B` is injective
  have hBinj : Function.Injective (Bmᴴ).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    obtain ⟨j, hj⟩ := hc v hv0
    apply hj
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
  have hrankB : Bm.rank = Fintype.card κ := by
    rw [← Matrix.rank_conjTranspose]
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hBinj, Module.finrank_fintype_fun_eq_card]
  -- count
  have hrange : LinearMap.range L ≤ LinearMap.ker Bm.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hBL y
  have h1 : Module.finrank ℂ (LinearMap.range L) = n := by
    rw [LinearMap.finrank_range_of_inj hLinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have h2 := Submodule.finrank_mono hrange
  have h3 := LinearMap.finrank_range_add_finrank_ker Bm.mulVecLin
  have h4 : Module.finrank ℂ (LinearMap.range Bm.mulVecLin) = Fintype.card κ := hrankB
  rw [h4, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin] at h3
  rw [h1] at h2
  have : n ≤ m * Fintype.card κ := by nlinarith
  omega

end RankK
