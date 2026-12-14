import Mathlib

/-!
# The loss of a rank-`k` frame and the second-order condition at a minimizer

For a finite index type `κ` (`k = card κ`) and matrices `A j`, the loss of an `n × κ` frame `X` is
`obj A X = ∑ⱼ Re Nk (Xᴴ Aⱼ X)`, where `Nk M = tr(M²) - (tr M)²/k` is the squared Frobenius norm of
the traceless part when `M` is Hermitian.

* `exists_minimizer`: the loss has a global minimizer over frames.
* `second_order`: at a global minimizer `X`, for every `Z` with `Xᴴ Z + Zᴴ X = 0` the first variation
  `e1` vanishes and the second variation `e2` is nonnegative.

The proof of `second_order` compares `X` with the frame `(X + tZ) T`, where `T` normalizes the Gram
matrix `G = 1 + t² ZᴴZ` (that is `Tᴴ G T = 1`), and expands `Nk (G⁻¹ M)` to second order in `t` with
a remainder that is continuous at `t = 0`.
-/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RankK

variable {n m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-! ### Traceless part and the quadratic form `Nk` -/

/-- Traceless part. -/
noncomputable def tl (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  M - (trace M / (Fintype.card κ : ℂ)) • 1

/-- `tr(M²) - (tr M)²/k`. -/
noncomputable def Nk (M : Matrix κ κ ℂ) : ℂ :=
  trace (M * M) - trace M * trace M / (Fintype.card κ : ℂ)

/-- The loss of a frame. -/
noncomputable def obj (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) κ ℂ) : ℝ :=
  ∑ j, (Nk (Xᴴ * A j * X)).re

theorem trace_tl_mul (P Q : Matrix κ κ ℂ) :
    trace (tl P * Q) = trace (P * Q) - trace P * trace Q / (Fintype.card κ : ℂ) := by
  unfold tl
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul]
  ring

theorem Nk_eq_trace_tl_mul (M : Matrix κ κ ℂ) : Nk M = trace (tl M * M) := by
  rw [trace_tl_mul]; rfl

theorem Nk_zero : Nk (0 : Matrix κ κ ℂ) = 0 := by simp [Nk]

/-- Expansion of `Nk` along `P₀ + t P₁ + t² P₂ + t³ W`. -/
theorem Nk_expand (P0 P1 P2 W : Matrix κ κ ℂ) (t : ℂ) :
    Nk (P0 + t • P1 + t ^ 2 • P2 + t ^ 3 • W) =
      Nk P0 + t * (2 * trace (tl P0 * P1)) + t ^ 2 * (Nk P1 + 2 * trace (tl P0 * P2))
        + t ^ 3 * (2 * trace (tl P1 * P2) + 2 * trace (tl P0 * W)
            + t * (Nk P2 + 2 * trace (tl P1 * W)) + t ^ 2 * (2 * trace (tl P2 * W))
            + t ^ 3 * Nk W) := by
  simp only [trace_tl_mul, Nk, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm P1 P0, Matrix.trace_mul_comm P2 P0, Matrix.trace_mul_comm W P0,
    Matrix.trace_mul_comm P2 P1, Matrix.trace_mul_comm W P1, Matrix.trace_mul_comm W P2]
  ring

/-- `Nk` only sees `T Tᴴ M` in a compression `Tᴴ M T`. -/
theorem Nk_conj (T M : Matrix κ κ ℂ) : Nk (Tᴴ * M * T) = Nk (T * Tᴴ * M) := by
  have h1 : trace (Tᴴ * M * T) = trace (T * Tᴴ * M) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : trace (Tᴴ * M * T * (Tᴴ * M * T)) = trace (T * Tᴴ * M * (T * Tᴴ * M)) :=
    calc trace (Tᴴ * M * T * (Tᴴ * M * T)) = trace ((Tᴴ * M * T * (Tᴴ * M)) * T) := by
          simp only [Matrix.mul_assoc]
      _ = trace (T * (Tᴴ * M * T * (Tᴴ * M))) := Matrix.trace_mul_comm _ _
      _ = trace (T * Tᴴ * M * (T * Tᴴ * M)) := by simp only [Matrix.mul_assoc]
  unfold Nk
  rw [h1, h2]

/-! ### Existence of a minimizer -/

theorem frame_entry_norm_le {X : Matrix (Fin n) κ ℂ} (hX : Xᴴ * X = 1) (i : Fin n) (k : κ) :
    ‖X i k‖ ≤ 1 := by
  have h := congrFun (congrFun hX k) k
  rw [Matrix.one_apply_eq, Matrix.mul_apply] at h
  have hre : ∑ l, ‖X l k‖ ^ 2 = 1 := by
    have h2 := congrArg Complex.re h
    simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  have hle : ‖X i k‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (f := fun l => ‖X l k‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (X i k)]

theorem isCompact_frames : IsCompact {X : Matrix (Fin n) κ ℂ | Xᴴ * X = 1} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : κ => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset ?_ ?_
  · have hc : Continuous fun X : Matrix (Fin n) κ ℂ => Xᴴ * X :=
      (continuous_id.matrix_conjTranspose).matrix_mul continuous_id
    exact isClosed_eq hc continuous_const
  · intro X hX i _ k _
    rw [mem_closedBall_zero_iff]
    exact frame_entry_norm_le hX i k

theorem continuous_obj (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    Continuous fun X : Matrix (Fin n) κ ℂ => obj A X := by
  unfold obj Nk
  fun_prop

/-- A global minimizer of the loss exists as soon as `k ≤ n`. -/
theorem exists_minimizer (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (e : κ ↪ Fin n) :
    ∃ X : Matrix (Fin n) κ ℂ, Xᴴ * X = 1 ∧
      ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X' := by
  have hne : ({X : Matrix (Fin n) κ ℂ | Xᴴ * X = 1}).Nonempty := by
    refine ⟨Matrix.of fun i k => if i = e k then 1 else 0, ?_⟩
    ext k l
    simp only [Set.mem_setOf_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases h : k = l
    · subst h; simp
    · have : ∀ i : Fin n, ¬ (i = e k ∧ i = e l) := fun i hi =>
        h (e.injective (hi.1.symm.trans hi.2))
      have h' : ¬ l = k := fun e' => h e'.symm
      simp [h, h', apply_ite star, ← ite_and, this]
  obtain ⟨X, hXS, hmin⟩ := isCompact_frames.exists_isMinOn hne (continuous_obj A).continuousOn
  exact ⟨X, hXS, fun X' hX' => isMinOn_iff.mp hmin X' hX'⟩

/-! ### Normalizing a positive definite Gram matrix -/

theorem mul_conjTranspose_eq_inv {G T : Matrix κ κ ℂ} (h : Tᴴ * G * T = 1) : T * Tᴴ = G⁻¹ := by
  have h1 : T * (Tᴴ * G) = 1 := (_root_.mul_eq_one_comm (a := Tᴴ * G) (b := T)).mp h
  symm
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc]
  exact h1

/-- A positive definite `G` has `T` with `Tᴴ G T = 1` and `T Tᴴ = G⁻¹`. -/
theorem exists_normalizer {G : Matrix κ κ ℂ} (hG : G.PosDef) :
    ∃ T : Matrix κ κ ℂ, Tᴴ * G * T = 1 ∧ T * Tᴴ = G⁻¹ := by
  have hH := hG.isHermitian
  let U : Matrix κ κ ℂ := (hH.eigenvectorUnitary : Matrix κ κ ℂ)
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : G = U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  let d : κ → ℂ := fun i => (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ)
  have hd : ∀ i, d i * ((hH.eigenvalues i : ℝ) : ℂ) * d i = 1 := by
    intro i
    have hpos : 0 < hH.eigenvalues i := hG.eigenvalues_pos i
    have hs : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h2 : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i :=
      Real.mul_self_sqrt hpos.le
    have : (Real.sqrt (hH.eigenvalues i))⁻¹ * hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹
        = 1 := by
      nth_rewrite 2 [← h2]
      field_simp
    simp only [d]
    exact_mod_cast this
  have hdstar : (diagonal d)ᴴ = diagonal d := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    first | done | (funext i; simp [d])
  have hnorm : (U * diagonal d)ᴴ * G * (U * diagonal d) = 1 := by
    have e : (U * diagonal d)ᴴ * G * (U * diagonal d) =
        diagonal d * (Uᴴ * U) * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * U)
          * diagonal d := by
      rw [Matrix.conjTranspose_mul, hdstar]
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
    rw [e, hU1, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact hd i
  exact ⟨U * diagonal d, hnorm, mul_conjTranspose_eq_inv hnorm⟩

/-! ### Variations -/

section variation

variable (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (X Z : Matrix (Fin n) κ ℂ)

noncomputable def M0 (j : Fin m) : Matrix κ κ ℂ := Xᴴ * A j * X
noncomputable def M1 (j : Fin m) : Matrix κ κ ℂ := Zᴴ * A j * X + Xᴴ * A j * Z
noncomputable def M2 (j : Fin m) : Matrix κ κ ℂ := Zᴴ * A j * Z

/-- First variation. -/
noncomputable def e1 : ℝ := ∑ j, (2 * trace (tl (M0 A X j) * M1 A X Z j)).re

/-- Second variation. -/
noncomputable def e2 : ℝ :=
  ∑ j, (Nk (M1 A X Z j) + 2 * trace (tl (M0 A X j) * (M2 A Z j - Zᴴ * Z * M0 A X j))).re

/-- The cubic remainder matrix of `G⁻¹ M(t)`, with `E` standing for `G⁻¹`. -/
noncomputable def Wm (j : Fin m) (t : ℂ) (E : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  -(Zᴴ * Z * M1 A X Z j) - t • (Zᴴ * Z * M2 A Z j)
    + t • (Zᴴ * Z * (Zᴴ * Z) * E * (M0 A X j + t • M1 A X Z j + t ^ 2 • M2 A Z j))

/-- The cubic remainder of the loss. -/
noncomputable def rem (p : ℝ × Matrix κ κ ℂ) : ℝ :=
  ∑ j, (2 * trace (tl (M1 A X Z j) * (M2 A Z j - Zᴴ * Z * M0 A X j))
      + 2 * trace (tl (M0 A X j) * Wm A X Z j (p.1 : ℂ) p.2)
      + (p.1 : ℂ) * (Nk (M2 A Z j - Zᴴ * Z * M0 A X j)
          + 2 * trace (tl (M1 A X Z j) * Wm A X Z j (p.1 : ℂ) p.2))
      + (p.1 : ℂ) ^ 2 * (2 * trace (tl (M2 A Z j - Zᴴ * Z * M0 A X j) * Wm A X Z j (p.1 : ℂ) p.2))
      + (p.1 : ℂ) ^ 3 * Nk (Wm A X Z j (p.1 : ℂ) p.2)).re

theorem continuous_rem : Continuous (rem A X Z) := by
  unfold rem Wm Nk tl
  fun_prop

/-- The Gram matrix of `X + tZ`. -/
noncomputable def Gm (t : ℝ) : Matrix κ κ ℂ := 1 + ((t : ℂ) ^ 2) • (Zᴴ * Z)

theorem posDef_Gm (t : ℝ) : (Gm Z t).PosDef := by
  have h1 : (Zᴴ * Z).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Z
  have h2 : (0 : ℂ) ≤ (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr (sq_nonneg t)
  exact Matrix.PosDef.one.add_posSemidef (h1.smul h2)

theorem Gm_inv (t : ℝ) :
    (Gm Z t)⁻¹ = 1 - ((t : ℂ) ^ 2) • (Zᴴ * Z)
      + ((t : ℂ) ^ 4) • (Zᴴ * Z * (Zᴴ * Z) * (Gm Z t)⁻¹) := by
  have hunit : IsUnit (Gm Z t).det := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_Gm Z t).isUnit
  have h1 : Gm Z t * (Gm Z t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have h2 : (Gm Z t)⁻¹ = 1 - ((t : ℂ) ^ 2) • (Zᴴ * Z * (Gm Z t)⁻¹) := by
    have : (Gm Z t)⁻¹ + ((t : ℂ) ^ 2) • (Zᴴ * Z * (Gm Z t)⁻¹) = 1 := by
      have h1' : (1 + ((t : ℂ) ^ 2) • (Zᴴ * Z)) * (Gm Z t)⁻¹ = 1 := h1
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at h1'
      exact h1'
    exact eq_sub_of_add_eq this
  have h3 : Zᴴ * Z * (Gm Z t)⁻¹ = Zᴴ * Z - ((t : ℂ) ^ 2) • (Zᴴ * Z * (Zᴴ * Z) * (Gm Z t)⁻¹) := by
    conv_lhs => rw [h2]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  conv_lhs => rw [h2, h3]
  rw [smul_sub, smul_smul]
  have : (t : ℂ) ^ 2 * (t : ℂ) ^ 2 = (t : ℂ) ^ 4 := by ring
  rw [this]
  abel

theorem continuousAt_Gm_inv : ContinuousAt (fun t : ℝ => (Gm Z t)⁻¹) 0 := by
  have hG : Continuous fun t : ℝ => Gm Z t := by
    unfold Gm
    fun_prop
  have h0 : Gm Z 0 = 1 := by simp [Gm]
  have hinv : ContinuousAt Inv.inv (Gm Z 0) := by
    apply continuousAt_matrix_inv
    rw [h0, Matrix.det_one]
    have : (Ring.inverse : ℂ → ℂ) = Inv.inv := by
      funext z; exact Ring.inverse_eq_inv z
    rw [this]
    exact continuousAt_inv₀ one_ne_zero
  exact hinv.comp hG.continuousAt

end variation

/-! ### A real-variable lemma -/

/-- If `t b + t² c + t³ ρ(t) ≥ 0` for all `t` with `ρ` continuous at `0`, then `b = 0` and
`c ≥ 0`. -/
theorem coeffs_of_nonneg {b c : ℝ} {ρ : ℝ → ℝ} (hρ : ContinuousAt ρ 0)
    (h : ∀ t : ℝ, 0 ≤ t * b + t ^ 2 * c + t ^ 3 * ρ t) : b = 0 ∧ 0 ≤ c := by
  have hψ : ContinuousAt (fun t : ℝ => b + t * c + t ^ 2 * ρ t) 0 := by fun_prop
  have hψ0 : (fun t : ℝ => b + t * c + t ^ 2 * ρ t) 0 = b := by simp
  have hb1 : 0 ≤ b := by
    have ht : Filter.Tendsto (fun t : ℝ => b + t * c + t ^ 2 * ρ t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds b) := by
      have := hψ.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := h t
    have ht0 : (0 : ℝ) < t := ht
    have : t * (b + t * c + t ^ 2 * ρ t) = t * b + t ^ 2 * c + t ^ 3 * ρ t := by ring
    rw [← this] at h1
    exact nonneg_of_mul_nonneg_right h1 ht0
  have hb2 : b ≤ 0 := by
    have ht : Filter.Tendsto (fun t : ℝ => b + t * c + t ^ 2 * ρ t) (nhdsWithin 0 (Set.Iio 0))
        (nhds b) := by
      have := hψ.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
      simpa using this
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := h t
    have ht0 : t < 0 := ht
    have : t * (b + t * c + t ^ 2 * ρ t) = t * b + t ^ 2 * c + t ^ 3 * ρ t := by ring
    rw [← this] at h1
    by_contra hpos
    push Not at hpos
    nlinarith
  have hb : b = 0 := le_antisymm hb2 hb1
  refine ⟨hb, ?_⟩
  have hφ : ContinuousAt (fun t : ℝ => c + t * ρ t) 0 := by fun_prop
  have hφ0 : (fun t : ℝ => c + t * ρ t) 0 = c := by simp
  have ht : Filter.Tendsto (fun t : ℝ => c + t * ρ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    have := hφ.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h1 := h t
  have ht0 : (0 : ℝ) < t := ht
  have : t ^ 2 * (c + t * ρ t) = t * b + t ^ 2 * c + t ^ 3 * ρ t := by rw [hb]; ring
  rw [← this] at h1
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

/-! ### The second-order condition -/

/-- **Second-order condition.** At a global minimizer `X` of the loss, for every direction `Z`
with `Xᴴ Z + Zᴴ X = 0`, the first variation vanishes and the second variation is nonnegative. -/
theorem second_order (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (X Z : Matrix (Fin n) κ ℂ)
    (hX : Xᴴ * X = 1) (hZ : Xᴴ * Z + Zᴴ * X = 0)
    (hmin : ∀ X' : Matrix (Fin n) κ ℂ, X'ᴴ * X' = 1 → obj A X ≤ obj A X') :
    e1 A X Z = 0 ∧ 0 ≤ e2 A X Z := by
  have hρ : ContinuousAt (fun t : ℝ => rem A X Z (t, (Gm Z t)⁻¹)) 0 :=
    (continuous_rem A X Z).continuousAt.comp
      (continuousAt_id.prodMk (continuousAt_Gm_inv Z))
  refine coeffs_of_nonneg hρ fun t => ?_
  set Y : Matrix (Fin n) κ ℂ := X + (t : ℂ) • Z with hY
  have hstar : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  have hYh : Yᴴ = Xᴴ + (t : ℂ) • Zᴴ := by
    rw [hY, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hstar]
  have hgram : Yᴴ * Y = Gm Z t := by
    have e : Yᴴ * Y = Xᴴ * X + (t : ℂ) • (Xᴴ * Z + Zᴴ * X) + ((t : ℂ) ^ 2) • (Zᴴ * Z) := by
      rw [hYh, hY]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul]
      module
    rw [e, hX, hZ, smul_zero, add_zero]
    rfl
  have hcomp : ∀ j, Yᴴ * A j * Y =
      M0 A X j + (t : ℂ) • M1 A X Z j + ((t : ℂ) ^ 2) • M2 A Z j := by
    intro j
    rw [hYh, hY]
    simp only [M0, M1, M2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul]
    module
  obtain ⟨T, hT1, hT2⟩ := exists_normalizer (posDef_Gm Z t)
  have hframe : (Y * T)ᴴ * (Y * T) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ, hgram,
      ← Matrix.mul_assoc, hT1]
  have hle := hmin (Y * T) hframe
  have hNk : ∀ j, Nk ((Y * T)ᴴ * A j * (Y * T)) =
      Nk (M0 A X j + (t : ℂ) • M1 A X Z j
        + ((t : ℂ) ^ 2) • (M2 A Z j - Zᴴ * Z * M0 A X j)
        + ((t : ℂ) ^ 3) • Wm A X Z j (t : ℂ) (Gm Z t)⁻¹) := by
    intro j
    have e1' : (Y * T)ᴴ * A j * (Y * T) = Tᴴ * (Yᴴ * A j * Y) * T := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e1', Nk_conj, hT2, hcomp]
    congr 1
    conv_lhs => rw [Gm_inv Z t]
    simp only [Wm, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_add, smul_sub, smul_neg, smul_smul, Matrix.mul_assoc]
    module
  have hval : obj A (Y * T) = obj A X + t * e1 A X Z + t ^ 2 * e2 A X Z
      + t ^ 3 * rem A X Z (t, (Gm Z t)⁻¹) := by
    unfold obj e1 e2 rem
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hNk j, Nk_expand]
    have r1 : ∀ z : ℂ, ((t : ℂ) * z).re = t * z.re := fun z => Complex.re_ofReal_mul t z
    have r2 : ∀ z : ℂ, ((t : ℂ) ^ 2 * z).re = t ^ 2 * z.re := fun z => by
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have r3 : ∀ z : ℂ, ((t : ℂ) ^ 3 * z).re = t ^ 3 * z.re := fun z => by
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    simp only [Complex.add_re, r1, r2, r3]
    rfl
  rw [hval] at hle
  linarith

end RankK
