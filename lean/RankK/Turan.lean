import RankK.Large
import RankK.OpSys

/-!
# Quantum anticliques and lower quantum Turán numbers

A quantum `k`-anticlique of an operator system `V ⊆ Mₙ(ℂ)` is a rank-`k` orthogonal projection `P`
with `P V P ⊆ ℂ P`. `lowerTuranK k n` is the least dimension of an operator system in `Mₙ(ℂ)`
without one. In Weaver's notation it is `T↓(n, k - 1)`.

* `anticlique_of_compressions`: common scalar compressions of `D - 1` Hermitian matrices give
  anticliques of operator systems of dimension at most `D`.
* `exists_anticliqueK`, `exists_anticliqueK_gap`, `exists_anticliqueK_C`: the three existence
  theorems.
* `lowerTuranK_le`: block-diagonal systems with blocks smaller than `k` have no anticlique.
* `lowerTuranK_eq_of`, `lowerTuranK_eq_gap`, `lowerTuranK_eq_range`, `lowerTuranK_eq`: exact values.
-/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RankK

/-- A quantum `k`-anticlique of `V`: a rank-`k` orthogonal projection `P` with `P V P ⊆ ℂ · P`. -/
def IsAnticliqueK {n : ℕ} (k : ℕ) (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsRankProj k P ∧ ∀ X ∈ V, ∃ c : ℂ, P * X * P = c • P

/-- Dimensions of operator systems in `Mₙ(ℂ)` with no quantum `k`-anticlique. -/
def noAnticliqueKDims (k n : ℕ) : Set ℕ :=
  {d | ∃ V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ), IsOperatorSystem V ∧
    Module.finrank ℂ V = d ∧ ∀ P, ¬ IsAnticliqueK k V P}

/-- The least dimension of an operator system in `Mₙ(ℂ)` with no quantum `k`-anticlique.
In Weaver's notation this is the lower quantum Turán number `T↓(n, k - 1)`. -/
noncomputable def lowerTuranK (k n : ℕ) : ℕ :=
  sInf (noAnticliqueKDims k n)

/-! ### From scalar compressions to anticliques -/

theorem isRankProj_of_frame {n k : ℕ} {Q : Matrix (Fin n) (Fin k) ℂ} (hQ : Qᴴ * Q = 1) :
    IsRankProj k (Q * Qᴴ) := by
  refine ⟨by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], ?_, ?_⟩
  · calc Q * Qᴴ * (Q * Qᴴ) = Q * (Qᴴ * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᴴ := by rw [hQ, Matrix.mul_one]
  · rw [Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self, hQ,
      Matrix.rank_one, Fintype.card_fin]

/-- If every family of `D - 1` Hermitian matrices has a common rank-`k` scalar compression, then
every operator system of dimension at most `D` has a quantum `k`-anticlique. -/
theorem anticlique_of_compressions {n k D : ℕ} {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hV : IsOperatorSystem V) (hn : 0 < n) (hd : Module.finrank ℂ V ≤ D)
    (hcomp : ∀ A : Fin (D - 1) → Matrix (Fin n) (Fin n) ℂ, (∀ j, (A j)ᴴ = A j) →
      ∃ Q : Matrix (Fin n) (Fin k) ℂ, Qᴴ * Q = 1 ∧ ∀ j, ∃ c : ℂ, Qᴴ * A j * Q = c • 1) :
    ∃ P, IsAnticliqueK k V P := by
  obtain ⟨A, hA, hspan⟩ := exists_herm_family hV
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  -- the identity is not traceless, so the traceless part is a proper subspace
  have hone : (1 : Matrix (Fin n) (Fin n) ℂ) ∉ tracelessPart V := fun h => by
    have h0 := h.2
    rw [Matrix.trace_one, Fintype.card_fin] at h0
    exact hn' h0
  have hlt : tracelessPart V < V :=
    lt_of_le_of_ne (tracelessPart_le V) fun h => hone (by rw [h]; exact hV.one_mem)
  have hmD : Module.finrank ℂ (tracelessPart V) + 1 ≤ D := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  -- fill the family up to `D - 1` members with zeros
  let pad : Fin (D - 1) → Matrix (Fin n) (Fin n) ℂ := fun j =>
    if h : (j : ℕ) < Module.finrank ℂ (tracelessPart V) then A ⟨j, h⟩ else 0
  have hpad : ∀ j, (pad j)ᴴ = pad j := fun j => by
    by_cases h : (j : ℕ) < Module.finrank ℂ (tracelessPart V) <;> simp [pad, h, hA]
  obtain ⟨Q, hQ, hc⟩ := hcomp pad hpad
  have hcA : ∀ j, ∃ c : ℂ, Qᴴ * A j * Q = c • (1 : Matrix (Fin k) (Fin k) ℂ) := fun j => by
    have := hc ⟨j, by have := j.2; omega⟩
    simpa [pad, j.2] using this
  -- scalar compressions pass to the span
  have hsp : ∀ X ∈ Submodule.span ℂ (Set.range A),
      ∃ c : ℂ, Qᴴ * X * Q = c • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X h =>
      obtain ⟨j, rfl⟩ := h
      exact hcA j
    | zero => exact ⟨0, by simp⟩
    | add X Y _ _ hX hY =>
      obtain ⟨a, ha⟩ := hX
      obtain ⟨b, hb⟩ := hY
      exact ⟨a + b, by simp [Matrix.mul_add, Matrix.add_mul, ha, hb, add_smul]⟩
    | smul t X _ hX =>
      obtain ⟨a, ha⟩ := hX
      exact ⟨t * a, by simp [ha, smul_smul]⟩
  refine ⟨Q * Qᴴ, isRankProj_of_frame hQ, fun X hX => ?_⟩
  set τ : ℂ := trace X / n with hτ
  have hY : X - τ • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ tracelessPart V :=
    ⟨V.sub_mem hX (V.smul_mem _ hV.one_mem), by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        div_mul_cancel₀ _ hn', sub_self]⟩
  obtain ⟨c, hc'⟩ := hsp _ (hspan hY)
  have hX' : Qᴴ * X * Q = (c + τ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    have e : Qᴴ * (X - τ • (1 : Matrix (Fin n) (Fin n) ℂ)) * Q = Qᴴ * X * Q - τ • 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ]
    rw [e] at hc'
    rw [add_smul, ← hc']
    abel
  refine ⟨c + τ, ?_⟩
  calc Q * Qᴴ * X * (Q * Qᴴ) = Q * (Qᴴ * X * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
    _ = (c + τ) • (Q * Qᴴ) := by rw [hX', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- **Anticliques, `k D - 2`.** An operator system `V ⊆ Mₙ(ℂ)` of dimension at most `D`, with
`D ≥ 4` and `k D ≤ n + 2`, has a quantum `k`-anticlique. -/
theorem exists_anticliqueK {n k D : ℕ} {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hV : IsOperatorSystem V) (hk : 2 ≤ k) (hD : 4 ≤ D) (hd : Module.finrank ℂ V ≤ D)
    (hn : k * D ≤ n + 2) : ∃ P, IsAnticliqueK k V P := by
  have h8 : 8 ≤ k * D := by nlinarith
  refine anticlique_of_compressions hV (by omega) hd fun A hA => ?_
  refine exists_scalar_rank_k_compression k hk A hA (by omega) ?_
  rw [Nat.sub_add_cancel (by omega)]
  exact hn

/-- **Anticliques, `k D - δ`.** Operator systems of dimension at most `D`, `D ≥ δ² + 1`, in
`Mₙ(ℂ)` with `n ≥ k D - δ` and `k > δ` have a quantum `k`-anticlique. -/
theorem exists_anticliqueK_gap {n k D δ : ℕ} {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hV : IsOperatorSystem V) (hδ : δ < k) (hD : δ * δ + 1 ≤ D)
    (hd : Module.finrank ℂ V ≤ D) (hn : k * D ≤ n + δ) : ∃ P, IsAnticliqueK k V P := by
  have hkD : k ≤ k * D := Nat.le_mul_of_pos_right k (by omega)
  refine anticlique_of_compressions hV (by omega) hd fun A hA => ?_
  refine exists_scalar_compression_gap k δ hδ A hA (by omega) ?_
  rw [Nat.sub_add_cancel (by omega)]
  exact hn

/-- **Anticliques, `k D - k`.** Operator systems of dimension at most `D`, `D ≥ k² + 1`, in
`Mₙ(ℂ)` with `n ≥ k D - k` have a quantum `k`-anticlique. -/
theorem exists_anticliqueK_C {n k D : ℕ} {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hV : IsOperatorSystem V) (hk : 1 ≤ k) (hD : k * k + 1 ≤ D)
    (hd : Module.finrank ℂ V ≤ D) (hn : k * D ≤ n + k) : ∃ P, IsAnticliqueK k V P := by
  have hkk : 1 ≤ k * k := Nat.mul_pos hk hk
  have e : k * D = k * (D - 1) + k := by
    have : D = D - 1 + 1 := by omega
    conv_lhs => rw [this]
    ring
  have h2 : 2 ≤ D := by omega
  have hpos : 0 < k * (D - 1) := Nat.mul_pos hk (by omega)
  refine anticlique_of_compressions hV (by omega) hd fun A hA => ?_
  exact exists_scalar_compression_C k hk A hA (by omega) (by omega)

/-! ### Sharpness: block-diagonal systems -/

section blocks

variable {n B : ℕ} (π : Fin n → Fin B)

/-- The diagonal matrix with entry `d (π i)` at position `i`. -/
noncomputable def blockDiag : (Fin B → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun d := Matrix.diagonal fun i => d (π i)
  map_add' d d' := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]
  map_smul' c d := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]

/-- Diagonal matrices that are constant on the fibres of `π`. -/
noncomputable def blockSys : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.range (blockDiag π)

theorem blockDiag_one : blockDiag π (fun _ => 1) = 1 := by
  show Matrix.diagonal (fun _ => (1 : ℂ)) = 1
  exact Matrix.diagonal_one

theorem isOperatorSystem_blockSys : IsOperatorSystem (blockSys π) where
  one_mem := ⟨fun _ => 1, blockDiag_one π⟩
  star_mem := by
    rintro _ ⟨d, rfl⟩
    refine ⟨fun b => star (d b), ?_⟩
    show Matrix.diagonal (fun i => star (d (π i))) = (Matrix.diagonal fun i => d (π i))ᴴ
    rw [Matrix.diagonal_conjTranspose]
    rfl

theorem finrank_blockSys_le : Module.finrank ℂ (blockSys π) ≤ B := by
  have h : Module.finrank ℂ (LinearMap.range (blockDiag π)) ≤ Module.finrank ℂ (Fin B → ℂ) :=
    LinearMap.finrank_range_le (blockDiag π)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact h

theorem rank_blockDiag_single_le (b : Fin B) :
    (blockDiag π (Pi.single b 1)).rank ≤ Fintype.card {i : Fin n // π i = b} := by
  classical
  show (Matrix.diagonal fun i => (Pi.single b (1 : ℂ) : Fin B → ℂ) (π i)).rank ≤ _
  rw [Matrix.rank_diagonal]
  refine Fintype.card_subtype_mono _ _ fun i hi => ?_
  by_contra h
  exact hi (by simp [Pi.single_apply, h])

/-- **Sharpness.** If every fibre of `π` has fewer than `k` elements, the block-diagonal system has
no quantum `k`-anticlique. For a rank-`k` projection `P` with `P E_b P = c_b P` for the block
projections `E_b`, summing over `b` gives `∑ c_b = 1`, so some `c_b ≠ 0`, and then
`rank P ≤ rank E_b < k`. -/
theorem not_anticliqueK_blockSys {k : ℕ} (hk : 0 < k)
    (hfib : ∀ b, Fintype.card {i : Fin n // π i = b} < k) (P : Matrix (Fin n) (Fin n) ℂ) :
    ¬ IsAnticliqueK k (blockSys π) P := by
  classical
  rintro ⟨⟨-, hidem, hrank⟩, hP⟩
  choose c hc using fun b : Fin B =>
    hP _ (LinearMap.mem_range_self (blockDiag π) (Pi.single b 1))
  have hne : P ≠ 0 := by
    rintro rfl
    rw [Matrix.rank_zero] at hrank
    omega
  have hones : ∑ b : Fin B, (Pi.single b (1 : ℂ) : Fin B → ℂ) = fun _ => 1 := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  have hsum : (∑ b, c b) • P = P := by
    rw [Finset.sum_smul]
    simp only [← hc]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, hones, blockDiag_one, Matrix.mul_one, hidem]
  obtain ⟨b, hb⟩ : ∃ b, c b ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : (∑ b, c b) = 0 := Finset.sum_eq_zero fun b _ => h b
    rw [h0, zero_smul] at hsum
    exact hne hsum.symm
  have hPe : P = ((c b)⁻¹ • P) * blockDiag π (Pi.single b 1) * P := by
    rw [Matrix.smul_mul, Matrix.smul_mul, hc b, smul_smul, inv_mul_cancel₀ hb, one_smul]
  have hle : P.rank ≤ Fintype.card {i : Fin n // π i = b} :=
    calc P.rank = (((c b)⁻¹ • P) * blockDiag π (Pi.single b 1) * P).rank := congrArg Matrix.rank hPe
      _ ≤ (((c b)⁻¹ • P) * blockDiag π (Pi.single b 1)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (blockDiag π (Pi.single b 1)).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card {i : Fin n // π i = b} := rank_blockDiag_single_le π b
  have := hfib b
  omega

end blocks

/-- A map from `Fin n` to `Fin B` with fibres of size at most `r`, for `n ≤ B r`. -/
def blockMap {n B r : ℕ} (h : n ≤ B * r) (i : Fin n) : Fin B :=
  (finProdFinEquiv.symm (Fin.castLE h i)).1

theorem card_fibre_blockMap_le {n B r : ℕ} (h : n ≤ B * r) (b : Fin B) :
    Fintype.card {i : Fin n // blockMap h i = b} ≤ r := by
  have hinj : Function.Injective
      (fun i : {i : Fin n // blockMap h i = b} => (finProdFinEquiv.symm (Fin.castLE h i.1)).2) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    apply Subtype.ext
    apply Fin.castLE_injective h
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (hi.trans hj.symm) hij
  simpa using Fintype.card_le_of_injective _ hinj

/-- The block system with `B` blocks of size at most `r < k` is a witness of dimension at most
`B`. -/
theorem blockSys_mem {k n B r : ℕ} (hk : 0 < k) (hrk : r < k) (hB : n ≤ B * r) :
    Module.finrank ℂ (blockSys (blockMap hB)) ∈ noAnticliqueKDims k n :=
  ⟨blockSys (blockMap hB), isOperatorSystem_blockSys _, rfl,
    not_anticliqueK_blockSys _ hk fun b => lt_of_le_of_lt (card_fibre_blockMap_le hB b) hrk⟩

/-- **Upper bound.** If `n ≤ B r` with `r < k`, then `T↓(n, k - 1) ≤ B`. -/
theorem lowerTuranK_le {k n B r : ℕ} (hk : 0 < k) (hrk : r < k) (hB : n ≤ B * r) :
    lowerTuranK k n ≤ B :=
  le_trans (Nat.sInf_le (blockSys_mem hk hrk hB)) (finrank_blockSys_le _)

/-! ### Exact values -/

/-- **Exact values, general principle.** If every operator system of dimension at most `D` in
`Mₙ(ℂ)` has a quantum `k`-anticlique and `n ≤ (D + 1)(k - 1)`, then the least dimension of an
operator system in `Mₙ(ℂ)` with no quantum `k`-anticlique is `D + 1`. -/
theorem lowerTuranK_eq_of (k D n : ℕ) (hk : 2 ≤ k)
    (hex : ∀ V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ), IsOperatorSystem V →
      Module.finrank ℂ V ≤ D → ∃ P, IsAnticliqueK k V P)
    (hup : n ≤ (D + 1) * (k - 1)) : lowerTuranK k n = D + 1 := by
  refine le_antisymm (lowerTuranK_le (by omega) (by omega) hup) ?_
  refine le_csInf ⟨_, blockSys_mem (k := k) (by omega) (by omega) hup⟩ ?_
  rintro d ⟨V, hV, rfl, hno⟩
  by_contra hlt
  obtain ⟨P, hP⟩ := hex V hV (by omega)
  exact hno P hP

/-- **Exact values.** Let `δ < k`, `D ≥ δ² + 1` and `k D - δ ≤ n ≤ (D + 1)(k - 1)`. Then
`T↓(n, k - 1) = D + 1`. -/
theorem lowerTuranK_eq_gap (k D δ n : ℕ) (hk : 2 ≤ k) (hδ : δ < k) (hD : δ * δ + 1 ≤ D)
    (hlow : k * D ≤ n + δ) (hup : n ≤ (D + 1) * (k - 1)) : lowerTuranK k n = D + 1 :=
  lowerTuranK_eq_of k D n hk (fun V hV hd => exists_anticliqueK_gap hV hδ hD hd hlow) hup

/-- **Exact values from the `k D - 2` theorem.** Let `k ≥ 2`, `D ≥ 4` and
`k D - 2 ≤ n ≤ (D + 1)(k - 1)`. Then `T↓(n, k - 1) = D + 1`. -/
theorem lowerTuranK_eq_range (k D n : ℕ) (hk : 2 ≤ k) (hD : 4 ≤ D)
    (hlow : k * D ≤ n + 2) (hup : n ≤ (D + 1) * (k - 1)) : lowerTuranK k n = D + 1 :=
  lowerTuranK_eq_of k D n hk (fun V hV hd => exists_anticliqueK hV hk hD hd hlow) hup

/-- For `k ≥ 3` and `4 ≤ D ≤ k + 1`, `T↓(D k - 2, k - 1) = D + 1 = ⌈(D k - 2)/(k - 1)⌉`. -/
theorem lowerTuranK_eq (k D : ℕ) (hk : 3 ≤ k) (hD : 4 ≤ D) (hDk : D ≤ k + 1) :
    lowerTuranK k (D * k - 2) = D + 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have e1 : (r + 1) * D = D * r + D := by ring
  have e2 : D * (r + 1) = D * r + D := by ring
  have e3 : (D + 1) * r = D * r + r := by ring
  have h8 : 8 ≤ D * r + D := by nlinarith
  refine lowerTuranK_eq_range (r + 1) D _ (by omega) hD ?_ ?_
  · rw [e1, e2]
    omega
  · rw [Nat.add_sub_cancel, e2, e3]
    omega

/-- `T↓(10, 2) = 5`. -/
theorem lowerTuran_10_2 : lowerTuranK 3 10 = 5 :=
  lowerTuranK_eq 3 4 (by norm_num) (by norm_num) (by norm_num)

/-- `T↓(14, 3) = 5`. -/
theorem lowerTuran_14_3 : lowerTuranK 4 14 = 5 :=
  lowerTuranK_eq 4 4 (by norm_num) (by norm_num) (by norm_num)

/-- `T↓(18, 3) = 6`. -/
theorem lowerTuran_18_3 : lowerTuranK 4 18 = 6 :=
  lowerTuranK_eq 4 5 (by norm_num) (by norm_num) (by norm_num)

/-- A value beyond the `k D - 2` family: `T↓(77, 7) = 11` (`k = 8`, `D = 10`, `δ = 3`). -/
theorem lowerTuran_77_7 : lowerTuranK 8 77 = 11 :=
  lowerTuranK_eq_gap 8 10 3 77 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `T↓(96, 8) = 12` (`k = 9`, `D = 11`, `δ = 3`), a case with `D = k + 2`. -/
theorem lowerTuran_96_8 : lowerTuranK 9 96 = 12 :=
  lowerTuranK_eq_gap 9 11 3 96 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end RankK
