/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic

/-!
# Triangularization with a prescribed order of the diagonal

Every complex square matrix `A` is conjugate to an upper triangular matrix whose diagonal lists
the roots of the characteristic polynomial of `A` in any prescribed order.

## Main definitions

* `EnumerativeCombinatorics.extOne`: the block diagonal matrix `diag(1, M)`.
* `EnumerativeCombinatorics.extOneGL`: the embedding `P ↦ diag(1, P)` of `GL(n)` into
  `GL(n + 1)`.

## Main results

* `EnumerativeCombinatorics.exists_isUpperTriangular_conj_diag_eq`: if `θ` lists the roots
  of the characteristic polynomial of `A`, then some `P⁻¹ A P` is upper triangular with diagonal
  `θ`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Appendix 2 to Chapter 7,
  p. 442.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Matrix Polynomial

noncomputable section

section

/-- The block diagonal matrix `diag(1, M)` of size `n + 1`. -/
def extOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

section extOne

variable {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ)

/-- The top left entry of `extOne M` is `1`. -/
@[simp] theorem extOne_zero_zero : extOne M 0 0 = 1 := rfl

/-- The entries of the first row of `extOne M` off the diagonal vanish. -/
@[simp] theorem extOne_zero_succ (j : Fin n) : extOne M 0 j.succ = 0 := rfl

/-- The entries of the first column of `extOne M` off the diagonal vanish. -/
@[simp] theorem extOne_succ_zero (i : Fin n) : extOne M i.succ 0 = 0 := rfl

/-- The lower right block of `extOne M` is `M`. -/
@[simp] theorem extOne_succ_succ (i j : Fin n) : extOne M i.succ j.succ = M i j := rfl

/-- `extOne` is multiplicative: `diag(1, M) diag(1, N) = diag(1, M N)`. -/
theorem extOne_mul : extOne M * extOne N = extOne (M * N) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- `extOne` sends the identity matrix to the identity matrix. -/
theorem extOne_one : extOne (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- The block diagonal embedding `P ↦ diag(1, P)` of `GL(n)` into `GL(n + 1)`. -/
def extOneGL (P : GL (Fin n) ℂ) : GL (Fin (n + 1)) ℂ where
  val := extOne P
  inv := extOne ↑P⁻¹
  val_inv := by rw [extOne_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, extOne_one]
  inv_val := by rw [extOne_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, extOne_one]

/-- Multiplying on the right by `diag(1, Y)` does not change the first column. -/
theorem extOne_mul_mul_zero (X Y : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1)) :
    (extOne X * B * extOne Y) i 0 = (extOne X * B) i 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- The lower right block of `diag(1, X) B diag(1, Y)` is `X B' Y`, where `B'` is the lower
right block of `B`. -/
theorem extOne_mul_mul_succ_succ (X Y : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i j : Fin n) :
    (extOne X * B * extOne Y) i.succ j.succ = (X * B.submatrix Fin.succ Fin.succ * Y) i j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Finset.sum_mul]

end extOne

/-- If the first column of `B` is `c e₀`, the characteristic polynomial of `B` is `X - c` times
that of its lower right block. -/
theorem charpoly_eq_of_col_zero {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (c : ℂ)
    (hB : ∀ i, B i 0 = if i = 0 then c else 0) :
    B.charpoly = (X - C c) * (B.submatrix Fin.succ Fin.succ).charpoly := by
  rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h : ∀ i : Fin n, charmatrix B i.succ 0 = 0 := fun i => by simp [hB, Fin.succ_ne_zero]
  simp only [h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Matrix.charpoly]
  congr 1
  · simp [hB]
  · congr 1
    ext i j
    simp [charmatrix_apply, Matrix.diagonal_apply]

/-- A nonzero vector is the first column of an invertible matrix. -/
theorem exists_col_zero_eq {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    ∃ Q : GL (Fin (n + 1)) ℂ, ∀ i, (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 = v i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (updateCol 1 k v).submatrix id (Equiv.swap 0 k)
  have hQ : Q.det ≠ 0 := by
    simp only [Q, det_permute', ← cramer_apply, cramer_one]
    simpa using hk
  exact ⟨GeneralLinearGroup.mkOfDetNeZero Q hQ, fun i => by
    simp [GeneralLinearGroup.mkOfDetNeZero, Q]⟩

/-- If the first column of `Q` is an eigenvector of `A` with eigenvalue `c`, the first column of
`Q⁻¹ A Q` is `c e₀`. -/
theorem conj_apply_zero_of_col_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (Q : GL (Fin (n + 1)) ℂ) {v : Fin (n + 1) → ℂ} (c : ℂ)
    (hQ : ∀ i, (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 = v i)
    (hAv : ∀ r, (A *ᵥ v) r = c * v r) (i : Fin (n + 1)) :
    (((Q⁻¹ : GL (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * A *
      (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) i 0 = if i = 0 then c else 0 := by
  have hAQ : ∀ r, (A * (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) r 0 =
      c * (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) r 0 := by
    intro r
    rw [hQ, ← hAv, Matrix.mul_apply, mulVec, dotProduct]
    simp only [hQ]
  calc _ = c * (((Q⁻¹ : GL (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) i 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
        simp only [hAQ]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = if i = 0 then c else 0 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
        split_ifs <;> simp

/-- If the first column of `B` is `c e₀`, so is the first column of `diag(1, X) B diag(1, Y)`. -/
theorem extOne_mul_mul_apply_zero_of_col_zero {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {c : ℂ}
    (hB : ∀ i, B i 0 = if i = 0 then c else 0) (i : Fin (n + 1)) :
    (extOne X * B * extOne Y) i 0 = if i = 0 then c else 0 := by
  rw [extOne_mul_mul_zero, Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> simp [hB, Fin.succ_ne_zero]

/-- If the first column of `B` is `c e₀` and `X B' Y` is upper triangular, where `B'` is the lower
right block of `B`, then `diag(1, X) B diag(1, Y)` is upper triangular. -/
theorem isUpperTriangular_extOne_mul_mul {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {c : ℂ}
    (hB : ∀ i, B i 0 = if i = 0 then c else 0)
    (h : (X * B.submatrix Fin.succ Fin.succ * Y).IsUpperTriangular) :
    (extOne X * B * extOne Y).IsUpperTriangular := by
  intro i j hij
  cases j using Fin.cases with
  | zero =>
    cases i using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ i => rw [extOne_mul_mul_apply_zero_of_col_zero X Y hB, if_neg (Fin.succ_ne_zero i)]
  | succ j =>
    cases i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ i =>
      rw [extOne_mul_mul_succ_succ]
      exact h (Fin.succ_lt_succ_iff.1 hij)

/-- For every `n`, if `θ : Fin n → ℂ` lists the roots of the characteristic polynomial of
`A : Matrix (Fin n) (Fin n) ℂ`, then `P⁻¹ A P` is upper triangular with diagonal `θ` for some
invertible `P`. -/
theorem exists_triangularize :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℂ),
      Finset.univ.val.map θ = A.charpoly.roots →
      ∃ P : GL (Fin n) ℂ,
        (((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A * (P : Matrix (Fin n) (Fin n) ℂ)
          ).IsUpperTriangular ∧
        ∀ i, (((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
          (P : Matrix (Fin n) (Fin n) ℂ)) i i = θ i
  | 0, _, _, _ => ⟨1, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, A, θ, hθ => by
    have hroot : θ 0 ∈ A.charpoly.roots := by
      rw [← hθ]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val 0)
    have hdet : (scalar _ (θ 0) - A).det = 0 := by
      rw [← eval_charpoly]
      exact (mem_roots (charpoly_monic A).ne_zero).1 hroot
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
    rw [sub_mulVec, sub_eq_zero] at hv
    have hAv : ∀ r, (A *ᵥ v) r = θ 0 * v r := by
      intro r
      rw [← hv]
      simp
    obtain ⟨Q, hQ⟩ := exists_col_zero_eq hv0
    set B := ((Q⁻¹ : GL (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * A *
      (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) with hBdef
    have hB : ∀ i, B i 0 = if i = 0 then θ 0 else 0 := conj_apply_zero_of_col_zero A Q (θ 0) hQ hAv
    have hBA : B.charpoly = A.charpoly := by
      rw [hBdef, Matrix.coe_units_inv, charpoly_units_conj']
    have hθ' : Finset.univ.val.map (fun i : Fin n => θ i.succ) =
        (B.submatrix Fin.succ Fin.succ).charpoly.roots := by
      rw [← hBA, charpoly_eq_of_col_zero B (θ 0) hB,
        roots_mul (Monic.ne_zero (by simpa using (monic_X_sub_C (θ 0)).mul (charpoly_monic _))),
        roots_X_sub_C, Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe,
        Multiset.singleton_add, ← Fin.univ_val_map] at hθ
      exact (Multiset.cons_inj_right _).1 hθ
    obtain ⟨P', hP'u, hP'd⟩ := exists_triangularize n _ _ hθ'
    set T := extOne ((P'⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * B *
      extOne (P' : Matrix (Fin n) (Fin n) ℂ) with hTdef
    have hT : (((Q * extOneGL P')⁻¹ : GL (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        A * ((Q * extOneGL P' : GL (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
        T := by
      rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, hTdef, hBdef]
      change extOne _ * _ * A * (_ * extOne _) = extOne _ * (_ * A * _) * extOne _
      simp only [Matrix.mul_assoc]
    refine ⟨Q * extOneGL P', ?_, fun i => ?_⟩ <;> rw [hT]
    · exact isUpperTriangular_extOne_mul_mul hB hP'u
    · cases i using Fin.cases with
      | zero => rw [hTdef, extOne_mul_mul_apply_zero_of_col_zero _ _ hB, if_pos rfl]
      | succ i =>
        rw [hTdef, extOne_mul_mul_succ_succ]
        exact hP'd i

end

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Triangularization with the eigenvalues in a prescribed order: if the multiset
`{θ_1, …, θ_n}` is the multiset of roots of the characteristic polynomial of the complex matrix
`A`, there is an invertible `P` with `P⁻¹ A P` upper triangular (Mathlib:
`Matrix.IsUpperTriangular`) with diagonal entries `θ_1, …, θ_n` in this order. (No Mathlib lemma
prescribes the order of the diagonal; `Matrix.charpoly_of_isUpperTriangular` gives the converse
direction.) -/
@[enumerative_combinatorics "lem_7A2_p442_triangularize_prescribed_order"]
theorem exists_isUpperTriangular_conj_diag_eq {A : Matrix (Fin n) (Fin n) ℂ} {θ : Fin n → ℂ}
    (hθ : (Finset.univ.val.map θ) = A.charpoly.roots) :
    ∃ P : GL (Fin n) ℂ,
      (((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A * (P : Matrix (Fin n) (Fin n) ℂ)
        ).IsUpperTriangular ∧
      ∀ i, (((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
        (P : Matrix (Fin n) (Fin n) ℂ)) i i = θ i :=
  exists_triangularize n A θ hθ

end

end EnumerativeCombinatorics
