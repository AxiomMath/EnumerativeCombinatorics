/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic
public import EnumerativeCombinatorics.Digraph.BEST
public import EnumerativeCombinatorics.Digraph.MatrixTree

/-!
# Eigenvalues of the Laplacian of a digraph

## The coefficient of `x` in `det(M - xI)` for a matrix with zero line sums (Lemma 5.6.5)

A square matrix whose rows all sum to `0` has determinant `0`, and if its columns also sum to `0`
then all its cofactors along a row agree. Adding all rows of `M - xI` to its `i`-th row turns that
row into `(-x, …, -x)`; expanding the result along row `i` shows that the coefficient of `x` in
`det(M - xI)` is `-(p + 1)` times one cofactor of `M`.

## Matrices with zero line sums and the eigenvalue forms (Section 5.6, pp. 58-60)

For a square matrix `M` whose rows and columns all sum to `0`, the coefficient of `x` in
`det(M - xI)` is `(-1)^(i+j+1) p · det M₀`, where `M₀` is `M` with the `i`-th row and the `j`-th
column removed, and the constant term is `0` (Lemma 5.6.5); over `ℂ` this gives
`(-1)^(i+j+1) p · det M₀ = -μ₁ ⋯ μ_{p-1}`, the product of the eigenvalues with one `0` removed
(equation (5.84)). The Laplacian of a digraph has zero row sums, and zero column sums when the
digraph is balanced; hence the number of oriented spanning trees of a balanced digraph and the
number of Eulerian tours of a connected balanced digraph are given by the eigenvalues of its
Laplacian (Corollaries 5.6.6 and 5.6.7).

A `p × p` matrix with `p ≥ 1` is indexed by `Fin (p + 1)`, so that the book's `p` is `p + 1`
here, and the matrix with the `i`-th row and the `j`-th column removed is
`M.submatrix i.succAbove j.succAbove`. Indices start at `0`, which leaves the parity of `i + j`
unchanged.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial Matrix

/-- A square matrix over a commutative ring whose rows all sum to `0` has determinant `0`. -/
theorem det_eq_zero_of_row_sums_eq_zero {K : Type*} [CommRing K] {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (Q : Matrix n n K) (hrow : ∀ k, ∑ l, Q k l = 0) : Q.det = 0 := by
  have h : (Q.adjugate * Q) *ᵥ (fun _ => (1 : K)) = 0 := by
    rw [← mulVec_mulVec]
    have : Q *ᵥ (fun _ => (1 : K)) = 0 := by
      ext k; simp [mulVec, dotProduct, hrow]
    rw [this, mulVec_zero]
  rw [adjugate_mul] at h
  have := congrFun h (Classical.arbitrary n)
  simpa [smul_mulVec, one_mulVec] using this

/-- Laplace expansion of `det M` with its `i`-th row replaced by `v`, along that row. -/
theorem det_updateRow_eq_sum_cofactor {K : Type*} [CommRing K] {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) K) (i : Fin (p + 1)) (v : Fin (p + 1) → K) :
    (M.updateRow i v).det =
      ∑ l : Fin (p + 1),
        (-1) ^ ((i : ℕ) + l) * v l * (M.submatrix i.succAbove l.succAbove).det := by
  rw [det_succ_row _ i]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 2
  · simp
  · exact submatrix_updateRow_succAbove _ _ _ _

/-- If every row and every column of `M` sums to `0`, the signed minors along row `i` agree. -/
private theorem cofactor_eq_of_line_sums_eq_zero {K : Type*} [CommRing K] {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) K) (hrow : ∀ k, ∑ l, M k l = 0)
    (i j l : Fin (p + 1)) :
    (-1) ^ ((i : ℕ) + l) * (M.submatrix i.succAbove l.succAbove).det =
      (-1) ^ ((i : ℕ) + j) * (M.submatrix i.succAbove j.succAbove).det := by
  have h0 : (M.updateRow i (Pi.single l 1 - Pi.single j 1)).det = 0 := by
    refine det_eq_zero_of_row_sums_eq_zero _ fun k => ?_
    by_cases hk : k = i
    · subst hk; simp [Finset.sum_sub_distrib]
    · simp [updateRow_ne hk, hrow]
  rw [det_updateRow_eq_sum_cofactor] at h0
  simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib] at h0
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0
  exact sub_eq_zero.mp h0

/-- Lemma 5.6.5 (pp. 58-59), the coefficient of `x`: if every row and every column of the
`(p + 1) × (p + 1)` matrix `M` over a commutative ring `K` sums to `0`, then for all `i, j` the
coefficient of `x` in `det(M - xI)` is `(-1)^(i+j+1) (p + 1) · det M₀`, where `M₀` is `M` with
the `i`-th row and the `j`-th column removed. -/
@[enumerative_combinatorics "lem_5_6_5a"]
theorem coeff_one_det_map_C_sub_X_smul_one {K : Type*} [CommRing K] {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) K) (hrow : ∀ k, ∑ l, M k l = 0)
    (hcol : ∀ l, ∑ k, M k l = 0) (i j : Fin (p + 1)) :
    (M.map C - (X : K[X]) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K[X])).det.coeff 1 =
      (-1) ^ ((i : ℕ) + j + 1) * ((p + 1 : ℕ) : K) * (M.submatrix i.succAbove j.succAbove).det := by
  set A := M.map C - (X : K[X]) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K[X])
  -- adding all rows to row `i` gives the row `(-X, …, -X)`
  have hsum : (∑ k, (fun _ => (1 : K[X])) k • A k) = (-X : K[X]) • fun _ => (1 : K[X]) := by
    funext l
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, A, Matrix.sub_apply,
      Matrix.map_apply, Matrix.smul_apply, one_apply, mul_ite, mul_zero]
    simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← map_sum, hcol, map_zero, zero_sub]
  have hA : A.det = -X * (A.updateRow i fun _ => 1).det := by
    have := det_updateRow_sum A i fun _ => (1 : K[X])
    rw [hsum, det_updateRow_smul, one_smul] at this
    exact this.symm
  -- the constant term of the second factor is `det` of `M` with row `i` replaced by ones
  have hB : (A.updateRow i fun _ => 1).det.coeff 0 = (M.updateRow i fun _ => 1).det := by
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    by_cases ha : a = i
    · subst ha; simp
    · simp [updateRow_ne ha, A, one_apply]; split_ifs <;> simp
  rw [hA, neg_mul, coeff_neg, coeff_X_mul, hB, det_updateRow_eq_sum_cofactor]
  simp only [mul_one]
  rw [Finset.sum_congr rfl fun l _ => cofactor_eq_of_line_sums_eq_zero M hrow i j l,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial

/-- Lemma 5.6.5 (p. 59), the constant term: if every row of the `(p + 1) × (p + 1)` matrix `M`
over a commutative ring sums to `0`, then the constant term of `det(M - xI)` is `0`. -/
@[enumerative_combinatorics "lem_5_6_5b"]
theorem coeff_zero_det_map_C_sub_X_smul_one {K : Type*} [CommRing K] {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) K) (hrow : ∀ k, ∑ l, M k l = 0) :
    (M.map C - (X : K[X]) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K[X])).det.coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
  convert det_eq_zero_of_row_sums_eq_zero M hrow
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, coe_evalRingHom, eval_sub, eval_C, smul_eq_mul, eval_mul, eval_X,
    zero_mul, sub_zero]

/-- The characteristic polynomial is `det(xI - M) = (-1)^(p+1) det(M - xI)`. -/
theorem charpoly_eq_neg_one_pow_mul_det {K : Type*} [CommRing K] {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) K) :
    M.charpoly = (-1) ^ (p + 1) *
      (M.map C - (X : K[X]) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K[X])).det := by
  have : M.charmatrix =
      -(M.map C - (X : K[X]) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K[X])) := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [Matrix.charpoly, this, Matrix.det_neg, Fintype.card_fin]

/-- Equation (5.84) (p. 59): if every row and every column of the complex `(p + 1) × (p + 1)`
matrix `M` sums to `0`, then `(-1)^(i+j+1) (p + 1) · det M₀ = -μ₁ ⋯ μ_p`, where `M₀` is `M` with
the `i`-th row and the `j`-th column removed and `μ₁, …, μ_p` are the eigenvalues of `M` with
one `0` removed. -/
@[enumerative_combinatorics "lem_5_6_p59_eq_5_84"]
theorem neg_one_pow_mul_det_submatrix_eq_neg_prod_complexEigenvalues {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) (hrow : ∀ k, ∑ l, M k l = 0)
    (hcol : ∀ l, ∑ k, M k l = 0) (i j : Fin (p + 1)) :
    (-1) ^ ((i : ℕ) + j + 1) * ((p + 1 : ℕ) : ℂ) * (M.submatrix i.succAbove j.succAbove).det =
      -((complexEigenvalues M).erase 0).prod := by
  rw [← coeff_one_det_map_C_sub_X_smul_one M hrow hcol i j]
  set A := M.map C - (X : ℂ[X]) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ[X])
  have hA : A.det = (-1) ^ (p + 1) * M.charpoly := by
    rw [charpoly_eq_neg_one_pow_mul_det, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp [A]
  have hmon : M.charpoly.Monic := M.charpoly_monic
  have h0 : (0 : ℂ) ∈ complexEigenvalues M := by
    have h := coeff_zero_det_map_C_sub_X_smul_one M hrow
    rw [coeff_zero_eq_eval_zero] at h
    rw [complexEigenvalues, mem_roots hmon.ne_zero, IsRoot, charpoly_eq_neg_one_pow_mul_det,
      eval_mul, h, mul_zero]
  have hsplit : M.charpoly = ((complexEigenvalues M).map fun a => X - C a).prod :=
    Splits.eq_prod_roots_of_monic (IsAlgClosed.splits _) hmon
  rw [← Multiset.cons_erase h0, Multiset.map_cons, Multiset.prod_cons] at hsplit
  have hcard : ((complexEigenvalues M).erase 0).card = p := by
    have : (complexEigenvalues M).card = p + 1 := by
      rw [complexEigenvalues, ← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [Multiset.card_erase_of_mem h0, this, Nat.pred_succ]
  rw [hA, hsplit, C_0, sub_zero, ← C_1, ← C_neg, ← C_pow, coeff_C_mul,
    coeff_X_mul _ 0, coeff_zero_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
    Multiset.prod_map_neg, hcard]
  rw [← mul_assoc, ← pow_add, show p + 1 + p = 2 * p + 1 by ring, pow_succ, pow_mul]
  simp

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E) [Fintype V] [Fintype E] [DecidableEq V]

/-- The rows of the Laplacian sum to `0` (p. 59): `∑_w L(D)_{uw} = 0` for every vertex `u`. -/
@[enumerative_combinatorics "lem_5_6_p59_lap_row_sum"]
theorem sum_lapMatrix_row_eq_zero (R : Type*) [CommRing R] (u : V) :
    ∑ w, D.lapMatrix R u w = 0 := by
  simp only [lapMatrix_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [sub_eq_zero, ← Nat.cast_sum]
  congr 1
  classical
  simp only [numEdges, outdeg]
  rw [Finset.card_eq_sum_card_fiberwise (f := D.fin) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  ext e
  simp [Finset.filter_filter]

/-- The column sums of the Laplacian are `outdeg w - indeg w`. -/
private theorem sum_lapMatrix_col (R : Type*) [CommRing R] (w : V) :
    ∑ u, D.lapMatrix R u w = (D.outdeg w : R) - D.indeg w := by
  simp only [lapMatrix_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [← Nat.cast_sum]
  congr 2
  classical
  simp only [numEdges, indeg]
  rw [Finset.card_eq_sum_card_fiberwise (f := D.init) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  ext e
  simp [Finset.filter_filter, and_comm]

/-- The columns of the Laplacian of a balanced digraph sum to `0` (p. 59):
`∑_u L(D)_{uw} = 0` for every vertex `w`. -/
@[enumerative_combinatorics "lem_5_6_p59_lap_col_sum"]
theorem IsBalanced.sum_lapMatrix_col_eq_zero {D : FinDigraph V E} (hD : D.IsBalanced)
    (R : Type*) [CommRing R] (w : V) :
    ∑ u, D.lapMatrix R u w = 0 := by
  rw [sum_lapMatrix_col, hD w, sub_self]

/-- Corollary 5.6.6 (p. 59): for a balanced digraph `D` with `p` vertices whose Laplacian has
the eigenvalues `μ₁, …, μ_p` with `μ_p = 0`, `τ(D, v) = (1/p) μ₁ ⋯ μ_{p-1}` for every vertex
`v`. -/
@[enumerative_combinatorics "cor_5_6_6"]
theorem IsBalanced.numOrientedTrees_eq_prod_complexEigenvalues {D : FinDigraph V E}
    (hD : D.IsBalanced) (v : V) :
    (D.numOrientedTrees v : ℂ) =
      1 / (Fintype.card V : ℂ) * ((complexEigenvalues (D.lapMatrix ℂ)).erase 0).prod := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
  set L := D.lapMatrix ℂ
  let e : V ≃ Fin (p + 1) := (Fintype.equivFin V).trans (finCongr hp)
  let M := Matrix.reindex e e L
  have hrow : ∀ k, ∑ l, M k l = 0 := fun k => by
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [e.symm.sum_comp (fun l => L (e.symm k) l)]
    exact sum_lapMatrix_row_eq_zero D ℂ _
  have hcol : ∀ l, ∑ k, M k l = 0 := fun l => by
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [e.symm.sum_comp (fun k => L k (e.symm l))]
    exact hD.sum_lapMatrix_col_eq_zero ℂ _
  have key := neg_one_pow_mul_det_submatrix_eq_neg_prod_complexEigenvalues M hrow hcol (e v) (e v)
  have heig : complexEigenvalues M = complexEigenvalues L := by
    simp only [complexEigenvalues, M, Matrix.charpoly_reindex]
  let σ : Fin p ≃ {u // u ≠ v} := (finSuccAboveEquiv (e v)).trans
    (e.symm.subtypeEquiv fun a => by simp [Equiv.symm_apply_eq])
  have hsub : M.submatrix (e v).succAbove (e v).succAbove = (D.reducedLap ℂ v).submatrix σ σ := by
    ext a b
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self, det_reducedLap, heig,
    show ((e v : ℕ) + (e v : ℕ) + 1) = 2 * (e v : ℕ) + 1 by ring, pow_succ, pow_mul] at key
  rw [hp]
  have hne : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  field_simp
  push_cast at key hne ⊢
  linear_combination -key

/-- Corollary 5.6.7 (p. 59), the determinant form: for a connected balanced digraph `D`, an edge
`e` and any vertex `w`, `ε(D, e) = det L₀(D, w) · ∏_u (outdeg u - 1)!`. -/
@[enumerative_combinatorics "cor_5_6_7a"]
theorem numEulerianTours_eq_det_reducedLap_mul {D : FinDigraph V E} (hc : D.Connected)
    (hD : D.IsBalanced) (e : E) (w : V) :
    (D.numEulerianTours e : ℤ) =
      (D.reducedLap ℤ w).det * ∏ u, ((D.outdeg u - 1).factorial : ℤ) := by
  rw [numEulerianTours_eq D hc hD e, numOrientedTrees_eq_of_connected_of_isBalanced D hc hD _ w,
    det_reducedLap]
  push_cast
  rfl

/-- Corollary 5.6.7 (pp. 59-60), the eigenvalue form: for a connected balanced digraph `D` with
`p` vertices whose Laplacian has the eigenvalues `μ₁, …, μ_p` with `μ_p = 0`, and an edge `e`,
`ε(D, e) = (1/p) μ₁ ⋯ μ_{p-1} ∏_u (outdeg u - 1)!`. -/
@[enumerative_combinatorics "cor_5_6_7b"]
theorem numEulerianTours_eq_prod_complexEigenvalues_mul {D : FinDigraph V E} (hc : D.Connected)
    (hD : D.IsBalanced) (e : E) :
    (D.numEulerianTours e : ℂ) =
      1 / (Fintype.card V : ℂ) * ((complexEigenvalues (D.lapMatrix ℂ)).erase 0).prod *
        ∏ u, ((D.outdeg u - 1).factorial : ℂ) := by
  rw [numEulerianTours_eq D hc hD e, Nat.cast_mul,
    hD.numOrientedTrees_eq_prod_complexEigenvalues (D.init e)]
  push_cast
  rfl

end FinDigraph

end EnumerativeCombinatorics
