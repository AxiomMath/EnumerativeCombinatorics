/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.InclusionExclusion.Basic

/-!
# Inclusion-Exclusion with a determinant (Section 2.2)

The expansion of the Hessenberg determinant `det[e(s_i, s_{j+1})]` as an alternating sum over the
subsets of `T`, and Proposition 2.2.6, from Section 2.2 of Stanley, *Enumerative Combinatorics*
Vol. 1.

## Main results

* `EnumerativeCombinatorics.det_boundarySeq_eq_sum`: the expansion of the Hessenberg determinant.
* `EnumerativeCombinatorics.weightExact_eq_mul_det`: Proposition 2.2.6.

## Implementation notes

Instead of the Leibniz formula, the expansion is proved by Laplace expansion along the first
column: for a sequence `a, y, l_1, …, l_m, b` with `y < l_i`, the first column of the matrix is
`(e(a, y), 1, 0, …, 0)`, so the determinant `D(a, y, l, b)` equals
`e(a, y) D(y, l, b) - D(a, l, b)`. The alternating subset sum satisfies the same recursion,
by splitting the subsets of `T` on whether they contain `min T`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {R : Type*} [CommRing R]

/-! ### Hessenberg determinants of a sequence `a, l, b` -/

/-- The Hessenberg determinant `det[e(u_i, u_{j+1})]_{i,j=0}^{#l}` of the sequence
`u = (a, l_0, …, l_{#l-1}, b)`. -/
def hessDet (e : ℕ → ℕ → R) (a : ℕ) (l : List ℕ) (b : ℕ) : R :=
  (Matrix.of fun i j : Fin (l.length + 1) =>
    e ((a :: l ++ [b]).getD i 0) ((a :: l ++ [b]).getD ((j : ℕ) + 1) 0)).det

/-- The product `∏_{i=0}^{#l} e(u_i, u_{i+1})` along the sequence `u = (a, l_0, …, b)`. -/
private def chainProd (e : ℕ → ℕ → R) (a : ℕ) (l : List ℕ) (b : ℕ) : R :=
  ∏ i ∈ range (l.length + 1), e ((a :: l ++ [b]).getD i 0) ((a :: l ++ [b]).getD (i + 1) 0)

/-- The Hessenberg determinant of the sequence `(a, b)` is `e(a, b)`. -/
theorem hessDet_nil (e : ℕ → ℕ → R) (a b : ℕ) : hessDet e a [] b = e a b := by
  simp [hessDet, Matrix.det_unique]

/-- Laplace expansion of the Hessenberg determinant along its first column: if `e(i, i) = 1`,
`e(i, j) = 0` for `j < i` and `y < z` for every `z ∈ l`, then
`D(a, y :: l, b) = e(a, y) D(y, l, b) - D(a, l, b)`. -/
theorem hessDet_cons (e : ℕ → ℕ → R) (he_diag : ∀ i, e i i = 1)
    (he_lt : ∀ i j, j < i → e i j = 0) (a y : ℕ) (l : List ℕ) (b : ℕ)
    (hl : ∀ z ∈ l, y < z) :
    hessDet e a (y :: l) b = e a y * hessDet e y l b - hessDet e a l b := by
  unfold hessDet
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  erw [Fin.sum_univ_succ (n := l.length)]
  rw [Finset.sum_eq_zero]
  · have h0 : (Matrix.of fun i j : Fin ((y :: l).length + 1) =>
        e ((a :: y :: l ++ [b]).getD i 0) ((a :: y :: l ++ [b]).getD ((j : ℕ) + 1) 0)).submatrix
          (Fin.succAbove 0) Fin.succ = Matrix.of fun i j : Fin (l.length + 1) =>
        e ((y :: l ++ [b]).getD i 0) ((y :: l ++ [b]).getD ((j : ℕ) + 1) 0) := by
      ext i j
      simp
    have h1 : (Matrix.of fun i j : Fin ((y :: l).length + 1) =>
        e ((a :: y :: l ++ [b]).getD i 0) ((a :: y :: l ++ [b]).getD ((j : ℕ) + 1) 0)).submatrix
          (Fin.succAbove (Fin.succ 0)) Fin.succ = Matrix.of fun i j : Fin (l.length + 1) =>
        e ((a :: l ++ [b]).getD i 0) ((a :: l ++ [b]).getD ((j : ℕ) + 1) 0) := by
      ext i j
      refine Fin.cases ?_ (fun k => ?_) i <;> simp
    rw [h0, h1]
    simp [he_diag]
    ring
  · intro i _
    have hi : (a :: y :: l ++ [b]).getD ((i.succ.succ : Fin _) : ℕ) 0 = l[i] := by
      simp [List.getD_eq_getElem?_getD]
    rw [Matrix.of_apply, hi, he_lt _ _ (by simpa using hl _ (List.getElem_mem i.isLt))]
    simp

/-- The shifted sorted list `s_1, …, s_k` of the indices of `T`. -/
private def shiftedSort {n : ℕ} (T : Finset (Fin n)) : List ℕ :=
  (T.sort (· ≤ ·)).map fun s : Fin n => s.val + 1

private lemma length_shiftedSort {n : ℕ} (T : Finset (Fin n)) :
    (shiftedSort T).length = #T := by
  simp [shiftedSort]

private lemma shiftedSort_insert {n : ℕ} (x : Fin n) (T : Finset (Fin n))
    (hx : ∀ z ∈ T, x < z) :
    shiftedSort (insert x T) = (x.val + 1) :: shiftedSort T := by
  unfold shiftedSort
  rw [Finset.sort_insert _ (fun z hz => (hx z hz).le) (fun h => lt_irrefl _ (hx x h))]
  rfl

private lemma hessDet_shiftedSort (e : ℕ → ℕ → R) (he_diag : ∀ i, e i i = 1)
    (he_lt : ∀ i j, j < i → e i j = 0) {n : ℕ} (T : Finset (Fin n)) (a : ℕ) :
    hessDet e a (shiftedSort T) n =
      ∑ Y ∈ T.powerset, (-1 : R) ^ #(T \ Y) * chainProd e a (shiftedSort Y) n := by
  induction T using Finset.induction_on_min generalizing a with
  | empty => simp [hessDet_nil, chainProd, shiftedSort]
  | insert x T hx ih =>
    have chainProd_cons (a y : ℕ) (l : List ℕ) (b : ℕ) :
        chainProd e a (y :: l) b = e a y * chainProd e y l b := by
      unfold chainProd
      rw [List.length_cons, prod_range_succ', mul_comm]
      simp
    have hxT : x ∉ T := fun h => lt_irrefl _ (hx x h)
    rw [shiftedSort_insert x T hx, hessDet_cons e he_diag he_lt, ih, ih,
      Finset.sum_powerset_insert hxT, mul_sum, sub_eq_neg_add, ← sum_neg_distrib]
    · congr 1
      · refine sum_congr rfl fun Y hY => ?_
        have hxY : x ∉ Y := fun h => hxT (mem_powerset.1 hY h)
        rw [insert_sdiff_of_notMem _ hxY, card_insert_of_notMem (fun h => hxT (mem_sdiff.1 h).1)]
        ring
      · refine sum_congr rfl fun Y hY => ?_
        rw [insert_sdiff_insert, sdiff_insert_of_notMem hxT,
          shiftedSort_insert x Y fun z hz => hx z (mem_powerset.1 hY hz), chainProd_cons]
        ring
    · intro z hz
      simp only [shiftedSort, List.mem_map, Finset.mem_sort] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have := hx w hw
      omega

/-- **Expansion of the determinant of Proposition 2.2.6** (p. 230). Let `e : ℕ → ℕ → R` satisfy
`e(i, i) = 1` and `e(i, j) = 0` for `j < i`. For `T ⊆ [n]` with index sequence
`s_0 = 0 < s_1 < ⋯ < s_k ≤ s_{k+1} = n`,
`det[e(s_i, s_{j+1})]_{i,j=0}^{k} = ∑_{Y ⊆ T} (-1)^{#(T - Y)} ∏_{i=0}^{#Y} e(t_i, t_{i+1})`,
where `t_0 = 0, t_1, …, t_{#Y + 1} = n` is the index sequence of `Y`. -/
@[enumerative_combinatorics "lem_2_2_p230_hessenberg_expansion"]
theorem det_boundarySeq_eq_sum (e : ℕ → ℕ → R) (he_diag : ∀ i, e i i = 1)
    (he_lt : ∀ i j, j < i → e i j = 0) {n : ℕ} (T : Finset (Fin n)) :
    (Matrix.of fun i j : Fin (#T + 1) =>
        e (boundarySeq T i) (boundarySeq T ((j : ℕ) + 1))).det =
      ∑ Y with Y ⊆ T, (-1 : R) ^ #(T \ Y) *
        ∏ i ∈ range (#Y + 1), e (boundarySeq Y i) (boundarySeq Y (i + 1)) := by
  have key : ∀ (m : ℕ) (l : List ℕ), l.length = m →
      (Matrix.of fun i j : Fin (m + 1) =>
        e ((0 :: l ++ [n]).getD i 0) ((0 :: l ++ [n]).getD ((j : ℕ) + 1) 0)).det =
        hessDet e 0 l n := by
    rintro m l rfl
    rfl
  have hprod : ∀ Y : Finset (Fin n),
      ∏ i ∈ range (#Y + 1), e (boundarySeq Y i) (boundarySeq Y (i + 1)) =
        chainProd e 0 (shiftedSort Y) n := by
    intro Y
    rw [chainProd, length_shiftedSort]
    rfl
  rw [show (Matrix.of fun i j : Fin (#T + 1) =>
        e (boundarySeq T i) (boundarySeq T ((j : ℕ) + 1))) = Matrix.of fun i j : Fin (#T + 1) =>
        e ((0 :: shiftedSort T ++ [n]).getD i 0)
          ((0 :: shiftedSort T ++ [n]).getD ((j : ℕ) + 1) 0) from rfl,
    key _ _ (length_shiftedSort T), hessDet_shiftedSort e he_diag he_lt, Finset.filter_subset_univ]
  exact sum_congr rfl fun Y _ => by rw [hprod]

/-- **Proposition 2.2.6.** Let `S = {P_1, …, P_n}` be a set of properties (indexed by `Fin n`)
and `w` an `R`-valued weight. Suppose that for every `T = {P_{s_1}, …, P_{s_k}}` with
`1 ≤ s_1 < ⋯ < s_k ≤ n` we have `f_≤(T) = h(n) e(s_0, s_1) e(s_1, s_2) ⋯ e(s_k, s_{k+1})`,
where `s_0 = 0`, `s_{k+1} = n`, `e(i, i) = 1` and `e(i, j) = 0` for `j < i`. Then
`f_=(T) = h(n) det[e(s_i, s_{j+1})]_{i,j=0}^{k}` for every `T`. -/
@[enumerative_combinatorics "prop_2_2_6"]
theorem weightExact_eq_mul_det {A : Type*} [Fintype A] {n : ℕ} (P : A → Finset (Fin n))
    (w : A → R) (h : ℕ → R) (e : ℕ → ℕ → R) (he_diag : ∀ i, e i i = 1)
    (he_lt : ∀ i j, j < i → e i j = 0)
    (hf : ∀ T : Finset (Fin n), weightAtMost P w T =
      h n * ∏ i ∈ range (#T + 1), e (boundarySeq T i) (boundarySeq T (i + 1)))
    (T : Finset (Fin n)) :
    weightExact P w T =
      h n * (Matrix.of fun i j : Fin (#T + 1) =>
        e (boundarySeq T i) (boundarySeq T ((j : ℕ) + 1))).det := by
  rw [det_boundarySeq_eq_sum e he_diag he_lt, weightExact_eq_sum_weightAtMost, mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [hf, zsmul_eq_mul]
  push_cast
  ring

end EnumerativeCombinatorics
