/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.RSK.TwoLineArray
public import EnumerativeCombinatorics.YoungTableau.RSK.SemistandardPair
public import EnumerativeCombinatorics.YoungTableau.DistinctTableau

/-!
# Contents under the dual RSK algorithm

Row insertion, for any comparison `lt`, keeps the multiset of entries of a tableau and adds the
inserted entry; appending an entry at the end of a row adds that entry. Hence, running
`rskListBy lt` on a two-line array `w`, the entries of the insertion tableau `P` are the bottom
entries of `w` and those of the recording tableau `Q` its top entries. For `w = w_A`, the number
of bottom entries equal to `j` is `col(A)_j` and of top entries equal to `i` is `row(A)_i`. This
gives the "Moreover" part of Theorem 7.14.2: `col(A) = type(P)` and `row(A) = type(Q)`, for every
`ℕ`-matrix `A` of finite support.

## Main results

* `EnumerativeCombinatorics.flatten_rskListBy_perm`: the entries of the two tableaux
  produced by `rskListBy lt w` are the bottom and top lines of `w`.
* `EnumerativeCombinatorics.tabContent_eq_colSums_and_rowSums_of_rskStar_eq`:
  `col(A) = type(P)` and `row(A) = type(Q)` when `A →RSK* (P, Q)`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Theorem 7.14.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### Row insertion keeps the entries -/

/-- Appending `i` at the end of a row adds exactly one entry `i`. -/
theorem flatten_appendAtRow_perm (Q : List (List ℕ)) (n i : ℕ) :
    (appendAtRow Q n i).flatten.Perm (i :: Q.flatten) := by
  induction Q generalizing n with
  | nil => simp [appendAtRow]
  | cons r rs ih =>
    cases n with
    | zero =>
      simp only [appendAtRow, List.flatten_cons, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    | succ n =>
      simp only [appendAtRow, List.flatten_cons]
      exact ((ih n).append_left r).trans List.perm_middle

/-- One RSK step adds the bottom entry to `P` and the top entry to `Q`. -/
theorem flatten_foldl_rskStepBy_perm (lt : ℕ → ℕ → Bool) (w : List (ℕ × ℕ))
    (PQ : List (List ℕ) × List (List ℕ)) :
    (w.foldl (rskStepBy lt) PQ).1.flatten.Perm (PQ.1.flatten ++ w.map Prod.snd) ∧
      (w.foldl (rskStepBy lt) PQ).2.flatten.Perm (PQ.2.flatten ++ w.map Prod.fst) := by
  induction w generalizing PQ with
  | nil => simp
  | cons ij w ih =>
    obtain ⟨h1, h2⟩ := ih (rskStepBy lt PQ ij)
    simp only [List.foldl_cons, List.map_cons]
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · simp only [rskStepBy]
      exact ((flatten_rowInsertBy_perm lt PQ.1 ij.2).append_right _).trans
        (List.perm_middle.symm)
    · simp only [rskStepBy]
      exact ((flatten_appendAtRow_perm PQ.2 _ ij.1).append_right _).trans
        (List.perm_middle.symm)

/-- The entries of the tableaux produced by `rskListBy lt w` are the bottom and the top lines of
`w`. -/
theorem flatten_rskListBy_perm (lt : ℕ → ℕ → Bool) (w : List (ℕ × ℕ)) :
    (rskListBy lt w).1.flatten.Perm (w.map Prod.snd) ∧
      (rskListBy lt w).2.flatten.Perm (w.map Prod.fst) := by
  simpa [rskListBy] using flatten_foldl_rskStepBy_perm lt w ([], [])

/-! ### Counting in the two-line array -/

/-- The number of bottom entries `j` of `w_A` is `col(A)_j`. -/
theorem count_map_snd_twoLineArray (A : ℕ × ℕ →₀ ℕ) (j : ℕ) :
    ((twoLineArray A).map Prod.snd).count j = colSums A j := by
  rw [← Multiset.coe_count, ← Multiset.map_coe, coe_twoLineArray, Finsupp.toMultiset_map,
    Finsupp.count_toMultiset, colSums]

/-- The number of top entries `i` of `w_A` is `row(A)_i`. -/
theorem count_map_fst_twoLineArray (A : ℕ × ℕ →₀ ℕ) (i : ℕ) :
    ((twoLineArray A).map Prod.fst).count i = rowSums A i := by
  rw [← Multiset.coe_count, ← Multiset.map_coe, coe_twoLineArray, Finsupp.toMultiset_map,
    Finsupp.count_toMultiset, rowSums]

/-! ### Counting entries of a tableau read by rows -/

/-- Reading `f i j` over the rows of `γ` and counting the entries `k` gives the number of cells
of `γ` where `f` takes the value `k`. -/
theorem count_flatten_mapIdx_rowLens (γ : YoungDiagram) (f : ℕ → ℕ → ℕ) (k : ℕ) :
    ((γ.rowLens.mapIdx fun i l => (List.range l).map (f i)).flatten.count k) =
      (γ.cells.filter fun c => f c.1 c.2 = k).card := by
  have hL : (γ.rowLens.mapIdx fun i l => (List.range l).map (f i)).flatten =
      (cellList γ).map fun c => f c.1 c.2 := by
    rw [cellList, List.map_flatMap, List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp [YoungDiagram.length_rowLens]
    · intro n h1 h2
      simp [List.getElem_mapIdx, YoungDiagram.get_rowLens]
  have hc : γ.cells = (cellList γ).toFinset := by
    ext c
    simp [mem_cellList]
  rw [hL, List.count_eq_countP, List.countP_map, hc, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_cellList γ).filter _)]
  congr 1
  ext c
  simp

/-- The entries of `ssytCols T` are counted by `tabContent T`. -/
theorem count_flatten_ssytCols {ν : YoungDiagram} (T : SemistandardYoungTableau ν) (k : ℕ) :
    (ssytCols T).flatten.count k = tabContent T k := by
  rw [ssytCols, count_flatten_mapIdx_rowLens ν.transpose (fun j i => T i j) k, tabContent]
  refine Finset.card_bij (fun c _ => c.swap) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hc ⊢
    exact hc
  · intro a _ b _ h
    exact Prod.swap_injective h
  · intro c hc
    refine ⟨c.swap, ?_, Prod.swap_swap c⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Prod.swap_swap] at hc ⊢
    exact hc

end EnumerativeCombinatorics
