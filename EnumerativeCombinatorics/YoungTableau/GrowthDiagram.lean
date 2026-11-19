/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.GrowthDiagram.RowInsertion

/-!
# Growth diagrams and Theorem 7.13.5

Section 7.13 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 327-330:

* the local rules (L1)-(L4) (p. 328), on partitions given by their row-length vectors
  `ℕ →₀ ℕ` (row `r` ↦ the book's part `λ_{r+1}`);
* the growth diagram `𝒢_w` of a permutation `w ∈ 𝔖_n` (pp. 327-328): an `X` in the `w_i`-th
  square from the bottom of column `i`, the bottom row and left column of corners labelled `∅`,
  every other corner labelled by the local rules;
* the standard tableaux `P_w`, `Q_w` of the chains `λ^i` (rightmost column) and `μ^j` (top row)
  (p. 328);
* Theorem 7.13.5: `w ↦ (P_w, Q_w)` under RSK (p. 328), with the claims of its proof sketch:
  every label is a partition, the labels grow along rows and columns, `|ν(i, j)|` counts the `X`'s
  to the left of and below the corner (p. 328), the insertion description (7.51) of the tableaux
  `T(i, j)` (p. 329), and the transposition symmetry `𝒢_{w⁻¹} = 𝒢_wᵗ` of the second proof of
  Theorem 7.13.1 (p. 330).

Indices are `0`-based: the corner in row `i` (from the bottom) and column `j` (from the left) is
`growthDiagram w i j`, the book's `ν(i, j)`; the square whose lower left corner is `(i, j)` is the
book's square in column `j + 1`, row `i + 1` from the bottom; a permutation `w` of `Fin n` is the
book's `w_{k+1} = w k + 1`; and a tableau entry `k` is the book's entry `k + 1`. Tableaux are lists
of rows, top row first, as RSK produces them (`EnumerativeCombinatorics.rsk`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finsupp

noncomputable section

/-- `growthDiagram w` satisfies the recursion equations of a growth diagram. -/
theorem isGrowthDiagram_growthDiagram {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsGrowthDiagram w (growthDiagram w) where
  zero_left j := by rw [growthDiagram]
  succ_zero i := by rw [growthDiagram]
  succ_succ i j := by rw [growthDiagram]

/-- Every label of a growth diagram is a partition (p. 328, "This automatically implies"): its
parts weakly decrease. -/
@[enumerative_combinatorics "lem_7_13_p328_growth_chain_a"]
theorem antitone_growthDiagram {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    Antitone (growthDiagram w i j) :=
  ((isGrowthDiagram_growthDiagram w).spec i j).1

/-- The labels of a growth diagram weakly grow up each column (pp. 328-329):
`ν(i, j) ⊆ ν(i + 1, j)`. -/
@[enumerative_combinatorics "lem_7_13_p328_growth_chain_b"]
theorem growthDiagram_le_succ_left {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    growthDiagram w i j ≤ growthDiagram w (i + 1) j :=
  ((isGrowthDiagram_growthDiagram w).spec (i + 1) j).2.2.1 i rfl

/-- The labels of a growth diagram weakly grow along each row (p. 328):
`ν(i, j) ⊆ ν(i, j + 1)`. -/
@[enumerative_combinatorics "lem_7_13_p328_growth_chain_c"]
theorem growthDiagram_le_succ_right {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    growthDiagram w i j ≤ growthDiagram w i (j + 1) :=
  ((isGrowthDiagram_growthDiagram w).spec i (j + 1)).2.2.2 j rfl

/-- The size of a label of a growth diagram (p. 328, "It's easy to see"): `|ν(i, j)|` is the
number of `X`'s in the quarter plane to the left of and below the corner `(i, j)`, that is, the
number of `k < j` with `w k < i` (`0`-based). -/
@[enumerative_combinatorics "lem_7_13_p328_growth_card"]
theorem sum_growthDiagram {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    (growthDiagram w i j).sum (fun _ m => m) =
      (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).card :=
  ((isGrowthDiagram_growthDiagram w).spec i j).2.1

/-- The insertion description of the tableaux `T(i, j)` (p. 329, the claim of the proof of
Theorem 7.13.5; (7.51) is the case `i = n`): the tableau of the chain
`ν(0, j) ⊆ ν(1, j) ⊆ ⋯ ⊆ ν(i, j)` (the entry `k` in the cell `ν(k + 1, j) / ν(k, j)`, `0`-based;
the printed range `0 ≤ k < i` read as `1 ≤ k ≤ i`) is obtained by row inserting, into the empty
tableau, the rows `w k` of the `X`'s to the left of and below the corner `(i, j)` (`k < j`,
`w k < i`) from left to right. -/
@[enumerative_combinatorics "lem_7_13_p329_growth_insertion"]
theorem tabOfChain_growthDiagram {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    tabOfChain (fun k => growthDiagram w k j) i =
      insertWord (((List.finRange n).filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).map
        fun k => (w k : ℕ)) := by
  set v := ((List.finRange n).filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).map
    fun k => (w k : ℕ) with hv_def
  have hv : v = (permPrefix w j).filter fun a => decide (a < i) := by
    rw [hv_def, permPrefix, List.filter_map, List.filter_filter]
    congr 2
    funext k
    by_cases h1 : (k : ℕ) < j <;> by_cases h2 : (w k : ℕ) < i <;> simp [h1, h2]
  have key : ∀ k ≤ i, growthDiagram w k j = shapeBelow (insertWord v) k := by
    intro k hk
    rw [growthDiagram_eq_shapeBelow (isGrowthDiagram_growthDiagram w),
      shapeBelow_insertWord_filter _ k, shapeBelow_insertWord_filter v k, hv,
      List.filter_filter]
    congr 2
    apply List.filter_congr
    intro a _
    by_cases ha : a < k
    · simp [ha, show a < i by omega]
    · simp [ha]
  have hcongr : tabOfChain (fun k => growthDiagram w k j) i =
      tabOfChain (fun k => shapeBelow (insertWord v) k) i := by
    unfold tabOfChain
    congr 1
    apply List.map_congr_left
    intro r _
    apply List.filter_congr
    intro k hk
    rw [List.mem_range] at hk
    simp only [key (k + 1) (by omega), key k (by omega)]
  have hperm := flatten_insertWord_perm v
  have hvnd : v.Nodup := hv ▸ (nodup_permPrefix w j).filter _
  rw [hcongr]
  refine tabOfChain_shapeBelow (pairwise_of_mem_insertWord v)
    (hperm.nodup_iff.2 hvnd) (fun a ha => ?_) (ne_nil_of_mem_insertWord v)
  rw [hperm.mem_iff, hv, List.mem_filter] at ha
  simpa using ha.2

/-- **Theorem 7.13.5** (p. 328). For `w ∈ 𝔖_n`, RSK applied to (the permutation matrix of) `w`
gives the pair `(P_w, Q_w)` of tableaux read off the rightmost column and the top row of the
growth diagram `𝒢_w`. -/
@[enumerative_combinatorics "thm_7_13_5"]
theorem rsk_permNatMatrix_eq_growth {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rsk (permNatMatrix w) = (growthP w, growthQ w) := by
  rw [rsk, twoLineArray_permNatMatrix_eq_map_finRange, ← pairPrefix_self]
  obtain ⟨h1, h2, h3, h4⟩ := rskList_pairPrefix w (le_refl n)
  refine Prod.ext ?_ ?_
  · rw [h1, growthP, tabOfChain_growthDiagram w n n, permPrefix]
    congr 2
    apply List.filter_congr
    intro k _
    simp [k.isLt, (w k).isLt]
  · have hc : (fun j => growthDiagram w n j) =
        fun j => shapeBelow (insertWord (permPrefix w j)) n :=
      funext fun j => growthDiagram_eq_shapeBelow (isGrowthDiagram_growthDiagram w) n j
    have hlen : (rskList (pairPrefix w n)).2.length ≤ n := by
      rw [h2, h1]
      refine (length_le_length_flatten (ne_nil_of_mem_insertWord _)).trans ?_
      rw [(flatten_insertWord_perm _).length_eq, permPrefix, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    rw [growthQ, hc]
    exact (tabOfChain_eq_of_rowAt
      (c := fun j => shapeBelow (insertWord (permPrefix w j)) n)
      (fun r => (h4 r).symm) hlen h3).symm

/-- Transposing a growth diagram (p. 330, second proof of Theorem 7.13.1): the growth diagram of
`w⁻¹` is the reflection of that of `w` in the diagonal from the lower left to the upper right
corner, `ν_{w⁻¹}(i, j) = ν_w(j, i)`. -/
@[enumerative_combinatorics "lem_7_13_p330_growth_inv"]
theorem growthDiagram_inv {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    growthDiagram w⁻¹ i j = growthDiagram w j i := by
  have hg := isGrowthDiagram_growthDiagram w⁻¹
  have hg' := isGrowthDiagram_growthDiagram w
  induction i generalizing j with
  | zero =>
    rw [hg.zero_left]
    rcases j with _ | j
    · rw [hg'.zero_left]
    · rw [hg'.succ_zero]
  | succ i ih =>
    induction j with
    | zero => rw [hg.succ_zero, hg'.zero_left]
    | succ j ihj =>
      rw [hg.succ_succ, hg'.succ_succ, ih j, ih (j + 1), ihj, hasX_inv,
        localRule_comm]

end

end EnumerativeCombinatorics
