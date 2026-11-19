/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.Partition.Restricted
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial

/-!
# Partitions and their Young diagrams

## Section 7.2: partitions, conjugation and containment

Two facts of Section 7.2 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
pp. 287-288, connecting Chapter 1's partitions `Nat.Partition n` (parts read through
`partitionPart`, conjugation `partitionConjugate`) to Mathlib's `YoungDiagram` through
`youngDiagramOf`:

* the diagram of the conjugate partition `λ'` is the transpose of the diagram of `λ` (p. 287);
* containment `μ ⊆ λ`, defined by `μ_i ≤ λ_i` for all `i`, is containment of diagrams, i.e. the
  order of Young's lattice (pp. 287-288).

The partitions of `n` are in bijection with the Young diagrams with `n` cells (p. 322); the
bijection is `partitionEquivYoungDiagram`, whose inverse reads off the row lengths, with its basic
API (`rowLens_youngDiagramOf`, `rowLen_youngDiagramOf`, `card_cells_youngDiagramOf`,
`youngDiagramOf_injective`, `exists_youngDiagramOf_eq`).

Indices are `0`-based: the book's `λ_i` is `partitionPart λ (i - 1)`.

## Section 7.2: partitions, conjugation and containment (proofs)

The Young diagram `youngDiagramOf λ` of a partition `λ` consists of the cells `(i, j)` with
`j < λ_{i+1}` (`0`-indexed rows and columns). From this description, in this file:

* the diagram of the conjugate `λ'` is the transpose of the diagram of `λ`, since
  `j < λ'_{i+1} ↔ i < λ_{j+1}`;
* `μ_i ≤ λ_i` for every `i` if and only if the diagram of `μ` lies in that of `λ`.

### Main results

* `EnumerativeCombinatorics.mem_youngDiagramOf_iff`: `(i, j) ∈ youngDiagramOf λ ↔ j < λ_{i+1}`.

### References

* [R. P. Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Section 7.2, pp. 287-288.

## Monomial expansion of Schur functions ((7.35), (7.36), p. 311)

Since `s_{λ/ν}` lies in `Λⁿ_R` with `n = |λ/ν|` (Theorem 7.10.2), and an element `f` of `Λⁿ_R`
is `∑_{μ ⊢ n} [x^μ] f · m_μ`, we get `s_{λ/ν} = ∑_{μ ⊢ n} K_{λ/ν,μ} m_μ`, the coefficient of
`x^μ` in `s_{λ/ν}` being `K_{λ/ν,μ}` by definition. Taking `ν = ∅` gives
`s_λ = ∑_{μ ⊢ n} K_{λμ} m_μ` for `λ ⊢ n`, since `youngDiagramOf λ` has `n` cells.

### Main results

* `EnumerativeCombinatorics.card_cellsOfRowLens`: the diagram with row lengths `w` has `w.sum`
  cells.

(7.35) and (7.36) themselves are stated and proved in
`EnumerativeCombinatorics.SymmetricFunction.Schur.Basic`.

### References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]

## Partitions and Young diagrams

The dictionary between partitions `λ ⊢ k` (Mathlib's `Nat.Partition k`) and Young diagrams with
`k` cells used in the proof of the bialternant formula, beyond the bijection
`EnumerativeCombinatorics.partitionEquivYoungDiagram`: the parts of a partition are the row
lengths of its diagram, and dominance order is antisymmetric on partitions.

### Main results

* `EnumerativeCombinatorics.partitionPart_eq_rowLen`: the parts of a partition are the row
  lengths of its diagram.
* `EnumerativeCombinatorics.eq_of_dominanceLE_of_dominanceLE`: dominance order is
  antisymmetric.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- The cell `(i, j)` lies in the Young diagram of `λ` exactly when `j < λ_{i+1}`. -/
theorem mem_youngDiagramOf_iff {n : ℕ} (l : n.Partition) (c : ℕ × ℕ) :
    c ∈ youngDiagramOf l ↔ c.2 < partitionPart l c.1 := by
  unfold youngDiagramOf partitionPart
  rw [YoungDiagram.mem_ofRowLens, List.getD_eq_getElem?_getD]
  refine ⟨fun ⟨h, hc⟩ => by simpa [List.getElem?_eq_getElem h] using hc, fun hc => ?_⟩
  by_cases h : c.1 < (l.parts.sort (· ≥ ·)).length
  · exact ⟨h, by simpa [List.getElem?_eq_getElem h] using hc⟩
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hc

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- The Young diagram of the conjugate partition `λ'` is the transpose of the Young diagram
of `λ` (p. 287). -/
@[enumerative_combinatorics "lem_7_2_p287_conjugate_transpose"]
theorem youngDiagramOf_partitionConjugate {n : ℕ} (l : n.Partition) :
    youngDiagramOf (partitionConjugate l) = (youngDiagramOf l).transpose := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, mem_youngDiagramOf_iff,
    Prod.fst_swap, Prod.snd_swap]
  exact (lt_partitionPart_iff_lt_partitionPart_partitionConjugate l i j).symm

/-- Containment of partitions is containment of their Young diagrams (pp. 287-288): for
`μ ⊢ m` and `λ ⊢ n`, `μ_i ≤ λ_i` for every `i` if and only if the diagram of `μ` lies in the
diagram of `λ`. -/
@[enumerative_combinatorics "lem_7_2_p287_contained_iff"]
theorem forall_partitionPart_le_iff_youngDiagramOf_le {m n : ℕ} (μ : m.Partition)
    (l : n.Partition) :
    (∀ i, partitionPart μ i ≤ partitionPart l i) ↔ youngDiagramOf μ ≤ youngDiagramOf l := by
  refine ⟨fun h c hc => ?_, fun h i => not_lt.mp fun hlt => ?_⟩
  · rw [mem_youngDiagramOf_iff] at hc ⊢
    exact hc.trans_le (h c.1)
  · exact lt_irrefl _ ((mem_youngDiagramOf_iff l (i, partitionPart l i)).mp
      (h ((mem_youngDiagramOf_iff μ _).mpr hlt)))

/-- `λ ↦ youngDiagramOf λ` is a bijection from the partitions of `n` onto the Young diagrams
with `n` cells (p. 322). -/
@[enumerative_combinatorics "lem_7_12_p322_youngDiagramOf_bij"]
theorem bijOn_youngDiagramOf (n : ℕ) :
    Set.BijOn (youngDiagramOf (n := n)) Set.univ {μ : YoungDiagram | μ.cells.card = n} := by
  have hcard (μ : YoungDiagram) : μ.cells.card = μ.rowLens.sum := by
    have hsum : μ.rowLens.sum = ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i := by
      rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
        Multiset.sum_coe, YoungDiagram.rowLens]
    rw [hsum, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (μ.colLen 0))]
    · exact Finset.sum_congr rfl fun i _ => μ.rowLen_eq_card.symm
    · rintro ⟨i, j⟩ hc
      rw [Finset.mem_coe, Finset.mem_range]
      exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hc)
        (μ.colLen_anti 0 j (Nat.zero_le _))
  have hrows (l : n.Partition) : (youngDiagramOf l).rowLens = l.parts.sort (· ≥ ·) :=
    YoungDiagram.rowLens_ofRowLens_eq_self fun _ hx => l.parts_pos ((Multiset.mem_sort _).mp hx)
  refine ⟨fun l _ => ?_, fun l _ m _ hlm => ?_, fun μ hμ => ?_⟩
  · rw [Set.mem_ofPred_eq, hcard, hrows, ← Multiset.sum_coe, Multiset.sort_eq, l.parts_sum]
  · have h := congrArg YoungDiagram.rowLens hlm
    rw [hrows, hrows] at h
    exact Nat.Partition.ext (by rw [← Multiset.sort_eq l.parts (· ≥ ·), h, Multiset.sort_eq])
  · refine ⟨⟨μ.rowLens, fun hx => μ.pos_of_mem_rowLens _ hx, ?_⟩, trivial, ?_⟩
    · rw [Multiset.sum_coe, ← hcard, hμ]
    · refine Eq.trans ?_ YoungDiagram.ofRowLens_to_rowLens_eq_self
      unfold youngDiagramOf
      congr 1
      rw [Multiset.coe_sort,
        List.mergeSort_eq_self _ (List.sortedGE_iff_pairwise.mp μ.rowLens_sorted)]

/-! ### Partitions of `n` and Young diagrams with `n` cells -/

/-- The row lengths of the diagram of a partition are its parts in decreasing order. -/
theorem rowLens_youngDiagramOf {n : ℕ} (l : n.Partition) :
    (youngDiagramOf l).rowLens = l.parts.sort (· ≥ ·) :=
  YoungDiagram.rowLens_ofRowLens_eq_self fun _ hx => l.parts_pos ((Multiset.mem_sort _).mp hx)

/-- Row `i` of the diagram of `λ` has length `λ_{i+1} = partitionPart λ i`. -/
theorem rowLen_youngDiagramOf {n : ℕ} (l : n.Partition) (i : ℕ) :
    (youngDiagramOf l).rowLen i = partitionPart l i :=
  eq_of_forall_lt_iff fun j =>
    YoungDiagram.mem_iff_lt_rowLen.symm.trans (mem_youngDiagramOf_iff l (i, j))

/-- The diagram of a partition of `n` has `n` cells. -/
theorem card_cells_youngDiagramOf {n : ℕ} (l : n.Partition) :
    (youngDiagramOf l).cells.card = n :=
  (bijOn_youngDiagramOf n).mapsTo trivial

/-- A partition is determined by its Young diagram. -/
theorem youngDiagramOf_injective (n : ℕ) : Function.Injective (youngDiagramOf (n := n)) :=
  fun _ _ h => (bijOn_youngDiagramOf n).injOn trivial trivial h

/-- The diagram of the partition whose parts are the row lengths of `μ` is `μ`. -/
theorem youngDiagramOf_mk_rowLens (μ : YoungDiagram) {n : ℕ}
    (hpos : ∀ {i}, i ∈ (μ.rowLens : Multiset ℕ) → 0 < i) (hsum : (μ.rowLens : Multiset ℕ).sum = n) :
    youngDiagramOf (⟨μ.rowLens, hpos, hsum⟩ : n.Partition) = μ := by
  refine Eq.trans ?_ YoungDiagram.ofRowLens_to_rowLens_eq_self
  unfold youngDiagramOf
  congr 1
  rw [Multiset.coe_sort, List.mergeSort_eq_self _ (List.sortedGE_iff_pairwise.mp μ.rowLens_sorted)]

/-- The partitions of `n` are in bijection with the Young diagrams with `n` cells (p. 322): a
partition goes to its diagram, a diagram to the partition whose parts are its row lengths. -/
def partitionEquivYoungDiagram (n : ℕ) :
    n.Partition ≃ {μ : YoungDiagram // μ.cells.card = n} where
  toFun l := ⟨youngDiagramOf l, card_cells_youngDiagramOf l⟩
  invFun μ :=
    { parts := μ.1.rowLens
      parts_pos := fun hi => μ.1.pos_of_mem_rowLens _ (Multiset.mem_coe.mp hi)
      parts_sum := by
        have h := card_cells_youngDiagramOf (⟨μ.1.rowLens,
          fun hi => μ.1.pos_of_mem_rowLens _ (Multiset.mem_coe.mp hi), rfl⟩ :
            (μ.1.rowLens : Multiset ℕ).sum.Partition)
        rw [youngDiagramOf_mk_rowLens, μ.2] at h
        exact h.symm }
  left_inv l := youngDiagramOf_injective n (youngDiagramOf_mk_rowLens _ _ _)
  right_inv μ := Subtype.ext (youngDiagramOf_mk_rowLens _ _ _)

@[simp]
theorem coe_partitionEquivYoungDiagram_apply {n : ℕ} (l : n.Partition) :
    (partitionEquivYoungDiagram n l : YoungDiagram) = youngDiagramOf l :=
  rfl

/-- The parts of the partition of a diagram are its row lengths. -/
@[simp]
theorem parts_partitionEquivYoungDiagram_symm {n : ℕ}
    (μ : {μ : YoungDiagram // μ.cells.card = n}) :
    ((partitionEquivYoungDiagram n).symm μ).parts = μ.1.rowLens :=
  rfl

/-- The diagram of the partition of a diagram `μ` is `μ`. -/
@[simp]
theorem youngDiagramOf_partitionEquivYoungDiagram_symm {n : ℕ}
    (μ : {μ : YoungDiagram // μ.cells.card = n}) :
    youngDiagramOf ((partitionEquivYoungDiagram n).symm μ) = μ :=
  congrArg Subtype.val ((partitionEquivYoungDiagram n).apply_symm_apply μ)

/-- Every Young diagram with `n` cells is the diagram of a partition of `n`. -/
theorem exists_youngDiagramOf_eq {n : ℕ} (μ : YoungDiagram) (hμ : μ.cells.card = n) :
    ∃ l : n.Partition, youngDiagramOf l = μ :=
  ⟨_, youngDiagramOf_partitionEquivYoungDiagram_symm ⟨μ, hμ⟩⟩

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- The diagram with row lengths `w` has `w.sum` cells. -/
theorem card_cellsOfRowLens (w : List ℕ) : (YoungDiagram.cellsOfRowLens w).card = w.sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [YoungDiagram.cellsOfRowLens, Finset.card_union_of_disjoint, Finset.card_product,
      Finset.card_singleton, Finset.card_range, Finset.card_map, ih, List.sum_cons, one_mul]
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1
    simp only [Finset.mem_map, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
      Prod.exists, Prod.map, Prod.mk.injEq] at h2
    obtain ⟨_, _, _, h, _⟩ := h2
    exact Nat.succ_ne_zero _ (h.trans h1.1)

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open YoungDiagram

/-- The number of cells of a Young diagram is the sum of its row lengths. -/
theorem sum_rowLens (μ : YoungDiagram) : μ.rowLens.sum = μ.cells.card := by
  conv_rhs => rw [← ofRowLens_to_rowLens_eq_self (μ := μ)]
  exact (card_cellsOfRowLens _).symm

/-- Transposition preserves the number of cells. -/
theorem card_cells_transpose (μ : YoungDiagram) : μ.transpose.cells.card = μ.cells.card := by
  simp [YoungDiagram.transpose]

/-- The empty diagram is its own transpose. -/
theorem transpose_bot : (⊥ : YoungDiagram).transpose = ⊥ := by
  ext x
  simp

/-- Transposition of Young diagrams is injective. -/
theorem transpose_injective : Function.Injective YoungDiagram.transpose := fun μ ν h => by
  rw [← transpose_transpose μ, h, transpose_transpose]

/-- The `i`-th entry of the list of row lengths, `0` past its end, is the `i`-th row length. -/
theorem getD_rowLens (μ : YoungDiagram) (i : ℕ) : μ.rowLens.getD i 0 = μ.rowLen i := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < μ.rowLens.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some, get_rowLens]
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]
    rw [length_rowLens] at hi
    by_contra h
    exact hi (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero (Ne.symm h))))

/-- Two Young diagrams with the same row lengths are equal. -/
theorem eq_of_rowLen_eq {μ ν : YoungDiagram} (h : ∀ i, μ.rowLen i = ν.rowLen i) : μ = ν := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, h]

/-- `ofRowLens` depends only on the list of row lengths. -/
theorem ofRowLens_congr {w w' : List ℕ} (h : w = w') (hw : w.SortedGE) (hw' : w'.SortedGE) :
    ofRowLens w hw = ofRowLens w' hw' := by
  subst h
  rfl

/-- The parts of a partition are the row lengths of its diagram. -/
theorem partitionPart_eq_rowLen {k : ℕ} (l : k.Partition) (i : ℕ) :
    partitionPart l i = (youngDiagramOf l).rowLen i := by
  rw [partitionPart, ← rowLens_youngDiagramOf, getD_rowLens]

/-- Dominance order on the partitions of `k` is antisymmetric. -/
theorem eq_of_dominanceLE_of_dominanceLE {k : ℕ} {l l' : k.Partition} (h : DominanceLE l l')
    (h' : DominanceLE l' l) : l = l' := by
  have hsum : ∀ i, ∑ j ∈ Finset.range i, partitionPart l j =
      ∑ j ∈ Finset.range i, partitionPart l' j := fun i => le_antisymm (h i) (h' i)
  refine youngDiagramOf_injective k (eq_of_rowLen_eq fun i => ?_)
  have := hsum (i + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum i, Nat.add_left_cancel_iff] at this
  rw [← partitionPart_eq_rowLen, ← partitionPart_eq_rowLen, this]

/-- A sum over the partitions of `k` of a function of their diagrams depends on `k` only up to
propositional equality. -/
theorem sum_filter_youngDiagramOf_congr {M : Type*} [AddCommMonoid M] {k k' : ℕ} (h : k = k')
    (p : YoungDiagram → Prop) [DecidablePred p] (f : YoungDiagram → M) :
    ∑ ρ : k.Partition with p (youngDiagramOf ρ), f (youngDiagramOf ρ) =
      ∑ ρ : k'.Partition with p (youngDiagramOf ρ), f (youngDiagramOf ρ) := by
  subst h
  rfl

/-- Dominance order is transitive. -/
theorem DominanceLE.trans {k : ℕ} {l l' l'' : k.Partition} (h : DominanceLE l l')
    (h' : DominanceLE l' l'') : DominanceLE l l'' :=
  fun i => (h i).trans (h' i)

end EnumerativeCombinatorics
