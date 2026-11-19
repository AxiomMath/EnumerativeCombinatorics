/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity

/-!
# Young diagrams of partitions: rows, size and comparison

Facts about the Young diagram `youngDiagramOf μ` of a partition `μ ⊢ m` (used in the proof of
Theorem 7.17.1 of Stanley, *Enumerative Combinatorics* Vol. 2): the rows of `youngDiagramOf μ`
are the parts `partitionPart μ i`, it has `ℓ(μ)` rows, `∑_{i < m} μ_{i+1} = m`, and two partitions
of the same `m` with nested diagrams are equal (`eq_of_youngDiagramOf_le`).

## Partitions through their row lengths

The cells of `youngDiagramOf λ` are the `(i, c)` with `c < λ_i` (`λ_i = partitionPart λ i`, rows
indexed from `0`); the row lengths of a partition are weakly decreasing, sum to its size, and
every weakly decreasing, eventually zero sequence of row lengths is that of a partition.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section Partitions

/-- `∑_{i < N} l_i = l.sum` once `N` is at least the length of `l`. -/
theorem sum_range_getD_eq_sum (l : List ℕ) {N : ℕ} (hN : l.length ≤ N) :
    ∑ i ∈ range N, l.getD i 0 = l.sum := by
  induction l generalizing N with
  | nil => simp
  | cons a t ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [sum_range_succ', List.sum_cons, List.getD_cons_zero, add_comm a]
    simp only [List.getD_cons_succ]
    rw [ih (by simpa using hN)]

/-- The parts of a partition `μ` are positive. -/
theorem pos_of_mem_sort_parts {m : ℕ} (μ : m.Partition) :
    ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx =>
  μ.parts_pos ((Multiset.mem_sort _).mp hx)

/-- The Young diagram of `μ` has `ℓ(μ)` rows. -/
theorem colLen_zero_youngDiagramOf {m : ℕ} (μ : m.Partition) :
    (youngDiagramOf μ).colLen 0 = μ.parts.card := by
  rw [← YoungDiagram.length_rowLens, rowLens_youngDiagramOf, Multiset.length_sort]

/-- `∑_{i < m} μ_{i+1} = m` for `μ ⊢ m`. -/
theorem sum_range_partitionPart {m : ℕ} (μ : m.Partition) :
    ∑ i ∈ range m, partitionPart μ i = m := by
  unfold partitionPart
  rw [sum_range_getD_eq_sum _ (by simpa using card_parts_le μ), ← Multiset.sum_coe,
    Multiset.sort_eq, μ.parts_sum]

/-- Two partitions of the same `m` whose diagrams are nested are equal. -/
theorem eq_of_youngDiagramOf_le {m : ℕ} {μ lam : m.Partition}
    (h : youngDiagramOf μ ≤ youngDiagramOf lam) : μ = lam := by
  apply youngDiagramOf_injective
  have hle : ∀ i, partitionPart μ i ≤ partitionPart lam i := by
    intro i
    rw [← rowLen_youngDiagramOf, ← rowLen_youngDiagramOf]
    by_contra hlt
    have hmem : (i, (youngDiagramOf lam).rowLen i) ∈ youngDiagramOf μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hlt)
    exact (YoungDiagram.mem_iff_lt_rowLen.mp (h hmem)).false
  have hsum : ∑ i ∈ range m, partitionPart μ i = ∑ i ∈ range m, partitionPart lam i := by
    rw [sum_range_partitionPart, sum_range_partitionPart]
  have heq : ∀ i, partitionPart μ i = partitionPart lam i := by
    intro i
    by_cases hi : i < m
    · exact (sum_eq_sum_iff_of_le fun j _ => hle j).mp hsum i (mem_range.mpr hi)
    · have hμ := card_parts_le μ
      have hl := card_parts_le lam
      unfold partitionPart
      rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, rowLen_youngDiagramOf, heq]

/-- A Young diagram is determined by its row lengths. -/
theorem rowLens_injective : Function.Injective YoungDiagram.rowLens :=
  fun _ _ h => YoungDiagram.equivListRowLens.injective (Subtype.ext h)

end Partitions

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- The row lengths of a partition are weakly decreasing. -/
theorem antitone_partitionPart {k : ℕ} (l : k.Partition) : Antitone (partitionPart l) := by
  refine antitone_nat_of_succ_le fun i => ?_
  by_contra h
  have hmem : (i + 1, partitionPart l i) ∈ youngDiagramOf l :=
    (mem_youngDiagramOf_iff l _).2 (by simpa using h)
  have := (mem_youngDiagramOf_iff l _).1
    ((youngDiagramOf l).up_left_mem (Nat.le_succ i) le_rfl hmem)
  exact lt_irrefl _ this

/-- Rows of index at least the number of parts are empty. -/
theorem partitionPart_eq_zero {k : ℕ} (l : k.Partition) {i : ℕ} (hi : l.parts.card ≤ i) :
    partitionPart l i = 0 :=
  List.getD_eq_default _ _ (by simpa using hi)

/-- The cells `(i, c)` with `i < N` and `c < q i`. -/
def rowCells (q : ℕ → ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range N).sigma fun i => range (q i)).map
    ⟨fun x => (x.1, x.2), fun x y h => by
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl⟩

/-- Membership in `rowCells q N`. -/
theorem mem_rowCells {q : ℕ → ℕ} {N : ℕ} (x : ℕ × ℕ) :
    x ∈ rowCells q N ↔ x.1 < N ∧ x.2 < q x.1 := by
  simp only [rowCells, mem_map, mem_sigma, mem_range]
  constructor
  · rintro ⟨⟨i, c⟩, h, rfl⟩
    exact h
  · intro h
    exact ⟨⟨x.1, x.2⟩, h, rfl⟩

/-- `rowCells q N` has `q 0 + ⋯ + q (N - 1)` cells. -/
theorem card_rowCells (q : ℕ → ℕ) (N : ℕ) : (rowCells q N).card = ∑ i ∈ range N, q i := by
  simp [rowCells, card_sigma]

/-- The cells of the diagram of `λ` are its first `N` rows, once `λ_i = 0` for `i ≥ N`. -/
theorem youngDiagramOf_cells_eq_rowCells {k : ℕ} (l : k.Partition) {N : ℕ}
    (hN : ∀ i, N ≤ i → partitionPart l i = 0) :
    (youngDiagramOf l).cells = rowCells (partitionPart l) N := by
  ext x
  rw [YoungDiagram.mem_cells, mem_youngDiagramOf_iff, mem_rowCells]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  by_contra hx
  rw [hN x.1 (Nat.le_of_not_lt hx)] at h
  exact Nat.not_lt_zero _ h

/-- The row lengths of `λ ⊢ k` sum to `k`. -/
theorem sum_partitionPart {k : ℕ} (l : k.Partition) {N : ℕ}
    (hN : ∀ i, N ≤ i → partitionPart l i = 0) : ∑ i ∈ range N, partitionPart l i = k := by
  rw [← card_rowCells, ← youngDiagramOf_cells_eq_rowCells l hN, card_cells_youngDiagramOf]

/-- A weakly decreasing sequence of row lengths, zero from `N` on and summing to `k`, is the
sequence of row lengths of a partition of `k`. -/
theorem exists_partitionPart_eq {q : ℕ → ℕ} (hq : Antitone q) {N k : ℕ}
    (hN : ∀ i, N ≤ i → q i = 0) (hk : ∑ i ∈ range N, q i = k) :
    ∃ l : k.Partition, partitionPart l = q := by
  let D : YoungDiagram :=
    { cells := rowCells q N
      isLowerSet := by
        intro x y hyx hx
        rw [Finset.mem_coe, mem_rowCells] at hx ⊢
        obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hyx
        exact ⟨by omega, lt_of_le_of_lt h2 (lt_of_lt_of_le hx.2 (hq h1))⟩ }
  obtain ⟨l, -, hl⟩ := (bijOn_youngDiagramOf k).surjOn
    (show D ∈ {μ : YoungDiagram | μ.cells.card = k} by
      simp only [Set.mem_ofPred_eq, D, card_rowCells, hk])
  refine ⟨l, funext fun i => ?_⟩
  have key : ∀ c, c < partitionPart l i ↔ c < q i := by
    intro c
    rw [← mem_youngDiagramOf_iff l (i, c), hl, ← YoungDiagram.mem_cells]
    change (i, c) ∈ rowCells q N ↔ _
    rw [mem_rowCells]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra hi
    rw [hN i (Nat.le_of_not_lt hi)] at h
    exact Nat.not_lt_zero _ h
  rcases lt_trichotomy (partitionPart l i) (q i) with h | h | h
  · exact absurd ((key _).2 h) (lt_irrefl _)
  · exact h
  · exact absurd ((key _).1 h) (lt_irrefl _)

end EnumerativeCombinatorics
