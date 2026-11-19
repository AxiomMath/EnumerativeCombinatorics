/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.Partition.Dominance
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf

/-!
# Kostka numbers and dominance order

Let `λ, μ ⊢ n`. A semistandard Young tableau of shape `λ` has, by column strictness, every entry
of row `i` at least `i` (rows and entries `0`-indexed). Hence the entries `< i` of a tableau of
shape `λ` and type `μ` lie in the first `i` rows, so `μ_1 + ⋯ + μ_i ≤ λ_1 + ⋯ + λ_i`: a nonzero
Kostka number `K_{λμ}` forces `μ ≤ λ` in dominance order. When `μ = λ` the inclusion is an
equality for every `i`, which pins every entry of row `i` to `i`: the only tableau of shape and
type `λ` is `SemistandardYoungTableau.highestWeight`, and `K_{λλ} = 1`.

Dominance order is a partial order on the finite set `Par(n)`, so it has a linear extension,
given by an injective position function `r : Par(n) → ℕ`; for any such `r` the Kostka matrix is
lower unitriangular.

## Main results

* `sum_partitionPart_le`: a tableau of shape `λ` and type `μ` forces `μ ≤ λ`.
* `eq_highestWeight`: the only tableau of shape and type `λ` is the highest
  weight tableau.
* `dominancePartialOrder`: dominance order on `Par(n)` as a partial order.
* `EnumerativeCombinatorics.kostka_lowerUnitriangular_aux`: the Kostka matrix is lower
  unitriangular for every linear extension of dominance order.

Proposition 7.10.5 and Corollary 7.10.6 themselves are stated and proved in
`EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Proposition 7.10.5 and
  Corollary 7.10.6.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The number of cells in the first `i` rows of a Young diagram is the sum of the first `i`
row lengths. -/
theorem card_filter_fst_lt (μ : YoungDiagram) (i : ℕ) :
    (μ.cells.filter fun c => c.1 < i).card = ∑ r ∈ range i, μ.rowLen r := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range i)
    (fun c hc => mem_range.mpr (mem_filter.mp hc).2)]
  refine sum_congr rfl fun r hr => ?_
  rw [YoungDiagram.rowLen_eq_card]
  congr 1
  ext c
  simp only [mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_row_iff]
  constructor
  · rintro ⟨⟨hc, -⟩, rfl⟩
    exact ⟨hc, rfl⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨⟨hc, mem_range.mp hr⟩, rfl⟩

/-- The number of entries `< i` of a tableau is `∑_{k < i}` of its type. -/
theorem sum_range_tabContent {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i : ℕ) :
    ∑ k ∈ range i, tabContent T k = (μ.cells.filter fun c => T c.1 c.2 < i).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun c => T c.1 c.2) (t := range i)
    (s := μ.cells.filter fun c => T c.1 c.2 < i)
    (fun c hc => mem_range.mpr (mem_filter.mp hc).2)]
  refine sum_congr rfl fun k hk => ?_
  unfold tabContent
  congr 1
  ext c
  simp only [mem_filter]
  constructor
  · rintro ⟨hc, rfl⟩
    exact ⟨⟨hc, mem_range.mp hk⟩, rfl⟩
  · rintro ⟨⟨hc, -⟩, rfl⟩
    exact ⟨hc, rfl⟩

/-- By column strictness, every entry in row `i` of a semistandard tableau is at least `i`. -/
theorem le_entry {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    ∀ {i j : ℕ}, (i, j) ∈ μ → i ≤ T i j
  | 0, _, _ => Nat.zero_le _
  | i + 1, j, h => by
    have h' : (i, j) ∈ μ := μ.up_left_mem (Nat.le_succ i) le_rfl h
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (le_entry T h') (T.col_strict (Nat.lt_succ_self i) h))

/-- The cells with entry `< i` lie in the first `i` rows. -/
theorem filter_entry_lt_subset {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i : ℕ) :
    (μ.cells.filter fun c => T c.1 c.2 < i) ⊆ μ.cells.filter fun c => c.1 < i := by
  intro c hc
  rw [mem_filter] at hc ⊢
  exact ⟨hc.1, lt_of_le_of_lt (le_entry T ((YoungDiagram.mem_cells c).mp hc.1)) hc.2⟩

/-- For a tableau of shape `λ` and type `μ`, `μ_1 + ⋯ + μ_i ≤ λ_1 + ⋯ + λ_i`. -/
theorem sum_partitionPart_le {n : ℕ} {lam μ : n.Partition}
    (T : SemistandardYoungTableau (youngDiagramOf lam))
    (hT : ∀ k, tabContent T k = partitionExp μ k) (i : ℕ) :
    ∑ j ∈ range i, partitionPart μ j ≤ ∑ j ∈ range i, partitionPart lam j := by
  have h1 : ∑ j ∈ range i, partitionPart μ j = ∑ j ∈ range i, tabContent T j :=
    sum_congr rfl fun j _ => by rw [hT, partitionExp_apply]
  have h2 : ∑ j ∈ range i, partitionPart lam j =
      ∑ j ∈ range i, (youngDiagramOf lam).rowLen j :=
    sum_congr rfl fun j _ => (rowLen_youngDiagramOf lam j).symm
  rw [h1, h2, sum_range_tabContent, ← card_filter_fst_lt]
  exact card_le_card (filter_entry_lt_subset T i)

/-- The highest weight tableau of shape `λ` has type `λ`. -/
theorem tabContent_highestWeight {n : ℕ} (lam : n.Partition) (k : ℕ) :
    tabContent (SemistandardYoungTableau.highestWeight (youngDiagramOf lam)) k =
      partitionExp lam k := by
  rw [partitionExp_apply, ← rowLen_youngDiagramOf, YoungDiagram.rowLen_eq_card]
  unfold tabContent
  congr 1
  ext ⟨a, b⟩
  rw [mem_filter, YoungDiagram.mem_row_iff, YoungDiagram.mem_cells,
    SemistandardYoungTableau.highestWeight_apply]
  exact and_congr_right fun hc => by rw [if_pos hc]

/-- The only tableau of shape `λ` and type `λ` is the highest weight tableau. -/
theorem eq_highestWeight {n : ℕ} {lam : n.Partition}
    (T : SemistandardYoungTableau (youngDiagramOf lam))
    (hT : ∀ k, tabContent T k = partitionExp lam k) :
    T = SemistandardYoungTableau.highestWeight (youngDiagramOf lam) := by
  have hfilter : ∀ i, ((youngDiagramOf lam).cells.filter fun c => T c.1 c.2 < i) =
      (youngDiagramOf lam).cells.filter fun c => c.1 < i := by
    intro i
    refine eq_of_subset_of_card_le (filter_entry_lt_subset T i) ?_
    rw [card_filter_fst_lt, ← sum_range_tabContent]
    exact (sum_congr rfl fun j _ => by
      rw [hT, partitionExp_apply, rowLen_youngDiagramOf]).le
  ext i j
  rw [SemistandardYoungTableau.highestWeight_apply]
  split_ifs with hc
  · have hmem : (i, j) ∈ (youngDiagramOf lam).cells.filter fun c => T c.1 c.2 < i + 1 := by
      rw [hfilter, mem_filter]
      exact ⟨(YoungDiagram.mem_cells _).mpr hc, Nat.lt_succ_self i⟩
    have := le_entry T hc
    simp only [mem_filter] at hmem
    omega
  · exact T.zeros hc

/-- Dominance order on `Par(n)`, as a `PartialOrder`. -/
@[reducible]
def dominancePartialOrder (n : ℕ) : PartialOrder n.Partition where
  le := DominanceLE
  le_refl _ _ := le_rfl
  le_trans _ _ _ hab hbc i := (hab i).trans (hbc i)
  le_antisymm := (isPartialOrder_dominanceLE n).antisymm

/-- **Corollary 7.10.6** ("In fact"). For every linear order of `Par(n)` extending dominance
order, the Kostka matrix is lower unitriangular. (The injectivity of `r` is not needed; it is
carried so that the statement of Corollary 7.10.6 can pass it on.) -/
theorem kostka_lowerUnitriangular_aux {n : ℕ} (r : n.Partition → ℕ)
    (_hr : Function.Injective r)
    (hmono : ∀ μ lam : n.Partition, DominanceLE μ lam → r μ ≤ r lam) :
    (∀ lam μ : n.Partition, r lam < r μ →
        kostka (youngDiagramOf lam) (partitionExp μ) = 0) ∧
      ∀ lam : n.Partition, kostka (youngDiagramOf lam) (partitionExp lam) = 1 := by
  refine ⟨fun lam μ hlt => by_contra fun h => hlt.not_ge (hmono μ lam ?_), fun lam => ?_⟩
  · obtain ⟨⟨T, hT⟩⟩ := (Nat.card_ne_zero.mp h).1
    exact sum_partitionPart_le T hT
  · exact Nat.card_eq_one_iff_exists.mpr
      ⟨⟨_, tabContent_highestWeight lam⟩, fun T => Subtype.ext (eq_highestWeight T.1 T.2)⟩

end EnumerativeCombinatorics
