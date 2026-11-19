/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.ReadingOrder
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Rectify
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows

/-!
# Tableaux with an increasing reading word rectify to one row

A helper on p. 434 of Section A1.3 of Appendix 1 to Chapter 7 of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999): a filling of a skew shape whose columns increase
downwards and whose reading word is strictly increasing is a tableau with distinct entries, and its
rectification `jdt(F)` is the one-row tableau holding the letters of its reading word in order.

The reading word (Definition A1.1.5) lists the cells bottom row first, each row from left to
right (`cellsInReadingOrder`, ordered by `ReadsBefore`). An increasing word admits no Knuth move in
either direction, so its Knuth class is a single word; by (A1.133) the rectification has the same
reading word. In a straight tableau whose reading word increases, a cell below row `0` would be
read before the cell above it, which holds a smaller entry; so all cells lie in row `0`.

## Main results

* `isTableau_of_pairwise_lt_readingWord`: such a filling is a tableau.
* `rectify_eq_of_pairwise_lt_readingWord`: the rectification is the one-row tableau of
  the reading word.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Appendix 1, p. 434.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section


/-! ### Fillings with an increasing reading word -/

/-- A filling of a skew shape whose columns increase downwards and whose reading word strictly
increases is a tableau (its rows increase and its entries are distinct). -/
theorem isTableau_of_pairwise_lt_readingWord {F : SkewFilling} (hF : IsSkewShape F.cells)
    (hcol : ∀ c ∈ F.cells, ∀ d ∈ F.cells, c.2 = d.2 → c.1 < d.1 → F.entry c < F.entry d)
    (hw : F.readingWord.Pairwise (· < ·)) : F.IsTableau where
  isSkewShape := hF
  row_lt _ _ _ h h' hj := entry_lt_of_readsBefore hw h h' (Or.inr ⟨rfl, hj⟩)
  col_lt _ _ _ h h' hi := hcol _ h _ h' rfl hi
  injOn c hc d hd he := by
    by_contra hne
    have hread : ReadsBefore c d ∨ ReadsBefore d c := by
      obtain ⟨a, b⟩ := c
      obtain ⟨a', b'⟩ := d
      simp only [Prod.mk.injEq] at hne
      unfold ReadsBefore
      omega
    rcases hread with h | h
    · exact (entry_lt_of_readsBefore hw hc hd h).ne he
    · exact (entry_lt_of_readsBefore hw hd hc h).ne he.symm

/-! ### One-row fillings -/

/-- The reading word of a filling of the first `m` cells of row `0` lists its entries from left
to right. -/
theorem readingWord_eq_map_range_of_cells_eq {G : SkewFilling} {m : ℕ}
    (hG : G.cells = (range m).image fun j => (0, j)) :
    G.readingWord = (List.range m).map fun j => G.entry (0, j) := by
  have hmem : ∀ c, c ∈ cellsInReadingOrder G.cells ↔ c ∈ (List.range m).map fun j => (0, j) := by
    intro c
    rw [mem_cellsInReadingOrder, hG]
    simp [eq_comm]
  have hpair : ((List.range m).map fun j => ((0, j) : ℕ × ℕ)).Pairwise ReadsBefore := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => Or.inr ⟨rfl, h⟩
  have hperm : (cellsInReadingOrder G.cells).Perm ((List.range m).map fun j => (0, j)) :=
    (List.perm_ext_iff_of_nodup (nodup_cellsInReadingOrder G.cells)
      (nodup_of_pairwise_readsBefore hpair)).2 hmem
  rw [readingWord_eq_map,
    hperm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h' h.asymm)
      (pairwise_cellsInReadingOrder G.cells) hpair, List.map_map]
  rfl

/-- In a straight tableau whose reading word strictly increases, every cell lies in row `0`. -/
theorem fst_eq_zero_of_pairwise_lt_readingWord {U : SkewFilling} (hUT : U.IsTableau)
    (hUS : U.IsStraight) (hw : U.readingWord.Pairwise (· < ·)) : ∀ c ∈ U.cells, c.1 = 0 := by
  rintro ⟨i, j⟩ hc
  by_contra hi
  have hc' : (i - 1, j) ∈ U.cells :=
    hUS (Prod.mk_le_mk.2 ⟨Nat.sub_le i 1, le_rfl⟩) (Finset.mem_coe.2 hc)
  have h₁ := hUT.col_lt (i - 1) i j hc' hc (by omega)
  have h₂ := entry_lt_of_readsBefore hw hc hc' (Or.inl (by simp only; omega))
  omega

/-- A straight shape lying in row `0` consists of the first `card` cells of that row. -/
theorem cells_eq_image_range_of_fst_eq_zero {U : SkewFilling} (hUS : U.IsStraight)
    (hrow : ∀ c ∈ U.cells, c.1 = 0) : U.cells = (range U.cells.card).image fun j => (0, j) := by
  have hinj : Function.Injective fun k : ℕ => ((0, k) : ℕ × ℕ) := fun _ _ h => (Prod.mk.inj h).2
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ hinj, card_range])
  rintro ⟨i, j⟩ hc
  obtain rfl : i = 0 := hrow _ hc
  refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 ?_, rfl⟩
  have hsub : (range (j + 1)).image (fun k => ((0, k) : ℕ × ℕ)) ⊆ U.cells := by
    intro c hc'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc'
    exact hUS (Prod.mk_le_mk.2 ⟨le_rfl, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)⟩)
      (Finset.mem_coe.2 hc)
  simpa [card_image_of_injective _ hinj] using Finset.card_le_card hsub

/-- A tableau with an increasing reading word rectifies to one row (used in the proof of
Lemma A1.3.6, p. 434): let `F` be a filling of a skew shape whose columns strictly increase
downwards and whose reading word is strictly increasing (so its rows increase and its entries are
distinct: `F` is a tableau with distinct entries). Then `jdt(F)` is the one-row tableau on the
cells `(0, 0), …, (0, m - 1)`, `m` the number of cells of `F`, holding the entries of `F` in
increasing order, i.e. the letters of its reading word. -/
@[enumerative_combinatorics "lem_7A1_3_p434_one_row_rectify"]
theorem rectify_eq_of_pairwise_lt_readingWord (F : SkewFilling) (hF : IsSkewShape F.cells)
    (hcol : ∀ c ∈ F.cells, ∀ d ∈ F.cells, c.2 = d.2 → c.1 < d.1 → F.entry c < F.entry d)
    (hw : F.readingWord.Pairwise (· < ·)) :
    rectify F =
      SkewFilling.mk' ((range F.cells.card).image fun j => (0, j))
        fun c => F.readingWord.getD c.2 0 := by
  have hT := isTableau_of_pairwise_lt_readingWord hF hcol hw
  obtain ⟨hUT, hUS, -, -⟩ := rectify_spec hT
  set U := rectify F
  have hUw : U.readingWord = F.readingWord :=
    eq_of_knuthEquiv_of_pairwise (knuthEquiv_readingWord_rectify hT) (Or.inr hw)
  have hcard : U.cells.card = F.cells.card := by
    rw [← length_readingWord, ← length_readingWord, hUw]
  have hcells : U.cells = (range F.cells.card).image fun j => (0, j) :=
    hcard ▸ cells_eq_image_range_of_fst_eq_zero hUS
      (fst_eq_zero_of_pairwise_lt_readingWord hUT hUS (hUw ▸ hw))
  refine SkewFilling.ext hcells ?_
  funext c
  simp only [SkewFilling.mk']
  split_ifs with hc
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    rw [← hUw, readingWord_eq_map_range_of_cells_eq hcells,
      List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  · exact U.entry_eq_zero c (hcells ▸ hc)

end

end EnumerativeCombinatorics
