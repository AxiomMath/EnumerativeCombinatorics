/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.RowInsertion

/-!
# Row lists of semistandard Young tableaux

A semistandard Young tableau `T` of shape `μ` is read as the list `ssytRows T` of its rows, top
to bottom. This file describes that encoding further (the characterization of row lists is
`IsSSYTRows`).

## Main results

* `ssytRows_injective`: the row list determines the shape and the
  tableau.
* `appendAtRow_ssytRows`: appending an entry at the end of a row of
  `ssytRows T` gives the row list of the enlarged shape.
* `EnumerativeCombinatorics.card_cells_eq_sum_ssytRows`: `|μ|` is the total length of the
  rows.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Section 7.11.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open YoungDiagram

/-! ### Row lengths of a Young diagram -/

/-- A cell of `μ` lies in a row of index less than the number of rows `μ.colLen 0`. -/
theorem fst_lt_colLen_zero {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) : i < μ.colLen 0 :=
  mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le j) h)

/-- The entries of `μ.rowLens`, as an option. -/
theorem getElem?_rowLens (μ : YoungDiagram) (i : ℕ) :
    μ.rowLens[i]? = if i < μ.colLen 0 then some (μ.rowLen i) else none := by
  split_ifs with h
  · simp [YoungDiagram.rowLens, List.getElem?_range h]
  · simp [YoungDiagram.rowLens, h]

/-- A Young diagram is determined by its row lengths. -/
theorem eq_of_rowLens_eq {μ₁ μ₂ : YoungDiagram} (h : μ₁.rowLens = μ₂.rowLens) : μ₁ = μ₂ :=
  equivListRowLens.injective (Subtype.ext h)

/-- The number of cells of `μ` is the sum of its row lengths. -/
theorem card_cells_eq_sum_rowLens (μ : YoungDiagram) : μ.cells.card = μ.rowLens.sum := by
  have hmaps : Set.MapsTo Prod.fst (μ.cells : Set (ℕ × ℕ)) (Finset.range (μ.colLen 0)) := by
    rintro ⟨i, j⟩ hc
    simpa using fst_lt_colLen_zero (by simpa using hc)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hrow : ∀ b, ({a ∈ μ.cells | a.1 = b} : Finset (ℕ × ℕ)).card = μ.rowLen b := fun b =>
    (μ.rowLen_eq_card).symm
  simp only [hrow, YoungDiagram.rowLens]
  generalize μ.colLen 0 = n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, List.sum_range_succ, ih]

/-! ### Basic properties of `ssytRows` -/

/-- The number of rows of `ssytRows T` is the number of rows of the shape. -/
theorem length_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    (ssytRows T).length = μ.colLen 0 := by
  simp [ssytRows]

/-- Row `i` of `ssytRows T`, as an option. -/
theorem getElem?_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i : ℕ) :
    (ssytRows T)[i]? =
      if i < μ.colLen 0 then some ((List.range (μ.rowLen i)).map (T i)) else none := by
  simp only [ssytRows, List.getElem?_mapIdx, getElem?_rowLens]
  split_ifs <;> rfl

/-- The entry of `ssytRows T` in position `(i, j)`, with defaults `[]` and `0`, is `T i j`;
outside the shape both sides are `0`. -/
theorem getD_getD_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i j : ℕ) :
    ((ssytRows T).getD i []).getD j 0 = T i j := by
  rw [getD_ssytRows, List.getD_eq_getElem?_getD]
  by_cases hj : j < μ.rowLen i
  · simp [List.getElem?_range hj]
  · simp [hj, T.zeros (mt mem_iff_lt_rowLen.1 hj)]

/-- The row lengths of `ssytRows T` are the row lengths of the shape. -/
theorem map_length_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    (ssytRows T).map List.length = μ.rowLens := by
  apply List.ext_getElem
  · simp [length_ssytRows]
  · intro i h₁ h₂
    simp [getElem_ssytRows]

/-- The number of cells of `μ` is the total length of the rows of `ssytRows T`. -/
theorem card_cells_eq_sum_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    μ.cells.card = ((ssytRows T).map List.length).sum := by
  rw [map_length_ssytRows, card_cells_eq_sum_rowLens]

/-! ### Appending at the end of a row -/

/-- The rows of `appendAtRow L r y`, for `r` at most the number of rows. -/
theorem getElem?_appendAtRow (L : List (List ℕ)) {r : ℕ} (hr : r ≤ L.length) (y i : ℕ) :
    (appendAtRow L r y)[i]? = if i = r then some (L.getD r [] ++ [y]) else L[i]? := by
  induction L generalizing r i with
  | nil =>
    obtain rfl : r = 0 := by simpa using hr
    cases i <;> simp [appendAtRow]
  | cons a as ih =>
    cases r with
    | zero => cases i <;> simp [appendAtRow]
    | succ n =>
      cases i with
      | zero => simp [appendAtRow]
      | succ k =>
        simp only [appendAtRow, List.getElem?_cons_succ, ih (by simpa using hr),
          Nat.add_right_cancel_iff, List.getD_cons_succ]

section AddCell

variable {μ ν : YoungDiagram} {r s : ℕ} (hc : (r, s) ∉ μ)
  (hν : ν.cells = insert (r, s) μ.cells)

include hν in
/-- The cells of `ν = μ ∪ {(r, s)}`. -/
theorem mem_iff_of_cells_eq_insert {c : ℕ × ℕ} : c ∈ ν ↔ c = (r, s) ∨ c ∈ μ := by
  rw [← mem_cells, hν, Finset.mem_insert, mem_cells]

include hc hν in
/-- An added cell `(r, s)` sits at the end of row `r` of `μ`. -/
theorem eq_rowLen_of_cells_eq_insert : s = μ.rowLen r := by
  have hle : μ.rowLen r ≤ s := not_lt.1 (mt mem_iff_lt_rowLen.2 hc)
  by_contra hne
  have hmem : (r, μ.rowLen r) ∈ ν :=
    ν.up_left_mem le_rfl hle ((mem_iff_of_cells_eq_insert hν).2 (Or.inl rfl))
  rcases (mem_iff_of_cells_eq_insert hν).1 hmem with h | h
  · exact hne (Prod.mk.inj h).2.symm
  · exact lt_irrefl _ (mem_iff_lt_rowLen.1 h)

include hν in
/-- An added cell lies in an existing row of `μ` or in the row just below the last one. -/
theorem le_colLen_of_cells_eq_insert : r ≤ μ.colLen 0 := by
  rcases Nat.eq_zero_or_pos r with h | h
  · omega
  · have hmem : (r - 1, 0) ∈ ν :=
      ν.up_left_mem (Nat.sub_le r 1) (Nat.zero_le s)
        ((mem_iff_of_cells_eq_insert hν).2 (Or.inl rfl))
    rcases (mem_iff_of_cells_eq_insert hν).1 hmem with h' | h'
    · simp only [Prod.mk.injEq] at h'
      omega
    · have := mem_iff_lt_colLen.1 h'
      omega

include hc hν in
/-- Adding the cell `(r, s)` lengthens row `r` by one and leaves the other rows unchanged. -/
theorem rowLen_of_cells_eq_insert (i : ℕ) :
    ν.rowLen i = μ.rowLen i + if i = r then 1 else 0 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_rowLen, mem_iff_of_cells_eq_insert hν, mem_iff_lt_rowLen, Prod.mk.injEq]
  have := eq_rowLen_of_cells_eq_insert hc hν
  split_ifs with h
  · subst h
    omega
  · simp [h]

include hν in
/-- The nonempty rows of `ν = μ ∪ {(r, s)}` are row `r` and the nonempty rows of `μ`. -/
theorem lt_colLen_iff_of_cells_eq_insert (i : ℕ) :
    i < ν.colLen 0 ↔ i = r ∨ i < μ.colLen 0 := by
  rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen]
  refine ⟨fun hi => ((mem_iff_of_cells_eq_insert hν).1 hi).imp (fun h => (Prod.mk.inj h).1) id, ?_⟩
  rintro (rfl | h)
  · exact ν.up_left_mem le_rfl (Nat.zero_le s) ((mem_iff_of_cells_eq_insert hν).2 (Or.inl rfl))
  · exact (mem_iff_of_cells_eq_insert hν).2 (Or.inr h)

end AddCell

end


/-- Appending `y` at the end of row `r` of a tableau of shape `μ` gives the row list of shape
`ν = μ ∪ {(r, s)}` with `y` in the cell `(r, s)` (step (b) of the RSK algorithm, p. 320). -/
@[enumerative_combinatorics "lem_7_11_p320_appendAtRow_ssytRows"]
theorem appendAtRow_ssytRows {μ ν : YoungDiagram} (T : SemistandardYoungTableau μ) {r s : ℕ}
    (hc : (r, s) ∉ μ) (hν : ν.cells = insert (r, s) μ.cells) (y : ℕ) :
    appendAtRow (ssytRows T) r y =
      ν.rowLens.mapIdx fun i l =>
        (List.range l).map fun b => if (i, b) = (r, s) then y else T i b := by
  have hs := eq_rowLen_of_cells_eq_insert hc hν
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_appendAtRow _ (by rw [length_ssytRows]; exact le_colLen_of_cells_eq_insert hν),
    List.getElem?_mapIdx, getElem?_rowLens, rowLen_of_cells_eq_insert hc hν]
  by_cases hi : i = r
  · subst hi
    have hlt : i < ν.colLen 0 := (lt_colLen_iff_of_cells_eq_insert hν i).2 (Or.inl rfl)
    simp only [if_pos hlt, if_true, Option.map_some, getD_ssytRows, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, ← hs]
    congr 2
    refine List.map_congr_left fun b hb => ?_
    have : b ≠ s := hs ▸ (List.mem_range.1 hb).ne
    simp [this]
  · have hiff : i < ν.colLen 0 ↔ i < μ.colLen 0 := by
      rw [lt_colLen_iff_of_cells_eq_insert hν]
      simp [hi]
    rw [getElem?_ssytRows]
    simp only [if_neg hi, add_zero]
    by_cases hlt : i < μ.colLen 0
    · rw [if_pos hlt, if_pos (hiff.2 hlt), Option.map_some]
      congr 1
      refine List.map_congr_left fun b _ => ?_
      simp [hi]
    · rw [if_neg hlt, if_neg (mt hiff.1 hlt), Option.map_none]

/-- The row list determines the tableau and its shape (p. 320). -/
@[enumerative_combinatorics "lem_7_11_p320_ssytRows_injective"]
theorem ssytRows_injective {μ₁ μ₂ : YoungDiagram} (T₁ : SemistandardYoungTableau μ₁)
    (T₂ : SemistandardYoungTableau μ₂) (h : ssytRows T₁ = ssytRows T₂) :
    (⟨μ₁, T₁⟩ : Σ μ : YoungDiagram, SemistandardYoungTableau μ) = ⟨μ₂, T₂⟩ := by
  have hμ : μ₁ = μ₂ :=
    eq_of_rowLens_eq (by rw [← map_length_ssytRows T₁, h, map_length_ssytRows])
  subst hμ
  have hT : T₁ = T₂ := SemistandardYoungTableau.ext fun i j => by
    rw [← getD_getD_ssytRows T₁, h, getD_getD_ssytRows]
  rw [hT]

end EnumerativeCombinatorics
