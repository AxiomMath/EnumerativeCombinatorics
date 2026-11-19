/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.ReadingOrder
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.YoungTableau.PartitionYoungDiagram

/-!
# The straight-shape Littlewood-Richardson tableau

For a partition `ν ⊢ n`, the semistandard tableau of shape `ν` whose row `i` is filled with `i`'s
is the only Littlewood-Richardson tableau of straight shape and type `ν`, and its standardization
is the row-reading tableau `P_ν` (Stanley, *Enumerative Combinatorics* Vol. 2, p. 434, proof of
Lemma A1.3.7).

The argument: down a column the entries strictly increase, so the entries of row `i` are at least
`i`. If the rows above row `i` hold their own index, the reverse reading word begins with these
entries, all smaller than `i`, followed by the last entry `a` of row `i`; were `a > i`, the letter
`a` would occur in this initial factor before any letter `a - 1`, against the lattice condition.
So every row holds its own index; the row lengths are then the multiplicities `ν_i`.

## Main results

* `isLRTableau_bot_iff`: a tableau of shape `ν` is a Littlewood-Richardson tableau of
  type `ν` if and only if row `i` holds only `i`'s.
* `eq_youngDiagramOf_of_isLRTableau_bot`: a straight-shape Littlewood-Richardson
  tableau of type `ν` has shape `ν`.
* `ofSkewSSYT_standardization_eq_rowFilling`: its standardization is `P_ν`.

## Implementation notes

Rows, columns and entries are `0`-indexed, so row `i` holds the entry `i` (the book's row `i + 1`
holds `i + 1`). The lattice condition of `latticeWords` counts the positions `k < j` of a word
`Fin n → ℕ`; `count_take_eq_card_filter` turns it into letter counts of the initial
factors `w.take j` of the list `w`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### Contents and letter counts -/

variable {lam mu : YoungDiagram}

/-- A tableau of type `ν ⊢ n` has `n` cells. -/
theorem card_cells_eq_of_content {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau lam mu) (hL : ∀ k, L.content k = partitionPart nu k) :
    #(lam.cells \ mu.cells) = n := by
  have hmaps : Set.MapsTo (fun c : ℕ × ℕ => L c.1 c.2) ↑(lam.cells \ mu.cells)
      ↑(range ((lam.cells \ mu.cells).sup (fun c : ℕ × ℕ => L c.1 c.2) + 1)) :=
    fun c hc => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := fun c : ℕ × ℕ => L c.1 c.2) hc))
  rw [card_eq_sum_card_fiberwise hmaps]
  change ∑ k ∈ range _, L.content k = n
  simp_rw [hL]
  refine sum_partitionPart nu fun i hi => ?_
  rw [← hL, SkewSemistandardYoungTableau.content, card_eq_zero, filter_eq_empty_iff]
  intro c hc h
  have := le_sup (f := fun c : ℕ × ℕ => L c.1 c.2) hc
  omega

/-- In a weakly increasing word with at least as many letters `i` as `i + 1`, every initial
factor has at least as many letters `i` as `i + 1`. -/
theorem count_take_succ_le_of_pairwise {w : List ℕ} (hw : w.Pairwise (· ≤ ·)) {i : ℕ}
    (hi : w.count (i + 1) ≤ w.count i) (j : ℕ) :
    (w.take j).count (i + 1) ≤ (w.take j).count i := by
  by_cases hmem : i + 1 ∈ w.take j
  · have hdrop : (w.drop j).count i = 0 := by
      rw [List.count_eq_zero]
      intro hd
      rw [← List.take_append_drop j w, List.pairwise_append] at hw
      have := hw.2.2 _ hmem _ hd
      omega
    calc (w.take j).count (i + 1) ≤ w.count (i + 1) :=
          (List.take_sublist j w).count_le _
      _ ≤ w.count i := hi
      _ = (w.take j).count i := by
        rw [← List.take_append_drop j w, List.count_append, hdrop, add_zero,
          List.take_append_drop]
  · simp [List.count_eq_zero.2 hmem]

/-! ### The reverse reading word of a straight-shape tableau -/

/-- A letter of row `i` is the entry of a cell of the filling in row `i`. -/
theorem mem_rowWord {F : SkewFilling} {i x : ℕ} (h : x ∈ rowWord F i) :
    ∃ j, (i, j) ∈ F.cells ∧ F.entry (i, j) = x := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  exact ⟨j, by simpa using (List.mem_filter.1 hj).2, rfl⟩

/-- In a straight-shape tableau, row `i` of the reverse reading word starts with the last entry
of row `i`, preceded by the entries of the rows above. -/
theorem exists_revReadingWord_eq_append (L : SkewSemistandardYoungTableau lam ⊥) {i : ℕ}
    (hi : 0 < lam.rowLen i) :
    ∃ A B : List ℕ, revReadingWord L = A ++ L i (lam.rowLen i - 1) :: B ∧
      ∀ x ∈ A, ∃ c ∈ lam.cells, c.1 < i ∧ x = L c.1 c.2 := by
  set F := SkewFilling.ofSkewSSYT L with hF
  have hcells : ∀ c, c ∈ F.cells ↔ c ∈ lam := fun c => by simp [hF, SkewFilling.ofSkewSSYT,
    SkewFilling.mk']
  have hentry : ∀ c ∈ lam, F.entry c = L c.1 c.2 := fun c hc => by
    simp [hF, SkewFilling.ofSkewSSYT, SkewFilling.mk', hc]
  have hlast : (i, lam.rowLen i - 1) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
  have hiR : i < F.cells.sup Prod.fst + 1 :=
    Nat.lt_succ_of_le (le_sup (f := Prod.fst) ((hcells _).2 hlast))
  have hrC : lam.rowLen i ≤ F.cells.sup Prod.snd + 1 := by
    have := le_sup (f := Prod.snd) ((hcells _).2 hlast)
    simp only at this
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hiR
  have hrow : rowWord F i = (List.range (lam.rowLen i)).map fun j => L i j := by
    rw [rowWord]
    have : ((List.range (F.cells.sup Prod.snd + 1)).filter fun j => decide ((i, j) ∈ F.cells)) =
        List.range (lam.rowLen i) := by
      have hfilt : (List.range (F.cells.sup Prod.snd + 1)).filter
          (fun j => decide (j < lam.rowLen i)) = List.range (lam.rowLen i) := by
        rw [filter_range_lt, min_eq_right hrC]
      rw [← hfilt]
      congr 1
      funext j
      simp only [decide_eq_decide]
      exact (hcells _).trans YoungDiagram.mem_iff_lt_rowLen
    rw [this]
    refine List.map_congr_left fun j hj => hentry _ ?_
    exact YoungDiagram.mem_iff_lt_rowLen.2 (List.mem_range.1 hj)
  have hsplit : List.range (i + k + 1) =
      List.range i ++ i :: (List.range k).map (fun x => i + 1 + x) := by
    rw [show i + k + 1 = i + 1 + k by omega, List.range_add, List.range_succ, List.append_assoc]
    rfl
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hi
  rw [zero_add] at hr
  refine ⟨(List.range i).flatMap (List.reverse ∘ rowWord F),
    ((List.range r).map fun j => L i j).reverse ++
      ((List.range k).map (fun x => i + 1 + x)).flatMap (List.reverse ∘ rowWord F), ?_, ?_⟩
  · rw [revReadingWord, ← hF, readingWord_eq_flatMap_rowWord, List.reverse_flatMap,
      List.reverse_reverse, hk, hsplit, List.flatMap_append, List.flatMap_cons,
      Function.comp_apply, hrow, hr, List.range_succ, List.map_append, List.reverse_append]
    simp
  · intro x hx
    obtain ⟨m, hm, hxm⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, rfl⟩ := mem_rowWord (List.mem_reverse.1 hxm)
    have hj' := (hcells _).1 hj
    exact ⟨(m, j), hj', List.mem_range.1 hm, hentry _ hj'⟩

/-- In a straight-shape tableau whose row `i` holds only `i`'s, the reverse reading word is weakly
increasing. -/
theorem pairwise_revReadingWord (L : SkewSemistandardYoungTableau lam ⊥)
    (h : ∀ c ∈ lam.cells, L c.1 c.2 = c.1) : (revReadingWord L).Pairwise (· ≤ ·) := by
  set F := SkewFilling.ofSkewSSYT L with hF
  have hrow : ∀ i, ∀ x ∈ rowWord F i, x = i := by
    intro i x hx
    obtain ⟨j, hj, rfl⟩ := mem_rowWord hx
    have hj' : (i, j) ∈ lam := by simpa [hF, SkewFilling.ofSkewSSYT, SkewFilling.mk'] using hj
    simpa [hF, SkewFilling.ofSkewSSYT, SkewFilling.mk', hj'] using h _ hj'
  rw [revReadingWord, ← hF, readingWord_eq_flatMap_rowWord, List.pairwise_reverse,
    List.pairwise_flatMap]
  refine ⟨fun i _ => List.pairwise_of_forall_mem_list fun x hx y hy => ?_, ?_⟩
  · rw [hrow i x hx, hrow i y hy]
  · rw [List.pairwise_reverse]
    refine List.pairwise_lt_range.imp fun {a b} hab x hx y hy => ?_
    rw [hrow b x hx, hrow a y hy]
    exact hab.le

/-- Down a column of a straight-shape tableau the entries strictly increase, so row `i` holds
entries at least `i`. -/
theorem fst_le_entry (L : SkewSemistandardYoungTableau lam ⊥) :
    ∀ {i j : ℕ}, (i, j) ∈ lam → i ≤ L i j
  | 0, _, _ => Nat.zero_le _
  | i + 1, j, h => by
    have h' : (i, j) ∈ lam := lam.up_left_mem (Nat.le_succ i) le_rfl h
    exact (fst_le_entry L h').trans_lt (L.col_strict' (Nat.lt_succ_self i) h (by simp))

/-- In a straight-shape Littlewood-Richardson tableau, row `i` holds only `i`'s. -/
theorem entry_eq_fst_of_isLRTableau {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau lam ⊥) (h : IsLRTableau nu L) :
    ∀ c ∈ lam.cells, L c.1 c.2 = c.1 := by
  have hlen : (revReadingWord L).length = n := by
    rw [length_revReadingWord, card_cells_eq_of_content nu L h.1]
  suffices ∀ i j, (i, j) ∈ lam → L i j = i from fun c hc => this c.1 c.2 hc
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro j hij
  have hj : j < lam.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 hij
  have hlast : (i, lam.rowLen i - 1) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
  have hle : L i j ≤ L i (lam.rowLen i - 1) := by
    rcases (show j ≤ lam.rowLen i - 1 by omega).lt_or_eq with hlt | heq
    · exact L.row_weak' hlt hlast (by simp)
    · rw [heq]
  have hge := fst_le_entry L hij
  suffices L i (lam.rowLen i - 1) ≤ i by omega
  by_contra! hlt
  obtain ⟨A, B, hw, hA⟩ := exists_revReadingWord_eq_append L (i := i) (by omega)
  set a := L i (lam.rowLen i - 1)
  have hAlt : ∀ x ∈ A, x < i := by
    intro x hx
    obtain ⟨c, hc, hci, rfl⟩ := hA x hx
    rw [ih c.1 hci c.2 hc]
    exact hci
  have hjn : A.length + 1 ≤ n := by
    rw [← hlen, hw]
    simp
  have := h.2.2 (A.length + 1) hjn (a - 1)
  rw [← count_take_eq_card_filter hlen, ← count_take_eq_card_filter hlen, hw,
    show A ++ a :: B = (A ++ [a]) ++ B by simp, List.take_left' (by simp),
    show a - 1 + 1 = a by omega] at this
  have h1 : (A ++ [a]).count a = 1 := by
    rw [List.count_append, List.count_eq_zero.2 fun hm => by have := hAlt a hm; omega]
    simp
  have h0 : (A ++ [a]).count (a - 1) = 0 := by
    refine List.count_eq_zero.2 fun hm => ?_
    rcases List.mem_append.1 hm with hm | hm
    · have := hAlt _ hm
      omega
    · rw [List.mem_singleton] at hm
      omega
  omega

/-! ### The straight-shape Littlewood-Richardson tableau -/

/-- In a straight-shape tableau whose row `i` holds only `i`'s, the number of `k`'s is the length
of row `k`. -/
theorem content_eq_rowLen_of_entry_eq_fst (L : SkewSemistandardYoungTableau lam ⊥)
    (h : ∀ c ∈ lam.cells, L c.1 c.2 = c.1) (k : ℕ) : L.content k = lam.rowLen k := by
  rw [YoungDiagram.rowLen_eq_card, SkewSemistandardYoungTableau.content, YoungDiagram.row]
  refine congrArg card ?_
  ext c
  simp only [YoungDiagram.cells_bot, sdiff_empty, mem_filter]
  exact ⟨fun hc => ⟨hc.1, (h c hc.1).symm.trans hc.2⟩, fun hc => ⟨hc.1, (h c hc.1).trans hc.2⟩⟩

/-- The straight-shape Littlewood-Richardson tableau of type `ν` (proof of Lemma A1.3.7, p. 434):
a semistandard tableau of shape `ν` is a Littlewood-Richardson tableau of type `ν` if and only if
row `i` is filled with `i`'s (the book's `i + 1`'s in its row `i + 1`). -/
@[enumerative_combinatorics "lem_7A1_3_p434_straight_lr"]
theorem isLRTableau_bot_iff {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau (youngDiagramOf nu) ⊥) :
    IsLRTableau nu L ↔ ∀ c ∈ (youngDiagramOf nu).cells, L c.1 c.2 = c.1 := by
  refine ⟨entry_eq_fst_of_isLRTableau nu L, fun h => ?_⟩
  have hcontent : ∀ k, L.content k = partitionPart nu k := fun k => by
    rw [partitionPart_eq_rowLen, content_eq_rowLen_of_entry_eq_fst L h]
  have hlen : (revReadingWord L).length = n := by
    rw [length_revReadingWord, card_cells_eq_of_content nu L hcontent]
  refine ⟨hcontent, fun i => ?_, fun j hj i => ?_⟩
  · rw [← count_eq_card_filter hlen, count_revReadingWord, hcontent]
  · rw [← count_take_eq_card_filter hlen, ← count_take_eq_card_filter hlen]
    refine count_take_succ_le_of_pairwise (pairwise_revReadingWord L h) ?_ j
    rw [count_revReadingWord, count_revReadingWord, hcontent, hcontent,
      partitionPart_eq_rowLen, partitionPart_eq_rowLen]
    exact (youngDiagramOf nu).rowLen_anti _ _ (Nat.le_succ i)

/-- A straight-shape Littlewood-Richardson tableau of type `ν` has shape `ν` (proof of
Lemma A1.3.7, p. 434: the tableau with `i`'s in row `i` is the only straight-shape
Littlewood-Richardson tableau of type `ν`). -/
@[enumerative_combinatorics "lem_7A1_3_p434_straight_lr"]
theorem eq_youngDiagramOf_of_isLRTableau_bot {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau lam ⊥) (h : IsLRTableau nu L) :
    lam = youngDiagramOf nu :=
  eq_of_rowLen_eq fun i => by
    rw [← partitionPart_eq_rowLen, ← h.1,
      content_eq_rowLen_of_entry_eq_fst L (entry_eq_fst_of_isLRTableau nu L h)]

/-- The standardization of the straight-shape Littlewood-Richardson tableau of type `ν` is `P_ν`
(proof of Lemma A1.3.7, p. 434: "st(L) = P_ν"). -/
@[enumerative_combinatorics "lem_7A1_3_p434_straight_lr"]
theorem ofSkewSSYT_standardization_eq_rowFilling {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau (youngDiagramOf nu) ⊥) (h : IsLRTableau nu L) :
    SkewFilling.ofSkewSSYT L.standardization = rowFilling (youngDiagramOf nu) := by
  have hrow := entry_eq_fst_of_isLRTableau nu L h
  ext c
  · simp [SkewFilling.ofSkewSSYT, rowFilling, SkewFilling.ofSSYT, SkewFilling.mk']
  · simp only [SkewFilling.ofSkewSSYT, rowFilling, SkewFilling.ofSSYT, SkewFilling.mk',
      YoungDiagram.cells_bot, sdiff_empty]
    split_ifs with hc
    · change (if (c.1, c.2) ∈ (youngDiagramOf nu).cells \ (⊥ : YoungDiagram).cells then _ else _) =
        (if (c.1, c.2) ∈ youngDiagramOf nu then _ else _)
      rw [if_pos (by simpa using hc), if_pos (by simpa using hc), lexRank]
      simp only [YoungDiagram.cells_bot, sdiff_empty]
      refine congrArg card (filter_congr fun d hd => ?_)
      rw [SkewSemistandardYoungTableau.stdKey, SkewSemistandardYoungTableau.stdKey,
        hrow d hd, hrow _ hc]
    · rfl

end

end EnumerativeCombinatorics
