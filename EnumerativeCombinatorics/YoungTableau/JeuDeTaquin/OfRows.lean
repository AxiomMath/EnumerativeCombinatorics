/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.RowColumnInsertion

/-!
# Row lists as fillings

Chapter 7's tableaux are row lists (top row first); `SkewFilling.ofRows` reads them as fillings.
This file compares the two points of view (Stanley, *Enumerative Combinatorics* Vol. 2,
Appendix 1 to Chapter 7, pp. 421-422, 428): the reading word of `ofRows T` is Chapter 7's reading
word of `T`, and a filling is a tableau of straight shape exactly when it is `ofRows T` for a
tableau `T` with distinct entries in Chapter 7's sense (`IsDistinctTableau`). Consequently two
straight-shape tableaux with Knuth equivalent reading words are equal (Chapter 7's
`eq_of_knuthEquiv_readingWord`), and the insertion tableau of a word with distinct letters, read
as a filling, is a straight-shape tableau.

## Main results

* `readingWord_ofRows`: the reading word of `ofRows T` is `readingWord T`.
* `isDistinctTableau_iff`: `T` is a tableau with distinct entries if and only if its rows are
  nonempty and `ofRows T` is a tableau of straight shape.
* `exists_ofRows_iff`: a filling is a tableau of straight shape if and only if it is
  `ofRows T` for a tableau `T` with distinct entries.
* `SkewFilling.eq_of_isStraight_of_knuthEquiv`: straight-shape tableaux with Knuth equivalent
  reading words are equal.
* `isTableau_ofRows_insertWord`: the insertion tableau of a word with distinct letters, read
  as a filling.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset SkewFilling

/-! ### The cells and entries of `ofRows T` -/

/-- The entry of `ofRows T` at `c` is the `c.2`-th entry of row `c.1` (`0` off the cells). -/
@[simp]
theorem entry_ofRows (T : List (List ℕ)) (c : ℕ × ℕ) :
    (ofRows T).entry c = (T.getD c.1 []).getD c.2 0 := by
  simp only [ofRows, mk', mem_biUnion, mem_range, mem_image]
  split_ifs with h
  · rfl
  · exact (List.getD_eq_default _ _ (not_lt.mp fun hc =>
      h ⟨c.1, lt_length_of_lt_length_getD hc, c.2, hc, rfl⟩)).symm

/-- The cells of `ofRows T`: `(i, j)` is a cell when row `i` has more than `j` entries. -/
@[simp]
theorem mem_cells_ofRows {T : List (List ℕ)} {c : ℕ × ℕ} :
    c ∈ (ofRows T).cells ↔ c.2 < (T.getD c.1 []).length := by
  simp only [ofRows, mk', mem_biUnion, mem_range, mem_image]
  refine ⟨?_, fun hc => ⟨c.1, lt_length_of_lt_length_getD hc, c.2, hc, rfl⟩⟩
  rintro ⟨i, -, j, hj, rfl⟩
  exact hj

/-- The cells of a row list, row by row, each row from left to right. -/
def cellListOfRows (T : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range T.length).flatMap fun i => (List.range (T.getD i []).length).map fun j => (i, j)

/-- The members of `cellListOfRows T` are exactly the cells of `ofRows T`. -/
theorem mem_cellListOfRows {T : List (List ℕ)} {c : ℕ × ℕ} :
    c ∈ cellListOfRows T ↔ c ∈ (ofRows T).cells := by
  rw [mem_cells_ofRows]
  simp only [cellListOfRows, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨?_, fun hc => ⟨c.1, lt_length_of_lt_length_getD hc, c.2, hc, rfl⟩⟩
  rintro ⟨i, -, j, hj, rfl⟩
  exact hj

/-- The list `cellListOfRows T` has no repeated cells. -/
theorem nodup_cellListOfRows (T : List (List ℕ)) : (cellListOfRows T).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_range).map fun j j' h => by
    simpa using h, ?_⟩
  refine (List.pairwise_lt_range).imp fun {i i'} hii' => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
  rintro _ ⟨j, -, rfl⟩ ⟨j', -, h⟩
  simp only [Prod.mk.injEq] at h
  omega

/-- The entries of a row list, row by row, are the entries of `ofRows T` along
`cellListOfRows T`. -/
theorem flatten_eq_map_cellListOfRows (T : List (List ℕ)) :
    T.flatten = (cellListOfRows T).map (ofRows T).entry := by
  have hrow : ∀ r : List ℕ, (List.range r.length).map (fun j => r.getD j 0) = r := fun r =>
    List.ext_getElem (by simp) fun j h₁ h₂ => by simp [List.getElem?_eq_getElem h₂]
  have hT : (List.range T.length).map (fun i => T.getD i []) = T :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by simp [List.getElem?_eq_getElem h₂]
  conv_lhs => rw [← hT]
  rw [← List.flatMap_def]
  simp only [cellListOfRows, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun i _ => ?_
  conv_lhs => rw [← hrow (T.getD i [])]
  simp [Function.comp_def]

/-- The set of entries of `ofRows T` is the set of entries of the rows of `T`. -/
theorem image_entry_ofRows (T : List (List ℕ)) :
    (ofRows T).cells.image (ofRows T).entry = T.flatten.toFinset := by
  ext x
  simp only [mem_image, flatten_eq_map_cellListOfRows, List.mem_toFinset, List.mem_map,
    mem_cellListOfRows]

/-- The entries of `ofRows T` are distinct on its cells if and only if the concatenated rows of `T`
have no repeated entry. -/
theorem injOn_entry_ofRows_iff_nodup (T : List (List ℕ)) :
    Set.InjOn (ofRows T).entry (ofRows T).cells ↔ T.flatten.Nodup := by
  rw [flatten_eq_map_cellListOfRows]
  constructor
  · intro h
    exact (nodup_cellListOfRows T).map_on fun x hx y hy =>
      h (mem_cellListOfRows.mp hx) (mem_cellListOfRows.mp hy)
  · intro h x hx y hy hxy
    exact List.inj_on_of_nodup_map h (mem_cellListOfRows.mpr hx) (mem_cellListOfRows.mpr hy) hxy

/-! ### Reading words -/

/-- Reading the lists `f (K + 1 - 1), …, f 0` is reading `f K`, then `f (K - 1), …, f 0`. -/
theorem flatMap_reverse_range_succ (f : ℕ → List ℕ) (K : ℕ) :
    (List.range (K + 1)).reverse.flatMap f = f K ++ (List.range K).reverse.flatMap f := by
  simp [List.range_succ]

/-- The lists `f i` with `a ≤ i < b` being empty, reading `f (b - 1), …, f 0` is reading
`f (a - 1), …, f 0`. -/
theorem flatMap_reverse_range_eq_of_le (f : ℕ → List ℕ) {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ i, a ≤ i → i < b → f i = []) :
    (List.range b).reverse.flatMap f = (List.range a).reverse.flatMap f := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [flatMap_reverse_range_succ, hf b hab (Nat.lt_succ_self b), List.nil_append]
    exact ih fun i hi hib => hf i hi (Nat.lt_succ_of_lt hib)

private theorem flatMap_range_length (T : List (List ℕ)) :
    (List.range T.length).reverse.flatMap (fun i => T.getD i []) = T.reverse.flatten := by
  induction T using List.reverseRecOn with
  | nil => rfl
  | append_singleton T r ih =>
    rw [List.length_append, List.length_singleton, flatMap_reverse_range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.flatten_cons, ← ih]
    congr 1
    · simp
    · refine List.flatMap_congr fun i hi => ?_
      rw [List.mem_reverse, List.mem_range] at hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The reading word of a row list `T` read as a filling (p. 422) is Chapter 7's reading word of
`T`: the rows from the bottom row to the top row, each from left to right. -/
@[enumerative_combinatorics "lem_7A1_2_p422_readingWord_ofRows"]
theorem readingWord_ofRows (T : List (List ℕ)) :
    (SkewFilling.ofRows T).readingWord = readingWord T := by
  set F := ofRows T
  have hrow : ∀ i, ((List.range (F.cells.sup Prod.snd + 1)).filter
      fun j => decide ((i, j) ∈ F.cells)).map (fun j => F.entry (i, j)) = T.getD i [] := by
    intro i
    have hlen : (T.getD i []).length ≤ F.cells.sup Prod.snd + 1 := by
      rcases Nat.eq_zero_or_pos (T.getD i []).length with h | h
      · omega
      · have hc : (i, (T.getD i []).length - 1) ∈ F.cells := by
          rw [mem_cells_ofRows]
          dsimp only
          omega
        have := Finset.le_sup (f := Prod.snd) hc
        simp only at this
        omega
    have hfilter : (List.range (F.cells.sup Prod.snd + 1)).filter
        (fun j => decide ((i, j) ∈ F.cells)) = List.range (T.getD i []).length := by
      simp only [F, mem_cells_ofRows]
      have h := List.Ico.filter_lt 0 (F.cells.sup Prod.snd + 1) (T.getD i []).length
      rwa [List.Ico.zero_bot, List.Ico.zero_bot, Nat.min_eq_right hlen] at h
    rw [hfilter]
    exact List.ext_getElem (by simp) fun j _ h₂ => by
      simp only [List.getElem_map, List.getElem_range, F, entry_ofRows]
      exact List.getD_eq_getElem _ _ h₂
  rw [SkewFilling.readingWord]
  simp only [hrow]
  rw [EnumerativeCombinatorics.readingWord, ← flatMap_range_length]
  rcases le_total (F.cells.sup Prod.fst + 1) T.length with h | h
  · refine (flatMap_reverse_range_eq_of_le _ h fun i hi _ => ?_).symm
    by_contra hne
    have hc : (i, 0) ∈ F.cells := mem_cells_ofRows.mpr (List.length_pos_iff.mpr hne)
    have := Finset.le_sup (f := Prod.fst) hc
    simp only at this
    omega
  · exact flatMap_reverse_range_eq_of_le _ h fun i hi _ => List.getD_eq_default _ _ hi

/-! ### Straight-shape tableaux are row lists -/

/-- If `ofRows T` has a straight shape, the rows of `T` weakly decrease in length. -/
theorem length_getD_le_of_isStraight {T : List (List ℕ)} (hs : (ofRows T).IsStraight) {i i' : ℕ}
    (hii' : i ≤ i') : (T.getD i' []).length ≤ (T.getD i []).length := by
  by_contra! hlt
  have hc : (i', (T.getD i []).length) ∈ (ofRows T).cells := mem_cells_ofRows.mpr hlt
  have := Finset.mem_coe.mp
    (hs (Prod.mk_le_mk.mpr ⟨hii', le_rfl⟩ : (i, (T.getD i []).length) ≤ _)
      (Finset.mem_coe.mpr hc))
  exact lt_irrefl _ (mem_cells_ofRows.mp this)

/-- If the rows of `T` weakly decrease in length, `ofRows T` has a straight shape. -/
theorem isStraight_ofRows {T : List (List ℕ)} (hT : (T.map List.length).Pairwise (· ≥ ·)) :
    (ofRows T).IsStraight := by
  intro a b hba ha
  rw [Finset.mem_coe, mem_cells_ofRows] at ha ⊢
  have hi := lt_length_of_lt_length_getD ha
  have hle : (T.getD a.1 []).length ≤ (T.getD b.1 []).length := by
    rcases (Prod.le_def.mp hba).1.eq_or_lt with h | h
    · rw [h]
    · have := List.pairwise_iff_getElem.mp hT b.1 a.1 (by simp; omega) (by simpa using hi) h
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (show b.1 < T.length by omega)]
      simpa using this
  exact lt_of_le_of_lt (Prod.le_def.mp hba).2 (lt_of_lt_of_le ha hle)

/-- A tableau with distinct entries, read as a filling, is a tableau. -/
theorem isTableau_ofRows {T : List (List ℕ)} (hT : IsDistinctTableau T) :
    (ofRows T).IsTableau where
  isSkewShape := ⟨⟨(ofRows T).cells, isStraight_ofRows hT.2.2.1⟩, ⊥, bot_le, by simp⟩
  row_lt i j j' hj hj' hjj' := by
    rw [mem_cells_ofRows] at hj hj'
    have hi := lt_length_of_lt_length_getD hj
    simp only [entry_ofRows]
    rw [List.getD_eq_getElem _ _ hi] at hj hj' ⊢
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
    exact List.pairwise_iff_getElem.mp (hT.2.1 _ (List.getElem_mem hi)).2 j j' hj hj' hjj'
  col_lt i i' j hj hj' hii' := by
    rw [mem_cells_ofRows] at hj hj'
    simp only [entry_ofRows]
    dsimp only at hj hj' ⊢
    have hii'' := Nat.succ_le_of_lt hii'
    clear hii'
    induction i', hii'' using Nat.le_induction with
    | base => exact hT.2.2.2 i j hj'
    | succ i' hle ih =>
      have hj'' : j < (T.getD i' []).length :=
        lt_of_lt_of_le hj' (length_getD_le_of_isStraight (isStraight_ofRows hT.2.2.1)
          (Nat.le_succ i'))
      exact (ih hj'').trans (hT.2.2.2 i' j hj')
  injOn := (injOn_entry_ofRows_iff_nodup T).mpr hT.1

/-- If the rows of `T` are nonempty and `ofRows T` is a tableau of straight shape, then `T` is a
tableau with distinct entries. -/
theorem isDistinctTableau_of_isTableau_ofRows {T : List (List ℕ)} (hne : ∀ r ∈ T, r ≠ [])
    (hT : (ofRows T).IsTableau) (hs : (ofRows T).IsStraight) : IsDistinctTableau T := by
  refine ⟨(injOn_entry_ofRows_iff_nodup T).mp hT.injOn, fun r hr => ?_, ?_, fun i j hj => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    refine ⟨hne _ hr, List.pairwise_iff_getElem.mpr fun j j' hj hj' hjj' => ?_⟩
    have hc : ∀ {k}, k < T[i].length → (i, k) ∈ (ofRows T).cells := fun hk =>
      mem_cells_ofRows.mpr (by rwa [List.getD_eq_getElem _ _ hi])
    have := hT.row_lt i j j' (hc hj) (hc hj') hjj'
    simp only [entry_ofRows] at this
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ hj'] at this
  · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
    rw [List.length_map] at ha hb
    have := length_getD_le_of_isStraight hs hab.le
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at this
    simpa using this
  · have hc' : (i + 1, j) ∈ (ofRows T).cells := mem_cells_ofRows.mpr hj
    have hc : (i, j) ∈ (ofRows T).cells := Finset.mem_coe.mp
      (hs (Prod.mk_le_mk.mpr ⟨Nat.le_succ i, le_rfl⟩ : (i, j) ≤ (i + 1, j))
        (Finset.mem_coe.mpr hc'))
    simpa only [entry_ofRows] using hT.col_lt i (i + 1) j hc hc' (Nat.lt_succ_self i)

/-- A row list is a tableau with distinct entries if and only if its rows are nonempty and, read
as a filling, it is a tableau of straight shape. -/
theorem isDistinctTableau_iff {T : List (List ℕ)} :
    IsDistinctTableau T ↔
      (∀ r ∈ T, r ≠ []) ∧ (ofRows T).IsTableau ∧ (ofRows T).IsStraight :=
  ⟨fun hT => ⟨fun r hr => (hT.2.1 r hr).1, isTableau_ofRows hT, isStraight_ofRows hT.2.2.1⟩,
    fun h => isDistinctTableau_of_isTableau_ofRows h.1 h.2.1 h.2.2⟩

/-- The rows of a filling: row `i` lists the entries of the cells `(i, 0), (i, 1), …` of row `i`,
for the rows `i` with a cell in column `0`. For a filling of straight shape, `ofRows` recovers the
filling (`ofRows_rowsOf`). -/
def rowsOf (F : SkewFilling) : List (List ℕ) :=
  (List.range (F.cells.filter fun c => c.2 = 0).card).map fun i =>
    (List.range (F.cells.filter fun c => c.1 = i).card).map fun j => F.entry (i, j)

/-- A filling of straight shape is `ofRows` of its rows, which are nonempty. -/
theorem ofRows_rowsOf {F : SkewFilling} (hF : F.IsStraight) :
    ofRows (rowsOf F) = F ∧ ∀ r ∈ rowsOf F, r ≠ [] := by
  let μ : YoungDiagram := ⟨F.cells, hF⟩
  have hrow : ∀ i, (F.cells.filter fun c => c.1 = i).card = μ.rowLen i := fun i =>
    μ.rowLen_eq_card.symm
  have hcol : (F.cells.filter fun c => c.2 = 0).card = μ.colLen 0 := μ.colLen_eq_card.symm
  have hmem : ∀ c : ℕ × ℕ, c ∈ F.cells ↔ c.2 < μ.rowLen c.1 := fun c =>
    YoungDiagram.mem_iff_lt_rowLen (μ := μ) (i := c.1) (j := c.2)
  have hcolmem : ∀ i, i < μ.colLen 0 ↔ 0 < μ.rowLen i := fun i =>
    YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen
  have hget : ∀ i, (rowsOf F).getD i [] =
      if i < μ.colLen 0 then (List.range (μ.rowLen i)).map fun j => F.entry (i, j) else [] := by
    intro i
    simp only [rowsOf, hrow, hcol]
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ (by simpa using h)]
      simp
    · exact List.getD_eq_default _ _ (by simpa using h)
  refine ⟨SkewFilling.ext (Finset.ext fun c => ?_) (funext fun c => ?_), fun r hr => ?_⟩
  · rw [mem_cells_ofRows, hget, hmem]
    split_ifs with h
    · simp
    · simp only [List.length_nil, Nat.not_lt_zero, false_iff, not_lt]
      exact Nat.le_of_not_lt fun h' => h ((hcolmem _).mpr (by omega))
  · rw [entry_ofRows, hget]
    by_cases hc : c.2 < μ.rowLen c.1
    · rw [if_pos ((hcolmem _).mpr (by omega)), List.getD_eq_getElem _ _ (by simpa using hc)]
      simp
    · rw [F.entry_eq_zero _ (by rwa [hmem])]
      split_ifs
      · exact List.getD_eq_default _ _ (by simpa using hc)
      · rfl
  · simp only [rowsOf, hrow, hcol, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    simpa [List.map_eq_nil_iff, List.range_eq_nil] using ((hcolmem i).mp hi).ne'

/-- **Straight-shape tableaux are row lists**: a filling is a tableau of straight shape if and only
if it is `ofRows T` for a tableau `T` with distinct entries in the sense of Chapter 7. -/
theorem exists_ofRows_iff {F : SkewFilling} :
    F.IsTableau ∧ F.IsStraight ↔ ∃ T, IsDistinctTableau T ∧ ofRows T = F := by
  constructor
  · rintro ⟨hF, hs⟩
    obtain ⟨heq, hne⟩ := ofRows_rowsOf hs
    exact ⟨rowsOf F,
      isDistinctTableau_of_isTableau_ofRows hne (by rwa [heq]) (by rwa [heq]), heq⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨isTableau_ofRows hT, isStraight_ofRows hT.2.2.1⟩

/-! ### Consequences -/

/-- Two tableaux of straight shape with distinct entries whose reading words are Knuth equivalent
are equal (p. 421, the uniqueness half of Theorem A1.2.4): each is the insertion tableau of its
reading word. -/
@[enumerative_combinatorics "lem_7A1_2_p421_straight_eq_of_knuthEquiv"]
theorem SkewFilling.eq_of_isStraight_of_knuthEquiv {U V : SkewFilling} (hU : U.IsTableau)
    (hU' : U.IsStraight) (hV : V.IsTableau) (hV' : V.IsStraight)
    (h : KnuthEquiv U.readingWord V.readingWord) : U = V := by
  obtain ⟨T, hT, rfl⟩ := exists_ofRows_iff.mp ⟨hU, hU'⟩
  obtain ⟨T', hT', rfl⟩ := exists_ofRows_iff.mp ⟨hV, hV'⟩
  rw [readingWord_ofRows, readingWord_ofRows] at h
  rw [eq_of_knuthEquiv_readingWord hT hT' h]

/-- The insertion tableau of a word with distinct letters (p. 428): if the letters of `v` are
pairwise distinct, then `∅ ← v` is a tableau with distinct entries whose entries are the letters
of `v`, and, read as a filling, it is a tableau of straight shape whose set of entries is the set
of letters of `v`. -/
@[enumerative_combinatorics "lem_7A1_2_p428_ofRows_insertWord"]
theorem isTableau_ofRows_insertWord {v : List ℕ} (hv : v.Nodup) :
    IsDistinctTableau (insertWord v) ∧ (insertWord v).flatten.Perm v ∧
      (SkewFilling.ofRows (insertWord v)).IsTableau ∧
      (SkewFilling.ofRows (insertWord v)).IsStraight ∧
      (SkewFilling.ofRows (insertWord v)).cells.image (SkewFilling.ofRows (insertWord v)).entry =
        v.toFinset := by
  have hT := isDistinctTableau_insertWord hv
  have hp := perm_flatten_insertWord hv
  refine ⟨hT, hp, isTableau_ofRows hT, isStraight_ofRows hT.2.2.1, ?_⟩
  rw [image_entry_ofRows]
  exact List.toFinset_eq_of_perm _ _ hp

end

end EnumerativeCombinatorics
