/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Rectify
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows
public import EnumerativeCombinatorics.YoungTableau.RowColumnInsertion

/-!
# The permutation `w^♯` and the insertion tableaux of the small and the large letters

Results of Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics*
Vol. 2 (Cambridge, 1999), "Jeu de Taquin" (by S. Fomin), pp. 427-428: the letters of
`w^♯ = w_0 w w_0`, the identity `(w⁻¹)^♯ = (w^♯)⁻¹`, and, for `w →RSK (P, Q)`, the insertion
tableaux of the subwords of the letters `< a` and `≥ a` of `w`: the first is the part of `P`
holding the entries `< a`, the second is the rectification of the part of `P` holding the
entries `≥ a`.

## Main results

* `permSharp_apply`, `oneLineWord_permSharp`: the letters of `w^♯` (p. 427).
* `permSharp_inv`: `(w⁻¹)^♯ = (w^♯)⁻¹` (p. 428).
* `ofRows_insertWord_filter_lt`: the insertion tableau of the letters `< a` (p. 428).
* `ofRows_insertWord_filter_eq_rectify`: the insertion tableau of the letters `≥ a`
  (p. 428).

## Implementation notes

The reading word of a filling is defined by reading the rows and columns up to the largest row
and column index of a cell; `readingWord_eq_readCells` shows that any larger bounds give the
same word, which is how the reading word of the part of a filling holding a range of entries is
computed (`readingWord_restrictEntries`). Deleting the letters `< m` from Knuth equivalent
words gives Knuth equivalent words (`KnuthEquiv.filter_ge`), the counterpart of Chapter 7's
`KnuthEquiv.filter_lt`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### The letters of `w^♯` -/

/-- The letters of `w^♯` (p. 427): `w^♯ = (n + 1 - w_n) ⋯ (n + 1 - w_1)`, that is, in `0`-indexed
positions and values, `w^♯ k = n - 1 - w (n - 1 - k)`, the reversal `Fin.rev` on both sides. -/
@[enumerative_combinatorics "lem_7A1_2_p427_sharp_apply"]
theorem permSharp_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (k : Fin n) :
    permSharp w k = Fin.rev (w (Fin.rev k)) := by
  simp [permSharp]

/-- The one-line word of `w^♯` (p. 427): `w^♯ = (n + 1 - w_n) ⋯ (n + 1 - w_2) (n + 1 - w_1)`,
that is, the one-line word of `w` with each letter `x` replaced by `n - 1 - x` (`0`-indexed
values), read backwards. -/
@[enumerative_combinatorics "lem_7A1_2_p427_sharp_apply"]
theorem oneLineWord_permSharp {n : ℕ} (w : Equiv.Perm (Fin n)) :
    oneLineWord (permSharp w) = ((oneLineWord w).map fun x => n - 1 - x).reverse := by
  apply List.ext_getElem
  · simp [oneLineWord]
  · intro i h1 h2
    simp only [oneLineWord, List.length_ofFn] at h1
    have hr : Fin.rev (⟨i, h1⟩ : Fin n) = ⟨n - 1 - i, by omega⟩ := Fin.ext (by grind)
    simp only [oneLineWord, permSharp, Equiv.Perm.coe_mul, Function.comp_apply,
      Fin.revPerm_apply, List.getElem_ofFn, List.getElem_reverse, List.getElem_map,
      List.length_map, List.length_ofFn, Fin.val_rev, hr]
    omega

/-- `(w⁻¹)^♯ = (w^♯)⁻¹` (p. 428). -/
@[enumerative_combinatorics "lem_7A1_2_p428_sharp_inv"]
theorem permSharp_inv {n : ℕ} (w : Equiv.Perm (Fin n)) : permSharp w⁻¹ = (permSharp w)⁻¹ := by
  ext k
  simp [permSharp, Equiv.Perm.inv_def]

/-! ### Knuth equivalence and the large letters -/

/-- Deleting the letters `< m` from both words of an elementary Knuth move gives Knuth
equivalent words. -/
theorem KnuthMove.filter_ge {u v : List ℕ} (h : KnuthMove u v) (m : ℕ) :
    KnuthEquiv (u.filter (m ≤ ·)) (v.filter (m ≤ ·)) := by
  obtain ⟨x, y, a, b, c, hab, hbc, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
  · by_cases ha : m ≤ a
    · refine Relation.EqvGen.rel _ _ ⟨x.filter (m ≤ ·), y.filter (m ≤ ·), a, b, c, hab, hbc,
        Or.inl ⟨?_, ?_⟩⟩ <;>
      simp [List.filter_append, ha, show m ≤ b by omega, show m ≤ c by omega]
    · rw [show (x ++ [b, c, a] ++ y).filter (m ≤ ·) = (x ++ [b, a, c] ++ y).filter (m ≤ ·) by
        simp [List.filter_append, List.filter_cons, ha]]
      exact Relation.EqvGen.refl _
  · by_cases ha : m ≤ a
    · refine Relation.EqvGen.rel _ _ ⟨x.filter (m ≤ ·), y.filter (m ≤ ·), a, b, c, hab, hbc,
        Or.inr ⟨?_, ?_⟩⟩ <;>
      simp [List.filter_append, ha, show m ≤ b by omega, show m ≤ c by omega]
    · rw [show (x ++ [a, c, b] ++ y).filter (m ≤ ·) = (x ++ [c, a, b] ++ y).filter (m ≤ ·) by
        simp [List.filter_append, List.filter_cons, ha]]
      exact Relation.EqvGen.refl _

/-- Deleting the letters `< m` from Knuth equivalent words gives Knuth equivalent words. -/
theorem KnuthEquiv.filter_ge {u v : List ℕ} (h : KnuthEquiv u v) (m : ℕ) :
    KnuthEquiv (u.filter (m ≤ ·)) (v.filter (m ≤ ·)) := by
  induction h with
  | rel _ _ h => exact KnuthMove.filter_ge h m
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ### Reading words of fillings with explicit bounds -/

/-- The word read from the rows `R - 1, …, 0` of a filling (bottom to top), each row read from
left to right over the columns `0, …, C - 1`. -/
def readCells (F : SkewFilling) (R C : ℕ) : List ℕ :=
  (List.range R).reverse.flatMap fun i =>
    ((List.range C).filter fun j => decide ((i, j) ∈ F.cells)).map fun j => F.entry (i, j)

/-- If every cell of `F` lies in a row `< R`, reading the rows `R, …, 0` gives the same word as
reading the rows `R - 1, …, 0`. -/
theorem readCells_succ_left {F : SkewFilling} {R : ℕ} (C : ℕ) (hR : ∀ c ∈ F.cells, c.1 < R) :
    readCells F (R + 1) C = readCells F R C := by
  have hrow : (List.range C).filter (fun j => decide ((R, j) ∈ F.cells)) = [] :=
    List.filter_eq_nil_iff.2 fun j _ hj => lt_irrefl _ (hR _ (by simpa using hj))
  simp [readCells, List.range_succ, hrow]

/-- If every cell of `F` lies in a column `< C`, reading the columns `0, …, C` gives the same word
as reading the columns `0, …, C - 1`. -/
theorem readCells_succ_right {F : SkewFilling} (R : ℕ) {C : ℕ} (hC : ∀ c ∈ F.cells, c.2 < C) :
    readCells F R (C + 1) = readCells F R C := by
  unfold readCells
  refine List.flatMap_congr fun i _ => ?_
  have : (i, C) ∉ F.cells := fun h => lt_irrefl _ (hC _ h)
  simp [List.range_succ, List.filter_append, this]

/-- If every cell of `F` lies in a row `< R`, then `readCells F R' C = readCells F R C` for every
`R' ≥ R`. -/
theorem readCells_le_left {F : SkewFilling} {R R' : ℕ} (C : ℕ) (hR : ∀ c ∈ F.cells, c.1 < R)
    (h : R ≤ R') : readCells F R' C = readCells F R C := by
  induction R', h using Nat.le_induction with
  | base => rfl
  | succ R' hle ih =>
    rw [readCells_succ_left C fun c hc => lt_of_lt_of_le (hR c hc) hle, ih]

/-- If every cell of `F` lies in a column `< C`, then `readCells F R C' = readCells F R C` for
every `C' ≥ C`. -/
theorem readCells_le_right {F : SkewFilling} (R : ℕ) {C C' : ℕ} (hC : ∀ c ∈ F.cells, c.2 < C)
    (h : C ≤ C') : readCells F R C' = readCells F R C := by
  induction C', h using Nat.le_induction with
  | base => rfl
  | succ C' hle ih =>
    rw [readCells_succ_right R fun c hc => lt_of_lt_of_le (hC c hc) hle, ih]

/-- The reading word of a filling may be read with any bounds on the row and column indices of its
cells. -/
theorem readingWord_eq_readCells {F : SkewFilling} {R C : ℕ} (hR : ∀ c ∈ F.cells, c.1 < R)
    (hC : ∀ c ∈ F.cells, c.2 < C) : F.readingWord = readCells F R C := by
  have hR0 : ∀ c ∈ F.cells, c.1 < F.cells.sup Prod.fst + 1 :=
    fun c hc => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hc)
  have hC0 : ∀ c ∈ F.cells, c.2 < F.cells.sup Prod.snd + 1 :=
    fun c hc => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hc)
  change readCells F _ _ = _
  rw [← readCells_le_left _ hR0 (le_max_left _ R), readCells_le_left _ hR (le_max_right _ R),
    ← readCells_le_right _ hC0 (le_max_left _ C), readCells_le_right _ hC (le_max_right _ C)]

/-- The reading word of the part of a filling holding the entries `a ≤ x < b` is its reading word
with the other letters deleted. -/
theorem readingWord_restrictEntries (F : SkewFilling) (a b : ℕ) :
    (F.restrictEntries a b).readingWord =
      F.readingWord.filter fun x => decide (a ≤ x ∧ x < b) := by
  have hR : ∀ c ∈ F.cells, c.1 < F.cells.sup Prod.fst + 1 :=
    fun c hc => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hc)
  have hC : ∀ c ∈ F.cells, c.2 < F.cells.sup Prod.snd + 1 :=
    fun c hc => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hc)
  have hsub : (F.restrictEntries a b).cells ⊆ F.cells := Finset.filter_subset _ _
  rw [readingWord_eq_readCells (fun c hc => hR c (hsub hc)) (fun c hc => hC c (hsub hc)),
    readingWord_eq_readCells hR hC]
  unfold readCells
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.filter_map, List.filter_filter]
  have hmem : ∀ j, (i, j) ∈ (F.restrictEntries a b).cells ↔
      (i, j) ∈ F.cells ∧ a ≤ F.entry (i, j) ∧ F.entry (i, j) < b := fun j => by
    simp [SkewFilling.restrictEntries, SkewFilling.mk']
  refine (List.map_congr_left fun j hj => ?_).trans (congrArg _ (List.filter_congr fun j _ => ?_))
  · exact if_pos (of_decide_eq_true (List.mem_filter.1 hj).2)
  · simp [hmem, Bool.and_comm]

/-! ### Row lists as fillings -/

/-- In a strictly increasing list, an index whose entry is `< a` is an index of the sublist of the
entries `< a`. -/
theorem lt_length_filter_lt {l : List ℕ} (hl : l.Pairwise (· < ·)) {j a : ℕ}
    (hj : j < l.length) (hja : l.getD j 0 < a) : j < (l.filter (· < a)).length := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x l ih =>
    rcases j with _ | j
    · simp_all
    · simp only [List.getD_cons_succ, List.length_cons] at hja hj
      have hxl : x < l.getD j 0 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.rel_of_pairwise_cons hl (List.getElem_mem _)
      simpa [show x < a by omega] using ih hl.of_cons (by omega) hja

/-- For a tableau `T` with distinct entries, `restrictRows a T` read as a filling is the part of
`T` holding the entries `< a`. -/
theorem ofRows_restrictRows {T : List (List ℕ)} (hT : IsDistinctTableau T) (a : ℕ) :
    SkewFilling.ofRows (restrictRows a T) = (SkewFilling.ofRows T).restrictEntries 0 a := by
  have hcells : ∀ c : ℕ × ℕ, c ∈ (SkewFilling.ofRows (restrictRows a T)).cells ↔
      c ∈ ((SkewFilling.ofRows T).restrictEntries 0 a).cells := by
    rintro ⟨i, j⟩
    rw [mem_cells_ofRows, getD_restrictRows hT]
    change _ ↔ (i, j) ∈ (SkewFilling.ofRows T).cells.filter _
    rw [Finset.mem_filter, mem_cells_ofRows, entry_ofRows]
    dsimp only
    constructor
    · intro h
      rw [filter_lt_eq_takeWhile (hT.pairwise_getD i)] at h
      obtain ⟨h1, h2, -⟩ := getD_takeWhile_of_lt h
      exact ⟨h1, Nat.zero_le _, by simpa using h2⟩
    · rintro ⟨h1, -, h2⟩
      exact lt_length_filter_lt (hT.pairwise_getD i) h1 h2
  ext c
  · exact hcells c
  · change _ = if c ∈ ((SkewFilling.ofRows T).restrictEntries 0 a).cells then
      (SkewFilling.ofRows T).entry c else 0
    simp only [entry_ofRows]
    by_cases hc : c ∈ (SkewFilling.ofRows (restrictRows a T)).cells
    · rw [if_pos ((hcells c).1 hc)]
      have h := mem_cells_ofRows.1 hc
      rw [getD_restrictRows hT, filter_lt_eq_takeWhile (hT.pairwise_getD c.1)] at h ⊢
      exact (getD_takeWhile_of_lt h).2.2
    · rw [if_neg fun h => hc ((hcells c).2 h)]
      exact List.getD_eq_default _ _ (not_lt.1 fun h => hc (mem_cells_ofRows.2 h))

/-! ### The insertion tableaux of the small and of the large letters -/

/-- The insertion tableau of the letters `< a` of a word with distinct letters is the part of its
insertion tableau holding the entries `< a`. -/
theorem insertWord_filter_lt_eq_restrictRows {v : List ℕ} (hv : v.Nodup) (a : ℕ) :
    insertWord (v.filter (· < a)) = restrictRows a (insertWord v) := by
  have hT := isDistinctTableau_insertWord hv
  refine eq_of_knuthEquiv_readingWord (isDistinctTableau_insertWord (hv.filter _))
    (isDistinctTableau_restrictRows hT a) ?_
  rw [readingWord_restrictRows hT]
  exact (Relation.EqvGen.symm _ _ (knuthEquiv_readingWord_insertWord (hv.filter _))).trans _ _ _
    ((knuthEquiv_readingWord_insertWord hv).filter_lt a)

/-- The insertion tableau of the small letters of `w` (p. 428, "the insertion tableau `P_{≤a}` of
`w_{≤a}` can be obtained from `P` by simply removing the boxes containing the entries
`a + 1, …, n`"): if `w →RSK (P, Q)`, then the insertion tableau of the subword of the letters
`< a` of `w` is the partial tableau of the entries `< a` of `P`. -/
@[enumerative_combinatorics "lem_7A1_2_p428_insertion_gt"]
theorem ofRows_insertWord_filter_lt {n : ℕ} (w : Equiv.Perm (Fin n)) (a : ℕ) :
    SkewFilling.ofRows (insertWord ((oneLineWord w).filter (· < a))) =
      (SkewFilling.ofRows (rsk (permNatMatrix w)).1).restrictEntries 0 a := by
  have hP : (rsk (permNatMatrix w)).1 = insertWord (oneLineWord w) := rsk_permNatMatrix_fst w
  have hv : (oneLineWord w).Nodup := nodup_ofFn_perm w
  rw [hP, insertWord_filter_lt_eq_restrictRows hv,
    ofRows_restrictRows (isDistinctTableau_insertWord hv)]

/-- The insertion tableau of the large letters of `w` (p. 428, "Corollary A1.2.6 implies that the
insertion tableau for a permutation `w_{>a}` is equal to `jdt(P_{>a})`"): if `w →RSK (P, Q)`,
then the insertion tableau of the subword of the letters `≥ a` of `w` is the rectification of the
partial tableau of the entries `≥ a` of `P`. -/
@[enumerative_combinatorics "lem_7A1_2_p428_insertion_gt"]
theorem ofRows_insertWord_filter_eq_rectify {n : ℕ} (w : Equiv.Perm (Fin n)) (a : ℕ) :
    SkewFilling.ofRows (insertWord ((oneLineWord w).filter (a ≤ ·))) =
      rectify ((SkewFilling.ofRows (rsk (permNatMatrix w)).1).restrictEntries a n) := by
  have hv : (oneLineWord w).Nodup := nodup_ofFn_perm w
  rw [rsk_permNatMatrix_fst w]
  obtain ⟨-, -, hUt, hUs, -⟩ := isTableau_ofRows_insertWord (hv.filter (a ≤ ·))
  obtain ⟨-, -, hPt, -, -⟩ := isTableau_ofRows_insertWord hv
  obtain ⟨hVt, hVs, -, -⟩ := rectify_spec (hPt.restrictEntries a n)
  refine SkewFilling.eq_of_isStraight_of_knuthEquiv hUt hUs hVt hVs ?_
  have hlt : ∀ x ∈ readingWord (insertWord (oneLineWord w)), x < n := by
    intro x hx
    have hx' := ((perm_readingWord _).trans (perm_flatten_insertWord hv)).subset hx
    simp only [oneLineWord, List.mem_ofFn] at hx'
    obtain ⟨j, rfl⟩ := hx'
    exact (w j).isLt
  have hread : SkewFilling.readingWord
      ((SkewFilling.ofRows (insertWord (oneLineWord w))).restrictEntries a n) =
        (readingWord (insertWord (oneLineWord w))).filter (a ≤ ·) := by
    rw [readingWord_restrictEntries, readingWord_ofRows]
    exact List.filter_congr fun x hx => by simp [hlt x hx]
  rw [readingWord_ofRows]
  refine (Relation.EqvGen.symm _ _ (knuthEquiv_readingWord_insertWord (hv.filter _))).trans _ _ _
    ((KnuthEquiv.filter_ge (knuthEquiv_readingWord_insertWord hv) a).trans ?_)
  rw [← hread]
  exact Relation.EqvGen.symm _ _ (knuthEquiv_readingWord_rectify (hPt.restrictEntries a n))

end

end EnumerativeCombinatorics
