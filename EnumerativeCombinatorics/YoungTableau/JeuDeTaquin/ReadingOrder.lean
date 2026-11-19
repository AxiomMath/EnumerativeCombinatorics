/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricGroupCharacter.ClassFunction
public import EnumerativeCombinatorics.YoungTableau.Knuth.KnuthReadingWord
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideSequence
public import EnumerativeCombinatorics.YoungTableau.LatticeWord

/-!
# Reading words and standard tableaux for the Littlewood-Richardson rule

Facts about tableaux used throughout Section A1.3 of Appendix 1 to Chapter 7 of Stanley,
*Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 429-437.

* The reading order of cells (Definition A1.1.5): the rows from the bottom row to the top row,
  each row from left to right. The reading word of a filling lists its entries in this order, and
  its reverse reading word counts the entries of a tableau.
* A standard tableau of shape `λ/μ` is a tableau with the entries `0, …, |λ/μ| - 1`, each once,
  and conversely a standard filling of the cells of `λ/μ` is a standard tableau of shape `λ/μ`.
  Jeu de taquin preserves tableaux and their sets of entries.
* The partial sums `N_i = ν_1 + ⋯ + ν_i` of a shape are monotone.
* An increasing word is Knuth equivalent only to itself.

Cells are `0`-indexed `(row, column)` pairs, row `0` on top, and tableau entries `0, 1, …` stand
for the book's `1, 2, …`.

## Main definitions

* `EnumerativeCombinatorics.ReadsBefore`, `EnumerativeCombinatorics.cellsInReadingOrder`: the
  reading order of cells, and the cells of a finite set in that order.
* `EnumerativeCombinatorics.rowWord`: a row of a filling, as read in its reading word.
* `EnumerativeCombinatorics.SkewFilling.toSkewSYT`, `EnumerativeCombinatorics.SkewFilling.toSYT`:
  a standard filling of the cells of `λ/μ`, resp. `μ`, as a standard Young tableau.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]

## Definitions for the Littlewood-Richardson rule

Section A1.3 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), pp. 432-437: reverse reading words, Littlewood-Richardson tableaux, the
partial sums `N_i` of a partition, the row-reading tableau `P_ν`, the standardization `st(L)` of a
semistandard tableau (Definition A1.3.5), boxes weakly northwest and southwest of each other,
mutually inverse words, the vectors `l, m, n` of (A1.151) and Berenstein-Zelevinsky patterns
(Definition A1.3.10).

Cells are `0`-indexed `(row, column)` pairs, row `0` on top, and tableau entries `0, 1, …` stand
for the book's `1, 2, …`; so a standard tableau with `N` cells has entries `0, …, N - 1`. The
tableau `P_ν` is Chapter 7's `rowReadingTableau`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### The reading order of cells -/

/-- The reading order of cells (Definition A1.1.5): `c` is read before `d` if `c` lies in a
strictly lower row, or in the same row strictly to the left. -/
def ReadsBefore (c d : ℕ × ℕ) : Prop :=
  d.1 < c.1 ∨ (c.1 = d.1 ∧ c.2 < d.2)

/-- No cell is read before itself. -/
theorem ReadsBefore.irrefl (c : ℕ × ℕ) : ¬ ReadsBefore c c := by
  unfold ReadsBefore
  omega

/-- If `c` is read before `d`, then `d` is not read before `c`. -/
theorem ReadsBefore.asymm {c d : ℕ × ℕ} (h : ReadsBefore c d) : ¬ ReadsBefore d c := by
  unfold ReadsBefore at *
  omega

/-- The cells of a finite set of cells in reading order: the rows from the bottom row to the top
row, each row from left to right. -/
def cellsInReadingOrder (S : Finset (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (S.sup Prod.fst + 1)).reverse.flatMap fun i =>
    ((List.range (S.sup Prod.snd + 1)).filter fun j => decide ((i, j) ∈ S)).map fun j => (i, j)

/-- The reading word of a filling is the list of the entries of its cells in reading order. -/
theorem readingWord_eq_map (F : SkewFilling) :
    F.readingWord = (cellsInReadingOrder F.cells).map F.entry := by
  simp [SkewFilling.readingWord, cellsInReadingOrder, List.map_flatMap, List.map_map,
    Function.comp_def]

/-- The cells listed by `cellsInReadingOrder S` are the cells of `S`. -/
theorem mem_cellsInReadingOrder {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ cellsInReadingOrder S ↔ c ∈ S := by
  simp only [cellsInReadingOrder, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, -, j, ⟨-, hj⟩, rfl⟩
    exact hj
  · intro h
    exact ⟨c.1, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) h), c.2,
      ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) h), h⟩, rfl⟩

/-- `cellsInReadingOrder S` lists the cells of `S` in reading order. -/
theorem pairwise_cellsInReadingOrder (S : Finset (ℕ × ℕ)) :
    (cellsInReadingOrder S).Pairwise ReadsBefore := by
  rw [cellsInReadingOrder, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_range.filter _).imp fun h => Or.inr ⟨rfl, h⟩
  · rw [List.pairwise_reverse]
    refine List.pairwise_lt_range.imp fun h x hx y hy => ?_
    simp only [List.mem_map] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, rfl⟩ := hy
    exact Or.inl h

/-- A list of cells in reading order has no repetition. -/
theorem nodup_of_pairwise_readsBefore {l : List (ℕ × ℕ)} (h : l.Pairwise ReadsBefore) :
    l.Nodup :=
  h.imp fun {a _} hab heq => by
    subst heq
    exact ReadsBefore.irrefl a hab

/-- `cellsInReadingOrder S` has no repetition. -/
theorem nodup_cellsInReadingOrder (S : Finset (ℕ × ℕ)) : (cellsInReadingOrder S).Nodup :=
  nodup_of_pairwise_readsBefore (pairwise_cellsInReadingOrder S)

/-- `cellsInReadingOrder S` lists each cell of `S` once. -/
theorem length_cellsInReadingOrder (S : Finset (ℕ × ℕ)) :
    (cellsInReadingOrder S).length = S.card := by
  rw [← List.toFinset_card_of_nodup (nodup_cellsInReadingOrder S)]
  congr 1
  ext c
  simp [mem_cellsInReadingOrder]

/-- The reading word of a filling has one letter per cell. -/
theorem length_readingWord (F : SkewFilling) : F.readingWord.length = F.cells.card := by
  rw [readingWord_eq_map, List.length_map, length_cellsInReadingOrder]

/-- If the reading word of a filling strictly increases, a cell read before another holds a
smaller entry. -/
theorem entry_lt_of_readsBefore {F : SkewFilling} (hw : F.readingWord.Pairwise (· < ·))
    {c d : ℕ × ℕ} (hc : c ∈ F.cells) (hd : d ∈ F.cells) (h : ReadsBefore c d) :
    F.entry c < F.entry d := by
  rw [readingWord_eq_map, List.pairwise_map] at hw
  let R : ℕ × ℕ → ℕ × ℕ → Prop := fun a b =>
    (ReadsBefore a b ∧ F.entry a < F.entry b) ∨ (ReadsBefore b a ∧ F.entry b < F.entry a)
  have : Std.Symm R := ⟨fun _ _ h => h.symm⟩
  have hR : (cellsInReadingOrder F.cells).Pairwise R :=
    ((pairwise_cellsInReadingOrder F.cells).and hw).imp Or.inl
  rcases hR.forall (mem_cellsInReadingOrder.2 hc) (mem_cellsInReadingOrder.2 hd)
    (fun hcd => ReadsBefore.irrefl c (hcd ▸ h)) with h' | h'
  · exact h'.2
  · exact absurd h'.1 h.asymm

/-! ### Rows of the reading word -/

/-- Row `i` of a filling as read in its reading word, from left to right. -/
def rowWord (F : SkewFilling) (i : ℕ) : List ℕ :=
  ((List.range (F.cells.sup Prod.snd + 1)).filter fun j => decide ((i, j) ∈ F.cells)).map
    fun j => F.entry (i, j)

/-- The reading word is the concatenation of the rows, from the bottom row to the top row. -/
theorem readingWord_eq_flatMap_rowWord (F : SkewFilling) :
    F.readingWord = (List.range (F.cells.sup Prod.fst + 1)).reverse.flatMap (rowWord F) :=
  rfl

/-! ### Words -/

/-- The number of letters `x` among the first `j` letters of a word of length `n`, as the number
of positions `k < j` of the word holding `x`. -/
theorem count_take_eq_card_filter {l : List ℕ} {n : ℕ} (hl : l.length = n) (j x : ℕ) :
    (l.take j).count x = #{k : Fin n | (k : ℕ) < j ∧ l.getD k 0 = x} := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.take_add_one, List.count_append, ih]
    have hsplit : (univ.filter fun k : Fin n => (k : ℕ) < j + 1 ∧ l.getD k 0 = x) =
        (univ.filter fun k : Fin n => (k : ℕ) < j ∧ l.getD k 0 = x) ∪
          univ.filter fun k : Fin n => (k : ℕ) = j ∧ l.getD k 0 = x := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_union]
      omega
    rw [hsplit, card_union_of_disjoint (disjoint_filter.2 fun k _ h₁ h₂ => by omega)]
    congr 1
    by_cases hj : j < n
    · have hj' : j < l.length := hl ▸ hj
      have hset : (univ.filter fun k : Fin n => (k : ℕ) = j ∧ l.getD k 0 = x) =
          ({⟨j, hj⟩} : Finset (Fin n)).filter fun k : Fin n => l.getD (k : ℕ) 0 = x := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      rw [hset, filter_singleton, List.getElem?_eq_getElem hj', Option.toList_some,
        List.count_singleton, List.getD_eq_getElem _ _ hj']
      by_cases hx : l[j] = x <;> simp [hx]
    · rw [List.getElem?_eq_none (by omega), Option.toList_none, List.count_nil, eq_comm,
        card_eq_zero, filter_eq_empty_iff]
      intro k _ hk
      omega

/-- The number of letters `x` of a word of length `n`, as the number of its positions holding
`x`. -/
theorem count_eq_card_filter {l : List ℕ} {n : ℕ} (hl : l.length = n) (x : ℕ) :
    l.count x = #{k : Fin n | l.getD k 0 = x} := by
  have h := count_take_eq_card_filter hl n x
  rw [List.take_of_length_le hl.le] at h
  rw [h]
  congr 1
  exact filter_congr fun k _ => ⟨fun h => h.2, fun h => ⟨k.2, h⟩⟩

/-- The one-line word determines the permutation. -/
theorem oneLineWord_injective {N : ℕ} : Function.Injective (oneLineWord (n := N)) := by
  intro u v h
  ext i
  exact congrFun (List.ofFn_injective h) i

/-- An increasing word is Knuth equivalent only to itself: no Knuth move applies to it. -/
theorem eq_of_knuthEquiv_of_pairwise {u v : List ℕ} (h : KnuthEquiv u v)
    (hp : u.Pairwise (· < ·) ∨ v.Pairwise (· < ·)) : u = v := by
  induction h with
  | rel u v h =>
    -- no Knuth move starts or ends at an increasing word
    have hnp : ¬ u.Pairwise (· < ·) ∧ ¬ v.Pairwise (· < ·) := by
      obtain ⟨x, y, a, b, c, hab, hbc, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h <;>
        simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, List.mem_append] <;>
        refine ⟨?_, ?_⟩ <;> rintro ⟨⟨-, ⟨h₁, h₂, -⟩, -⟩, -⟩ <;>
        simp only [forall_eq_or_imp, forall_eq, List.not_mem_nil, or_false] at h₁ h₂ <;> omega
    exact absurd hp (by simpa using hnp)
  | refl => rfl
  | symm u v _ ih => exact (ih hp.symm).symm
  | trans u v w _ _ ih₁ ih₂ =>
    rcases hp with hp | hp
    · obtain rfl := ih₁ (Or.inl hp)
      exact ih₂ (Or.inl hp)
    · obtain rfl := ih₂ (Or.inr hp)
      exact ih₁ (Or.inr hp)

/-! ### Tableaux as fillings -/

section Tableaux

variable {lam mu : YoungDiagram}

/-- The cells of the filling of a tableau of shape `λ/μ` are the cells of `λ/μ`. -/
theorem ofSkewSSYT_cells (T : SkewSemistandardYoungTableau lam mu) :
    (SkewFilling.ofSkewSSYT T).cells = lam.cells \ mu.cells :=
  rfl

/-- The filling of a tableau of shape `λ/μ` has the entries of the tableau on the cells of
`λ/μ`. -/
theorem ofSkewSSYT_entry (T : SkewSemistandardYoungTableau lam mu) {c : ℕ × ℕ}
    (hc : c ∈ lam.cells \ mu.cells) : (SkewFilling.ofSkewSSYT T).entry c = T c.1 c.2 :=
  if_pos hc

/-- The cells of the filling of a tableau of shape `λ` are the cells of `λ`. -/
theorem ofSSYT_cells (T : SemistandardYoungTableau lam) :
    (SkewFilling.ofSSYT T).cells = lam.cells :=
  rfl

/-- The filling of a tableau of shape `λ` has the entries of the tableau on the cells of `λ`. -/
theorem ofSSYT_entry (T : SemistandardYoungTableau lam) {c : ℕ × ℕ} (hc : c ∈ lam.cells) :
    (SkewFilling.ofSSYT T).entry c = T c.1 c.2 :=
  if_pos hc

/-- A semistandard tableau of shape `λ/μ` is determined by its filling. -/
theorem ofSkewSSYT_injective :
    Function.Injective (SkewFilling.ofSkewSSYT (lam := lam) (mu := mu)) := by
  intro T T' h
  apply DFunLike.coe_injective
  funext i j
  by_cases hc : (i, j) ∈ lam.cells \ mu.cells
  · have := congrFun (congrArg SkewFilling.entry h) (i, j)
    rwa [ofSkewSSYT_entry _ hc, ofSkewSSYT_entry _ hc] at this
  · rw [mem_sdiff, not_and_or, not_not] at hc
    exact (T.zeros' hc).trans (T'.zeros' hc).symm

/-- The reading word of a tableau of shape `λ/μ` lists its entries along the reading order of
the cells of `λ/μ`. -/
theorem readingWord_ofSkewSSYT (T : SkewSemistandardYoungTableau lam mu) :
    (SkewFilling.ofSkewSSYT T).readingWord =
      (cellsInReadingOrder (lam.cells \ mu.cells)).map fun c => T c.1 c.2 := by
  rw [readingWord_eq_map]
  exact List.map_congr_left fun c hc => ofSkewSSYT_entry T (mem_cellsInReadingOrder.1 hc)

/-- The reverse reading word of a tableau of shape `λ/μ` has `|λ/μ|` letters. -/
theorem length_revReadingWord (L : SkewSemistandardYoungTableau lam mu) :
    (revReadingWord L).length = (lam.cells \ mu.cells).card := by
  rw [revReadingWord, List.length_reverse, length_readingWord]
  rfl

/-- The letter `x` occurs in the reverse reading word of a tableau as often as in the tableau. -/
theorem count_revReadingWord (L : SkewSemistandardYoungTableau lam mu) (x : ℕ) :
    (revReadingWord L).count x = L.content x := by
  rw [revReadingWord, List.count_reverse, readingWord_ofSkewSSYT, List.count_eq_countP,
    List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_cellsInReadingOrder _).filter _), List.toFinset_filter,
    SkewSemistandardYoungTableau.content]
  have hcells : (cellsInReadingOrder (lam.cells \ mu.cells)).toFinset = lam.cells \ mu.cells := by
    ext c
    rw [List.mem_toFinset, mem_cellsInReadingOrder]
  rw [hcells]
  congr 1
  refine filter_congr fun c _ => ?_
  simp only [Function.comp_apply, beq_iff_eq]

/-- Distinct cells of a standard tableau of shape `λ/μ` hold distinct entries. -/
theorem eq_of_entry_eq (T : SkewStandardYoungTableau lam mu) {c d : ℕ × ℕ}
    (hc : c ∈ lam.cells \ mu.cells) (hd : d ∈ lam.cells \ mu.cells)
    (h : T.1 c.1 c.2 = T.1 d.1 d.2) : c = d := by
  have hle : T.1.content (T.1 c.1 c.2) ≤ 1 := by
    rw [T.2, onesExp_apply, if_pos (T.entry_lt hc)]
  exact Finset.card_le_one.1 hle _ (Finset.mem_filter.2 ⟨hc, rfl⟩) _
    (Finset.mem_filter.2 ⟨hd, h.symm⟩)

/-- A standard tableau of shape `λ/μ`, read as a filling, is a tableau. -/
theorem isTableau_ofSkewSSYT (T : SkewStandardYoungTableau lam mu) :
    (SkewFilling.ofSkewSSYT T.1).IsTableau :=
  (isStandard_ofSkewSSYT T).1

/-- The entries of a standard tableau of shape `λ/μ` are `0, …, |λ/μ| - 1`. -/
theorem image_entry_ofSkewSSYT (T : SkewStandardYoungTableau lam mu) :
    (SkewFilling.ofSkewSSYT T.1).cells.image (SkewFilling.ofSkewSSYT T.1).entry =
      range (lam.cells \ mu.cells).card :=
  (isStandard_ofSkewSSYT T).2

end Tableaux

/-! ### Jeu de taquin and standard fillings -/

/-- Along a sequence of jeu de taquin slides, a tableau stays a tableau with the same set of
entries. -/
theorem JdtEquiv.isTableau_and_image_eq {F G : SkewFilling} (hF : F.IsTableau)
    (h : JdtEquiv F G) : G.IsTableau ∧ G.cells.image G.entry = F.cells.image F.entry := by
  induction h with
  | refl => exact ⟨hF, rfl⟩
  | tail _ hst ih =>
    obtain ⟨b, hb, rfl⟩ := hst
    obtain ⟨h1, h2⟩ := ih.1.jdtSlide hb
    exact ⟨h1, h2.trans ih.2⟩

/-- Jeu de taquin equivalent tableaux have the same number of cells. -/
theorem JdtEquiv.card_cells_eq {F G : SkewFilling} (hF : F.IsTableau) (h : JdtEquiv F G) :
    G.cells.card = F.cells.card := by
  obtain ⟨hG, him⟩ := JdtEquiv.isTableau_and_image_eq hF h
  rw [← card_image_of_injOn hG.injOn, ← card_image_of_injOn hF.injOn, him]

section Standard

variable {lam mu : YoungDiagram}

/-- A standard filling holds each entry `k < N` exactly once, `N` its number of cells. -/
theorem card_filter_entry_eq {F : SkewFilling} (hF : F.IsStandard) (k : ℕ) :
    #{c ∈ F.cells | F.entry c = k} = onesExp F.cells.card k := by
  rw [onesExp_apply]
  split_ifs with hk
  · have : k ∈ F.cells.image F.entry := by rwa [hF.2, mem_range]
    obtain ⟨c, hc, rfl⟩ := mem_image.1 this
    refine card_eq_one.2 ⟨c, ?_⟩
    ext d
    simp only [mem_filter, mem_singleton]
    refine ⟨fun hd => hF.1.injOn hd.1 hc hd.2, ?_⟩
    rintro rfl
    exact ⟨hc, rfl⟩
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun c hc hck => hk (hck ▸ entry_lt_card hF hc))

/-- A standard filling with the cells of `λ/μ` as a standard tableau of shape `λ/μ`. -/
def SkewFilling.toSkewSYT (F : SkewFilling) (hF : F.IsStandard) (hle : mu ≤ lam)
    (hc : F.cells = lam.cells \ mu.cells) : SkewStandardYoungTableau lam mu :=
  ⟨{ inner_le := hle
     entry := fun i j => F.entry (i, j)
     row_weak' := fun {i j₁ j₂} hj h₂ h₁ =>
       (hF.1.row_lt i j₁ j₂ (hc ▸ mem_sdiff.2 ⟨lam.up_left_mem le_rfl hj.le h₂, h₁⟩)
         (hc ▸ mem_sdiff.2 ⟨h₂, fun h => h₁ (mu.up_left_mem le_rfl hj.le h)⟩) hj).le
     col_strict' := fun {i₁ i₂ j} hi h₂ h₁ =>
       hF.1.col_lt i₁ i₂ j (hc ▸ mem_sdiff.2 ⟨lam.up_left_mem hi.le le_rfl h₂, h₁⟩)
         (hc ▸ mem_sdiff.2 ⟨h₂, fun h => h₁ (mu.up_left_mem hi.le le_rfl h)⟩) hi
     zeros' := fun {i j} h => F.entry_eq_zero _ (by
       rw [hc, mem_sdiff, not_and_or, not_not]
       exact h) },
    fun k => by
      have := card_filter_entry_eq hF k
      rwa [hc] at this⟩

/-- The filling of the tableau `F.toSkewSYT hF hle hc` is `F`. -/
theorem ofSkewSSYT_toSkewSYT (F : SkewFilling) (hF : F.IsStandard) (hle : mu ≤ lam)
    (hc : F.cells = lam.cells \ mu.cells) :
    SkewFilling.ofSkewSSYT (F.toSkewSYT hF hle hc).1 = F := by
  refine SkewFilling.ext hc.symm ?_
  funext x
  by_cases hx : x ∈ F.cells
  · rw [ofSkewSSYT_entry _ (hc ▸ hx)]
    rfl
  · rw [F.entry_eq_zero x hx,
      (SkewFilling.ofSkewSSYT _).entry_eq_zero x (by rwa [ofSkewSSYT_cells, ← hc])]

/-- A standard filling with the cells of `μ` as a standard Young tableau of shape `μ`. -/
def SkewFilling.toSYT (F : SkewFilling) (hF : F.IsStandard) (hc : F.cells = mu.cells) :
    StandardYoungTableau mu :=
  ⟨{ entry := fun i j => F.entry (i, j)
     row_weak' := fun {i j₁ j₂} hj h₂ =>
       (hF.1.row_lt i j₁ j₂ (hc ▸ mu.up_left_mem le_rfl hj.le h₂) (hc ▸ h₂) hj).le
     col_strict' := fun {i₁ i₂ j} hi h₂ =>
       hF.1.col_lt i₁ i₂ j (hc ▸ mu.up_left_mem hi.le le_rfl h₂) (hc ▸ h₂) hi
     zeros' := fun {i j} h => F.entry_eq_zero _ (by rwa [hc, YoungDiagram.mem_cells]) },
    fun k => by
      have := card_filter_entry_eq hF k
      rwa [hc] at this⟩

/-- The filling of the tableau `F.toSYT hF hc` is `F`. -/
theorem ofSSYT_toSYT (F : SkewFilling) (hF : F.IsStandard) (hc : F.cells = mu.cells) :
    SkewFilling.ofSSYT (F.toSYT hF hc).1 = F := by
  refine SkewFilling.ext hc.symm ?_
  funext x
  by_cases hx : x ∈ F.cells
  · rw [ofSSYT_entry _ (hc ▸ hx)]
    rfl
  · rw [F.entry_eq_zero x hx,
      (SkewFilling.ofSSYT _).entry_eq_zero x (by rwa [ofSSYT_cells, ← hc])]

end Standard

/-! ### The partial sums `N_i` -/

/-- The partial sums `N_i` are monotone. -/
theorem rowStart_mono (nu : YoungDiagram) : Monotone (rowStart nu) :=
  fun _ _ h => sum_le_sum_of_subset (range_subset_range.2 h)

/-- `N_{i+1} = N_i + ν_{i+1}`. -/
theorem rowStart_succ (nu : YoungDiagram) (i : ℕ) :
    rowStart nu (i + 1) = rowStart nu i + nu.rowLen i :=
  sum_range_succ _ _

end

end EnumerativeCombinatorics
