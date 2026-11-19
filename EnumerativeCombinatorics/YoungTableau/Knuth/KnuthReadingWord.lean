/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.GreeneTheorem
public import EnumerativeCombinatorics.YoungTableau.RSK
public import EnumerativeCombinatorics.YoungTableau.RowColumnInsertion

/-!
# Reading words and Knuth classes

The results of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), Appendix 1,
Section A1.1, about reading words of straight-shape tableaux (pp. 415-417): the reading word of
Definition A1.1.5 of a straight tableau is Chapter 7's row-list reading word, a straight-shape
tableau is determined by its reading word, each Knuth class contains exactly one reading word of
a standard Young tableau and consists of the permutations with that insertion tableau
(Theorem A1.1.6), a permutation is Knuth equivalent to the reading word of its insertion tableau
(Lemma A1.1.8), and the insertion tableau of the reading word of a tableau is the tableau itself
(Lemma A1.1.10).

## Main statements

* `SkewFilling.readingWord_ofSSYT`: the reading word of a straight tableau, as a filling.
* `sigma_eq_of_readingWord_ssytRows_eq`: a straight-shape tableau is determined by its reading
  word (p. 415).
* `existsUnique_knuthEquiv_readingWord`, `knuthEquiv_iff_rsk_fst_eq_ssytRows`: Theorem A1.1.6.
* `knuthEquiv_oneLineWord_readingWord`: Lemma A1.1.8.
* `rsk_fst_eq_of_oneLineWord_eq_readingWord`: Lemma A1.1.10.
* `insertWord_readingWord`: Lemma A1.1.10 for row lists with distinct entries.

## Conventions

As in Chapter 7: a permutation `w ∈ 𝔖_n` is an `Equiv.Perm (Fin n)` with values `0, …, n - 1`
(the book's `1, …, n`), its word is `oneLineWord w`; its insertion tableau `P` is
`(rsk (permNatMatrix w)).1`, a row list, top row first; a standard Young tableau with `N` cells
(`StandardYoungTableau μ`) has entries `0, …, N - 1` (the book's `1, …, N`), and `ssytRows`
lists its rows top to bottom.

## Reading words of straight tableaux

Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), Appendix 1, Section A1.1, p. 415:
the reading word of Definition A1.1.5 of a straight tableau is Chapter 7's row-list reading word,
and a straight-shape tableau is determined by its reading word.

### Main statements

* `readingWord_eq_of_cells_eq`, `readingWord_of_isStraight`: the reading word of a filling of
  the cells of a Young diagram is the reading word of its row list.
* `SkewFilling.readingWord_ofSSYT`: the reading word of a straight tableau, as a filling, is the
  reading word of its row list.
* `sigma_eq_of_readingWord_ssytRows_eq`: a straight-shape tableau is determined by its reading
  word.
* `IsRowsBottomUp.eq_of_flatten_eq`: a list of rows satisfying `IsRowsBottomUp` is determined by
  the concatenation of its rows.

## Reading words of tableaux and insertion

Lemmas A1.1.8 and A1.1.10 and Theorem A1.1.6 of Stanley, *Enumerative Combinatorics* Vol. 2,
Appendix 1, Section A1.1 (pp. 415-417): a permutation is Knuth equivalent to the reading word of
its insertion tableau, inserting the reading word of a tableau gives the tableau back, and each
Knuth class of permutations contains the reading word of exactly one standard Young tableau,
namely the common insertion tableau of its members.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### The reading word of a straight tableau, as a filling -/

/-- Filtering `0, …, m - 1` by `· < k` gives `0, …, min m k - 1`. -/
theorem filter_range_lt (m k : ℕ) :
    (List.range m).filter (fun j => decide (j < k)) = List.range (min m k) := by
  simpa [List.Ico.zero_bot] using List.Ico.filter_lt 0 m k

/-- The row list of a tableau, as the rows `0, …, ℓ(λ) - 1` of its entries. -/
theorem ssytRows_eq_map_range {lam : YoungDiagram} (T : SemistandardYoungTableau lam) :
    ssytRows T =
      (List.range (lam.colLen 0)).map fun i => (List.range (lam.rowLen i)).map (T i) := by
  apply List.ext_getElem
  · simp [ssytRows, YoungDiagram.length_rowLens]
  · intro i h₁ h₂
    rw [getElem_ssytRows T h₁]
    simp

/-- The reading word of a filling of the cells of a Young diagram `λ` is Chapter 7's reading word
of its row list: row `i` lists the entries of the cells `(i, 0), …, (i, λ_i - 1)`, for
`i < ℓ(λ)`. -/
theorem readingWord_eq_of_cells_eq {F : SkewFilling} {lam : YoungDiagram}
    (hcells : F.cells = lam.cells) :
    F.readingWord = EnumerativeCombinatorics.readingWord
      ((List.range (lam.colLen 0)).map fun i =>
        (List.range (lam.rowLen i)).map fun j => F.entry (i, j)) := by
  set g : ℕ → List ℕ := fun i => (List.range (lam.rowLen i)).map fun j => F.entry (i, j)
  -- each row of the filling is the row of `λ` filled by `F`
  have hrow : ∀ i, ((List.range (F.cells.sup Prod.snd + 1)).filter
      fun j => decide ((i, j) ∈ F.cells)).map (fun j => F.entry (i, j)) = g i := by
    intro i
    have hle : lam.rowLen i ≤ F.cells.sup Prod.snd + 1 := by
      rcases Nat.eq_zero_or_pos (lam.rowLen i) with h | h
      · omega
      · have hmem : (i, lam.rowLen i - 1) ∈ F.cells :=
          hcells ▸ YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
        have := Finset.le_sup (f := Prod.snd) hmem
        simp only at this
        omega
    have hfilt : ((List.range (F.cells.sup Prod.snd + 1)).filter
        fun j => decide ((i, j) ∈ F.cells)) = List.range (lam.rowLen i) := by
      rw [← min_eq_right hle, ← filter_range_lt]
      congr 1
      funext j
      rw [hcells]
      exact decide_eq_decide.2 YoungDiagram.mem_iff_lt_rowLen
    rw [hfilt]
  have hc : lam.colLen 0 ≤ F.cells.sup Prod.fst + 1 := by
    rcases Nat.eq_zero_or_pos (lam.colLen 0) with h | h
    · omega
    · have hmem : (lam.colLen 0 - 1, 0) ∈ F.cells :=
        hcells ▸ YoungDiagram.mem_iff_lt_colLen.2 (by omega)
      have := Finset.le_sup (f := Prod.fst) hmem
      simp only at this
      omega
  have hg : ∀ i, lam.colLen 0 ≤ i → g i = [] := by
    intro i hi
    have : lam.rowLen i = 0 := by
      by_contra h
      exact absurd (YoungDiagram.mem_iff_lt_colLen.1
        (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))) (by omega)
    simp [g, this]
  rw [SkewFilling.readingWord, List.flatMap_congr fun i _ => hrow i,
    EnumerativeCombinatorics.readingWord, ← List.map_reverse, ← List.flatMap_def,
    ← Nat.add_sub_cancel' hc, List.range_add, List.reverse_append, List.flatMap_append]
  rw [List.flatMap_eq_nil_iff.2, List.nil_append]
  intro i hi
  simp only [List.mem_reverse, List.mem_map, List.mem_range] at hi
  obtain ⟨k, -, rfl⟩ := hi
  exact hg _ (Nat.le_add_right _ _)

/-- The reading word of a straight filling (its cells a lower set, the cells of the Young diagram
`⟨F.cells, hF⟩`) is Chapter 7's reading word of its row list. -/
theorem readingWord_of_isStraight {F : SkewFilling} (hF : F.IsStraight) :
    F.readingWord = EnumerativeCombinatorics.readingWord
      ((List.range ((⟨F.cells, hF⟩ : YoungDiagram).colLen 0)).map fun i =>
        (List.range ((⟨F.cells, hF⟩ : YoungDiagram).rowLen i)).map fun j => F.entry (i, j)) :=
  readingWord_eq_of_cells_eq rfl

/-- The reading word (Definition A1.1.5, p. 415) of a tableau of straight shape `λ`, read as a
filling of the cells of `λ`, is Chapter 7's reading word of its row list: the rows concatenated
bottom to top. (Cells are `0`-indexed; the entries are the tableau's own.) -/
@[enumerative_combinatorics "lem_7A1_1_p415_skewReadingWord_bot"]
theorem SkewFilling.readingWord_ofSSYT {lam : YoungDiagram} (T : SemistandardYoungTableau lam) :
    (SkewFilling.ofSSYT T).readingWord = EnumerativeCombinatorics.readingWord (ssytRows T) := by
  rw [readingWord_eq_of_cells_eq rfl, ssytRows_eq_map_range]
  refine congrArg _ (List.map_congr_left fun i _ => List.map_congr_left fun j hj => ?_)
  have hj : (i, j) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.2 (List.mem_range.1 hj)
  simp [SkewFilling.ofSSYT, SkewFilling.mk', hj]

/-! ### A straight tableau is determined by its reading word -/

/-- A list of rows read bottom to top: each row is nonempty and weakly increasing, and the first
entry of each row is larger than the first entry of the next one (the row above it). -/
def IsRowsBottomUp (R : List (List ℕ)) : Prop :=
  (∀ r ∈ R, r ≠ [] ∧ r.Pairwise (· ≤ ·)) ∧ R.IsChain fun b a => a.headD 0 < b.headD 0

/-- The tail of a list of rows read bottom to top is again read bottom to top. -/
theorem IsRowsBottomUp.of_cons {r : List ℕ} {R : List (List ℕ)} (h : IsRowsBottomUp (r :: R)) :
    IsRowsBottomUp R :=
  ⟨fun a ha => h.1 a (by simp [ha]), h.2.tail⟩

/-- In a list of rows read bottom to top, a row `r` followed by rows whose concatenation starts
with `x` cannot be extended by `x` to a weakly increasing word: `x` is smaller than the first
entry of `r`. -/
theorem not_pairwise_append_of_isRowsBottomUp {r : List ℕ} {R : List (List ℕ)}
    (hR : IsRowsBottomUp (r :: R)) {x : ℕ} {t u : List ℕ} (hx : R.flatten = x :: u) :
    ¬ (r ++ x :: t).Pairwise (· ≤ ·) := by
  intro hs
  obtain ⟨b, R', rfl⟩ : ∃ b R', R = b :: R' := by
    cases R with
    | nil => simp at hx
    | cons b R' => exact ⟨b, R', rfl⟩
  have hb : b ≠ [] := (hR.1 b (by simp)).1
  have hr : r ≠ [] := (hR.1 r (by simp)).1
  have hlt : b.headD 0 < r.headD 0 := (List.isChain_cons_cons.1 hR.2).1
  obtain ⟨y, b', rfl⟩ := List.exists_cons_of_ne_nil hb
  obtain ⟨z, r', rfl⟩ := List.exists_cons_of_ne_nil hr
  simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hx
  obtain ⟨rfl, -⟩ := hx
  simp only [List.headD_cons] at hlt
  have : z ≤ y := List.rel_of_pairwise_cons (List.cons_append ▸ hs) (by simp)
  omega

/-- A list of rows read bottom to top is determined by the concatenation of its rows. -/
theorem IsRowsBottomUp.eq_of_flatten_eq {R S : List (List ℕ)} (hR : IsRowsBottomUp R)
    (hS : IsRowsBottomUp S) (h : R.flatten = S.flatten) : R = S := by
  induction R generalizing S with
  | nil =>
    cases S with
    | nil => rfl
    | cons s S =>
      have := (hS.1 s (by simp)).1
      simp_all
  | cons r R ih =>
    cases S with
    | nil =>
      have := (hR.1 r (by simp)).1
      simp_all
    | cons s S =>
      simp only [List.flatten_cons] at h
      rcases List.append_eq_append_iff.1 h with ⟨a, rfl, ha⟩ | ⟨c, rfl, hc⟩
      · cases a with
        | nil =>
          simp only [List.append_nil, List.nil_append] at ha ⊢
          rw [ih hR.of_cons hS.of_cons ha]
        | cons x t =>
          exact absurd (hS.1 (r ++ x :: t) List.mem_cons_self).2
            (not_pairwise_append_of_isRowsBottomUp hR ha)
      · cases c with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hc ⊢
          rw [ih hR.of_cons hS.of_cons hc.symm]
        | cons x t =>
          exact absurd (hR.1 (s ++ x :: t) List.mem_cons_self).2
            (not_pairwise_append_of_isRowsBottomUp hS hc)

/-- The row list of a semistandard tableau, read bottom to top, satisfies `IsRowsBottomUp`. -/
theorem isRowsBottomUp_reverse_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    IsRowsBottomUp (ssytRows T).reverse := by
  obtain ⟨hrows, hchain⟩ := isSSYTRows_ssytRows T
  refine ⟨fun r hr => hrows r (List.mem_reverse.1 hr), ?_⟩
  rw [List.isChain_reverse]
  refine hchain.imp_of_mem_imp fun a b _ hb hab => ?_
  have hb0 : 0 < b.length := List.length_pos_iff.2 (hrows b hb).1
  have := hab.2 0 hb0
  simpa [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?] using this

/-- Any straight-shape tableau is uniquely reconstructed from its reading word (p. 415): two
semistandard tableaux of straight shapes `μ`, `ν` with the same reading word have the same shape
and the same entries. (Stated for semistandard tableaux, as the book's "any straight-shape
tableau"; entries are the tableaux' own, no index shift.) -/
@[enumerative_combinatorics "lem_7A1_1_p415_eq_of_readingWord_eq"]
theorem sigma_eq_of_readingWord_ssytRows_eq {μ ν : YoungDiagram}
    (T : SemistandardYoungTableau μ) (U : SemistandardYoungTableau ν)
    (h : readingWord (ssytRows T) = readingWord (ssytRows U)) :
    (⟨μ, T⟩ : Σ μ : YoungDiagram, SemistandardYoungTableau μ) = ⟨ν, U⟩ :=
  ssytRows_injective T U <| List.reverse_injective <|
    (isRowsBottomUp_reverse_ssytRows T).eq_of_flatten_eq (isRowsBottomUp_reverse_ssytRows U) h

/-! ### Reading words of tableaux and insertion -/

/-- The row list of a standard Young tableau is a tableau with distinct entries: it is the
insertion tableau of some permutation (Theorem 7.11.5). -/
theorem isDistinctTableau_ssytRows {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    IsDistinctTableau (ssytRows T.1) := by
  obtain ⟨w, hw, -⟩ := (rsk_permNatMatrix μ.cells.card).2 μ T.1 T.1 rfl T.2 T.2
  simpa [hw] using isDistinctTableau_rsk_permNatMatrix_fst w

/-- Lemma A1.1.10 for row lists (p. 417): row-inserting the reading word of a tableau with
distinct entries, given by its rows top to bottom, gives back the tableau. (Entries are arbitrary
distinct natural numbers; no index shift.) -/
@[enumerative_combinatorics "lem_7A1_1_p417_insertWord_readingWord"]
theorem insertWord_readingWord {T : List (List ℕ)} (hT : IsDistinctTableau T) :
    insertWord (readingWord T) = T := by
  have hnd : (readingWord T).Nodup := (perm_readingWord T).nodup_iff.2 hT.1
  exact (eq_of_knuthEquiv_readingWord hT (isDistinctTableau_insertWord hnd)
    (knuthEquiv_readingWord_insertWord hnd)).symm

/-- Lemma A1.1.8 (p. 417): any permutation `w ∈ 𝔖_n` is Knuth equivalent to the reading word of
its insertion tableau `P`, where `w →RSK (P, Q)`. (Values `0, …, n - 1`, the book's
`1, …, n`.) -/
@[enumerative_combinatorics "lem_7A1_1_8"]
theorem knuthEquiv_oneLineWord_readingWord {n : ℕ} (w : Equiv.Perm (Fin n)) :
    KnuthEquiv (oneLineWord w) (readingWord (rsk (permNatMatrix w)).1) := by
  rw [rsk_permNatMatrix_fst]
  exact knuthEquiv_readingWord_insertWord (nodup_ofFn_perm w)

/-- Lemma A1.1.10 (p. 417): if `w ∈ 𝔖_n` is the reading word of a straight-shape standard Young
tableau `T`, then `T` is the insertion tableau of `w`. (Values of `w` and entries of `T` are
`0, …, n - 1`, the book's `1, …, n`.) -/
@[enumerative_combinatorics "lem_7A1_1_10"]
theorem rsk_fst_eq_of_oneLineWord_eq_readingWord {n : ℕ} {μ : YoungDiagram}
    (T : StandardYoungTableau μ) (w : Equiv.Perm (Fin n))
    (hw : oneLineWord w = readingWord (ssytRows T.1)) :
    (rsk (permNatMatrix w)).1 = ssytRows T.1 := by
  rw [rsk_permNatMatrix_fst]
  change insertWord (oneLineWord w) = _
  rw [hw, insertWord_readingWord (isDistinctTableau_ssytRows T)]

/-- A permutation Knuth equivalent to the reading word of a standard Young tableau has that
tableau as its insertion tableau. -/
theorem rsk_fst_eq_of_knuthEquiv_readingWord {n : ℕ} {μ : YoungDiagram}
    (u : Equiv.Perm (Fin n)) (T : StandardYoungTableau μ)
    (hT : KnuthEquiv (oneLineWord u) (readingWord (ssytRows T.1))) :
    (rsk (permNatMatrix u)).1 = ssytRows T.1 :=
  eq_of_knuthEquiv_readingWord (isDistinctTableau_rsk_permNatMatrix_fst u)
    (isDistinctTableau_ssytRows T) ((knuthEquiv_oneLineWord_readingWord u).symm.trans hT)

/-- Theorem A1.1.6, first statement (p. 415): the Knuth equivalence class of a permutation
`u ∈ 𝔖_n` contains exactly one reading word of a straight-shape standard Young tableau `T`:
there is exactly one pair `⟨μ, T⟩`, `T` a standard Young tableau of shape `μ`, with
`u ~K reading(T)`. (Values of `u` are `0, …, n - 1` and entries of `T` are `0, …, |μ| - 1`, the
book's `1, …, n`.) -/
@[enumerative_combinatorics "thm_7A1_1_6a"]
theorem existsUnique_knuthEquiv_readingWord {n : ℕ} (u : Equiv.Perm (Fin n)) :
    ∃! p : Σ μ : YoungDiagram, StandardYoungTableau μ,
      KnuthEquiv (oneLineWord u) (readingWord (ssytRows p.2.1)) := by
  obtain ⟨μ, P, _, -, hP, -, h⟩ := (rsk_permNatMatrix n).1 u
  refine ⟨⟨μ, P, hP⟩, ?_, ?_⟩
  · simpa [h] using knuthEquiv_oneLineWord_readingWord u
  · rintro ⟨ν, Q⟩ hQ
    have hrows : ssytRows Q.1 = ssytRows P := by
      rw [← rsk_fst_eq_of_knuthEquiv_readingWord u Q hQ, h]
    obtain ⟨rfl, hQP⟩ := Sigma.mk.inj_iff.1 (ssytRows_injective Q.1 P hrows)
    exact congrArg (Sigma.mk ν) (Subtype.ext (eq_of_heq hQP))

/-- Theorem A1.1.6, second statement (p. 415): if `T` is the standard Young tableau whose reading
word lies in the Knuth class of `u ∈ 𝔖_n`, then that class consists of all permutations whose
insertion tableau is `T`: for every `v ∈ 𝔖_n`, `u ~K v` if and only if the insertion tableau of
`v` is `T`. (Values `0, …, n - 1` and entries `0, …, n - 1`, the book's `1, …, n`.) -/
@[enumerative_combinatorics "thm_7A1_1_6b"]
theorem knuthEquiv_iff_rsk_fst_eq_ssytRows {n : ℕ} {μ : YoungDiagram} (u : Equiv.Perm (Fin n))
    (T : StandardYoungTableau μ) (hT : KnuthEquiv (oneLineWord u) (readingWord (ssytRows T.1)))
    (v : Equiv.Perm (Fin n)) :
    KnuthEquiv (oneLineWord u) (oneLineWord v) ↔ (rsk (permNatMatrix v)).1 = ssytRows T.1 :=
  ⟨fun huv ↦ rsk_fst_eq_of_knuthEquiv_readingWord v T (huv.symm.trans hT),
    fun hv ↦ hT.trans (hv ▸ knuthEquiv_oneLineWord_readingWord v).symm⟩

end EnumerativeCombinatorics
