/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.ReadingOrder
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Rectify
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Basic
public import EnumerativeCombinatorics.YoungTableau.SkewTableau

/-!
# Jeu de taquin preserves the descent set

Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), Appendix 1, Section A1.3, p. 431:
a jeu de taquin slide never changes the relative position of `k` and `k + 1`, so the descent set
of a standard skew tableau is invariant under jeu de taquin.

The proof goes through reading words. The reading word lists the cells from the bottom row to the
top row, each row from left to right; so in a standard tableau, `k + 1` lies in a strictly lower
row than `k` if and only if `k + 1` is read before `k`, that is, if and only if the letters `k`,
`k + 1` of the reading word, in their order, are `k + 1, k`. An elementary Knuth move exchanges
two adjacent letters `a < c` with `c - a ≥ 2`, so it does not change the subword formed by the
letters `k`, `k + 1`. Jeu de taquin equivalent tableaux have Knuth equivalent reading words
(Lemma A1.2.3), hence the same descent set.

## Main results

* `EnumerativeCombinatorics.filter_eq_of_knuthEquiv`: Knuth equivalent words have the
  same subword of the letters `k`, `k + 1`.
* `EnumerativeCombinatorics.add_one_mem_skewSytDescentSet_iff`: `k + 1` is a descent of a
  standard skew tableau if and only if its reading word reads `k + 1` before `k`.
* `EnumerativeCombinatorics.skewSytDescentSet_eq_of_jdtEquiv`: the descent set is
  invariant under jeu de taquin.

## References

* [R. P. Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### Lists of cells in reading order -/

/-- A list in reading order whose members are exactly two cells `c`, `d`, with `c` read before
`d`, is `[c, d]`. -/
theorem eq_pair_of_pairwise {l : List (ℕ × ℕ)} {c d : ℕ × ℕ} (hl : l.Pairwise ReadsBefore)
    (hmem : ∀ x, x ∈ l ↔ x = c ∨ x = d) (hcd : ReadsBefore c d) : l = [c, d] := by
  have hne : c ≠ d := fun h => ReadsBefore.irrefl c (h ▸ hcd)
  rcases l with _ | ⟨x, l'⟩
  · simpa using (hmem c).2 (Or.inl rfl)
  rw [List.pairwise_cons] at hl
  have hx : x = c := by
    rcases (hmem x).1 List.mem_cons_self with h | h
    · exact h
    · exfalso
      rcases List.mem_cons.1 ((hmem c).2 (Or.inl rfl)) with h' | h'
      · exact hne (h'.trans h)
      · have := hl.1 c h'
        rw [h] at this
        exact hcd.asymm this
  subst hx
  have hmem' : ∀ y, y ∈ l' ↔ y = d := by
    intro y
    constructor
    · intro hy
      rcases (hmem y).1 (List.mem_cons_of_mem _ hy) with h | h
      · subst h
        exact absurd (hl.1 _ hy) (ReadsBefore.irrefl _)
      · exact h
    · rintro rfl
      rcases List.mem_cons.1 ((hmem y).2 (Or.inr rfl)) with h | h
      · exact absurd h.symm hne
      · exact h
  have hl' := hl.2
  rcases l' with _ | ⟨y, l''⟩
  · simpa using (hmem' d).2 rfl
  rw [List.pairwise_cons] at hl'
  have hy : y = d := (hmem' y).1 List.mem_cons_self
  subst hy
  have hl'' : l'' = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => by
    have hz' := (hmem' z).1 (List.mem_cons_of_mem _ hz)
    subst hz'
    exact ReadsBefore.irrefl _ (hl'.1 _ hz)
  rw [hl'']

/-! ### The letters `k`, `k + 1` of a word under Knuth moves -/

/-- The subword of `w` formed by its letters `k` and `k + 1`. -/
def pairSubword (k : ℕ) (w : List ℕ) : List ℕ :=
  w.filter fun x => x = k ∨ x = k + 1

/-- Swapping two adjacent letters `c`, `a` with `a + 2 ≤ c` does not change the subword of the
letters `k`, `k + 1`. -/
theorem pairSubword_swap (k : ℕ) (x y : List ℕ) {a c : ℕ} (h : a + 2 ≤ c) :
    pairSubword k (x ++ [c, a] ++ y) = pairSubword k (x ++ [a, c] ++ y) := by
  simp only [pairSubword, List.filter_append, List.filter_cons, List.filter_nil]
  grind

/-- An elementary Knuth move does not change the subword of the letters `k`, `k + 1`. -/
theorem pairSubword_eq_of_knuthMove (k : ℕ) {u v : List ℕ} (h : KnuthMove u v) :
    pairSubword k u = pairSubword k v := by
  obtain ⟨x, y, a, b, c, hab, hbc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · simpa using pairSubword_swap k (x ++ [b]) y (a := a) (c := c) (by omega)
  · simpa using (pairSubword_swap k x (b :: y) (a := a) (c := c) (by omega)).symm

/-- Knuth equivalent words have the same subword of the letters `k`, `k + 1`. -/
theorem filter_eq_of_knuthEquiv (k : ℕ) {u v : List ℕ} (h : KnuthEquiv u v) :
    pairSubword k u = pairSubword k v := by
  induction h with
  | rel u v h => exact pairSubword_eq_of_knuthMove k h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Standard skew tableaux as fillings -/

section Standard

variable {lam mu : YoungDiagram}

/-- The subword of the letters `k`, `k + 1` of the reading word of a filling is the list of the
entries of its cells holding `k` or `k + 1`, in reading order. -/
theorem pairSubword_readingWord (F : SkewFilling) (k : ℕ) :
    pairSubword k F.readingWord =
      ((cellsInReadingOrder F.cells).filter fun c => F.entry c = k ∨ F.entry c = k + 1).map
        F.entry := by
  rw [readingWord_eq_map, pairSubword, List.filter_map]
  rfl

/-- In a standard tableau, a cell `c` with a smaller entry than a cell `d` in no higher row is
read before `d`. -/
theorem readsBefore_of_entry_lt (T : SkewStandardYoungTableau lam mu) {c d : ℕ × ℕ}
    (hc : c ∈ lam.cells \ mu.cells) (hd : d ∈ lam.cells \ mu.cells)
    (hlt : T.1 c.1 c.2 < T.1 d.1 d.2) (hcd : ¬ c.1 < d.1) : ReadsBefore c d := by
  rcases lt_trichotomy c.1 d.1 with h | h | h
  · exact absurd h hcd
  · refine Or.inr ⟨h, ?_⟩
    rcases lt_trichotomy c.2 d.2 with h' | h' | h'
    · exact h'
    · obtain rfl : c = d := Prod.ext h h'
      omega
    · have : T.1 c.1 d.2 ≤ T.1 c.1 c.2 := T.1.row_weak' h' (Finset.mem_sdiff.1 hc).1
        (h ▸ (Finset.mem_sdiff.1 hd).2)
      rw [← h] at hlt
      omega
  · exact Or.inl h

/-- The reading-word form of a descent (p. 431): `k + 1` (the book's `k + 2`) is a descent of a
standard tableau `T` of shape `λ/μ` if and only if the letters `k`, `k + 1` of its reading word,
in their order, are `k + 1, k`. -/
theorem add_one_mem_skewSytDescentSet_iff (T : SkewStandardYoungTableau lam mu) (k : ℕ) :
    k + 1 ∈ skewSytDescentSet T ↔
      pairSubword k (SkewFilling.ofSkewSSYT T.1).readingWord = [k + 1, k] := by
  set F := SkewFilling.ofSkewSSYT T.1 with hF
  set N := (lam.cells \ mu.cells).card
  rw [pairSubword_readingWord]
  -- the cells holding `k` or `k + 1`, in reading order
  set L := (cellsInReadingOrder F.cells).filter fun c => F.entry c = k ∨ F.entry c = k + 1 with hL
  have hLpw : L.Pairwise ReadsBefore := (pairwise_cellsInReadingOrder F.cells).filter _
  have hmemL : ∀ x, x ∈ L ↔ x ∈ lam.cells \ mu.cells ∧ (T.1 x.1 x.2 = k ∨ T.1 x.1 x.2 = k + 1) := by
    intro x
    rw [hL, List.mem_filter, mem_cellsInReadingOrder, decide_eq_true_eq, hF, ofSkewSSYT_cells]
    exact and_congr_right fun hx => by rw [ofSkewSSYT_entry _ hx]
  -- if both letters occur, `L` consists of the two cells holding them
  have hpair : ∀ c ∈ lam.cells \ mu.cells, ∀ d ∈ lam.cells \ mu.cells,
      T.1 c.1 c.2 = k → T.1 d.1 d.2 = k + 1 → ∀ x, x ∈ L ↔ x = c ∨ x = d := by
    intro c hc d hd hck hdk x
    rw [hmemL]
    constructor
    · rintro ⟨hx, hx' | hx'⟩
      · exact Or.inl (eq_of_entry_eq T hx hc (hx'.trans hck.symm))
      · exact Or.inr (eq_of_entry_eq T hx hd (hx'.trans hdk.symm))
    · rintro (rfl | rfl)
      · exact ⟨hc, Or.inl hck⟩
      · exact ⟨hd, Or.inr hdk⟩
  have hentry : ∀ x ∈ lam.cells \ mu.cells, F.entry x = T.1 x.1 x.2 := fun x hx =>
    ofSkewSSYT_entry _ hx
  simp only [skewSytDescentSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, -, c, hc, d, hd, hck, hdk, hcd⟩
    have hck' : T.1 c.1 c.2 = k := by omega
    rw [eq_pair_of_pairwise hLpw (fun x => (hpair c hc d hd hck' hdk x).trans or_comm)
      (Or.inl hcd)]
    simp [hentry c hc, hentry d hd, hck', hdk]
  · intro hw
    obtain ⟨d, hdL, hdk⟩ := List.mem_map.1 (show k + 1 ∈ L.map F.entry by simp [hw])
    have hd := ((hmemL d).1 hdL).1
    rw [hentry d hd] at hdk
    have hkN : k + 1 < N := hdk ▸ T.entry_lt hd
    -- some cell `c` holds `k`
    obtain ⟨c, hc, hck⟩ : ∃ c ∈ lam.cells \ mu.cells, T.1 c.1 c.2 = k := by
      have h := T.2 k
      rw [onesExp_apply, if_pos (by omega)] at h
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (h ▸ Nat.one_pos)
      exact ⟨c, (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2⟩
    refine ⟨hkN, by omega, c, hc, d, hd, by omega, hdk, ?_⟩
    -- otherwise `c` (holding `k`) is read before `d` (holding `k + 1`)
    by_contra hcd
    rw [eq_pair_of_pairwise hLpw (hpair c hc d hd hck hdk)
      (readsBefore_of_entry_lt T hc hd (by omega) hcd)] at hw
    simp [hentry c hc, hentry d hd, hck, hdk] at hw

/-- `0` is never a descent: descents are `1`-based. -/
theorem zero_not_mem_skewSytDescentSet (T : SkewStandardYoungTableau lam mu) :
    0 ∉ skewSytDescentSet T := by
  simp [skewSytDescentSet]

end Standard

/-- p. 431: a jeu de taquin slide never changes the relative position of the entries `k` and
`k + 1`, so the descent set of a standard skew tableau is invariant under jeu de taquin: if the
standard tableaux `S` of shape `λ/μ` and `T` of shape `λ'/μ'` (the shapes may differ) are jeu de
taquin equivalent, then `D(S) = D(T)`. The intermediate fillings of the sequence of slides need not
come from standard tableaux of any pair of shapes. (Entries are `0`-based, the book's entries
shifted by one; descent sets are `1`-based, as in Chapter 7.) -/
@[enumerative_combinatorics "lem_7A1_3_p431_descent_jdt"]
theorem skewSytDescentSet_eq_of_jdtEquiv {lam mu lam' mu' : YoungDiagram}
    (S : SkewStandardYoungTableau lam mu) (T : SkewStandardYoungTableau lam' mu')
    (h : JdtEquiv (SkewFilling.ofSkewSSYT S.1) (SkewFilling.ofSkewSSYT T.1)) :
    skewSytDescentSet S = skewSytDescentSet T := by
  have hK := knuthEquiv_readingWord_of_jdtEquiv (isTableau_ofSkewSSYT S) h
  ext i
  rcases i with _ | k
  · simp only [zero_not_mem_skewSytDescentSet]
  · rw [add_one_mem_skewSytDescentSet_iff, add_one_mem_skewSytDescentSet_iff,
      filter_eq_of_knuthEquiv k hK]

end

end EnumerativeCombinatorics
