/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.RowInsertion
public import EnumerativeCombinatorics.YoungTableau.RowList
public import EnumerativeCombinatorics.YoungTableau.RSK.TwoLineArray
public import EnumerativeCombinatorics.YoungTableau.InversionPoset

/-!
# RSK produces a pair of semistandard tableaux of the same shape

## RSK produces a pair of semistandard tableaux of the right type

Part (a) of the proof of Theorem 7.11.5 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 320: running RSK on a lexicographically sorted two-line array gives a
pair `(P, Q)` of semistandard Young tableaux of the same shape. The `P`-tableau is semistandard
by Corollary 7.11.3; the `Q`-tableau is, because the top entries arrive in weakly increasing
order and equal top entries are placed strictly left to right (Lemma 7.11.2).

We also prove the counting behind (7.41) and (7.42): the entries of `P` are the bottom line of
the array and those of `Q` the top line, counted with multiplicity.

### Main results

* `exists_rskList_eq_ssytRows`: RSK of a sorted two-line array is a
  pair of SSYT of the same shape.
* `perm_flatten_rskList`: the entries of the RSK pair are the
  bottom and the top line of the array.

### References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]

## Where consecutive RSK steps add their cells

A fact from the proof of Theorem 7.11.5 in Stanley, *Enumerative Combinatorics* Vol. 2, p. 320:
if `k < j`, the cell added by `(P ← j) ← k` lies weakly left of the cell added by `P ← j`; and
one step of RSK on the first component.

### Main results

* `newCell_rowInsert_snd_le`
* `EnumerativeCombinatorics.rskList_take_succ_fst`

### References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

/-! ### RSK one step at a time -/

/-- RSK of the empty array. -/
theorem rskList_nil : rskList [] = ([], []) := rfl

/-- The empty diagram has no rows. -/
theorem ssytRows_bot (T : SemistandardYoungTableau (⊥ : YoungDiagram)) : ssytRows T = [] := by
  have h : (⊥ : YoungDiagram).colLen 0 = 0 := by
    by_contra h
    have : ((0 : ℕ), (0 : ℕ)) ∈ (⊥ : YoungDiagram) :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h)
    simp at this
  simp [ssytRows, YoungDiagram.rowLens, h]

/-- The `P`-tableau of RSK is a semistandard tableau (Corollary 7.11.3, iterated). -/
theorem exists_rskList_fst_eq (w : List (ℕ × ℕ)) :
    ∃ (μ : YoungDiagram) (P : SemistandardYoungTableau μ), (rskList w).1 = ssytRows P := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨⊥, SemistandardYoungTableau.highestWeight ⊥, (ssytRows_bot _).symm⟩
  | append_singleton w x ih =>
    obtain ⟨μ, P, hP⟩ := ih
    obtain ⟨ν, P', hP'⟩ := exists_rowInsert_ssytRows_eq P x.2
    exact ⟨ν, P', by rw [rskList_append_singleton, hP, hP']⟩

/-! ### Insertion paths -/

/-- The `n`-th position of an insertion path started in row `i` lies in row `i + n`. -/
theorem fst_getElem_insertionPathFromBy (lt : ℕ → ℕ → Bool) :
    ∀ (i : ℕ) (R : List (List ℕ)) (k n : ℕ) (h : n < (insertionPathFromBy lt i R k).length),
      ((insertionPathFromBy lt i R k)[n]).1 = i + n
  | i, [], k, n, h => by
    simp only [insertionPathFromBy, List.length_singleton, Nat.lt_one_iff] at h
    subst h
    simp [insertionPathFromBy]
  | i, r :: rs, k, n, h => by
    rcases hb : rowBumpBy lt r k with ⟨r', _ | b⟩
    · simp only [insertionPathFromBy, hb, List.length_singleton, Nat.lt_one_iff] at h ⊢
      subst h
      simp
    · simp only [insertionPathFromBy, hb, List.length_cons] at h ⊢
      cases n with
      | zero => simp
      | succ m =>
        simp only [List.getElem_cons_succ]
        rw [fst_getElem_insertionPathFromBy lt (i + 1) rs b m (by omega)]
        omega

/-- The `n`-th position of `I(R ← k)` is `(n, s)` for some column `s`. -/
theorem mem_insertionPath_getElem (R : List (List ℕ)) (k n : ℕ)
    (h : n < (insertionPath R k).length) :
    (n, ((insertionPath R k)[n]).2) ∈ insertionPath R k := by
  convert List.getElem_mem h
  exact ((fst_getElem_insertionPathFromBy rskLt 0 R k n h).trans (zero_add n)).symm

/-- The insertion path has positive length. -/
theorem length_insertionPath_pos (R : List (List ℕ)) (k : ℕ) :
    0 < (insertionPath R k).length :=
  List.length_pos_iff.mpr (insertionPathFromBy_ne_nil rskLt 0 R k)

/-- The added cell is the last position of the insertion path. -/
theorem newCell_eq_getElem (R : List (List ℕ)) (k : ℕ) :
    newCell R k = (insertionPath R k)[(insertionPath R k).length - 1]'(by
      have := length_insertionPath_pos R k; omega) := by
  have h := length_insertionPath_pos R k
  change (insertionPath R k).getLast?.getD (0, 0) = _
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  rfl

/-- Along an insertion path the column weakly decreases (Lemma 7.11.2(a), iterated). -/
theorem snd_getElem_insertionPath_antitone {μ : YoungDiagram} (P : SemistandardYoungTableau μ)
    (k a : ℕ) : ∀ (m : ℕ) (h : a + m < (insertionPath (ssytRows P) k).length),
      ((insertionPath (ssytRows P) k)[a + m]).2 ≤
        ((insertionPath (ssytRows P) k)[a]'(by omega)).2
  | 0, _ => le_rfl
  | m + 1, h => by
    refine le_trans ?_ (snd_getElem_insertionPath_antitone P k a m (by omega))
    have h1 := mem_insertionPath_getElem (ssytRows P) k (a + m) (by omega)
    have h2 := mem_insertionPath_getElem (ssytRows P) k (a + m + 1) h
    exact le_of_mem_insertionPath_succ P k (a + m) _ _ h1 h2

/-- The combinatorial core of `newCell_snd_lt_newCell_rowInsert`: if a path `I₁` is no longer
than a path `I₀`, lies strictly to its right row by row, and `I₀` moves weakly left, then the
last cell of `I₁` is strictly to the right of the last cell of `I₀`. -/
theorem lastCol_lt (I₀ I₁ : List (ℕ × ℕ)) (h₁ : 0 < I₁.length) (hlen : I₁.length ≤ I₀.length)
    (hright : ∀ r s t, (r, s) ∈ I₀ → (r, t) ∈ I₁ → s < t)
    (hm₀ : ∀ n (h : n < I₀.length), (n, (I₀[n]).2) ∈ I₀)
    (hm₁ : ∀ n (h : n < I₁.length), (n, (I₁[n]).2) ∈ I₁)
    (hanti : ∀ a m (h : a + m < I₀.length), (I₀[a + m]).2 ≤ (I₀[a]'(by omega)).2) :
    (I₀[I₀.length - 1]'(by omega)).2 < (I₁[I₁.length - 1]'(by omega)).2 := by
  have hst := hright (I₁.length - 1) _ _ (hm₀ (I₁.length - 1) (by omega))
    (hm₁ (I₁.length - 1) (by omega))
  have ha := hanti (I₁.length - 1) (I₀.length - I₁.length) (by omega)
  have e : I₁.length - 1 + (I₀.length - I₁.length) = I₀.length - 1 := by omega
  simp only [e] at ha
  exact ha.trans_lt hst

/-- Equal-or-larger entries are inserted strictly to the right (from Lemma 7.11.2): if `j ≤ k`,
the cell added by `(P ← j) ← k` lies in a column strictly to the right of the cell added by
`P ← j`. -/
theorem newCell_snd_lt_newCell_rowInsert {μ : YoungDiagram} (P : SemistandardYoungTableau μ)
    {j k : ℕ} (hjk : j ≤ k) :
    (newCell (ssytRows P) j).2 < (newCell (rowInsert (ssytRows P) j) k).2 := by
  obtain ⟨hright, hlen⟩ := insertionPath_rowInsert_right_and_length_le P hjk
  rw [newCell_eq_getElem, newCell_eq_getElem]
  exact lastCol_lt _ _ (length_insertionPath_pos _ _) hlen hright
    (mem_insertionPath_getElem _ j) (mem_insertionPath_getElem _ k)
    (snd_getElem_insertionPath_antitone P j)

/-! ### Adding a cell to the `Q`-tableau -/

/-- `Q` with the entry `y` written in a new cell `c`, as a tableau of shape `ν = μ ∪ {c}`;
this is semistandard when `y` is at least every entry of `Q` and exceeds every entry of `Q` in
the column of `c`. -/
def addCell {μ ν : YoungDiagram} (Q : SemistandardYoungTableau μ) {c : ℕ × ℕ} (hc : c ∉ μ)
    (hν : ν.cells = insert c μ.cells) (y : ℕ) (hle : ∀ d ∈ μ, Q d.1 d.2 ≤ y)
    (hlt : ∀ d ∈ μ, d.2 = c.2 → Q d.1 d.2 < y) : SemistandardYoungTableau ν where
  entry i j := if (i, j) = c then y else Q i j
  row_weak' := by
    intro i j₁ j₂ hj hmem
    have hmem' : ∀ x, x ∈ ν ↔ x = c ∨ x ∈ μ := fun _ => mem_iff_of_cells_eq_insert hν
    have h₁ : (i, j₁) ∈ ν := ν.up_left_mem le_rfl hj.le hmem
    by_cases h₂ : (i, j₂) = c
    · have hne : (i, j₁) ≠ c := by
        rw [← h₂]
        simp [hj.ne]
      have : (i, j₁) ∈ μ := ((hmem' _).mp h₁).resolve_left hne
      simp only [h₂, hne, if_true, if_false]
      exact hle _ this
    · have hμ : (i, j₂) ∈ μ := ((hmem' _).mp hmem).resolve_left h₂
      have hμ₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le hμ
      have hne : (i, j₁) ≠ c := fun h => hc (h ▸ hμ₁)
      simp only [h₂, hne, if_false]
      exact Q.row_weak hj hμ
  col_strict' := by
    intro i₁ i₂ j hi hmem
    have hmem' : ∀ x, x ∈ ν ↔ x = c ∨ x ∈ μ := fun _ => mem_iff_of_cells_eq_insert hν
    have h₁ : (i₁, j) ∈ ν := ν.up_left_mem hi.le le_rfl hmem
    by_cases h₂ : (i₂, j) = c
    · have hne : (i₁, j) ≠ c := by
        rw [← h₂]
        simp [hi.ne]
      have : (i₁, j) ∈ μ := ((hmem' _).mp h₁).resolve_left hne
      simp only [h₂, hne, if_true, if_false]
      exact hlt _ this (by rw [← h₂])
    · have hμ : (i₂, j) ∈ μ := ((hmem' _).mp hmem).resolve_left h₂
      have hμ₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hμ
      have hne : (i₁, j) ≠ c := fun h => hc (h ▸ hμ₁)
      simp only [h₂, hne, if_false]
      exact Q.col_strict hi hμ
  zeros' := by
    intro i j hnot
    have hne : (i, j) ≠ c := by
      rintro rfl
      exact hnot (by rw [← YoungDiagram.mem_cells, hν]; exact Finset.mem_insert_self _ _)
    have hμ : (i, j) ∉ μ := fun h =>
      hnot (by rw [← YoungDiagram.mem_cells, hν]; exact Finset.mem_insert_of_mem h)
    simp only [hne, if_false]
    exact Q.zeros hμ

/-- `addCell Q hc hν y hle hlt` is `y` at the new cell `c` and agrees with `Q` elsewhere. -/
theorem addCell_apply {μ ν : YoungDiagram} (Q : SemistandardYoungTableau μ) {c : ℕ × ℕ}
    (hc : c ∉ μ) (hν : ν.cells = insert c μ.cells) (y : ℕ) (hle : ∀ d ∈ μ, Q d.1 d.2 ≤ y)
    (hlt : ∀ d ∈ μ, d.2 = c.2 → Q d.1 d.2 < y) (i j : ℕ) :
    addCell Q hc hν y hle hlt i j = if (i, j) = c then y else Q i j := rfl

end

/-- RSK of a lexicographically sorted two-line array is a pair of SSYT of the same shape `μ`,
`|μ|` the length of the array (part (a) of the proof of Theorem 7.11.5, p. 320); moreover the
cell `c` added at the last step carries the last top entry `i_m` in `Q`, every entry of `Q` is at
most `i_m`, and every entry `i_m` of `Q` lies in a column at most that of `c`. -/
@[enumerative_combinatorics "lem_7_11_p320_rskList_ssyt"]
theorem exists_rskList_eq_ssytRows (w : List (ℕ × ℕ))
    (hw : w.Pairwise (fun p q => toLex p ≤ toLex q)) :
    ∃ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ), μ.cells.card = w.length ∧
      rskList w = (ssytRows P, ssytRows Q) ∧
      ∀ hne : w ≠ [],
        newCell (rskList w.dropLast).1 (w.getLast hne).2 ∈ μ ∧
        Q (newCell (rskList w.dropLast).1 (w.getLast hne).2).1
          (newCell (rskList w.dropLast).1 (w.getLast hne).2).2 = (w.getLast hne).1 ∧
        (∀ d ∈ μ, Q d.1 d.2 ≤ (w.getLast hne).1) ∧
        ∀ d ∈ μ, Q d.1 d.2 = (w.getLast hne).1 →
          d.2 ≤ (newCell (rskList w.dropLast).1 (w.getLast hne).2).2 := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨⊥, SemistandardYoungTableau.highestWeight ⊥, SemistandardYoungTableau.highestWeight ⊥,
      by simp, by simp [ssytRows_bot, rskList_nil], fun h => absurd rfl h⟩
  | append_singleton w x ih =>
    rw [List.pairwise_append] at hw
    obtain ⟨hw, -, hwx⟩ := hw
    obtain ⟨μ, P, Q, hcard, hPQ, hlast⟩ := ih hw
    obtain ⟨ν, P', hP'⟩ := exists_rowInsert_ssytRows_eq P x.2
    obtain ⟨hc, hν⟩ := rowInsert_shape P P' x.2 hP'
    set c := newCell (ssytRows P) x.2 with hcdef
    have key : ∀ d ∈ μ, Q d.1 d.2 ≤ x.1 ∧ (Q d.1 d.2 = x.1 → d.2 < c.2) := by
      intro d hd
      by_cases hne : w = []
      · subst hne
        simp only [List.length_nil, Finset.card_eq_zero] at hcard
        exact absurd ((YoungDiagram.mem_cells _).mpr hd) (by simp [hcard])
      obtain ⟨-, -, hle, hcol⟩ := hlast hne
      set y := w.getLast hne with hy
      have hyx := hwx y (List.getLast_mem hne) x (List.mem_singleton_self x)
      rw [Prod.Lex.toLex_le_toLex] at hyx
      have hy1 : y.1 ≤ x.1 := by rcases hyx with h | h <;> omega
      refine ⟨(hle d hd).trans hy1, fun hQ => ?_⟩
      have hyx' : y.1 = x.1 := le_antisymm hy1 (hQ ▸ hle d hd)
      have hy2 : y.2 ≤ x.2 := by rcases hyx with h | h <;> omega
      obtain ⟨μ₀, P₀, hP₀⟩ := exists_rskList_fst_eq w.dropLast
      have hw' : w = w.dropLast ++ [y] := (List.dropLast_append_getLast hne).symm
      have hPeq : ssytRows P = rowInsert (ssytRows P₀) y.2 := by
        have h1 : (rskList w).1 = ssytRows P := by rw [hPQ]
        rw [← hP₀, ← h1]
        conv_lhs => rw [hw']
        rw [rskList_append_singleton]
      have hlt := newCell_snd_lt_newCell_rowInsert P₀ hy2
      rw [← hPeq, ← hP₀] at hlt
      exact lt_of_le_of_lt (hcol d hd (hQ.trans hyx'.symm)) hlt
    have hle : ∀ d ∈ μ, Q d.1 d.2 ≤ x.1 := fun d hd => (key d hd).1
    have hlt : ∀ d ∈ μ, d.2 = c.2 → Q d.1 d.2 < x.1 := fun d hd hdc =>
      lt_of_le_of_ne (key d hd).1 fun h => (key d hd).2 h |>.ne hdc
    have hmem' : ∀ z, z ∈ ν ↔ z = c ∨ z ∈ μ := fun _ => mem_iff_of_cells_eq_insert hν
    refine ⟨ν, P', addCell Q hc hν x.1 hle hlt, ?_, ?_, ?_⟩
    · rw [hν, Finset.card_insert_of_notMem (by simpa using hc), hcard, List.length_append,
        List.length_singleton]
    · rw [rskList_append_singleton, hPQ, hP']
      refine Prod.ext rfl ?_
      exact appendAtRow_ssytRows Q (r := c.1) (s := c.2) hc hν x.1
    · intro hne
      simp only [List.dropLast_concat, List.getLast_append_singleton, hPQ, ← hcdef]
      refine ⟨(hmem' c).mpr (Or.inl rfl), by simp [addCell_apply], ?_, ?_⟩
      · intro d hd
        rw [addCell_apply]
        split_ifs with h
        · exact le_rfl
        · exact hle d (((hmem' d).mp hd).resolve_left h)
      · intro d hd hQ
        rw [addCell_apply] at hQ
        split_ifs at hQ with h
        · rw [← h]
        · exact ((key d (((hmem' d).mp hd).resolve_left h)).2 hQ).le

section

/-! ### Entries of the RSK tableaux -/

/-- Bumping `k` into a row permutes `k` and the row into the new row and the bumped entry. -/
theorem perm_rowBumpBy (lt : ℕ → ℕ → Bool) :
    ∀ (r : List ℕ) (k : ℕ),
      ((rowBumpBy lt r k).1 ++ (rowBumpBy lt r k).2.toList).Perm (k :: r)
  | [], k => by simp [rowBumpBy]
  | a :: r, k => by
    by_cases h : lt k a = true
    · simp only [rowBumpBy, h, if_true, Option.toList_some, List.cons_append]
      exact (List.perm_append_singleton a r).cons k
    · simp only [rowBumpBy, h, Bool.false_eq_true, if_false, List.cons_append]
      exact ((perm_rowBumpBy lt r k).cons a).trans (List.Perm.swap k a r)

/-- Row insertion adds `k` to the entries: `(R ← k).flatten ~ k :: R.flatten`. -/
theorem perm_flatten_rowInsertBy (lt : ℕ → ℕ → Bool) :
    ∀ (R : List (List ℕ)) (k : ℕ), (rowInsertBy lt R k).flatten.Perm (k :: R.flatten)
  | [], k => by simp [rowInsertBy]
  | r :: rs, k => by
    have hb := perm_rowBumpBy lt r k
    rcases hrb : rowBumpBy lt r k with ⟨r', _ | b⟩
    · simp only [hrb, Option.toList_none, List.append_nil] at hb
      simp only [rowInsertBy, hrb, List.flatten_cons]
      exact hb.append_right _
    · simp only [hrb, Option.toList_some] at hb
      simp only [rowInsertBy, hrb, List.flatten_cons]
      calc (r' ++ (rowInsertBy lt rs b).flatten).Perm (r' ++ b :: rs.flatten) :=
            (perm_flatten_rowInsertBy lt rs b).append_left r'
        _ = (r' ++ [b]) ++ rs.flatten := by simp
        List.Perm _ ((k :: r) ++ rs.flatten) := hb.append_right _
        _ = k :: (r ++ rs.flatten) := rfl

/-- Appending `i` to a row adds `i` to the entries. -/
theorem perm_flatten_appendAtRow :
    ∀ (R : List (List ℕ)) (r i : ℕ), (appendAtRow R r i).flatten.Perm (i :: R.flatten)
  | [], _, i => by simp [appendAtRow]
  | a :: rs, 0, i => by
    simp only [appendAtRow, List.flatten_cons, List.append_assoc, List.singleton_append]
    exact List.perm_middle
  | a :: rs, n + 1, i => by
    simp only [appendAtRow, List.flatten_cons]
    exact ((perm_flatten_appendAtRow rs n i).append_left a).trans List.perm_middle

/-- The entries of the RSK tableaux of `w` are the bottom and top lines of `w`. -/
theorem perm_flatten_rskList (w : List (ℕ × ℕ)) :
    (rskList w).1.flatten.Perm (w.map Prod.snd) ∧
      (rskList w).2.flatten.Perm (w.map Prod.fst) := by
  induction w using List.reverseRecOn with
  | nil => simp [rskList_nil]
  | append_singleton w x ih =>
    rw [rskList_append_singleton, List.map_append, List.map_append]
    refine ⟨?_, ?_⟩
    · exact ((perm_flatten_rowInsertBy rskLt _ x.2).trans (ih.1.cons _)).trans
        (List.perm_append_singleton _ _).symm
    · exact ((perm_flatten_appendAtRow _ _ x.1).trans (ih.2.cons _)).trans
        (List.perm_append_singleton _ _).symm

/-- The cells of `μ`, row by row. -/
def cellList (μ : YoungDiagram) : List (ℕ × ℕ) :=
  (List.range (μ.colLen 0)).flatMap fun i => (List.range (μ.rowLen i)).map (Prod.mk i)

/-- A pair lies in `cellList μ` exactly when it is a cell of `μ`. -/
theorem mem_cellList {μ : YoungDiagram} (c : ℕ × ℕ) : c ∈ cellList μ ↔ c ∈ μ := by
  obtain ⟨i, b⟩ := c
  simp only [cellList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', -, b', hb', rfl, rfl⟩
    exact YoungDiagram.mem_iff_lt_rowLen.mpr hb'
  · intro h
    refine ⟨i, YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le b) h), b,
      YoungDiagram.mem_iff_lt_rowLen.mp h, rfl, rfl⟩

/-- `cellList μ` has no repeated cells. -/
theorem nodup_cellList (μ : YoungDiagram) : (cellList μ).Nodup := by
  rw [cellList, List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range).map (Prod.mk_right_injective i), ?_⟩
  refine (List.pairwise_lt_range).imp fun {a b} hab => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
  exact hab.ne (Prod.mk.inj h).1.symm

/-- Concatenating the rows of `T` lists its entries in the order of `cellList μ`. -/
theorem flatten_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    (ssytRows T).flatten = (cellList μ).map fun c => T c.1 c.2 := by
  have : ssytRows T =
      (List.range (μ.colLen 0)).map fun i => (List.range (μ.rowLen i)).map (T i) := by
    refine List.ext_getElem (by simp [ssytRows, YoungDiagram.rowLens]) fun n h₁ h₂ => ?_
    simp [ssytRows, YoungDiagram.rowLens]
  rw [this, cellList, List.map_flatMap, List.flatten_eq_flatMap, List.flatMap_map]
  simp [Function.comp_def]

/-- The type of a tableau counts the entries of its row list. -/
theorem count_flatten_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (k : ℕ) :
    (ssytRows T).flatten.count k = tabContent T k := by
  have hval : (μ.cells.val : Multiset (ℕ × ℕ)) = (cellList μ : Multiset (ℕ × ℕ)) := by
    have : μ.cells = (cellList μ).toFinset := by
      ext c; simp [mem_cellList]
    rw [this, List.toFinset_val, (nodup_cellList μ).dedup]
  rw [flatten_ssytRows, ← Multiset.coe_count, ← Multiset.map_coe, ← hval, Multiset.count_map,
    tabContent, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

/-- The bottom and top lines of `w_A` count the column and row sums of `A`. -/
theorem count_map_twoLineArray (A : ℕ × ℕ →₀ ℕ) (j : ℕ) :
    ((twoLineArray A).map Prod.snd).count j = colSums A j ∧
      ((twoLineArray A).map Prod.fst).count j = rowSums A j := by
  have h : ((twoLineArray A : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = A.toMultiset := by
    rw [twoLineArray, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
    exact Multiset.map_id' _
  constructor
  · rw [← Multiset.coe_count, ← Multiset.map_coe, h, Finsupp.toMultiset_map,
      Finsupp.count_toMultiset, colSums]
  · rw [← Multiset.coe_count, ← Multiset.map_coe, h, Finsupp.toMultiset_map,
      Finsupp.count_toMultiset, rowSums]

end

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-! ### The targets -/

/-- Inserting a smaller entry adds a cell weakly to the left (p. 320): if `k < j`, the cell added
by `(P ← j) ← k` lies in a column at most that of the cell added by `P ← j`. -/
@[enumerative_combinatorics "lem_7_11_p320_newCell_col_le"]
theorem newCell_rowInsert_snd_le {μ : YoungDiagram} (P : SemistandardYoungTableau μ) {j k : ℕ}
    (hkj : k < j) :
    (newCell (rowInsert (ssytRows P) j) k).2 ≤ (newCell (ssytRows P) j).2 :=
  lastCell_rowInsert_snd_le (ssytRows P)
    ((isSSYTRows_ssytRows P).pairwise.imp fun h => h.1) 0 j k hkj

/-- The first component of `rskList` of `w.take (t + 1)` is that of `w.take t` with `w[t].2`
row-inserted. -/
theorem rskList_take_succ_fst (w : List (ℕ × ℕ)) (t : ℕ) (ht : t < w.length) :
    (rskList (w.take (t + 1))).1 = rowInsert (rskList (w.take t)).1 (w[t]'ht).2 := by
  simp only [rskList, rskListBy]
  rw [List.take_add_one,List.getElem?_eq_getElem ht, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  rfl

end EnumerativeCombinatorics
