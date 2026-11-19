/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.DualRSK.Insertion

/-!
# Row insertion (Section 7.11)

Section 7.11 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 316-318: row
insertion `P ← k` of an entry into a semistandard Young tableau, its insertion path `I(P ← k)`
(Lemma 7.11.2), and the fact that `P ← k` is again a semistandard tableau whose shape is that of
`P` plus one cell (Corollary 7.11.3).

Row insertion runs on tableaux given by their rows (`rowInsert` on `List (List ℕ)`, defined in
`EnumerativeCombinatorics.Definitions`); a Mathlib tableau `P` enters through its row list
`ssytRows P`. Positions `(r, s)` are `0`-based (row, column), and an entry `k` is the book's
`k + 1`, so the book's hypothesis `k ≥ 1` disappears.

## Row bumping and one step of RSK

Row insertion and one step of the RSK algorithm (Stanley, *Enumerative Combinatorics* Vol. 2,
Section 7.11, pp. 316-318), on tableaux given by their rows (`List (List ℕ)`, top row first).

The comparison is a parameter of the general `rowBumpBy` and `rskStepBy`: RSK bumps the leftmost
entry `> k` (`rskLt`), the dual RSK* of Section 7.14 the leftmost entry `≥ k` (`rskStarLt`).

### Main definitions

* `rowBump`: bump `k` into one weakly increasing row.
* `rskStep`: one step of RSK.

## Row insertion preserves semistandard tableaux

Row insertion `P ← k` (Stanley, *Enumerative Combinatorics* Vol. 2, Section 7.11, pp. 316-318)
run on row lists. Inserting `k` into a weakly increasing row puts it at position
`bumpPos rskLt r k`, the number of leading entries `≤ k`, and bumps the entry found there, if any.
A row list is that of a semistandard tableau exactly when it satisfies `IsSSYTRows`: nonempty,
weakly increasing rows, each row `RowAbove` the next (not shorter, strictly smaller entries
column by column). Following the book's argument on p. 317, each bump preserves `RowAbove`
with the row below, and the bumped entry enters that row weakly to the left of where it left.

### Main results

* `le_of_mem_insertionPathFromBy`: the insertion path moves weakly to the left
  (Lemma 7.11.2(a)).
* `IsSSYTRows.rowInsertBy`: `P ← k` is again the row list of a semistandard tableau
  (Corollary 7.11.3).
* `exists_getLast?_insertionPathFromBy_rskLt`: the insertion path ends at the end of a row, the
  only row that `P ← k` lengthens.

### Implementation notes

`IsSSYTRows.tableau` turns a row list satisfying `IsSSYTRows` into a Mathlib tableau of shape
`YoungDiagram.ofRowLens` of its row lengths, with row list the given one.

## Comparing two consecutive row insertions

For a row list `P` and entries `j, k`, we compare the insertion path of `P ← j` with that of
`(P ← j) ← k` (Stanley, *Enumerative Combinatorics* Vol. 2, Lemma 7.11.2(b) and p. 320).

### Main results

* `insertionPathFrom_rowInsert_right_and_length_le`: if the rows of
  `P` are weakly increasing and `j ≤ k`, the path of `k` in `P ← j` lies strictly right of the
  path of `j` in `P`, and is not longer.
* `lastCell_rowInsert_snd_le`: if the rows of `P` have weakly
  decreasing lengths and `k < j`, the cell added by `(P ← j) ← k` lies in a column at most that of
  the cell added by `P ← j`.
* `lastCell_snd_lt_rowInsert`: if `P` is the row list of a
  semistandard tableau and `j ≤ k`, the cell added by `(P ← j) ← k` lies in a column strictly
  right of the cell added by `P ← j`.

### Implementation notes

All arguments are by induction on the rows, through the behaviour of `rowBumpBy rskLt` on one
row: `bumpPos rskLt r k` is the position at which `k` is placed in the row `r`.

### References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section RSK

/-- Bump `k` into one weakly increasing row (p. 316). -/
@[enumerative_combinatorics "def_7_11_p316_row_bump"]
def rowBump : List ℕ → ℕ → List ℕ × Option ℕ := rowBumpBy rskLt

/-- One step of RSK. -/
@[enumerative_combinatorics "def_7_11_p318_rsk_step"]
def rskStep : List (List ℕ) × List (List ℕ) → ℕ × ℕ → List (List ℕ) × List (List ℕ) :=
  rskStepBy rskLt

end RSK

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

section

/-- Into the empty row, `k` enters at position `0`. -/
@[simp] lemma bumpPos_nil (k : ℕ) : bumpPos rskLt [] k = 0 := rfl

/-- A head entry `> k` is bumped: the position is `0`. -/
lemma bumpPos_cons_of_lt {a k : ℕ} (r : List ℕ) (h : k < a) : bumpPos rskLt (a :: r) k = 0 := by
  simp [bumpPos, rskLt, h]

/-- A head entry `≤ k` is passed over. -/
lemma bumpPos_cons_of_le {a k : ℕ} (r : List ℕ) (h : a ≤ k) :
    bumpPos rskLt (a :: r) k = bumpPos rskLt r k + 1 := by
  simp [bumpPos, rskLt, Nat.not_lt.mpr h]

/-- Entries before the insertion position are `≤ k`. -/
lemma getElem_le_of_lt_bumpPos {r : List ℕ} {k i : ℕ} (hi : i < bumpPos rskLt r k) :
    r[i]'(lt_of_lt_of_le hi (bumpPos_le_length rskLt r k)) ≤ k := by
  induction r generalizing i with
  | nil => simp at hi
  | cons a r ih =>
    by_cases h : k < a
    · rw [bumpPos_cons_of_lt r h] at hi; omega
    · rw [bumpPos_cons_of_le r (by omega)] at hi
      cases i with
      | zero => simpa using h
      | succ i => simpa using ih (by omega)

/-- The entry at the insertion position, if any, is `> k`: it is the bumped entry. -/
lemma lt_getElem_bumpPos {r : List ℕ} {k : ℕ} (h : bumpPos rskLt r k < r.length) :
    k < r[bumpPos rskLt r k] := by
  induction r with
  | nil => simp at h
  | cons a r ih =>
    by_cases hka : k < a
    · simp only [bumpPos_cons_of_lt r hka]; simpa using hka
    · have e := bumpPos_cons_of_le r (by omega : a ≤ k)
      have h' : bumpPos rskLt r k < r.length := by simp only [List.length_cons] at h; omega
      calc k < r[bumpPos rskLt r k] := ih h'
        _ = (a :: r)[bumpPos rskLt r k + 1] := rfl
        _ = _ := by simp only [e]

/-- The insertion position is at most the index of any entry `> k`. -/
lemma bumpPos_le_of_lt_getElem {r : List ℕ} {k i : ℕ} (hi : i < r.length) (h : k < r[i]) :
    bumpPos rskLt r k ≤ i := by
  by_contra hc
  have := getElem_le_of_lt_bumpPos (r := r) (k := k) (i := i) (by omega)
  omega

/-- `rowBumpBy rskLt` in closed form, in terms of `bumpPos`. -/
lemma rowBumpBy_rskLt_eq (r : List ℕ) (k : ℕ) :
    rowBumpBy rskLt r k = if h : bumpPos rskLt r k < r.length then
      (r.set (bumpPos rskLt r k) k, some r[bumpPos rskLt r k]) else (r ++ [k], none) := by
  induction r with
  | nil => simp [rowBumpBy]
  | cons a r ih =>
    by_cases hka : k < a
    · simp [rowBumpBy, rskLt, hka, bumpPos_cons_of_lt r hka]
    · rw [rowBumpBy, bumpPos_cons_of_le r (by omega)]
      simp only [rskLt, hka, decide_false, Bool.false_eq_true, if_false, ih]
      split_ifs with h1 h2 h2
      · simp
      · simp only [List.length_cons] at h2; omega
      · simp only [List.length_cons] at h2; omega
      · simp

/-- Row insertion when the first row bumps an entry. -/
lemma rowInsertBy_cons_of_lt {r : List ℕ} {k : ℕ} (rs : List (List ℕ))
    (h : bumpPos rskLt r k < r.length) :
    rowInsertBy rskLt (r :: rs) k =
      r.set (bumpPos rskLt r k) k :: rowInsertBy rskLt rs r[bumpPos rskLt r k] := by
  simp only [rowInsertBy, rowBumpBy_rskLt_eq, dif_pos h]

/-- Row insertion when `k` is appended to the first row. -/
lemma rowInsertBy_cons_of_not_lt {r : List ℕ} {k : ℕ} (rs : List (List ℕ))
    (h : ¬ bumpPos rskLt r k < r.length) :
    rowInsertBy rskLt (r :: rs) k = (r ++ [k]) :: rs := by
  simp only [rowInsertBy, rowBumpBy_rskLt_eq, dif_neg h]

/-- The insertion path when the first row bumps an entry. -/
lemma insertionPathFromBy_cons_of_lt {r : List ℕ} {k : ℕ} (i : ℕ) (rs : List (List ℕ))
    (h : bumpPos rskLt r k < r.length) :
    insertionPathFromBy rskLt i (r :: rs) k =
      (i, bumpPos rskLt r k) :: insertionPathFromBy rskLt (i + 1) rs r[bumpPos rskLt r k] := by
  simp only [insertionPathFromBy, rowBumpBy_rskLt_eq, dif_pos h]
  rfl

/-- The insertion path when `k` is appended to the first row. -/
lemma insertionPathFromBy_cons_of_not_lt {r : List ℕ} {k : ℕ} (i : ℕ) (rs : List (List ℕ))
    (h : ¬ bumpPos rskLt r k < r.length) :
    insertionPathFromBy rskLt i (r :: rs) k = [(i, bumpPos rskLt r k)] := by
  simp only [insertionPathFromBy, rowBumpBy_rskLt_eq, dif_neg h]
  rfl

/-- The structure of `L ← k` for any row list `L`: the insertion path ends at row `i + c`
(rows numbered from `i`), in the column just past the end of row `c` of `L`, and inserting
lengthens row `c` by one and leaves the other row lengths alone. -/
lemma exists_getLast?_insertionPathFromBy_rskLt (L : List (List ℕ)) (k i : ℕ) :
    ∃ c ≤ L.length,
      (insertionPathFromBy rskLt i L k).getLast? = some (i + c, (L.getD c []).length) ∧
      ∀ j, ((rowInsertBy rskLt L k).getD j []).length =
        (L.getD j []).length + if j = c then 1 else 0 := by
  induction L generalizing i k with
  | nil =>
    refine ⟨0, le_rfl, by simp [insertionPathFromBy], fun j => ?_⟩
    cases j <;> simp [rowInsertBy]
  | cons r rs ih =>
    by_cases h : bumpPos rskLt r k < r.length
    · obtain ⟨c, hc, hlast, hlen⟩ := ih r[bumpPos rskLt r k] (i + 1)
      refine ⟨c + 1, by simpa using hc, ?_, fun j => ?_⟩
      · rw [insertionPathFromBy_cons_of_lt i rs h, List.getLast?_cons, hlast]
        simp [Nat.add_assoc, Nat.add_comm 1 c]
      · rw [rowInsertBy_cons_of_lt rs h]
        cases j with
        | zero => simp
        | succ j => simpa using hlen j
    · have hp : bumpPos rskLt r k = r.length := le_antisymm (bumpPos_le_length rskLt r k) (by omega)
      refine ⟨0, Nat.zero_le _, ?_, fun j => ?_⟩
      · simp [insertionPathFromBy_cons_of_not_lt i rs h, hp]
      · rw [rowInsertBy_cons_of_not_lt rs h]
        cases j <;> simp

/-- The insertion path with rows numbered from `i` stays in rows `≥ i`. -/
lemma le_fst_of_mem_insertionPathFromBy {L : List (List ℕ)} {k i : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ insertionPathFromBy rskLt i L k) : i ≤ x.1 := by
  induction L generalizing i k with
  | nil => simp [insertionPathFromBy] at hx; simp [hx]
  | cons r rs ih =>
    by_cases h : bumpPos rskLt r k < r.length
    · rw [insertionPathFromBy_cons_of_lt i rs h, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · exact Nat.le_of_succ_le (ih hx)
    · rw [insertionPathFromBy_cons_of_not_lt i rs h, List.mem_singleton] at hx
      simp [hx]

/-- The only cell of the insertion path in its first row is the bumping position there. -/
lemma eq_bumpPos_of_mem_insertionPathFromBy {L : List (List ℕ)} {k i t : ℕ}
    (ht : (i, t) ∈ insertionPathFromBy rskLt i L k) : t = bumpPos rskLt (L.headD []) k := by
  cases L with
  | nil => simpa [insertionPathFromBy] using ht
  | cons r rs =>
    by_cases h : bumpPos rskLt r k < r.length
    · rw [insertionPathFromBy_cons_of_lt i rs h, List.mem_cons] at ht
      rcases ht with ht | ht
      · simpa using ht
      · have := le_fst_of_mem_insertionPathFromBy ht
        simp at this
    · rw [insertionPathFromBy_cons_of_not_lt i rs h, List.mem_singleton] at ht
      simpa using ht

/-! ### Row lists of semistandard tableaux -/

/-- Row `s` may sit directly below row `r` in a semistandard tableau: it is not longer, and
each of its entries is strictly larger than the entry above it. -/
def RowAbove (r s : List ℕ) : Prop :=
  s.length ≤ r.length ∧ ∀ j < s.length, r.getD j 0 < s.getD j 0

/-- `L` is the row list of a semistandard Young tableau: its rows are nonempty and weakly
increasing, and each row may sit directly below the previous one. -/
def IsSSYTRows (L : List (List ℕ)) : Prop :=
  (∀ r ∈ L, r ≠ [] ∧ r.Pairwise (· ≤ ·)) ∧ L.IsChain RowAbove

/-- `RowAbove` is transitive. -/
lemma RowAbove.trans {r s t : List ℕ} (hrs : RowAbove r s) (hst : RowAbove s t) :
    RowAbove r t :=
  ⟨hst.1.trans hrs.1, fun j hj => (hrs.2 j (by have := hst.1; omega)).trans (hst.2 j hj)⟩

/-- Transitivity of `RowAbove`, as an instance. -/
instance : Trans RowAbove RowAbove RowAbove := ⟨RowAbove.trans⟩

/-- The empty row may sit below any row. -/
lemma rowAbove_nil (r : List ℕ) : RowAbove r [] := ⟨Nat.zero_le _, by simp⟩

/-- Column strictness of `RowAbove`, with `getElem`. -/
lemma RowAbove.getElem_lt {r s : List ℕ} (h : RowAbove r s) {j : ℕ} (hj : j < s.length) :
    r[j]'(lt_of_lt_of_le hj h.1) < s[j] := by
  have := h.2 j hj
  rwa [List.getD_eq_getElem _ _ (lt_of_lt_of_le hj h.1), List.getD_eq_getElem _ _ hj] at this

/-- `RowAbove` from lengths and column strictness stated with `getElem`. -/
lemma rowAbove_of_getElem {r s : List ℕ} (hl : s.length ≤ r.length)
    (h : ∀ j (hj : j < s.length), r[j]'(lt_of_lt_of_le hj hl) < s[j]) : RowAbove r s := by
  refine ⟨hl, fun j hj => ?_⟩
  rw [List.getD_eq_getElem _ _ (lt_of_lt_of_le hj hl), List.getD_eq_getElem _ _ hj]
  exact h j hj

/-- **Lemma 7.11.2(a)**, one row: the entry bumped out of row `r` enters the row `s` below it
weakly to the left of where it was. -/
lemma bumpPos_le_of_rowAbove {r s : List ℕ} {k : ℕ} (hrs : RowAbove r s)
    (h : bumpPos rskLt r k < r.length) :
    bumpPos rskLt s r[bumpPos rskLt r k] ≤ bumpPos rskLt r k := by
  by_cases hs : bumpPos rskLt r k < s.length
  · exact bumpPos_le_of_lt_getElem hs (hrs.getElem_lt hs)
  · exact (bumpPos_le_length rskLt s _).trans (by omega)

/-- Replacing the bumped entry by `k` keeps a weakly increasing row weakly increasing. -/
lemma pairwise_set_bumpPos {r : List ℕ} {k : ℕ} (hr : r.Pairwise (· ≤ ·))
    (h : bumpPos rskLt r k < r.length) : (r.set (bumpPos rskLt r k) k).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem] at hr ⊢
  intro i j hi hj hij
  simp only [List.length_set] at hi hj
  have hk := lt_getElem_bumpPos h
  simp only [List.getElem_set]
  split_ifs with h1 h2 h2
  · omega
  · subst h1; exact hk.le.trans (hr _ _ h hj hij)
  · subst h2; exact getElem_le_of_lt_bumpPos (by omega)
  · exact hr _ _ hi hj hij

/-- Appending `k` to a weakly increasing row with no entry `> k` keeps it weakly increasing. -/
lemma pairwise_append_of_not_lt {r : List ℕ} {k : ℕ} (hr : r.Pairwise (· ≤ ·))
    (h : ¬ bumpPos rskLt r k < r.length) : (r ++ [k]).Pairwise (· ≤ ·) := by
  refine List.pairwise_append.2 ⟨hr, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton] at hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  exact hb ▸ getElem_le_of_lt_bumpPos (by omega)

/-- Lengthening the upper row keeps `RowAbove`. -/
lemma RowAbove.append_right {r s : List ℕ} (h : RowAbove r s) (k : ℕ) : RowAbove (r ++ [k]) s := by
  refine rowAbove_of_getElem (by simp; have := h.1; omega) fun j hj => ?_
  rw [List.getElem_append_left (lt_of_lt_of_le hj h.1)]
  exact h.getElem_lt hj

/-- Bumping keeps the row below in place: after `r[p]` is replaced by `k` and moved into `s`,
the new rows still satisfy `RowAbove`. -/
lemma RowAbove.bump {r s : List ℕ} {k : ℕ} (hrs : RowAbove r s) (h : bumpPos rskLt r k < r.length) :
    RowAbove (r.set (bumpPos rskLt r k) k) (rowBumpBy rskLt s r[bumpPos rskLt r k]).1 := by
  have hq := bumpPos_le_of_rowAbove hrs h
  have hk := lt_getElem_bumpPos h
  set p := bumpPos rskLt r k with hp
  set b := r[p] with hb
  rw [rowBumpBy_rskLt_eq]
  split_ifs with hs
  · refine rowAbove_of_getElem (by simpa using hrs.1) fun j hj => ?_
    simp only [List.length_set] at hj
    simp only [List.getElem_set]
    split_ifs with h1 h2 h2
    · exact hk
    · subst h1
      exact hk.trans (hrs.getElem_lt hj)
    · subst h2
      exact (getElem_le_of_lt_bumpPos (by omega)).trans_lt hk
    · exact hrs.getElem_lt hj
  · have hsq : bumpPos rskLt s b = s.length := le_antisymm (bumpPos_le_length rskLt _ _) (by omega)
    refine rowAbove_of_getElem (by simp; omega) fun j hj => ?_
    simp only [List.length_append, List.length_singleton] at hj
    simp only [List.getElem_set]
    by_cases hjs : j < s.length
    · rw [List.getElem_append_left hjs, if_neg (by omega)]
      exact hrs.getElem_lt hjs
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton]
      split_ifs with h1
      · exact hk
      · exact (getElem_le_of_lt_bumpPos (by omega)).trans_lt hk

/-- The first row of `L ← k` is the first row of `L` (empty if none) with `k` bumped in. -/
lemma head?_rowInsertBy (L : List (List ℕ)) (k : ℕ) :
    (rowInsertBy rskLt L k).head? = some (rowBumpBy rskLt (L.headD []) k).1 := by
  cases L with
  | nil => simp [rowInsertBy, rowBumpBy]
  | cons r rs =>
    by_cases h : bumpPos rskLt r k < r.length
    · simp [rowInsertBy_cons_of_lt rs h, rowBumpBy_rskLt_eq, h]
    · simp [rowInsertBy_cons_of_not_lt rs h, rowBumpBy_rskLt_eq, h]

/-- In a chain, the first row is `RowAbove` the second (empty if none). -/
lemma rowAbove_headD {r : List ℕ} {rs : List (List ℕ)} (h : (r :: rs).IsChain RowAbove) :
    RowAbove r (rs.headD []) := by
  cases rs with
  | nil => exact rowAbove_nil r
  | cons s rs => exact (List.isChain_cons.1 h).1 s rfl

/-- **Corollary 7.11.3**, on row lists: row insertion preserves row lists of semistandard
tableaux. -/
theorem IsSSYTRows.rowInsertBy {L : List (List ℕ)} (hL : IsSSYTRows L) (k : ℕ) :
    IsSSYTRows (rowInsertBy rskLt L k) := by
  induction L generalizing k with
  | nil =>
    refine ⟨by simp [EnumerativeCombinatorics.rowInsertBy], ?_⟩
    simp [EnumerativeCombinatorics.rowInsertBy]
  | cons r rs ih =>
    obtain ⟨hrows, hchain⟩ := hL
    have hr := hrows r List.mem_cons_self
    have hrs : IsSSYTRows rs :=
      ⟨fun x hx => hrows x (List.mem_cons_of_mem _ hx), (List.isChain_cons.1 hchain).2⟩
    have habove := rowAbove_headD hchain
    by_cases h : bumpPos rskLt r k < r.length
    · rw [rowInsertBy_cons_of_lt rs h]
      obtain ⟨ihrows, ihchain⟩ := ih hrs r[bumpPos rskLt r k]
      refine ⟨fun x hx => ?_, List.isChain_cons.2 ⟨fun y hy => ?_, ihchain⟩⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · refine ⟨?_, pairwise_set_bumpPos hr.2 h⟩
          rw [← List.length_pos_iff, List.length_set]
          exact List.length_pos_iff.2 hr.1
        · exact ihrows x hx
      · rw [head?_rowInsertBy, Option.mem_some_iff] at hy
        exact hy ▸ habove.bump h
    · rw [rowInsertBy_cons_of_not_lt rs h]
      refine ⟨fun x hx => ?_, List.isChain_cons.2 ⟨fun y hy => ?_, hrs.2⟩⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by simp, pairwise_append_of_not_lt hr.2 h⟩
        · exact hrs.1 x hx
      · exact ((List.isChain_cons.1 hchain).1 y hy).append_right k

/-- **Lemma 7.11.2(a)**, on row lists: the insertion path moves weakly to the left. -/
theorem le_of_mem_insertionPathFromBy {L : List (List ℕ)} (hL : L.IsChain RowAbove)
    {k i r s t : ℕ} (hs : (r, s) ∈ insertionPathFromBy rskLt i L k)
    (ht : (r + 1, t) ∈ insertionPathFromBy rskLt i L k) : t ≤ s := by
  induction L generalizing i k with
  | nil =>
    simp only [insertionPathFromBy, List.mem_singleton, Prod.mk.injEq] at hs ht
    omega
  | cons row rs ih =>
    by_cases h : bumpPos rskLt row k < row.length
    · rw [insertionPathFromBy_cons_of_lt i rs h, List.mem_cons] at hs ht
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · simp only [Prod.mk.injEq] at hs ht; omega
      · simp only [Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [eq_bumpPos_of_mem_insertionPathFromBy ht]
        exact bumpPos_le_of_rowAbove (rowAbove_headD hL) h
      · have := le_fst_of_mem_insertionPathFromBy hs
        simp only [Prod.mk.injEq] at ht
        simp only at this
        omega
      · exact ih (List.isChain_cons.1 hL).2 hs ht
    · rw [insertionPathFromBy_cons_of_not_lt i rs h, List.mem_singleton] at hs ht
      simp only [Prod.mk.injEq] at hs ht
      omega

/-! ### Tableaux and their row lists -/

/-- Row `i` of `ssytRows T`, for every `i` (empty below the last row). -/
lemma getD_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i : ℕ) :
    (ssytRows T).getD i [] = (List.range (μ.rowLen i)).map (T i) := by
  by_cases hi : i < μ.colLen 0
  · have hi' : i < (ssytRows T).length := by simpa [ssytRows, YoungDiagram.length_rowLens]
    rw [List.getD_eq_getElem _ _ hi']
    simp [ssytRows, YoungDiagram.get_rowLens]
  · have h0 : μ.rowLen i = 0 := by
      by_contra h
      exact hi (YoungDiagram.mem_iff_lt_colLen.1
        (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)))
    rw [List.getD_eq_default _ _ (by simpa [ssytRows, YoungDiagram.length_rowLens] using hi), h0]
    simp

/-- Row `i` of `ssytRows T` has length `μ.rowLen i`. -/
lemma length_getD_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i : ℕ) :
    ((ssytRows T).getD i []).length = μ.rowLen i := by
  rw [getD_ssytRows, List.length_map, List.length_range]

/-- A cell lies in the shape exactly when its column is within the length of its row of
`ssytRows T`. -/
lemma mem_iff_lt_length_getD_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i j : ℕ) : (i, j) ∈ μ ↔ j < ((ssytRows T).getD i []).length := by
  rw [length_getD_ssytRows, YoungDiagram.mem_iff_lt_rowLen]

/-- Row `i` of `ssytRows T`, with `getElem`. -/
lemma getElem_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) {i : ℕ}
    (hi : i < (ssytRows T).length) : (ssytRows T)[i] = (List.range (μ.rowLen i)).map (T i) := by
  rw [← getD_ssytRows T i, List.getD_eq_getElem _ _ hi]

/-- The row list of a semistandard tableau satisfies `IsSSYTRows`. -/
lemma isSSYTRows_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    IsSSYTRows (ssytRows T) := by
  have hlen : ∀ i, i < (ssytRows T).length → 0 < μ.rowLen i := fun i hi => by
    have : i < μ.colLen 0 := by simpa [ssytRows, YoungDiagram.length_rowLens] using hi
    exact YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 this)
  refine ⟨fun r hr => ?_, List.Pairwise.isChain ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    rw [getElem_ssytRows T hi]
    refine ⟨by simpa [← List.length_pos_iff] using (hlen i hi).ne', ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map, List.length_range] at hb
    simp only [List.getElem_map, List.getElem_range]
    exact T.row_weak hab (YoungDiagram.mem_iff_lt_rowLen.2 hb)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [getElem_ssytRows T hi, getElem_ssytRows T hj]
    refine rowAbove_of_getElem (by simpa using μ.rowLen_anti i j hij.le) fun m hm => ?_
    simp only [List.length_map, List.length_range] at hm
    simp only [List.getElem_map, List.getElem_range]
    exact T.col_strict hij (YoungDiagram.mem_iff_lt_rowLen.2 hm)

/-- The shape `ofRowLens` of the row lengths of an `IsSSYTRows` list. -/
def IsSSYTRows.shape {L : List (List ℕ)} (hL : IsSSYTRows L) : YoungDiagram :=
  YoungDiagram.ofRowLens (L.map List.length) <| by
    refine List.Pairwise.sortedGE ?_
    rw [List.pairwise_map]
    exact (hL.2.pairwise).imp fun h => h.1

/-- The cells of `hL.shape`: those within the length of their row of `L`. -/
lemma IsSSYTRows.mem_shape {L : List (List ℕ)} (hL : IsSSYTRows L) {i j : ℕ} :
    (i, j) ∈ hL.shape ↔ j < (L.getD i []).length := by
  rw [IsSSYTRows.shape, YoungDiagram.mem_ofRowLens]
  by_cases hi : i < L.length
  · simp [hi]
  · simp [hi]

/-- A cell of `hL.shape` lies in a row of `L`. -/
lemma IsSSYTRows.lt_length_of_mem_shape {L : List (List ℕ)} (hL : IsSSYTRows L) {i j : ℕ}
    (h : (i, j) ∈ hL.shape) : i < L.length := by
  rw [hL.mem_shape] at h
  by_contra hi
  rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)] at h
  simp at h

/-- The semistandard tableau whose row list is `L`. -/
def IsSSYTRows.tableau {L : List (List ℕ)} (hL : IsSSYTRows L) :
    SemistandardYoungTableau hL.shape where
  entry i j := (L.getD i []).getD j 0
  row_weak' {i j1 j2} hj hmem := by
    have hi := hL.lt_length_of_mem_shape hmem
    rw [hL.mem_shape, List.getD_eq_getElem _ _ hi] at hmem
    simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hmem,
      List.getD_eq_getElem _ _ (hj.trans hmem)]
    exact List.pairwise_iff_getElem.1 (hL.1 _ (List.getElem_mem hi)).2 _ _ _ _ hj
  col_strict' {i1 i2 j} hi hmem := by
    have hi2 := hL.lt_length_of_mem_shape hmem
    rw [hL.mem_shape] at hmem
    have := List.pairwise_iff_getElem.1 hL.2.pairwise i1 i2 (hi.trans hi2) hi2 hi
    rw [List.getD_eq_getElem _ _ (hi.trans hi2), List.getD_eq_getElem _ _ hi2]
    rw [List.getD_eq_getElem _ _ hi2] at hmem
    exact this.2 j hmem
  zeros' {i j} hmem := by
    rw [hL.mem_shape, not_lt] at hmem
    exact List.getD_eq_default _ _ hmem

/-- The entries of `hL.tableau` are read off from `L`. -/
@[simp] lemma IsSSYTRows.tableau_apply {L : List (List ℕ)} (hL : IsSSYTRows L) (i j : ℕ) :
    hL.tableau i j = (L.getD i []).getD j 0 := rfl

/-- The row list of `hL.tableau` is `L`. -/
lemma IsSSYTRows.ssytRows_tableau {L : List (List ℕ)} (hL : IsSSYTRows L) :
    ssytRows hL.tableau = L := by
  have hrl : hL.shape.rowLens = L.map List.length := by
    refine YoungDiagram.rowLens_ofRowLens_eq_self fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact List.length_pos_iff.2 (hL.1 r hr).1
  unfold ssytRows
  rw [hrl]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_mapIdx]
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [hL.tableau_apply, List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ hj2]

end

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

section


/-! ### One row -/

/-- Bumping `k` into the empty row gives the row `[k]` and bumps nothing out. -/
@[simp] theorem rowBump_nil (k : ℕ) : rowBumpBy rskLt [] k = ([k], none) := rfl

/-- If `k < a`, bumping `k` into `a :: r` replaces `a` by `k` and bumps out `a`. -/
theorem rowBump_cons_of_lt {k a : ℕ} (r : List ℕ) (h : k < a) :
    rowBumpBy rskLt (a :: r) k = (k :: r, some a) := by
  simp [rowBumpBy, rskLt, h]

/-- If `a ≤ k`, bumping `k` into `a :: r` keeps `a` and bumps `k` into `r`. -/
theorem rowBump_cons_of_le {k a : ℕ} (r : List ℕ) (h : a ≤ k) :
    rowBumpBy rskLt (a :: r) k = (a :: (rowBumpBy rskLt r k).1, (rowBumpBy rskLt r k).2) := by
  simp [rowBumpBy, rskLt, not_lt.mpr h]

/-- If `k` bumps nothing out of `r`, it is placed at the end of `r`. -/
theorem bumpPos_eq_length_of_rowBump_eq_none {r : List ℕ} {k : ℕ}
    (h : (rowBumpBy rskLt r k).2 = none) : bumpPos rskLt r k = r.length := by
  induction r with
  | nil => simp
  | cons a r ih =>
    rcases lt_or_ge k a with hka | hka
    · simp [rowBump_cons_of_lt r hka] at h
    · simp only [rowBump_cons_of_le r hka] at h
      simp [bumpPos_cons_of_le r hka, ih h]

/-- The entry bumped by `k` out of `r` is the entry of `r` at position `bumpPos rskLt r k`, and it
is
greater than `k`. -/
theorem getElem_bumpPos_of_rowBump_eq_some {r : List ℕ} {k b : ℕ}
    (h : (rowBumpBy rskLt r k).2 = some b) :
    ∃ hp : bumpPos rskLt r k < r.length, r[bumpPos rskLt r k] = b ∧ k < b := by
  induction r with
  | nil => simp at h
  | cons a r ih =>
    rcases lt_or_ge k a with hka | hka
    · simp only [rowBump_cons_of_lt r hka, Option.some.injEq] at h
      subst h
      simp [bumpPos_cons_of_lt r hka, hka]
    · simp only [rowBump_cons_of_le r hka] at h
      obtain ⟨hp, he, hlt⟩ := ih h
      refine ⟨by simp [bumpPos_cons_of_le r hka, hp], ?_, hlt⟩
      simp [bumpPos_cons_of_le r hka, he]

/-- The entry bumped out of a row is an entry of the row. -/
theorem mem_of_rowBump_eq_some {r : List ℕ} {k b : ℕ} (h : (rowBumpBy rskLt r k).2 = some b) :
    b ∈ r := by
  obtain ⟨hp, he, -⟩ := getElem_bumpPos_of_rowBump_eq_some h
  exact he ▸ List.getElem_mem hp

/-- If an entry at position `n` of `l` fails `p`, then `l.takeWhile p` has length at most `n`. -/
theorem length_takeWhile_le_of_getElem {α : Type*} {p : α → Bool} :
    ∀ (l : List α) (n : ℕ) (hn : n < l.length), p l[n] = false → (l.takeWhile p).length ≤ n
  | a :: l, 0, _, h => by
    rw [List.getElem_cons_zero] at h
    simp [h]
  | a :: l, n + 1, hn, h => by
    have := length_takeWhile_le_of_getElem l n (by simpa using hn) (by simpa using h)
    by_cases ha : p a <;> simp [ha, this]

/-- Bumping `j ≤ k` into a weakly increasing row, one after the other: `k` is placed strictly
right of `j`; if `j` was appended then so is `k`; and the entry bumped by `k` is at least the one
bumped by `j`. -/
theorem rowBump_rowBump_of_le {r : List ℕ} (hr : r.Pairwise (· ≤ ·)) {j k : ℕ} (hjk : j ≤ k) :
    bumpPos rskLt r j < bumpPos rskLt (rowBumpBy rskLt r j).1 k ∧
    ((rowBumpBy rskLt r j).2 = none → (rowBumpBy rskLt (rowBumpBy rskLt r j).1 k).2 = none) ∧
    ∀ b b', (rowBumpBy rskLt r j).2 = some b →
      (rowBumpBy rskLt (rowBumpBy rskLt r j).1 k).2 = some b' → b ≤ b' := by
  induction r with
  | nil => simp [rowBump_cons_of_le _ hjk, bumpPos_cons_of_le _ hjk]
  | cons a r ih =>
    rw [List.pairwise_cons] at hr
    rcases lt_or_ge j a with hja | hja
    · simp only [rowBump_cons_of_lt r hja, rowBump_cons_of_le r hjk, bumpPos_cons_of_lt r hja,
        bumpPos_cons_of_le r hjk, Option.some.injEq]
      refine ⟨by omega, by simp, ?_⟩
      rintro b b' rfl hb'
      exact hr.1 _ (mem_of_rowBump_eq_some hb')
    · have hak : a ≤ k := hja.trans hjk
      simp only [rowBump_cons_of_le r hja, rowBump_cons_of_le _ hak, bumpPos_cons_of_le r hja,
        bumpPos_cons_of_le _ hak]
      obtain ⟨h₁, h₂, h₃⟩ := ih hr.2
      exact ⟨by omega, h₂, h₃⟩

/-- Bumping `j` and then `k < j` into a row: `k` always bumps an entry, and that entry is at
most `j`. -/
theorem rowBump_rowBump_of_lt {r : List ℕ} {j k : ℕ} (hkj : k < j) :
    ∃ b', (rowBumpBy rskLt (rowBumpBy rskLt r j).1 k).2 = some b' ∧ b' ≤ j := by
  induction r with
  | nil => simp [rowBump_cons_of_lt _ hkj]
  | cons a r ih =>
    rcases lt_or_ge j a with hja | hja
    · simp [rowBump_cons_of_lt r hja, rowBump_cons_of_lt r hkj]
    · simp only [rowBump_cons_of_le r hja]
      rcases lt_or_ge k a with hka | hka
      · simp [rowBump_cons_of_lt _ hka, hja]
      · simpa [rowBump_cons_of_le _ hka] using ih

/-! ### Insertion paths and row insertion, row by row -/

/-- The insertion path of `k` into the empty row list, rows numbered from `i`, is the single
cell `(i, 0)`. -/
@[simp] theorem insertionPathFrom_nil (i k : ℕ) :
    insertionPathFromBy rskLt i [] k = [(i, 0)] := rfl

/-- If bumping `k` into `r` bumps nothing out, the insertion path of `k` into `r :: rs` is the
single cell `(i, bumpPos rskLt r k)`. -/
theorem insertionPathFrom_cons_of_none {i k : ℕ} {r : List ℕ} (rs : List (List ℕ))
    (h : (rowBumpBy rskLt r k).2 = none) :
    insertionPathFromBy rskLt i (r :: rs) k = [(i, bumpPos rskLt r k)] := by
  rw [insertionPathFromBy]
  rcases hb : rowBumpBy rskLt r k with ⟨r', o⟩
  rw [hb] at h
  subst h
  rfl

/-- If bumping `k` into `r` bumps out `b`, the insertion path of `k` into `r :: rs` is the cell
`(i, bumpPos rskLt r k)` followed by the insertion path of `b` into `rs`, rows numbered from
`i + 1`. -/
theorem insertionPathFrom_cons_of_some {i k b : ℕ} {r : List ℕ} (rs : List (List ℕ))
    (h : (rowBumpBy rskLt r k).2 = some b) :
    insertionPathFromBy rskLt i (r :: rs) k =
      (i, bumpPos rskLt r k) :: insertionPathFromBy rskLt (i + 1) rs b := by
  rw [insertionPathFromBy]
  rcases hb : rowBumpBy rskLt r k with ⟨r', o⟩
  rw [hb] at h
  subst h
  rfl

/-- If bumping `k` into `r` bumps nothing out, row insertion of `k` into `r :: rs` replaces `r`
by the bumped row and leaves `rs` unchanged. -/
theorem rowInsertBy_rskLt_cons_of_none {k : ℕ} {r : List ℕ} (rs : List (List ℕ))
    (h : (rowBumpBy rskLt r k).2 = none) :
    rowInsertBy rskLt (r :: rs) k = (rowBumpBy rskLt r k).1 :: rs := by
  rw [rowInsertBy]
  rcases hb : rowBumpBy rskLt r k with ⟨r', o⟩
  rw [hb] at h
  subst h
  rfl

/-- If bumping `k` into `r` bumps out `b`, row insertion of `k` into `r :: rs` replaces `r` by
the bumped row and inserts `b` into `rs`. -/
theorem rowInsertBy_rskLt_cons_of_some {k b : ℕ} {r : List ℕ} (rs : List (List ℕ))
    (h : (rowBumpBy rskLt r k).2 = some b) :
    rowInsertBy rskLt (r :: rs) k = (rowBumpBy rskLt r k).1 :: rowInsertBy rskLt rs b := by
  rw [rowInsertBy]
  rcases hb : rowBumpBy rskLt r k with ⟨r', o⟩
  rw [hb] at h
  subst h
  rfl

/-- Every cell of an insertion path numbered from row `i` lies in a row `≥ i`. -/
theorem le_fst_of_mem_insertionPathFrom :
    ∀ (rs : List (List ℕ)) (i k : ℕ) (x : ℕ × ℕ), x ∈ insertionPathFromBy rskLt i rs k → i ≤ x.1
  | [], i, k, x, hx => by simp_all
  | r :: rs, i, k, x, hx => by
    rcases hb : (rowBumpBy rskLt r k).2 with _ | b
    · rw [insertionPathFrom_cons_of_none rs hb] at hx
      simp_all
    · rw [insertionPathFrom_cons_of_some rs hb, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · have := le_fst_of_mem_insertionPathFrom rs (i + 1) b x hx
        omega

/-- If every row has length at most `L`, every cell of an insertion path lies in a column at
most `L`. -/
theorem snd_le_of_mem_insertionPathFrom {L : ℕ} :
    ∀ (rs : List (List ℕ)), (∀ r ∈ rs, r.length ≤ L) →
      ∀ (i k : ℕ) (x : ℕ × ℕ), x ∈ insertionPathFromBy rskLt i rs k → x.2 ≤ L
  | [], _, i, k, x, hx => by simp_all
  | r :: rs, hL, i, k, x, hx => by
    have hr : bumpPos rskLt r k ≤ L := (bumpPos_le_length rskLt r k).trans (hL r List.mem_cons_self)
    rcases hb : (rowBumpBy rskLt r k).2 with _ | b
    · rw [insertionPathFrom_cons_of_none rs hb] at hx
      simp_all
    · rw [insertionPathFrom_cons_of_some rs hb, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hr
      · exact snd_le_of_mem_insertionPathFrom rs (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr'))
          (i + 1) b x hx

/-- In the path numbered from row `i` of `r :: rs`, the only cell in row `i` is the first. -/
theorem snd_eq_of_mem_insertionPathFrom_cons {i k s : ℕ} {r : List ℕ} {rs : List (List ℕ)}
    (h : (i, s) ∈ insertionPathFromBy rskLt i (r :: rs) k) : s = bumpPos rskLt r k := by
  rcases hb : (rowBumpBy rskLt r k).2 with _ | b
  · rw [insertionPathFrom_cons_of_none rs hb] at h
    simp_all
  · rw [insertionPathFrom_cons_of_some rs hb, List.mem_cons] at h
    rcases h with h | h
    · simp_all
    · have := le_fst_of_mem_insertionPathFrom rs (i + 1) b _ h
      simp at this

/-- **Lemma 7.11.2(b)** for row lists with weakly increasing rows, paths numbered from row `i`. -/
theorem insertionPathFrom_rowInsert_right_and_length_le :
    ∀ (rs : List (List ℕ)), (∀ r ∈ rs, r.Pairwise (· ≤ ·)) → ∀ (i j k : ℕ), j ≤ k →
      (∀ r s t, (r, s) ∈ insertionPathFromBy rskLt i rs j →
        (r, t) ∈ insertionPathFromBy rskLt i (rowInsertBy rskLt rs j) k → s < t) ∧
      (insertionPathFromBy rskLt i (rowInsertBy rskLt rs j) k).length ≤
        (insertionPathFromBy rskLt i rs j).length
  | [], _, i, j, k, hjk => by
    have hb : (rowBumpBy rskLt [j] k).2 = none := by simp [rowBump_cons_of_le _ hjk]
    rw [rowInsertBy_nil rskLt, insertionPathFrom_cons_of_none [] hb, bumpPos_cons_of_le _ hjk]
    simp only [insertionPathFrom_nil, List.mem_singleton, Prod.mk.injEq]
    exact ⟨by omega, le_rfl⟩
  | r :: rs, hrs, i, j, k, hjk => by
    obtain ⟨hpos, hnone, hsome⟩ := rowBump_rowBump_of_le (hrs r List.mem_cons_self) hjk
    rcases hb : (rowBumpBy rskLt r j).2 with _ | b
    · have hb' := hnone hb
      refine ⟨fun r' s t hs ht => ?_, ?_⟩
      · rw [insertionPathFrom_cons_of_none rs hb, List.mem_singleton, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [rowInsertBy_rskLt_cons_of_none rs hb, insertionPathFrom_cons_of_none rs hb',
          List.mem_singleton, Prod.mk.injEq] at ht
        exact ht.2 ▸ hpos
      · rw [rowInsertBy_rskLt_cons_of_none rs hb, insertionPathFrom_cons_of_none rs hb',
          insertionPathFrom_cons_of_none rs hb]
        simp
    · rw [rowInsertBy_rskLt_cons_of_some rs hb]
      rcases hb' : (rowBumpBy rskLt (rowBumpBy rskLt r j).1 k).2 with _ | b'
      · refine ⟨fun r' s t hs ht => ?_, ?_⟩
        · rw [insertionPathFrom_cons_of_none _ hb', List.mem_singleton, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          rw [snd_eq_of_mem_insertionPathFrom_cons hs]
          exact hpos
        · rw [insertionPathFrom_cons_of_none _ hb', insertionPathFrom_cons_of_some rs hb]
          simp
      · obtain ⟨ih₁, ih₂⟩ := insertionPathFrom_rowInsert_right_and_length_le rs
          (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) (i + 1) b b' (hsome b b' hb hb')
        refine ⟨fun r' s t hs ht => ?_, ?_⟩
        · by_cases hr' : r' = i
          · subst hr'
            rw [snd_eq_of_mem_insertionPathFrom_cons hs, snd_eq_of_mem_insertionPathFrom_cons ht]
            exact hpos
          · rw [insertionPathFrom_cons_of_some rs hb, List.mem_cons] at hs
            rw [insertionPathFrom_cons_of_some _ hb', List.mem_cons] at ht
            rcases hs with hs | hs
            · simp_all
            rcases ht with ht | ht
            · simp_all
            exact ih₁ r' s t hs ht
        · rw [insertionPathFrom_cons_of_some _ hb', insertionPathFrom_cons_of_some rs hb]
          simpa using ih₂

/-! ### The added cell -/

/-- The cell added by row insertion with rows numbered from `i`: the last cell of the insertion
path. -/
def lastCell (i : ℕ) (rs : List (List ℕ)) (k : ℕ) : ℕ × ℕ :=
  (insertionPathFromBy rskLt i rs k).getLast?.getD (0, 0)

/-- The cell added by row insertion of `k` into `P` is `lastCell 0 P k`. -/
theorem newCell_eq_lastCell (P : List (List ℕ)) (k : ℕ) : newCell P k = lastCell 0 P k := rfl

/-- The cell added to the empty row list, rows numbered from `i`, is `(i, 0)`. -/
@[simp] theorem lastCell_nil (i k : ℕ) : lastCell i [] k = (i, 0) := rfl

/-- The added cell lies on the insertion path. -/
theorem lastCell_mem (i : ℕ) (rs : List (List ℕ)) (k : ℕ) :
    lastCell i rs k ∈ insertionPathFromBy rskLt i rs k := by
  rw [lastCell, List.getLast?_eq_some_getLast (insertionPathFromBy_ne_nil rskLt i rs k)]
  exact List.getLast_mem _

/-- If bumping `k` into `r` bumps nothing out, the cell added to `r :: rs`, rows numbered from
`i`, is `(i, bumpPos rskLt r k)`. -/
theorem lastCell_cons_of_none {i k : ℕ} {r : List ℕ} (rs : List (List ℕ))
    (h : (rowBumpBy rskLt r k).2 = none) : lastCell i (r :: rs) k = (i, bumpPos rskLt r k) := by
  simp [lastCell, insertionPathFrom_cons_of_none rs h]

/-- If bumping `k` into `r` bumps out `b`, the cell added by inserting `k` into `r :: rs` from
row `i` is the cell added by inserting `b` into `rs` from row `i + 1`. -/
theorem lastCell_cons_of_some {i k b : ℕ} {r : List ℕ} (rs : List (List ℕ))
    (h : (rowBumpBy rskLt r k).2 = some b) : lastCell i (r :: rs) k = lastCell (i + 1) rs b := by
  rw [lastCell, insertionPathFrom_cons_of_some rs h, List.getLast?_cons, lastCell,
    List.getLast?_eq_some_getLast (insertionPathFromBy_ne_nil rskLt (i + 1) rs b)]
  rfl

/-- **The cell added by `(P ← j) ← k`, `k < j`, is weakly left of the cell added by `P ← j`**,
for row lists with weakly decreasing row lengths, rows numbered from `i`. -/
theorem lastCell_rowInsert_snd_le :
    ∀ (rs : List (List ℕ)), rs.Pairwise (fun r₁ r₂ => r₂.length ≤ r₁.length) →
      ∀ (i j k : ℕ), k < j → (lastCell i (rowInsertBy rskLt rs j) k).2 ≤ (lastCell i rs j).2
  | [], _, i, j, k, hkj => by
    have hb : (rowBumpBy rskLt [j] k).2 = some j := by simp [rowBump_cons_of_lt _ hkj]
    rw [rowInsertBy_nil rskLt, lastCell_cons_of_some [] hb]
    simp
  | r :: rs, hrs, i, j, k, hkj => by
    rw [List.pairwise_cons] at hrs
    obtain ⟨b', hb', hb'j⟩ := rowBump_rowBump_of_lt (r := r) hkj
    rcases hb : (rowBumpBy rskLt r j).2 with _ | b
    · rw [rowInsertBy_rskLt_cons_of_none rs hb, lastCell_cons_of_some rs hb',
        lastCell_cons_of_none rs hb,
        bumpPos_eq_length_of_rowBump_eq_none hb]
      exact snd_le_of_mem_insertionPathFrom rs hrs.1 (i + 1) b' _ (lastCell_mem _ _ _)
    · rw [rowInsertBy_rskLt_cons_of_some rs hb, lastCell_cons_of_some _ hb',
        lastCell_cons_of_some rs hb]
      exact lastCell_rowInsert_snd_le rs hrs.2 (i + 1) b b'
        (hb'j.trans_lt (getElem_bumpPos_of_rowBump_eq_some hb).2.2)

/-! ### Row lists of semistandard tableaux -/

end

section

/-- Every row of a semistandard row list is weakly increasing. -/
theorem IsSSYTRows.sorted {rows : List (List ℕ)} (h : IsSSYTRows rows) :
    ∀ r ∈ rows, r.Pairwise (· ≤ ·) :=
  fun r hr => (h.1 r hr).2

/-- For any two rows of a semistandard row list, the lower one is not longer and is strictly
larger in every common column. -/
theorem IsSSYTRows.pairwise {rows : List (List ℕ)} (h : IsSSYTRows rows) :
    rows.Pairwise fun r₁ r₂ =>
      r₂.length ≤ r₁.length ∧ ∀ n (h₁ : n < r₁.length) (h₂ : n < r₂.length), r₁[n] < r₂[n] := by
  have : IsTrans (List ℕ) RowAbove := ⟨fun _ _ _ => RowAbove.trans⟩
  exact (List.isChain_iff_pairwise.1 h.2).imp fun hrs => ⟨hrs.1, fun _ _ h₂ => hrs.getElem_lt h₂⟩

/-- Removing the first row of a semistandard row list leaves a semistandard row list. -/
theorem IsSSYTRows.tail {r : List ℕ} {rs : List (List ℕ)} (h : IsSSYTRows (r :: rs)) :
    IsSSYTRows rs :=
  ⟨fun r' hr' => h.1 r' (List.mem_cons_of_mem _ hr'), h.2.tail⟩

end

section


/-- The insertion path moves weakly left: the cell added by inserting `k` into `r :: rs` lies in
a column at most the position of `k` in the first row. -/
theorem lastCell_snd_le_bumpPos (rs : List (List ℕ)) :
    ∀ (r : List ℕ), IsSSYTRows (r :: rs) → ∀ (i k : ℕ),
      (lastCell i (r :: rs) k).2 ≤ bumpPos rskLt r k := by
  induction rs with
  | nil =>
    intro r _ i k
    rcases hb : (rowBumpBy rskLt r k).2 with _ | b
    · simp [lastCell_cons_of_none [] hb]
    · simp [lastCell_cons_of_some [] hb]
  | cons r₂ rs ih =>
    intro r h i k
    rcases hb : (rowBumpBy rskLt r k).2 with _ | b
    · simp [lastCell_cons_of_none _ hb]
    · rw [lastCell_cons_of_some _ hb]
      refine (ih r₂ h.tail (i + 1) b).trans ?_
      obtain ⟨hp, he, -⟩ := getElem_bumpPos_of_rowBump_eq_some hb
      by_cases h₂ : bumpPos rskLt r k < r₂.length
      · have hlt := ((List.pairwise_cons.mp h.pairwise).1 r₂ List.mem_cons_self).2 _ hp h₂
        rw [he] at hlt
        exact length_takeWhile_le_of_getElem r₂ _ h₂ (by simp [rskLt, hlt])
      · exact (bumpPos_le_length rskLt r₂ b).trans (by omega)

/-- **The cell added by `(P ← j) ← k`, `j ≤ k`, is strictly right of the cell added by
`P ← j`**, for row lists of semistandard tableaux, rows numbered from `i`. -/
theorem lastCell_snd_lt_rowInsert :
    ∀ (rs : List (List ℕ)), IsSSYTRows rs → ∀ (i j k : ℕ), j ≤ k →
      (lastCell i rs j).2 < (lastCell i (rowInsertBy rskLt rs j) k).2
  | [], _, i, j, k, hjk => by
    have hb : (rowBumpBy rskLt [j] k).2 = none := by simp [rowBump_cons_of_le _ hjk]
    rw [rowInsertBy_nil rskLt, lastCell_cons_of_none [] hb, bumpPos_cons_of_le _ hjk]
    simp
  | r :: rs, hrs, i, j, k, hjk => by
    obtain ⟨hpos, hnone, hsome⟩ := rowBump_rowBump_of_le (hrs.sorted r List.mem_cons_self) hjk
    rcases hb : (rowBumpBy rskLt r j).2 with _ | b
    · rw [rowInsertBy_rskLt_cons_of_none rs hb, lastCell_cons_of_none rs (hnone hb),
        lastCell_cons_of_none rs hb]
      exact hpos
    · have hleft := lastCell_snd_le_bumpPos rs r hrs i j
      rw [lastCell_cons_of_some rs hb] at hleft
      rw [rowInsertBy_rskLt_cons_of_some rs hb, lastCell_cons_of_some rs hb]
      rcases hb' : (rowBumpBy rskLt (rowBumpBy rskLt r j).1 k).2 with _ | b'
      · rw [lastCell_cons_of_none _ hb']
        exact hleft.trans_lt hpos
      · rw [lastCell_cons_of_some _ hb']
        exact lastCell_snd_lt_rowInsert rs hrs.tail (i + 1) b b' (hsome b b' hb hb')

end

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- **Lemma 7.11.2(a)** (p. 317). The insertion path of `P ← k` moves weakly to the left: if
`(r, s)` and `(r + 1, t)` lie on `I(P ← k)`, then `t ≤ s`. -/
@[enumerative_combinatorics "lem_7_11_2a"]
theorem le_of_mem_insertionPath_succ {μ : YoungDiagram} (P : SemistandardYoungTableau μ)
    (k r s t : ℕ) (hs : (r, s) ∈ insertionPath (ssytRows P) k)
    (ht : (r + 1, t) ∈ insertionPath (ssytRows P) k) : t ≤ s :=
  le_of_mem_insertionPathFromBy (isSSYTRows_ssytRows P).2 hs ht

/-- **Lemma 7.11.2(b)** (p. 317). Let `j ≤ k`. The insertion path of `(P ← j) ← k` lies strictly
to the right of that of `P ← j` (if `(r, s) ∈ I(P ← j)` and `(r, t) ∈ I((P ← j) ← k)` then
`s < t`), and it does not extend below it: `#I((P ← j) ← k) ≤ #I(P ← j)`. -/
@[enumerative_combinatorics "lem_7_11_2b"]
theorem insertionPath_rowInsert_right_and_length_le {μ : YoungDiagram}
    (P : SemistandardYoungTableau μ) {j k : ℕ} (hjk : j ≤ k) :
    (∀ r s t, (r, s) ∈ insertionPath (ssytRows P) j →
      (r, t) ∈ insertionPath (rowInsert (ssytRows P) j) k → s < t) ∧
    (insertionPath (rowInsert (ssytRows P) j) k).length ≤
      (insertionPath (ssytRows P) j).length :=
  insertionPathFrom_rowInsert_right_and_length_le (ssytRows P)
    (isSSYTRows_ssytRows P).sorted 0 j k hjk

/-- **Corollary 7.11.3** (p. 317). If `P` is a semistandard Young tableau, then so is `P ← k`:
its row list is that of a semistandard tableau `P'` of some shape `ν`. -/
@[enumerative_combinatorics "cor_7_11_3"]
theorem exists_rowInsert_ssytRows_eq {μ : YoungDiagram} (P : SemistandardYoungTableau μ) (k : ℕ) :
    ∃ (ν : YoungDiagram) (P' : SemistandardYoungTableau ν),
      rowInsert (ssytRows P) k = ssytRows P' :=
  have h := (isSSYTRows_ssytRows P).rowInsertBy k
  ⟨h.shape, h.tableau, h.ssytRows_tableau.symm⟩

/-- The shape of `P ← k` is the shape of `P` plus one cell, the last cell `newCell` of the
insertion path (presupposed by step (b) of the RSK algorithm, p. 318). -/
@[enumerative_combinatorics "lem_7_11_p318_rowInsert_shape"]
theorem rowInsert_shape {μ ν : YoungDiagram} (P : SemistandardYoungTableau μ)
    (P' : SemistandardYoungTableau ν) (k : ℕ) (h : rowInsert (ssytRows P) k = ssytRows P') :
    newCell (ssytRows P) k ∉ μ ∧ ν.cells = insert (newCell (ssytRows P) k) μ.cells := by
  obtain ⟨c, -, hlast, hlen⟩ := exists_getLast?_insertionPathFromBy_rskLt (ssytRows P) k 0
  have hnew : newCell (ssytRows P) k = (c, ((ssytRows P).getD c []).length) := by
    simp only [newCell, newCellBy, insertionPathBy, hlast, zero_add, Option.getD_some]
  rw [hnew, mem_iff_lt_length_getD_ssytRows P]
  refine ⟨lt_irrefl _, ?_⟩
  ext ⟨i, j⟩
  rw [Finset.mem_insert, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    mem_iff_lt_length_getD_ssytRows P', ← h, mem_iff_lt_length_getD_ssytRows P]
  change j < ((rowInsertBy rskLt (ssytRows P) k).getD i []).length ↔ _
  rw [hlen i, Prod.mk.injEq]
  by_cases hic : i = c
  · subst hic; simp only [if_true, true_and]; omega
  · simp [hic]

end EnumerativeCombinatorics
