/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Dual row insertion and its reverse

Dual row insertion `P ← k` bumps, in each row, the leftmost entry `≥ k` (`rskStarLt`). Call a
tableau *dual* if its rows strictly increase and its columns weakly increase; these are the
tableaux `P` with `Pᵗ` semistandard. Dual insertion keeps a tableau dual and its insertion path
moves weakly left (Step 1 of the proof of Theorem 7.14.2); if `j < k`, the cell added by
`(P ← j) ← k` lies strictly right of the cell added by `P ← j`, and if `k ≤ j` weakly left
(Step 2). Removing a corner and reversing the dual insertion from it inverts an insertion (the
reverse bumping of Step 4).

## Main definitions

* `EnumerativeCombinatorics.bumpPos`: the column where an entry lands in a row.
* `EnumerativeCombinatorics.IsDualRows`: a dual tableau given by its rows.
* `EnumerativeCombinatorics.reverseDualRowInsert`: reverse dual row insertion from a corner.

## Main results

* `EnumerativeCombinatorics.isDualRows_rowInsertBy`: Step 1.
* `EnumerativeCombinatorics.newCellBy_snd_lt_of_lt`,
  `EnumerativeCombinatorics.newCellBy_snd_le_of_le`: Step 2.
* `EnumerativeCombinatorics.reverseDualRowInsert_rowInsertBy`,
  `EnumerativeCombinatorics.rowInsertBy_reverseDualRowInsert`: reverse bumping.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Theorem 7.14.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open List

/-! ### Row bumping for an arbitrary comparison -/

section Generic

variable (lt : ℕ → ℕ → Bool)

/-- The column where `k` lands when it is bumped into the row `r`: the number of leading
entries `a` of `r` with `¬ lt k a`. -/
def bumpPos (r : List ℕ) (k : ℕ) : ℕ := (r.takeWhile fun a => !lt k a).length

/-- The length of `r.takeWhile p` is the index of the first entry failing `p`. -/
theorem length_takeWhile_eq_of (p : ℕ → Bool) (r : List ℕ) (q : ℕ) (hq : q ≤ r.length)
    (hlt : ∀ j (hj : j < r.length), j < q → p r[j] = true)
    (heq : ∀ hq' : q < r.length, p r[q] = false) :
    (r.takeWhile p).length = q := by
  induction r generalizing q with
  | nil =>
    simp at hq
    simp [hq]
  | cons a r ih =>
    rcases q with _ | q
    · have := heq (by simp)
      simp only [getElem_cons_zero] at this
      simp [this]
    · have ha : p a = true := hlt 0 (by simp) (by omega)
      simp only [takeWhile_cons, ha, if_true, length_cons, Nat.add_right_cancel_iff]
      exact ih q (by simpa using hq) (fun j hj hjq => hlt (j + 1) (by simpa using hj)
        (by omega)) (fun h => heq (by simpa using h))

/-- The entries before the length of `r.takeWhile p` satisfy `p`. -/
theorem takeWhile_getElem_of_lt (p : ℕ → Bool) (r : List ℕ) (j : ℕ) (hj : j < r.length)
    (hjq : j < (r.takeWhile p).length) : p r[j] = true := by
  induction r generalizing j with
  | nil => simp at hj
  | cons a r ih =>
    by_cases ha : p a = true
    · rw [takeWhile_cons, if_pos ha] at hjq
      rcases j with _ | j
      · simpa using ha
      · simpa using ih j (by simpa using hj) (by simpa using hjq)
    · rw [takeWhile_cons, if_neg ha] at hjq
      simp at hjq

/-- The entry at the length of `r.takeWhile p`, if any, fails `p`. -/
theorem takeWhile_getElem_length (p : ℕ → Bool) (r : List ℕ)
    (h : (r.takeWhile p).length < r.length) : p r[(r.takeWhile p).length] = false := by
  induction r with
  | nil => simp at h
  | cons a r ih =>
    by_cases ha : p a = true
    · have h' : (r.takeWhile p).length < r.length := by
        rw [takeWhile_cons, if_pos ha] at h
        simpa using h
      simpa only [takeWhile_cons, if_pos ha, length_cons, getElem_cons_succ] using ih h'
    · simp only [takeWhile_cons, if_neg ha, length_nil, getElem_cons_zero]
      simpa using ha

/-- `r.takeWhile p` is no longer than `r`. -/
theorem length_takeWhile_le' (p : ℕ → Bool) (r : List ℕ) : (r.takeWhile p).length ≤ r.length :=
  (List.takeWhile_sublist p).length_le

/-- `bumpPos` is characterized by the two properties of a first hit. -/
theorem bumpPos_eq_of (r : List ℕ) (k q : ℕ) (hq : q ≤ r.length)
    (hlt : ∀ j (hj : j < r.length), j < q → lt k r[j] = false)
    (heq : ∀ hq' : q < r.length, lt k r[q] = true) : bumpPos lt r k = q :=
  length_takeWhile_eq_of _ r q hq (fun j hj hjq => by simpa using hlt j hj hjq)
    (fun h => by simpa using heq h)

/-- The bump position is at most the length of the row. -/
theorem bumpPos_le_length (r : List ℕ) (k : ℕ) : bumpPos lt r k ≤ r.length :=
  length_takeWhile_le' _ r

/-- `k` bumps no entry left of the bump position. -/
theorem lt_eq_false_of_lt_bumpPos (r : List ℕ) (k j : ℕ) (hj : j < r.length)
    (hjq : j < bumpPos lt r k) : lt k r[j] = false := by
  simpa using takeWhile_getElem_of_lt _ r j hj hjq

/-- `k` bumps the entry at the bump position, if there is one. -/
theorem lt_eq_true_bumpPos (r : List ℕ) (k : ℕ) (h : bumpPos lt r k < r.length) :
    lt k r[bumpPos lt r k] = true := by
  unfold bumpPos at h ⊢
  simpa using takeWhile_getElem_length (fun a => !lt k a) r h

/-- The bump position is weakly left of any entry that `k` would bump. -/
theorem bumpPos_le_of (r : List ℕ) (k q : ℕ) (hq : q < r.length) (h : lt k r[q] = true) :
    bumpPos lt r k ≤ q := by
  by_contra hc
  have := lt_eq_false_of_lt_bumpPos lt r k q hq (by omega)
  simp_all

/-- The bump position is right of a column if `k` bumps nothing up to it. -/
theorem lt_bumpPos_of (r : List ℕ) (k q : ℕ) (hq : q < r.length)
    (h : ∀ j (hj : j < r.length), j ≤ q → lt k r[j] = false) : q < bumpPos lt r k := by
  by_contra hc
  have h1 : bumpPos lt r k < r.length := by omega
  have := lt_eq_true_bumpPos lt r k h1
  simp_all [h _ h1 (by omega)]

/-- Bumping `k` into a row replaces the entry at the bump position, or appends `k`. -/
theorem rowBumpBy_eq (r : List ℕ) (k : ℕ) :
    rowBumpBy lt r k = if bumpPos lt r k < r.length then
      (r.set (bumpPos lt r k) k, some (r.getD (bumpPos lt r k) 0)) else (r ++ [k], none) := by
  induction r with
  | nil => simp [rowBumpBy, bumpPos]
  | cons a r ih =>
    by_cases h : lt k a
    · simp [rowBumpBy, bumpPos, h]
    · simp only [rowBumpBy, h, Bool.false_eq_true, if_false, ih]
      have e : bumpPos lt (a :: r) k = bumpPos lt r k + 1 := by
        simp [bumpPos, h]
      rw [e]
      by_cases hc : bumpPos lt r k < r.length
      · simp [hc]
      · simp [hc]

/-- Inserting into the empty tableau. -/
theorem rowInsertBy_nil (k : ℕ) : rowInsertBy lt [] k = [[k]] := by
  simp [rowInsertBy]

/-- Row insertion, one row at a time. -/
theorem rowInsertBy_cons (r : List ℕ) (rs : List (List ℕ)) (k : ℕ) :
    rowInsertBy lt (r :: rs) k = if bumpPos lt r k < r.length then
      r.set (bumpPos lt r k) k :: rowInsertBy lt rs (r.getD (bumpPos lt r k) 0)
      else (r ++ [k]) :: rs := by
  rw [rowInsertBy, rowBumpBy_eq]
  split_ifs <;> rfl

/-- Row insertion never gives the empty tableau. -/
theorem rowInsertBy_ne_nil (P : List (List ℕ)) (k : ℕ) : rowInsertBy lt P k ≠ [] := by
  cases P with
  | nil => simp [rowInsertBy_nil]
  | cons r rs => rw [rowInsertBy_cons]; split_ifs <;> simp

/-- Numbering the rows from `i + 1` shifts the insertion path down by one row. -/
theorem insertionPathFromBy_succ (i : ℕ) (P : List (List ℕ)) (k : ℕ) :
    insertionPathFromBy lt (i + 1) P k =
      (insertionPathFromBy lt i P k).map fun c => (c.1 + 1, c.2) := by
  induction P generalizing i k with
  | nil => simp [insertionPathFromBy]
  | cons r rs ih =>
    simp only [insertionPathFromBy]
    rcases rowBumpBy lt r k with ⟨r', _ | b⟩
    · simp
    · simp [ih]

/-- The insertion path is nonempty. -/
theorem insertionPathFromBy_ne_nil (i : ℕ) (P : List (List ℕ)) (k : ℕ) :
    insertionPathFromBy lt i P k ≠ [] := by
  cases P with
  | nil => simp [insertionPathFromBy]
  | cons r rs =>
    simp only [insertionPathFromBy]
    rcases rowBumpBy lt r k with ⟨r', _ | b⟩ <;> simp

/-- The cell added to the empty tableau. -/
theorem newCellBy_nil (k : ℕ) : newCellBy lt [] k = (0, 0) := by
  simp [newCellBy, insertionPathBy, insertionPathFromBy]

/-- The added cell, one row at a time. -/
theorem newCellBy_cons (r : List ℕ) (rs : List (List ℕ)) (k : ℕ) :
    newCellBy lt (r :: rs) k = if bumpPos lt r k < r.length then
      ((newCellBy lt rs (r.getD (bumpPos lt r k) 0)).1 + 1,
        (newCellBy lt rs (r.getD (bumpPos lt r k) 0)).2)
      else (0, r.length) := by
  simp only [newCellBy, insertionPathBy, insertionPathFromBy, rowBumpBy_eq]
  have hb : (r.takeWhile fun a => !lt k a).length = bumpPos lt r k := rfl
  split_ifs with h
  · have e := insertionPathFromBy_succ lt 0 rs (r.getD (bumpPos lt r k) 0)
    dsimp only
    simp only [Nat.zero_add] at e ⊢
    rw [e, hb]
    generalize r.getD (bumpPos lt r k) 0 = a
    have hne := insertionPathFromBy_ne_nil lt 0 rs a
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
    simp [List.getLast?_cons, List.getLast?_map, hx]
  · have : bumpPos lt r k = r.length := le_antisymm (bumpPos_le_length lt r k) (by omega)
    simp [hb, this]

end Generic

/-! ### Appending at the end of a row -/

section AppendAtRow

/-- Appending never gives the empty tableau. -/
theorem ne_nil_appendAtRow (Q : List (List ℕ)) (i u : ℕ) : appendAtRow Q i u ≠ [] := by
  cases Q with
  | nil => simp [appendAtRow]
  | cons r rs => cases i <;> simp [appendAtRow]

/-- The rows after appending `u` at the end of row `i`. -/
theorem getD_appendAtRow (Q : List (List ℕ)) (i u : ℕ) (hi : i ≤ Q.length) (m : ℕ) :
    (appendAtRow Q i u).getD m [] = if m = i then Q.getD i [] ++ [u] else Q.getD m [] := by
  induction Q generalizing i m with
  | nil =>
    simp only [length_nil, Nat.le_zero] at hi
    subst hi
    rcases m with _ | m <;> simp [appendAtRow]
  | cons r rs ih =>
    rcases i with _ | i
    · rcases m with _ | m <;> simp [appendAtRow]
    · rcases m with _ | m
      · simp [appendAtRow]
      · simp only [appendAtRow, getD_cons_succ, Nat.add_right_cancel_iff]
        exact ih i (by simpa using hi) m

/-- The shape after appending depends only on the shape before. -/
theorem map_length_appendAtRow_congr (P Q : List (List ℕ)) (h : P.map length = Q.map length)
    (i u v : ℕ) :
    (appendAtRow P i u).map length = (appendAtRow Q i v).map length := by
  induction P generalizing Q i with
  | nil =>
    cases Q with
    | nil => simp [appendAtRow]
    | cons _ _ => simp at h
  | cons r rs ih =>
    cases Q with
    | nil => simp at h
    | cons s ss =>
      simp only [map_cons, cons.injEq] at h
      rcases i with _ | i
      · simp [appendAtRow, h.1, h.2]
      · simp [appendAtRow, h.1, ih ss h.2 i]

/-- Appending adds one cell. -/
theorem sum_map_length_appendAtRow (Q : List (List ℕ)) (i u : ℕ) :
    ((appendAtRow Q i u).map length).sum = (Q.map length).sum + 1 := by
  induction Q generalizing i with
  | nil => simp [appendAtRow]
  | cons r rs ih =>
    rcases i with _ | i
    · simp [appendAtRow]; omega
    · simp [appendAtRow, ih]; omega

/-- Cancelling the same appended row from the row lengths. -/
theorem map_length_eq_of_appendAtRow (P Q : List (List ℕ)) (hP : ∀ r ∈ P, r ≠ [])
    (hQ : ∀ r ∈ Q, r ≠ []) (i u v : ℕ)
    (h : (appendAtRow P i u).map length = (appendAtRow Q i v).map length) :
    P.map length = Q.map length := by
  induction P generalizing Q i with
  | nil =>
    cases Q with
    | nil => rfl
    | cons s ss =>
      exfalso
      rcases i with _ | i
      · have := hQ s (by simp)
        simp [appendAtRow] at h
        simp_all
      · simp only [appendAtRow, map_cons, map_nil, cons.injEq] at h
        exact ne_nil_appendAtRow ss i v (List.map_eq_nil_iff.mp h.2.symm)
  | cons r rs ih =>
    cases Q with
    | nil =>
      exfalso
      rcases i with _ | i
      · have := hP r (by simp)
        simp [appendAtRow] at h
        simp_all
      · simp only [appendAtRow, map_cons, map_nil, cons.injEq] at h
        exact ne_nil_appendAtRow rs i u (List.map_eq_nil_iff.mp h.2)
    | cons s ss =>
      rcases i with _ | i
      · simp only [appendAtRow, map_cons, length_append, length_singleton, cons.injEq,
          Nat.add_right_cancel_iff] at h
        simp [h.1, h.2]
      · simp only [appendAtRow, map_cons, cons.injEq] at h
        simp only [map_cons, cons.injEq]
        exact ⟨h.1, ih ss (fun x hx => hP x (by simp [hx])) (fun x hx => hQ x (by simp [hx])) i
          h.2⟩

end AppendAtRow

/-! ### The shape of a row insertion, for an arbitrary comparison -/

section Shape

variable (lt : ℕ → ℕ → Bool)

/-- The new cell is in an existing row or in the row just below the tableau. -/
theorem newCellBy_fst_le_length (P : List (List ℕ)) (k : ℕ) :
    (newCellBy lt P k).1 ≤ P.length := by
  induction P generalizing k with
  | nil => simp [newCellBy_nil]
  | cons r rs ih =>
    rw [newCellBy_cons]
    split_ifs
    · simpa using ih _
    · simp

/-- The new cell is at the end of its row. -/
theorem newCellBy_snd (P : List (List ℕ)) (k : ℕ) :
    (newCellBy lt P k).2 = (P.getD (newCellBy lt P k).1 []).length := by
  induction P generalizing k with
  | nil => simp [newCellBy_nil]
  | cons r rs ih =>
    rw [newCellBy_cons]
    split_ifs
    · simpa using ih _
    · simp

/-- Row insertion adds one cell, at the end of the row of the new cell. -/
theorem map_length_rowInsertBy (P : List (List ℕ)) (k x : ℕ) :
    (rowInsertBy lt P k).map length = (appendAtRow P (newCellBy lt P k).1 x).map length := by
  induction P generalizing k with
  | nil => simp [rowInsertBy_nil, appendAtRow]
  | cons r rs ih =>
    rw [rowInsertBy_cons, newCellBy_cons]
    split_ifs
    · simp only [map_cons, length_set, appendAtRow, cons.injEq, true_and]
      rw [ih]
    · simp [appendAtRow]

end Shape

/-! ### Rows -/

section Rows

/-- The entries of `r.set p k`. -/
theorem getD_set_of_lt (r : List ℕ) (p k j : ℕ) (hp : p < r.length) :
    (r.set p k).getD j 0 = if p = j then k else r.getD j 0 := by
  by_cases hj : j < r.length
  · rw [getD_eq_getElem _ _ (by simpa using hj), getElem_set, getD_eq_getElem _ _ hj]
  · rw [getD_eq_default _ _ (by simp; omega), getD_eq_default _ _ (by omega)]
    split_ifs <;> omega

/-- The entries of `r ++ [k]`. -/
theorem getD_append_singleton (r : List ℕ) (k j : ℕ) :
    (r ++ [k]).getD j 0 = if j = r.length then k else r.getD j 0 := by
  by_cases hj : j < r.length
  · rw [getD_append _ _ _ _ hj, if_neg (by omega)]
  · rw [getD_append_right _ _ _ _ (by omega)]
    split_ifs with h
    · subst h; simp
    · rw [getD_eq_default _ _ (by simp; omega), getD_eq_default _ _ (by omega)]

/-- Replacing an entry of a strictly increasing row by a value between its neighbours. -/
theorem pairwise_set_of (r : List ℕ) (hr : r.Pairwise (· < ·)) (p k : ℕ)
    (hl : ∀ j (hj : j < r.length), j < p → r[j] < k)
    (hg : ∀ j (hj : j < r.length), p < j → k < r[j]) : (r.set p k).Pairwise (· < ·) := by
  rw [pairwise_iff_getElem] at hr ⊢
  intro i j hi hj hij
  simp only [length_set] at hi hj
  rw [getElem_set, getElem_set]
  split_ifs with h1 h2 h2
  · omega
  · exact hg j hj (by omega)
  · exact hl i hi (by omega)
  · exact hr i j hi hj hij

/-- Appending a value larger than every entry of a strictly increasing row. -/
theorem pairwise_append_singleton_of (r : List ℕ) (hr : r.Pairwise (· < ·)) (k : ℕ)
    (hl : ∀ j (hj : j < r.length), r[j] < k) : (r ++ [k]).Pairwise (· < ·) := by
  rw [pairwise_append]
  refine ⟨hr, by simp, fun a ha b hb => ?_⟩
  simp only [mem_singleton] at hb
  subst hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  exact hl j hj

end Rows

/-! ### Dual tableaux and dual row insertion (Steps 1 and 2 of the proof of Theorem 7.14.2) -/

section Dual

/-- The row `s` may sit below the row `r` in a tableau with weakly increasing columns. -/
def WBelow (r s : List ℕ) : Prop :=
  s.length ≤ r.length ∧ ∀ j < s.length, r.getD j 0 ≤ s.getD j 0

/-- A dual tableau, given by its rows: nonempty strictly increasing rows and weakly increasing
columns (the tableaux `P` with `Pᵗ` an SSYT, p. 332). -/
def IsDualRows (P : List (List ℕ)) : Prop :=
  (∀ r ∈ P, r ≠ [] ∧ r.Pairwise (· < ·)) ∧ P.IsChain WBelow

/-- The empty tableau is dual. -/
theorem isDualRows_nil : IsDualRows [] := ⟨by simp, by simp⟩

/-- A tableau is dual iff its first row is good, may sit above the second, and the rest is
dual. -/
theorem isDualRows_cons_iff (r : List ℕ) (rs : List (List ℕ)) :
    IsDualRows (r :: rs) ↔
      (r ≠ [] ∧ r.Pairwise (· < ·)) ∧ WBelow r (rs.headD []) ∧ IsDualRows rs := by
  cases rs with
  | nil => simp [IsDualRows, WBelow]
  | cons s ss =>
    simp only [IsDualRows, mem_cons, forall_eq_or_imp, isChain_cons_cons, headD_cons]
    tauto

/-- `k` bumps `a` in dual insertion iff `k ≤ a`. -/
theorem rskStarLt_eq_true (k a : ℕ) : rskStarLt k a = true ↔ k ≤ a := by
  simp [rskStarLt]

/-- `k` does not bump `a` in dual insertion iff `a < k`. -/
theorem rskStarLt_eq_false (k a : ℕ) : rskStarLt k a = false ↔ a < k := by
  simp [rskStarLt]

/-- Shorthand for the dual bump position. -/
local notation "sPos" => bumpPos rskStarLt

/-- Entries left of the dual bump position are `< k`. -/
theorem lt_of_lt_sPos (r : List ℕ) (k j : ℕ) (hj : j < r.length) (hjp : j < sPos r k) :
    r[j] < k :=
  (rskStarLt_eq_false _ _).mp (lt_eq_false_of_lt_bumpPos _ r k j hj hjp)

/-- The entry at the dual bump position is `≥ k`. -/
theorem le_at_sPos (r : List ℕ) (k : ℕ) (h : sPos r k < r.length) : k ≤ r[sPos r k] :=
  (rskStarLt_eq_true _ _).mp (lt_eq_true_bumpPos _ r k h)

/-- The dual bump position is weakly left of any entry `≥ k`. -/
theorem sPos_le_of (r : List ℕ) (k q : ℕ) (hq : q < r.length) (h : k ≤ r[q]) : sPos r k ≤ q :=
  bumpPos_le_of _ r k q hq ((rskStarLt_eq_true _ _).mpr h)

/-- The dual bump position is right of a column up to which all entries are `< k`. -/
theorem lt_sPos_of (r : List ℕ) (k q : ℕ) (hq : q < r.length)
    (h : ∀ j (hj : j < r.length), j ≤ q → r[j] < k) : q < sPos r k :=
  lt_bumpPos_of _ r k q hq fun j hj hjq => (rskStarLt_eq_false _ _).mpr (h j hj hjq)

/-- If `k` bumps nothing, it lands at the end of the row. -/
theorem sPos_eq_length (r : List ℕ) (k : ℕ) (h : ¬ sPos r k < r.length) : sPos r k = r.length :=
  le_antisymm (bumpPos_le_length _ r k) (by omega)

/-- A row below is no longer. -/
theorem WBelow.length_le {r s : List ℕ} (h : WBelow r s) : s.length ≤ r.length := h.1

/-- Columns weakly increase from a row to the row below. -/
theorem WBelow.getElem_le {r s : List ℕ} (h : WBelow r s) (j : ℕ) (hj : j < s.length) :
    r[j]'(lt_of_lt_of_le hj h.1) ≤ s[j] := by
  have := h.2 j hj
  rwa [getD_eq_getElem _ _ hj, getD_eq_getElem _ _ (lt_of_lt_of_le hj h.1)] at this

/-- The element bumped from column `p` of `r` lands in the next row `s` weakly left of `p`. -/
theorem sPos_le_of_wBelow {r s : List ℕ} (h : WBelow r s) (p : ℕ) (hp : p < r.length) :
    sPos s r[p] ≤ p := by
  by_cases hs : p < s.length
  · exact sPos_le_of s _ p hs (h.getElem_le p hs)
  · exact le_trans (bumpPos_le_length _ s _) (by omega)

/-- Decreasing entries of the upper row keeps `WBelow`. -/
theorem wBelow_of_le {r r' s : List ℕ} (h : WBelow r s) (hl : r'.length = r.length)
    (hle : ∀ j, r'.getD j 0 ≤ r.getD j 0) : WBelow r' s :=
  ⟨hl ▸ h.1, fun j hj => le_trans (hle j) (h.2 j hj)⟩

/-- Lengthening the upper row keeps `WBelow`. -/
theorem wBelow_append_singleton {r s : List ℕ} (h : WBelow r s) (k : ℕ) : WBelow (r ++ [k]) s :=
  ⟨by simp; have := h.1; omega, fun j hj => by
    rw [getD_append _ _ _ _ (lt_of_lt_of_le hj h.1)]; exact h.2 j hj⟩

/-- `getD` inside the row is indexing. -/
theorem getD_of_lt (r : List ℕ) (j : ℕ) (hj : j < r.length) : r.getD j 0 = r[j] :=
  getD_eq_getElem _ _ hj

/-- **Step 1**: dual row insertion keeps a dual tableau dual, and the new top row may sit below
any row `u` that the old top row could, provided `u` has an entry `≤ k` above the cell where `k`
lands. -/
theorem isDualRows_rowInsertBy (P : List (List ℕ)) (hP : IsDualRows P) (k : ℕ) :
    IsDualRows (rowInsertBy rskStarLt P k) ∧
      ∀ u : List ℕ, WBelow u (P.headD []) → (hu : sPos (P.headD []) k < u.length) →
        u[sPos (P.headD []) k] ≤ k → WBelow u ((rowInsertBy rskStarLt P k).headD []) := by
  induction P generalizing k with
  | nil =>
    refine ⟨?_, fun u _ hu hk => ?_⟩
    · rw [rowInsertBy_nil, isDualRows_cons_iff]
      exact ⟨⟨by simp, by simp⟩, by simp [WBelow], isDualRows_nil⟩
    · rw [rowInsertBy_nil]
      simp only [headD_nil, bumpPos, takeWhile_nil, length_nil] at hu hk
      refine ⟨by simp; omega, fun j hj => ?_⟩
      simp only [headD_cons, length_singleton, Nat.lt_one_iff] at hj
      subst hj
      change u.getD 0 0 ≤ [k].getD 0 0
      rw [getD_of_lt u 0 hu]
      exact hk
  | cons r rs ih =>
    rw [isDualRows_cons_iff] at hP
    obtain ⟨⟨hr0, hr⟩, hrs, hP⟩ := hP
    simp only [headD_cons]
    rw [rowInsertBy_cons]
    split_ifs with hp
    · -- `k` bumps `a = r[p]`
      change sPos r k < r.length at hp
      set p := sPos r k with hpdef
      have hpd : r.getD p 0 = r[p] := getD_of_lt r p hp
      rw [hpd]
      set a := r[p] with ha
      have hka : k ≤ a := le_at_sPos r k hp
      obtain ⟨ih1, ih2⟩ := ih hP a
      have hq : sPos (rs.headD []) a ≤ p := sPos_le_of_wBelow hrs p hp
      have hlen : (r.set p k).length = r.length := length_set
      have hset : ∀ j, (r.set p k).getD j 0 = if p = j then k else r.getD j 0 :=
        fun j => getD_set_of_lt r p k j hp
      have hle : ∀ j, (r.set p k).getD j 0 ≤ r.getD j 0 := by
        intro j; rw [hset]; split_ifs with h
        · subst h; rw [hpd]; exact hka
        · exact le_rfl
      have hrow : r.set p k ≠ [] ∧ (r.set p k).Pairwise (· < ·) := by
        refine ⟨by simpa using hr0, pairwise_set_of r hr p k (fun j hj hjp =>
          lt_of_lt_sPos r k j hj hjp) (fun j hj hjp => ?_)⟩
        exact lt_of_le_of_lt hka (pairwise_iff_getElem.mp hr p j hp hj hjp)
      refine ⟨?_, fun u hu hpu hk => ?_⟩
      · rw [isDualRows_cons_iff]
        refine ⟨hrow, ?_, ih1⟩
        refine ih2 (r.set p k) (wBelow_of_le hrs hlen hle) (by rw [hlen]; omega) ?_
        rw [← getD_of_lt _ _ (by rw [hlen]; omega), hset]
        split_ifs with h
        · exact hka
        · rw [getD_of_lt r _ (by omega)]
          exact le_of_lt (pairwise_iff_getElem.mp hr _ p (by omega) hp (by omega))
      · simp only [headD_cons]
        refine ⟨by rw [hlen]; exact hu.1, fun j hj => ?_⟩
        rw [hset]
        split_ifs with h
        · subst h
          rw [getD_of_lt u _ hpu]; exact hk
        · exact hu.2 j (by rw [hlen] at hj; exact hj)
    · -- `k` is appended to the first row
      have hpe : sPos r k = r.length := sPos_eq_length r k hp
      have hall : ∀ j (hj : j < r.length), r[j] < k := fun j hj =>
        lt_of_lt_sPos r k j hj (by omega)
      refine ⟨?_, fun u hu hpu hk => ?_⟩
      · rw [isDualRows_cons_iff]
        exact ⟨⟨by simp, pairwise_append_singleton_of r hr k hall⟩,
          wBelow_append_singleton hrs k, hP⟩
      · simp only [headD_cons]
        refine ⟨by simp; omega, fun j hj => ?_⟩
        rw [getD_append_singleton]
        split_ifs with h
        · subst h
          rw [getD_of_lt u r.length (by omega)]
          have e2 : u[r.length]'(by omega) = u[sPos r k] := by simp [hpe]
          rw [e2]; exact hk
        · exact hu.2 j (by simp at hj; omega)

/-- Dual row insertion keeps a tableau dual. -/
theorem isDualRows_rowInsertBy' (P : List (List ℕ)) (hP : IsDualRows P) (k : ℕ) :
    IsDualRows (rowInsertBy rskStarLt P k) :=
  (isDualRows_rowInsertBy P hP k).1

/-- The insertion path of a dual row insertion moves weakly left: the new cell lies weakly left
of the column where `k` lands in the first row. -/
theorem newCellBy_snd_le_sPos (P : List (List ℕ)) (hP : IsDualRows P) (k : ℕ) :
    (newCellBy rskStarLt P k).2 ≤ sPos (P.headD []) k := by
  induction P generalizing k with
  | nil => simp [newCellBy_nil]
  | cons r rs ih =>
    rw [isDualRows_cons_iff] at hP
    rw [newCellBy_cons]
    split_ifs with hp
    · change sPos r k < r.length at hp
      rw [getD_of_lt r _ hp]
      exact le_trans (ih hP.2.2 _) (sPos_le_of_wBelow hP.2.1 _ hp)
    · simp [sPos_eq_length r k hp]

/-- **Step 2(a)**: if `j < k`, the cell added by `(P ← j) ← k` is strictly right of the cell
added by `P ← j`. -/
theorem newCellBy_snd_lt_of_lt (P : List (List ℕ)) (hP : IsDualRows P) {j k : ℕ}
    (hjk : j < k) :
    (newCellBy rskStarLt P j).2 <
      (newCellBy rskStarLt (rowInsertBy rskStarLt P j) k).2 := by
  induction P generalizing j k with
  | nil =>
    rw [rowInsertBy_nil, newCellBy_nil, newCellBy_cons]
    have h0 : sPos [j] k = 1 := bumpPos_eq_of _ [j] k 1 (by simp)
      (fun i hi _ => by
        simp only [length_singleton, Nat.lt_one_iff] at hi; subst hi
        simpa [rskStarLt] using hjk) (by simp)
    simp [h0]
  | cons r rs ih =>
    have hP' := hP
    rw [isDualRows_cons_iff] at hP
    obtain ⟨⟨_, hr⟩, hrs, hP⟩ := hP
    rw [rowInsertBy_cons]
    split_ifs with hp
    · change sPos r j < r.length at hp
      set p := sPos r j with hpdef
      rw [newCellBy_cons, newCellBy_cons, if_pos hp, getD_of_lt r p hp]
      set a := r[p] with ha
      have hja : j ≤ a := le_at_sPos r j hp
      have hlen : (r.set p j).length = r.length := length_set
      have hq : p < sPos (r.set p j) k := by
        refine lt_sPos_of _ k p (by rw [hlen]; exact hp) (fun i hi hip => ?_)
        rw [getElem_set]
        split_ifs with h
        · exact hjk
        · exact lt_trans (lt_of_lt_sPos r j i (by rw [hlen] at hi; exact hi) (by omega)) hjk
      split_ifs with hq'
      · set q := sPos (r.set p j) k
        have hqd : (r.set p j).getD q 0 = r[q]'(by rw [hlen] at hq'; exact hq') := by
          rw [getD_set_of_lt r p j q hp, if_neg (by omega), getD_of_lt]
        rw [hqd]
        have hab : a < r[q]'(by rw [hlen] at hq'; exact hq') :=
          pairwise_iff_getElem.mp hr p q hp _ hq
        exact ih hP hab
      · have h1 := newCellBy_snd_le_sPos rs hP a
        have h2 : sPos (rs.headD []) a ≤ p := sPos_le_of_wBelow hrs p hp
        simp only [hlen]
        omega
    · have hpe : sPos r j = r.length := sPos_eq_length r j hp
      rw [newCellBy_cons, newCellBy_cons, if_neg hp]
      have h0 : sPos (r ++ [j]) k = r.length + 1 := by
        refine bumpPos_eq_of _ _ k _ (by simp) (fun i hi hil => ?_) (fun h => by simp at h)
        rw [rskStarLt_eq_false, getElem_append]
        split_ifs with h
        · exact lt_trans (lt_of_lt_sPos r j i h (by omega)) hjk
        · simp only [length_append, length_singleton] at hi
          have : i - r.length = 0 := by omega
          simp only [this, getElem_singleton]; exact hjk
      rw [if_neg (by simp [h0])]
      simp

/-- **Step 2(b)**, in the form used for the inverse: if `k ≤ j`, the cell added by
`(P ← j) ← k` is weakly left of the cell added by `P ← j`. -/
theorem newCellBy_snd_le_of_le (P : List (List ℕ)) (hP : IsDualRows P) {j k : ℕ}
    (hkj : k ≤ j) :
    (newCellBy rskStarLt (rowInsertBy rskStarLt P j) k).2 ≤
      (newCellBy rskStarLt P j).2 := by
  induction P generalizing j k with
  | nil =>
    rw [rowInsertBy_nil, newCellBy_nil, newCellBy_cons]
    have h0 : sPos [j] k = 0 := bumpPos_eq_of _ [j] k 0 (by simp) (fun i _ hi => by omega)
      (fun _ => by simpa [rskStarLt] using hkj)
    simp [h0, newCellBy_nil]
  | cons r rs ih =>
    have hP' := hP
    rw [isDualRows_cons_iff] at hP
    obtain ⟨⟨_, hr⟩, hrs, hP⟩ := hP
    have hPj := isDualRows_rowInsertBy' _ hP' j
    rw [rowInsertBy_cons] at hPj ⊢
    split_ifs with hp
    · change sPos r j < r.length at hp
      set p := sPos r j with hpdef
      rw [newCellBy_cons, newCellBy_cons, if_pos hp, getD_of_lt r p hp]
      set a := r[p] with ha
      have hja : j ≤ a := le_at_sPos r j hp
      have hlen : (r.set p j).length = r.length := length_set
      have hq : sPos (r.set p j) k ≤ p :=
        sPos_le_of _ k p (by rw [hlen]; exact hp) (by rw [getElem_set_self]; exact hkj)
      rw [if_pos (by omega)]
      set q := sPos (r.set p j) k
      have hb : (r.set p j).getD q 0 ≤ a := by
        rw [getD_set_of_lt r p j q hp]
        split_ifs with h
        · exact hja
        · rw [getD_of_lt r q (by omega)]
          exact le_of_lt (pairwise_iff_getElem.mp hr q p (by omega) hp (by omega))
      exact ih hP hb
    · have hpe : sPos r j = r.length := sPos_eq_length r j hp
      rw [newCellBy_cons _ r, if_neg hp]
      rw [if_neg hp] at hPj
      have h1 := newCellBy_snd_le_sPos _ hPj k
      simp only [headD_cons] at h1
      have h2 : sPos (r ++ [j]) k ≤ r.length :=
        sPos_le_of _ k r.length (by simp) (by simpa using hkj)
      simp only
      omega

end Dual

/-! ### Reverse dual bumping (Step 4 of the proof of Theorem 7.14.2) -/

section Unbump

local notation "sPos" => bumpPos rskStarLt

/-- The column of the rightmost entry `≤ a` of a strictly increasing row `s`. -/
def reverseDualBumpPos (s : List ℕ) (a : ℕ) : ℕ := (s.takeWhile fun b => decide (b ≤ a)).length - 1

/-- Reverse dual row insertion from the last cell of row `i`: remove that cell's entry and let
it bump upwards, each element replacing the rightmost entry `≤` it in the row above; returns the
smaller tableau and the element leaving the first row. -/
def reverseDualRowInsert : List (List ℕ) → ℕ → List (List ℕ) × ℕ
  | [], _ => ([], 0)
  | s :: rest, 0 => (if s.dropLast = [] then rest else s.dropLast :: rest, s.getLastD 0)
  | s :: rest, n + 1 =>
    ((s.set (reverseDualBumpPos s (reverseDualRowInsert rest n).2)
        (reverseDualRowInsert rest n).2) ::
        (reverseDualRowInsert rest n).1,
      s.getD (reverseDualBumpPos s (reverseDualRowInsert rest n).2) 0)

/-- `reverseDualBumpPos s a` is the column of the rightmost entry `≤ a`. -/
theorem reverseDualBumpPos_eq_of (s : List ℕ) (hs : s.Pairwise (· < ·)) (a p : ℕ)
    (hp : p < s.length) (hpa : s[p] ≤ a) (hnext : ∀ h : p + 1 < s.length, a < s[p + 1]) :
    reverseDualBumpPos s a = p := by
  unfold reverseDualBumpPos
  rw [length_takeWhile_eq_of _ s (p + 1) (by omega) (fun j hj hjp => ?_) (fun h => ?_)]
  · rfl
  · simp only [decide_eq_true_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjp with h | h
    · exact le_trans (le_of_lt (pairwise_iff_getElem.mp hs j p hj hp h)) hpa
    · subst h; exact hpa
  · simpa using hnext h

/-- `s.takeWhile P` is at least as long as a prefix all of whose entries satisfy `P`. -/
theorem le_length_takeWhile_of (P : ℕ → Bool) (s : List ℕ) (m : ℕ) (hm : m ≤ s.length)
    (h : ∀ j (hj : j < s.length), j < m → P s[j] = true) : m ≤ (s.takeWhile P).length := by
  by_contra hc
  have hL : (s.takeWhile P).length < s.length := by omega
  have := takeWhile_getElem_length P s hL
  rw [h _ hL (by omega)] at this
  exact absurd this (by simp)

/-- The properties of `reverseDualBumpPos s a` when some entry of `s` at column `q` is `≤ a`. -/
theorem reverseDualBumpPos_spec (s : List ℕ) (hs : s.Pairwise (· < ·)) (a q : ℕ) (hq : q < s.length)
    (hqa : s[q] ≤ a) :
    q ≤ reverseDualBumpPos s a ∧
      ∃ hp : reverseDualBumpPos s a < s.length, s[reverseDualBumpPos s a] ≤ a ∧
      ∀ j (hj : j < s.length), reverseDualBumpPos s a < j → a < s[j] := by
  have hL := le_length_takeWhile_of (fun b => decide (b ≤ a)) s (q + 1) (by omega)
    (fun j hj hjq => by
      simp only [decide_eq_true_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjq with h | h
      · exact le_trans (le_of_lt (pairwise_iff_getElem.mp hs j q hj hq h)) hqa
      · subst h; exact hqa)
  have hL2 := length_takeWhile_le' (fun b => decide (b ≤ a)) s
  unfold reverseDualBumpPos
  refine ⟨by omega, by omega, ?_, fun j hj hpj => ?_⟩
  · have := takeWhile_getElem_of_lt (fun b => decide (b ≤ a)) s _ (by omega)
      (show (s.takeWhile fun b => decide (b ≤ a)).length - 1 < _ by omega)
    simpa using this
  · by_cases hL3 : (s.takeWhile fun b => decide (b ≤ a)).length < s.length
    · have h1 := takeWhile_getElem_length (fun b => decide (b ≤ a)) s hL3
      simp only [decide_eq_false_iff_not, not_le] at h1
      rcases Nat.lt_or_ge (s.takeWhile fun b => decide (b ≤ a)).length j with h | h
      · exact lt_trans h1 (pairwise_iff_getElem.mp hs _ j hL3 hj h)
      · have : j = (s.takeWhile fun b => decide (b ≤ a)).length := by omega
        subst this; exact h1
    · omega

/-- Reverse bumping from the new cell undoes a dual row insertion. -/
theorem reverseDualRowInsert_rowInsertBy (P : List (List ℕ)) (hP : IsDualRows P) (k : ℕ) :
    reverseDualRowInsert (rowInsertBy rskStarLt P k) (newCellBy rskStarLt P k).1 = (P, k) := by
  induction P generalizing k with
  | nil => simp [rowInsertBy_nil, newCellBy_nil, reverseDualRowInsert]
  | cons r rs ih =>
    rw [isDualRows_cons_iff] at hP
    obtain ⟨⟨hr0, hr⟩, hrs, hP⟩ := hP
    rw [rowInsertBy_cons, newCellBy_cons]
    split_ifs with hp
    · rw [getD_of_lt r _ hp]
      simp only [reverseDualRowInsert, ih hP]
      set p := sPos r k
      have hka : k ≤ r[p] := le_at_sPos r k hp
      have hlen : (r.set p k).length = r.length := length_set
      have hu : reverseDualBumpPos (r.set p k) r[p] = p := by
        refine reverseDualBumpPos_eq_of _ (pairwise_set_of r hr p k (fun j hj hjp =>
          lt_of_lt_sPos r k j hj hjp) (fun j hj hjp => lt_of_le_of_lt hka
            (pairwise_iff_getElem.mp hr p j hp hj hjp))) _ p (by rw [hlen]; exact hp)
          (by rw [getElem_set_self]; exact hka) (fun h => ?_)
        rw [getElem_set_ne (by omega)]
        exact pairwise_iff_getElem.mp hr p (p + 1) hp (by rw [hlen] at h; exact h) (by omega)
      rw [hu, set_set, getD_set_of_lt r p k p hp, if_pos rfl]
      simp
    · simp [reverseDualRowInsert, hr0]

/-- The first row after a row insertion. -/
theorem headD_rowInsertBy_eq_ite (lt : ℕ → ℕ → Bool) (P : List (List ℕ)) (a : ℕ) :
    (rowInsertBy lt P a).headD [] =
      if bumpPos lt (P.headD []) a < (P.headD []).length then
        (P.headD []).set (bumpPos lt (P.headD []) a) a else P.headD [] ++ [a] := by
  cases P with
  | nil => simp [rowInsertBy_nil, bumpPos]
  | cons r rs => simp only [headD_cons]; rw [rowInsertBy_cons]; split_ifs with h <;> simp [h]

/-- Row `0` is the first row. -/
theorem getD_zero_eq_headD (l : List (List ℕ)) : l.getD 0 [] = l.headD [] := by
  cases l <;> rfl

/-- **Reverse bumping**: from a corner, the inverse procedure produces a dual tableau and an
entry whose dual row insertion gives back the tableau, adding that corner. -/
theorem rowInsertBy_reverseDualRowInsert (P : List (List ℕ)) (hP : IsDualRows P) (i : ℕ)
    (hi : i < P.length)
    (hc : (P.getD (i + 1) []).length < (P.getD i []).length) :
    IsDualRows (reverseDualRowInsert P i).1 ∧
      rowInsertBy rskStarLt (reverseDualRowInsert P i).1 (reverseDualRowInsert P i).2 = P ∧
      newCellBy rskStarLt (reverseDualRowInsert P i).1 (reverseDualRowInsert P i).2 =
        (i, (P.getD i []).length - 1) := by
  induction P generalizing i with
  | nil => simp at hi
  | cons s rest ih =>
    have hP' := hP
    rw [isDualRows_cons_iff] at hP
    obtain ⟨⟨hs0, hs⟩, hst, hP⟩ := hP
    rcases i with _ | n
    · obtain ⟨s', k, hsk⟩ := (List.eq_nil_or_concat s).resolve_left hs0
      rw [concat_eq_append] at hsk
      subst hsk
      have hall : ∀ j (hj : j < s'.length), s'[j] < k := by
        intro j hj
        have := pairwise_iff_getElem.mp hs j s'.length (by simp; omega) (by simp)
          (by omega)
        simpa [getElem_append_left hj] using this
      have hpos : sPos s' k = s'.length :=
        bumpPos_eq_of _ s' k _ le_rfl (fun j hj _ => (rskStarLt_eq_false _ _).mpr (hall j hj))
          (fun h => absurd h (lt_irrefl _))
      by_cases he : s' = []
      · subst he
        have hrest : rest = [] := by
          cases rest with
          | nil => rfl
          | cons t ts =>
            exfalso
            have := (hP.1 t (by simp)).1
            simp only [getD_cons_succ, getD_cons_zero, nil_append, length_singleton,
              Nat.lt_one_iff] at hc
            exact this (List.eq_nil_of_length_eq_zero hc)
        subst hrest
        simp [reverseDualRowInsert, rowInsertBy_nil, newCellBy_nil, isDualRows_nil]
      · simp only [reverseDualRowInsert, dropLast_concat, he, if_false, getLastD_concat]
        refine ⟨?_, ?_, ?_⟩
        · rw [isDualRows_cons_iff]
          refine ⟨⟨he, hs.sublist (List.sublist_append_left _ _)⟩, ?_, hP⟩
          simp only [getD_cons_succ, getD_cons_zero, length_append, length_singleton,
            getD_zero_eq_headD] at hc
          refine ⟨by omega, fun j hj => ?_⟩
          have := hst.2 j hj
          rwa [getD_append _ _ _ _ (by omega)] at this
        · rw [rowInsertBy_cons, if_neg (by omega)]
        · rw [newCellBy_cons, if_neg (by omega)]
          simp
    · simp only [length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [getD_cons_succ] at hc ⊢
      obtain ⟨ih1, ih2, ih3⟩ := ih hP n hi hc
      simp only [reverseDualRowInsert]
      set a := (reverseDualRowInsert rest n).2 with ha
      set P' := (reverseDualRowInsert rest n).1 with hP'def
      -- the first row `t` of `rest` and the first row `t'` of `P'`
      have ht := headD_rowInsertBy_eq_ite rskStarLt P' a
      rw [ih2] at ht
      set t' := P'.headD [] with ht'
      set q := sPos t' a with hq
      have hrestne : rest ≠ [] := by rintro rfl; simp at hi
      have htrow : rest.headD [] ≠ [] ∧ (rest.headD []).Pairwise (· < ·) := by
        cases rest with
        | nil => exact absurd rfl hrestne
        | cons t ts => exact hP.1 t (by simp)
      set t := rest.headD [] with htdef
      have hqt : ∃ hq : q < t.length, t[q] = a := by
        rw [ht]
        split_ifs with h
        · exact ⟨by simpa using h, by simp⟩
        · have : q = t'.length := le_antisymm (bumpPos_le_length _ t' a) (by omega)
          exact ⟨by simp; omega, by simp [this]⟩
      obtain ⟨hqlt, hqa⟩ := hqt
      have hqs : q < s.length := lt_of_lt_of_le hqlt hst.1
      have hsq : s[q] ≤ a := hqa ▸ hst.getElem_le q hqlt
      obtain ⟨hqp, hp, hpa, hgt⟩ := reverseDualBumpPos_spec s hs a q hqs hsq
      set p := reverseDualBumpPos s a with hpdef
      have hlen : (s.set p a).length = s.length := length_set
      have hpos : sPos (s.set p a) s[p] = p := by
        refine bumpPos_eq_of _ _ _ p (by rw [hlen]; omega) (fun j hj hjp => ?_) (fun h => ?_)
        · rw [rskStarLt_eq_false, getElem_set_ne (by omega)]
          exact pairwise_iff_getElem.mp hs j p (by rw [hlen] at hj; exact hj) hp hjp
        · rw [rskStarLt_eq_true, getElem_set_self]; exact hpa
      rw [getD_of_lt s p hp]
      refine ⟨?_, ?_, ?_⟩
      · rw [isDualRows_cons_iff]
        refine ⟨⟨by simpa using hs0, pairwise_set_of s hs p a (fun j hj hjp =>
          lt_of_lt_of_le (pairwise_iff_getElem.mp hs j p hj hp hjp) hpa) hgt⟩, ?_, ih1⟩
        -- the new first row `s.set p a` may sit above `t'`
        have hlt' : t'.length ≤ t.length := by
          rw [ht]; split_ifs <;> simp
        refine ⟨by rw [hlen]; exact le_trans hlt' hst.1, fun j hj => ?_⟩
        have hjt : j < t.length := lt_of_lt_of_le hj hlt'
        have ht'j : j ≠ q → t'.getD j 0 = t.getD j 0 := by
          intro hjq
          rw [ht]
          split_ifs with h
          · rw [getD_set_of_lt _ _ _ _ h, if_neg (Ne.symm hjq)]
          · rw [getD_append _ _ _ _ hj]
        rw [getD_set_of_lt s p a j hp]
        split_ifs with hpj
        · subst hpj
          by_cases hpq : p = q
          · rw [getD_of_lt t' _ hj]
            have := le_at_sPos t' a (by rw [← hq, ← hpq]; exact hj)
            simpa [← hq, hpq] using this
          · rw [ht'j hpq, getD_of_lt t _ hjt]
            rw [← hqa]
            exact le_of_lt (pairwise_iff_getElem.mp htrow.2 q p hqlt hjt (by omega))
        · by_cases hjq : j = q
          · subst hjq
            rw [getD_of_lt s _ hqs, getD_of_lt t' _ hj]
            exact le_trans hsq (le_at_sPos t' a (by rw [← hq]; exact hj))
          · rw [ht'j hjq]
            exact hst.2 j hjt
      · rw [rowInsertBy_cons, hpos, if_pos (by rw [hlen]; exact hp), getD_set_of_lt s p a p hp,
          if_pos rfl, ih2, set_set, set_getElem_self]
      · rw [newCellBy_cons, hpos, if_pos (by rw [hlen]; exact hp), getD_set_of_lt s p a p hp,
          if_pos rfl, ih3]

end Unbump

end EnumerativeCombinatorics
