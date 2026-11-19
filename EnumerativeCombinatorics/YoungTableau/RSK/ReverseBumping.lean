/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.RowInsertion

/-!
# Reverse bumping (Section 7.11, p. 320)

Row insertion `P ← k` can be undone once the row of the added cell is known (Stanley,
*Enumerative Combinatorics* Vol. 2, p. 320): remove the last entry `x` of that row; in each row
above, from the bottom up, `x` replaces the rightmost entry smaller than `x`, and the replaced
entry becomes the new `x`; the entry finally pushed out of the top row is `k`.

On row lists this is `reverseRowInsert`. We show that it inverts row insertion
(`reverseRowInsert_rowInsertBy`), and that reverse bumping at a corner of a semistandard row list
gives a semistandard row list whose insertion is the original one, adding that corner
(`reverseRowInsert_spec`). Together with the dictionary between semistandard row lists and Mathlib's
semistandard Young tableaux (`isSSYTRows_ssytRows`, `IsSSYTRows.ssytRows_tableau`)
this gives the two facts of p. 320 used in the proof of Theorem 7.11.5.

## Main results

* `rowInsert_injective_of_newCell_eq`: row insertion is injective once the added cell is known.
* `exists_rowInsert_eq_of_corner`: every corner is the cell added by some row insertion.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- The row (`0`-based) of the cell added by the row insertion `P ← k`. -/
def insDepth : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | r :: rs, k =>
    match (rowBump r k).2 with
    | none => 0
    | some b => insDepth rs b + 1

section

/-! ### Reverse bumping -/

/-- Reverse bump of `x` into one weakly increasing row: `x` replaces the rightmost entry smaller
than `x`, which is returned. -/
def reverseRowBump : List ℕ → ℕ → List ℕ × ℕ
  | [], x => ([], x)
  | [a], x => ([x], a)
  | a :: b :: r, x =>
    if x ≤ b then (x :: b :: r, a) else
      (a :: (reverseRowBump (b :: r) x).1, (reverseRowBump (b :: r) x).2)

/-- Reverse bumping in a row list, starting from the last entry of row `r` (dropping that row if
it becomes empty); returns the new row list and the entry pushed out of the top row. -/
def reverseRowInsert : List (List ℕ) → ℕ → List (List ℕ) × ℕ
  | [], _ => ([], 0)
  | row :: rs, 0 => (if row.length = 1 then rs else row.dropLast :: rs, row.getLastD 0)
  | row :: rs, r + 1 =>
    ((reverseRowBump row (reverseRowInsert rs r).2).1 :: (reverseRowInsert rs r).1,
      (reverseRowBump row (reverseRowInsert rs r).2).2)

/-! ### One row -/

/-- Bumping into `p ++ l` passes over a prefix `p` of entries at most `k`. -/
theorem rowBumpBy_append (p l : List ℕ) (k : ℕ) (hp : ∀ a ∈ p, a ≤ k) :
    rowBumpBy rskLt (p ++ l) k = (p ++ (rowBumpBy rskLt l k).1, (rowBumpBy rskLt l k).2) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : ¬ k < a := Nat.not_lt.2 (hp a (by simp))
    simp [rowBumpBy, rskLt, ha, ih fun b hb => hp b (by simp [hb])]

/-- If every entry is at most `k`, then `k` is appended. -/
theorem rowBumpBy_of_forall_le (r : List ℕ) (k : ℕ) (h : ∀ a ∈ r, a ≤ k) :
    rowBumpBy rskLt r k = (r ++ [k], none) := by
  simpa [rowBumpBy] using rowBumpBy_append r [] k h

/-- If nothing is bumped, `k` was appended. -/
theorem rowBumpBy_eq_none {r r' : List ℕ} {k : ℕ} (h : rowBumpBy rskLt r k = (r', none)) :
    r' = r ++ [k] ∧ ∀ a ∈ r, a ≤ k := by
  induction r generalizing r' with
  | nil =>
    simp [rowBumpBy] at h
    simp [h]
  | cons a r ih =>
    by_cases ha : k < a
    · simp [rowBumpBy, rskLt, ha] at h
    · simp only [rowBumpBy, rskLt, ha, decide_false, Bool.false_eq_true, ↓reduceIte,
        Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨ih1, ih2⟩ := ih (Prod.ext rfl h2)
      refine ⟨by simp [ih1], ?_⟩
      simpa [Nat.not_lt.1 ha] using ih2

/-- If `a` is bumped, then `k` replaced the leftmost entry `a > k`. -/
theorem rowBumpBy_eq_some {r r' : List ℕ} {k a : ℕ} (h : rowBumpBy rskLt r k = (r', some a)) :
    ∃ p q, r = p ++ a :: q ∧ r' = p ++ k :: q ∧ (∀ b ∈ p, b ≤ k) ∧ k < a := by
  induction r generalizing r' with
  | nil => simp [rowBumpBy] at h
  | cons c r ih =>
    by_cases hc : k < c
    · simp only [rowBumpBy, rskLt, hc, decide_true, ↓reduceIte, Prod.mk.injEq,
        Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], r, by simp, by simp, by simp, hc⟩
    · simp only [rowBumpBy, rskLt, hc, decide_false, Bool.false_eq_true, ↓reduceIte,
        Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨p, q, rfl, hr', hp, hka⟩ := ih (Prod.ext rfl h2)
      refine ⟨c :: p, q, rfl, by simp [hr'], ?_, hka⟩
      simpa [Nat.not_lt.1 hc] using hp

/-- Reverse bumping `x` into `p ++ y :: q`, where `p`, `y` are smaller than `x` and `q` starts
with an entry at least `x`, replaces `y` by `x`. -/
theorem reverseRowBump_append (p q : List ℕ) {x y : ℕ} (hp : ∀ a ∈ p, a < x) (hy : y < x)
    (hq : ∀ b ∈ q.head?, x ≤ b) : reverseRowBump (p ++ y :: q) x = (p ++ x :: q, y) := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q => simp [reverseRowBump, hq b rfl]
  | cons a p ih =>
    have ih' := ih fun b hb => hp b (by simp [hb])
    cases p with
    | nil =>
      simp only [List.nil_append] at ih'
      simp [reverseRowBump, Nat.not_le.2 hy, ih']
    | cons c p =>
      have hc : ¬ x ≤ c := Nat.not_le.2 (hp c (by simp))
      simp only [List.cons_append] at ih' ⊢
      simp [reverseRowBump, hc, ih']

/-- Reverse bumping undoes a bump in a weakly increasing row. -/
theorem reverseRowBump_of_rowBumpBy {r r' : List ℕ} {k a : ℕ} (hr : r.Pairwise (· ≤ ·))
    (h : rowBumpBy rskLt r k = (r', some a)) : reverseRowBump r' a = (r, k) := by
  obtain ⟨p, q, rfl, rfl, hp, hka⟩ := rowBumpBy_eq_some h
  rw [reverseRowBump_append p q (fun b hb => (hp b hb).trans_lt hka) hka]
  exact fun b hb => (List.pairwise_cons.1 (List.pairwise_append.1 hr).2.1).1 b
    (List.mem_of_mem_head? hb)

/-- Reverse bumping `x` into a weakly increasing row containing an entry smaller than `x`. -/
theorem reverseRowBump_spec {row : List ℕ} {x : ℕ} (hs : row.Pairwise (· ≤ ·))
    (hx : ∃ a ∈ row, a < x) :
    ∃ p y q, row = p ++ y :: q ∧ y < x ∧ (∀ b ∈ q, x ≤ b) ∧
      reverseRowBump row x = (p ++ x :: q, y) := by
  induction row with
  | nil => simp at hx
  | cons a r ih =>
    obtain ⟨c, hc, hcx⟩ := hx
    have hax : a < x := by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hcx
      · exact ((List.pairwise_cons.1 hs).1 c hc).trans_lt hcx
    cases r with
    | nil => exact ⟨[], a, [], rfl, hax, by simp, rfl⟩
    | cons b r =>
      by_cases hb : x ≤ b
      · refine ⟨[], a, b :: r, rfl, hax, ?_, by simp [reverseRowBump, hb]⟩
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hb
        · exact hb.trans ((List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).1 d hd)
      · obtain ⟨p, y, q, hpq, hy, hq, he⟩ :=
          ih (List.pairwise_cons.1 hs).2 ⟨b, by simp, Nat.not_le.1 hb⟩
        refine ⟨a :: p, y, q, by simp [hpq], hy, hq, ?_⟩
        simp [reverseRowBump, hb, he]

/-- The entry of `p ++ a :: q` at position `p.length` is `a`. -/
theorem getD_append_cons_self {α : Type*} (p q : List α) (a d : α) :
    (p ++ a :: q).getD p.length d = a := by
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

/-- Entries of `p ++ a :: q` after position `p.length` are those of `q`. -/
theorem getD_append_cons_of_gt {α : Type*} {p q : List α} {a d : α} {j : ℕ}
    (h : p.length < j) : (p ++ a :: q).getD j d = q.getD (j - p.length - 1) d := by
  rw [List.getD_append_right _ _ _ _ h.le]
  obtain ⟨m, hm⟩ : ∃ m, j - p.length = m + 1 := ⟨j - p.length - 1, by omega⟩
  rw [hm, List.getD_cons_succ, Nat.add_sub_cancel]

/-! ### Insertion row and added cell -/

/-- The last cell of the insertion path from row `i`: row `i + insDepth L k`, at the end of that
row. -/
theorem getLast_insertionPathFromBy (L : List (List ℕ)) (k i : ℕ) :
    (insertionPathFromBy rskLt i L k).getLast?.getD (0, 0) =
      (i + insDepth L k, (L.getD (insDepth L k) []).length) := by
  induction L generalizing i k with
  | nil => simp [insertionPathFromBy, insDepth]
  | cons r rs ih =>
    rcases h : rowBumpBy rskLt r k with ⟨r', _ | b⟩
    · have hr := (rowBumpBy_eq_none h).2
      have ht : r.takeWhile (fun a => !rskLt k a) = r :=
        List.takeWhile_eq_self_iff.2 fun a ha => by simp [rskLt, hr a ha]
      simp [insertionPathFromBy, insDepth, rowBump, h, ht]
    · have hne := insertionPathFromBy_ne_nil rskLt (i + 1) rs b
      have ih' := ih b (i + 1)
      rw [List.getLast?_eq_some_getLast hne] at ih'
      simp only [insertionPathFromBy, insDepth, rowBump, h, List.getLast?_cons,
        List.getLast?_eq_some_getLast hne, Option.getD_some, List.getD_cons_succ]
      simp only [Option.getD_some] at ih'
      rw [ih']
      ext <;> simp
      omega

/-- The cell added by `L ← k` is at the end of row `insDepth L k` of `L`. -/
theorem newCell_eq (L : List (List ℕ)) (k : ℕ) :
    newCell L k = (insDepth L k, (L.getD (insDepth L k) []).length) := by
  simpa [newCell, newCellBy, insertionPathBy] using getLast_insertionPathFromBy L k 0

/-- Reverse bumping at the row of the added cell undoes row insertion into a row list with
nonempty weakly increasing rows. -/
theorem reverseRowInsert_rowInsertBy (L : List (List ℕ)) (k : ℕ)
    (hL : ∀ row ∈ L, row ≠ [] ∧ row.Pairwise (· ≤ ·)) :
    reverseRowInsert (rowInsertBy rskLt L k) (insDepth L k) = (L, k) := by
  induction L generalizing k with
  | nil => simp [rowInsertBy, insDepth, reverseRowInsert]
  | cons row rs ih =>
    obtain ⟨hne, hs⟩ := hL row (by simp)
    have hrs : ∀ r ∈ rs, r ≠ [] ∧ r.Pairwise (· ≤ ·) := fun r hr => hL r (by simp [hr])
    rcases h : rowBumpBy rskLt row k with ⟨r', _ | b⟩
    · obtain ⟨rfl, -⟩ := rowBumpBy_eq_none h
      simp [rowInsertBy, insDepth, rowBump, h, reverseRowInsert, hne]
    · simp [rowInsertBy, insDepth, rowBump, h, reverseRowInsert, ih b hrs,
        reverseRowBump_of_rowBumpBy hs h]

/-! ### Semistandard row lists -/

/-- The empty row list is semistandard. -/
@[simp] theorem isSSYTRows_nil : IsSSYTRows [] := ⟨by simp, .nil⟩

/-- `IsSSYTRows` on a nonempty row list, row by row. -/
theorem isSSYTRows_cons_iff {row : List ℕ} {rs : List (List ℕ)} :
    IsSSYTRows (row :: rs) ↔ row ≠ [] ∧ row.Pairwise (· ≤ ·) ∧
      RowAbove row (rs.getD 0 []) ∧ IsSSYTRows rs := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := rowAbove_headD h2
    refine ⟨(h1 row (by simp)).1, (h1 row (by simp)).2, ?_, fun r hr => h1 r (by simp [hr]),
      h2.tail⟩
    cases rs <;> simpa using h3
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨h1, h2⟩
      · exact h4 r hr
    · cases rs with
      | nil => exact .singleton _
      | cons s rs => exact List.isChain_cons_cons.2 ⟨by simpa using h3, h5⟩

/-! ### Reverse bumping at a corner -/

/-- Column strictness is kept by one step of reverse bumping: `x` leaves the row
`p ++ x :: q` below (which becomes `H`, with something larger than `x` in its place, or
shortened if `x` was last) and replaces the rightmost entry `y < x` of the row
`p' ++ y :: q'` above. -/
theorem rowAbove_step {p q p' q' H : List ℕ} {x y : ℕ}
    (hrow : RowAbove (p' ++ y :: q') (p ++ x :: q)) (hq' : ∀ b ∈ q', x ≤ b)
    (hq : ∀ b ∈ q, x < b) (hH : (q = [] ∧ H = p) ∨ ∃ z, x < z ∧ H = p ++ z :: q) :
    RowAbove (p' ++ x :: q') H := by
  obtain ⟨hl, hc⟩ := hrow
  simp only [List.length_append, List.length_cons] at hl
  have hle : p.length ≤ p'.length := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hc p.length (by simp)
    rw [getD_append_cons_self, getD_append_cons_of_gt hlt] at h1
    have hmem : q'.getD (p.length - p'.length - 1) 0 ∈ q' := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact absurd (hq' _ hmem) (Nat.not_le.2 h1)
  have hHl : H.length ≤ p.length + 1 + q.length := by
    rcases hH with ⟨-, rfl⟩ | ⟨z, -, rfl⟩
    · omega
    · simp only [List.length_append, List.length_cons]
      omega
  have dom : ∀ j < H.length, (p ++ x :: q).getD j 0 ≤ H.getD j 0 := by
    intro j hj
    rcases hH with ⟨-, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [List.getD_append _ _ _ _ hj]
    · rcases lt_trichotomy j p.length with h | rfl | h
      · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
      · rw [getD_append_cons_self, getD_append_cons_self]
        exact hz.le
      · rw [getD_append_cons_of_gt h, getD_append_cons_of_gt h]
  have pos : ∀ j < H.length, p.length ≤ j → x < H.getD j 0 := by
    intro j hj hpj
    rcases hH with ⟨-, rfl⟩ | ⟨z, hz, rfl⟩
    · omega
    · rcases hpj.eq_or_lt with rfl | h
      · rwa [getD_append_cons_self]
      · rw [getD_append_cons_of_gt h]
        apply hq
        simp only [List.length_append, List.length_cons] at hj
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
  refine ⟨by simp; omega, fun j hj => ?_⟩
  have hc' := hc j (by simp; omega)
  rcases lt_trichotomy j p'.length with h | rfl | h
  · rw [List.getD_append _ _ _ _ h] at hc' ⊢
    exact hc'.trans_le (dom j hj)
  · rw [getD_append_cons_self]
    exact pos _ hj hle
  · rw [getD_append_cons_of_gt h] at hc' ⊢
    exact hc'.trans_le (dom j hj)

/-- Bumping `y` into `p ++ x :: q`, where `p` is at most `y` and `y < x`, replaces `x` by `y`. -/
theorem rowBumpBy_append_cons {p q : List ℕ} {x y : ℕ} (hp : ∀ a ∈ p, a ≤ y) (hy : y < x) :
    rowBumpBy rskLt (p ++ x :: q) y = (p ++ y :: q, some x) := by
  rw [rowBumpBy_append _ _ _ hp]
  simp [rowBumpBy, rskLt, hy]

/-- Replacing an entry `y` of a weakly increasing row by some `x ≥ y` that is at most every later
entry keeps the row weakly increasing. -/
theorem pairwise_append_cons_of_le {α : Type*} [Preorder α] {p q : List α} {x y : α}
    (hs : (p ++ y :: q).Pairwise (· ≤ ·)) (hy : y ≤ x) (hq : ∀ b ∈ q, x ≤ b) :
    (p ++ x :: q).Pairwise (· ≤ ·) := by
  obtain ⟨hs1, hs2, hs3⟩ := List.pairwise_append.1 hs
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨hs1, ⟨hq, (List.pairwise_cons.1 hs2).2⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.1 hb with rfl | hb
  · exact (hs3 a ha y (by simp)).trans hy
  · exact hs3 a ha b (by simp [hb])

/-- Reverse bumping at a corner of the top row of a semistandard row list: the case `r = 0` of
`reverseRowInsert_spec`. -/
theorem reverseRowInsert_zero_spec {L L' : List (List ℕ)} {k : ℕ} (hL : IsSSYTRows L)
    (hr : 0 < L.length) (hc : (L.getD 1 []).length < (L.getD 0 []).length)
    (he : reverseRowInsert L 0 = (L', k)) :
    IsSSYTRows L' ∧ rowInsertBy rskLt L' k = L ∧ insDepth L' k = 0 ∧
      (L'.getD 0 []).length + 1 = (L.getD 0 []).length ∧
      ∃ p q, L.getD 0 [] = p ++ k :: q ∧ (∀ b ∈ q, k < b) ∧
        ((q = [] ∧ L'.getD 0 [] = p) ∨ ∃ z, k < z ∧ L'.getD 0 [] = p ++ z :: q) := by
  obtain _ | ⟨row, rs⟩ := L
  · simp at hr
  rw [isSSYTRows_cons_iff] at hL
  obtain ⟨hne, hs, hcol, hrs⟩ := hL
  obtain ⟨p, y, rfl⟩ : ∃ p y, row = p ++ [y] := by
    rcases List.eq_nil_or_concat row with h | ⟨p, y, h⟩
    · exact absurd h hne
    · exact ⟨p, y, by simpa using h⟩
  have hpy : ∀ a ∈ p, a ≤ y := fun a ha => (List.pairwise_append.1 hs).2.2 a ha y (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_append,
    List.length_singleton] at hc
  by_cases hp : p = []
  · subst hp
    have hrs0 : rs = [] := by
      cases rs with
      | nil => rfl
      | cons r' rs' =>
        simp only [List.getD_cons_zero, List.length_nil, zero_add, Nat.lt_one_iff,
          List.length_eq_zero_iff] at hc
        exact absurd hc (isSSYTRows_cons_iff.1 hrs).1
    subst hrs0
    simp only [reverseRowInsert, List.nil_append, List.length_singleton, ↓reduceIte,
      Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    obtain rfl : y = k := by simpa using he
    exact ⟨isSSYTRows_nil, by simp [rowInsertBy], by simp [insDepth], by simp,
      ⟨[], [], by simp, by simp, Or.inl ⟨rfl, by simp⟩⟩⟩
  · have hlen : p.length + 1 ≠ 1 := by simpa using hp
    simp only [reverseRowInsert, List.length_append, List.length_singleton, hlen, ↓reduceIte,
      List.dropLast_concat, List.getLastD_concat, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨isSSYTRows_cons_iff.2 ⟨hp, (List.pairwise_append.1 hs).1, ⟨by omega, fun j hj => ?_⟩,
      hrs⟩, ?_, ?_,
      by simp, ⟨p, [], by simp, by simp, Or.inl ⟨rfl, by simp⟩⟩⟩
    · have := hcol.2 j hj
      rwa [List.getD_append _ _ _ _ (by omega)] at this
    · simp [rowInsertBy, rowBumpBy_of_forall_le p y hpy]
    · simp [insDepth, rowBump, rowBumpBy_of_forall_le p y hpy]

/-- Reverse bumping at a corner `r` of a semistandard row list `L` (row `r + 1` shorter than row
`r`) gives a semistandard row list `L'` and an entry `k` with `L' ← k = L`, inserted into row
`r`, which is one shorter in `L'`. Moreover `k` sits in the top row of `L` as `p ++ k :: q`
with `q` larger than `k`, and the top row of `L'` has a larger entry in its place (or is `p`). -/
theorem reverseRowInsert_spec (r : ℕ) {L L' : List (List ℕ)} {k : ℕ} (hL : IsSSYTRows L)
    (hr : r < L.length) (hc : (L.getD (r + 1) []).length < (L.getD r []).length)
    (he : reverseRowInsert L r = (L', k)) :
    IsSSYTRows L' ∧ rowInsertBy rskLt L' k = L ∧ insDepth L' k = r ∧
      (L'.getD r []).length + 1 = (L.getD r []).length ∧
      ∃ p q, L.getD 0 [] = p ++ k :: q ∧ (∀ b ∈ q, k < b) ∧
        ((q = [] ∧ L'.getD 0 [] = p) ∨ ∃ z, k < z ∧ L'.getD 0 [] = p ++ z :: q) := by
  induction r generalizing L L' k with
  | zero => exact reverseRowInsert_zero_spec hL hr hc he
  | succ r ih =>
    obtain _ | ⟨row, rs⟩ := L
    · simp at hr
    rw [isSSYTRows_cons_iff] at hL
    obtain ⟨hne, hs, hcol, hrs⟩ := hL
    simp only [List.length_cons, List.getD_cons_succ] at hr hc
    rcases hux : reverseRowInsert rs r with ⟨rs', x⟩
    obtain ⟨hv, hins, hrow, hlen, p, q, hdec, hq, hH⟩ := ih hrs (by omega) hc hux
    rw [hdec] at hcol
    have hpl : p.length < row.length := by
      have := hcol.1
      simp only [List.length_append, List.length_cons] at this
      omega
    have hx : ∃ a ∈ row, a < x := by
      refine ⟨row.getD p.length 0, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ hpl]
        exact List.getElem_mem _
      · have := hcol.2 p.length (by simp)
        rwa [getD_append_cons_self] at this
    obtain ⟨p', y, q', rfl, hy, hq', hun⟩ := reverseRowBump_spec hs hx
    simp only [reverseRowInsert, hux, hun, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hbump := rowBumpBy_append_cons (q := q')
      (fun a ha => (List.pairwise_append.1 hs).2.2 a ha y (by simp)) hy
    refine ⟨isSSYTRows_cons_iff.2
        ⟨by simp, pairwise_append_cons_of_le hs hy.le hq', rowAbove_step hcol hq' hq hH, hv⟩,
      by simp [rowInsertBy, hbump, hins], by simp [insDepth, rowBump, hbump, hrow],
      by simpa using hlen,
      ⟨p', q', by simp, fun b hb => hy.trans_le (hq' b hb), Or.inr ⟨x, hy, by simp⟩⟩⟩

end

/-! ### The two facts of p. 320 -/

/-- Row insertion is injective once the added cell is known (p. 320): if `P ← k` and `P' ← k'`
are equal and add the same cell, then `P` and `P'` have the same rows and `k = k'`. -/
@[enumerative_combinatorics "lem_7_11_p320_rowInsert_injective"]
theorem rowInsert_injective_of_newCell_eq {μ μ' : YoungDiagram} (P : SemistandardYoungTableau μ)
    (P' : SemistandardYoungTableau μ') (k k' : ℕ)
    (h : rowInsert (ssytRows P) k = rowInsert (ssytRows P') k')
    (hc : newCell (ssytRows P) k = newCell (ssytRows P') k') :
    (ssytRows P, k) = (ssytRows P', k') := by
  have hc1 : insDepth (ssytRows P) k = insDepth (ssytRows P') k' := by
    have := congrArg Prod.fst hc
    rwa [newCell_eq, newCell_eq] at this
  rw [← reverseRowInsert_rowInsertBy _ k (isSSYTRows_ssytRows P).1,
    ← reverseRowInsert_rowInsertBy _ k' (isSSYTRows_ssytRows P').1]
  exact congrArg₂ reverseRowInsert h hc1

/-- Every corner is the added cell of a row insertion (reverse bumping, p. 320): for an SSYT
`P''` of shape `ν` and a corner `(r, s)` of `ν`, there are an SSYT `P` and an entry `k` with
`P ← k = P''` whose insertion adds the cell `(r, s)`. -/
@[enumerative_combinatorics "lem_7_11_p320_rowInsert_corner"]
theorem exists_rowInsert_eq_of_corner {ν : YoungDiagram} (P'' : SemistandardYoungTableau ν)
    {r s : ℕ} (hc : (r, s) ∈ ν) (h₁ : (r, s + 1) ∉ ν) (h₂ : (r + 1, s) ∉ ν) :
    ∃ (μ : YoungDiagram) (P : SemistandardYoungTableau μ) (k : ℕ),
      rowInsert (ssytRows P) k = ssytRows P'' ∧ newCell (ssytRows P) k = (r, s) := by
  have hs : ν.rowLen r = s + 1 := by
    have := YoungDiagram.mem_iff_lt_rowLen.1 hc
    have := mt YoungDiagram.mem_iff_lt_rowLen.2 h₁
    omega
  have hs2 : ν.rowLen (r + 1) ≤ s := by
    have := mt YoungDiagram.mem_iff_lt_rowLen.2 h₂
    omega
  have hr : r < (ssytRows P'').length := by
    simp only [ssytRows, List.length_mapIdx, YoungDiagram.length_rowLens]
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    omega
  rcases he : reverseRowInsert (ssytRows P'') r with ⟨L', k⟩
  obtain ⟨hv, hins, hrow, hlen, -⟩ := reverseRowInsert_spec r (isSSYTRows_ssytRows P'') hr
    (by rw [length_getD_ssytRows, length_getD_ssytRows]; omega) he
  obtain ⟨μ, P, hP⟩ : ∃ (μ : YoungDiagram) (P : SemistandardYoungTableau μ), ssytRows P = L' :=
    ⟨hv.shape, hv.tableau, hv.ssytRows_tableau⟩
  refine ⟨μ, P, k, by rw [hP]; exact hins, ?_⟩
  rw [length_getD_ssytRows] at hlen
  rw [hP, newCell_eq, hrow, Prod.mk.injEq]
  exact ⟨rfl, by omega⟩

end EnumerativeCombinatorics
