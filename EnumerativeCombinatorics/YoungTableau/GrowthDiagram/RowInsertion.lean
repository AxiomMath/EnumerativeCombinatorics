/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.GrowthDiagram.LocalRules

/-!
# Growth diagrams realise row insertion

Section 7.13 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 328-330: the
labels `ν(i, j)` of the growth diagram of `w ∈ 𝔖_n` are the shapes of the entries `< i` of the
insertion tableau of `w 0, …, w (j - 1)`, so that the local rules (L1)-(L4) realise row
insertion. Consequently the tableau of the chain `ν(0, j) ⊆ ⋯ ⊆ ν(i, j)` is the insertion
tableau of the letters `< i` among `w 0, …, w (j - 1)` ((7.51)), and RSK sends `w` to the pair
`(P_w, Q_w)` read off the growth diagram (Theorem 7.13.5).

## Main definitions

* `EnumerativeCombinatorics.rowAt`: the `r`-th row of a list of rows, `[]` past its end.
* `EnumerativeCombinatorics.shapeBelow`: the shape of the entries `< c` of a list of
  rows, as a row-length vector.
* `EnumerativeCombinatorics.crossRow`: the row in which the bumping sequence of an
  insertion crosses the value `c`.

## Main results

* `EnumerativeCombinatorics.shapeBelow_rowInsert_succ`: the local rules compute the
  shape of the entries `≤ i` after an insertion from the three other shapes.
* `EnumerativeCombinatorics.growthDiagram_eq_shapeBelow`: `ν(i, j)` is the shape of the
  entries `< i` of the insertion tableau of `w 0, …, w (j - 1)`.
* `EnumerativeCombinatorics.tabOfChain_shapeBelow`: the tableau of the chain of shapes
  of a tableau is the tableau, the step from `growthDiagram_eq_shapeBelow` to the insertion
  description (7.51) of the tableaux `T(i, j)`.
* `EnumerativeCombinatorics.rskList_pairPrefix`: RSK on the first `m` columns of the
  two-line array of `w`, the step to Theorem 7.13.5.

## Implementation notes

Tableaux are lists of rows, as produced by `EnumerativeCombinatorics.rowInsert`. The only
properties of insertion tableaux used are that their rows are weakly increasing and that their
entries are distinct; the column condition is never needed. Restricting a tableau to its entries
`< k` is done row by row, keeping empty rows, and two lists of rows are compared through
`rowAt`, which ignores trailing empty rows.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finsupp

/-! ### Bumping one row -/

/-- If every entry of a row is at most `k`, bumping `k` into it appends `k`. -/
theorem rowBumpBy_rskLt_of_forall_le {r : List ℕ} {k : ℕ} (h : ∀ a ∈ r, a ≤ k) :
    rowBumpBy rskLt r k = (r ++ [k], none) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have ha : ¬ k < a := Nat.not_lt.2 (h a List.mem_cons_self)
    simp [rowBumpBy, rskLt, ha, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Bumping `k` into `pre ++ b :: post`, with `pre ≤ k < b`, replaces `b` by `k`. -/
theorem rowBumpBy_rskLt_append_cons {pre post : List ℕ} {b k : ℕ} (h : ∀ a ∈ pre, a ≤ k)
    (hb : k < b) : rowBumpBy rskLt (pre ++ b :: post) k = (pre ++ k :: post, some b) := by
  induction pre with
  | nil => simp [rowBumpBy, rskLt, hb]
  | cons a pre ih =>
    have ha : ¬ k < a := Nat.not_lt.2 (h a List.mem_cons_self)
    simp [rowBumpBy, rskLt, ha, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

/-- The two outcomes of bumping `k` into a row: either every entry is `≤ k` and `k` is appended,
or the leftmost entry `b > k` is replaced by `k` and bumped. -/
theorem rowBumpBy_rskLt_cases (r : List ℕ) (k : ℕ) :
    (rowBumpBy rskLt r k = (r ++ [k], none) ∧ ∀ a ∈ r, a ≤ k) ∨
    ∃ pre b post, r = pre ++ b :: post ∧ (∀ a ∈ pre, a ≤ k) ∧ k < b ∧
      rowBumpBy rskLt r k = (pre ++ k :: post, some b) := by
  induction r with
  | nil =>
    left
    simp [rowBumpBy]
  | cons a r ih =>
    by_cases hka : k < a
    · right
      exact ⟨[], a, r, rfl, by simp, hka, by simp [rowBumpBy, rskLt, hka]⟩
    · rcases ih with ⟨h1, h2⟩ | ⟨pre, b, post, h1, h2, h3, h4⟩
      · left
        exact ⟨by simp [rowBumpBy, rskLt, hka, h1], List.forall_mem_cons.2 ⟨by omega, h2⟩⟩
      · right
        exact ⟨a :: pre, b, post, by simp [h1], List.forall_mem_cons.2 ⟨by omega, h2⟩, h3,
          by simp [rowBumpBy, rskLt, hka, h4]⟩

/-- Inserting `y` into the empty tableau gives the one-cell tableau `[[y]]`. -/
theorem rowInsert_nil (y : ℕ) : rowInsert [] y = [[y]] := rfl

/-- If bumping `y` into the first row bumps nothing out, insertion changes only the first row. -/
theorem rowInsert_cons_of_eq_none {r r' : List ℕ} {rs : List (List ℕ)} {y : ℕ}
    (h : rowBumpBy rskLt r y = (r', none)) : rowInsert (r :: rs) y = r' :: rs := by
  simp [rowInsert, rowInsertBy, h]

/-- If bumping `y` into the first row bumps out `b`, insertion replaces the first row and inserts
`b` into the remaining rows. -/
theorem rowInsert_cons_of_eq_some {r r' : List ℕ} {rs : List (List ℕ)} {y b : ℕ}
    (h : rowBumpBy rskLt r y = (r', some b)) :
    rowInsert (r :: rs) y = r' :: rowInsert rs b := by
  simp [rowInsert, rowInsertBy, h]

/-! ### Rows of a list of rows -/

/-- The `r`-th row of a list of rows, `[]` past its end. -/
def rowAt (T : List (List ℕ)) (r : ℕ) : List ℕ := T.getD r []

/-- Every row of the empty list of rows is empty. -/
@[simp] theorem rowAt_nil (r : ℕ) : rowAt [] r = [] := by simp [rowAt]

/-- Row `0` of `a :: T` is `a`. -/
@[simp] theorem rowAt_cons_zero (a : List ℕ) (T : List (List ℕ)) : rowAt (a :: T) 0 = a := by
  simp [rowAt]

/-- Row `r + 1` of `a :: T` is row `r` of `T`. -/
@[simp] theorem rowAt_cons_succ (a : List ℕ) (T : List (List ℕ)) (r : ℕ) :
    rowAt (a :: T) (r + 1) = rowAt T r := by
  simp [rowAt]

/-- `a :: T` and `b :: T'` have the same rows iff `a = b` and `T`, `T'` have the same rows. -/
theorem rowAt_cons_eq_cons_iff {a b : List ℕ} {T T' : List (List ℕ)} :
    rowAt (a :: T) = rowAt (b :: T') ↔ a = b ∧ rowAt T = rowAt T' := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, funext fun r => by simpa using congrFun h (r + 1)⟩
  · rintro ⟨rfl, h⟩
    funext r
    cases r <;> simp [h]

/-- All rows of `b :: T'` are empty iff `b = []` and all rows of `T'` are empty. -/
theorem rowAt_nil_eq_cons_iff {b : List ℕ} {T' : List (List ℕ)} :
    rowAt [] = rowAt (b :: T') ↔ b = [] ∧ rowAt [] = rowAt T' := by
  constructor
  · intro h
    exact ⟨by simpa using (congrFun h 0).symm, funext fun r => by simpa using congrFun h (r + 1)⟩
  · rintro ⟨rfl, h⟩
    funext r
    cases r with
    | zero => simp
    | succ r => simpa using congrFun h r

/-- A row of `T` is either a member of `T` or empty. -/
theorem rowAt_eq_nil_or_mem (T : List (List ℕ)) (r : ℕ) : rowAt T r = [] ∨ rowAt T r ∈ T := by
  induction T generalizing r with
  | nil => simp
  | cons a T ih =>
    cases r with
    | zero => simp
    | succ r =>
      rcases ih r with h | h <;> simp [h]

/-- An entry of a row of `T` is an entry of `T`. -/
theorem mem_flatten_of_mem_rowAt {T : List (List ℕ)} {r a : ℕ} (h : a ∈ rowAt T r) :
    a ∈ T.flatten := by
  rcases rowAt_eq_nil_or_mem T r with h' | h'
  · simp [h'] at h
  · exact List.mem_flatten.2 ⟨_, h', h⟩

/-- For `f` with `f [] = []`, row `r` of `T.map f` is `f` applied to row `r` of `T`. -/
theorem rowAt_map (f : List ℕ → List ℕ) (hf : f [] = []) (T : List (List ℕ)) (r : ℕ) :
    rowAt (T.map f) r = f (rowAt T r) := by
  induction T generalizing r with
  | nil => simp [hf]
  | cons a T ih => cases r <;> simp [ih]

/-! ### Row insertion preserves sorted rows, entries, nonempty rows -/

/-- Bumping a letter into a weakly increasing row leaves it weakly increasing. -/
theorem pairwise_rowBumpBy_rskLt {r : List ℕ} (hr : r.Pairwise (· ≤ ·)) (k : ℕ) :
    (rowBumpBy rskLt r k).1.Pairwise (· ≤ ·) := by
  rcases rowBumpBy_rskLt_cases r k with ⟨h1, h2⟩ | ⟨pre, b, post, rfl, h2, h3, h4⟩
  · rw [h1]
    simp only [List.pairwise_append, List.pairwise_singleton, List.mem_singleton, forall_eq,
      true_and]
    exact ⟨hr, h2⟩
  · rw [h4]
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at hr ⊢
    obtain ⟨hpre, ⟨hb, hpost⟩, hcross⟩ := hr
    refine ⟨hpre, ⟨fun x hx => le_trans h3.le (hb x hx), hpost⟩, ?_⟩
    rintro a ha x (rfl | hx)
    · exact h2 a ha
    · exact hcross a ha x (Or.inr hx)

/-- Row insertion preserves weakly increasing rows. -/
theorem pairwise_le_of_mem_rowInsert {P : List (List ℕ)} (hP : ∀ row ∈ P, row.Pairwise (· ≤ ·))
    (y : ℕ) : ∀ row ∈ rowInsert P y, row.Pairwise (· ≤ ·) := by
  induction P generalizing y with
  | nil => simp [rowInsert_nil]
  | cons r rs ih =>
    have hr := hP r List.mem_cons_self
    have hrs : ∀ row ∈ rs, row.Pairwise (· ≤ ·) := fun row h => hP row (List.mem_cons_of_mem _ h)
    have hb := pairwise_rowBumpBy_rskLt hr y
    rcases h : rowBumpBy rskLt r y with ⟨r', _ | b⟩
    · rw [rowInsert_cons_of_eq_none h]
      rw [h] at hb
      exact List.forall_mem_cons.2 ⟨hb, hrs⟩
    · rw [rowInsert_cons_of_eq_some h]
      rw [h] at hb
      exact List.forall_mem_cons.2 ⟨hb, ih hrs b⟩

/-- The entries of `P ← y` are those of `P` together with `y`, up to order. -/
theorem flatten_rowInsert_perm (P : List (List ℕ)) (y : ℕ) :
    (rowInsert P y).flatten.Perm (y :: P.flatten) := by
  induction P generalizing y with
  | nil => simp [rowInsert_nil]
  | cons r rs ih =>
    rcases rowBumpBy_rskLt_cases r y with ⟨h1, -⟩ | ⟨pre, b, post, rfl, -, -, h4⟩
    · rw [rowInsert_cons_of_eq_none h1, List.perm_iff_count]
      intro a
      simp [List.count_append, List.count_cons]
      omega
    · have := (ih b).count_eq
      rw [rowInsert_cons_of_eq_some h4, List.perm_iff_count]
      intro a
      simp only [List.flatten_cons, List.count_append, List.count_cons, this] at *
      omega

/-- Row insertion into a tableau with no empty row produces no empty row. -/
theorem ne_nil_of_mem_rowInsert {P : List (List ℕ)} (hP : ∀ row ∈ P, row ≠ []) (y : ℕ) :
    ∀ row ∈ rowInsert P y, row ≠ [] := by
  induction P generalizing y with
  | nil => simp [rowInsert_nil]
  | cons r rs ih =>
    have hrs : ∀ row ∈ rs, row ≠ [] := fun row h => hP row (List.mem_cons_of_mem _ h)
    rcases rowBumpBy_rskLt_cases r y with ⟨h1, -⟩ | ⟨pre, b, post, rfl, -, -, h4⟩
    · rw [rowInsert_cons_of_eq_none h1]
      exact List.forall_mem_cons.2 ⟨by simp, hrs⟩
    · rw [rowInsert_cons_of_eq_some h4]
      exact List.forall_mem_cons.2 ⟨by simp, ih hrs b⟩

/-! ### Iterated insertion -/

/-- The insertion tableau of `u ++ [y]` is that of `u` with `y` row inserted. -/
theorem insertWord_append (u : List ℕ) (y : ℕ) :
    insertWord (u ++ [y]) = rowInsert (insertWord u) y := by
  simp [insertWord, List.foldl_append]

/-- Inserting the letters of a word one by one preserves weakly increasing rows. -/
theorem pairwise_of_mem_foldl_rowInsert (u : List ℕ) {T : List (List ℕ)}
    (hT : ∀ row ∈ T, row.Pairwise (· ≤ ·)) :
    ∀ row ∈ u.foldl rowInsert T, row.Pairwise (· ≤ ·) := by
  induction u generalizing T with
  | nil => simpa using hT
  | cons y u ih => exact ih (pairwise_le_of_mem_rowInsert hT y)

/-- Inserting the letters of a word one by one into a tableau with no empty row produces no empty
row. -/
theorem ne_nil_of_mem_foldl_rowInsert (u : List ℕ) {T : List (List ℕ)}
    (hT : ∀ row ∈ T, row ≠ []) : ∀ row ∈ u.foldl rowInsert T, row ≠ [] := by
  induction u generalizing T with
  | nil => simpa using hT
  | cons y u ih => exact ih (ne_nil_of_mem_rowInsert hT y)

/-- Inserting the letters of `u` into `T` gives a tableau whose entries are those of `T` and the
letters of `u`, up to order. -/
theorem flatten_foldl_rowInsert_perm (u : List ℕ) (T : List (List ℕ)) :
    (u.foldl rowInsert T).flatten.Perm (T.flatten ++ u) := by
  induction u generalizing T with
  | nil => simp
  | cons y u ih =>
    refine (ih _).trans ?_
    rw [List.perm_iff_count]
    intro a
    have := (flatten_rowInsert_perm T y).count_eq a
    simp only [List.count_append, List.count_cons, this] at *
    omega

/-- The rows of an insertion tableau are weakly increasing. -/
theorem pairwise_of_mem_insertWord (u : List ℕ) :
    ∀ row ∈ insertWord u, row.Pairwise (· ≤ ·) :=
  pairwise_of_mem_foldl_rowInsert u (by simp)

/-- An insertion tableau has no empty row. -/
theorem ne_nil_of_mem_insertWord (u : List ℕ) : ∀ row ∈ insertWord u, row ≠ [] :=
  ne_nil_of_mem_foldl_rowInsert u (by simp)

/-- The entries of the insertion tableau of `u` are the letters of `u`, up to order. -/
theorem flatten_insertWord_perm (u : List ℕ) : (insertWord u).flatten.Perm u := by
  simpa [insertWord] using flatten_foldl_rowInsert_perm u []

/-! ### Where the bumping sequence crosses a value -/

/-- The row in which the bumping sequence `y = y₀ < y₁ < ⋯` of the insertion of `y` into `T`
crosses `c`: the last row `t` whose arriving letter `y_t` is still `< c` (for `y < c`), that is,
the row whose number of entries `< c` grows. -/
def crossRow : List (List ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: rs, y, c =>
    match (rowBumpBy rskLt r y).2 with
    | none => 0
    | Option.some b => if b < c then crossRow rs b c + 1 else 0

/-- If bumping `y` into the first row bumps nothing out, the crossing row is `0`. -/
theorem crossRow_cons_of_eq_none {r : List ℕ} {rs : List (List ℕ)} {y c : ℕ}
    (h : (rowBumpBy rskLt r y).2 = none) : crossRow (r :: rs) y c = 0 := by
  simp [crossRow, h]

/-- If bumping `y` into the first row bumps out `b`, the crossing row is one more than that of
`b` in the remaining rows when `b < c`, and `0` otherwise. -/
theorem crossRow_cons_of_eq_some {r : List ℕ} {rs : List (List ℕ)} {y b c : ℕ}
    (h : (rowBumpBy rskLt r y).2 = Option.some b) :
    crossRow (r :: rs) y c = if b < c then crossRow rs b c + 1 else 0 := by
  simp [crossRow, h]

/-- The crossing row is at most the number of rows. -/
theorem crossRow_le_length (T : List (List ℕ)) (y c : ℕ) : crossRow T y c ≤ T.length := by
  induction T generalizing y with
  | nil => simp [crossRow]
  | cons r rs ih =>
    rcases h : (rowBumpBy rskLt r y).2 with _ | b
    · simp [crossRow_cons_of_eq_none h]
    · rw [crossRow_cons_of_eq_some h]
      split_ifs <;> simp [ih b]

/-- Inserting `y` never crosses `y + 1` below the first row. -/
theorem crossRow_self_succ (T : List (List ℕ)) (y : ℕ) : crossRow T y (y + 1) = 0 := by
  cases T with
  | nil => rfl
  | cons r rs =>
    rcases rowBumpBy_rskLt_cases r y with ⟨h1, -⟩ | ⟨pre, b, post, rfl, -, h3, h4⟩
    · exact crossRow_cons_of_eq_none (by simp [h1])
    · rw [crossRow_cons_of_eq_some (b := b) (by simp [h4])]
      simp only [ite_eq_right_iff]
      omega

/-- If `i` is not an entry of `T`, the bumping sequence crosses `i` and `i + 1` in the same
row. -/
theorem crossRow_succ_of_not_mem {T : List (List ℕ)} {i : ℕ} (hi : i ∉ T.flatten) (y : ℕ) :
    crossRow T y (i + 1) = crossRow T y i := by
  induction T generalizing y with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at hi
    rcases rowBumpBy_rskLt_cases r y with ⟨h1, -⟩ | ⟨pre, b, post, rfl, -, -, h4⟩
    · rw [crossRow_cons_of_eq_none (by simp [h1]), crossRow_cons_of_eq_none (by simp [h1])]
    · rw [crossRow_cons_of_eq_some (b := b) (by simp [h4]),
        crossRow_cons_of_eq_some (b := b) (by simp [h4]), ih hi.2]
      have hb : b ≠ i := fun h => hi.1 (by simp [h])
      by_cases hbi : b < i
      · simp [hbi, show b < i + 1 by omega]
      · simp [hbi, show ¬ b < i + 1 by omega]

/-! ### The shape of the entries below a bound -/

/-- The number of entries `< c` in row `r` of `T`. -/
def rowCounts (T : List (List ℕ)) (c r : ℕ) : ℕ := (rowAt T r).countP fun a => decide (a < c)

/-- The shape of the entries `< c` of a list of rows, as a row-length vector: row `r` has
`rowCounts T c r` cells. -/
noncomputable def shapeBelow (T : List (List ℕ)) (c : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range T.length) (rowCounts T c) fun r hr => by
    by_contra h
    simp only [Finset.mem_range, not_lt] at h
    rw [rowCounts, rowAt, List.getD_eq_default _ _ h] at hr
    simp at hr

/-- Row `r` of `shapeBelow T c` has `rowCounts T c r` cells. -/
@[simp] theorem shapeBelow_apply (T : List (List ℕ)) (c r : ℕ) :
    shapeBelow T c r = rowCounts T c r := by
  simp [shapeBelow]

/-- Lists of rows with the same rows have the same shapes below every bound. -/
theorem shapeBelow_congr {T T' : List (List ℕ)} (h : rowAt T = rowAt T') (c : ℕ) :
    shapeBelow T c = shapeBelow T' c := by
  ext r
  simp [rowCounts, h]

/-- The empty list of rows has empty shape below every bound. -/
@[simp] theorem shapeBelow_nil (c : ℕ) : shapeBelow [] c = 0 := by
  ext r
  simp [rowCounts]

/-- The shape of the entries `< 0` is empty. -/
@[simp] theorem shapeBelow_zero (T : List (List ℕ)) : shapeBelow T 0 = 0 := by
  ext r
  simp [rowCounts]

/-- The number of entries `< i + 1` of a list is the number of entries `< i` plus the number of
occurrences of `i`. -/
theorem countP_lt_add_one_eq_add_count (l : List ℕ) (i : ℕ) :
    l.countP (fun a => decide (a < i + 1)) = l.countP (fun a => decide (a < i)) + l.count i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.count_cons, ih, beq_iff_eq]
    by_cases h1 : a < i
    · simp [h1, show a < i + 1 by omega, show a ≠ i by omega]
      omega
    · by_cases h2 : a = i
      · subst h2
        simp
        omega
      · simp [h1, h2, show ¬ a < i + 1 by omega]

/-- The number of entries `< i + 1` in row `r` is the number of entries `< i` plus the number of
occurrences of `i` in that row. -/
theorem rowCounts_succ (T : List (List ℕ)) (i r : ℕ) :
    rowCounts T (i + 1) r = rowCounts T i r + (rowAt T r).count i :=
  countP_lt_add_one_eq_add_count _ _

/-- The shape of the entries `< i` is contained in that of the entries `< i + 1`. -/
theorem shapeBelow_le_succ (T : List (List ℕ)) (i : ℕ) : shapeBelow T i ≤ shapeBelow T (i + 1) :=
  fun r => by simp [rowCounts_succ]

/-- If `i` is not an entry of `T`, the entries `< i + 1` and `< i` of `T` have the same shape. -/
theorem shapeBelow_succ_of_not_mem {T : List (List ℕ)} {i : ℕ} (hi : i ∉ T.flatten) :
    shapeBelow T (i + 1) = shapeBelow T i := by
  ext r
  simp only [shapeBelow_apply, rowCounts_succ, add_eq_left, List.count_eq_zero]
  exact fun h => hi (mem_flatten_of_mem_rowAt h)

/-- The effect of an insertion on the number of entries `< c` of each row: one more in the row
`crossRow T y c` if `y < c`, no change otherwise. -/
theorem rowCounts_rowInsert (T : List (List ℕ)) (y c r : ℕ) :
    rowCounts (rowInsert T y) c r =
      rowCounts T c r + if y < c ∧ r = crossRow T y c then 1 else 0 := by
  induction T generalizing y r with
  | nil =>
    cases r <;> simp [rowInsert_nil, rowCounts, crossRow]
  | cons row rs ih =>
    rcases rowBumpBy_rskLt_cases row y with ⟨h1, -⟩ | ⟨pre, b, post, rfl, -, h3, h4⟩
    · rw [rowInsert_cons_of_eq_none h1, crossRow_cons_of_eq_none (by simp [h1])]
      cases r with
      | zero => simp [rowCounts, List.countP_append]
      | succ r => simp [rowCounts]
    · rw [rowInsert_cons_of_eq_some h4, crossRow_cons_of_eq_some (b := b) (by simp [h4])]
      cases r with
      | zero =>
        simp only [rowCounts, rowAt_cons_zero, List.countP_append, List.countP_cons]
        by_cases hb : b < c
        · simp [hb, show y < c by omega]
        · simp [hb]
          omega
      | succ r =>
        simp only [rowCounts, rowAt_cons_succ] at ih ⊢
        rw [ih b r]
        by_cases hb : b < c
        · simp [hb, show y < c by omega]
        · simp [hb]

/-- Inserting `y < c` adds one cell, in row `crossRow T y c`, to the shape of the entries `< c`;
inserting `y ≥ c` leaves that shape unchanged. -/
theorem shapeBelow_rowInsert (T : List (List ℕ)) (y c : ℕ) :
    shapeBelow (rowInsert T y) c =
      shapeBelow T c + if y < c then single (crossRow T y c) 1 else 0 := by
  ext r
  simp only [shapeBelow_apply, rowCounts_rowInsert, Finsupp.add_apply]
  by_cases hy : y < c
  · simp [hy, single_apply, eq_comm]
  · simp [hy]

/-! ### The local rules realise row insertion -/

/-- If the entry `i` lies in the first row of a tableau with weakly increasing rows and distinct
entries, then inserting `y < i` either crosses `i` in row `0` and `i + 1` in row `1`, or crosses
`i` and `i + 1` in the same row, other than `0`. -/
theorem count_rowAt_and_crossRow_cons_of_mem_head {row : List ℕ} {rs : List (List ℕ)}
    (hrow : row.Pairwise (· ≤ ·)) (hnd : (row :: rs).flatten.Nodup) {y i : ℕ} (hyi : y < i)
    (hir : i ∈ row) :
    (∀ r', (rowAt (row :: rs) r').count i = if r' = 0 then 1 else 0) ∧
      ((crossRow (row :: rs) y i = 0 ∧ crossRow (row :: rs) y (i + 1) = 0 + 1) ∨
        (crossRow (row :: rs) y i ≠ 0 ∧
          crossRow (row :: rs) y (i + 1) = crossRow (row :: rs) y i)) := by
  have hirs : i ∉ rs.flatten := fun h => List.disjoint_of_nodup_append hnd hir h
  refine ⟨fun r' => ?_, ?_⟩
  · cases r' with
    | zero =>
      rw [List.flatten_cons] at hnd
      simpa using List.count_eq_one_of_mem hnd.of_append_left hir
    | succ r' =>
      simpa using List.count_eq_zero.2 fun h => hirs (mem_flatten_of_mem_rowAt h)
  · rcases rowBumpBy_rskLt_cases row y with ⟨-, h2⟩ | ⟨pre, b, post, rfl, h2, h3, h4⟩
    · exact absurd (h2 i hir) (by omega)
    · have hbi : b ≤ i := by
        simp only [List.mem_append, List.mem_cons] at hir
        rcases hir with h | rfl | h
        · exact absurd (h2 i h) (by omega)
        · exact le_rfl
        · simp only [List.pairwise_append, List.pairwise_cons] at hrow
          exact hrow.2.1.1 i h
      rw [crossRow_cons_of_eq_some (b := b) (by simp [h4]),
        crossRow_cons_of_eq_some (b := b) (by simp [h4])]
      rcases hbi.eq_or_lt with rfl | hbi
      · left
        simp [crossRow_self_succ]
      · right
        simp [hbi, show b < i + 1 by omega, crossRow_succ_of_not_mem hirs]

/-- If `i` is not in the first row and occurs exactly in row `r₀` of the remaining rows, it occurs
exactly in row `r₀ + 1` of the whole tableau. -/
theorem count_rowAt_cons_of_not_mem {row : List ℕ} {rs : List (List ℕ)} {i r₀ : ℕ}
    (hir : i ∉ row) (hc : ∀ r', (rowAt rs r').count i = if r' = r₀ then 1 else 0) (r' : ℕ) :
    (rowAt (row :: rs) r').count i = if r' = r₀ + 1 then 1 else 0 := by
  cases r' with
  | zero => simpa using List.count_eq_zero.2 hir
  | succ r' => simp [hc r']

/-- If the entry `i` of a tableau with weakly increasing rows and distinct entries lies in row
`r`, then inserting `y < i` either crosses `i` in row `r` and `i + 1` in row `r + 1` (the letter
`i` is bumped), or crosses `i` and `i + 1` in the same row, other than `r`. -/
theorem exists_crossRow_of_mem {P : List (List ℕ)} (hs : ∀ row ∈ P, row.Pairwise (· ≤ ·))
    (hnd : P.flatten.Nodup) {y i : ℕ} (hyi : y < i) (hi : i ∈ P.flatten) :
    ∃ r, (∀ r', (rowAt P r').count i = if r' = r then 1 else 0) ∧
      ((crossRow P y i = r ∧ crossRow P y (i + 1) = r + 1) ∨
        (crossRow P y i ≠ r ∧ crossRow P y (i + 1) = crossRow P y i)) := by
  induction P generalizing y with
  | nil => simp at hi
  | cons row rs ih =>
    have hrow := hs row List.mem_cons_self
    have hrs : ∀ row ∈ rs, row.Pairwise (· ≤ ·) := fun r h => hs r (List.mem_cons_of_mem _ h)
    have hnd' : rs.flatten.Nodup := by
      rw [List.flatten_cons] at hnd
      exact hnd.of_append_right
    by_cases hir : i ∈ row
    · exact ⟨0, count_rowAt_and_crossRow_cons_of_mem_head hrow hnd hyi hir⟩
    · have hirs : i ∈ rs.flatten := by
        simp only [List.flatten_cons, List.mem_append] at hi
        exact hi.resolve_left hir
      rcases rowBumpBy_rskLt_cases row y with ⟨h1, -⟩ | ⟨pre, b, post, rfl, h2, h3, h4⟩
      · obtain ⟨r0, hc, -⟩ := ih hrs hnd' hyi hirs
        refine ⟨r0 + 1, count_rowAt_cons_of_not_mem hir hc, Or.inr ⟨?_, ?_⟩⟩
        · rw [crossRow_cons_of_eq_none (by simp [h1])]
          omega
        · rw [crossRow_cons_of_eq_none (by simp [h1]), crossRow_cons_of_eq_none (by simp [h1])]
      · have hb : b ≠ i := fun h => hir (by simp [h])
        by_cases hbi : b < i
        · obtain ⟨r0, hc, hd⟩ := ih hrs hnd' hbi hirs
          refine ⟨r0 + 1, count_rowAt_cons_of_not_mem hir hc, ?_⟩
          rw [crossRow_cons_of_eq_some (b := b) (by simp [h4]),
            crossRow_cons_of_eq_some (b := b) (by simp [h4])]
          simp only [hbi, show b < i + 1 by omega, if_true]
          omega
        · obtain ⟨r0, hc, -⟩ := ih hrs hnd' hyi hirs
          refine ⟨r0 + 1, count_rowAt_cons_of_not_mem hir hc, Or.inr ⟨?_, ?_⟩⟩
          · rw [crossRow_cons_of_eq_some (b := b) (by simp [h4])]
            simp [hbi]
          · rw [crossRow_cons_of_eq_some (b := b) (by simp [h4]),
              crossRow_cons_of_eq_some (b := b) (by simp [h4])]
            simp [hbi, show ¬ b < i + 1 by omega]

/-- For `λ ⊆ μ`, the local rule with no `X` applied to `λ, μ, λ` gives `μ`. -/
theorem localRule_of_le {lam mu : ℕ →₀ ℕ} (h : lam ≤ mu) : localRule lam mu lam false = mu := by
  unfold localRule
  simp only [Bool.false_eq_true, if_false]
  split_ifs with h'
  · subst h'
    simp
  · exact sup_eq_left.2 h

/-- **The local rules realise row insertion.** Let `P` have weakly increasing rows and distinct
entries, and let `y` not be an entry of `P`. Then the shape of the entries `≤ i` of `P ← y` is
given by the local rules from the shapes of the entries `< i` of `P`, the entries `≤ i` of `P`,
and the entries `< i` of `P ← y`; the square holds an `X` iff `y = i`. -/
theorem shapeBelow_rowInsert_succ {P : List (List ℕ)} (hs : ∀ row ∈ P, row.Pairwise (· ≤ ·))
    (hnd : P.flatten.Nodup) {y : ℕ} (hy : y ∉ P.flatten) (i : ℕ) :
    shapeBelow (rowInsert P y) (i + 1) =
      localRule (shapeBelow P i) (shapeBelow P (i + 1)) (shapeBelow (rowInsert P y) i)
        (decide (y = i)) := by
  rw [shapeBelow_rowInsert, shapeBelow_rowInsert]
  rcases lt_trichotomy y i with hyi | rfl | hyi
  · have hd : decide (y = i) = false := decide_eq_false (by omega)
    simp only [hyi, show y < i + 1 by omega, if_true, hd]
    by_cases hi : i ∈ P.flatten
    · obtain ⟨r, hc, hd⟩ := exists_crossRow_of_mem hs hnd hyi hi
      have hμ : shapeBelow P (i + 1) = shapeBelow P i + single r 1 := by
        ext r'
        simp [rowCounts_succ, hc, single_apply, eq_comm]
      rcases hd with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, ← hμ]
        unfold localRule
        simp only [Bool.false_eq_true, if_false, if_true]
        rw [hμ, add_tsub_cancel_left, mapDomain_single]
      · rw [hb, hμ]
        unfold localRule
        have hne : shapeBelow P i + single r 1 ≠ shapeBelow P i + single (crossRow P y i) 1 := by
          intro h
          have := DFunLike.congr_fun h r
          simp [Ne.symm ha] at this
        simp only [Bool.false_eq_true, if_false, hne]
        ext r'
        simp only [Finsupp.add_apply, Finsupp.sup_apply, single_apply]
        split_ifs <;> omega
    · rw [shapeBelow_succ_of_not_mem hi, crossRow_succ_of_not_mem hi]
      unfold localRule
      have hne : shapeBelow P i ≠ shapeBelow P i + single (crossRow P y i) 1 := by
        intro h
        have := DFunLike.congr_fun h (crossRow P y i)
        simp at this
      simp only [Bool.false_eq_true, if_false, hne]
      exact (sup_eq_right.2 le_self_add).symm
  · simp [localRule, crossRow_self_succ, shapeBelow_succ_of_not_mem hy]
  · have hd : decide (y = i) = false := decide_eq_false (by omega)
    simp only [show ¬ y < i by omega, show ¬ y < i + 1 by omega, if_false, add_zero, hd]
    exact (localRule_of_le (shapeBelow_le_succ P i)).symm

/-! ### The labels of a growth diagram -/

variable {n : ℕ}

/-- The word `w 0, w 1, …, w (j - 1)` of the first `j` letters of `w ∈ 𝔖_n` (all `n` letters
if `j ≥ n`). -/
def permPrefix (w : Equiv.Perm (Fin n)) (j : ℕ) : List ℕ :=
  ((List.finRange n).filter fun k : Fin n => decide ((k : ℕ) < j)).map fun k => (w k : ℕ)

/-- The elements `k < j + 1` of `Fin n` are the elements `k < j` followed by `j`, if `j < n`. -/
theorem filter_finRange_lt_succ (n j : ℕ) :
    (List.finRange n).filter (fun k : Fin n => decide ((k : ℕ) < j + 1)) =
      (List.finRange n).filter (fun k : Fin n => decide ((k : ℕ) < j)) ++
        if h : j < n then [⟨j, h⟩] else [] := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ]
    simp only [List.filter_cons, List.filter_map]
    cases j with
    | zero => simp
    | succ j =>
      have h1 : ((fun k : Fin (n + 1) => decide ((k : ℕ) < j + 1 + 1)) ∘ Fin.succ) =
          fun k : Fin n => decide ((k : ℕ) < j + 1) := by
        funext k
        simp
      have h2 : ((fun k : Fin (n + 1) => decide ((k : ℕ) < j + 1)) ∘ Fin.succ) =
          fun k : Fin n => decide ((k : ℕ) < j) := by
        funext k
        simp
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.zero_lt_succ, decide_true, if_true,
        h1, h2, ih, List.map_append, List.cons_append]
      by_cases hj : j < n
      · simp [hj, Fin.succ]
      · simp [hj]

/-- The prefix of length `0` of `w` is empty. -/
theorem permPrefix_zero (w : Equiv.Perm (Fin n)) : permPrefix w 0 = [] := by
  simp [permPrefix]

/-- The prefix of length `j + 1` of `w` is that of length `j` followed by `w j`, if `j < n`. -/
theorem permPrefix_succ (w : Equiv.Perm (Fin n)) (j : ℕ) :
    permPrefix w (j + 1) = permPrefix w j ++ if h : j < n then [(w ⟨j, h⟩ : ℕ)] else [] := by
  rw [permPrefix, filter_finRange_lt_succ, List.map_append]
  split_ifs <;> simp [permPrefix]

/-- The letters of a prefix of a permutation are distinct. -/
theorem nodup_permPrefix (w : Equiv.Perm (Fin n)) (j : ℕ) : (permPrefix w j).Nodup :=
  ((List.nodup_finRange n).filter _).map fun _ _ h => w.injective (Fin.ext h)

/-- The letters of a prefix of `w ∈ 𝔖_n` are `< n`. -/
theorem lt_of_mem_permPrefix {w : Equiv.Perm (Fin n)} {j a : ℕ} (h : a ∈ permPrefix w j) :
    a < n := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  exact (w k).isLt

/-- For `j ≥ n`, the prefix of length `j` of `w` is the whole word `w 0, …, w (n - 1)`. -/
theorem permPrefix_of_le (w : Equiv.Perm (Fin n)) {j : ℕ} (hj : n ≤ j) :
    permPrefix w j = (List.finRange n).map fun k => (w k : ℕ) := by
  rw [permPrefix, List.filter_eq_self.2]
  intro k _
  simpa using lt_of_lt_of_le k.isLt hj

/-- **The labels of a growth diagram** (proof of Theorem 7.13.5, p. 329): `ν(i, j)` is the shape
of the entries `< i` of the insertion tableau of `w 0, …, w (j - 1)`. -/
theorem growthDiagram_eq_shapeBelow {w : Equiv.Perm (Fin n)} {g : ℕ → ℕ → (ℕ →₀ ℕ)}
    (hg : IsGrowthDiagram w g) (i j : ℕ) :
    g i j = shapeBelow (insertWord (permPrefix w j)) i := by
  induction j generalizing i with
  | zero =>
    rw [permPrefix_zero]
    cases i with
    | zero => simpa [insertWord] using hg.zero_left 0
    | succ i => simpa [insertWord] using hg.succ_zero i
  | succ j ih =>
    induction i with
    | zero => simp [hg.zero_left]
    | succ i ihi =>
      rw [hg.succ_succ, ih i, ih (i + 1), ihi, permPrefix_succ]
      by_cases hj : j < n
      · simp only [hj, dite_true]
        rw [insertWord_append, hasX, dif_pos hj]
        have hnd := nodup_permPrefix w (j + 1)
        rw [permPrefix_succ, dif_pos hj] at hnd
        have hperm := flatten_insertWord_perm (permPrefix w j)
        exact (shapeBelow_rowInsert_succ (pairwise_of_mem_insertWord _)
          (hperm.nodup_iff.2 hnd.of_append_left)
          (fun h => List.disjoint_of_nodup_append hnd (hperm.mem_iff.1 h)
            (List.mem_singleton_self _)) i).symm
      · simp only [hj, dite_false, List.append_nil]
        rw [hasX, dif_neg hj]
        exact localRule_of_le (shapeBelow_le_succ _ i)

/-! ### Restricting a tableau to its small entries -/

/-- The entries `< k` of each row of `T` (empty rows kept). -/
def filterRowsLt (k : ℕ) (T : List (List ℕ)) : List (List ℕ) :=
  T.map (List.filter fun a => decide (a < k))

/-- Cutting `filterRowsLt k T` at its first empty row gives the tableau
`EnumerativeCombinatorics.restrictRows k T` of the entries `< k`, which drops the empty rows. -/
theorem takeWhile_filterRowsLt (k : ℕ) (T : List (List ℕ)) :
    (filterRowsLt k T).takeWhile (fun r => !r.isEmpty) =
      restrictRows k T :=
  rfl

/-- Restricting the empty list of rows gives the empty list. -/
@[simp] theorem filterRowsLt_nil (k : ℕ) : filterRowsLt k [] = [] := rfl

/-- Restricting `a :: T` restricts the row `a` and the rows of `T`. -/
@[simp] theorem filterRowsLt_cons (k : ℕ) (a : List ℕ) (T : List (List ℕ)) :
    filterRowsLt k (a :: T) = a.filter (fun x => decide (x < k)) :: filterRowsLt k T := rfl

/-- A single empty row has the same rows as the empty list of rows. -/
theorem rowAt_singleton_nil : rowAt [[]] = rowAt [] := by
  funext r
  cases r <;> simp

/-- Inserting a letter `≥ k` does not move the entries `< k`. -/
theorem rowAt_filterRowsLt_rowInsert_of_le {k y : ℕ} (hky : k ≤ y) (T : List (List ℕ)) :
    rowAt (filterRowsLt k (rowInsert T y)) = rowAt (filterRowsLt k T) := by
  induction T generalizing y with
  | nil =>
    simpa [rowInsert_nil, show ¬ y < k by omega] using rowAt_singleton_nil
  | cons row rs ih =>
    rcases rowBumpBy_rskLt_cases row y with ⟨h1, -⟩ | ⟨pre, b, post, rfl, -, h3, h4⟩
    · rw [rowInsert_cons_of_eq_none h1]
      simp [List.filter_append, show ¬ y < k by omega]
    · rw [rowInsert_cons_of_eq_some h4, filterRowsLt_cons, filterRowsLt_cons]
      refine rowAt_cons_eq_cons_iff.2 ⟨?_, ih (by omega)⟩
      simp [List.filter_append, show ¬ y < k by omega, show ¬ b < k by omega]

/-- Inserting a letter `< k` into a tableau with weakly increasing rows and then restricting to
the entries `< k` is inserting it into the restriction (Step 1 of the proof of (7.51)). -/
theorem rowAt_filterRowsLt_rowInsert_of_lt {k y : ℕ} (hyk : y < k) {T : List (List ℕ)}
    (hT : ∀ row ∈ T, row.Pairwise (· ≤ ·)) :
    rowAt (filterRowsLt k (rowInsert T y)) = rowAt (rowInsert (filterRowsLt k T) y) := by
  induction T generalizing y with
  | nil => simp [rowInsert_nil, hyk]
  | cons row rs ih =>
    have hrow := hT row List.mem_cons_self
    have hrs : ∀ row ∈ rs, row.Pairwise (· ≤ ·) := fun r h => hT r (List.mem_cons_of_mem _ h)
    rcases rowBumpBy_rskLt_cases row y with ⟨h1, h2⟩ | ⟨pre, b, post, rfl, h2, h3, h4⟩
    · rw [rowInsert_cons_of_eq_none h1, filterRowsLt_cons, filterRowsLt_cons,
        rowInsert_cons_of_eq_none (rowBumpBy_rskLt_of_forall_le
          fun a ha => h2 a (List.mem_of_mem_filter ha))]
      simp [List.filter_append, hyk]
    · have hpre : ∀ a ∈ pre.filter (fun x => decide (x < k)), a ≤ y :=
        fun a ha => h2 a (List.mem_of_mem_filter ha)
      by_cases hbk : b < k
      · rw [rowInsert_cons_of_eq_some h4, filterRowsLt_cons, filterRowsLt_cons]
        have : (pre ++ b :: post).filter (fun x => decide (x < k)) =
            pre.filter (fun x => decide (x < k)) ++ b :: post.filter (fun x => decide (x < k)) := by
          simp [List.filter_append, hbk]
        rw [this, rowInsert_cons_of_eq_some (rowBumpBy_rskLt_append_cons hpre h3)]
        refine rowAt_cons_eq_cons_iff.2 ⟨?_, ih hbk hrs⟩
        simp [List.filter_append, hyk]
      · have hpost : post.filter (fun x => decide (x < k)) = [] := by
          simp only [List.pairwise_append, List.pairwise_cons] at hrow
          rw [List.filter_eq_nil_iff]
          intro a ha
          have := hrow.2.1.1 a ha
          simp only [decide_eq_true_eq]
          omega
        rw [rowInsert_cons_of_eq_some h4, filterRowsLt_cons, filterRowsLt_cons]
        have : (pre ++ b :: post).filter (fun x => decide (x < k)) =
            pre.filter (fun x => decide (x < k)) := by
          simp [List.filter_append, hbk, hpost]
        rw [this, rowInsert_cons_of_eq_none (rowBumpBy_rskLt_of_forall_le hpre)]
        refine rowAt_cons_eq_cons_iff.2 ⟨?_, rowAt_filterRowsLt_rowInsert_of_le (by omega) rs⟩
        simp [List.filter_append, hyk, hpost]

/-- Inserting `y` into a list of empty rows gives the rows of `[[y]]`. -/
theorem rowAt_rowInsert_of_rowAt_eq_nil {T : List (List ℕ)} (h : rowAt T = rowAt []) (y : ℕ) :
    rowAt (rowInsert T y) = rowAt [[y]] := by
  cases T with
  | nil => rfl
  | cons a T =>
    obtain ⟨rfl, h'⟩ := rowAt_nil_eq_cons_iff.1 h.symm
    rw [rowInsert_cons_of_eq_none (rfl : rowBumpBy rskLt [] y = ([y], none))]
    exact rowAt_cons_eq_cons_iff.2 ⟨rfl, h'.symm⟩

/-- Row insertion only depends on the rows, up to trailing empty rows. -/
theorem rowAt_rowInsert_congr {T T' : List (List ℕ)} (h : rowAt T = rowAt T') (y : ℕ) :
    rowAt (rowInsert T y) = rowAt (rowInsert T' y) := by
  induction T generalizing T' y with
  | nil => exact (rowAt_rowInsert_of_rowAt_eq_nil h.symm y).symm
  | cons a T ih =>
    cases T' with
    | nil => exact rowAt_rowInsert_of_rowAt_eq_nil h y
    | cons b T' =>
      obtain ⟨rfl, h'⟩ := rowAt_cons_eq_cons_iff.1 h
      rcases h1 : rowBumpBy rskLt a y with ⟨r', _ | c⟩
      · rw [rowInsert_cons_of_eq_none h1, rowInsert_cons_of_eq_none h1]
        exact rowAt_cons_eq_cons_iff.2 ⟨rfl, h'⟩
      · rw [rowInsert_cons_of_eq_some h1, rowInsert_cons_of_eq_some h1]
        exact rowAt_cons_eq_cons_iff.2 ⟨rfl, ih h' c⟩

/-- Inserting a word only depends on the rows of the initial tableau, up to trailing empty rows. -/
theorem rowAt_foldl_rowInsert_congr (u : List ℕ) {T T' : List (List ℕ)} (h : rowAt T = rowAt T') :
    rowAt (u.foldl rowInsert T) = rowAt (u.foldl rowInsert T') := by
  induction u generalizing T T' with
  | nil => simpa using h
  | cons y u ih => exact ih (rowAt_rowInsert_congr h y)

/-- Inserting the letters of `u` into a tableau with weakly increasing rows and restricting to
the entries `< k` is inserting the letters `< k` of `u` into the restriction. -/
theorem rowAt_filterRowsLt_foldl (k : ℕ) (u : List ℕ) {T : List (List ℕ)}
    (hT : ∀ row ∈ T, row.Pairwise (· ≤ ·)) :
    rowAt (filterRowsLt k (u.foldl rowInsert T)) =
      rowAt ((u.filter fun a => decide (a < k)).foldl rowInsert (filterRowsLt k T)) := by
  induction u generalizing T with
  | nil => rfl
  | cons y u ih =>
    rw [List.foldl_cons, ih (pairwise_le_of_mem_rowInsert hT y)]
    by_cases hy : y < k
    · rw [List.filter_cons_of_pos (by simpa using hy), List.foldl_cons]
      exact rowAt_foldl_rowInsert_congr _ (rowAt_filterRowsLt_rowInsert_of_lt hy hT)
    · rw [List.filter_cons_of_neg (by simpa using hy)]
      exact rowAt_foldl_rowInsert_congr _ (rowAt_filterRowsLt_rowInsert_of_le (by omega) T)

/-- Restricting to the entries `< k` does not change the shape of the entries `< k`. -/
theorem shapeBelow_filterRowsLt (k : ℕ) (T : List (List ℕ)) :
    shapeBelow (filterRowsLt k T) k = shapeBelow T k := by
  ext r
  simp only [shapeBelow_apply, rowCounts, filterRowsLt]
  rw [rowAt_map _ List.filter_nil, List.countP_filter]
  simp

/-- The shape of the entries `< k` of the insertion tableau of `u` is the shape of the insertion
tableau of the letters `< k` of `u`. -/
theorem shapeBelow_insertWord_filter (u : List ℕ) (k : ℕ) :
    shapeBelow (insertWord u) k = shapeBelow (insertWord (u.filter fun a => decide (a < k))) k := by
  rw [← shapeBelow_filterRowsLt k (insertWord u)]
  exact shapeBelow_congr (rowAt_filterRowsLt_foldl k u (by simp)) k

/-! ### The tableau of a chain of shapes -/

/-- A strictly increasing list `l` of numbers `< m` is the list of `k < m` lying in `l`. -/
theorem filter_range_mem {l : List ℕ} {m : ℕ} (hl : l.Pairwise (· < ·)) (hm : ∀ a ∈ l, a < m) :
    (List.range m).filter (fun k => decide (k ∈ l)) = l := by
  have hnd : l.Nodup := hl.imp ne_of_lt
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd h1 (by omega))
    ((List.pairwise_lt_range).filter _) hl ?_
  rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd]
  intro a
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hm a h, h⟩⟩

/-- For `m` at least the number of rows of `Q`, the nonempty rows among rows `0, …, m - 1` of `Q`
are the nonempty rows of `Q`. -/
theorem filter_map_rowAt_range (Q : List (List ℕ)) {m : ℕ} (hm : Q.length ≤ m) :
    ((List.range m).map (rowAt Q)).filter (fun l => !l.isEmpty) =
      Q.filter (fun l => !l.isEmpty) := by
  induction Q generalizing m with
  | nil => simp [List.filter_eq_nil_iff]
  | cons a Q ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    have hcomp : rowAt (a :: Q) ∘ Nat.succ = rowAt Q := by
      funext r
      simp
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, hcomp, rowAt_cons_zero,
      List.filter_cons, List.filter_cons, ih (by simpa using hm)]

/-- A list of nonempty rows has at most as many rows as entries. -/
theorem length_le_length_flatten {T : List (List ℕ)} (hT : ∀ row ∈ T, row ≠ []) :
    T.length ≤ T.flatten.length := by
  induction T with
  | nil => simp
  | cons a T ih =>
    have ha : a.length ≠ 0 := by simpa using hT a List.mem_cons_self
    have := ih fun r h => hT r (List.mem_cons_of_mem _ h)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- A list of rows with distinct entries `< m` has at most `m` entries. -/
theorem length_flatten_le {T : List (List ℕ)} {m : ℕ} (hnd : T.flatten.Nodup)
    (hlt : ∀ a ∈ T.flatten, a < m) : T.flatten.length ≤ m := by
  simpa using (hnd.subperm fun a ha => List.mem_range.2 (hlt a ha)).length_le

/-- A chain tableau whose rows are those of `Q` (up to trailing empty rows) is `Q`, when `Q` has
no empty row and at most `m` rows. -/
theorem tabOfChain_eq_of_rowAt {c : ℕ → (ℕ →₀ ℕ)} {m : ℕ} {Q : List (List ℕ)}
    (h : ∀ r, (List.range m).filter (fun k => decide (c (k + 1) r ≠ c k r)) = rowAt Q r)
    (hm : Q.length ≤ m) (hne : ∀ row ∈ Q, row ≠ []) : tabOfChain c m = Q := by
  unfold tabOfChain
  rw [show (fun r => (List.range m).filter (fun k => decide (c (k + 1) r ≠ c k r))) = rowAt Q
      from funext h, filter_map_rowAt_range Q hm, List.filter_eq_self]
  intro a ha
  simpa using hne a ha

/-- **The chain tableau of the restrictions** (Step 3 of the proof of (7.51)): a tableau `Q`
with weakly increasing rows, distinct entries `< m` and no empty row is the tableau of the
chain of the shapes of its entries `< 0`, `< 1`, …, `< m`. -/
theorem tabOfChain_shapeBelow {Q : List (List ℕ)} {m : ℕ} (hs : ∀ row ∈ Q, row.Pairwise (· ≤ ·))
    (hnd : Q.flatten.Nodup) (hlt : ∀ a ∈ Q.flatten, a < m) (hne : ∀ row ∈ Q, row ≠ []) :
    tabOfChain (fun k => shapeBelow Q k) m = Q := by
  have hrow : ∀ r, (List.range m).filter
      (fun k => decide (shapeBelow Q (k + 1) r ≠ shapeBelow Q k r)) = rowAt Q r := by
    intro r
    have hiff : ∀ k, decide (shapeBelow Q (k + 1) r ≠ shapeBelow Q k r) =
        decide (k ∈ rowAt Q r) := by
      intro k
      simp [rowCounts_succ, List.count_eq_zero]
    simp only [hiff]
    refine filter_range_mem ?_ fun a ha => hlt a (mem_flatten_of_mem_rowAt ha)
    rcases rowAt_eq_nil_or_mem Q r with h | h
    · simp [h]
    · exact ((hs _ h).and ((List.nodup_flatten.1 hnd).1 _ h)).imp fun h => lt_of_le_of_ne h.1 h.2
  exact tabOfChain_eq_of_rowAt hrow
    ((length_le_length_flatten hne).trans (length_flatten_le hnd hlt)) hne

/-! ### The recording tableau -/

/-- If the entries of `T` are `< c`, the insertion path of `T ← y` ends in row `crossRow T y c`
(rows numbered from `i`). -/
theorem getLast?_insertionPathFromBy {T : List (List ℕ)} {c : ℕ} (hlt : ∀ a ∈ T.flatten, a < c)
    (i y : ℕ) : (insertionPathFromBy rskLt i T y).getLast?.map Prod.fst =
      Option.some (i + crossRow T y c) := by
  induction T generalizing i y with
  | nil => simp [insertionPathFromBy, crossRow]
  | cons row rs ih =>
    have hrs : ∀ a ∈ rs.flatten, a < c := fun a h => hlt a (by simp [List.mem_flatten.1 h])
    rcases rowBumpBy_rskLt_cases row y with ⟨h1, -⟩ | ⟨pre, b, post, rfl, -, -, h4⟩
    · rw [crossRow_cons_of_eq_none (by simp [h1])]
      simp [insertionPathFromBy, h1]
    · have hb : b < c := hlt b (by simp)
      rw [crossRow_cons_of_eq_some (b := b) (by simp [h4]), if_pos hb]
      have := ih hrs (i + 1) b
      simp only [insertionPathFromBy, h4]
      rcases hl : (insertionPathFromBy rskLt (i + 1) rs b).getLast? with _ | p
      · simp [hl] at this
      · simp only [hl, Option.map_some, Option.some.injEq] at this
        rw [List.getLast?_cons, hl]
        simp only [Option.getD_some, Option.map_some, Option.some.injEq, this]
        omega

/-- If the entries of `T` are `< c`, the cell added by inserting `y` lies in row
`crossRow T y c`. -/
theorem newCell_fst {T : List (List ℕ)} {c : ℕ} (hlt : ∀ a ∈ T.flatten, a < c) (y : ℕ) :
    (newCell T y).1 = crossRow T y c := by
  have := getLast?_insertionPathFromBy hlt 0 y
  rcases hl : (insertionPathFromBy rskLt 0 T y).getLast? with _ | p
  · simp [hl] at this
  · simp only [hl, Option.map_some, Option.some.injEq, zero_add] at this
    simp [newCell, newCellBy, insertionPathBy, hl, this]

/-- If the entries of `T` are `< c`, inserting `y` adds a row exactly when `crossRow T y c` is the
number of rows of `T`. -/
theorem length_rowInsert_of_forall_lt {T : List (List ℕ)} {c : ℕ} (hlt : ∀ a ∈ T.flatten, a < c)
    (y : ℕ) :
    (rowInsert T y).length = T.length + if crossRow T y c = T.length then 1 else 0 := by
  induction T generalizing y with
  | nil => simp [rowInsert_nil, crossRow]
  | cons row rs ih =>
    have hrs : ∀ a ∈ rs.flatten, a < c := fun a h => hlt a (by simp [List.mem_flatten.1 h])
    rcases rowBumpBy_rskLt_cases row y with ⟨h1, -⟩ | ⟨pre, b, post, rfl, -, -, h4⟩
    · rw [rowInsert_cons_of_eq_none h1, crossRow_cons_of_eq_none (by simp [h1])]
      simp
    · have hb : b < c := hlt b (by simp)
      rw [rowInsert_cons_of_eq_some h4, crossRow_cons_of_eq_some (b := b) (by simp [h4]),
        if_pos hb, List.length_cons, List.length_cons, ih hrs b]
      split_ifs <;> omega

/-- Appending `i` to row `r ≤ Q.length` of `Q` appends `i` to row `r` and leaves the other rows
unchanged. -/
theorem rowAt_appendAtRow {Q : List (List ℕ)} {r : ℕ} (hr : r ≤ Q.length) (i r' : ℕ) :
    rowAt (appendAtRow Q r i) r' = rowAt Q r' ++ if r' = r then [i] else [] := by
  induction Q generalizing r r' with
  | nil =>
    obtain rfl : r = 0 := by simpa using hr
    cases r' <;> simp [appendAtRow]
  | cons a Q ih =>
    cases r with
    | zero => cases r' <;> simp [appendAtRow]
    | succ r =>
      cases r' with
      | zero => simp [appendAtRow]
      | succ r' => simp [appendAtRow, ih (by simpa using hr)]

/-- Appending an entry to row `r ≤ Q.length` of `Q` adds a row exactly when `r = Q.length`. -/
theorem length_appendAtRow {Q : List (List ℕ)} {r : ℕ} (hr : r ≤ Q.length) (i : ℕ) :
    (appendAtRow Q r i).length = Q.length + if r = Q.length then 1 else 0 := by
  induction Q generalizing r with
  | nil =>
    obtain rfl : r = 0 := by simpa using hr
    simp [appendAtRow]
  | cons a Q ih =>
    cases r with
    | zero => simp [appendAtRow]
    | succ r =>
      simp only [appendAtRow, List.length_cons, ih (by simpa using hr)]
      split_ifs <;> omega

/-- Appending an entry to a row of a list of nonempty rows produces no empty row. -/
theorem ne_nil_of_mem_appendAtRow {Q : List (List ℕ)} (hQ : ∀ row ∈ Q, row ≠ []) (r i : ℕ) :
    ∀ row ∈ appendAtRow Q r i, row ≠ [] := by
  induction Q generalizing r with
  | nil => simp [appendAtRow]
  | cons a Q ih =>
    have hQ' : ∀ row ∈ Q, row ≠ [] := fun row h => hQ row (List.mem_cons_of_mem _ h)
    cases r with
    | zero =>
      simp only [appendAtRow, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simp, hQ'⟩
    | succ r =>
      simp only [appendAtRow, List.mem_cons, forall_eq_or_imp]
      exact ⟨hQ a List.mem_cons_self, ih hQ' r⟩

/-- The columns `(0, w 0), …, (j - 1, w (j - 1))` of the two-line array of `w` (all `n` of them
if `j ≥ n`). -/
def pairPrefix (w : Equiv.Perm (Fin n)) (j : ℕ) : List (ℕ × ℕ) :=
  ((List.finRange n).filter fun k : Fin n => decide ((k : ℕ) < j)).map
    fun k : Fin n => ((k : ℕ), (w k : ℕ))

/-- The first `j + 1` columns of the two-line array of `w` are the first `j` columns followed by
`(j, w j)`, if `j < n`. -/
theorem pairPrefix_succ (w : Equiv.Perm (Fin n)) (j : ℕ) :
    pairPrefix w (j + 1) =
      pairPrefix w j ++ if h : j < n then [(j, (w ⟨j, h⟩ : ℕ))] else [] := by
  rw [pairPrefix, filter_finRange_lt_succ, List.map_append]
  split_ifs <;> simp [pairPrefix]

/-- The bottom line of the first `j` columns of the two-line array of `w` is
`w 0, …, w (j - 1)`. -/
theorem map_snd_pairPrefix (w : Equiv.Perm (Fin n)) (j : ℕ) :
    (pairPrefix w j).map Prod.snd = permPrefix w j := by
  simp [pairPrefix, permPrefix]

/-- RSK on `L ++ [p]` is one RSK step with `p` applied to RSK on `L`. -/
theorem rskList_append_singleton_eq_rskStep (L : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    rskList (L ++ [p]) = rskStep (rskList L) p := by
  simp [rskList, rskListBy, rskStep, List.foldl_append]

/-- The RSK algorithm on the first `m` columns of the two-line array of `w`: the insertion
tableau is that of `w 0, …, w (m - 1)`, and row `r` of the recording tableau lists the `k < m`
whose insertion adds a cell to row `r`. -/
theorem rskList_pairPrefix (w : Equiv.Perm (Fin n)) {m : ℕ} (hm : m ≤ n) :
    (rskList (pairPrefix w m)).1 = insertWord (permPrefix w m) ∧
      (rskList (pairPrefix w m)).2.length = (rskList (pairPrefix w m)).1.length ∧
      (∀ row ∈ (rskList (pairPrefix w m)).2, row ≠ []) ∧
      ∀ r, rowAt (rskList (pairPrefix w m)).2 r = (List.range m).filter fun k =>
        decide (shapeBelow (insertWord (permPrefix w (k + 1))) n r ≠
          shapeBelow (insertWord (permPrefix w k)) n r) := by
  induction m with
  | zero =>
    have h0 : pairPrefix w 0 = [] := by simp [pairPrefix]
    simp [h0, permPrefix_zero, rskList, rskListBy, insertWord]
  | succ m ih =>
    have hmn : m < n := by omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    set y : ℕ := (w ⟨m, hmn⟩ : ℕ) with hy
    have hyn : y < n := (w ⟨m, hmn⟩).isLt
    set P := (rskList (pairPrefix w m)).1 with hP
    set Q := (rskList (pairPrefix w m)).2 with hQ
    have hlt : ∀ a ∈ P.flatten, a < n := fun a ha =>
      lt_of_mem_permPrefix ((h1 ▸ flatten_insertWord_perm (permPrefix w m)).mem_iff.1 ha)
    have hPm1 : insertWord (permPrefix w (m + 1)) = rowInsert P y := by
      rw [permPrefix_succ, dif_pos hmn, insertWord_append, h1]
    have hstep : rskList (pairPrefix w (m + 1)) =
        (rowInsert P y, appendAtRow Q (crossRow P y n) m) := by
      rw [pairPrefix_succ, dif_pos hmn, rskList_append_singleton_eq_rskStep]
      simp only [rskStep, rskStepBy]
      rw [← newCell_fst hlt y]
      rfl
    have ha : crossRow P y n ≤ Q.length := h2 ▸ crossRow_le_length P y n
    rw [hstep]
    refine ⟨hPm1.symm, ?_, ne_nil_of_mem_appendAtRow h3 _ _, fun r => ?_⟩
    · rw [length_appendAtRow ha, length_rowInsert_of_forall_lt hlt, h2]
    · rw [rowAt_appendAtRow ha, h4 r, List.range_succ, List.filter_append]
      congr 1
      simp only [List.filter_cons, List.filter_nil]
      rw [hPm1, shapeBelow_rowInsert, if_pos hyn, ← h1]
      by_cases hr : r = crossRow P y n <;> simp [hr]

/-- The two-line array of a permutation `w` is `(0, w 0), (1, w 1), …, (n - 1, w (n - 1))`. -/
theorem twoLineArray_permNatMatrix_eq_map_finRange (w : Equiv.Perm (Fin n)) :
    twoLineArray (permNatMatrix w) =
      (List.finRange n).map fun k : Fin n => ((k : ℕ), (w k : ℕ)) := by
  have h1 : (permNatMatrix w).toMultiset =
      ↑((List.finRange n).map fun k : Fin n => ((k : ℕ), (w k : ℕ))) := by
    rw [permNatMatrix, map_sum]
    simp only [toMultiset_single, one_nsmul]
    have : (fun x : Fin n => ({((x : ℕ), (w x : ℕ))} : Multiset (ℕ × ℕ))) =
        (fun x => {x}) ∘ (fun k : Fin n => ((k : ℕ), (w k : ℕ))) := rfl
    rw [Finset.sum_eq_multiset_sum, this, ← Multiset.map_map, Multiset.sum_map_singleton,
      Fin.univ_val_map, List.ofFn_eq_map]
  rw [twoLineArray, h1, Multiset.map_coe, Multiset.coe_sort, List.mergeSort_eq_self, List.map_map]
  · simp
  · simp only [List.pairwise_map]
    refine (List.pairwise_lt_finRange n).imp fun {a b} h => ?_
    exact Prod.Lex.le_iff.2 (Or.inl (by simpa using h))

/-- The first `n` columns of the two-line array of `w ∈ 𝔖_n` are all its columns. -/
theorem pairPrefix_self (w : Equiv.Perm (Fin n)) :
    pairPrefix w n = (List.finRange n).map fun k : Fin n => ((k : ℕ), (w k : ℕ)) := by
  rw [pairPrefix, List.filter_eq_self.2]
  intro k _
  simp

end EnumerativeCombinatorics
