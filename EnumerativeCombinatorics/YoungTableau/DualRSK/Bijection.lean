/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.DualRSK.Content
public import EnumerativeCombinatorics.YoungTableau.DualRSK.Insertion

/-!
# The dual RSK algorithm is a bijection

On a two-line array with weakly increasing top line and, among equal top entries, strictly
increasing bottom line (the two-line arrays of `(0,1)`-matrices), Steps 1 and 2 of dual row
insertion (`EnumerativeCombinatorics.YoungTableau.DualRSK.Insertion`) make the recording
tableau `Q` semistandard of the shape of `P`, its largest entry being the last top entry, placed
in the rightmost cell holding it (Step 3). Removing that corner from `Q` and reversing the dual
insertion from it in `P` inverts the last step (Step 4), which gives Theorem 7.14.2:
`A ↦ (P, Q)` is a bijection from `(0,1)`-matrices of finite support to pairs `(Tᵗ, Q)` with `T`
an SSYT of shape `μᵗ` and `Q` an SSYT of shape `μ`.

## Main definitions

* `EnumerativeCombinatorics.IsSemistandardRows`: a semistandard tableau given by its rows
  (equivalent to `IsSSYTRows`: `isSemistandardRows_iff_isSSYTRows`).

## Main results

* `EnumerativeCombinatorics.forwardInv_snoc`: Step 3.
* `EnumerativeCombinatorics.eq_of_rskListBy_eq`,
  `EnumerativeCombinatorics.exists_rskListBy_eq`: the dual RSK algorithm is injective
  and onto on strictly increasing two-line arrays, the two halves of Theorem 7.14.2.

## Implementation notes

Tableaux are lists of rows, as the algorithm produces them; a dual tableau is read as
`ssytCols T` and a semistandard one as `ssytRows Q` only at the end
(`EnumerativeCombinatorics.exists_ssytCols_ssytRows`). The book omits the proof
("analogous to that of Theorem 7.11.5"); it is written out here for the comparison `≥`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Theorem 7.14.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open List

/-! ### Semistandard tableaux given by their rows -/

section SSYTRows

/-- `(i, j)` is a cell of the tableau `Q` given by its rows. -/
def IsCell (Q : List (List ℕ)) (i j : ℕ) : Prop := j < (Q.getD i []).length

/-- The entry of `Q` in the cell `(i, j)` (`0` outside `Q`). -/
def ent (Q : List (List ℕ)) (i j : ℕ) : ℕ := (Q.getD i []).getD j 0

/-- A semistandard tableau given by its rows: nonempty rows, weakly increasing along rows,
strictly increasing down columns (and every cell has the cells above it). -/
def IsSemistandardRows (Q : List (List ℕ)) : Prop :=
  (∀ r ∈ Q, r ≠ []) ∧
    (∀ i j1 j2, j1 < j2 → IsCell Q i j2 → ent Q i j1 ≤ ent Q i j2) ∧
    ∀ i1 i2 j, i1 < i2 → IsCell Q i2 j → IsCell Q i1 j ∧ ent Q i1 j < ent Q i2 j

/-- The cells after appending at the end of row `i`. -/
theorem isCell_appendAtRow (Q : List (List ℕ)) (i u : ℕ) (hi : i ≤ Q.length) (m j : ℕ) :
    IsCell (appendAtRow Q i u) m j ↔ IsCell Q m j ∨ (m = i ∧ j = (Q.getD i []).length) := by
  unfold IsCell
  rw [getD_appendAtRow Q i u hi]
  split_ifs with h
  · subst h; simp; omega
  · simp [h]

/-- The entries after appending `u` at the end of row `i`. -/
theorem ent_appendAtRow (Q : List (List ℕ)) (i u : ℕ) (hi : i ≤ Q.length) (m j : ℕ) :
    ent (appendAtRow Q i u) m j =
      if m = i ∧ j = (Q.getD i []).length then u else ent Q m j := by
  unfold ent
  rw [getD_appendAtRow Q i u hi]
  split_ifs with h1 h2 h2
  · rw [getD_append_singleton, if_pos h2.2]
  · subst h1
    rw [getD_append_singleton, if_neg (fun h => h2 ⟨rfl, h⟩)]
  · exact absurd h2.1 h1
  · rfl

/-- Appending keeps every row nonempty. -/
theorem forall_ne_nil_appendAtRow (Q : List (List ℕ)) (hQ : ∀ r ∈ Q, r ≠ []) (i u : ℕ) :
    ∀ r ∈ appendAtRow Q i u, r ≠ [] := by
  induction Q generalizing i with
  | nil => simp [appendAtRow]
  | cons s ss ih =>
    rcases i with _ | i
    · intro r hr
      simp only [appendAtRow, mem_cons] at hr
      rcases hr with rfl | hr
      · simp
      · exact hQ r (by simp [hr])
    · intro r hr
      simp only [appendAtRow, mem_cons] at hr
      rcases hr with rfl | hr
      · exact hQ _ (by simp)
      · exact ih (fun x hx => hQ x (by simp [hx])) i r hr

/-- Appending `u` at the end of row `i` keeps a tableau semistandard when `u` is at least every
entry and strictly larger than the entry above the new cell. -/
theorem isSemistandardRows_appendAtRow (Q : List (List ℕ)) (hQ : IsSemistandardRows Q) (i u : ℕ)
    (hi : i ≤ Q.length) (hmax : ∀ m j, IsCell Q m j → ent Q m j ≤ u)
    (habove : ∀ n, i = n + 1 →
      IsCell Q n (Q.getD i []).length ∧ ent Q n (Q.getD i []).length < u) :
    IsSemistandardRows (appendAtRow Q i u) := by
  obtain ⟨h0, h1, h2⟩ := hQ
  refine ⟨forall_ne_nil_appendAtRow Q h0 i u, fun m j1 j2 hj hc => ?_, fun i1 i2 j hlt hc => ?_⟩
  · rw [isCell_appendAtRow Q i u hi] at hc
    rw [ent_appendAtRow Q i u hi, ent_appendAtRow Q i u hi]
    rcases hc with hc | ⟨rfl, rfl⟩
    · have hc1 : IsCell Q m j1 := lt_trans hj hc
      rw [if_neg (fun ⟨hm, _⟩ => by subst hm; unfold IsCell at hc1; omega),
        if_neg (fun ⟨hm, _⟩ => by subst hm; unfold IsCell at hc; omega)]
      exact h1 m j1 j2 hj hc
    · rw [if_neg (fun h => by omega), if_pos ⟨rfl, rfl⟩]
      exact hmax m j1 hj
  · rw [isCell_appendAtRow Q i u hi] at hc
    rw [isCell_appendAtRow Q i u hi, ent_appendAtRow Q i u hi, ent_appendAtRow Q i u hi]
    rcases hc with hc | ⟨rfl, rfl⟩
    · obtain ⟨hc1, hlt1⟩ := h2 i1 i2 j hlt hc
      refine ⟨Or.inl hc1, ?_⟩
      rw [if_neg (fun ⟨hm, _⟩ => by subst hm; unfold IsCell at hc1; omega),
        if_neg (fun ⟨hm, _⟩ => by subst hm; unfold IsCell at hc; omega)]
      exact hlt1
    · obtain ⟨n, rfl⟩ : ∃ n, i2 = n + 1 := ⟨i2 - 1, by omega⟩
      obtain ⟨hn1, hn2⟩ := habove n rfl
      rw [if_neg (fun h => by omega), if_pos ⟨rfl, rfl⟩]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · obtain ⟨hc', hlt'⟩ := h2 i1 n _ h hn1
        exact ⟨Or.inl hc', lt_trans hlt' hn2⟩
      · subst h; exact ⟨Or.inl hn1, hn2⟩

/-- Remove the last entry of row `i` (and the row, if it becomes empty). -/
def dropLastAtRow : List (List ℕ) → ℕ → List (List ℕ)
  | [], _ => []
  | r :: rs, 0 => if r.dropLast = [] then rs else r.dropLast :: rs
  | r :: rs, n + 1 => r :: dropLastAtRow rs n

/-- Removing the appended entry gives back the tableau. -/
theorem dropLastAtRow_appendAtRow (Q : List (List ℕ)) (hQ : ∀ r ∈ Q, r ≠ []) (i u : ℕ)
    (hi : i ≤ Q.length) : dropLastAtRow (appendAtRow Q i u) i = Q := by
  induction Q generalizing i with
  | nil =>
    simp only [length_nil, Nat.le_zero] at hi; subst hi; simp [appendAtRow, dropLastAtRow]
  | cons r rs ih =>
    rcases i with _ | i
    · simp [appendAtRow, dropLastAtRow, hQ r (by simp)]
    · simp only [appendAtRow, dropLastAtRow]
      rw [ih (fun x hx => hQ x (by simp [hx])) i (by simpa using hi)]

/-- Putting back the removed last entry of row `i` gives back the tableau. -/
theorem appendAtRow_dropLastAtRow (Q : List (List ℕ)) (hQ : ∀ r ∈ Q, r ≠ []) (i : ℕ)
    (hi : i < Q.length) (hlast : (Q.getD i []).length = 1 → i + 1 = Q.length) :
    appendAtRow (dropLastAtRow Q i) i ((Q.getD i []).getLastD 0) = Q := by
  induction Q generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    rcases i with _ | i
    · have hr := hQ r (by simp)
      obtain ⟨r', k, hrk⟩ := (List.eq_nil_or_concat r).resolve_left hr
      rw [concat_eq_append] at hrk
      subst hrk
      by_cases he : r' = []
      · subst he
        have : rs = [] := by simpa using hlast (by simp)
        subst this
        simp [dropLastAtRow, appendAtRow]
      · simp [dropLastAtRow, appendAtRow, he]
    · simp only [dropLastAtRow, appendAtRow, getD_cons_succ]
      rw [ih (fun x hx => hQ x (by simp [hx])) i (by simpa using hi)
        (fun h => by simpa using hlast (by simpa using h))]

/-- Removing the last entry of row `i` keeps at least `i` rows. -/
theorem le_length_dropLastAtRow (Q : List (List ℕ)) (i : ℕ) (hi : i < Q.length) :
    i ≤ (dropLastAtRow Q i).length := by
  induction Q generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    rcases i with _ | i
    · simp
    · simp only [dropLastAtRow, length_cons, Nat.add_le_add_iff_right]
      exact ih i (by simpa using hi)

/-- Removing an entry keeps every row nonempty. -/
theorem ne_nil_of_mem_dropLastAtRow (Q : List (List ℕ)) (hQ : ∀ r ∈ Q, r ≠ []) (i : ℕ) :
    ∀ r ∈ dropLastAtRow Q i, r ≠ [] := by
  induction Q generalizing i with
  | nil => simp [dropLastAtRow]
  | cons s ss ih =>
    rcases i with _ | i
    · intro r hr
      simp only [dropLastAtRow] at hr
      split_ifs at hr with h
      · exact hQ r (by simp [hr])
      · simp only [mem_cons] at hr
        rcases hr with rfl | hr
        · exact h
        · exact hQ r (by simp [hr])
    · intro r hr
      simp only [dropLastAtRow, mem_cons] at hr
      rcases hr with rfl | hr
      · exact hQ _ (by simp)
      · exact ih (fun x hx => hQ x (by simp [hx])) i r hr

/-- Removing a corner keeps a tableau semistandard. -/
theorem isSemistandardRows_dropLastAtRow (Q : List (List ℕ)) (hQ : IsSemistandardRows Q) (i : ℕ)
    (hi : i < Q.length) (hc : (Q.getD (i + 1) []).length < (Q.getD i []).length) :
    IsSemistandardRows (dropLastAtRow Q i) := by
  have hne := hQ.1
  have hlast : (Q.getD i []).length = 1 → i + 1 = Q.length := by
    intro h1
    by_contra hne'
    have hlt : i + 1 < Q.length := by omega
    have := hne _ (List.getElem_mem hlt)
    rw [getD_eq_getElem _ _ hlt] at hc
    exact this (List.eq_nil_of_length_eq_zero (by omega))
  set Q' := dropLastAtRow Q i with hQ'
  have hQQ := appendAtRow_dropLastAtRow Q hne i hi hlast
  rw [← hQ'] at hQQ
  have hi' : i ≤ Q'.length := le_length_dropLastAtRow Q i hi
  set x := (Q.getD i []).getLastD 0
  have hcell : ∀ m j, IsCell Q m j ↔ IsCell Q' m j ∨ (m = i ∧ j = (Q'.getD i []).length) := by
    intro m j; rw [← isCell_appendAtRow Q' i x hi', hQQ]
  have hent : ∀ m j, IsCell Q' m j → ent Q m j = ent Q' m j := by
    intro m j hmj
    rw [← hQQ, ent_appendAtRow Q' i x hi', if_neg]
    rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hmj
  have hlenQ : (Q.getD i []).length = (Q'.getD i []).length + 1 := by
    have := (hcell i (Q'.getD i []).length).mpr (Or.inr ⟨rfl, rfl⟩)
    unfold IsCell at this
    have h2 : ¬ IsCell Q i ((Q'.getD i []).length + 1) := by
      rw [hcell]; unfold IsCell; omega
    unfold IsCell at h2; omega
  obtain ⟨_, h1, h2⟩ := hQ
  refine ⟨ne_nil_of_mem_dropLastAtRow Q hne i, fun m j1 j2 hj hmc => ?_,
    fun i1 i2 j hlt hmc => ?_⟩
  · have hmc1 : IsCell Q' m j1 := lt_trans hj hmc
    rw [← hent m j1 hmc1, ← hent m j2 hmc]
    exact h1 m j1 j2 hj ((hcell m j2).mpr (Or.inl hmc))
  · obtain ⟨hc1, hlt1⟩ := h2 i1 i2 j hlt ((hcell i2 j).mpr (Or.inl hmc))
    have hc1' : IsCell Q' i1 j := by
      rcases (hcell i1 j).mp hc1 with h | ⟨rfl, rfl⟩
      · exact h
      · exfalso
        have : IsCell Q (i1 + 1) (Q'.getD i1 []).length := by
          rcases Nat.lt_or_ge (i1 + 1) i2 with h | h
          · exact (h2 _ _ _ h ((hcell i2 _).mpr (Or.inl hmc))).1
          · have : i2 = i1 + 1 := by omega
            subst this; exact (hcell _ _).mpr (Or.inl hmc)
        unfold IsCell at this
        omega
    refine ⟨hc1', ?_⟩
    rw [← hent _ _ hc1', ← hent _ _ hmc]
    exact hlt1

/-- `IsSemistandardRows` and `IsSSYTRows` are the same condition on a row list. -/
theorem isSemistandardRows_iff_isSSYTRows (Q : List (List ℕ)) :
    IsSemistandardRows Q ↔ IsSSYTRows Q := by
  have hT : IsTrans (List ℕ) RowAbove := ⟨fun _ _ _ => RowAbove.trans⟩
  have hidx : ∀ i j, IsCell Q i j → ∃ h : i < Q.length, Q.getD i [] = Q[i] := by
    intro i j hc
    by_cases h : i < Q.length
    · exact ⟨h, getD_eq_getElem _ _ h⟩
    · rw [IsCell, getD_eq_default _ _ (not_lt.1 h)] at hc
      exact absurd hc (Nat.not_lt_zero _)
  unfold IsSemistandardRows IsSSYTRows ent
  rw [isChain_iff_pairwise, pairwise_iff_getElem]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun r hr => ⟨h0 r hr, ?_⟩, fun i1 i2 hi1 hi2 hlt => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := getElem_of_mem hr
      rw [pairwise_iff_getElem]
      intro j1 j2 hj1 hj2 hj
      have := h1 i j1 j2 hj (by rw [IsCell, getD_eq_getElem _ _ hi]; exact hj2)
      rwa [getD_eq_getElem _ _ hi, getD_eq_getElem _ _ hj1, getD_eq_getElem _ _ hj2] at this
    · have hl : Q[i2].length ≤ Q[i1].length := by
        by_contra hc
        have := (h2 i1 i2 Q[i1].length hlt
          (by rw [IsCell, getD_eq_getElem _ _ hi2]; omega)).1
        rw [IsCell, getD_eq_getElem _ _ hi1] at this
        exact lt_irrefl _ this
      refine ⟨hl, fun j hj => ?_⟩
      have := (h2 i1 i2 j hlt (by rw [IsCell, getD_eq_getElem _ _ hi2]; exact hj)).2
      rwa [getD_eq_getElem _ _ hi1, getD_eq_getElem _ _ hi2] at this
  · rintro ⟨h0, h1⟩
    refine ⟨fun r hr => (h0 r hr).1, fun i j1 j2 hj hc => ?_, fun i1 i2 j hlt hc => ?_⟩
    · obtain ⟨hi, he⟩ := hidx i j2 hc
      rw [IsCell, he] at hc
      rw [he, getD_eq_getElem _ _ (hj.trans hc), getD_eq_getElem _ _ hc]
      exact pairwise_iff_getElem.1 (h0 _ (getElem_mem hi)).2 j1 j2 _ hc hj
    · obtain ⟨hi2, he2⟩ := hidx i2 j hc
      have hR := h1 i1 i2 (hlt.trans hi2) hi2 hlt
      rw [IsCell, he2] at hc
      rw [IsCell, he2, getD_eq_getElem _ _ (hlt.trans hi2)]
      exact ⟨lt_of_lt_of_le hc hR.1, hR.2 j hc⟩

end SSYTRows

/-! ### The dual RSK algorithm on two-line arrays (Step 3) -/

section Forward

/-- The length of row `m`, read from the list of row lengths. -/
theorem length_getD_eq_getD_map (P : List (List ℕ)) (m : ℕ) :
    (P.getD m []).length = (P.map length).getD m 0 := by
  induction P generalizing m with
  | nil => simp
  | cons r rs ih => cases m <;> simp only [getD_cons_succ, getD_cons_zero, map_cons, ih]

/-- Row insertion lengthens the row of the new cell by one and no other row. -/
theorem length_getD_rowInsertBy (lt : ℕ → ℕ → Bool) (P : List (List ℕ)) (k m : ℕ) :
    ((rowInsertBy lt P k).getD m []).length =
      if m = (newCellBy lt P k).1 then (P.getD m []).length + 1 else (P.getD m []).length := by
  rw [length_getD_eq_getD_map, map_length_rowInsertBy lt P k 0, ← length_getD_eq_getD_map,
    getD_appendAtRow _ _ _ (newCellBy_fst_le_length lt P k)]
  split_ifs with h
  · subst h; simp
  · rfl

/-- The rows of a dual tableau weakly decrease in length. -/
theorem IsDualRows.length_getD_succ_le {P : List (List ℕ)} (hP : IsDualRows P) (n : ℕ) :
    (P.getD (n + 1) []).length ≤ (P.getD n []).length := by
  induction P generalizing n with
  | nil => simp
  | cons r rs ih =>
    rw [isDualRows_cons_iff] at hP
    rcases n with _ | n
    · simp only [getD_cons_succ, getD_cons_zero, getD_zero_eq_headD]
      exact hP.2.1.1
    · simp only [getD_cons_succ]
      exact ih hP.2.2 n

/-- The last step of the algorithm. -/
theorem rskListBy_append_singleton (lt : ℕ → ℕ → Bool) (w : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    rskListBy lt (w ++ [x]) = rskStepBy lt (rskListBy lt w) x := by
  simp [rskListBy, foldl_append]

/-- The insertion tableau of the dual RSK algorithm is dual. -/
theorem isDualRows_rskListBy (w : List (ℕ × ℕ)) : IsDualRows (rskListBy rskStarLt w).1 := by
  induction w using List.reverseRecOn with
  | nil => exact isDualRows_nil
  | append_singleton w x ih =>
    rw [rskListBy_append_singleton]
    exact isDualRows_rowInsertBy' _ ih _

/-- The invariant of the dual RSK algorithm after a step that inserted the top entry `u` into
the cell `c`: `Q` is semistandard of the shape of `P`, `u` is its largest entry, and `c` is the
rightmost cell holding `u`. -/
def ForwardInv (P Q : List (List ℕ)) (u : ℕ) (c : ℕ × ℕ) : Prop :=
  IsSemistandardRows Q ∧ P.map length = Q.map length ∧ (∀ m j, IsCell Q m j → ent Q m j ≤ u) ∧
    IsCell Q c.1 c.2 ∧ ent Q c.1 c.2 = u ∧ ∀ m j, IsCell Q m j → ent Q m j = u → j ≤ c.2

/-- One step of the dual RSK algorithm establishes `ForwardInv`, if `u` is at least every entry
of `Q` and every entry `u` of `Q` is left of the new cell. -/
theorem forwardInv_step (P0 Q0 : List (List ℕ)) (hP0 : IsDualRows P0) (hQ0 : IsSemistandardRows Q0)
    (hl : P0.map length = Q0.map length) (u v : ℕ)
    (hmax : ∀ m j, IsCell Q0 m j → ent Q0 m j ≤ u)
    (hright : ∀ m j, IsCell Q0 m j → ent Q0 m j = u → j < (newCellBy rskStarLt P0 v).2) :
    ForwardInv (rowInsertBy rskStarLt P0 v) (appendAtRow Q0 (newCellBy rskStarLt P0 v).1 u) u
      (newCellBy rskStarLt P0 v) := by
  set c := newCellBy rskStarLt P0 v with hcdef
  have hlenPQ : P0.length = Q0.length := by
    simpa using congrArg List.length hl
  have hrowlen : ∀ m, (P0.getD m []).length = (Q0.getD m []).length := fun m => by
    rw [length_getD_eq_getD_map, hl, ← length_getD_eq_getD_map]
  have hi : c.1 ≤ Q0.length := hlenPQ ▸ newCellBy_fst_le_length _ P0 v
  have hc2 : c.2 = (Q0.getD c.1 []).length := by
    rw [hcdef, newCellBy_snd, hrowlen]
  have hP := isDualRows_rowInsertBy' P0 hP0 v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isSemistandardRows_appendAtRow Q0 hQ0 _ u hi hmax (fun n hn => ?_)
    have h1 := hP.length_getD_succ_le n
    rw [length_getD_rowInsertBy, length_getD_rowInsertBy, ← hcdef, ← hn, if_pos rfl,
      if_neg (by omega), hrowlen, hrowlen] at h1
    refine ⟨by unfold IsCell; omega, lt_of_le_of_ne (hmax _ _ (by unfold IsCell; omega))
      (fun he => ?_)⟩
    have := hright n _ (by unfold IsCell; omega) he
    omega
  · rw [map_length_rowInsertBy _ P0 v u]
    exact map_length_appendAtRow_congr _ _ hl _ _ _
  · intro m j hmj
    rw [isCell_appendAtRow Q0 _ u hi] at hmj
    rw [ent_appendAtRow Q0 _ u hi]
    split_ifs
    · exact le_rfl
    · rcases hmj with h | h
      · exact hmax m j h
      · contradiction
  · rw [isCell_appendAtRow Q0 _ u hi]
    exact Or.inr ⟨rfl, hc2⟩
  · rw [ent_appendAtRow Q0 _ u hi, if_pos ⟨rfl, hc2⟩]
  · intro m j hmj he
    rw [isCell_appendAtRow Q0 _ u hi] at hmj
    rw [ent_appendAtRow Q0 _ u hi] at he
    split_ifs at he with h
    · omega
    · rcases hmj with h' | h'
      · exact le_of_lt (hright m j h' he)
      · exact absurd h' h

/-- Strictly increasing two-line arrays, in the lexicographic order. -/
def LexStrict (w : List (ℕ × ℕ)) : Prop := w.Pairwise fun p q => toLex p < toLex q

/-- **Step 3**: on a strictly increasing two-line array ending with `(u, v)`, the dual RSK
algorithm satisfies `ForwardInv`, the last entry `u` sitting in the last new cell. -/
theorem forwardInv_snoc (w : List (ℕ × ℕ)) (u v : ℕ) (hw : LexStrict (w ++ [(u, v)])) :
    ForwardInv (rskListBy rskStarLt (w ++ [(u, v)])).1 (rskListBy rskStarLt (w ++ [(u, v)])).2
      u (newCellBy rskStarLt (rskListBy rskStarLt w).1 v) := by
  induction w using List.reverseRecOn generalizing u v with
  | nil =>
    rw [rskListBy_append_singleton]
    refine forwardInv_step [] [] isDualRows_nil ⟨by simp, by simp [IsCell], by simp [IsCell]⟩
      rfl u v (fun m j h => by simp [IsCell] at h) (fun m j h => by simp [IsCell] at h)
  | append_singleton w x ih =>
    obtain ⟨u', v'⟩ := x
    have hw' : LexStrict (w ++ [(u', v')]) := by
      unfold LexStrict at hw ⊢
      rw [append_assoc] at hw
      exact hw.sublist (by simp)
    have hlt : toLex (u', v') < toLex (u, v) := by
      unfold LexStrict at hw
      rw [pairwise_append] at hw
      exact hw.2.2 _ (by simp) _ (by simp)
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    obtain ⟨hQ, hl, hmax, -, -, hright⟩ := ih u' v' hw'
    rw [rskListBy_append_singleton (x := (u, v))]
    refine forwardInv_step _ _ (isDualRows_rskListBy _) hQ hl u v
      (fun m j h => le_trans (hmax m j h) (by simp at hlt; omega)) (fun m j h he => ?_)
    have hu : u' = u := by
      have := hmax m j h
      simp at hlt; omega
    have hv : v' < v := by simp at hlt; omega
    subst hu
    have h1 := hright m j h he
    rw [rskListBy_append_singleton]
    have := newCellBy_snd_lt_of_lt _ (isDualRows_rskListBy w) hv
    simp only [rskStepBy] at this ⊢
    omega

/-- On a strictly increasing two-line array, the dual RSK algorithm gives a dual tableau and a
semistandard tableau of the same shape. -/
theorem forward_all (w : List (ℕ × ℕ)) (hw : LexStrict w) :
    IsDualRows (rskListBy rskStarLt w).1 ∧ IsSemistandardRows (rskListBy rskStarLt w).2 ∧
      (rskListBy rskStarLt w).1.map length = (rskListBy rskStarLt w).2.map length := by
  refine ⟨isDualRows_rskListBy w, ?_⟩
  rcases List.eq_nil_or_concat w with h | ⟨w', ⟨u, v⟩, h⟩
  · subst h
    exact ⟨⟨by simp [rskListBy], by simp [rskListBy, IsCell], by simp [rskListBy, IsCell]⟩, rfl⟩
  · rw [concat_eq_append] at h
    subst h
    obtain ⟨h1, h2, -⟩ := forwardInv_snoc w' u v hw
    exact ⟨h1, h2⟩

end Forward

/-! ### Injectivity and surjectivity (Step 4) -/

section Inverse

/-- Two cells holding the largest entry `u` of a semistandard `Q`, each rightmost among the cells
holding `u`, are equal. -/
theorem eq_of_forwardInv {P P' Q : List (List ℕ)} {u u' : ℕ} {c c' : ℕ × ℕ}
    (h : ForwardInv P Q u c) (h' : ForwardInv P' Q u' c') : u = u' ∧ c = c' := by
  obtain ⟨hQ, -, hmax, hc, he, hr⟩ := h
  obtain ⟨-, -, hmax', hc', he', hr'⟩ := h'
  have huu : u = u' := le_antisymm (he ▸ hmax' _ _ hc) (he' ▸ hmax _ _ hc')
  subst huu
  have h2 : c.2 = c'.2 := le_antisymm (hr' _ _ hc he) (hr _ _ hc' he')
  refine ⟨rfl, Prod.ext ?_ h2⟩
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := c'
  simp only at h2 hc hc' he he' ⊢
  subst h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := (hQ.2.2 _ _ _ hlt hc').2
    omega
  · have := (hQ.2.2 _ _ _ hlt hc).2
    omega

/-- A nonempty two-line array gives a nonempty insertion tableau. -/
theorem rskListBy_ne_nil_of_ne_nil (w : List (ℕ × ℕ)) (hw : w ≠ []) :
    (rskListBy rskStarLt w).1 ≠ [] := by
  obtain ⟨w', x, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
  rw [concat_eq_append, rskListBy_append_singleton]
  exact rowInsertBy_ne_nil _ _ _

/-- A prefix of a strictly increasing two-line array is strictly increasing. -/
theorem LexStrict.of_append {w w' : List (ℕ × ℕ)} (h : LexStrict (w ++ w')) : LexStrict w :=
  List.Pairwise.sublist (List.sublist_append_left _ _) h

/-- The dual RSK algorithm is injective on strictly increasing two-line arrays. -/
theorem eq_of_rskListBy_eq (w₁ w₂ : List (ℕ × ℕ)) (h₁ : LexStrict w₁) (h₂ : LexStrict w₂)
    (h : rskListBy rskStarLt w₁ = rskListBy rskStarLt w₂) : w₁ = w₂ := by
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil =>
    by_contra hne
    exact rskListBy_ne_nil_of_ne_nil w₂ (Ne.symm hne) (by rw [← h]; rfl)
  | append_singleton w₁ x ih =>
    rcases List.eq_nil_or_concat w₂ with h2 | ⟨w₂, y, h2⟩
    · subst h2
      exact absurd (by rw [h]; rfl) (rskListBy_ne_nil_of_ne_nil (w₁ ++ [x]) (by simp))
    rw [concat_eq_append] at h2
    subst h2
    obtain ⟨u₁, v₁⟩ := x
    obtain ⟨u₂, v₂⟩ := y
    have i1 := forwardInv_snoc w₁ u₁ v₁ h₁
    have i2 := forwardInv_snoc w₂ u₂ v₂ h₂
    rw [h] at i1
    obtain ⟨hu, hc⟩ := eq_of_forwardInv i1 i2
    subst hu
    obtain ⟨-, hQ1, hl1⟩ := forward_all w₁ h₁.of_append
    obtain ⟨-, hQ2, hl2⟩ := forward_all w₂ h₂.of_append
    rw [rskListBy_append_singleton, rskListBy_append_singleton] at h
    simp only [rskStepBy, Prod.mk.injEq] at h
    obtain ⟨hP, hQ⟩ := h
    -- the earlier recording tableaux agree
    have hQ' : (rskListBy rskStarLt w₁).2 = (rskListBy rskStarLt w₂).2 := by
      have e1 := dropLastAtRow_appendAtRow _ hQ1.1
        (newCellBy rskStarLt (rskListBy rskStarLt w₁).1 v₁).1 u₁
        (by
          have := congrArg List.length hl1
          simp only [length_map] at this
          exact this ▸ newCellBy_fst_le_length _ _ _)
      have e2 := dropLastAtRow_appendAtRow _ hQ2.1
        (newCellBy rskStarLt (rskListBy rskStarLt w₂).1 v₂).1 u₁
        (by
          have := congrArg List.length hl2
          simp only [length_map] at this
          exact this ▸ newCellBy_fst_le_length _ _ _)
      rw [← e1, ← e2, hQ, hc]
    -- the earlier insertion tableaux and the inserted entries agree
    have hPv : ((rskListBy rskStarLt w₁).1, v₁) = ((rskListBy rskStarLt w₂).1, v₂) := by
      rw [← reverseDualRowInsert_rowInsertBy _ (isDualRows_rskListBy w₁) v₁,
        ← reverseDualRowInsert_rowInsertBy _ (isDualRows_rskListBy w₂) v₂, hP, hc]
    simp only [Prod.mk.injEq] at hPv
    rw [ih w₂ h₁.of_append h₂.of_append (Prod.ext hPv.1 hQ'), hPv.2]

/-- A cell lies in an existing row. -/
theorem lt_length_of_isCell {Q : List (List ℕ)} {m j : ℕ} (h : IsCell Q m j) : m < Q.length := by
  by_contra hc
  unfold IsCell at h
  rw [getD_eq_default _ _ (by omega)] at h
  simp at h

/-- A nonempty semistandard tableau has a largest entry, and a rightmost cell holding it. -/
theorem exists_max_cell (Q : List (List ℕ)) (hQ : IsSemistandardRows Q) (hne : Q ≠ []) :
    ∃ i j, IsCell Q i j ∧ (∀ m j', IsCell Q m j' → ent Q m j' ≤ ent Q i j) ∧
      ∀ m j', IsCell Q m j' → ent Q m j' = ent Q i j → j' ≤ j := by
  classical
  let S : Finset (ℕ × ℕ) := ((Finset.range Q.length) ×ˢ
    (Finset.range ((Q.map length).sum + 1))).filter (fun c => IsCell Q c.1 c.2)
  have memS : ∀ m j, IsCell Q m j → (m, j) ∈ S := by
    intro m j h
    have hm := lt_length_of_isCell h
    have hle : (Q.getD m []).length ≤ (Q.map length).sum := by
      rw [getD_eq_getElem _ _ hm]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hm))
    unfold IsCell at h
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hm, by omega⟩, h⟩
  have cellS : ∀ c ∈ S, IsCell Q c.1 c.2 := fun c hc => (Finset.mem_filter.mp hc).2
  obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h00 : IsCell (r :: rs) 0 0 := by
    unfold IsCell
    simp only [getD_cons_zero]
    exact List.length_pos_of_ne_nil (hQ.1 r (by simp))
  obtain ⟨c0, hc0S, hc0⟩ := S.exists_max_image (fun c => ent (r :: rs) c.1 c.2) ⟨_, memS _ _ h00⟩
  let T := S.filter (fun c => ent (r :: rs) c.1 c.2 = ent (r :: rs) c0.1 c0.2)
  obtain ⟨c, hcT, hc⟩ := T.exists_max_image (fun c => c.2)
    ⟨c0, Finset.mem_filter.mpr ⟨hc0S, rfl⟩⟩
  have hcS := (Finset.mem_filter.mp hcT).1
  have hce := (Finset.mem_filter.mp hcT).2
  refine ⟨c.1, c.2, cellS c hcS, fun m j' h => ?_, fun m j' h he => ?_⟩
  · rw [hce]
    exact hc0 _ (memS _ _ h)
  · exact hc (m, j') (Finset.mem_filter.mpr ⟨memS _ _ h, he.trans hce⟩)

/-- The last entry of a nonempty row. -/
theorem getLastD_eq_getD (l : List ℕ) (hl : l ≠ []) : l.getLastD 0 = l.getD (l.length - 1) 0 := by
  obtain ⟨l', x, h⟩ := (List.eq_nil_or_concat l).resolve_left hl
  rw [concat_eq_append] at h
  subst h
  simp

/-- The dual RSK algorithm is onto: every pair `(P, Q)` of a dual tableau and a semistandard
tableau of the same shape comes from a strictly increasing two-line array. -/
theorem exists_rskListBy_eq (n : ℕ) :
    ∀ P Q : List (List ℕ), IsDualRows P → IsSemistandardRows Q → P.map length = Q.map length →
      (Q.map length).sum = n → ∃ w, LexStrict w ∧ rskListBy rskStarLt w = (P, Q) := by
  induction n with
  | zero =>
    intro P Q _ hQ hl hn
    have hQe : Q = [] := by
      cases Q with
      | nil => rfl
      | cons r rs =>
        exfalso
        have := List.length_pos_of_ne_nil (hQ.1 r (by simp))
        simp only [map_cons, sum_cons] at hn; omega
    subst hQe
    have hPe : P = [] := by simpa using hl
    subst hPe
    exact ⟨[], by simp [LexStrict], rfl⟩
  | succ n ih =>
    intro P Q hP hQ hl hn
    have hne : Q ≠ [] := by rintro rfl; simp at hn
    obtain ⟨i, j, hij, hmax, hright⟩ := exists_max_cell Q hQ hne
    set u := ent Q i j with hu
    have hi : i < Q.length := lt_length_of_isCell hij
    have hrow : (Q.getD i []).length = j + 1 := by
      unfold IsCell at hij
      by_contra hc
      have hc' : IsCell Q i (j + 1) := by unfold IsCell; omega
      have h1 := hQ.2.1 i j (j + 1) (by omega) hc'
      have := hright i (j + 1) hc' (le_antisymm (hmax _ _ hc') h1)
      omega
    have hcorner : (Q.getD (i + 1) []).length < (Q.getD i []).length := by
      by_contra hc
      have hc' : IsCell Q (i + 1) j := by unfold IsCell; omega
      have := (hQ.2.2 i (i + 1) j (by omega) hc').2
      have := hmax _ _ hc'
      omega
    have hlast : (Q.getD i []).length = 1 → i + 1 = Q.length := by
      intro h1
      by_contra hne'
      have hlt : i + 1 < Q.length := by omega
      have := hQ.1 _ (List.getElem_mem hlt)
      rw [getD_eq_getElem _ _ hlt] at hcorner
      exact this (List.eq_nil_of_length_eq_zero (by omega))
    have hrowne : Q.getD i [] ≠ [] := by
      intro h; rw [h] at hrow; simp at hrow
    have hgl : (Q.getD i []).getLastD 0 = u := by
      rw [getLastD_eq_getD _ hrowne, hrow]; rfl
    set Q' := dropLastAtRow Q i with hQ'def
    have hQ' : IsSemistandardRows Q' := isSemistandardRows_dropLastAtRow Q hQ i hi hcorner
    have hQQ : appendAtRow Q' i u = Q := by
      rw [← hgl]; exact appendAtRow_dropLastAtRow Q hQ.1 i hi hlast
    have hi' : i ≤ Q'.length := le_length_dropLastAtRow Q i hi
    -- the corner of `P`
    have hlenPQ : P.length = Q.length := by simpa using congrArg List.length hl
    have hrowlen : ∀ m, (P.getD m []).length = (Q.getD m []).length := fun m => by
      rw [length_getD_eq_getD_map, hl, ← length_getD_eq_getD_map]
    obtain ⟨hP', hins, hnew⟩ := rowInsertBy_reverseDualRowInsert P hP i (by omega)
      (by rw [hrowlen, hrowlen]; exact hcorner)
    set P' := (reverseDualRowInsert P i).1 with hP'def
    set v := (reverseDualRowInsert P i).2 with hvdef
    have hl' : P'.map length = Q'.map length := by
      refine map_length_eq_of_appendAtRow P' Q' (fun r hr => (hP'.1 r hr).1) hQ'.1 i 0 u ?_
      have := map_length_rowInsertBy rskStarLt P' v 0
      rw [hins, hnew] at this
      rw [← this, hQQ, hl]
    have hn' : (Q'.map length).sum = n := by
      have := sum_map_length_appendAtRow Q' i u
      rw [hQQ, hn] at this; omega
    obtain ⟨w', hw', hrw'⟩ := ih P' Q' hP' hQ' hl' hn'
    refine ⟨w' ++ [(u, v)], ?_, ?_⟩
    · -- the new column is larger than the last column of `w'`
      have hlastlt : ∀ w'' : List (ℕ × ℕ), ∀ x : ℕ × ℕ, w' = w'' ++ [x] →
          toLex x < toLex (u, v) := by
        intro w'' ⟨u', v'⟩ hw''
        subst hw''
        have hinv := forwardInv_snoc w'' u' v' hw'
        rw [hrw'] at hinv
        simp only at hinv
        obtain ⟨-, -, -, hc', he', -⟩ := hinv
        set c' := newCellBy rskStarLt (rskListBy rskStarLt w'').1 v' with hc'def
        have hQcell : IsCell Q c'.1 c'.2 := by
          rw [← hQQ, isCell_appendAtRow Q' i u hi']; exact Or.inl hc'
        have hQent : ent Q c'.1 c'.2 = u' := by
          rw [← hQQ, ent_appendAtRow Q' i u hi', if_neg]
          · exact he'
          · rintro ⟨h1, h2⟩
            unfold IsCell at hc'
            rw [h1] at hc'; omega
        have hu' : u' ≤ u := hQent ▸ hmax _ _ hQcell
        rw [Prod.Lex.toLex_lt_toLex]
        rcases Nat.lt_or_ge u' u with h | h
        · exact Or.inl h
        refine Or.inr ⟨le_antisymm hu' h, ?_⟩
        by_contra hvv
        have hP'eq : rowInsertBy rskStarLt (rskListBy rskStarLt w'').1 v' = P' := by
          have := congrArg Prod.fst hrw'
          rw [rskListBy_append_singleton] at this
          exact this
        have h2b := newCellBy_snd_le_of_le _ (isDualRows_rskListBy w'') (not_lt.mp hvv)
        rw [hP'eq, hnew] at h2b
        simp only at h2b
        rw [← hc'def, hrowlen, hrow] at h2b
        have hj : c'.2 ≤ j := hright _ _ hQcell (by rw [hQent]; omega)
        have hQ'row : (Q'.getD i []).length = j := by
          have : ((appendAtRow Q' i u).getD i []).length = (Q.getD i []).length := by
            rw [hQQ]
          rw [getD_appendAtRow Q' i u hi', if_pos rfl, length_append, length_singleton] at this
          omega
        have hc1 : c'.1 ≠ i := by
          intro h1
          unfold IsCell at hc'
          rw [h1, hQ'row] at hc'; omega
        have hcol : c'.2 = j := by omega
        rcases Nat.lt_or_gt_of_ne hc1 with hlt | hlt
        · have := (hQ.2.2 _ _ _ hlt hij).2
          rw [← hu, ← hcol, hQent] at this; omega
        · have := (hQ.2.2 _ _ _ hlt hQcell).2
          rw [hQent, hcol, ← hu] at this
          omega
      unfold LexStrict
      rw [pairwise_append]
      refine ⟨hw', by simp, fun y hy z hz => ?_⟩
      simp only [mem_singleton] at hz
      subst hz
      obtain ⟨w'', x, hx⟩ := (List.eq_nil_or_concat w').resolve_left (List.ne_nil_of_mem hy)
      rw [concat_eq_append] at hx
      have hxlt := hlastlt w'' x hx
      rw [hx, mem_append, mem_singleton] at hy
      rcases hy with hy | rfl
      · have hw'' := hw'
        unfold LexStrict at hw''
        rw [hx, pairwise_append] at hw''
        exact lt_trans (hw''.2.2 y hy x (by simp)) hxlt
      · exact hxlt
    · rw [rskListBy_append_singleton, hrw']
      simp only [rskStepBy]
      rw [hins, hnew]
      simp only
      rw [hQQ]

end Inverse

/-! ### Two-line arrays of `(0,1)`-matrices -/

section TwoLineArray

/-- `w_A` contains each `(i, j)` exactly `A (i, j)` times. -/
theorem count_coe_twoLineArray (A : ℕ × ℕ →₀ ℕ) (p : ℕ × ℕ) :
    Multiset.count p (twoLineArray A : Multiset (ℕ × ℕ)) = A p := by
  rw [coe_twoLineArray, Finsupp.count_toMultiset]

/-- `w_A` determines `A`. -/
theorem eq_of_twoLineArray_eq {A B : ℕ × ℕ →₀ ℕ} (h : twoLineArray A = twoLineArray B) :
    A = B := by
  ext p
  rw [← count_coe_twoLineArray, h, count_coe_twoLineArray]

/-- The two-line array of a `(0,1)`-matrix is strictly increasing. -/
theorem lexStrict_twoLineArray (A : ℕ × ℕ →₀ ℕ) (hA : IsZeroOneMatrix A) :
    LexStrict (twoLineArray A) := by
  have hle : (twoLineArray A).Pairwise fun p q => toLex p ≤ toLex q := by
    unfold twoLineArray
    have := Multiset.pairwise_sort (A.toMultiset.map toLex) (· ≤ ·)
    exact List.pairwise_map.mpr this
  have hnd : (twoLineArray A).Nodup :=
    Multiset.coe_nodup.mp (Multiset.nodup_iff_count_le_one.mpr fun p =>
      (count_coe_twoLineArray A p).symm ▸ hA p)
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 fun he => h.2 (toLex.injective he)

/-- Every strictly increasing two-line array is that of a `(0,1)`-matrix. -/
theorem exists_twoLineArray_eq (w : List (ℕ × ℕ)) (hw : LexStrict w) :
    ∃ A, IsZeroOneMatrix A ∧ twoLineArray A = w := by
  classical
  refine ⟨Multiset.toFinsupp (w : Multiset (ℕ × ℕ)), fun p => ?_, ?_⟩
  · rw [Multiset.toFinsupp_apply]
    exact Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr
      (hw.imp fun h => ne_of_lt h ∘ congrArg toLex)) p
  · unfold twoLineArray
    rw [Multiset.toFinsupp_toMultiset]
    have hs : ((w : Multiset (ℕ × ℕ)).map toLex).sort (· ≤ ·) = w.map toLex := by
      refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
        (Multiset.pairwise_sort _ _) (List.pairwise_map.mpr (hw.imp le_of_lt)) ?_
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.map_coe]
    rw [hs, map_map]
    exact List.map_id' _ ▸ rfl

end TwoLineArray

/-! ### Back to Mathlib's tableaux -/

section Tableaux

/-- The rows of a dual tableau strictly increase. -/
theorem IsDualRows.ent_lt {P : List (List ℕ)} (hP : IsDualRows P) {i j1 j2 : ℕ} (hj : j1 < j2)
    (hc : IsCell P i j2) : ent P i j1 < ent P i j2 := by
  have hi := lt_length_of_isCell hc
  have hr := (hP.1 _ (List.getElem_mem hi)).2
  unfold IsCell at hc
  unfold ent
  rw [getD_eq_getElem _ _ hi] at hc ⊢
  rw [getD_of_lt _ _ (by omega), getD_of_lt _ _ hc]
  exact pairwise_iff_getElem.mp hr _ _ _ _ hj

/-- The columns of a dual tableau weakly increase, and every cell has the cells above it. -/
theorem IsDualRows.ent_le {P : List (List ℕ)} (hP : IsDualRows P) {i1 i2 j : ℕ}
    (hi : i1 < i2) (hc : IsCell P i2 j) : IsCell P i1 j ∧ ent P i1 j ≤ ent P i2 j := by
  induction P generalizing i1 i2 with
  | nil => exact absurd (lt_length_of_isCell hc) (by simp)
  | cons r rs ih =>
    rw [isDualRows_cons_iff] at hP
    obtain ⟨_, hrs, hP⟩ := hP
    obtain ⟨m, rfl⟩ : ∃ m, i2 = m + 1 := ⟨i2 - 1, by omega⟩
    have hc' : IsCell rs m j := hc
    -- reduce to the second row
    have h1 : IsCell rs 0 j ∧ ent rs 0 j ≤ ent rs m j := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; exact ⟨hc', le_rfl⟩
      · exact ih hP h hc'
    have hb : IsCell (r :: rs) 0 j ∧ ent (r :: rs) 0 j ≤ ent (r :: rs) 1 j := by
      unfold IsCell ent at h1 ⊢
      simp only [getD_cons_zero, getD_cons_succ, getD_zero_eq_headD] at h1 ⊢
      exact ⟨lt_of_lt_of_le h1.1 hrs.1, hrs.2 j h1.1⟩
    rcases i1 with _ | i1
    · exact ⟨hb.1, le_trans hb.2 h1.2⟩
    · exact ih hP (by omega) hc'

/-- A tableau with strictly increasing rows and weakly increasing columns is dual. -/
theorem isDualRows_of_ent (P : List (List ℕ)) (h0 : ∀ r ∈ P, r ≠ [])
    (hrow : ∀ i j1 j2, j1 < j2 → IsCell P i j2 → ent P i j1 < ent P i j2)
    (hcol : ∀ i j, IsCell P (i + 1) j → IsCell P i j ∧ ent P i j ≤ ent P (i + 1) j) :
    IsDualRows P := by
  induction P with
  | nil => exact isDualRows_nil
  | cons r rs ih =>
    rw [isDualRows_cons_iff]
    refine ⟨⟨h0 r (by simp), ?_⟩, ?_, ih (fun x hx => h0 x (by simp [hx]))
      (fun i j1 j2 hj hc => hrow (i + 1) j1 j2 hj hc) (fun i j hc => hcol (i + 1) j hc)⟩
    · refine pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
      have := hrow 0 a b hab (by unfold IsCell; rw [getD_cons_zero]; exact hb)
      unfold ent at this
      rw [getD_cons_zero, getD_of_lt r a ha, getD_of_lt r b hb] at this
      exact this
    · have key : ∀ j, j < (rs.headD []).length →
          j < r.length ∧ r.getD j 0 ≤ (rs.headD []).getD j 0 := by
        intro j hj
        have := hcol 0 j (by unfold IsCell; rw [getD_cons_succ, getD_zero_eq_headD]; exact hj)
        unfold IsCell ent at this
        rw [getD_cons_succ, getD_cons_zero, getD_zero_eq_headD] at this
        exact this
      refine ⟨?_, fun j hj => (key j hj).2⟩
      rcases Nat.eq_zero_or_pos (rs.headD []).length with h | h
      · omega
      · have := (key _ (Nat.sub_lt h one_pos)).1; omega

/-- The rows of `ν.rowLens.mapIdx (fun i l => (range l).map (f i))`. -/
theorem getD_mapIdx_rowLens (ν : YoungDiagram) (f : ℕ → ℕ → ℕ) (i : ℕ) :
    (ν.rowLens.mapIdx fun i l => (List.range l).map (f i)).getD i [] =
      (List.range (ν.rowLen i)).map (f i) := by
  by_cases hi : i < ν.rowLens.length
  · rw [getD_eq_getElem _ _ (by simpa using hi), getElem_mapIdx, YoungDiagram.get_rowLens]
  · rw [getD_eq_default _ _ (by rw [length_mapIdx]; omega)]
    have : ν.rowLen i = 0 := by
      by_contra h
      have hmem : (i, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      rw [YoungDiagram.length_rowLens] at hi
      exact hi (YoungDiagram.mem_iff_lt_colLen.mp (ν.up_left_mem le_rfl (Nat.zero_le _) hmem))
    simp [this]

/-- The cells of a tableau read row by row from a shape `ν` are those of `ν`. -/
theorem isCell_mapIdx_rowLens (ν : YoungDiagram) (f : ℕ → ℕ → ℕ) (i j : ℕ) :
    IsCell (ν.rowLens.mapIdx fun i l => (List.range l).map (f i)) i j ↔ (i, j) ∈ ν := by
  unfold IsCell
  rw [getD_mapIdx_rowLens, YoungDiagram.mem_iff_lt_rowLen]
  simp

/-- The entries of a tableau read row by row from a shape `ν`. -/
theorem ent_mapIdx_rowLens (ν : YoungDiagram) (f : ℕ → ℕ → ℕ) (i j : ℕ) :
    ent (ν.rowLens.mapIdx fun i l => (List.range l).map (f i)) i j =
      if (i, j) ∈ ν then f i j else 0 := by
  unfold ent
  rw [getD_mapIdx_rowLens]
  by_cases h : (i, j) ∈ ν
  · rw [if_pos h]
    rw [YoungDiagram.mem_iff_lt_rowLen] at h
    rw [getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [if_neg h]
    rw [YoungDiagram.mem_iff_lt_rowLen] at h
    rw [getD_eq_default _ _ (by simp; omega)]

/-- A tableau read row by row from a shape has nonempty rows. -/
theorem ne_nil_of_mem_mapIdx_rowLens (ν : YoungDiagram) (f : ℕ → ℕ → ℕ) :
    ∀ r ∈ (ν.rowLens.mapIdx fun i l => (List.range l).map (f i)), r ≠ [] := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  rw [getElem_mapIdx]
  have := ν.pos_of_mem_rowLens _ (List.getElem_mem (by simpa using hi))
  simp only [ne_eq, map_eq_nil_iff, range_eq_nil]
  omega

/-- A tableau read row by row from a shape `ν` has the row lengths of `ν`. -/
theorem map_length_mapIdx_rowLens (ν : YoungDiagram) (f : ℕ → ℕ → ℕ) :
    (ν.rowLens.mapIdx fun i l => (List.range l).map (f i)).map length = ν.rowLens := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- The rows of a Mathlib SSYT form a semistandard tableau. -/
theorem isSemistandardRows_ssytRows {μ : YoungDiagram} (Q : SemistandardYoungTableau μ) :
    IsSemistandardRows (ssytRows Q) := by
  unfold ssytRows
  refine ⟨ne_nil_of_mem_mapIdx_rowLens μ _, fun i j1 j2 hj hc => ?_, fun i1 i2 j hi hc => ?_⟩
  · rw [isCell_mapIdx_rowLens] at hc
    rw [ent_mapIdx_rowLens, ent_mapIdx_rowLens, if_pos hc,
      if_pos (μ.up_left_mem le_rfl hj.le hc)]
    exact Q.row_weak hj hc
  · rw [isCell_mapIdx_rowLens] at hc
    rw [isCell_mapIdx_rowLens, ent_mapIdx_rowLens, ent_mapIdx_rowLens, if_pos hc,
      if_pos (μ.up_left_mem hi.le le_rfl hc)]
    exact ⟨μ.up_left_mem hi.le le_rfl hc, Q.col_strict hi hc⟩

/-- `ssytCols T` for `T` of shape `μᵗ`, read along the rows of `μ`. -/
theorem ssytCols_eq {μ : YoungDiagram} (T : SemistandardYoungTableau μ.transpose) :
    ssytCols T = μ.rowLens.mapIdx fun j l => (List.range l).map fun i => T i j := by
  unfold ssytCols
  rw [YoungDiagram.transpose_transpose]

/-- The columns of a Mathlib SSYT, read as rows, form a dual tableau. -/
theorem isDualRows_ssytCols {μ : YoungDiagram} (T : SemistandardYoungTableau μ.transpose) :
    IsDualRows (ssytCols T) := by
  rw [ssytCols_eq]
  have hmem : ∀ i j, (i, j) ∈ μ ↔ (j, i) ∈ μ.transpose := fun i j => by
    rw [YoungDiagram.mem_transpose]; rfl
  refine isDualRows_of_ent _ (ne_nil_of_mem_mapIdx_rowLens μ _) (fun i j1 j2 hj hc => ?_)
    (fun i j hc => ?_)
  · rw [isCell_mapIdx_rowLens] at hc
    rw [ent_mapIdx_rowLens, ent_mapIdx_rowLens, if_pos hc,
      if_pos (μ.up_left_mem le_rfl hj.le hc)]
    exact T.col_strict hj ((hmem _ _).mp hc)
  · rw [isCell_mapIdx_rowLens] at hc
    rw [isCell_mapIdx_rowLens, ent_mapIdx_rowLens, ent_mapIdx_rowLens, if_pos hc,
      if_pos (μ.up_left_mem (Nat.le_succ i) le_rfl hc)]
    exact ⟨μ.up_left_mem (Nat.le_succ i) le_rfl hc, T.row_weak (Nat.lt_succ_self i)
      ((hmem _ _).mp hc)⟩

/-- A list of lists is recovered from its entries and row lengths. -/
theorem mapIdx_map_length_ent (X : List (List ℕ)) :
    (X.map length).mapIdx (fun i l => (List.range l).map fun j => ent X i j) = X := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [getElem_mapIdx]
  refine List.ext_getElem (by simp) fun j h3 h4 => ?_
  simp only [getElem_map, getElem_range, ent, getD_eq_getElem _ _ h2]
  exact getD_eq_getElem _ _ h4

/-- The row lengths of a semistandard tableau are weakly decreasing. -/
theorem IsSemistandardRows.sortedGE_map_length {Q : List (List ℕ)} (hQ : IsSemistandardRows Q) :
    (Q.map length).SortedGE := by
  rw [List.sortedGE_iff_pairwise, pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [length_map] at ha hb
  simp only [getElem_map, ge_iff_le]
  have hb0 := List.length_pos_of_ne_nil (hQ.1 _ (List.getElem_mem hb))
  have := (hQ.2.2 a b (Q[b].length - 1) hab (by
    unfold IsCell
    rw [getD_eq_getElem _ _ hb]
    omega)).1
  unfold IsCell at this
  rw [getD_eq_getElem _ _ ha] at this
  omega

/-- The row lengths of a semistandard tableau are positive. -/
theorem IsSemistandardRows.pos_of_mem_map_length {Q : List (List ℕ)} (hQ : IsSemistandardRows Q) :
    ∀ x ∈ Q.map length, 0 < x := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact List.length_pos_of_ne_nil (hQ.1 r hr)

/-- A dual tableau and a semistandard tableau of the same shape, given by their rows, are
`ssytCols T` and `ssytRows Q` for Mathlib tableaux `T` of shape `μᵗ` and `Q` of shape `μ`. -/
theorem exists_ssytCols_ssytRows (P Q : List (List ℕ)) (hP : IsDualRows P)
    (hQ : IsSemistandardRows Q)
    (hl : P.map length = Q.map length) :
    ∃ (μ : YoungDiagram) (T : SemistandardYoungTableau μ.transpose)
      (Q' : SemistandardYoungTableau μ), P = ssytCols T ∧ Q = ssytRows Q' := by
  set μ := YoungDiagram.ofRowLens (Q.map length) hQ.sortedGE_map_length with hμ
  have hrl : μ.rowLens = Q.map length :=
    YoungDiagram.rowLens_ofRowLens_eq_self hQ.pos_of_mem_map_length
  have hmem : ∀ i j, (i, j) ∈ μ ↔ IsCell Q i j := by
    intro i j
    rw [hμ, YoungDiagram.mem_ofRowLens]
    unfold IsCell
    constructor
    · rintro ⟨h, hj⟩
      simp only [length_map] at h
      rw [getD_eq_getElem _ _ h]
      simpa using hj
    · intro hj
      have hi := lt_length_of_isCell hj
      rw [getD_eq_getElem _ _ hi] at hj
      exact ⟨by simpa using hi, by simpa using hj⟩
  have hcellPQ : ∀ i j, IsCell P i j ↔ IsCell Q i j := by
    intro i j
    unfold IsCell
    rw [length_getD_eq_getD_map, hl, ← length_getD_eq_getD_map]
  let Q' : SemistandardYoungTableau μ :=
    ⟨fun i j => ent Q i j, fun hj hc => hQ.2.1 _ _ _ hj ((hmem _ _).mp hc),
      fun hi hc => (hQ.2.2 _ _ _ hi ((hmem _ _).mp hc)).2, fun {i j} hc => by
        rw [hmem] at hc
        unfold IsCell at hc
        unfold ent
        exact getD_eq_default _ _ (by omega)⟩
  have hmemT : ∀ i j, (i, j) ∈ μ.transpose ↔ IsCell P j i := by
    intro i j
    rw [YoungDiagram.mem_transpose, hcellPQ]
    exact hmem j i
  let T : SemistandardYoungTableau μ.transpose :=
    ⟨fun i j => ent P j i, fun hj hc => (hP.ent_le hj ((hmemT _ _).mp hc)).2,
      fun hi hc => hP.ent_lt hi ((hmemT _ _).mp hc), fun {i j} hc => by
        rw [hmemT] at hc
        unfold IsCell at hc
        unfold ent
        exact getD_eq_default _ _ (by omega)⟩
  refine ⟨μ, T, Q', ?_, ?_⟩
  · rw [ssytCols_eq, hrl, ← hl]
    exact (mapIdx_map_length_ent P).symm
  · unfold ssytRows
    rw [hrl]
    exact (mapIdx_map_length_ent Q).symm

end Tableaux

end EnumerativeCombinatorics
