/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.GreeneTheorem
public import EnumerativeCombinatorics.YoungTableau.RowColumnInsertion

/-!
# The two-row exchange of Knuth equivalence

For words `U, X` of length `r`, `V, Y` of length `s` and a letter `k`, all letters distinct, with
`X`, `Y` and `U k V` strictly increasing, `X` below `U` and `Y` below `V` letter by letter, every
letter of `X` below `k` and every letter of `Y` above `k`, the words `U k V X Y` and `U V X k Y`
are Knuth equivalent (Stanley, *Enumerative Combinatorics* Vol. 2, Appendix A1.2, p. 421).

Both words have the same insertion tableau, the two-row tableau with rows `X k Y` and `U V`; since
a word with distinct letters is Knuth equivalent to the reading word of its insertion tableau,
the two words are Knuth equivalent.

## Main results

* `foldl_rowInsert_two_rows`: inserting an increasing word `X` into a tableau with first
  row `A W` and second row `B`, when `X` lies above `A` and below `W` letter by letter, replaces
  the first `|X|` letters of `W` by `X` and appends them to the second row.
* `knuthEquiv_two_row_exchange`: the two-row exchange.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

/-- The row list of a tableau with at most one row: no row if `B` is empty, else the row `B`. -/
def rowList (B : List ℕ) : List (List ℕ) := if B = [] then [] else [B]

/-- Bumping `x` into the row `A w W` with `A < x < w` bumps out `w`. -/
theorem rowBump_append_cons {A W : List ℕ} {x w : ℕ} (hA : ∀ a ∈ A, a < x) (hxw : x < w) :
    rowBump (A ++ w :: W) x = (A ++ x :: W, some w) := by
  induction A with
  | nil => simp [rowBump, rowBumpBy, rskLt, hxw]
  | cons a A ih =>
    have hax : ¬ x < a := not_lt.2 (hA a (by simp)).le
    have := ih fun b hb => hA b (by simp [hb])
    simp only [rowBump, rowBumpBy, rskLt, decide_eq_true_eq, hax, if_false,
      List.cons_append] at this ⊢
    simp [this]

/-- If every letter of `L` and the letter `x` lie below every letter of `Y`, so does every letter
of `L ++ [x]`. -/
theorem forall_mem_append_singleton_lt {L Y : List ℕ} {x : ℕ}
    (hL : ∀ a ∈ L, ∀ y ∈ Y, a < y) (hx : ∀ y ∈ Y, x < y) :
    ∀ a ∈ L ++ [x], ∀ y ∈ Y, a < y := by
  intro a ha y hy
  rcases List.mem_append.1 ha with ha | ha
  · exact hL a ha y hy
  · rw [List.mem_singleton.1 ha]
    exact hx y hy

/-- If `X` lies below `U` letter by letter, it lies below `U ++ W` letter by letter. -/
theorem getElem_lt_getElem_append_of_forall₂ {X U W : List ℕ}
    (h : List.Forall₂ (· < ·) X U) (i : ℕ) (h₁ : i < X.length) (h₂ : i < (U ++ W).length) :
    X[i] < (U ++ W)[i] := by
  have hl := h.length_eq
  have h' := (List.forall₂_iff_get.1 h).2
  simp only [List.get_eq_getElem] at h'
  rw [List.getElem_append_left (by omega)]
  exact h' i h₁ (by omega)

/-- Inserting a letter larger than every letter of a tableau with at most one row appends it to
that row. -/
theorem rowInsert_rowList {B : List ℕ} {w : ℕ} (hB : ∀ b ∈ B, b < w) :
    rowInsert (rowList B) w = rowList (B ++ [w]) := by
  by_cases h : B = []
  · subst h
    rfl
  · have hb := rowBump_of_forall_lt hB
    simp only [rowBump] at hb
    simp [rowList, h, rowInsert, rowInsertBy, hb]

/-- Inserting an increasing word `X` into the tableau with rows `A W` and `B`, where `A < X`,
`B < W`, `W` increases and `X` lies below `W` letter by letter: the first `|X|` letters of `W`
are replaced by `X` and move to the end of `B` (and the letters of `X` past `|W|` are appended
to the first row). -/
theorem foldl_rowInsert_two_rows {X A W B : List ℕ} (hX : X.Pairwise (· < ·))
    (hW : W.Pairwise (· < ·)) (hAX : ∀ a ∈ A, ∀ x ∈ X, a < x) (hBW : ∀ b ∈ B, ∀ w ∈ W, b < w)
    (hXW : ∀ (i : ℕ) (h₁ : i < X.length) (h₂ : i < W.length), X[i] < W[i]) :
    X.foldl rowInsert ((A ++ W) :: rowList B) =
      (A ++ X ++ W.drop X.length) :: rowList (B ++ W.take X.length) := by
  induction X generalizing A W B with
  | nil => simp
  | cons x X ih =>
    rw [List.pairwise_cons] at hX
    have hAx : ∀ a ∈ A, a < x := fun a ha => hAX a ha x (by simp)
    have hAX' := forall_mem_append_singleton_lt (fun a ha y hy => hAX a ha y (by simp [hy])) hX.1
    cases W with
    | nil =>
      have h₁ : rowInsert ((A ++ []) :: rowList B) x = ((A ++ [x]) ++ []) :: rowList B := by
        rw [rowInsert_cons, List.append_nil, rowBump_of_forall_lt hAx]
        simp
      rw [List.foldl_cons, h₁, ih hX.2 List.Pairwise.nil hAX' (by simp) (by simp)]
      simp
    | cons w W =>
      rw [List.pairwise_cons] at hW
      have hxw : x < w := hXW 0 (by simp) (by simp)
      have hBw : ∀ b ∈ B, b < w := fun b hb => hBW b hb w (by simp)
      have h₁ : rowInsert ((A ++ w :: W) :: rowList B) x =
          ((A ++ [x]) ++ W) :: rowList (B ++ [w]) := by
        rw [rowInsert_cons, rowBump_append_cons hAx hxw]
        simp [rowInsert_rowList hBw]
      have hBW' := forall_mem_append_singleton_lt (fun b hb v hv => hBW b hb v (by simp [hv])) hW.1
      have hXW' : ∀ (i : ℕ) (h₁ : i < X.length) (h₂ : i < W.length), X[i] < W[i] :=
        fun i h₁ h₂ => hXW (i + 1) (by simpa using h₁) (by simpa using h₂)
      rw [List.foldl_cons, h₁, ih hX.2 hW.2 hAX' hBW' hXW']
      simp

/-- The insertion tableau of a nonempty increasing word is its one row. -/
theorem insertWord_of_pairwise {L : List ℕ} (hL : L.Pairwise (· < ·)) (hne : L ≠ []) :
    insertWord L = (L ++ []) :: rowList [] := by
  obtain ⟨l, L, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.pairwise_cons] at hL
  have h := foldl_rowInsert_two_rows (A := [l]) (W := []) (B := []) hL.2 List.Pairwise.nil
    (by simpa using hL.1) (by simp) (by simp)
  simp only [List.append_nil, List.drop_nil, List.take_nil] at h
  simp only [insertWord, List.foldl_cons, List.append_nil]
  exact h

/-- Under the hypotheses of `knuthEquiv_two_row_exchange`, the word `U k V X Y` has the insertion
tableau with rows `X k Y` and `U V`. -/
theorem insertWord_two_row_exchange_left {U V X Y : List ℕ} {k : ℕ}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·)) (hUkV : (U ++ [k] ++ V).Pairwise (· < ·))
    (hXU : List.Forall₂ (· < ·) X U) (hYV : List.Forall₂ (· < ·) Y V)
    (hXk : ∀ x ∈ X, x < k) (hkY : ∀ y ∈ Y, k < y) :
    insertWord (U ++ [k] ++ V ++ X ++ Y) = (X ++ [k] ++ Y) :: rowList (U ++ V) := by
  have hYV' := (List.forall₂_iff_get.1 hYV).2
  simp only [List.get_eq_getElem] at hYV'
  rw [List.append_assoc, List.pairwise_append, List.singleton_append, List.pairwise_cons] at hUkV
  obtain ⟨hU, ⟨hkV, hV⟩, hUkV⟩ := hUkV
  have hUV : ∀ u ∈ U, ∀ v ∈ V, u < v := fun u hu v hv => hUkV u hu v (by simp [hv])
  have hXkY := forall_mem_append_singleton_lt (fun a ha y hy => (hXk a ha).trans (hkY y hy)) hkY
  have hY' : Y.foldl rowInsert ((X ++ [k] ++ V) :: rowList U) =
      (X ++ [k] ++ Y) :: rowList (U ++ V) := by
    rw [foldl_rowInsert_two_rows hY hV hXkY hUV hYV', hYV.length_eq]
    simp
  have hUkV' : (U ++ k :: V).Pairwise (· < ·) :=
    List.pairwise_append.2 ⟨hU, List.pairwise_cons.2 ⟨hkV, hV⟩, hUkV⟩
  have hX' := foldl_rowInsert_two_rows (A := []) (B := []) hX hUkV' (by simp) (by simp)
    (getElem_lt_getElem_append_of_forall₂ hXU)
  rw [hXU.length_eq, List.drop_left, List.take_left] at hX'
  have e : insertWord (U ++ [k] ++ V ++ X ++ Y) =
      Y.foldl rowInsert (X.foldl rowInsert (insertWord (U ++ k :: V))) := by
    simp only [insertWord, List.append_assoc, List.singleton_append, List.foldl_append]
  rw [e, insertWord_of_pairwise hUkV' (by simp), List.append_nil,
    show U ++ k :: V = [] ++ (U ++ k :: V) from rfl, hX']
  simpa using hY'

/-- Under the hypotheses of `knuthEquiv_two_row_exchange`, the word `U V X k Y` has the insertion
tableau with rows `X k Y` and `U V`. -/
theorem insertWord_two_row_exchange_right {U V X Y : List ℕ} {k : ℕ}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·)) (hUkV : (U ++ [k] ++ V).Pairwise (· < ·))
    (hXU : List.Forall₂ (· < ·) X U) (hYV : List.Forall₂ (· < ·) Y V)
    (hXk : ∀ x ∈ X, x < k) (hkY : ∀ y ∈ Y, k < y) :
    insertWord (U ++ V ++ X ++ [k] ++ Y) = (X ++ [k] ++ Y) :: rowList (U ++ V) := by
  have hlX := hXU.length_eq
  have hlY := hYV.length_eq
  by_cases hUV0 : U ++ V = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hUV0
    rw [List.length_eq_zero_iff.1 hlX, List.length_eq_zero_iff.1 hlY]
    rfl
  have hYV' := (List.forall₂_iff_get.1 hYV).2
  simp only [List.get_eq_getElem] at hYV'
  rw [List.append_assoc, List.pairwise_append, List.singleton_append, List.pairwise_cons] at hUkV
  obtain ⟨hU, ⟨hkV, hV⟩, hUkV⟩ := hUkV
  have hUV : ∀ u ∈ U, ∀ v ∈ V, u < v := fun u hu v hv => hUkV u hu v (by simp [hv])
  have hUV' : (U ++ V).Pairwise (· < ·) := List.pairwise_append.2 ⟨hU, hV, hUV⟩
  have hX' := foldl_rowInsert_two_rows (A := []) (B := []) hX hUV' (by simp) (by simp)
    (getElem_lt_getElem_append_of_forall₂ hXU)
  rw [hlX, List.drop_left, List.take_left] at hX'
  have hXkY' : ∀ a ∈ X, ∀ y ∈ k :: Y, a < y := by
    intro a ha y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hXk a ha
    · exact (hXk a ha).trans (hkY y hy)
  have hkYV : ∀ (i : ℕ) (h₁ : i < (k :: Y).length) (h₂ : i < V.length),
      (k :: Y)[i] < V[i] := by
    intro i h₁ h₂
    cases i with
    | zero => exact hkV _ (List.getElem_mem h₂)
    | succ i =>
      have h₁' : i < Y.length := by simpa using h₁
      exact (hYV' i h₁' (by omega)).trans
        (List.pairwise_iff_getElem.1 hV i (i + 1) (by omega) h₂ (by omega))
  have hkY'' := foldl_rowInsert_two_rows (B := U) (List.pairwise_cons.2 ⟨hkY, hY⟩) hV hXkY' hUV
    hkYV
  rw [List.drop_eq_nil_of_le (by simp; omega), List.take_of_length_le (by simp; omega)]
    at hkY''
  have e : insertWord (U ++ V ++ X ++ [k] ++ Y) =
      (k :: Y).foldl rowInsert (X.foldl rowInsert (insertWord (U ++ V))) := by
    simp only [insertWord, List.append_assoc, List.singleton_append, List.foldl_append]
  rw [e, insertWord_of_pairwise hUV' hUV0, List.append_nil,
    show U ++ V = [] ++ (U ++ V) from rfl, hX']
  simpa using hkY''

/-- The two-row exchange (p. 421): under the hypotheses of `knuthEquiv_two_row_exchange`, both
words `U k V X Y` and `U V X k Y` have the insertion tableau with rows `X k Y` and `U V`. -/
theorem insertWord_two_row_exchange {U V X Y : List ℕ} {k : ℕ}
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·)) (hUkV : (U ++ [k] ++ V).Pairwise (· < ·))
    (hXU : List.Forall₂ (· < ·) X U) (hYV : List.Forall₂ (· < ·) Y V)
    (hXk : ∀ x ∈ X, x < k) (hkY : ∀ y ∈ Y, k < y) :
    insertWord (U ++ [k] ++ V ++ X ++ Y) = (X ++ [k] ++ Y) :: rowList (U ++ V) ∧
      insertWord (U ++ V ++ X ++ [k] ++ Y) = (X ++ [k] ++ Y) :: rowList (U ++ V) :=
  ⟨insertWord_two_row_exchange_left hX hY hUkV hXU hYV hXk hkY,
    insertWord_two_row_exchange_right hX hY hUkV hXU hYV hXk hkY⟩

/-- The two-row exchange, the insertion computation of p. 421 used for Lemma A1.2.3: let
`U = u_1 ⋯ u_r`, `X = x_1 ⋯ x_r`, `V = v_1 ⋯ v_s`, `Y = y_1 ⋯ y_s` be words and `k` a letter, all
`2r + 2s + 1` letters distinct, with (i) `X`, `Y` and `U k V` strictly increasing, (ii) `x_a < u_a`
for `a ≤ r` and `y_a < v_a` for `a ≤ s` (so `X`, `U` have the same length, and so do `Y`, `V`),
(iii) every letter of `X` less than `k` and every letter of `Y` greater than `k`. Then the words
`U k V X Y` and `U V X k Y` are Knuth equivalent. -/
@[enumerative_combinatorics "lem_7A1_2_p421_two_row_knuth"]
theorem knuthEquiv_two_row_exchange {U V X Y : List ℕ} {k : ℕ}
    (hnd : (U ++ [k] ++ V ++ X ++ Y).Nodup)
    (hX : X.Pairwise (· < ·)) (hY : Y.Pairwise (· < ·)) (hUkV : (U ++ [k] ++ V).Pairwise (· < ·))
    (hXU : List.Forall₂ (· < ·) X U) (hYV : List.Forall₂ (· < ·) Y V)
    (hXk : ∀ x ∈ X, x < k) (hkY : ∀ y ∈ Y, k < y) :
    KnuthEquiv (U ++ [k] ++ V ++ X ++ Y) (U ++ V ++ X ++ [k] ++ Y) := by
  have hperm : (U ++ [k] ++ V ++ X ++ Y).Perm (U ++ V ++ X ++ [k] ++ Y) := by
    simp only [List.append_assoc]
    refine List.Perm.append_left U ?_
    simpa only [List.singleton_append, List.append_assoc] using
      (List.perm_middle (a := k) (l₁ := V ++ X) (l₂ := Y)).symm
  obtain ⟨h₁, h₂⟩ := insertWord_two_row_exchange hX hY hUkV hXU hYV hXk hkY
  refine Relation.EqvGen.trans _ _ _ (knuthEquiv_readingWord_insertWord hnd) ?_
  rw [h₁, ← h₂]
  exact Relation.EqvGen.symm _ _ (knuthEquiv_readingWord_insertWord (hperm.nodup_iff.1 hnd))

end

end EnumerativeCombinatorics
