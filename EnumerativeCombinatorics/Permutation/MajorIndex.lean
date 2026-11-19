/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.Inversion
public import Mathlib.Data.List.SplitBy

/-!
# The major index and the Foata bijection

The major index of Section 1.4 of Stanley, *Enumerative Combinatorics* Vol. 1, the Foata
bijection `ϕ : 𝔖_n → 𝔖_n` carrying `maj` to `inv` and preserving the inverse descent set, the
equidistribution `∑_w q ^ maj(w) = (n)!`, and the symmetric joint distributions of the pairs
`(inv, maj)`, `(inv, imaj)` and `(maj, imaj)`.

The Foata map is defined on lists over a linear order, one letter at a time (the words
`γ_1, …, γ_n` of the book), and transported to words `Fin n → α`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial
open scoped List

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-! ### The Foata map -/

example : foataList [6, 8, 3, 9, 4, 1, 7, 2, 5] = [3, 6, 4, 8, 9, 1, 7, 2, 5] := by decide

example : maj ![(6 : ℕ), 8, 3, 9, 4, 1, 7, 2, 5] = 18 ∧
    numInversions (foataWord ![(6 : ℕ), 8, 3, 9, 4, 1, 7, 2, 5]) = 18 := by decide

/-! ### A recursive description of a Foata step -/

section Foata

/-- The compartment shift of a Foata step, computed letter by letter from the right: a letter
`x ∈ P` (`p x`) starts a new compartment, and a letter `x ∉ P` joins the first compartment of
the rest, whose shifted form starts with its last letter, so `x` goes second. -/
def foataShift (p : α → Bool) : List α → List α
  | [] => []
  | x :: l => if p x then x :: foataShift p l else
      match foataShift p l with
      | [] => [x]
      | z :: t => z :: x :: t

/-- The inverse of `foataShift p` on words ending with a letter of `P`: `foataUnshiftFrom p z t`
reads the shifted compartments of `z :: t`, where `z` is the first letter of the current
compartment. -/
def foataUnshiftFrom (p : α → Bool) : α → List α → List α
  | z, [] => [z]
  | z, y :: t => if p y then z :: foataUnshiftFrom p y t else y :: foataUnshiftFrom p z t

/-- `foataUnshiftFrom` on a whole list. -/
def foataUnshift (p : α → Bool) : List α → List α
  | [] => []
  | z :: t => foataUnshiftFrom p z t

variable {p : α → Bool}

omit [LinearOrder α] in
/-- If `x ∈ P`, then `foataShift p (x :: l) = x :: foataShift p l`. -/
theorem foataShift_cons_of_pos {x : α} {l : List α} (h : p x = true) :
    foataShift p (x :: l) = x :: foataShift p l := by
  simp [foataShift, h]

omit [LinearOrder α] in
/-- If `x ∉ P` and `foataShift p l = []`, then `foataShift p (x :: l) = [x]`. -/
theorem foataShift_cons_of_neg_nil {x : α} {l : List α} (h : p x = false)
    (hb : foataShift p l = []) :
    foataShift p (x :: l) = [x] := by
  simp [foataShift, h, hb]

omit [LinearOrder α] in
/-- If `x ∉ P` and `foataShift p l = z :: t`, then `foataShift p (x :: l) = z :: x :: t`. -/
theorem foataShift_cons_of_neg_cons {x z : α} {l t : List α} (h : p x = false)
    (hb : foataShift p l = z :: t) : foataShift p (x :: l) = z :: x :: t := by
  simp [foataShift, h, hb]

omit [LinearOrder α] in
/-- Splitting `x :: l` into compartments each ending at a letter of `P`: if `x ∈ P`, then `[x]`
is a compartment of its own. -/
theorem splitBy_not_cons_of_pos {x : α} {l : List α} (h : p x = true) :
    (x :: l).splitBy (fun y _ => !p y) = [x] :: l.splitBy (fun y _ => !p y) := by
  rw [show x :: l = [x] ++ l from rfl, List.splitBy_append (by simp [h])]
  rfl

omit [LinearOrder α] in
/-- Splitting `x :: l` into compartments each ending at a letter of `P`: if `x ∉ P`, then `x`
joins the first compartment of `l`. -/
theorem splitBy_not_cons_of_neg {x : α} {l C : List α} {cs : List (List α)} (h : p x = false)
    (hl : l.splitBy (fun y _ => !p y) = C :: cs) :
    (x :: l).splitBy (fun y _ => !p y) = (x :: C) :: cs := by
  have hC : C ≠ [] := List.ne_nil_of_mem_splitBy (hl ▸ List.mem_cons_self)
  rw [List.splitBy_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := List.flatten_splitBy (fun y _ => !p y) l
    rw [hl] at this
    simp [← this]
  · have := List.nil_notMem_splitBy (fun y _ => !p y) l
    rw [hl] at this
    simpa [eq_comm] using fun h' => this (List.mem_cons_of_mem _ h')
  · intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨y, C', rfl⟩ := List.exists_cons_of_ne_nil hC
      rw [List.isChain_cons_cons]
      exact ⟨by simp [h], List.isChain_of_mem_splitBy (hl ▸ List.mem_cons_self)⟩
    · exact List.isChain_of_mem_splitBy (hl ▸ List.mem_cons_of_mem _ hm)
  · have := List.isChain_getLast_head_splitBy (fun y _ => !p y) l
    rw [hl] at this
    cases cs with
    | nil => exact List.isChain_singleton _
    | cons D cs =>
      rw [List.isChain_cons_cons] at this ⊢
      obtain ⟨⟨_, hD, hr⟩, hrest⟩ := this
      exact ⟨⟨List.cons_ne_nil _ _, hD, by rwa [List.getLast_cons hC]⟩, hrest⟩

omit [LinearOrder α] in
/-- Rotating a nonempty list `C` by `|C| - 1` moves its last letter to the front. -/
theorem rotate_length_sub_one_eq_getLast_cons_dropLast {C : List α} (hC : C ≠ []) :
    C.rotate (C.length - 1) = C.getLast hC :: C.dropLast := by
  conv_lhs => rw [← List.dropLast_append_getLast hC]
  rw [show (C.dropLast ++ [C.getLast hC]).length - 1 = C.dropLast.length by simp,
    List.rotate_append_length_eq]
  rfl

omit [LinearOrder α] in
/-- The compartment shift of `foataStep`, written with `splitBy`, is `foataShift`. -/
theorem flatten_map_rotate_splitBy (p : α → Bool) (l : List α) :
    ((l.splitBy fun x _ => !p x).map fun c => c.rotate (c.length - 1)).flatten =
      foataShift p l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : p x
    · rcases hl : l.splitBy (fun y _ => !p y) with _ | ⟨C, cs⟩
      · rw [List.splitBy_eq_nil.1 hl]
        simp [foataShift, hx, List.splitBy, List.splitBy.loop]
      · have hC : C ≠ [] := List.ne_nil_of_mem_splitBy (hl ▸ List.mem_cons_self)
        rw [splitBy_not_cons_of_neg hx hl]
        rw [hl] at ih
        simp only [List.map_cons, List.flatten_cons] at ih ⊢
        rw [rotate_length_sub_one_eq_getLast_cons_dropLast hC] at ih
        rw [foataShift_cons_of_neg_cons hx ih.symm,
          rotate_length_sub_one_eq_getLast_cons_dropLast (List.cons_ne_nil _ _)]
        simp [List.getLast_cons hC, List.dropLast_cons_of_ne_nil hC]
    · rw [splitBy_not_cons_of_pos hx, foataShift_cons_of_pos hx]
      simpa using ih

omit [LinearOrder α] in
/-- `foataShift p l` is a rearrangement of `l`. -/
theorem foataShift_perm (p : α → Bool) (l : List α) : (foataShift p l).Perm l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : p x
    · rcases hb : foataShift p l with _ | ⟨z, t⟩
      · rw [foataShift_cons_of_neg_nil hx hb, List.Perm.nil_eq (hb ▸ ih)]
      · rw [foataShift_cons_of_neg_cons hx hb]
        exact (List.Perm.swap x z t).trans (List.Perm.cons x (hb ▸ ih))
    · rw [foataShift_cons_of_pos hx]
      exact ih.cons x

omit [LinearOrder α] in
/-- If the last letter of `x :: l` satisfies `p`, so does the last letter of `l`, if any. -/
theorem forall_mem_getLast?_of_cons {x : α} {l : List α}
    (hl : ∀ z ∈ (x :: l).getLast?, p z = true) :
    ∀ z ∈ l.getLast?, p z = true := by
  intro z hz
  apply hl
  simp [List.getLast?_cons, Option.mem_def.1 hz]

omit [LinearOrder α] in
/-- If the last letter of a nonempty `l` is in `P`, then `foataShift p l` starts with a letter of
`P`. -/
theorem exists_foataShift_eq_cons {l : List α} (hne : l ≠ []) (hl : ∀ z ∈ l.getLast?, p z = true) :
    ∃ z t, foataShift p l = z :: t ∧ p z = true := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x l ih =>
    cases hx : p x
    · have hl' : l ≠ [] := by
        rintro rfl
        simp [hx] at hl
      obtain ⟨z, t, hb, hz⟩ := ih hl' (forall_mem_getLast?_of_cons hl)
      exact ⟨z, x :: t, foataShift_cons_of_neg_cons hx hb, hz⟩
    · exact ⟨x, foataShift p l, foataShift_cons_of_pos hx, hx⟩

omit [LinearOrder α] in
/-- `foataUnshift p` inverts `foataShift p` on lists whose last letter lies in `P`. -/
theorem foataUnshift_foataShift {l : List α} (hl : ∀ z ∈ l.getLast?, p z = true) :
    foataUnshift p (foataShift p l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih := ih (forall_mem_getLast?_of_cons hl)
    cases hx : p x
    · have hl' : l ≠ [] := by
        rintro rfl
        simp [hx] at hl
      obtain ⟨z, t, hb, -⟩ := exists_foataShift_eq_cons hl' (forall_mem_getLast?_of_cons hl)
      rw [foataShift_cons_of_neg_cons hx hb]
      rw [hb] at ih
      simp [foataUnshift, foataUnshiftFrom, hx, ← ih]
    · rw [foataShift_cons_of_pos hx]
      rcases eq_or_ne l [] with rfl | hl'
      · rfl
      obtain ⟨z, t, hb, hz⟩ := exists_foataShift_eq_cons hl' (forall_mem_getLast?_of_cons hl)
      rw [hb] at ih ⊢
      simp [foataUnshift, foataUnshiftFrom, hz, ← ih]

end Foata

/-- A Foata step shifts the compartments of `γ` with respect to `P = {x > a}` if the last letter
of `γ` exceeds `a`, and `P = {x < a}` otherwise, then appends `a`. -/
theorem foataStep_eq_foataShift (γ : List α) (a : α) :
    foataStep γ a =
      foataShift (fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)) γ ++
        [a] := by
  rw [foataStep, flatten_map_rotate_splitBy]

/-! ### Statistics of lists -/

omit [LinearOrder α] in
/-- The word of `x :: l` is `Fin.cons x` of the word of `l`. -/
theorem get_cons_eq_finCons (x : α) (l : List α) :
    (x :: l).get = (Fin.cons x l.get : Fin (l.length + 1) → α) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [LinearOrder α] in
/-- The number of positions of `l` holding a letter satisfying `q` is `l.countP q`. -/
theorem card_filter_get (l : List α) (q : α → Prop) [DecidablePred q] :
    #{j : Fin l.length | q (l.get j)} = l.countP (fun y => decide (q y)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    refine (Fin.card_filter_univ_succ' (n := l.length) (fun j => q ((x :: l).get j))).trans ?_
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, List.countP_cons] at ih ⊢
    rw [ih]
    split_ifs <;> simp_all
    all_goals omega

/-- `inv(w)` is the sum over `i` of the number of later positions `j` with `w j < w i`. -/
theorem numInversions_eq_sum_card_later (w : Fin n → α) :
    numInversions w = ∑ i, #{j | i < j ∧ w j < w i} := by
  simp only [numInversions, Finset.card_filter, Fintype.sum_prod_type]

/-- Prepending `x` to `w` adds one inversion for each letter of `w` smaller than `x`. -/
theorem numInversions_finCons (x : α) (w : Fin n → α) :
    numInversions (Fin.cons x w : Fin (n + 1) → α) = #{j | w j < x} + numInversions w := by
  rw [numInversions_eq_sum_card_later, numInversions_eq_sum_card_later, Fin.sum_univ_succ]
  congr 1
  · rw [Fin.card_filter_univ_succ']
    simp [Fin.succ_pos]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.card_filter_univ_succ']
    simp [Fin.succ_lt_succ_iff]

/-- Prepending `x` to a list adds one inversion for each letter of the list smaller than `x`. -/
theorem numInversions_get_cons (x : α) (l : List α) :
    numInversions (x :: l).get = l.countP (fun y => decide (y < x)) + numInversions l.get := by
  rw [get_cons_eq_finCons, numInversions_finCons, card_filter_get l (· < x)]

/-- The empty list has no inversions. -/
theorem numInversions_nil : numInversions ([] : List α).get = 0 := rfl

/-- Appending `a` to a list adds one inversion for each letter of the list greater than `a`. -/
theorem numInversions_append_singleton (l : List α) (a : α) :
    numInversions (l ++ [a]).get = numInversions l.get + l.countP (fun y => decide (a < y)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.cons_append, numInversions_get_cons, numInversions_get_cons, ih, List.countP_append,
      List.countP_cons]
    by_cases hax : a < x <;> simp [hax] <;> omega

/-! ### Inversions of a Foata step -/

/-- The shift of compartments for `P = {x > a}` adds one inversion per letter smaller than `a`. -/
theorem numInversions_foataShift_gt {a : α} {l : List α} (ha : a ∉ l)
    (hl : ∀ z ∈ l.getLast?, decide (a < z) = true) :
    numInversions (foataShift (fun x => decide (a < x)) l).get =
      numInversions l.get + l.countP (fun y => decide (y < a)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hxa : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have ih := ih (fun h => ha (List.mem_cons_of_mem _ h))
      (forall_mem_getLast?_of_cons (p := fun x => decide (a < x)) hl)
    by_cases hx : a < x
    · rw [foataShift_cons_of_pos (by simpa using hx), numInversions_get_cons,
        numInversions_get_cons, ih, (foataShift_perm _ l).countP_eq]
      simp [not_lt.2 hx.le]
      omega
    · have hl' : l ≠ [] := by
        rintro rfl
        simp [hx] at hl
      obtain ⟨z, t, hb, hz⟩ := exists_foataShift_eq_cons hl' (forall_mem_getLast?_of_cons hl)
      have hxa' : x < a := lt_of_le_of_ne (not_lt.1 hx) hxa
      have hz' : a < z := by simpa using hz
      have hperm := foataShift_perm (fun x => decide (a < x)) l
      rw [hb] at hperm ih
      have h1 := hperm.countP_eq (fun y => decide (y < x))
      rw [foataShift_cons_of_neg_cons (by simpa using hx) hb, numInversions_get_cons,
        numInversions_get_cons, numInversions_get_cons]
      rw [numInversions_get_cons] at ih
      simp only [List.countP_cons, hxa'.trans hz', hxa', decide_true, decide_false,
        if_true, if_false, (hxa'.trans hz').not_gt, Bool.false_eq_true] at h1 ih ⊢
      omega

/-- The shift of compartments for `P = {x < a}` removes one inversion per letter greater
than `a`. -/
theorem numInversions_foataShift_lt {a : α} {l : List α} (ha : a ∉ l)
    (hl : ∀ z ∈ l.getLast?, decide (z < a) = true) :
    numInversions (foataShift (fun x => decide (x < a)) l).get +
        l.countP (fun y => decide (a < y)) =
      numInversions l.get := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hxa : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have ih := ih (fun h => ha (List.mem_cons_of_mem _ h))
      (forall_mem_getLast?_of_cons (p := fun x => decide (x < a)) hl)
    by_cases hx : x < a
    · rw [foataShift_cons_of_pos (by simpa using hx), numInversions_get_cons,
        numInversions_get_cons, ← ih, (foataShift_perm _ l).countP_eq]
      simp [not_lt.2 hx.le]
      omega
    · have hl' : l ≠ [] := by
        rintro rfl
        simp [hx] at hl
      obtain ⟨z, t, hb, hz⟩ := exists_foataShift_eq_cons hl' (forall_mem_getLast?_of_cons hl)
      have hxa' : a < x := lt_of_le_of_ne (not_lt.1 hx) hxa.symm
      have hz' : z < a := by simpa using hz
      have hperm := foataShift_perm (fun x => decide (x < a)) l
      rw [hb] at hperm ih
      have h1 := hperm.countP_eq (fun y => decide (y < x))
      rw [foataShift_cons_of_neg_cons (by simpa using hx) hb, numInversions_get_cons,
        numInversions_get_cons, numInversions_get_cons]
      rw [numInversions_get_cons] at ih
      simp only [List.countP_cons, hz'.trans hxa', hxa', decide_true, decide_false,
        if_true, if_false, (hz'.trans hxa').not_gt, Bool.false_eq_true] at h1 ih ⊢
      omega

omit [LinearOrder α] in
/-- If `z` is the last letter of `γ`, then `γ.getLastD a = z`. -/
theorem getLastD_mem_getLast? {γ : List α} {a : α} {z : α} (hz : z ∈ γ.getLast?) :
    γ.getLastD a = z := by
  rw [List.getLastD_eq_getLast?, Option.mem_def.1 hz]
  rfl

/-- `foataList l` is a rearrangement of `l` (so `ϕ` sends a permutation word to a permutation
word). -/
@[enumerative_combinatorics "lem_1_4_p42_foata_perm"]
theorem foataList_perm (l : List α) : (foataList l).Perm l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [foataList, List.foldl_append, List.foldl_cons, List.foldl_nil, ← foataList,
      foataStep_eq_foataShift]
    exact ((foataShift_perm _ _).append_right [a]).trans (ih.append_right [a])

/-- `foataList l` has the same length as `l`. -/
theorem length_foataList (l : List α) : (foataList l).length = l.length :=
  (foataList_perm l).length_eq

/-- One Foata step on a word not containing `a` adds `|γ|` inversions when the
last letter of `γ` exceeds `a`, and none otherwise. -/
@[enumerative_combinatorics "lem_1_4_p42_foata_step_inv"]
theorem numInversions_foataStep (γ : List α) (a : α) (_hγ : γ.Nodup) (ha : a ∉ γ) :
    numInversions (foataStep γ a).get =
      numInversions γ.get + if a < γ.getLastD a then γ.length else 0 := by
  rw [foataStep_eq_foataShift]
  by_cases h : a < γ.getLastD a
  · have hp : (fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)) =
        fun x => decide (a < x) := by
      simp only [if_pos h]
    rw [hp, if_pos h, numInversions_append_singleton, numInversions_foataShift_gt ha,
      (foataShift_perm _ γ).countP_eq]
    · have hlen := List.length_eq_countP_add_countP (fun y => decide (a < y)) (l := γ)
      have : γ.countP (fun y => decide ¬decide (a < y) = true) =
          γ.countP (fun y => decide (y < a)) := List.countP_congr fun y hy => by
        have : y ≠ a := fun h => ha (h ▸ hy)
        simp only [decide_eq_true_eq, not_lt]
        exact ⟨fun h' => lt_of_le_of_ne h' this, le_of_lt⟩
      omega
    · intro z hz
      rw [getLastD_mem_getLast? hz] at h
      simpa using h
  · have hp : (fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)) =
        fun x => decide (x < a) := by
      simp only [if_neg h]
    rw [hp, if_neg h, add_zero, numInversions_append_singleton, (foataShift_perm _ γ).countP_eq,
      numInversions_foataShift_lt ha]
    intro z hz
    have hza : z ≠ a := fun e => ha (e ▸ List.mem_of_mem_getLast? hz)
    have := getLastD_mem_getLast? (a := a) hz
    simp only [decide_eq_true_eq]
    exact lt_of_le_of_ne (not_lt.1 (this ▸ h)) hza

/-! ### Descents of lists and the Foata map on lists -/

/-- `k` is a descent of a list `l` iff `k = i + 1` with `l[i + 1] < l[i]`. -/
theorem mem_descentSet_get {l : List α} {k : ℕ} :
    k ∈ descentSet l.get ↔ ∃ i, ∃ h : i + 1 < l.length, l[i + 1] < l[i] ∧ k = i + 1 := by
  simp only [descentSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨⟨j, hj⟩, hji, hlt⟩, rfl⟩
    simp only at hji
    subst hji
    exact ⟨i, hj, hlt, rfl⟩
  · rintro ⟨i, h, hlt, rfl⟩
    exact ⟨⟨i, by omega⟩, ⟨⟨i + 1, h⟩, rfl, hlt⟩, rfl⟩

omit [LinearOrder α] in
/-- The last letter of a nonempty list `l` is `l[l.length - 1]`. -/
theorem getLastD_eq_getElem {l : List α} (hl : l ≠ []) (d : α) :
    l.getLastD d = l[l.length - 1]'(by simpa [Nat.pos_iff_ne_zero] using hl) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  rfl

/-- Appending `b` to `l` adds the descent `|l|` exactly when `b` is smaller than the last letter
of `l`. -/
theorem descentSet_append_singleton (l : List α) (b : α) :
    descentSet (l ++ [b]).get =
      descentSet l.get ∪ if b < l.getLastD b then {l.length} else ∅ := by
  ext k
  rw [Finset.mem_union, mem_descentSet_get, mem_descentSet_get]
  constructor
  · rintro ⟨i, h, hlt, rfl⟩
    simp only [List.length_append, List.length_singleton] at h
    rcases Nat.lt_or_ge (i + 1) l.length with hi | hi
    · left
      refine ⟨i, hi, ?_, rfl⟩
      rwa [List.getElem_append_left hi, List.getElem_append_left (by omega)] at hlt
    · right
      have hi : i + 1 = l.length := by omega
      have hl : l ≠ [] := by rintro rfl; simp at hi
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at hlt
      rw [getLastD_eq_getElem hl, if_pos]
      · simp [hi]
      · simpa [show l.length - 1 = i by omega, show i + 1 - l.length = 0 by omega] using hlt
  · rintro (⟨i, h, hlt, rfl⟩ | h)
    · refine ⟨i, by simp only [List.length_append, List.length_singleton]; omega, ?_, rfl⟩
      rwa [List.getElem_append_left h, List.getElem_append_left (by omega)]
    · split_ifs at h with hb
      · rw [Finset.mem_singleton] at h
        subst h
        have hl : l ≠ [] := by rintro rfl; simp at hb
        have hpos : 0 < l.length := List.length_pos_of_ne_nil hl
        refine ⟨l.length - 1, by simp only [List.length_append, List.length_singleton]; omega,
          ?_, by omega⟩
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        rw [getLastD_eq_getElem hl] at hb
        simpa [show l.length - 1 + 1 - l.length = 0 by omega] using hb
      · simp at h

/-- Appending `b` to `l` adds `|l|` to the major index when `b` is smaller than the last letter
of `l`, and nothing otherwise. -/
theorem maj_append_singleton (l : List α) (b : α) :
    maj (l ++ [b]).get = maj l.get + if b < l.getLastD b then l.length else 0 := by
  rw [maj, descentSet_append_singleton]
  split_ifs
  · rw [Finset.sum_union, Finset.sum_singleton, maj]
    rw [Finset.disjoint_singleton_right, mem_descentSet_get]
    rintro ⟨i, h, -, he⟩
    omega
  · simp [maj]

/-- The Foata map on `l ++ [a]` is the Foata step by `a` applied to the Foata map on `l`. -/
theorem foataList_append_singleton (l : List α) (a : α) :
    foataList (l ++ [a]) = foataStep (foataList l) a := by
  rw [foataList, List.foldl_append, List.foldl_cons, List.foldl_nil, ← foataList]

/-- The Foata map preserves the last letter of a list. -/
theorem getLastD_foataList (l : List α) (d : α) : (foataList l).getLastD d = l.getLastD d := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a _ =>
    rw [foataList_append_singleton, foataStep_eq_foataShift]
    simp [List.getLastD_eq_getLast?]

/-- For a list `l` of distinct letters, `maj(l) = inv(foataList l)`. -/
theorem maj_get_eq_numInversions_foataList {l : List α} (hl : l.Nodup) :
    maj l.get = numInversions (foataList l).get := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    obtain ⟨hl, -, hdisj⟩ := List.nodup_append.1 hl
    have ha : a ∉ l := fun h => hdisj a h a (List.mem_singleton_self a) rfl
    have hperm := foataList_perm l
    rw [maj_append_singleton, foataList_append_singleton,
      numInversions_foataStep _ _ (hperm.nodup_iff.2 hl) (fun h => ha (hperm.subset h)),
      getLastD_foataList, ih hl]
    congr 2
    exact (length_foataList l).symm

omit [LinearOrder α] in
/-- A statistic of words is unchanged by reindexing along `Fin.cast`. -/
theorem stat_comp_finCast {β : Type*} (S : ∀ {k : ℕ}, (Fin k → α) → β) {m k : ℕ} (h : m = k)
    (w : Fin k → α) : S (w ∘ Fin.cast h) = S w := by
  subst h
  rfl

omit [LinearOrder α] in
/-- A word `w` is the word of the list `List.ofFn w`, reindexed along `Fin.cast`. -/
theorem eq_get_ofFn_comp (w : Fin n → α) :
    w = (List.ofFn w).get ∘ Fin.cast (List.length_ofFn).symm := by
  funext i
  simp

/-- `foataWord w` is the word of `foataList (List.ofFn w)`, reindexed along `Fin.cast`. -/
theorem foataWord_eq_get_comp (w : Fin n → α) :
    foataWord w = (foataList (List.ofFn w)).get ∘
      Fin.cast (by rw [length_foataList, List.length_ofFn]) := by
  funext i
  have : (i : ℕ) < (foataList (List.ofFn w)).length := by simp [length_foataList]
  simp [foataWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]

/-- Equation (1.43): `maj(w) = inv(ϕ(w))` for every word of distinct letters. -/
@[enumerative_combinatorics "lem_1_4_p42_foata_maj_inv"]
theorem maj_eq_numInversions_foataWord (w : Fin n → α) (hw : Function.Injective w) :
    maj w = numInversions (foataWord w) := by
  rw [foataWord_eq_get_comp, stat_comp_finCast (fun w => numInversions w)]
  conv_lhs => rw [eq_get_ofFn_comp w]
  rw [stat_comp_finCast (fun w => maj w)]
  exact maj_get_eq_numInversions_foataList ((List.nodup_ofFn).2 hw)

/-- The last letter of a word `γ` not containing `a` lies in the set `P` of the Foata step. -/
theorem foataPred_getLast {γ : List α} {a : α} (ha : a ∉ γ) :
    ∀ z ∈ γ.getLast?,
      (fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)) z = true := by
  intro z hz
  have hza : z ≠ a := fun e => ha (e ▸ List.mem_of_mem_getLast? hz)
  rw [getLastD_mem_getLast? hz]
  by_cases h : a < z
  · simp [h]
  · simpa [h] using lt_of_le_of_ne (not_lt.1 h) hza

/-- The first letter of `foataShift P γ` lies on the same side of `a` as the last letter of `γ`. -/
theorem exists_foataShift_foataPred_eq_cons {γ : List α} {a : α} (hne : γ ≠ []) (ha : a ∉ γ) :
    ∃ z t, foataShift (fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)) γ =
      z :: t ∧ (a < z ↔ a < γ.getLastD a) := by
  obtain ⟨z, t, hb, hz⟩ := exists_foataShift_eq_cons hne (foataPred_getLast ha)
  refine ⟨z, t, hb, ?_⟩
  by_cases h : a < γ.getLastD a
  · simp only [h, if_true, decide_eq_true_eq] at hz
    exact iff_of_true hz h
  · simp only [h, if_false, decide_eq_true_eq] at hz
    exact iff_of_false (not_lt.2 hz.le) h

/-- A Foata step is injective on words of distinct letters not containing `a`. -/
@[enumerative_combinatorics "lem_1_4_p43_foata_step_injective"]
theorem foataStep_injective {γ γ' : List α} {a : α} (hγ : γ.Nodup) (hγ' : γ'.Nodup)
    (ha : a ∉ γ) (ha' : a ∉ γ') (h : foataStep γ a = foataStep γ' a) : γ = γ' := by
  rw [foataStep_eq_foataShift, foataStep_eq_foataShift] at h
  have h := List.append_cancel_right h
  have hlen := congrArg List.length h
  rw [(foataShift_perm _ _).length_eq, (foataShift_perm _ _).length_eq] at hlen
  rcases eq_or_ne γ [] with rfl | hne
  · exact (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)).symm
  rcases eq_or_ne γ' [] with rfl | hne'
  · exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
  obtain ⟨z, t, hb, hz⟩ := exists_foataShift_foataPred_eq_cons hne ha
  obtain ⟨z', t', hb', hz'⟩ := exists_foataShift_foataPred_eq_cons hne' ha'
  have hc : a < γ.getLastD a ↔ a < γ'.getLastD a := by
    rw [← hz, ← hz', (List.cons.inj (hb.symm.trans (h.trans hb'))).1]
  have hP : (fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)) =
      fun x => if a < γ'.getLastD a then decide (a < x) else decide (x < a) := by
    simp only [hc]
  rw [← foataUnshift_foataShift (foataPred_getLast ha),
    ← foataUnshift_foataShift (foataPred_getLast ha'), h, hP]

/-- The Foata map is injective on words of distinct letters. -/
theorem foataList_injective {l l' : List α} (hl : l.Nodup) (hl' : l'.Nodup)
    (h : foataList l = foataList l') : l = l' := by
  induction l using List.reverseRecOn generalizing l' with
  | nil =>
    have := length_foataList l'
    rw [← h] at this
    exact (List.eq_nil_of_length_eq_zero this.symm).symm
  | append_singleton l a ih =>
    rcases List.eq_nil_or_concat l' with rfl | ⟨l', a', rfl⟩
    · have := length_foataList (l ++ [a])
      rw [h] at this
      simp [foataList] at this
    rw [List.concat_eq_append] at hl' h ⊢
    obtain ⟨hn, -, hdisj⟩ := List.nodup_append.1 hl
    obtain ⟨hn', -, hdisj'⟩ := List.nodup_append.1 hl'
    have ha : a ∉ l := fun h => hdisj a h a (List.mem_singleton_self a) rfl
    have ha' : a' ∉ l' := fun h => hdisj' a' h a' (List.mem_singleton_self a') rfl
    rw [foataList_append_singleton, foataList_append_singleton] at h
    have haa' : a = a' := by
      rw [foataStep_eq_foataShift, foataStep_eq_foataShift] at h
      simpa using (List.append_inj' h rfl).2
    subst haa'
    have hp := foataList_perm l
    have hp' := foataList_perm l'
    rw [ih hn hn' (foataStep_injective (hp.nodup_iff.2 hn) (hp'.nodup_iff.2 hn')
      (fun h => ha (hp.subset h)) (fun h => ha' (hp'.subset h)) h)]

/-- The Foata map sends a word of distinct letters to a word of distinct letters. -/
theorem injective_foataWord {w : Fin n → α} (hw : Function.Injective w) :
    Function.Injective (foataWord w) := by
  rw [foataWord_eq_get_comp]
  refine Function.Injective.comp ?_ (Fin.cast_injective _)
  exact List.nodup_iff_injective_get.1
    ((foataList_perm _).nodup_iff.2 (List.nodup_ofFn.2 hw))

/-- The Foata map `foataWord` is injective on words of distinct letters. -/
theorem foataWord_inj {w w' : Fin n → α} (hw : Function.Injective w)
    (hw' : Function.Injective w') (h : foataWord w = foataWord w') : w = w' := by
  rw [foataWord_eq_get_comp, foataWord_eq_get_comp] at h
  have hL : foataList (List.ofFn w) = foataList (List.ofFn w') := by
    refine List.ext_get (by simp [length_foataList]) fun i h1 h2 => ?_
    simpa using congrFun h ⟨i, by simpa [length_foataList] using h1⟩
  exact List.ofFn_injective
    (foataList_injective (List.nodup_ofFn.2 hw) (List.nodup_ofFn.2 hw') hL)

/-- The Foata map `ϕ` is a bijection `𝔖_n → 𝔖_n`. -/
@[enumerative_combinatorics "lem_1_4_p43_foata_bijective"]
theorem exists_equiv_foataWord (n : ℕ) :
    ∃ e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n), ∀ w, ⇑(e w) = foataWord ⇑w := by
  have hbij : ∀ w : Equiv.Perm (Fin n), Function.Bijective (foataWord ⇑w) := fun w =>
    Finite.injective_iff_bijective.1 (injective_foataWord w.injective)
  let f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun w => Equiv.ofBijective _ (hbij w)
  have hf : Function.Injective f := fun w w' h =>
    Equiv.coe_inj.1 (foataWord_inj w.injective w'.injective (congrArg (⇑) h))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun w => rfl⟩

/-- Proposition 1.4.6: `∑_{w ∈ 𝔖_n} q ^ maj(w) = (n)!`. -/
@[enumerative_combinatorics "prop_1_4_6"]
theorem sum_X_pow_maj (R : Type*) [CommSemiring R] (n : ℕ) :
    ∑ w : Equiv.Perm (Fin n), (X : R[X]) ^ maj ⇑w = qFactorial R n := by
  obtain ⟨e, he⟩ := exists_equiv_foataWord n
  calc ∑ w : Equiv.Perm (Fin n), (X : R[X]) ^ maj ⇑w
      = ∑ w : Equiv.Perm (Fin n), (X : R[X]) ^ numInversions ⇑(e w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [he, maj_eq_numInversions_foataWord _ w.injective]
    _ = ∑ v : Equiv.Perm (Fin n), (X : R[X]) ^ numInversions ⇑v :=
        e.sum_comp fun v => (X : R[X]) ^ numInversions ⇑v
    _ = qFactorial R n := sum_X_pow_numInversions R n

/-! ### Symmetric joint distributions and the inverse descent set -/

/-- The inverse descent set of a word of distinct letters `u_1 < ⋯ < u_n`: the indices `i` such
that `u_{i+1}` appears to the left of `u_i`. Here `u_i` is the letter at position `p` with
`i - 1` smaller letters, and `u_{i+1}` the letter at position `q` covering it. -/
def invDescentSetWord (w : Fin n → α) : Finset ℕ :=
  (univ.filter fun pq : Fin n × Fin n =>
      pq.2 < pq.1 ∧ w pq.1 < w pq.2 ∧ ∀ r, ¬ (w pq.1 < w r ∧ w r < w pq.2)).image
    fun pq => #{r | w r < w pq.1} + 1

example : invDescentSetWord ![(7 : ℕ), 4, 2, 8, 5] = {1, 3} := by decide

/-! ### The inverse descent set of a list -/

omit [LinearOrder α] in
/-- `[y, x]` is a sublist of `l` iff `y` occurs at a position before an occurrence of `x`. -/
theorem pair_sublist_iff {l : List α} {y x : α} :
    [y, x] <+ l ↔ ∃ i j : Fin l.length, i < j ∧ l.get i = y ∧ l.get j = x := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 h
    exact ⟨f ⟨0, by simp⟩, f ⟨1, by simp⟩, f.strictMono (by simp),
      (hf ⟨0, by simp⟩).symm, (hf ⟨1, by simp⟩).symm⟩
  · rintro ⟨i, j, hij, rfl, rfl⟩
    have h : [l.get i] ++ [l.get j] <+ l.take j ++ l.drop j := by
      refine List.Sublist.append (List.singleton_sublist.2 ?_) (List.singleton_sublist.2 ?_)
      · have hi : (i : ℕ) < (l.take j).length := by simp only [List.length_take]; omega
        have := List.getElem_mem hi
        rwa [List.getElem_take] at this
      · rw [List.drop_eq_getElem_cons j.2]
        exact List.mem_cons_self
    rwa [List.take_append_drop] at h

/-- The inverse descent set of a list, in terms of letters: `i` is in it iff the letter `x` with
`i - 1` smaller letters is covered by a letter `y` occurring before it. -/
theorem mem_invDescentSetWord_get {l : List α} {i : ℕ} :
    i ∈ invDescentSetWord l.get ↔ ∃ x y, x < y ∧ [y, x] <+ l ∧ (∀ z ∈ l, ¬ (x < z ∧ z < y)) ∧
      i = l.countP (fun z => decide (z < x)) + 1 := by
  simp only [invDescentSetWord, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, pair_sublist_iff]
  constructor
  · rintro ⟨p, q, ⟨hqp, hlt, hcov⟩, rfl⟩
    refine ⟨l.get p, l.get q, hlt, ⟨q, p, hqp, rfl, rfl⟩, fun z hz => ?_, ?_⟩
    · obtain ⟨r, rfl⟩ := List.mem_iff_get.1 hz
      exact hcov r
    · rw [card_filter_get l (· < l.get p)]
  · rintro ⟨x, y, hxy, ⟨q, p, hqp, rfl, rfl⟩, hcov, rfl⟩
    exact ⟨p, q, ⟨hqp, hxy, fun r => hcov _ (List.mem_iff_get.2 ⟨r, rfl⟩)⟩,
      by rw [card_filter_get l (· < l.get p)]⟩

/-- Two rearrangements of each other have the same inverse descent set if every covering pair of
letters appears in the same order in both. -/
theorem invDescentSetWord_eq_of_perm {u u' : List α} (hp : u.Perm u')
    (h : ∀ x y, x ∈ u → y ∈ u → x < y → (∀ z ∈ u, ¬ (x < z ∧ z < y)) →
      ([y, x] <+ u ↔ [y, x] <+ u')) :
    invDescentSetWord u.get = invDescentSetWord u'.get := by
  ext i
  rw [mem_invDescentSetWord_get, mem_invDescentSetWord_get]
  constructor
  · rintro ⟨x, y, hxy, hs, hc, rfl⟩
    exact ⟨x, y, hxy, (h x y (hs.subset (by simp)) (hs.subset (by simp)) hxy hc).1 hs,
      fun z hz => hc z (hp.mem_iff.2 hz), by rw [hp.countP_eq]⟩
  · rintro ⟨x, y, hxy, hs, hc, rfl⟩
    have hc' : ∀ z ∈ u, ¬ (x < z ∧ z < y) := fun z hz => hc z (hp.mem_iff.1 hz)
    exact ⟨x, y, hxy, (h x y (hp.mem_iff.2 (hs.subset (by simp)))
      (hp.mem_iff.2 (hs.subset (by simp))) hxy hc').2 hs, hc', by rw [hp.countP_eq]⟩

/-- If `x ∈ l` and `x < x'`, then `l` has fewer letters below `x` than below `x'`. -/
theorem countP_lt_lt_of_mem {l : List α} {x x' : α} (hx : x ∈ l) (h : x < x') :
    l.countP (fun z => decide (z < x)) < l.countP (fun z => decide (z < x')) := by
  induction l with
  | nil => simp at hx
  | cons c l ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have := List.countP_mono_left (l := l) (p := fun z => decide (z < x))
        (q := fun z => decide (z < x')) fun z _ hz => by
          simp only [decide_eq_true_eq] at hz ⊢
          exact hz.trans h
      simp [h]
      omega
    · have := ih hx
      by_cases h1 : c < x
      · simp [h1, h1.trans h]
        omega
      · by_cases h2 : c < x' <;> simp [h1, h2] <;> omega

/-- Two letters of `l` with the same number of smaller letters in `l` are equal. -/
theorem eq_of_countP_lt_eq {l : List α} {x x' : α} (hx : x ∈ l) (hx' : x' ∈ l)
    (h : l.countP (fun z => decide (z < x)) = l.countP (fun z => decide (z < x'))) : x = x' := by
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · exact absurd h (countP_lt_lt_of_mem hx hlt).ne
  · exact heq
  · exact absurd h (countP_lt_lt_of_mem hx' hgt).ne'

/-- The inverse descent set of a word of distinct letters determines the relative order of every
covering pair of its letters. -/
theorem pair_sublist_of_invDescentSetWord_eq {γ η : List α} (hp : γ.Perm η)
    (hID : invDescentSetWord γ.get = invDescentSetWord η.get) {x y : α} (hx : x ∈ η)
    (hy : y ∈ η) (hxy : x < y) (hc : ∀ z ∈ η, ¬ (x < z ∧ z < y)) (h : [y, x] <+ γ) :
    [y, x] <+ η := by
  have hi : γ.countP (fun z => decide (z < x)) + 1 ∈ invDescentSetWord γ.get :=
    mem_invDescentSetWord_get.2 ⟨x, y, hxy, h, fun z hz => hc z (hp.mem_iff.1 hz), rfl⟩
  rw [hID, mem_invDescentSetWord_get] at hi
  obtain ⟨x', y', hxy', hs', hc', he⟩ := hi
  have hx' : x' ∈ η := hs'.subset (by simp)
  have hy' : y' ∈ η := hs'.subset (by simp)
  rw [hp.countP_eq] at he
  obtain rfl := eq_of_countP_lt_eq hx hx' (by omega)
  obtain rfl : y = y' := by
    rcases lt_trichotomy y y' with hlt | heq | hgt
    · exact absurd ⟨hxy, hlt⟩ (hc' y hy)
    · exact heq
    · exact absurd ⟨hxy', hgt⟩ (hc y' hy')
  exact hs'

/-- Two rearrangements of each other with the same inverse descent set order every covering pair
of letters in the same way. -/
theorem pair_sublist_iff_of_invDescentSetWord_eq {γ η : List α} (hp : γ.Perm η)
    (hID : invDescentSetWord γ.get = invDescentSetWord η.get) {x y : α} (hx : x ∈ η)
    (hy : y ∈ η) (hxy : x < y) (hc : ∀ z ∈ η, ¬ (x < z ∧ z < y)) :
    [y, x] <+ γ ↔ [y, x] <+ η :=
  ⟨pair_sublist_of_invDescentSetWord_eq hp hID hx hy hxy hc,
    pair_sublist_of_invDescentSetWord_eq hp.symm hID.symm (hp.mem_iff.2 hx) (hp.mem_iff.2 hy)
      hxy fun z hz => hc z (hp.mem_iff.1 hz)⟩

omit [LinearOrder α] in
/-- For letters `x, y` satisfying `q`, `[y, x]` is a sublist of `l.filter q` iff it is a sublist
of `l`. -/
theorem pair_sublist_filter_iff {l : List α} {q : α → Bool} {x y : α} (hx : q x = true)
    (hy : q y = true) : [y, x] <+ l.filter q ↔ [y, x] <+ l :=
  ⟨fun h => h.trans List.filter_sublist, fun h => by simpa [hx, hy] using h.filter q⟩

/-- `[y, x]` is a sublist of `l ++ [a]` iff it is a sublist of `l`, or `x = a` and `y ∈ l`. -/
theorem pair_sublist_append_singleton {l : List α} {a x y : α} :
    [y, x] <+ l ++ [a] ↔ [y, x] <+ l ∨ (x = a ∧ y ∈ l) := by
  induction l with
  | nil => simp [List.sublist_cons_iff]
  | cons c l ih =>
    simp only [List.cons_append, List.sublist_cons_iff, ih]
    simp
    tauto

omit [LinearOrder α] in
/-- The shift of compartments keeps the letters of `P` in order. -/
theorem filter_foataShift_of_eq {p q : α → Bool} {l : List α} (hl : ∀ z ∈ l.getLast?, p z = true)
    (hq : ∀ x ∈ l, q x = p x) : (foataShift p l).filter q = l.filter q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih := ih (forall_mem_getLast?_of_cons hl) fun y hy => hq y (List.mem_cons_of_mem _ hy)
    cases hx : p x
    · have hl' : l ≠ [] := by
        rintro rfl
        simp [hx] at hl
      obtain ⟨z, t, hb, hz⟩ := exists_foataShift_eq_cons hl' (forall_mem_getLast?_of_cons hl)
      have hzl : z ∈ l := (foataShift_perm p l).subset (hb ▸ List.mem_cons_self)
      rw [hb] at ih
      rw [foataShift_cons_of_neg_cons hx hb, List.filter_cons_of_pos (by rw [hq z
        (List.mem_cons_of_mem _ hzl), hz]), List.filter_cons_of_neg (by simp [hq x
        List.mem_cons_self, hx]), List.filter_cons_of_neg (by simp [hq x List.mem_cons_self, hx]),
        ← ih, List.filter_cons_of_pos (by rw [hq z (List.mem_cons_of_mem _ hzl), hz])]
    · rw [foataShift_cons_of_pos hx, List.filter_cons, List.filter_cons, ih]

omit [LinearOrder α] in
/-- The shift of compartments keeps the letters outside `P` in order. -/
theorem filter_foataShift_of_eq_not {p q : α → Bool} {l : List α}
    (hl : ∀ z ∈ l.getLast?, p z = true)
    (hq : ∀ x ∈ l, q x = !p x) : (foataShift p l).filter q = l.filter q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih := ih (forall_mem_getLast?_of_cons hl) fun y hy => hq y (List.mem_cons_of_mem _ hy)
    cases hx : p x
    · have hl' : l ≠ [] := by
        rintro rfl
        simp [hx] at hl
      obtain ⟨z, t, hb, hz⟩ := exists_foataShift_eq_cons hl' (forall_mem_getLast?_of_cons hl)
      have hzl : z ∈ l := (foataShift_perm p l).subset (hb ▸ List.mem_cons_self)
      rw [hb] at ih
      rw [foataShift_cons_of_neg_cons hx hb, List.filter_cons_of_neg (by simp [hq z
        (List.mem_cons_of_mem _ hzl), hz]), List.filter_cons_of_pos (by simp [hq x
        List.mem_cons_self, hx]), List.filter_cons_of_pos (by simp [hq x List.mem_cons_self, hx]),
        ← ih, List.filter_cons_of_neg (by simp [hq z (List.mem_cons_of_mem _ hzl), hz])]
    · rw [foataShift_cons_of_pos hx, List.filter_cons, List.filter_cons, ih]

/-- A Foata step keeps the letters smaller than `a`, and those greater than `a`, in order. -/
theorem filter_foataShift_foataPred {γ : List α} {a : α} (ha : a ∉ γ) {q : α → Bool}
    (hq : q = (fun z => decide (z < a)) ∨ q = (fun z => decide (a < z))) :
    (foataShift (fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)) γ).filter q =
      γ.filter q := by
  have hl := foataPred_getLast ha
  have hne : ∀ z ∈ γ, decide (z < a) = !decide (a < z) := fun z hz => by
    have : z ≠ a := fun e => ha (e ▸ hz)
    rcases lt_or_gt_of_ne this with h | h <;> simp [h, h.not_gt]
  by_cases h : a < γ.getLastD a
  · have hp : (fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)) =
        fun x => decide (a < x) := by
      simp only [if_pos h]
    rw [hp] at hl ⊢
    rcases hq with rfl | rfl
    · exact filter_foataShift_of_eq_not hl hne
    · exact filter_foataShift_of_eq hl fun _ _ => rfl
  · have hp : (fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)) =
        fun x => decide (x < a) := by
      simp only [if_neg h]
    rw [hp] at hl ⊢
    rcases hq with rfl | rfl
    · exact filter_foataShift_of_eq hl fun _ _ => rfl
    · exact filter_foataShift_of_eq_not hl fun z hz => by rw [hne z hz, Bool.not_not]

/-- For a permutation, the word definition of the inverse descent set agrees with `D(w⁻¹)`. -/
@[enumerative_combinatorics "lem_1_4_p44_inverse_descent_perm"]
theorem invDescentSetWord_perm (w : Equiv.Perm (Fin n)) :
    invDescentSetWord ⇑w = invDescentSet w := by
  have hcard : ∀ v : Fin n, #{r | w r < v} = v := fun v => by
    rw [Finset.card_equiv w (t := Finset.Iio v) (fun r => by simp), Fin.card_Iio]
  ext k
  simp only [invDescentSetWord, invDescentSet, descentSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists, hcard]
  constructor
  · rintro ⟨p, q, ⟨hqp, hlt, hcov⟩, rfl⟩
    refine ⟨w p, ⟨w q, ?_, by simpa using hqp⟩, rfl⟩
    have hcov' : ∀ s : Fin n, ¬ (w p < s ∧ s < w q) := fun s => by
      simpa using hcov (w⁻¹ s)
    rw [Fin.lt_def] at hlt
    by_contra hne
    exact hcov' ⟨(w p : ℕ) + 1, by omega⟩ ⟨by simp [Fin.lt_def], by simp [Fin.lt_def]; omega⟩
  · rintro ⟨i, ⟨j, hji, hlt⟩, rfl⟩
    have hi : w (w⁻¹ i) = i := by simp
    have hj : w (w⁻¹ j) = j := by simp
    refine ⟨w⁻¹ i, w⁻¹ j, ⟨hlt, ?_, fun r => ?_⟩, by rw [hi]⟩
    · rw [hi, hj, Fin.lt_def]
      omega
    · rw [hi, hj, Fin.lt_def, Fin.lt_def]
      omega

/-- One Foata step preserves the inverse descent set: if `γ` is a rearrangement of a word `η` of
distinct letters with `ID(γ) = ID(η)`, and `a` is a new letter, then
`ID(foataStep γ a) = ID(η a)`. -/
@[enumerative_combinatorics "lem_1_4_p44_foata_step_inverse_descent"]
theorem invDescentSetWord_foataStep (γ η : List α) (a : α) (_hη : η.Nodup) (ha : a ∉ η)
    (hperm : γ.Perm η) (hID : invDescentSetWord γ.get = invDescentSetWord η.get) :
    invDescentSetWord (foataStep γ a).get = invDescentSetWord (η ++ [a]).get := by
  have haγ : a ∉ γ := fun h => ha (hperm.subset h)
  rw [foataStep_eq_foataShift]
  set B := foataShift (fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)) γ
  have hB : B.Perm η := (foataShift_perm _ γ).trans hperm
  have haB : a ∉ B := fun h => ha (hB.subset h)
  refine invDescentSetWord_eq_of_perm (hB.append_right [a]) fun x y hx hy hxy hc => ?_
  rw [pair_sublist_append_singleton, pair_sublist_append_singleton]
  by_cases hya : y = a
  · subst hya
    simp only [hxy.ne, false_and, or_false]
    exact iff_of_false (fun h => haB (h.subset (by simp))) (fun h => ha (h.subset (by simp)))
  by_cases hxa : x = a
  · subst hxa
    simp only [true_and]
    rw [hB.mem_iff]
    exact or_congr (iff_of_false (fun h => haB (h.subset (by simp)))
      (fun h => ha (h.subset (by simp)))) Iff.rfl
  simp only [hxa, false_and, or_false]
  have hx' : x ∈ η := by simpa [hxa, hB.mem_iff] using hx
  have hy' : y ∈ η := by simpa [hya, hB.mem_iff] using hy
  have hcη : ∀ z ∈ η, ¬ (x < z ∧ z < y) := fun z hz => hc z (by simp [hB.mem_iff, hz])
  have hside : (x < a ∧ y < a) ∨ (a < x ∧ a < y) := by
    have := hc a (by simp)
    rcases lt_or_gt_of_ne hya with h | h
    · exact Or.inl ⟨hxy.trans h, h⟩
    · exact Or.inr ⟨lt_of_le_of_ne (not_lt.1 fun h' => this ⟨h', h⟩) (Ne.symm hxa), h⟩
  have key : ∀ q : α → Bool, (q = (fun z => decide (z < a)) ∨ q = (fun z => decide (a < z))) →
      q x = true → q y = true → ([y, x] <+ B ↔ [y, x] <+ η) := by
    intro q hq hqx hqy
    rw [← pair_sublist_filter_iff hqx hqy, filter_foataShift_foataPred haγ hq,
      pair_sublist_filter_iff hqx hqy]
    exact pair_sublist_iff_of_invDescentSetWord_eq hperm hID hx' hy' hxy hcη
  rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key _ (Or.inl rfl) (by simpa using h1) (by simpa using h2)
  · exact key _ (Or.inr rfl) (by simpa using h1) (by simpa using h2)

/-- The Foata map preserves the inverse descent set of a list of distinct letters. -/
theorem invDescentSetWord_foataList {l : List α} (hl : l.Nodup) :
    invDescentSetWord (foataList l).get = invDescentSetWord l.get := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    obtain ⟨hn, -, hdisj⟩ := List.nodup_append.1 hl
    rw [foataList_append_singleton]
    exact invDescentSetWord_foataStep _ _ a hn
      (fun h => hdisj a h a (List.mem_singleton_self a) rfl) (foataList_perm l) (ih hn)

/-- Theorem 1.4.8: the Foata map preserves the inverse descent set, `ID(ϕ(w)) = ID(w)`. -/
@[enumerative_combinatorics "thm_1_4_8"]
theorem invDescentSet_foata (w v : Equiv.Perm (Fin n)) (hv : ⇑v = foataWord ⇑w) :
    invDescentSet v = invDescentSet w := by
  rw [← invDescentSetWord_perm, ← invDescentSetWord_perm, hv, foataWord_eq_get_comp,
    stat_comp_finCast (fun w => invDescentSetWord w)]
  conv_rhs => rw [eq_get_ofFn_comp ⇑w]
  rw [stat_comp_finCast (fun w => invDescentSetWord w)]
  exact invDescentSetWord_foataList (List.nodup_ofFn.2 w.injective)

/-- Corollary 1.4.9, third pair: `(maj, imaj)` have a symmetric joint distribution on `𝔖_n`. -/
@[enumerative_combinatorics "cor_1_4_9c"]
theorem hasSymmJointDistrib_maj_imaj (n : ℕ) :
    HasSymmJointDistrib (fun w : Equiv.Perm (Fin n) => maj ⇑w) imaj := by
  intro j k
  refine Finset.card_equiv (Equiv.inv (Equiv.Perm (Fin n))) fun w => ?_
  rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
  simp only [Equiv.inv_apply, imaj, inv_inv]
  exact and_comm

/-- Corollary 1.4.9, second pair: `(inv, imaj)` have a symmetric joint distribution on `𝔖_n`. -/
@[enumerative_combinatorics "cor_1_4_9b"]
theorem hasSymmJointDistrib_numInversions_imaj (n : ℕ) :
    HasSymmJointDistrib (fun w : Equiv.Perm (Fin n) => numInversions ⇑w) imaj := by
  obtain ⟨e, he⟩ := exists_equiv_foataWord n
  have hinv : ∀ w, numInversions ⇑(e w) = maj ⇑w := fun w => by
    rw [he, maj_eq_numInversions_foataWord _ w.injective]
  have himaj : ∀ w, imaj (e w) = imaj w := fun w => by
    change ∑ i ∈ invDescentSet (e w), i = ∑ i ∈ invDescentSet w, i
    rw [invDescentSet_foata w (e w) (he w)]
  have key : ∀ j k, #{w : Equiv.Perm (Fin n) | numInversions ⇑w = j ∧ imaj w = k} =
      #{w : Equiv.Perm (Fin n) | maj ⇑w = j ∧ imaj w = k} := fun j k =>
    (Finset.card_equiv e fun w => by simp [hinv w, himaj w]).symm
  intro j k
  simp only
  rw [key, hasSymmJointDistrib_maj_imaj n j k, key]

/-- Corollary 1.4.9, first pair: `(inv, maj)` have a symmetric joint distribution on `𝔖_n`. -/
@[enumerative_combinatorics "cor_1_4_9a"]
theorem hasSymmJointDistrib_numInversions_maj (n : ℕ) :
    HasSymmJointDistrib (fun w : Equiv.Perm (Fin n) => numInversions ⇑w)
      (fun w => maj ⇑w) := by
  have key : ∀ j k, #{w : Equiv.Perm (Fin n) | numInversions ⇑w = j ∧ maj ⇑w = k} =
      #{w : Equiv.Perm (Fin n) | numInversions ⇑w = j ∧ imaj w = k} := fun j k =>
    Finset.card_equiv (Equiv.inv (Equiv.Perm (Fin n))) fun w => by
      rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
      simp only [Equiv.inv_apply, imaj, inv_inv, numInversions_inv]
  intro j k
  simp only
  rw [key, hasSymmJointDistrib_numInversions_imaj n j k, key]

end EnumerativeCombinatorics
