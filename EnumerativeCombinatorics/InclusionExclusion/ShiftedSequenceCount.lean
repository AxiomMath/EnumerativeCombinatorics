/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.Star
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring

/-!
# Counting nondecreasing sequences with a given multiset of shifts (Section 2.4)

The combinatorial core of Theorem 2.4.4 of Stanley, *Enumerative Combinatorics* Vol. 1. For a
nondecreasing sequence `e = (e_0, …, e_{t-1})` of natural numbers write `s_j = e_j - j`; then
`e` is nondecreasing exactly when `s_{j+1} ≥ s_j - 1`. Fix `b` with `s_0(b) = 0` and
`s_j(b) < 0` for `j ≥ 1`, and let `a_i` be the number of `j` with `s_j(b) = -i`. The nondecreasing
`e` of length `t` whose multiset of shifts equals that of `b` correspond to the arrangements of
that multiset starting with `0` in which each step goes down by at most one; inserting the
`a_{i+1}` copies of `-(i+1)` in runs right after the `a_i` copies of `-i` gives `((a_i, a_{i+1}))`
choices at each level.

## Main definitions

* `insertRuns q w r`: insert a run of `r[i]` copies of `q` after the `i`-th `q + 1` of `w`.
* `splitRuns q L`: the inverse decomposition, removing every `q` from `L`.
* `shiftList k e`: the shift sequence `(e_j - (j + k))_j`.

## Main results

* `ncard_isChain_coe_eq`: the words with letters from a multiset `M ⊆ [-D, 0]`, starting at `0`,
  whose steps go down by at most one, number `∏_{i < D} ((M(-i), M(-(i+1))))`.
* `ncard_pairwise_eq_ncard_isChain`: `e ↦ (e_j - j)_j` matches nondecreasing sequences with such
  words.
* `ncard_pairwise_shift_multiset_eq`: the count needed for Theorem 2.4.4.

## Implementation notes

The word count is proved by induction on the depth `D`: removing the letters `-D` from a word
leaves a word of the same kind, and the letters `-D` sit in runs right after the letters
`-(D - 1)`, so the run lengths form a composition of `M(-D)` into `M(-(D - 1))` parts, counted
by `Sym.equivNatSumOfFintype`. Nondecreasing sequences are encoded through `List.IsChain` with the
relation `x ≤ y + 1` on their shifts, starting from the virtual letter `1`.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 1][stanley2012], Theorem 2.4.4.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Inserting and removing runs of the bottom value -/

/-- `insertRuns q w r` inserts, right after the `i`-th occurrence of `q + 1` in `w`, a run of
`r[i]` copies of `q` (missing entries of `r` count as `0`). -/
def insertRuns (q : ℤ) : List ℤ → List ℕ → List ℤ
  | [], _ => []
  | x :: w, r =>
    if x = q + 1 then x :: (List.replicate (r.headD 0) q ++ insertRuns q w r.tail)
    else x :: insertRuns q w r

/-- `splitRuns q L = (w, n, r)` removes every `q` from `L`: `w` is what is left, `n` is the
length of the initial run of `q`'s, and `r[i]` is the length of the run of `q`'s right after the
`i`-th occurrence of `q + 1` in `L`. -/
def splitRuns (q : ℤ) : List ℤ → List ℤ × ℕ × List ℕ
  | [] => ([], 0, [])
  | x :: L =>
    if x = q then ((splitRuns q L).1, (splitRuns q L).2.1 + 1, (splitRuns q L).2.2)
    else if x = q + 1 then (x :: (splitRuns q L).1, 0, (splitRuns q L).2.1 :: (splitRuns q L).2.2)
    else (x :: (splitRuns q L).1, 0, (splitRuns q L).2.2)

/-- Every letter of `insertRuns q w r` is a letter of `w` or equal to `q`. -/
theorem mem_or_eq_of_mem_insertRuns {q y : ℤ} {w : List ℤ} {r : List ℕ}
    (h : y ∈ insertRuns q w r) : y ∈ w ∨ y = q := by
  induction w generalizing r with
  | nil => simp [insertRuns] at h
  | cons x w ih =>
    unfold insertRuns at h
    split_ifs at h with hx
    · simp only [List.mem_cons, List.mem_append, List.mem_replicate] at h
      rcases h with h | ⟨-, h⟩ | h
      · simp [h]
      · exact Or.inr h
      · rcases ih h with h | h <;> simp [h]
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · simp [h]
      · rcases ih h with h | h <;> simp [h]

/-- If `r` has one entry for each occurrence of `q + 1` in `w`, then as a multiset
`insertRuns q w r` is `w` together with `r.sum` copies of `q`. -/
theorem coe_insertRuns (q : ℤ) (w : List ℤ) (r : List ℕ) (hr : r.length = w.count (q + 1)) :
    (insertRuns q w r : Multiset ℤ) = w + Multiset.replicate r.sum q := by
  induction w generalizing r with
  | nil =>
    simp only [List.count_nil, List.length_eq_zero_iff] at hr
    simp [hr, insertRuns]
  | cons x w ih =>
    by_cases hx : x = q + 1
    · subst hx
      obtain _ | ⟨a, r⟩ := r
      · simp at hr
      · simp only [List.length_cons, List.count_cons_self, Nat.add_right_cancel_iff] at hr
        simp only [insertRuns, ↓reduceIte, List.headD_cons, List.tail_cons, List.sum_cons]
        rw [← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.coe_add, ih r hr,
          Multiset.coe_replicate, Multiset.replicate_add, Multiset.cons_add, add_left_comm]
    · rw [List.count_cons_of_ne hx] at hr
      simp only [insertRuns, if_neg hx]
      rw [← Multiset.cons_coe, ← Multiset.cons_coe, ih r hr, Multiset.cons_add]

/-- Prepending `k` copies of `q` to `L` adds `k` to the initial run length computed by
`splitRuns q` and leaves the other components unchanged. -/
theorem splitRuns_replicate_append (q : ℤ) (k : ℕ) (L : List ℤ) :
    splitRuns q (List.replicate k q ++ L) =
      ((splitRuns q L).1, (splitRuns q L).2.1 + k, (splitRuns q L).2.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, splitRuns, if_pos rfl, ih]
    simp [add_assoc]

/-- If `q ∉ w` and `r` has one entry for each occurrence of `q + 1` in `w`, then `splitRuns q`
recovers `(w, 0, r)` from `insertRuns q w r`. -/
theorem splitRuns_insertRuns {q : ℤ} {w : List ℤ} {r : List ℕ} (hq : q ∉ w)
    (hr : r.length = w.count (q + 1)) : splitRuns q (insertRuns q w r) = (w, 0, r) := by
  induction w generalizing r with
  | nil =>
    simp only [List.count_nil, List.length_eq_zero_iff] at hr
    simp [hr, insertRuns, splitRuns]
  | cons x w ih =>
    have hxq : x ≠ q := fun h => hq (h ▸ List.mem_cons_self ..)
    have hq' : q ∉ w := fun h => hq (List.mem_cons_of_mem _ h)
    by_cases hx : x = q + 1
    · subst hx
      obtain _ | ⟨a, r⟩ := r
      · simp at hr
      · simp only [List.length_cons, List.count_cons_self, Nat.add_right_cancel_iff] at hr
        simp only [insertRuns, ↓reduceIte, List.headD_cons, List.tail_cons]
        rw [splitRuns, if_neg hxq, if_pos rfl, splitRuns_replicate_append, ih hq' hr]
        simp
    · rw [List.count_cons_of_ne hx] at hr
      simp only [insertRuns, if_neg hx]
      rw [splitRuns, if_neg hxq, if_neg hx, ih hq' hr]

/-- The word left by `splitRuns q L` does not contain `q`, and the list of run lengths has one
entry for each occurrence of `q + 1` in that word. -/
theorem splitRuns_spec (q : ℤ) (L : List ℤ) :
    q ∉ (splitRuns q L).1 ∧ (splitRuns q L).2.2.length = (splitRuns q L).1.count (q + 1) := by
  induction L with
  | nil => simp [splitRuns]
  | cons x L ih =>
    by_cases hxq : x = q
    · rw [splitRuns, if_pos hxq]
      exact ih
    · by_cases hx : x = q + 1
      · rw [splitRuns, if_neg hxq, if_pos hx]
        subst hx
        simp only [List.mem_cons, not_or, List.length_cons, List.count_cons_self]
        exact ⟨⟨Ne.symm hxq, ih.1⟩, by rw [ih.2]⟩
      · rw [splitRuns, if_neg hxq, if_neg hx]
        simp only [List.mem_cons, not_or]
        refine ⟨⟨Ne.symm hxq, ih.1⟩, ?_⟩
        rw [List.count_cons_of_ne hx, ih.2]

/-! ### Words whose steps go down by at most one -/

/-- If `(q + 1) :: L` goes down by at most one at each step and `c ≤ q + 1`, then so does
`c :: (List.replicate k q ++ L)`. -/
theorem isChain_replicate_append {q c : ℤ} {L : List ℤ} (k : ℕ) (hc : c ≤ q + 1)
    (hL : List.IsChain (fun x y : ℤ => x ≤ y + 1) ((q + 1) :: L)) :
    List.IsChain (fun x y : ℤ => x ≤ y + 1) (c :: (List.replicate k q ++ L)) := by
  induction k generalizing c with
  | zero => exact hL.imp_head fun h => by omega
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.isChain_cons_cons]
    exact ⟨hc, ih (by omega)⟩

/-- If `c :: w` goes down by at most one at each step, then so does `c :: insertRuns q w r`. -/
theorem isChain_insertRuns {q c : ℤ} {w : List ℤ} (r : List ℕ)
    (h : List.IsChain (fun x y : ℤ => x ≤ y + 1) (c :: w)) :
    List.IsChain (fun x y : ℤ => x ≤ y + 1) (c :: insertRuns q w r) := by
  induction w generalizing c r with
  | nil => simp [insertRuns]
  | cons x w ih =>
    rw [List.isChain_cons_cons] at h
    unfold insertRuns
    split_ifs with hx
    · subst hx
      rw [List.isChain_cons_cons]
      exact ⟨h.1, isChain_replicate_append _ le_rfl (ih _ h.2)⟩
    · rw [List.isChain_cons_cons]
      exact ⟨h.1, ih _ h.2⟩

/-- If every letter of `L` is at least `q` and `L` goes down by at most one at each step, then so
does `(q + 1) :: L`. -/
theorem isChain_cons_of_le {q : ℤ} {L : List ℤ} (hq : ∀ y ∈ L, q ≤ y)
    (h : List.IsChain (fun x y : ℤ => x ≤ y + 1) L) :
    List.IsChain (fun x y : ℤ => x ≤ y + 1) ((q + 1) :: L) := by
  cases L with
  | nil => exact List.isChain_singleton _
  | cons y L =>
    rw [List.isChain_cons_cons]
    exact ⟨by have := hq y List.mem_cons_self; omega, h⟩

/-- If every letter of `w` is at least `q` and `c :: insertRuns q w r` goes down by at most one at
each step, then so does `c :: w`. -/
theorem isChain_of_isChain_insertRuns {q c : ℤ} {w : List ℤ} {r : List ℕ}
    (hw : ∀ y ∈ w, q ≤ y) (h : List.IsChain (fun x y : ℤ => x ≤ y + 1) (c :: insertRuns q w r)) :
    List.IsChain (fun x y : ℤ => x ≤ y + 1) (c :: w) := by
  induction w generalizing c r with
  | nil => exact List.isChain_singleton _
  | cons x w ih =>
    have hw' : ∀ y ∈ w, q ≤ y := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    unfold insertRuns at h
    split_ifs at h with hx
    · rw [List.isChain_cons_cons] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 : List.IsChain (fun x y : ℤ => x ≤ y + 1) (insertRuns q w r.tail) :=
        List.IsChain.right_of_append (l₁ := [x] ++ List.replicate (r.headD 0) q)
          (by simpa using h.2)
      have h3 := isChain_cons_of_le (fun y hy => by
        rcases mem_or_eq_of_mem_insertRuns hy with hy | rfl
        exacts [hw' y hy, le_rfl]) h2
      subst hx
      exact ih hw' h3
    · rw [List.isChain_cons_cons] at h ⊢
      exact ⟨h.1, ih hw' h.2⟩

/-- A word `L` with letters at least `q` that goes down by at most one at each step is the initial
run of `q`'s computed by `splitRuns q L` followed by `insertRuns q` applied to the remaining
components of `splitRuns q L`. -/
theorem eq_insertRuns_splitRuns {q : ℤ} {L : List ℤ} (hq : ∀ y ∈ L, q ≤ y)
    (hL : List.IsChain (fun x y : ℤ => x ≤ y + 1) L) :
    L = List.replicate (splitRuns q L).2.1 q ++
      insertRuns q (splitRuns q L).1 (splitRuns q L).2.2 := by
  induction L with
  | nil => simp [splitRuns, insertRuns]
  | cons x L ih =>
    have ih := ih (fun y hy => hq y (List.mem_cons_of_mem _ hy)) hL.tail
    by_cases hxq : x = q
    · subst hxq
      rw [splitRuns, if_pos rfl, List.replicate_succ, List.cons_append, ← ih]
    · by_cases hx : x = q + 1
      · rw [splitRuns, if_neg hxq, if_pos hx]
        simp only [List.replicate_zero, List.nil_append, insertRuns, if_pos hx, List.headD_cons,
          List.tail_cons]
        rw [← ih]
      · rw [splitRuns, if_neg hxq, if_neg hx]
        simp only [List.replicate_zero, List.nil_append, insertRuns, if_neg hx]
        have h0 : (splitRuns q L).2.1 = 0 := by
          by_contra hne
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
          rw [hm, List.replicate_succ, List.cons_append] at ih
          rw [ih, List.isChain_cons_cons] at hL
          have := hq x List.mem_cons_self
          have := hL.1
          omega
        rw [h0, List.replicate_zero, List.nil_append] at ih
        rw [← ih]

/-! ### Compositions -/

/-- The lists of `k` natural numbers with sum `n` number `((k, n))`. -/
theorem ncard_length_sum_eq (k n : ℕ) :
    {r : List ℕ | r.length = k ∧ r.sum = n}.ncard = k.multichoose n := by
  have hset : {r : List ℕ | r.length = k ∧ r.sum = n} =
      Set.range fun P : {P : Fin k → ℕ // ∑ i, P i = n} => List.ofFn P.1 := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun i => r[i], by simp [← List.sum_ofFn], List.ofFn_getElem⟩
    · rintro ⟨P, hP, rfl⟩
      simp [List.sum_ofFn, hP]
  rw [hset, Set.ncard_range_of_injective, ← Nat.card_congr (Sym.equivNatSumOfFintype (Fin k) n),
    Sym.natCard_sym_eq_multichoose, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro P Q h
  exact Subtype.ext (List.ofFn_injective h)

/-! ### Counting the words level by level -/

/-- If a word with letters at least `q` that goes down by at most one at each step follows a letter
`c > q + 1`, then it does not start with a run of `q`'s. -/
theorem splitRuns_snd_fst_eq_zero {q c : ℤ} {L : List ℤ} (hq : ∀ y ∈ L, q ≤ y)
    (hL : List.IsChain (fun x y : ℤ => x ≤ y + 1) (c :: L)) (hc : q + 1 < c) :
    (splitRuns q L).2.1 = 0 := by
  have he := eq_insertRuns_splitRuns hq hL.tail
  by_contra hne
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  rw [hm, List.replicate_succ, List.cons_append] at he
  rw [he, List.isChain_cons_cons] at hL
  have := hL.1
  omega

private theorem count_add_one_of_coe_eq_filter {q : ℤ} {M : Multiset ℤ} {w : List ℤ}
    (hw : (w : Multiset ℤ) = M.filter (· ≠ q)) : w.count (q + 1) = M.count (q + 1) := by
  rw [← Multiset.coe_count, hw, Multiset.count_filter_of_pos (by omega)]

/-- For `q < 0` and a multiset `M` of letters at least `q`, the words with letters `M` that start
at `0` and go down by at most one at each step are obtained by inserting runs of `q`'s into the
corresponding words with letters `M` minus its `q`'s. -/
theorem setOf_isChain_coe_eq_image_insertRuns {q : ℤ} (hq : q < 0) {M : Multiset ℤ}
    (hge : ∀ x ∈ M, q ≤ x) :
    {w : List ℤ | List.IsChain (fun x y : ℤ => x ≤ y + 1) (1 :: w) ∧ (w : Multiset ℤ) = M} =
      (fun x : List ℤ × List ℕ => insertRuns q x.1 x.2) ''
        ({w : List ℤ | List.IsChain (fun x y : ℤ => x ≤ y + 1) (1 :: w) ∧
            (w : Multiset ℤ) = M.filter (· ≠ q)} ×ˢ
          {r : List ℕ | r.length = M.count (q + 1) ∧ r.sum = M.count q}) := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨hc, hw⟩
    have hqw : ∀ y ∈ w, q ≤ y := fun y hy => hge y (hw ▸ Multiset.mem_coe.2 hy)
    have he := eq_insertRuns_splitRuns hqw hc.tail
    rw [splitRuns_snd_fst_eq_zero hqw hc (by omega), List.replicate_zero,
      List.nil_append] at he
    obtain ⟨hs1, hs2⟩ := splitRuns_spec q w
    have hcoe := coe_insertRuns q _ _ hs2
    rw [← he, hw] at hcoe
    refine ⟨(splitRuns q w).1, (splitRuns q w).2.2, ⟨⟨?_, ?_⟩, ?_, ?_⟩, he.symm⟩
    · refine isChain_of_isChain_insertRuns (r := (splitRuns q w).2.2) (fun y hy => ?_)
        (he ▸ hc)
      exact hge y (hcoe ▸ Multiset.mem_add.2 (Or.inl (Multiset.mem_coe.2 hy)))
    · rw [hcoe, Multiset.filter_add, Multiset.filter_eq_self.2
        (fun a ha => by rintro rfl; exact hs1 (Multiset.mem_coe.1 ha)),
        Multiset.filter_eq_nil.2 (fun a ha => by simp [Multiset.eq_of_mem_replicate ha]),
        add_zero]
    · rw [hs2, hcoe, Multiset.count_add, Multiset.count_replicate, if_neg (by omega),
        add_zero, Multiset.coe_count]
    · rw [hcoe, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero.2 (fun h => hs1 (Multiset.mem_coe.1 h)), zero_add]
  · rintro ⟨w0, r, ⟨⟨hc, hw0⟩, hl, hs⟩, rfl⟩
    refine ⟨isChain_insertRuns r hc, ?_⟩
    rw [coe_insertRuns q w0 r (by rw [hl, count_add_one_of_coe_eq_filter hw0]), hw0, hs,
      ← Multiset.filter_eq']
    exact (add_comm _ _).trans (Multiset.filter_add_not (· = q) M)

/-- Inserting runs of `q`'s is injective on the words with letters `M` minus its `q`'s, paired with
the lists of run lengths of the right length and sum. -/
theorem injOn_insertRuns {q : ℤ} {M : Multiset ℤ} :
    Set.InjOn (fun x : List ℤ × List ℕ => insertRuns q x.1 x.2)
      ({w : List ℤ | List.IsChain (fun x y : ℤ => x ≤ y + 1) (1 :: w) ∧
          (w : Multiset ℤ) = M.filter (· ≠ q)} ×ˢ
        {r : List ℕ | r.length = M.count (q + 1) ∧ r.sum = M.count q}) := by
  have hnot : ∀ w : List ℤ, (w : Multiset ℤ) = M.filter (· ≠ q) → q ∉ w := fun w hw hqw => by
    have := Multiset.mem_coe.2 hqw
    rw [hw, Multiset.mem_filter] at this
    exact this.2 rfl
  rintro ⟨w1, r1⟩ ⟨⟨-, h1⟩, l1, -⟩ ⟨w2, r2⟩ ⟨⟨-, h2⟩, l2, -⟩ heq
  have e1 := splitRuns_insertRuns (hnot w1 h1) (l1.trans (count_add_one_of_coe_eq_filter h1).symm)
  have e2 := splitRuns_insertRuns (hnot w2 h2) (l2.trans (count_add_one_of_coe_eq_filter h2).symm)
  have := (e1.symm.trans (congrArg (splitRuns q) heq)).trans e2
  simp only [Prod.mk.injEq, true_and] at this
  exact Prod.ext this.1 this.2

/-- The words with letters from a multiset `M ⊆ [-D, 0]` that start at `0` and in which each step
goes down by at most one are counted by `∏_{i < D} ((M(-i), M(-(i+1))))`, where `M(x)` is the
multiplicity of `x` in `M`. -/
theorem ncard_isChain_coe_eq (D : ℕ) (M : Multiset ℤ) (hM : ∀ x ∈ M, -(D : ℤ) ≤ x ∧ x ≤ 0) :
    {w : List ℤ | List.IsChain (fun x y : ℤ => x ≤ y + 1) (1 :: w) ∧ (w : Multiset ℤ) = M}.ncard =
      ∏ i ∈ range D, Nat.multichoose (M.count (-(i : ℤ))) (M.count (-((i + 1 : ℕ) : ℤ))) := by
  induction D generalizing M with
  | zero =>
    have hM0 : M = Multiset.replicate (Multiset.card M) 0 :=
      Multiset.eq_replicate.2 ⟨rfl, fun x hx => by have := hM x hx; push_cast at this; omega⟩
    rw [range_zero, prod_empty, Set.ncard_eq_one]
    refine ⟨List.replicate (Multiset.card M) 0, ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hw⟩
      refine List.eq_replicate_iff.2 ⟨by rw [← Multiset.coe_card, hw], fun y hy => ?_⟩
      have := hM y (hw ▸ Multiset.mem_coe.2 hy)
      push_cast at this
      omega
    · rintro rfl
      refine ⟨?_, by rw [Multiset.coe_replicate, ← hM0]⟩
      simpa using isChain_replicate_append (q := 0) (c := 1) (L := []) (Multiset.card M) le_rfl
        (List.isChain_singleton _)
  | succ p ih =>
    set q : ℤ := -((p + 1 : ℕ) : ℤ) with hq
    have hqp : q + 1 = -(p : ℤ) := by omega
    have hM' : ∀ x ∈ M.filter (· ≠ q), -(p : ℤ) ≤ x ∧ x ≤ 0 := by
      intro x hx
      rw [Multiset.mem_filter] at hx
      have := hM x hx.1
      omega
    have hcount : ∀ i ≤ p, (M.filter (· ≠ q)).count (-(i : ℤ)) = M.count (-(i : ℤ)) :=
      fun i hi => Multiset.count_filter_of_pos (by omega)
    rw [setOf_isChain_coe_eq_image_insertRuns (q := q) (by omega)
        (fun x hx => by have := hM x hx; omega), injOn_insertRuns.ncard_image, Set.ncard_prod,
      ih _ hM', ncard_length_sum_eq, prod_range_succ, hqp]
    congr 1
    exact prod_congr rfl fun i hi => by
      rw [hcount i (mem_range.1 hi).le, hcount (i + 1) (mem_range.1 hi)]

/-! ### Shift sequences -/

/-- `shiftList k e` is the list `(e_j - (j + k))_j`. -/
def shiftList : ℤ → List ℕ → List ℤ
  | _, [] => []
  | k, x :: e => ((x : ℤ) - k) :: shiftList (k + 1) e

/-- `unshiftList k w` is the list `(w_j + j + k)_j`, truncated at `0`; it is a right inverse
of `shiftList k` on words `w` such that `c :: w` goes down by at most one at each step, for some
`c` with `1 ≤ c + k` (see `shiftList_unshiftList`). -/
def unshiftList : ℤ → List ℤ → List ℕ
  | _, [] => []
  | k, y :: w => (y + k).toNat :: unshiftList (k + 1) w

/-- The list `(e_j - (j + k))_j` is `shiftList k e`. -/
theorem ofFn_eq_shiftList (e : List ℕ) (k : ℤ) :
    List.ofFn (fun i : Fin e.length => (e.get i : ℤ) - (i + k)) = shiftList k e := by
  induction e generalizing k with
  | nil => simp [shiftList]
  | cons x e ih =>
    rw [List.ofFn_succ, shiftList, ← ih (k + 1)]
    congr 1
    · simp
    · congr 1
      funext i
      simp only [List.get_eq_getElem, List.length_cons, Fin.val_succ, List.getElem_cons_succ]
      push_cast
      ring

/-- `shiftList k` is injective. -/
theorem shiftList_injective (k : ℤ) : Function.Injective (shiftList k) := by
  intro e₁ e₂ h
  induction e₁ generalizing e₂ k with
  | nil => cases e₂ <;> simp_all [shiftList]
  | cons x e₁ ih =>
    cases e₂ with
    | nil => simp [shiftList] at h
    | cons y e₂ =>
      simp only [shiftList, List.cons.injEq, sub_left_inj, Nat.cast_inj] at h
      rw [h.1, ih (k + 1) h.2]

/-- `shiftList k e` has the same length as `e`. -/
theorem length_shiftList (k : ℤ) (e : List ℕ) : (shiftList k e).length = e.length := by
  induction e generalizing k with
  | nil => rfl
  | cons x e ih => simp [shiftList, ih]

/-- The list `a :: e` is nondecreasing if and only if `(a - k + 1) :: shiftList k e` goes down by
at most one at each step. -/
theorem isChain_le_iff_isChain_shiftList (a : ℕ) (k : ℤ) (e : List ℕ) :
    List.IsChain (· ≤ ·) (a :: e) ↔
      List.IsChain (fun x y : ℤ => x ≤ y + 1) (((a : ℤ) - k + 1) :: shiftList k e) := by
  induction e generalizing a k with
  | nil => simp [shiftList]
  | cons x e ih =>
    rw [shiftList, List.isChain_cons_cons, List.isChain_cons_cons, ih x (k + 1),
      show (x : ℤ) - (k + 1) + 1 = x - k by ring]
    exact and_congr_left' (by omega)

/-- If `c :: w` goes down by at most one at each step and `1 ≤ c + k`, then
`shiftList k (unshiftList k w) = w`. -/
theorem shiftList_unshiftList {c k : ℤ} {w : List ℤ}
    (h : List.IsChain (fun x y : ℤ => x ≤ y + 1) (c :: w)) (hck : 1 ≤ c + k) :
    shiftList k (unshiftList k w) = w := by
  induction w generalizing c k with
  | nil => rfl
  | cons y w ih =>
    rw [List.isChain_cons_cons] at h
    rw [unshiftList, shiftList, ih h.2 (by omega), Int.toNat_of_nonneg (by omega)]
    simp

/-- Nondecreasing sequences of natural numbers correspond, through `e ↦ (e_j - j)_j`, to words
starting at a nonnegative letter whose steps go down by at most one. -/
theorem ncard_pairwise_eq_ncard_isChain (n : ℕ) (M : Multiset ℤ) (hM : Multiset.card M = n) :
    Set.ncard {e : List ℕ | e.length = n ∧ e.Pairwise (· ≤ ·) ∧
        (List.ofFn fun i : Fin e.length => (e.get i : ℤ) - i : Multiset ℤ) = M} =
      {w : List ℤ | List.IsChain (fun x y : ℤ => x ≤ y + 1) (1 :: w) ∧
        (w : Multiset ℤ) = M}.ncard := by
  have hof : ∀ e : List ℕ, (List.ofFn fun i : Fin e.length => (e.get i : ℤ) - i) =
      shiftList 0 e := fun e => by simpa using ofFn_eq_shiftList e 0
  simp_rw [hof]
  rw [← Set.ncard_image_of_injective _ (shiftList_injective 0)]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, ⟨-, hp, hm⟩, rfl⟩
    refine ⟨?_, hm⟩
    simpa using (isChain_le_iff_isChain_shiftList 0 0 e).1
      (List.isChain_cons.2 ⟨fun y _ => Nat.zero_le y, List.isChain_iff_pairwise.2 hp⟩)
  · rintro ⟨hc, hm⟩
    have hsu := shiftList_unshiftList hc (by norm_num : (1 : ℤ) ≤ 1 + 0)
    refine ⟨unshiftList 0 w, ⟨?_, ?_, by rw [hsu, hm]⟩, hsu⟩
    · rw [← length_shiftList 0, hsu, ← hM, ← hm, Multiset.coe_card]
    · have := (isChain_le_iff_isChain_shiftList 0 0 (unshiftList 0 w)).2 (by simpa [hsu] using hc)
      exact List.isChain_iff_pairwise.1 this.tail

/-- The multiplicity of `a` in the multiset of values of `f : Fin n → ℤ` is the number of `j` with
`f j = a`. -/
theorem count_coe_ofFn {n : ℕ} (f : Fin n → ℤ) (a : ℤ) :
    Multiset.count a (List.ofFn f : Multiset ℤ) = #{j | f j = a} := by
  rw [← Fin.univ_val_map, Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  simp [eq_comm]

/-- Let `b` be a list of natural numbers with `b_0 = 0` and `b_i < i` for `1 ≤ i < t`, where
`t = b.length`. The nondecreasing lists `e` of length `t` whose multiset of shifts `(e_j - j)_j`
equals that of `b` number `∏_{1 ≤ i ≤ t} ((a_i, a_{i+1}))`, where `a_i` is the number of `j` with
`b_j - j = -i`. -/
theorem ncard_pairwise_shift_multiset_eq {b : List ℕ} (h0 : b.getD 0 0 = 0)
    (hs : ∀ i, 1 ≤ i → i < b.length → b.getD i 0 < i) :
    Set.ncard {e : List ℕ | e.length = b.length ∧ e.Pairwise (· ≤ ·) ∧
        (List.ofFn fun i : Fin e.length => (e.get i : ℤ) - i : Multiset ℤ) =
          (List.ofFn fun i : Fin b.length => (b.get i : ℤ) - i : Multiset ℤ)} =
      ∏ i ∈ Icc 1 b.length, Nat.multichoose
        #{j : Fin b.length | (b.getD j 0 : ℤ) - j = -(i : ℤ)}
        #{j : Fin b.length | (b.getD j 0 : ℤ) - j = -((i + 1 : ℕ) : ℤ)} := by
  set f : Fin b.length → ℤ := fun i => (b.get i : ℤ) - i with hf
  have hcount : ∀ a : ℤ, #{j : Fin b.length | (b.getD j 0 : ℤ) - j = a} =
      Multiset.count a (List.ofFn f : Multiset ℤ) := fun a => by
    rw [count_coe_ofFn]
    simp [hf]
  have hzero : ∀ j : Fin b.length, (j : ℕ) = 0 → f j = 0 := fun j hj => by
    have hb0 : b.get j = 0 := by
      rw [← h0, List.getD_eq_getElem _ _ (hj ▸ j.2)]
      simp [hj]
    simp only [hf]
    rw [hb0, hj]
    simp
  have hneg : ∀ j : Fin b.length, (j : ℕ) ≠ 0 → f j < 0 := fun j hj => by
    have := hs j (Nat.one_le_iff_ne_zero.2 hj) j.2
    simp only [List.getD_eq_getElem _ _ j.2] at this
    simp only [hf, List.get_eq_getElem]
    omega
  have hbound : ∀ x ∈ (List.ofFn f : Multiset ℤ), -((b.length + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ 0 := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hx)
    have hj := j.2
    refine ⟨by simp only [hf]; push_cast; omega, ?_⟩
    exact if h : (j : ℕ) = 0 then (hzero j h).le else (hneg j h).le
  have hfirst : Nat.multichoose (Multiset.count (-((0 : ℕ) : ℤ)) (List.ofFn f : Multiset ℤ))
      (Multiset.count (-((0 + 1 : ℕ) : ℤ)) (List.ofFn f : Multiset ℤ)) = 1 := by
    by_cases ht : b.length = 0
    · rw [List.eq_nil_of_length_eq_zero (by simp [ht] : (List.ofFn f).length = 0)]
      simp
    · rw [count_coe_ofFn, Finset.card_eq_one.2 ⟨⟨0, Nat.pos_of_ne_zero ht⟩, ?_⟩,
        Nat.multichoose_one]
      ext j
      simp only [Nat.cast_zero, neg_zero, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun h => Fin.ext ?_, fun h => hzero j (by simp [h])⟩
      by_contra hj
      exact (hneg j hj).ne h
  simp_rw [hcount]
  rw [ncard_pairwise_eq_ncard_isChain _ _ (by simp),
    ncard_isChain_coe_eq _ _ hbound, prod_range_succ', hfirst, mul_one,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  simp [add_comm]

end EnumerativeCombinatorics
