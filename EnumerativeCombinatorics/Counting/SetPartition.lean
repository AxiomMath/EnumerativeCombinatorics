/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Stirling numbers of the second kind and Bell numbers (Section 1.9)

Set partitions of a finite set are Mathlib's `Finpartition`. The Stirling number of the second
kind `S(n, k)` counts partitions of `[n]` into `k` blocks, and the Bell number `B(n)` counts all
partitions of `[n]`; these agree with Mathlib's recursively defined `Nat.stirlingSecond` and
`Nat.bell`. We prove the formulas (1.93)-(1.94f), count surjections, and show that the matrices of
Stirling numbers of the first and second kinds are mutually inverse (Proposition 1.9.1).

## Main definitions

* `numSetPartitions`: the number of partitions of `[n]` into `k` blocks.
* `numSetPartitionsTotal`: the number of partitions of `[n]`.

## Main results

* `card_finpartition_parts_eq_stirlingSecond`: partitions into `k` blocks are counted by
  `Nat.stirlingSecond`.
* `card_finpartition_eq_bell`: partitions are counted by `Nat.bell`.
* `stirlingSecond_eq_sum`: the explicit formula (1.94a) for `S(n, k)`.
* `egf_stirlingSecond`, `ogf_stirlingSecond`, `egf_bell`: generating functions (1.94b), (1.94c),
  (1.94f).
* `card_surjective`: the number of surjections `N → X` is `x! S(n, x)`.
* `X_pow_eq_sum_stirlingSecond_mul_descPochhammer`: `x ^ n = ∑_k S(n, k) (x)_k`.
* `sum_stirlingSecond_mul_stirlingFirstSigned`, `stirling_inversion`: Proposition 1.9.1.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

/-- `S(n, k)` as the book defines it: the number of partitions of `[n]` into `k` blocks. -/
@[enumerative_combinatorics "def_1_9_p81_stirling2"]
def numSetPartitions (n k : ℕ) : ℕ :=
  #{P : Finpartition (univ : Finset (Fin n)) | #P.parts = k}

/-- `B(n)` as the book defines it: the number of partitions of `[n]`. -/
@[enumerative_combinatorics "def_1_9_p82_bell"]
def numSetPartitionsTotal (n : ℕ) : ℕ :=
  Fintype.card (Finpartition (univ : Finset (Fin n)))

/-- Restriction of a partition of `insert a s` to `s`: remove `a` from its block (dropping the
block if it becomes empty). -/
def _root_.Finpartition.restrictOfInsert {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (P : Finpartition (insert a s)) :
    Finpartition s :=
  (P.avoid {a}).copy (by ext x; by_cases hx : x = a <;> simp [hx, ha])

/-- The blocks of `Finpartition.restrictOfInsert ha P` are the sets `d \ {a}` for blocks `d` of `P`
not contained in `{a}`. -/
lemma _root_.Finpartition.mem_restrictOfInsert_parts {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (P : Finpartition (insert a s))
    {c : Finset α} :
    c ∈ (Finpartition.restrictOfInsert ha P).parts ↔ ∃ d ∈ P.parts, ¬ d ⊆ {a} ∧ d \ {a} = c := by
  simp [Finpartition.restrictOfInsert]

/-- Extend a partition of `s` to `insert a s` by adding the singleton block `{a}`. -/
def _root_.Finpartition.insertSingleton {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) :
    Finpartition (insert a s) :=
  Q.extend (b := {a}) (by simp [bot_eq_empty]) (by simpa using ha)
    (by rw [sup_eq_union, union_comm, ← insert_eq])

/-- The blocks of `Finpartition.insertSingleton ha Q` are `{a}` together with the blocks of `Q`. -/
lemma _root_.Finpartition.insertSingleton_parts {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) :
    (Finpartition.insertSingleton ha Q).parts = insert {a} Q.parts := by
  simp [Finpartition.insertSingleton]

/-- Extend a partition of `s` to `insert a s` by adding `a` to its block `B`. -/
def _root_.Finpartition.insertIntoPart {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) (B : Finset α)
    (hB : B ∈ Q.parts) : Finpartition (insert a s) :=
  (Q.ofSubset (Finset.erase_subset B Q.parts) rfl).extend (b := insert a B)
    (by simp [bot_eq_empty])
    (by
      rw [Finset.disjoint_sup_left]
      intro C hC
      rw [mem_erase] at hC
      rw [id, disjoint_insert_right]
      exact ⟨fun h => ha (Q.subset hC.2 h), Q.disjoint hC.2 hB hC.1⟩)
    (by
      have h := Q.sup_parts
      rw [← insert_erase hB, sup_insert] at h
      ext x
      have hx := congrArg (x ∈ ·) h
      simp only [sup_eq_union, mem_union, mem_insert, id] at hx ⊢
      rw [← hx]
      tauto)

/-- The blocks of `Finpartition.insertIntoPart ha Q B hB` are `insert a B` together with the
blocks of `Q` other than `B`. -/
lemma _root_.Finpartition.insertIntoPart_parts {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) (B : Finset α)
    (hB : B ∈ Q.parts) :
    (Finpartition.insertIntoPart ha Q B hB).parts = insert (insert a B) (Q.parts.erase B) := by
  simp [Finpartition.insertIntoPart]

/-- `Finpartition.insertSingleton ha Q` has one more block than `Q`. -/
lemma _root_.Finpartition.card_insertSingleton_parts {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) :
    #(Finpartition.insertSingleton ha Q).parts = #Q.parts + 1 := by
  rw [Finpartition.insertSingleton_parts, card_insert_of_notMem]
  exact fun h => ha (Q.subset h (mem_singleton_self a))

/-- `Finpartition.insertIntoPart ha Q B hB` has as many blocks as `Q`. -/
lemma _root_.Finpartition.card_insertIntoPart_parts {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) (B : Finset α)
    (hB : B ∈ Q.parts) : #(Finpartition.insertIntoPart ha Q B hB).parts = #Q.parts := by
  rw [Finpartition.insertIntoPart_parts, card_insert_of_notMem, card_erase_add_one hB]
  exact fun h => ha (Q.subset (mem_erase.1 h).2 (mem_insert_self a B))

/-- A block of a partition that does not contain `a` is not contained in `{a}`. -/
lemma _root_.Finpartition.not_subset_singleton_of_notMem {α : Type*} [DecidableEq α]
    {s C : Finset α} {a : α} (P : Finpartition s) (hC : C ∈ P.parts) (haC : a ∉ C) :
    ¬ C ⊆ {a} := fun h => by
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
  exact haC (mem_singleton.1 (h hx) ▸ hx)

/-- Restricting `Finpartition.insertSingleton ha Q` to `s` recovers `Q`. -/
lemma _root_.Finpartition.restrictOfInsert_insertSingleton {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) :
    Finpartition.restrictOfInsert ha (Finpartition.insertSingleton ha Q) = Q := by
  have hnot : ∀ C ∈ Q.parts, a ∉ C := fun C hC h => ha (Q.subset hC h)
  ext c
  rw [Finpartition.mem_restrictOfInsert_parts, Finpartition.insertSingleton_parts]
  constructor
  · rintro ⟨d, hd, hd1, rfl⟩
    rcases mem_insert.1 hd with rfl | hd
    · exact absurd subset_rfl hd1
    · rwa [sdiff_singleton_eq_erase, erase_eq_of_notMem (hnot d hd)]
  · intro hc
    exact ⟨c, mem_insert_of_mem hc, Q.not_subset_singleton_of_notMem hc (hnot c hc), by
      rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (hnot c hc)]⟩

/-- Restricting `Finpartition.insertIntoPart ha Q B hB` to `s` recovers `Q`. -/
lemma _root_.Finpartition.restrictOfInsert_insertIntoPart {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s)
    (B : Finset α) (hB : B ∈ Q.parts) :
    Finpartition.restrictOfInsert ha (Finpartition.insertIntoPart ha Q B hB) = Q := by
  have hnot : ∀ C ∈ Q.parts, a ∉ C := fun C hC h => ha (Q.subset hC h)
  have hsub : ∀ C ∈ Q.parts, ¬ C ⊆ {a} := fun C hC =>
    Q.not_subset_singleton_of_notMem hC (hnot C hC)
  ext c
  rw [Finpartition.mem_restrictOfInsert_parts, Finpartition.insertIntoPart_parts]
  constructor
  · rintro ⟨d, hd, hd1, rfl⟩
    rcases mem_insert.1 hd with rfl | hd
    · rwa [sdiff_singleton_eq_erase, erase_insert (hnot B hB)]
    · rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (hnot d (mem_erase.1 hd).2)]
      exact (mem_erase.1 hd).2
  · intro hc
    by_cases hcB : c = B
    · subst hcB
      refine ⟨insert a c, mem_insert_self _ _, fun h => hsub c hc ((subset_insert a c).trans h),
        ?_⟩
      rw [sdiff_singleton_eq_erase, erase_insert (hnot c hc)]
    · exact ⟨c, mem_insert_of_mem (mem_erase.2 ⟨hcB, hc⟩), hsub c hc, by
        rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (hnot c hc)]⟩

/-- In `Finpartition.insertIntoPart ha Q B hB`, the block containing `a` is `insert a B`. -/
lemma _root_.Finpartition.part_insertIntoPart {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) (B : Finset α)
    (hB : B ∈ Q.parts) : (Finpartition.insertIntoPart ha Q B hB).part a = insert a B :=
  Finpartition.part_eq_of_mem _
    (by rw [Finpartition.insertIntoPart_parts]; exact mem_insert_self _ _)
    (mem_insert_self _ _)

/-- Every partition `P` of `insert a s` is obtained from its restriction to `s` either by adding
the block `{a}` or by inserting `a` into the block `(P.part a).erase a`. -/
lemma _root_.Finpartition.eq_insertSingleton_or_eq_insertIntoPart {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (P : Finpartition (insert a s)) :
    P = Finpartition.insertSingleton ha (Finpartition.restrictOfInsert ha P) ∨
      ∃ hB : (P.part a).erase a ∈ (Finpartition.restrictOfInsert ha P).parts,
        P = Finpartition.insertIntoPart ha (Finpartition.restrictOfInsert ha P) _ hB := by
  have haT : a ∈ P.part a := P.mem_part_self.2 (mem_insert_self a s)
  have hT : P.part a ∈ P.parts := P.part_mem.2 (mem_insert_self a s)
  have hother : ∀ X ∈ P.parts, X ≠ P.part a → a ∉ X := fun X hX hne haX =>
    hne (P.eq_of_mem_parts hX hT haX haT)
  have hsd : ∀ X ∈ P.parts, X ≠ P.part a → X \ {a} = X := fun X hX hne => by
    rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (hother X hX hne)]
  have hns : ∀ X ∈ P.parts, X ≠ P.part a → ¬ X ⊆ {a} := fun X hX hne =>
    P.not_subset_singleton_of_notMem hX (hother X hX hne)
  by_cases hTa : P.part a = {a}
  · left
    ext X
    rw [Finpartition.insertSingleton_parts, mem_insert, Finpartition.mem_restrictOfInsert_parts]
    constructor
    · intro hX
      by_cases hXT : X = P.part a
      · exact Or.inl (hXT.trans hTa)
      · exact Or.inr ⟨X, hX, hns X hX hXT, hsd X hX hXT⟩
    · rintro (rfl | ⟨d, hd, hd1, rfl⟩)
      · rwa [← hTa]
      · have hdT : d ≠ P.part a := by
          rintro rfl
          exact hd1 (hTa ▸ subset_rfl)
        rwa [hsd d hd hdT]
  · right
    have hB : (P.part a).erase a ∈ (Finpartition.restrictOfInsert ha P).parts := by
      rw [Finpartition.mem_restrictOfInsert_parts]
      refine ⟨P.part a, hT, fun h => hTa ?_, sdiff_singleton_eq_erase _ _⟩
      exact Subset.antisymm h (singleton_subset_iff.2 haT)
    refine ⟨hB, ?_⟩
    ext X
    rw [Finpartition.insertIntoPart_parts, mem_insert, insert_erase haT, mem_erase,
      Finpartition.mem_restrictOfInsert_parts]
    constructor
    · intro hX
      by_cases hXT : X = P.part a
      · exact Or.inl hXT
      · right
        refine ⟨?_, X, hX, hns X hX hXT, hsd X hX hXT⟩
        intro hXe
        obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hX
        have hx' : x ∈ P.part a := by
          rw [hXe] at hx
          exact mem_of_mem_erase hx
        exact hXT (P.eq_of_mem_parts hX hT hx hx')
    · rintro (rfl | ⟨hne, d, hd, hd1, rfl⟩)
      · exact hT
      · have hdT : d ≠ P.part a := by
          rintro rfl
          exact hne (sdiff_singleton_eq_erase _ _)
        rwa [hsd d hd hdT]

/-- A partition of `insert a s` with as many blocks as its restriction to `s` is obtained by
inserting `a` into a block of the restriction. -/
lemma _root_.Finpartition.exists_eq_insertIntoPart_of_card_parts_eq {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (P : Finpartition (insert a s))
    (h : #P.parts = #(Finpartition.restrictOfInsert ha P).parts) :
    ∃ hB : (P.part a).erase a ∈ (Finpartition.restrictOfInsert ha P).parts,
      P = Finpartition.insertIntoPart ha (Finpartition.restrictOfInsert ha P) _ hB := by
  refine (Finpartition.eq_insertSingleton_or_eq_insertIntoPart ha P).resolve_left fun hP => ?_
  have := Finpartition.card_insertSingleton_parts ha (Finpartition.restrictOfInsert ha P)
  rw [← hP] at this
  omega

/-- A partition of `insert a s` with one more block than its restriction to `s` is obtained by
adding the block `{a}` to the restriction. -/
lemma _root_.Finpartition.eq_insertSingleton_of_card_parts_eq_succ {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (P : Finpartition (insert a s))
    (h : #P.parts = #(Finpartition.restrictOfInsert ha P).parts + 1) :
    P = Finpartition.insertSingleton ha (Finpartition.restrictOfInsert ha P) := by
  refine (Finpartition.eq_insertSingleton_or_eq_insertIntoPart ha P).resolve_right ?_
  rintro ⟨hB, hP⟩
  have := Finpartition.card_insertIntoPart_parts ha (Finpartition.restrictOfInsert ha P) _ hB
  rw [← hP] at this
  omega

/-- The number of partitions of `insert a s` into `k + 1` blocks restricting to a partition `Q`
of `s` is `k + 1` if `Q` has `k + 1` blocks, `1` if `Q` has `k` blocks, and `0` otherwise. -/
lemma _root_.Finpartition.card_restrictOfInsert_fiber {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (k : ℕ) (Q : Finpartition s) :
    #{P ∈ ({P : Finpartition (insert a s) | #P.parts = k + 1} : Finset _) |
        Finpartition.restrictOfInsert ha P = Q} =
      (if #Q.parts = k + 1 then k + 1 else 0) + (if #Q.parts = k then 1 else 0) := by
  by_cases h1 : #Q.parts = k + 1
  · rw [if_pos h1, if_neg (by omega), add_zero, ← h1]
    refine card_bij' (fun P _ => (P.part a).erase a)
      (fun B hB => Finpartition.insertIntoPart ha Q B hB) ?_ ?_ ?_ ?_
    · intro P hP
      simp only [mem_filter, mem_univ, true_and] at hP
      obtain ⟨hPk, rfl⟩ := hP
      exact (Finpartition.exists_eq_insertIntoPart_of_card_parts_eq ha P (by omega)).1
    · intro B hB
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨by rw [Finpartition.card_insertIntoPart_parts, h1],
        Finpartition.restrictOfInsert_insertIntoPart ha Q B hB⟩
    · intro P hP
      simp only [mem_filter, mem_univ, true_and] at hP
      obtain ⟨hPk, rfl⟩ := hP
      exact (Finpartition.exists_eq_insertIntoPart_of_card_parts_eq ha P (by omega)).2.symm
    · intro B hB
      have hnot : a ∉ B := fun h => ha (Q.subset hB h)
      simp only [Finpartition.part_insertIntoPart, erase_insert hnot]
  · rw [if_neg h1, zero_add]
    by_cases h2 : #Q.parts = k
    · rw [if_pos h2, card_eq_one]
      refine ⟨Finpartition.insertSingleton ha Q, ?_⟩
      ext P
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hPk, rfl⟩
        exact Finpartition.eq_insertSingleton_of_card_parts_eq_succ ha P (by omega)
      · rintro rfl
        exact ⟨by rw [Finpartition.card_insertSingleton_parts, h2],
          Finpartition.restrictOfInsert_insertSingleton ha Q⟩
    · rw [if_neg h2, card_eq_zero, filter_eq_empty_iff]
      intro P hP hPQ
      simp only [mem_filter, mem_univ, true_and] at hP
      subst hPQ
      rcases Finpartition.eq_insertSingleton_or_eq_insertIntoPart ha P with hP' | ⟨hB, hP'⟩
      · have := Finpartition.card_insertSingleton_parts ha (Finpartition.restrictOfInsert ha P)
        rw [← hP'] at this
        omega
      · have := Finpartition.card_insertIntoPart_parts ha (Finpartition.restrictOfInsert ha P) _ hB
        rw [← hP'] at this
        omega

/-- The number of partitions of `insert a s` into `k + 1` blocks is `k + 1` times the number of
partitions of `s` into `k + 1` blocks plus the number of partitions of `s` into `k` blocks. -/
theorem card_finpartition_parts_insert_succ {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (k : ℕ) :
    #{P : Finpartition (insert a s) | #P.parts = k + 1} =
      (k + 1) * #{Q : Finpartition s | #Q.parts = k + 1} +
        #{Q : Finpartition s | #Q.parts = k} := by
  rw [card_eq_sum_card_fiberwise (f := Finpartition.restrictOfInsert ha) (t := univ)
    (fun _ _ => mem_univ _),
    sum_congr rfl (fun Q _ => Finpartition.card_restrictOfInsert_fiber ha k Q), sum_add_distrib,
    ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- The number of partitions of a finite set `s` into `k` blocks is `Nat.stirlingSecond #s k`. -/
theorem card_finpartition_parts_eq_stirlingSecond_card {α : Type*} [DecidableEq α] (s : Finset α)
    (k : ℕ) :
    #{P : Finpartition s | #P.parts = k} = Nat.stirlingSecond #s k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have hP : ∀ P : Finpartition (∅ : Finset α), #P.parts = 0 := fun P => by
      rw [card_eq_zero, Finpartition.parts_eq_empty_iff]
      rfl
    cases k with
    | zero =>
      rw [filter_true_of_mem (fun P _ => hP P), card_univ, card_empty, Nat.stirlingSecond_zero,
        Fintype.card_eq_one_iff]
      obtain ⟨P₀⟩ := (inferInstance : Nonempty (Finpartition (∅ : Finset α)))
      refine ⟨P₀, fun P => Finpartition.ext ?_⟩
      rw [card_eq_zero.1 (hP P), card_eq_zero.1 (hP P₀)]
    | succ k =>
      simp [hP, Nat.stirlingSecond_zero_succ]
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha]
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, card_eq_zero, filter_eq_empty_iff]
      intro P _ hP
      rw [card_eq_zero, Finpartition.parts_eq_empty_iff] at hP
      exact (insert_ne_empty a s) hP
    | succ k =>
      rw [card_finpartition_parts_insert_succ ha, ih, ih, Nat.stirlingSecond_succ_succ]

/-- The recurrence (1.93) for the number of set partitions with a given number of blocks. -/
@[enumerative_combinatorics "lem_1_9_p82_stirling2_recurrence"]
theorem numSetPartitions_succ_succ (n k : ℕ) :
    numSetPartitions (n + 1) (k + 1) =
      (k + 1) * numSetPartitions n (k + 1) + numSetPartitions n k := by
  simpa only [numSetPartitions, card_finpartition_parts_eq_stirlingSecond_card, card_univ,
    Fintype.card_fin] using Nat.stirlingSecond_succ_succ n k

/-- The number of partitions of an `n`-element set into `k` blocks is
`Nat.stirlingSecond n k`. -/
@[enumerative_combinatorics "lem_1_9_p81_card_finpartition"]
theorem card_finpartition_parts_eq_stirlingSecond {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) :
    #{P : Finpartition (univ : Finset α) | #P.parts = k} =
      Nat.stirlingSecond (Fintype.card α) k := by
  rw [card_finpartition_parts_eq_stirlingSecond_card, card_univ]

/-- `S(n, 2) = 2 ^ (n - 1) - 1`. -/
@[enumerative_combinatorics "lem_1_9_p81_stirling2_two"]
theorem stirlingSecond_two {n : ℕ} (hn : 1 ≤ n) : Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1 := by
  cases n with
  | zero => omega
  | succ m =>
    clear hn
    induction m with
    | zero => simp [Nat.stirlingSecond_eq_zero_of_lt]
    | succ m ih =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.stirlingSecond_succ_succ, ih, Nat.stirlingSecond_one_right, pow_succ]
      have hpow : 1 ≤ 2 ^ m := by simpa using Nat.one_le_pow' m 1
      omega

/-- `S(n, n - 2) = (n choose 3) + 3 (n choose 4)` for `n ≥ 1`. -/
@[enumerative_combinatorics "lem_1_9_p82_stirling2_n_sub_two"]
theorem stirlingSecond_self_sub_two {n : ℕ} (hn : 1 ≤ n) :
    Nat.stirlingSecond n (n - 2) = n.choose 3 + 3 * n.choose 4 := by
  by_cases h : n < 3
  · interval_cases n <;> norm_num [Nat.stirlingSecond, Nat.choose] at *
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  have hsub : 3 + m - 2 = 1 + m := by omega
  rw [hsub]
  induction m with
  | zero => norm_num [Nat.stirlingSecond, Nat.choose]
  | succ m ih =>
    have ih' := ih (by omega) (by omega) (by omega)
    rw [show 3 + (m + 1) = (3 + m) + 1 by omega,
      show 1 + (m + 1) = (1 + m) + 1 by omega,
      Nat.stirlingSecond_succ_succ]
    have hnear : Nat.stirlingSecond (3 + m) (1 + m + 1) = (3 + m).choose 2 := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Nat.stirlingSecond_succ_self_left (m + 2)
    have hc := Nat.choose_succ_right_eq (3 + m) 2
    norm_num at hc
    have hcoef : (1 + m) * (3 + m).choose 2 = 3 * (3 + m).choose 3 := by
      rw [Nat.mul_comm, show 1 + m = 3 + m - 2 by omega, ← hc, Nat.mul_comm]
    rw [hnear, show 1 + m + 1 = (1 + m) + 1 by omega, Nat.add_mul, one_mul,
      hcoef, ih', Nat.choose_succ_succ' (3 + m) 2,
      Nat.choose_succ_succ' (3 + m) 3]
    norm_num
    omega

/-- (1.94e) in the book's form: `B(n + 1) = ∑ i ≤ n, (n choose i) B(i)`. -/
@[enumerative_combinatorics "lem_1_9_p82_bell_recurrence"]
theorem bell_succ_eq_sum_choose_mul_bell (n : ℕ) :
    Nat.bell (n + 1) = ∑ i ∈ range (n + 1), n.choose i * Nat.bell i := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  calc
    ∑ i ∈ range (n + 1), n.choose i * Nat.bell (n - i) =
        ∑ i ∈ range (n + 1), n.choose (n - i) * Nat.bell (n - i) := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = ∑ i ∈ range (n + 1), n.choose i * Nat.bell i :=
      sum_flip (fun i ↦ n.choose i * Nat.bell i)

/-- `S(n + 1, k + 1) = ∑_{i = 0}^{n} (n choose i) S(i, k)`. -/
theorem stirlingSecond_succ_succ_eq_sum_choose_mul (n k : ℕ) :
    Nat.stirlingSecond (n + 1) (k + 1) =
      ∑ i ∈ range (n + 1), n.choose i * Nat.stirlingSecond i k := by
  induction n generalizing k with
  | zero =>
    simp [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    rw [sum_range_succ', Nat.choose_zero_right, one_mul]
    simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib]
    have h2 : ∑ i ∈ range (n + 1), n.choose (i + 1) * Nat.stirlingSecond (i + 1) k +
        Nat.stirlingSecond 0 k = Nat.stirlingSecond (n + 1) (k + 1) := by
      rw [ih k, sum_range_succ' (fun i => n.choose i * Nat.stirlingSecond i k),
        Nat.choose_zero_right, one_mul]
      simp [sum_range_succ, Nat.choose_succ_self]
    rw [add_assoc (∑ x ∈ range (n + 1), n.choose x * Nat.stirlingSecond (x + 1) k), h2]
    cases k with
    | zero =>
      simp [Nat.stirlingSecond_succ_succ (n + 1) 0]
    | succ j =>
      have h3 : ∑ x ∈ range (n + 1), n.choose x * Nat.stirlingSecond (x + 1) (j + 1) =
          (j + 1) * Nat.stirlingSecond (n + 1) (j + 1 + 1) +
            Nat.stirlingSecond (n + 1) (j + 1) := by
        rw [ih (j + 1), ih j, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [Nat.stirlingSecond_succ_succ]
        ring
      rw [h3, Nat.stirlingSecond_succ_succ (n + 1) (j + 1)]
      ring

/-- For `i ≤ m`, `∑_{k = 0}^{m} S(i, k) = ∑_{k = 0}^{i} S(i, k)`. -/
theorem sum_range_stirlingSecond_of_le {i m : ℕ} (h : i ≤ m) :
    ∑ k ∈ range (m + 1), Nat.stirlingSecond i k =
      ∑ k ∈ range (i + 1), Nat.stirlingSecond i k := by
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_
  simp only [mem_range, not_lt] at hk
  exact Nat.stirlingSecond_eq_zero_of_lt (by omega)

/-- `B(n) = ∑ k ≤ n, S(n, k)`. -/
@[enumerative_combinatorics "lem_1_9_p82_bell_sum_stirling2"]
theorem bell_eq_sum_stirlingSecond (n : ℕ) :
    Nat.bell n = ∑ k ∈ range (n + 1), Nat.stirlingSecond n k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', Nat.stirlingSecond_succ_zero, add_zero]
    simp only [stirlingSecond_succ_succ_eq_sum_choose_mul]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [Nat.bell_succ', ← Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose j * Nat.bell i)]
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [Nat.choose_symm hi, ih i (by omega), sum_range_stirlingSecond_of_le hi]

/-- The number of partitions of an `n`-element set is `Nat.bell n`. -/
@[enumerative_combinatorics "lem_1_9_p82_bell_card"]
theorem card_finpartition_eq_bell {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card (Finpartition (univ : Finset α)) = Nat.bell (Fintype.card α) := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun P : Finpartition (univ : Finset α) =>
      #P.parts) (t := range (Fintype.card α + 1))
      (fun P _ => mem_range.2 (Nat.lt_succ_of_le (card_univ (α := α) ▸ P.card_parts_le_card))),
    bell_eq_sum_stirlingSecond]
  exact sum_congr rfl fun k _ => card_finpartition_parts_eq_stirlingSecond k

/-- Pascal's rule summed against a weight `g`. -/
theorem sum_range_mul_choose_succ (g : ℕ → ℚ) (k : ℕ) :
    ∑ i ∈ range (k + 2), g i * ((k + 1).choose i : ℚ) =
      ∑ i ∈ range (k + 2), g i * (k.choose i : ℚ) +
        ∑ j ∈ range (k + 1), g (j + 1) * (k.choose j : ℚ) := by
  rw [sum_range_succ' _ (k + 1), sum_range_succ' (fun i => g i * (k.choose i : ℚ)) (k + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, mul_add, sum_add_distrib, Nat.choose_zero_right]
  ring

/-- (1.94a) cleared of denominators:
`k! S(n, k) = ∑_{i = 0}^{k} (-1) ^ (k - i) (k choose i) i ^ n`. -/
theorem factorial_mul_stirlingSecond_eq_sum (n k : ℕ) :
    (k.factorial * Nat.stirlingSecond n k : ℚ) =
      ∑ i ∈ range (k + 1), (-1) ^ (k - i) * (k.choose i : ℚ) * (i : ℚ) ^ n := by
  induction n generalizing k with
  | zero =>
    have h := (add_pow (1 : ℚ) (-1) k).symm
    simp only [one_pow, one_mul, add_neg_cancel] at h
    simp only [pow_zero, mul_one]
    rw [h]
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hB : ∑ i ∈ range (k + 2),
            (-1 : ℚ) ^ (k + 1 - i) * ((k + 1).choose i : ℚ) * (i : ℚ) ^ (n + 1) =
          (k + 1) * ∑ j ∈ range (k + 1),
            (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * ((j : ℚ) + 1) ^ n := by
        rw [sum_range_succ', mul_sum]
        simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, zero_pow, mul_zero, add_zero, Nat.add_sub_add_right, Nat.cast_add,
          Nat.cast_one]
        refine sum_congr rfl fun j _ => ?_
        have h' : ((k + 1).choose (j + 1) : ℚ) * (j + 1) = (k + 1) * k.choose j := by
          exact_mod_cast (Nat.add_one_mul_choose_eq k j).symm
        rw [pow_succ]
        linear_combination (-1 : ℚ) ^ (k - j) * ((j : ℚ) + 1) ^ n * h'
      have hA : ∑ i ∈ range (k + 2),
            (-1 : ℚ) ^ (k + 1 - i) * ((k + 1).choose i : ℚ) * (i : ℚ) ^ n =
          -∑ i ∈ range (k + 1), (-1 : ℚ) ^ (k - i) * (k.choose i : ℚ) * (i : ℚ) ^ n +
            ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * ((j : ℚ) + 1) ^ n := by
        have := sum_range_mul_choose_succ (fun i => (-1 : ℚ) ^ (k + 1 - i) * (i : ℚ) ^ n) k
        simp_rw [mul_right_comm _ _ ((_ : ℚ) ^ n)]
        rw [this, sum_range_succ _ (k + 1), Nat.choose_succ_self, ← sum_neg_distrib]
        simp only [Nat.cast_zero, mul_zero, add_zero, Nat.add_sub_add_right, Nat.cast_add,
          Nat.cast_one]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (mem_range.mp hi)), pow_succ]
        ring
      have i1 := ih (k + 1)
      rw [Nat.factorial_succ] at i1
      push_cast at i1
      rw [hB, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast
      linear_combination ((k : ℚ) + 1) * (i1 + ih k + hA)

/-- (1.94a): `S(n, k) = (1 / k!) ∑_{i = 0}^{k} (-1) ^ (k - i) (k choose i) i ^ n`. -/
@[enumerative_combinatorics "lem_1_9_p82_stirling2_explicit"]
theorem stirlingSecond_eq_sum (n k : ℕ) :
    (Nat.stirlingSecond n k : ℚ) =
      1 / k.factorial * ∑ i ∈ range (k + 1), (-1) ^ (k - i) * (k.choose i : ℚ) * (i : ℚ) ^ n := by
  rw [← factorial_mul_stirlingSecond_eq_sum]
  field_simp

/-- The coefficient of `x ^ n` in `(e ^ x - 1) ^ k` is
`(1 / n!) ∑_{i = 0}^{k} (-1) ^ (k - i) (k choose i) i ^ n`. -/
theorem coeff_exp_sub_one_pow (k n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ k) =
      1 / n.factorial * ∑ i ∈ range (k + 1), (-1) ^ (k - i) * (k.choose i : ℚ) * (i : ℚ) ^ n := by
  rw [sub_eq_add_neg, add_pow, map_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show (PowerSeries.exp ℚ) ^ i * (-1 : PowerSeries ℚ) ^ (k - i) * (k.choose i : PowerSeries ℚ) =
      PowerSeries.exp ℚ ^ i * PowerSeries.C ((-1) ^ (k - i) * (k.choose i : ℚ)) by simp [mul_assoc],
    PowerSeries.coeff_mul_C, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp
  ring

/-- (1.94b): `∑_n S(n, k) x ^ n / n! = (e ^ x - 1) ^ k / k!`. -/
@[enumerative_combinatorics "lem_1_9_p82_stirling2_egf"]
theorem egf_stirlingSecond (k : ℕ) :
    egf (fun n => (Nat.stirlingSecond n k : ℚ)) =
      PowerSeries.C (1 / k.factorial : ℚ) * (PowerSeries.exp ℚ - 1) ^ k := by
  ext n
  rw [egf, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, coeff_exp_sub_one_pow,
    stirlingSecond_eq_sum]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The recurrence (1.93) on ordinary generating functions:
`G_{k + 1} (1 - (k + 1) x) = x G_k`. -/
theorem ogf_stirlingSecond_succ_mul (k : ℕ) :
    PowerSeries.mk (fun n => (Nat.stirlingSecond n (k + 1) : ℤ)) *
        (1 - ((k + 1 : ℕ) : ℤ) • PowerSeries.X) =
      PowerSeries.X * PowerSeries.mk (fun n => (Nat.stirlingSecond n k : ℤ)) := by
  ext n
  rw [mul_sub, mul_one, mul_smul_comm, mul_comm _ PowerSeries.X, map_sub, map_zsmul]
  cases n with
  | zero => simp
  | succ m =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, Nat.stirlingSecond_succ_succ]
    push_cast
    ring

/-- (1.94c): `∑_n S(n, k) x ^ n = x ^ k / ((1 - x) (1 - 2x) ⋯ (1 - kx))`, with the denominator
multiplied out. -/
@[enumerative_combinatorics "lem_1_9_p82_stirling2_ogf"]
theorem ogf_stirlingSecond (k : ℕ) :
    PowerSeries.mk (fun n => (Nat.stirlingSecond n k : ℤ)) *
        ∏ i ∈ Icc 1 k, (1 - (i : ℤ) • PowerSeries.X) =
      PowerSeries.X ^ k := by
  induction k with
  | zero =>
    rw [Icc_eq_empty (by omega), prod_empty, mul_one, pow_zero]
    ext n
    cases n <;> simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega), mul_comm (∏ i ∈ Icc 1 k, _), ← mul_assoc,
      ogf_stirlingSecond_succ_mul, mul_assoc, ih, pow_succ']

/-- (1.94f): `∑_n B(n) x ^ n / n! = exp (e ^ x - 1)`. -/
@[enumerative_combinatorics "lem_1_9_p82_bell_egf"]
theorem egf_bell :
    egf (fun n => (Nat.bell n : ℚ)) =
      PowerSeries.subst (PowerSeries.exp ℚ - 1) (PowerSeries.exp ℚ) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.exp ℚ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have key : ∀ n d, PowerSeries.coeff d (PowerSeries.exp ℚ) •
      PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ d) =
        1 / n.factorial * (Nat.stirlingSecond n d : ℚ) := by
    intro n d
    rw [coeff_exp_sub_one_pow, stirlingSecond_eq_sum, PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
    ring
  ext n
  rw [PowerSeries.coeff_subst' hsub, finsum_congr (key n),
    finsum_eq_sum_of_support_subset (s := range (n + 1)), egf, PowerSeries.coeff_mk,
    bell_eq_sum_stirlingSecond, ← mul_sum]
  · simp
  · intro d hd
    rw [Function.mem_support] at hd
    rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra h
    exact hd (by rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]; simp)

/-- A map `Fin (n + 1) → X` built by `Fin.cons a g` is surjective iff every point other than `a`
is hit by `g`. -/
theorem surjective_fin_cons_iff {n : ℕ} {X : Type*} (a : X) (g : Fin n → X) :
    Function.Surjective (Fin.cons a g : Fin (n + 1) → X) ↔ ∀ y, y = a ∨ ∃ i, g i = y := by
  simp only [Function.Surjective, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, eq_comm]

/-- The number of surjections `Fin (n + 1) → X` is the sum over `a : X` of the number of
`g : Fin n → X` with `Fin.cons a g` surjective. -/
theorem card_surjective_fin_succ_eq_sum {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X] :
    #{f : Fin (n + 1) → X | Function.Surjective f} =
      ∑ a : X, #{g : Fin n → X | Function.Surjective (Fin.cons a g : Fin (n + 1) → X)} := by
  have h1 : #{p : X × (Fin n → X) | Function.Surjective (Fin.cons p.1 p.2 : Fin (n + 1) → X)} =
      #{f : Fin (n + 1) → X | Function.Surjective f} :=
    Finset.card_equiv (Fin.consEquiv (fun _ => X)) fun p => by simp [Fin.consEquiv]
  rw [← h1, card_filter, Fintype.sum_prod_type]
  simp only [card_filter]

/-- The maps `Fin n → X` whose range is exactly the complement of `a` are equinumerous with the
surjections `Fin n → {y // y ≠ a}`. -/
theorem card_range_eq_compl_singleton {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X] (a : X) :
    #{g : Fin n → X | (∀ i, g i ≠ a) ∧ ∀ y, y ≠ a → ∃ i, g i = y} =
      #{h : Fin n → {y // y ≠ a} | Function.Surjective h} := by
  refine Finset.card_bij' (fun g hg i => ⟨g i, (mem_filter.1 hg).2.1 i⟩)
    (fun h _ i => (h i).1) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ := hg.2 y hy
    exact ⟨i, Subtype.ext hi⟩
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    refine ⟨fun i => (h i).2, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := hh ⟨y, hy⟩
    exact ⟨i, congrArg Subtype.val hi⟩

/-- The number of `g` with `Fin.cons a g` surjective is the number of surjective `g` plus the
number of `g` whose range is exactly the complement of `a`. -/
theorem card_surjective_fin_cons {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X] (a : X) :
    #{g : Fin n → X | Function.Surjective (Fin.cons a g : Fin (n + 1) → X)} =
      #{g : Fin n → X | Function.Surjective g} +
        #{g : Fin n → X | (∀ i, g i ≠ a) ∧ ∀ y, y ≠ a → ∃ i, g i = y} := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_union, surjective_fin_cons_iff]
    constructor
    · intro h
      by_cases ha : ∃ i, g i = a
      · left
        intro y
        rcases h y with rfl | hy
        · exact ha
        · exact hy
      · right
        simp only [not_exists] at ha
        exact ⟨ha, fun y hy => (h y).resolve_left hy⟩
    · rintro (h | ⟨_, h⟩) y
      · exact Or.inr (h y)
      · by_cases hy : y = a
        · exact Or.inl hy
        · exact Or.inr (h y hy)
  · rw [disjoint_filter]
    intro g _ hg h
    obtain ⟨i, hi⟩ := hg a
    exact h.1 i hi

/-- The number of surjections `Fin n → X` is `(#X)! S(n, #X)`. -/
theorem card_surjective_fin (n : ℕ) (X : Type*) [Fintype X] [DecidableEq X] :
    #{f : Fin n → X | Function.Surjective f} =
      (Fintype.card X).factorial * Nat.stirlingSecond n (Fintype.card X) := by
  induction n generalizing X with
  | zero =>
    rcases (Fintype.card X).eq_zero_or_pos with h | h
    · have : IsEmpty X := Fintype.card_eq_zero_iff.mp h
      rw [h]
      simp [Function.Surjective]
    · obtain ⟨x⟩ := Fintype.card_pos_iff.mp h
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hk, Nat.stirlingSecond_zero_succ, mul_zero, card_eq_zero, filter_eq_empty_iff]
      intro f _ hf
      obtain ⟨i, _⟩ := hf x
      exact i.elim0
  | succ n ih =>
    have hc : ∀ a : X, Fintype.card {y // y ≠ a} = Fintype.card X - 1 := fun a => by simp
    simp only [card_surjective_fin_succ_eq_sum, card_surjective_fin_cons,
      card_range_eq_compl_singleton, ih, hc, sum_const, card_univ, smul_eq_mul]
    rcases Fintype.card X with _ | k
    · simp
    · rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ, Nat.add_sub_cancel]
      ring

/-- Entry 3 of the Twelvefold Way: the number of surjections `N → X` is `x! S(n, x)`. -/
@[enumerative_combinatorics "lem_1_9_p83_card_surjections"]
theorem card_surjective {N X : Type*} [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X] :
    #{f : N → X | Function.Surjective f} =
      (Fintype.card X).factorial * Nat.stirlingSecond (Fintype.card N) (Fintype.card X) := by
  rw [← card_surjective_fin]
  refine Finset.card_equiv ((Fintype.equivFin N).arrowCongr (Equiv.refl X)) ?_
  intro f
  simp only [mem_filter, mem_univ, true_and]
  exact (Equiv.surjective_comp (Fintype.equivFin N).symm f).symm

/-- Shifting a sum over `range (n + 1)` by one, when the summand vanishes at `0` and `n + 1`. -/
theorem sum_range_succ_shift_of_eq_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ)
    (h0 : f 0 = 0) (hn : f (n + 1) = 0) :
    ∑ k ∈ range (n + 1), f k = ∑ k ∈ range (n + 1), f (k + 1) := by
  rw [Finset.sum_range_succ', h0, add_zero, Finset.sum_range_succ _ n, hn, add_zero]

/-- Extending a sum over `range (k + 1)` to `range (N + 1)` when the summand vanishes past `k`. -/
theorem sum_range_succ_extend_of_eq_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) {k N : ℕ}
    (hkN : k ≤ N) (hf : ∀ j, k < j → f j = 0) :
    ∑ j ∈ range (k + 1), f j = ∑ j ∈ range (N + 1), f j := by
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    exact hf j (by omega)

/-- `(x)_k x = (x)_{k + 1} + k (x)_k`. -/
theorem descPochhammer_int_mul_X (k : ℕ) :
    descPochhammer ℤ k * X = descPochhammer ℤ (k + 1) + C (k : ℤ) * descPochhammer ℤ k := by
  rw [descPochhammer_succ_right, map_natCast]
  ring

/-- (1.94d) as a polynomial identity: `x ^ n = ∑_{k = 0}^{n} S(n, k) (x)_k`. -/
@[enumerative_combinatorics "lem_1_9_p82_pow_falling"]
theorem X_pow_eq_sum_stirlingSecond_mul_descPochhammer (n : ℕ) :
    (X : ℤ[X]) ^ n =
      ∑ k ∈ range (n + 1), C (Nat.stirlingSecond n k : ℤ) * descPochhammer ℤ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift := sum_range_succ_shift_of_eq_zero
      (fun k => C ((Nat.stirlingSecond n k : ℤ) * k) * descPochhammer ℤ k) n
      (by simp) (by simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)])
    rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, pow_succ, ih, Finset.sum_mul]
    simp only [mul_assoc, descPochhammer_int_mul_X, mul_add, Finset.sum_add_distrib]
    simp only [← mul_assoc, ← C_mul] at hshift ⊢
    rw [hshift, ← Finset.sum_add_distrib]
    simp only [Nat.cast_zero, C_0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, C_add,
      C_mul, C_1]
    ring

/-- `s(n, k) = 0` for `n < k`. -/
theorem stirlingFirstSigned_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    stirlingFirstSigned n k = 0 := by
  simp [stirlingFirstSigned, Nat.stirlingFirst_eq_zero_of_lt h]

/-- `s(n + 1, 0) = 0`. -/
theorem stirlingFirstSigned_succ_zero (n : ℕ) : stirlingFirstSigned (n + 1) 0 = 0 := by
  simp [stirlingFirstSigned]

/-- The recurrence `s(n + 1, k + 1) = s(n, k) - n s(n, k + 1)`. -/
theorem stirlingFirstSigned_succ_succ (n k : ℕ) :
    stirlingFirstSigned (n + 1) (k + 1) =
      stirlingFirstSigned n k - n * stirlingFirstSigned n (k + 1) := by
  simp only [stirlingFirstSigned, Nat.stirlingFirst_succ_succ, Nat.add_sub_add_right]
  push_cast
  rcases Nat.lt_or_ge n (k + 1) with h | h
  · simp [Nat.stirlingFirst_eq_zero_of_lt h]
  · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
    rw [show k + 1 + d - k = d + 1 by omega, show k + 1 + d - (k + 1) = d by omega, pow_succ]
    ring

/-- `∑_{k = 0}^{n} s(n, k) x ^ k = (x)_n`. -/
@[enumerative_combinatorics "lem_1_9_p83_falling_signed"]
theorem sum_stirlingFirstSigned_mul_X_pow (n : ℕ) :
    ∑ k ∈ range (n + 1), C (stirlingFirstSigned n k) * (X : ℤ[X]) ^ k = descPochhammer ℤ n := by
  induction n with
  | zero => simp [stirlingFirstSigned]
  | succ n ih =>
    have hshift := sum_range_succ_shift_of_eq_zero
      (fun k => C ((n : ℤ) * stirlingFirstSigned n k) * (X : ℤ[X]) ^ k) n
      (by cases n <;> simp [stirlingFirstSigned])
      (by simp [stirlingFirstSigned_eq_zero_of_lt (Nat.lt_succ_self n)])
    have hmul : (∑ k ∈ range (n + 1), C (stirlingFirstSigned n k) * (X : ℤ[X]) ^ k) *
        (X - (n : ℤ[X])) = ∑ k ∈ range (n + 1), C (stirlingFirstSigned n k) * X ^ (k + 1) -
          ∑ k ∈ range (n + 1), C ((n : ℤ) * stirlingFirstSigned n k) * X ^ k := by
      rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
      · ring
      · rw [C_mul, map_natCast]
        ring
    rw [Finset.sum_range_succ', stirlingFirstSigned_succ_zero, descPochhammer_succ_right,
      ← ih, hmul, hshift, ← Finset.sum_sub_distrib, C_0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [stirlingFirstSigned_succ_succ, C_sub, sub_mul]

/-- Proposition 1.9.1(a): `∑_k S(m, k) s(k, n) = δ_{mn}`. -/
@[enumerative_combinatorics "prop_1_9_1a"]
theorem sum_stirlingSecond_mul_stirlingFirstSigned (m n : ℕ) :
    ∑ k ∈ range (m + 1), (Nat.stirlingSecond m k : ℤ) * stirlingFirstSigned k n =
      if m = n then 1 else 0 := by
  have h := congrArg (fun p : ℤ[X] => p.coeff n) (X_pow_eq_sum_stirlingSecond_mul_descPochhammer m)
  simp only [coeff_X_pow, finsetSum_coeff, ← sum_stirlingFirstSigned_mul_X_pow, coeff_C_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq] at h
  convert h.symm using 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · rw [stirlingFirstSigned_eq_zero_of_lt (by simpa using hk), mul_zero]
  · simp only [eq_comm]

/-- The other product of the two Stirling matrices: `∑_k s(m, k) S(k, n) = δ_{mn}`. -/
@[enumerative_combinatorics "lem_1_9_p84_stirling_inverse_right"]
theorem sum_stirlingFirstSigned_mul_stirlingSecond (m n : ℕ) :
    ∑ k ∈ range (m + 1), stirlingFirstSigned m k * (Nat.stirlingSecond k n : ℤ) =
      if m = n then 1 else 0 := by
  let N := max m n
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ := Matrix.of fun i j => Nat.stirlingSecond i j
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ := Matrix.of fun i j => stirlingFirstSigned i j
  have hAB : A * B = 1 := by
    ext i j
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
    rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.stirlingSecond i k : ℤ) *
      stirlingFirstSigned k j), ← sum_range_succ_extend_of_eq_zero _ (Nat.le_of_lt_succ i.isLt)
        (fun k hk => by simp [Nat.stirlingSecond_eq_zero_of_lt hk]),
      sum_stirlingSecond_mul_stirlingFirstSigned]
  have hBA := congrFun (congrFun ((mul_eq_one_comm (a := A) (b := B)).mp hAB)
    (⟨m, by omega⟩ : Fin (N + 1))) (⟨n, by omega⟩ : Fin (N + 1))
  simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff] at hBA
  rwa [Fin.sum_univ_eq_sum_range (fun k => stirlingFirstSigned m k *
      (Nat.stirlingSecond k n : ℤ)), ← sum_range_succ_extend_of_eq_zero _ (show m ≤ N by omega)
        (fun k hk => by simp [stirlingFirstSigned_eq_zero_of_lt hk])] at hBA

/-- If `f` is lower triangular and `∑_k g(n, k) f(k, j) = δ_{nj}`, then
`b_n = ∑_k f(n, k) a_k` for all `n` implies `a_n = ∑_k g(n, k) b_k`. -/
theorem eq_sum_mul_of_triangular_inverse {K : Type*} [Ring K] (f g : ℕ → ℕ → ℤ)
    (hf : ∀ k j, k < j → f k j = 0)
    (hgf : ∀ n j, ∑ k ∈ range (n + 1), g n k * f k j = if n = j then 1 else 0)
    (a b : ℕ → K) (h : ∀ n, b n = ∑ k ∈ range (n + 1), (f n k : K) * a k) (n : ℕ) :
    a n = ∑ k ∈ range (n + 1), (g n k : K) * b k := by
  calc a n = ∑ j ∈ range (n + 1), ((if n = j then 1 else 0 : ℤ) : K) * a j := by
        simp
    _ = ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), (g n k : K) * ((f k j : K) * a j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hgf n j]
        push_cast
        rw [Finset.sum_mul]
        simp only [mul_assoc]
    _ = ∑ k ∈ range (n + 1), (g n k : K) * ∑ j ∈ range (n + 1), (f k j : K) * a j := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ k ∈ range (n + 1), (g n k : K) * b k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [h k, sum_range_succ_extend_of_eq_zero _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
          (fun j hj => by simp [hf k j hj])]

/-- Proposition 1.9.1(b), Stirling inversion: `b_n = ∑_k S(n, k) a_k` for all `n` if and only if
`a_n = ∑_k s(n, k) b_k` for all `n`. -/
@[enumerative_combinatorics "prop_1_9_1b"]
theorem stirling_inversion {K : Type*} [CommRing K] (a b : ℕ → K) :
    (∀ n, b n = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : K) * a k) ↔
      ∀ n, a n = ∑ k ∈ range (n + 1), (stirlingFirstSigned n k : K) * b k := by
  refine ⟨fun h => ?_, fun h n => ?_⟩
  · exact eq_sum_mul_of_triangular_inverse (fun n k => (Nat.stirlingSecond n k : ℤ))
      stirlingFirstSigned (fun k j hkj => by simp [Nat.stirlingSecond_eq_zero_of_lt hkj])
      sum_stirlingFirstSigned_mul_stirlingSecond a b (by simpa using h)
  · simpa using eq_sum_mul_of_triangular_inverse stirlingFirstSigned
      (fun n k => (Nat.stirlingSecond n k : ℤ))
      (fun k j hkj => stirlingFirstSigned_eq_zero_of_lt hkj)
      sum_stirlingSecond_mul_stirlingFirstSigned b a h n

end EnumerativeCombinatorics
