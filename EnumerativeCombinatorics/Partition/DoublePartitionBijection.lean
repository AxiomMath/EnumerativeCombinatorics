/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.DoublePartition

/-!
# Double partitions, unimodal sequences and V-partitions

The bijection of the proof of Proposition 2.5.2 of Stanley, *Enumerative Combinatorics* Vol. 1:
a double partition `(a, b)` of `n` with `a₁ ≥ b₁` is the V-partition `(a₁; a₂, a₃, …; b)`, and one
with `b₁ > a₁` is the unimodal sequence `a_ℓ ⋯ a₁ b₁ ⋯ b_m`. Conversely a unimodal sequence is cut
just before the first occurrence of its largest term. Hence `d(n) = u(n) + v(n)`.

## Main results

* `EnumerativeCombinatorics.card_filter_doublePartitions_le_eq_numVPartitions`: the double
  partitions with `b₁ ≤ a₁` are counted by `v(n)`.
* `EnumerativeCombinatorics.card_filter_doublePartitions_not_le_eq_numUnimodal`: the double
  partitions with `b₁ > a₁` are counted by `u(n)`.
* `EnumerativeCombinatorics.numDoublePartitions_eq_add`:
  `d(n) = u(n) + v(n)`.

## Implementation notes

A unimodal list is written as `p ++ b :: t` with `p ++ [b]` weakly increasing and `b :: t` weakly
decreasing (`isUnimodal_iff_exists_append`); among such decompositions there is exactly one in
which every term of `p` is smaller than `b` (`exists_append_cons_forall_lt` and
`eq_of_append_cons_eq_append_cons`).

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 1][stanley2012], Section 2.5.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The largest entry `arrayEntry s 0` of a nonempty multiset `s` is an element of `s`. -/
theorem arrayEntry_zero_mem {s : Multiset ℕ} (hs : s ≠ 0) : arrayEntry s 0 ∈ s := by
  unfold arrayEntry
  rw [← Multiset.mem_sort (· ≥ ·)]
  rcases h : s.sort (· ≥ ·) with _ | ⟨x, t⟩
  · exact absurd (by simpa using congrArg ((↑) : List ℕ → Multiset ℕ) h) hs
  · simp

/-- The largest entry of the empty multiset is `0`. -/
@[simp]
theorem arrayEntry_zero_zero : arrayEntry 0 0 = 0 := by
  simp [arrayEntry]

/-- If every element of `s` is less than the positive integer `c`, then so is the largest entry
`arrayEntry s 0`. -/
theorem arrayEntry_zero_lt_of_forall_lt {s : Multiset ℕ} {c : ℕ} (h : ∀ x ∈ s, x < c)
    (hc : 0 < c) : arrayEntry s 0 < c := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hc
  · exact h _ (arrayEntry_zero_mem hs)

/-- If `c ∈ s` bounds every element of `s` from above, then `c` is the largest entry
`arrayEntry s 0`. -/
theorem arrayEntry_zero_eq {s : Multiset ℕ} {c : ℕ} (hc : c ∈ s) (h : ∀ x ∈ s, x ≤ c) :
    arrayEntry s 0 = c :=
  le_antisymm (arrayEntry_le_of_forall_le h 0) (le_arrayEntry_zero hc)

/-- If `c` bounds every element of `A`, then `c` is the largest entry of `c ::ₘ A`. -/
theorem arrayEntry_cons_zero {A : Multiset ℕ} {c : ℕ} (h : ∀ a ∈ A, a ≤ c) :
    arrayEntry (c ::ₘ A) 0 = c :=
  arrayEntry_zero_eq (Multiset.mem_cons_self _ _) (by simpa using h)

/-- A multiset of natural numbers each positive and at most `0` is empty. -/
theorem eq_zero_of_forall_pos_le_zero {A : Multiset ℕ} (h : ∀ a ∈ A, 0 < a ∧ a ≤ 0) :
    A = 0 :=
  Multiset.eq_zero_of_forall_notMem fun a ha => by grind

/-- The number of double partitions `(a, b)` of `n` with `b₁ ≤ a₁` is `v(n)`
(via `(a, b) ↦ (a₁; a₂, a₃, …; b)`). -/
theorem card_filter_doublePartitions_le_eq_numVPartitions (n : ℕ) :
    #{x ∈ doublePartitions n | arrayEntry x.2 0 ≤ arrayEntry x.1 0} = numVPartitions n := by
  unfold numVPartitions
  refine card_nbij' (fun x => (arrayEntry x.1 0, x.1.erase (arrayEntry x.1 0), x.2))
    (fun y => (if y.1 = 0 then y.2.1 else y.1 ::ₘ y.2.1, y.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_doublePartitions] at hx
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
    simp only [mem_coe, mem_vPartitions]
    refine ⟨fun a ha => ⟨h1 a (Multiset.mem_of_mem_erase ha),
      le_arrayEntry_zero (Multiset.mem_of_mem_erase ha)⟩,
      fun b hb => ⟨h2 b hb, (le_arrayEntry_zero hb).trans h4⟩, ?_⟩
    rcases eq_or_ne A 0 with rfl | hA
    · simpa using h3
    · rw [Multiset.sum_erase (arrayEntry_zero_mem hA), h3]
  · rintro ⟨c, A, B⟩ hy
    simp only [mem_coe, mem_vPartitions] at hy
    obtain ⟨h1, h2, h3⟩ := hy
    simp only [coe_filter, Set.mem_ofPred_eq, mem_doublePartitions]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · obtain rfl := eq_zero_of_forall_pos_le_zero h1
      obtain rfl := eq_zero_of_forall_pos_le_zero h2
      simpa using h3
    · rw [if_neg hc.ne', arrayEntry_cons_zero fun x hx => (h1 x hx).2]
      refine ⟨⟨fun a ha => ?_, fun b hb => (h2 b hb).1, by simpa using h3⟩,
        arrayEntry_le_of_forall_le (fun b hb => (h2 b hb).2) 0⟩
      rcases Multiset.mem_cons.1 ha with rfl | ha
      exacts [hc, (h1 a ha).1]
  · rintro ⟨A, B⟩ hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_doublePartitions] at hx
    obtain ⟨⟨h1, -, -⟩, -⟩ := hx
    rcases eq_or_ne A 0 with rfl | hA
    · simp
    · simp only [if_neg (h1 _ (arrayEntry_zero_mem hA)).ne',
        Multiset.cons_erase (arrayEntry_zero_mem hA)]
  · rintro ⟨c, A, B⟩ hy
    simp only [mem_coe, mem_vPartitions] at hy
    obtain ⟨h1, -, -⟩ := hy
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · obtain rfl := eq_zero_of_forall_pos_le_zero h1
      simp
    · simp only [if_neg hc.ne', arrayEntry_cons_zero fun x hx => (h1 x hx).2,
        Multiset.erase_cons_head]

/-- A list `d` is unimodal if and only if it can be written as `p ++ b :: t` with `p ++ [b]`
weakly increasing and `b :: t` weakly decreasing. -/
theorem isUnimodal_iff_exists_append {d : List ℕ} :
    IsUnimodal d ↔ ∃ p b t, d = p ++ b :: t ∧ (p ++ [b]).Pairwise (· ≤ ·) ∧
      (b :: t).Pairwise (· ≥ ·) := by
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨d.take j, d[j], d.drop (j + 1), ?_, ?_, ?_⟩
    · rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    · rwa [List.take_concat_get']
    · rwa [← List.drop_eq_getElem_cons hj]
  · rintro ⟨p, b, t, rfl, h1, h2⟩
    exact ⟨p.length, by simp, by simpa [List.take_append, List.take_of_length_le] using h1,
      by simpa using h2⟩

/-- A decomposition `p ++ b :: t` with `p ++ [b]` weakly increasing and `b :: t` weakly
decreasing can be rewritten as `q ++ c :: u` with `q` weakly increasing, `c :: u` weakly
decreasing and every term of `q` strictly less than `c`. -/
theorem exists_append_cons_forall_lt (p : List ℕ) :
    ∀ (b : ℕ) (t : List ℕ), (p ++ [b]).Pairwise (· ≤ ·) → (b :: t).Pairwise (· ≥ ·) →
      ∃ q c u, p ++ b :: t = q ++ c :: u ∧ q.Pairwise (· ≤ ·) ∧ (c :: u).Pairwise (· ≥ ·) ∧
        ∀ x ∈ q, x < c := by
  induction p using List.reverseRecOn with
  | nil => exact fun b t _ h2 => ⟨[], b, t, rfl, .nil, h2, by simp⟩
  | append_singleton p y ih =>
    intro b t h1 h2
    rw [List.pairwise_append] at h1
    obtain ⟨h1, -, h3⟩ := h1
    have hyb : y ≤ b := h3 y (by simp) b (by simp)
    rcases hyb.lt_or_eq with hyb | rfl
    · refine ⟨p ++ [y], b, t, rfl, h1, h2, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact lt_of_le_of_lt ((List.pairwise_append.1 h1).2.2 x hx y (by simp)) hyb
      · exact List.mem_singleton.1 hx ▸ hyb
    · obtain ⟨q, c, u, he, hq, hcu, hlt⟩ := ih y (y :: t) h1 (by
        refine List.Pairwise.cons (fun z hz => ?_) h2
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [le_rfl, List.rel_of_pairwise_cons h2 hz])
      exact ⟨q, c, u, by simp [← he], hq, hcu, hlt⟩

/-- If `p ++ b :: t = p' ++ b' :: t'`, where every term of `p` is less than `b`, every term of
`p'` is less than `b'`, and `b :: t` and `b' :: t'` are weakly decreasing, then `p = p'`. -/
theorem eq_of_append_cons_eq_append_cons :
    ∀ (p p' : List ℕ) (b b' : ℕ) (t t' : List ℕ), p ++ b :: t = p' ++ b' :: t' →
      (∀ x ∈ p, x < b) → (∀ x ∈ p', x < b') → (b :: t).Pairwise (· ≥ ·) →
        (b' :: t').Pairwise (· ≥ ·) → p = p'
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | [], y :: q', b, b', t, t', h, _, hp', ht, _ => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := List.rel_of_pairwise_cons ht (by simp : b' ∈ q' ++ b' :: t')
      have h2 := hp' b (by simp)
      omega
  | y :: q, [], b, b', t, t', h, hp, _, _, ht' => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := List.rel_of_pairwise_cons ht' (by simp : b ∈ q ++ b :: t)
      have h2 := hp y (by simp)
      omega
  | y :: q, y' :: q', b, b', t, t', h, hp, hp', ht, ht' => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [eq_of_append_cons_eq_append_cons q q' b b' t t' h (fun x hx => hp x (by simp [hx]))
        (fun x hx => hp' x (by simp [hx])) ht ht']

/-- If the largest entry of `B` exceeds the largest entry of `A`, then the decreasing sort of `B`
is `b :: t` for some `b` larger than every element of `A`. -/
theorem exists_sort_eq_cons {A B : Multiset ℕ} (h : ¬ arrayEntry B 0 ≤ arrayEntry A 0) :
    ∃ b t, B.sort (· ≥ ·) = b :: t ∧ ∀ y ∈ A, y < b := by
  rcases hs : B.sort (· ≥ ·) with _ | ⟨b, t⟩
  · simp [arrayEntry, hs] at h
  · refine ⟨b, t, rfl, fun y hy => lt_of_le_of_lt (le_arrayEntry_zero hy) ?_⟩
    simpa [arrayEntry, hs] using h

/-- The number of double partitions `(a, b)` of `n` with `b₁ > a₁` is `u(n)`
(via `(a, b) ↦ a_ℓ ⋯ a₁ b₁ ⋯ b_m`). -/
theorem card_filter_doublePartitions_not_le_eq_numUnimodal (n : ℕ) :
    #{x ∈ doublePartitions n | ¬ arrayEntry x.2 0 ≤ arrayEntry x.1 0} = numUnimodal n := by
  unfold numUnimodal
  refine card_bij (fun x hx => ⟨(x.1.sort (· ≥ ·)).reverse ++ x.2.sort (· ≥ ·), fun {i} hi => by
      have := mem_doublePartitions.1 (mem_filter.1 hx).1
      simp only [List.mem_append, List.mem_reverse, Multiset.mem_sort] at hi
      rcases hi with hi | hi
      exacts [this.1 i hi, this.2.1 i hi], by
      have := mem_doublePartitions.1 (mem_filter.1 hx).1
      rw [List.sum_append, List.sum_reverse, ← Multiset.sum_coe, ← Multiset.sum_coe,
        Multiset.sort_eq, Multiset.sort_eq, this.2.2]⟩) ?_ ?_ ?_
  · rintro ⟨A, B⟩ hx
    obtain ⟨b, t, hs, hlt⟩ := exists_sort_eq_cons (mem_filter.1 hx).2
    simp only [mem_filter, mem_univ, true_and]
    rw [isUnimodal_iff_exists_append]
    refine ⟨(A.sort (· ≥ ·)).reverse, b, t, by rw [← hs], ?_,
      hs ▸ Multiset.pairwise_sort _ _⟩
    refine List.pairwise_append.2 ⟨List.pairwise_reverse.2 (Multiset.pairwise_sort _ _),
      List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    simp only [List.mem_reverse, Multiset.mem_sort, List.mem_singleton] at hx hy
    subst hy
    exact (hlt x hx).le
  · rintro ⟨A, B⟩ hx ⟨A', B'⟩ hx' he
    have he := congrArg Composition.blocks he
    dsimp only at he
    obtain ⟨b, t, hs, hlt⟩ := exists_sort_eq_cons (mem_filter.1 hx).2
    obtain ⟨b', t', hs', hlt'⟩ := exists_sort_eq_cons (mem_filter.1 hx').2
    rw [hs, hs'] at he
    have hp := eq_of_append_cons_eq_append_cons _ _ b b' t t' he
      (fun x hx => hlt x (by simpa using hx)) (fun x hx => hlt' x (by simpa using hx))
      (hs ▸ Multiset.pairwise_sort _ _) (hs' ▸ Multiset.pairwise_sort _ _)
    rw [hp] at he
    have hb := List.append_cancel_left he
    rw [← hs', ← hs] at hb
    rw [List.reverse_inj] at hp
    rw [← Multiset.sort_eq A (· ≥ ·), ← Multiset.sort_eq A' (· ≥ ·), hp,
      ← Multiset.sort_eq B (· ≥ ·), ← Multiset.sort_eq B' (· ≥ ·), hb]
  · intro α hα
    simp only [mem_filter, mem_univ, true_and] at hα
    obtain ⟨p, b, t, hd, h1, h2⟩ := isUnimodal_iff_exists_append.1 hα
    obtain ⟨q, c, u, he, hq, hcu, hlt⟩ := exists_append_cons_forall_lt p b t h1 h2
    rw [he] at hd
    have hpos : ∀ x ∈ q ++ c :: u, 0 < x := fun x hx => α.blocks_pos (hd ▸ hx)
    have hc : 0 < c := hpos c (by simp)
    have hsq : (q : Multiset ℕ).sort (· ≥ ·) = q.reverse := by
      rw [← Multiset.coe_reverse, sort_coe_of_pairwise (List.pairwise_reverse.2 hq)]
    have hsc := sort_coe_of_pairwise hcu
    have hmem : ((q : Multiset ℕ), ((c :: u : List ℕ) : Multiset ℕ)) ∈
        {x ∈ doublePartitions n | ¬ arrayEntry x.2 0 ≤ arrayEntry x.1 0} := by
      rw [mem_filter, mem_doublePartitions]
      refine ⟨⟨fun a ha => hpos a (by simp [Multiset.mem_coe.1 ha]),
        fun a ha => hpos a (by simp [Multiset.mem_coe.1 ha]), ?_⟩, ?_⟩
      · dsimp only
        rw [Multiset.sum_coe, Multiset.sum_coe, ← List.sum_append, ← hd, α.blocks_sum]
      · dsimp only
        have : arrayEntry ((c :: u : List ℕ) : Multiset ℕ) 0 = c := by
          rw [arrayEntry, hsc, List.getD_cons_zero]
        rw [this, not_le]
        exact arrayEntry_zero_lt_of_forall_lt (fun x hx => hlt x (Multiset.mem_coe.1 hx)) hc
    refine ⟨_, hmem, Composition.ext ?_⟩
    dsimp only
    rw [hsq, hsc, List.reverse_reverse, hd]

/-- The bijection `D_n → U_n ⊔ V_n` of the proof of Proposition 2.5.2, as a count:
`d(n) = u(n) + v(n)`. -/
@[enumerative_combinatorics "lem_2_5_p240_card_double_eq"]
theorem numDoublePartitions_eq_add (n : ℕ) :
    numDoublePartitions n = numUnimodal n + numVPartitions n := by
  rw [← card_filter_doublePartitions_le_eq_numVPartitions,
    ← card_filter_doublePartitions_not_le_eq_numUnimodal, add_comm, numDoublePartitions]
  exact (card_filter_add_card_filter_not _).symm

end EnumerativeCombinatorics
