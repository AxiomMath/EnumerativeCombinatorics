/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Double partitions, V-partitions and the maps `Γ_i`

Definitions and basic facts of Section 2.5 (pp. 238-240) of Stanley, *Enumerative Combinatorics*
Vol. 1: the entries of an array, the number of double partitions, the V-partitions with strictly
decreasing start, and the maps `Γ_i`. Unimodal sequences, double partitions and V-partitions are
in `EnumerativeCombinatorics.Definitions`.

The book writes the arrays of (2.27) and (2.28) as weakly decreasing sequences `a₁ ≥ a₂ ≥ ⋯` in
`ℕ` with finitely many nonzero terms; here such an array is the `Multiset ℕ` of its nonzero terms,
and `arrayEntry s k` is its term `a_{k+1}` (`0` past the last nonzero term). A double partition is
a pair of such arrays, and a V-partition is a triple `(c, a, b)`, with `c` the root of the array
(2.27).

We characterise membership in `D_n` and `V_n` by positivity, bound and sum conditions, compute
`arrayEntry` on weakly decreasing lists, and study the list
`a₁ + (i - 1), a₂ + (i - 2), …, a_i, a_{i+1}, …` that `Γ_i` builds from the top row `a`. If
`(c, a, b) ∈ V^i_n`, then `c > a₁ > ⋯ > a_i ≥ 0`, so `a_{k+1} ≥ i - 1 - k` for `k < i` and
`c ≥ i`; hence `n ≥ i + (i choose 2) = (i + 1 choose 2)`.

## Main definitions

* `EnumerativeCombinatorics.arrayEntry s k`: the term `a_{k+1}` of the array of `s`.
* `EnumerativeCombinatorics.vPartitionsStrict n i`: `V^i_n`.
* `EnumerativeCombinatorics.gammaMap i`: the map `Γ_i`.
* `EnumerativeCombinatorics.gammaList i a`: the list `a₁ + (i - 1), …, a_i + 0, a_{i+1}, …`.

## Main results

* `EnumerativeCombinatorics.mem_doublePartitions`: `(a, b) ∈ D_n` iff `a` and `b` have positive
  parts and `∑ a + ∑ b = n`.
* `EnumerativeCombinatorics.mem_vPartitions`: `(c, a, b) ∈ V_n` iff the parts of `a` and `b` lie
  in `[1, c]` and `c + ∑ a + ∑ b = n`.
* `EnumerativeCombinatorics.arrayEntry_coe_filter_pos`: for a weakly decreasing list `l`, the
  array of the nonzero terms of `l` has entries `l.getD k 0`.
* `EnumerativeCombinatorics.eq_of_arrayEntry_eq`: a multiset of positive integers is determined
  by its array.
* `EnumerativeCombinatorics.pairwise_gammaList`, `EnumerativeCombinatorics.sum_gammaList`,
  `EnumerativeCombinatorics.getD_gammaList`: `gammaList i a` is weakly decreasing, has sum
  `∑ a + (i choose 2)`, and has terms `a_{k+1} + (i - 1 - k)`.
* `EnumerativeCombinatorics.sum_range_arrayEntry_le_sum`: the first `i` terms of the array of a
  multiset `s` sum to at most `s.sum`.
* `EnumerativeCombinatorics.choose_two_le_of_mem_vPartitionsStrict`: every element of `V^i_n`
  has `(i + 1 choose 2) ≤ n`.

## References

* [Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012], Section 2.5
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The term `a_{k+1}` of the weakly decreasing array `a₁ ≥ a₂ ≥ ⋯` in `ℕ` whose nonzero terms
form the multiset `s`; it is `0` for `k ≥ #s`. For a partition `l`, `arrayEntry l.parts` is
`partitionPart l`. -/
@[enumerative_combinatorics "def_2_5_p239_array_entry"]
def arrayEntry (s : Multiset ℕ) (k : ℕ) : ℕ :=
  (s.sort (· ≥ ·)).getD k 0

/-- For a partition `l`, the terms of the array of `l.parts` are the parts of `l`:
`arrayEntry l.parts = partitionPart l`. -/
theorem arrayEntry_parts {n : ℕ} (l : n.Partition) : arrayEntry l.parts = partitionPart l := rfl

/-- `d(n) = #D_n`: the number of double partitions of `n`. -/
@[enumerative_combinatorics "def_2_5_p239_num_double_partitions"]
def numDoublePartitions (n : ℕ) : ℕ :=
  #(doublePartitions n)

/-- `V^i_n`: the V-partitions `(c, a, b)` of `n` with `c > a₁ > a₂ > ⋯ > a_i`; `V^0_n = V_n`. -/
@[enumerative_combinatorics "def_2_5_p239_v_partition_strict"]
def vPartitionsStrict (n i : ℕ) : Finset (ℕ × Multiset ℕ × Multiset ℕ) :=
  (vPartitions n).filter fun x =>
    ∀ k < i, arrayEntry x.2.1 k < if k = 0 then x.1 else arrayEntry x.2.1 (k - 1)

/-- A triple lies in `V^i_n` iff it is a V-partition of `n` with `c > a₁ > a₂ > ⋯ > a_i`. -/
theorem mem_vPartitionsStrict {n i : ℕ} {x : ℕ × Multiset ℕ × Multiset ℕ} :
    x ∈ vPartitionsStrict n i ↔ x ∈ vPartitions n ∧
      ∀ k < i, arrayEntry x.2.1 k < if k = 0 then x.1 else arrayEntry x.2.1 (k - 1) :=
  mem_filter

/-- `V^0_n = V_n`: with `i = 0` the strictness condition is vacuous. -/
theorem vPartitionsStrict_zero (n : ℕ) : vPartitionsStrict n 0 = vPartitions n := by
  simp [vPartitionsStrict]

/-- The map `Γ_i` (for `i ≥ 1`, from `D_{n - (i choose 2)}` to `V^{i-1}_n`): add
`i - 1, i - 2, …, 0` to `a₁, a₂, …, a_i`; if then `a₁ + i - 1 ≥ b₁`, root the array at
`a₁ + i - 1`, else root it at `b₁`. -/
@[enumerative_combinatorics "def_2_5_p239_gamma"]
def gammaMap (i : ℕ) (ab : Multiset ℕ × Multiset ℕ) : ℕ × Multiset ℕ × Multiset ℕ :=
  let e : List ℕ :=
    (List.range i).map (fun k => arrayEntry ab.1 k + (i - 1 - k)) ++ (ab.1.sort (· ≥ ·)).drop i
  if arrayEntry ab.2 0 ≤ e.headD 0 then
    (e.headD 0, (e.tail.filter (0 < ·) : Multiset ℕ), ab.2)
  else
    (arrayEntry ab.2 0, (e.filter (0 < ·) : Multiset ℕ), ((ab.2.sort (· ≥ ·)).tail : Multiset ℕ))

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-! ### Lists of natural numbers read with default `0` -/

/-- The head of a list of naturals, defaulting to `0`, plus the sum of its tail is its sum. -/
theorem headD_add_sum_tail (l : List ℕ) : l.headD 0 + l.tail.sum = l.sum := by
  cases l <;> simp

/-- The `k`-th term of the tail of `l`, padded by `0`, is the `(k + 1)`-th term of `l`. -/
theorem getD_tail (l : List ℕ) (k : ℕ) : l.tail.getD k 0 = l.getD (k + 1) 0 := by
  cases l <;> simp

/-- Removing the zero terms of a list of naturals does not change its sum. -/
theorem sum_filter_pos (l : List ℕ) : (l.filter (0 < ·)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [ih]
    · simp [List.filter_cons_of_pos (p := fun y => decide (0 < y)) (by simpa using hx), ih]

/-- For `L` at least the length of `l`, the first `L` terms of `l`, padded by `0`, sum to the sum
of `l`. -/
theorem sum_range_getD {l : List ℕ} {L : ℕ} (hL : l.length ≤ L) :
    ∑ k ∈ range L, l.getD k 0 = l.sum := by
  induction l generalizing L with
  | nil => simp
  | cons x l ih =>
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at hL; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [ih (by simpa using hL), add_comm]

/-- The first `i` terms of a list of naturals, padded by `0`, sum to at most its sum. -/
theorem sum_range_getD_le_sum (l : List ℕ) (i : ℕ) :
    ∑ k ∈ range i, l.getD k 0 ≤ l.sum := by
  induction l generalizing i with
  | nil => simp
  | cons x t ih =>
    cases i with
    | zero => simp
    | succ j =>
      rw [sum_range_succ']
      simpa [add_comm] using ih j

/-- The `k`-th term of `l`, padded by `0`, is either a member of `l` or `0`. -/
theorem getD_mem_or_eq_zero (l : List ℕ) (k : ℕ) : l.getD k 0 ∈ l ∨ l.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[k]? with _ | x
  · simp
  · exact Or.inl (List.mem_of_getElem? h)

/-- If every member of `l` is at most `c`, then so is every term of `l` padded by `0`. -/
theorem getD_le_of_forall_le {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x ≤ c) (k : ℕ) :
    l.getD k 0 ≤ c := by
  rcases getD_mem_or_eq_zero l k with h' | h'
  · exact h _ h'
  · omega

/-- The terms of a weakly decreasing list of naturals, padded by `0`, form an antitone sequence. -/
theorem antitone_getD {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    Antitone fun k => l.getD k 0 := by
  induction l with
  | nil =>
    intro j k _
    simp
  | cons x t ih =>
    rw [List.pairwise_cons] at hl
    intro j k hjk
    cases j with
    | zero =>
      cases k with
      | zero => exact le_rfl
      | succ k => simpa using getD_le_of_forall_le hl.1 k
    | succ j =>
      cases k with
      | zero => omega
      | succ k => simpa using ih hl.2 (by omega : j ≤ k)

/-- A list of naturals whose terms, padded by `0`, form an antitone sequence is weakly
decreasing. -/
theorem pairwise_of_antitone_getD {l : List ℕ} (hl : Antitone fun k => l.getD k 0) :
    l.Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro j k hj hk hjk
  simpa only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] using hl hjk.le

/-- Every member of a weakly decreasing list of naturals is at most its head. -/
theorem le_headD_of_mem {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {y : ℕ} (hy : y ∈ l) :
    y ≤ l.headD 0 := by
  cases l with
  | nil => simp at hy
  | cons x l =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · exact hl.1 y hy

/-- Every member of the tail of a weakly decreasing list of naturals is at most its head. -/
theorem le_headD_of_mem_tail {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {y : ℕ}
    (hy : y ∈ l.tail) : y ≤ l.headD 0 :=
  le_headD_of_mem hl (List.mem_of_mem_tail hy)

/-- Removing the zero terms of a weakly decreasing list of naturals does not change its terms
padded by `0`. -/
theorem getD_filter_pos {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (k : ℕ) :
    (l.filter (0 < ·)).getD k 0 = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp
  | cons x t ih =>
    rw [List.pairwise_cons] at hl
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · have ht : ∀ y ∈ t, y ≤ 0 := hl.1
      have hf : t.filter (0 < ·) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simpa using ht y hy
      rw [List.filter_cons_of_neg (by simp), hf]
      cases k with
      | zero => simp
      | succ k =>
        simpa using (getD_le_of_forall_le ht k).antisymm (Nat.zero_le _) |>.symm
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      cases k with
      | zero => simp
      | succ k => simpa using ih hl.2 k

/-- Two lists of positive naturals with the same terms padded by `0` are equal. -/
theorem eq_of_getD_eq {l m : List ℕ} (hl : ∀ x ∈ l, 0 < x) (hm : ∀ x ∈ m, 0 < x)
    (h : ∀ k, l.getD k 0 = m.getD k 0) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons y u =>
      have := h 0
      have := hm y (by simp)
      simp_all
  | cons x t ih =>
    cases m with
    | nil =>
      have := h 0
      have := hl x (by simp)
      simp_all
    | cons y u =>
      have h0 : x = y := by simpa using h 0
      have ht : ∀ z ∈ t, 0 < z := fun z hz => hl z (List.mem_cons_of_mem _ hz)
      have hu : ∀ z ∈ u, 0 < z := fun z hz => hm z (List.mem_cons_of_mem _ hz)
      rw [h0, ih ht hu (fun k => by simpa using h (k + 1))]

/-! ### Arrays -/

/-- Sorting a weakly decreasing list `l`, viewed as a multiset, in decreasing order gives back
`l`. -/
theorem sort_coe_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort, List.mergeSort_eq_self _ hl]

/-- The array of a weakly decreasing list `l`, viewed as a multiset, has entries `l.getD k 0`. -/
theorem arrayEntry_coe {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (k : ℕ) :
    arrayEntry (l : Multiset ℕ) k = l.getD k 0 := by
  rw [arrayEntry, sort_coe_of_pairwise hl]

/-- The array of the nonzero terms of a weakly decreasing list `l` has entries `l.getD k 0`. -/
theorem arrayEntry_coe_filter_pos {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (k : ℕ) :
    arrayEntry ((l.filter (0 < ·) : List ℕ) : Multiset ℕ) k = l.getD k 0 := by
  rw [arrayEntry_coe (hl.filter _), getD_filter_pos hl]

/-- The entries of the array of a multiset form a weakly decreasing sequence. -/
theorem antitone_arrayEntry (s : Multiset ℕ) : Antitone (arrayEntry s) :=
  antitone_getD (Multiset.pairwise_sort s _)

/-- The first entry of the array of `s` is the head of `s` sorted in decreasing order. -/
theorem arrayEntry_zero_eq_headD (s : Multiset ℕ) :
    arrayEntry s 0 = (s.sort (· ≥ ·)).headD 0 := by
  rw [arrayEntry, List.headD_eq_getD]

/-- Every member of `s` is at most the first entry of its array. -/
theorem le_arrayEntry_zero {s : Multiset ℕ} {y : ℕ} (hy : y ∈ s) : y ≤ arrayEntry s 0 := by
  rw [arrayEntry_zero_eq_headD]
  exact le_headD_of_mem (Multiset.pairwise_sort s _) ((Multiset.mem_sort _).mpr hy)

/-- If every member of `s` is at most `c`, then so is every entry of its array. -/
theorem arrayEntry_le_of_forall_le {s : Multiset ℕ} {c : ℕ} (h : ∀ x ∈ s, x ≤ c) (k : ℕ) :
    arrayEntry s k ≤ c :=
  getD_le_of_forall_le (fun x hx => h x ((Multiset.mem_sort _).mp hx)) k

/-- The array of `s` vanishes from index `s.card` on. -/
theorem arrayEntry_eq_zero_of_card_le {s : Multiset ℕ} {k : ℕ} (hk : s.card ≤ k) :
    arrayEntry s k = 0 := by
  rw [arrayEntry, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hk)]
  rfl

/-- For `L ≥ s.card`, the first `L` entries of the array of `s` sum to the sum of `s`. -/
theorem sum_range_arrayEntry {s : Multiset ℕ} {L : ℕ} (hL : s.card ≤ L) :
    ∑ k ∈ range L, arrayEntry s k = s.sum := by
  simp only [arrayEntry]
  rw [sum_range_getD (by simpa using hL), ← Multiset.sum_coe, Multiset.sort_eq]

/-- A multiset of positive integers is determined by its array. -/
theorem eq_of_arrayEntry_eq {s t : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (ht : ∀ x ∈ t, 0 < x)
    (h : ∀ k, arrayEntry s k = arrayEntry t k) : s = t := by
  rw [← Multiset.sort_eq s (· ≥ ·), ← Multiset.sort_eq t (· ≥ ·),
    eq_of_getD_eq (fun x hx => hs x ((Multiset.mem_sort _).mp hx))
      (fun x hx => ht x ((Multiset.mem_sort _).mp hx)) h]

/-! ### Double partitions and V-partitions -/

/-- A pair `(a, b)` of multisets lies in `D_n` iff `a` and `b` have positive parts and
`∑ a + ∑ b = n`. -/
theorem mem_doublePartitions {n : ℕ} {x : Multiset ℕ × Multiset ℕ} :
    x ∈ doublePartitions n ↔
      (∀ a ∈ x.1, 0 < a) ∧ (∀ b ∈ x.2, 0 < b) ∧ x.1.sum + x.2.sum = n := by
  simp only [doublePartitions, mem_biUnion, mem_image, mem_product, mem_univ, true_and,
    HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨p, hp, q, rfl⟩
    exact ⟨fun a ha => q.1.parts_pos ha, fun b hb => q.2.parts_pos hb, by
      rw [q.1.parts_sum, q.2.parts_sum, hp]⟩
  · rintro ⟨h1, h2, h⟩
    exact ⟨(x.1.sum, x.2.sum), h, (⟨x.1, fun h => h1 _ h, rfl⟩, ⟨x.2, fun h => h2 _ h, rfl⟩), rfl⟩

/-- A triple `(c, a, b)` lies in `V_n` iff the parts of `a` and `b` lie in `[1, c]` and
`c + ∑ a + ∑ b = n`. -/
theorem mem_vPartitions {n : ℕ} {y : ℕ × Multiset ℕ × Multiset ℕ} :
    y ∈ vPartitions n ↔ (∀ a ∈ y.2.1, 0 < a ∧ a ≤ y.1) ∧ (∀ b ∈ y.2.2, 0 < b ∧ b ≤ y.1) ∧
      y.1 + y.2.1.sum + y.2.2.sum = n := by
  obtain ⟨c, a, b⟩ := y
  simp only [vPartitions, mem_biUnion, mem_range, mem_image, mem_filter, mem_doublePartitions]
  constructor
  · rintro ⟨c', hc', ab, ⟨⟨h1, h2, hs⟩, h3, h4⟩, he⟩
    cases he
    refine ⟨fun x hx => ⟨h1 x hx, h3 x hx⟩, fun x hx => ⟨h2 x hx, h4 x hx⟩, ?_⟩
    dsimp only at hs hc' ⊢
    omega
  · rintro ⟨h1, h2, hs⟩
    exact ⟨c, by omega, (a, b),
      ⟨⟨fun x hx => (h1 x hx).1, fun x hx => (h2 x hx).1, by dsimp only at hs ⊢; omega⟩,
        fun x hx => (h1 x hx).2, fun x hx => (h2 x hx).2⟩, rfl⟩

/-! ### The top row of `Γ_i` -/

/-- The list `a₁ + (i - 1), a₂ + (i - 2), …, a_i + 0, a_{i+1}, a_{i+2}, …` that `Γ_i` builds from
the array `a`. -/
def gammaList (i : ℕ) (a : Multiset ℕ) : List ℕ :=
  (List.range i).map (fun k => arrayEntry a k + (i - 1 - k)) ++ (a.sort (· ≥ ·)).drop i

/-- `gammaMap i (a, b)` in terms of `gammaList i a`: if the first entry of the array of `b` is at
most the head `h` of `gammaList i a`, it is the triple of `h`, the nonzero terms of the tail of
`gammaList i a`, and `b`; otherwise it is the triple of that first entry, the nonzero terms of
`gammaList i a`, and `b` with its largest part removed. -/
theorem gammaMap_eq (i : ℕ) (ab : Multiset ℕ × Multiset ℕ) :
    gammaMap i ab =
      if arrayEntry ab.2 0 ≤ (gammaList i ab.1).headD 0 then
        ((gammaList i ab.1).headD 0, (((gammaList i ab.1).tail.filter (0 < ·) : List ℕ) :
          Multiset ℕ), ab.2)
      else
        (arrayEntry ab.2 0, (((gammaList i ab.1).filter (0 < ·) : List ℕ) : Multiset ℕ),
          ((ab.2.sort (· ≥ ·)).tail : Multiset ℕ)) :=
  rfl

/-- `gammaList i a` is the list of `arrayEntry a k + (i - 1 - k)` for `k < max i a.card`. -/
theorem gammaList_eq_map_range (i : ℕ) (a : Multiset ℕ) :
    gammaList i a =
      (List.range (max i a.card)).map (fun k => arrayEntry a k + (i - 1 - k)) := by
  apply List.ext_getElem
  · simp only [gammaList, List.length_append, List.length_map, List.length_range,
      List.length_drop, Multiset.length_sort]
    omega
  · intro k hk _
    simp only [gammaList, List.getElem_append, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range, List.getElem_drop]
    split_ifs with h
    · rfl
    · have hk' : k < (a.sort (· ≥ ·)).length := by
        simp only [gammaList, List.length_append, List.length_map, List.length_range,
          List.length_drop] at hk
        omega
      rw [arrayEntry, List.getD_eq_getElem _ _ hk']
      simp only [show i + (k - i) = k by omega, show i - 1 - k = 0 by omega, add_zero]

/-- `gammaList i a` is weakly decreasing. -/
theorem pairwise_gammaList (i : ℕ) (a : Multiset ℕ) : (gammaList i a).Pairwise (· ≥ ·) := by
  rw [gammaList_eq_map_range, List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {j k} hjk => ?_
  have := antitone_arrayEntry a hjk.le
  omega

/-- The `k`-th term of `gammaList i a`, padded by `0`, is `arrayEntry a k + (i - 1 - k)`. -/
theorem getD_gammaList (i : ℕ) (a : Multiset ℕ) (k : ℕ) :
    (gammaList i a).getD k 0 = arrayEntry a k + (i - 1 - k) := by
  rw [gammaList]
  by_cases hk : k < i
  · rw [List.getD_append _ _ _ _ (by simpa using hk),
      List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD,
      List.getElem?_drop, List.length_map, List.length_range, Nat.add_sub_cancel' (by omega),
      ← List.getD_eq_getElem?_getD]
    simp only [arrayEntry]
    omega

/-- The first `i` terms of `gammaList i a` are strictly decreasing. -/
theorem getD_succ_gammaList_lt {i : ℕ} (a : Multiset ℕ) {k : ℕ} (hk : k + 1 < i) :
    (gammaList i a).getD (k + 1) 0 < (gammaList i a).getD k 0 := by
  rw [getD_gammaList, getD_gammaList]
  have := antitone_arrayEntry a (by omega : k ≤ k + 1)
  omega

/-- The sum of `gammaList i a` is `∑ a + (i choose 2)`. -/
theorem sum_gammaList (i : ℕ) (a : Multiset ℕ) : (gammaList i a).sum = a.sum + i.choose 2 := by
  rw [gammaList_eq_map_range]
  change ∑ k ∈ range (max i a.card), (arrayEntry a k + (i - 1 - k)) = _
  rw [Finset.sum_add_distrib, sum_range_arrayEntry (le_max_right _ _)]
  congr 1
  obtain ⟨m, hm⟩ : ∃ m, max i a.card = i + m := ⟨max i a.card - i, by omega⟩
  rw [hm, Finset.sum_range_add, Finset.sum_eq_zero (s := range m) (fun x _ => by omega),
    add_zero, Finset.sum_range_reflect (fun k => k) i, Finset.sum_range_id,
    Nat.choose_two_right]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- The first `i` terms `a₁, …, a_i` of the array of `s` sum to at most `∑ s`. -/
theorem sum_range_arrayEntry_le_sum (s : Multiset ℕ) (i : ℕ) :
    ∑ k ∈ range i, arrayEntry s k ≤ s.sum := by
  have h := sum_range_getD_le_sum (s.sort (· ≥ ·)) i
  have hs : ((s.sort (· ≥ ·) : List ℕ) : Multiset ℕ).sum = s.sum := by
    rw [Multiset.sort_eq]
  rw [Multiset.sum_coe] at hs
  simpa [arrayEntry, hs] using h

/-- Every element of `V^i_n` has weight `n` with `(i + 1).choose 2 ≤ n`. -/
theorem choose_two_le_of_mem_vPartitionsStrict {n i : ℕ} {x : ℕ × Multiset ℕ × Multiset ℕ}
    (h : x ∈ vPartitionsStrict n i) : (i + 1).choose 2 ≤ n := by
  rw [vPartitionsStrict, mem_filter] at h
  obtain ⟨hx, hstrict⟩ := h
  have hw := (mem_vPartitions.mp hx).2.2
  set e : ℕ → ℕ := fun k => if k = 0 then x.1 else arrayEntry x.2.1 (k - 1) with he
  have hdec : ∀ k < i, e (k + 1) < e k := fun k hk => by
    simpa [he] using hstrict k hk
  have hlow : ∀ m ≤ i, m ≤ e (i - m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hdec (i - (m + 1)) (by omega)
      rw [show i - (m + 1) + 1 = i - m by omega] at h2
      omega
  have hc : i ≤ x.1 := by simpa [he] using hlow i le_rfl
  have ha : ∀ k < i, i - 1 - k ≤ arrayEntry x.2.1 k := by
    intro k hk
    have := hlow (i - 1 - k) (by omega)
    rw [show i - (i - 1 - k) = k + 1 by omega] at this
    simpa [he] using this
  have hsum : ∑ k ∈ range i, (i - 1 - k) ≤ x.2.1.sum :=
    (sum_le_sum fun k hk => ha k (mem_range.mp hk)).trans (sum_range_arrayEntry_le_sum _ _)
  have hreflect : ∑ k ∈ range i, (i - 1 - k) = i.choose 2 := by
    rw [sum_range_reflect (fun k => k) i, sum_range_id, Nat.choose_two_right]
  have hchoose : (i + 1).choose 2 = i + i.choose 2 := by
    have := Nat.choose_succ_succ' i 1
    rw [Nat.choose_one_right] at this
    exact this
  omega

end EnumerativeCombinatorics
