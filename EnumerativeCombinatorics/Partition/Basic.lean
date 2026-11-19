/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.QBinomial
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Separation.Lemmas

/-!
# Partitions, partition counts and conjugation

Sections 1.7 (pp. 65-67) and 1.8 (p. 68) of Stanley, *Enumerative Combinatorics* Vol. 1.

A partition of `n` is Mathlib's `Nat.Partition n`, which records the multiset of (positive) parts.
The book writes a partition as a weakly decreasing sequence `λ_1 ≥ λ_2 ≥ ⋯ ≥ 0`; here
`partitionPart l i` is `λ_{i+1}`, the `(i+1)`-st largest part (`0` past the last part). The
conjugate partition `λ'` has `λ'_j = #{i : λ_i ≥ j}` parts; Mathlib has the transpose of a
`YoungDiagram` but no conjugate of a `Nat.Partition`.

Main results: the recurrence for `p_k(n)`, Proposition 1.7.3 (`p(j, k, n)` are the coefficients of
the q-binomial coefficient `(j+k j)`), the inversion interpretation of `p(j, k, n)`, and the
generating functions (1.76) and (1.77).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

/-- Removing the first column of a multiset of positive parts lowers its sum by its cardinality. -/
theorem sum_filter_map_sub_one_add_card (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    ((s.map (· - 1)).filter (0 < ·)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.filter_cons]
    split_ifs with h <;> simp <;> omega

/-- A partition of `n` has at most `n` parts. -/
theorem card_parts_le {n : ℕ} (l : Nat.Partition n) : l.parts.card ≤ n := by
  have := sum_filter_map_sub_one_add_card l.parts fun x hx => l.parts_pos hx
  rw [l.parts_sum] at this
  omega

/-- Adding back a first column of length `c` to the result of removing the first column of a
multiset of `c` positive parts recovers it. -/
theorem filter_map_sub_one_map_add_one (c : ℕ) (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x)
    (hc : s.card = c) :
    ((s.map (· - 1)).filter (0 < ·)).map (· + 1) +
      Multiset.replicate (c - ((s.map (· - 1)).filter (0 < ·)).card) 1 = s := by
  rw [Multiset.filter_map, Multiset.map_map, Multiset.card_map]
  have h1 : ((s.filter ((0 < ·) ∘ (· - 1))).map ((· + 1) ∘ (· - 1))) =
      s.filter ((0 < ·) ∘ (· - 1)) := by
    conv_rhs => rw [← Multiset.map_id (s.filter _)]
    refine Multiset.map_congr rfl fun x hx => ?_
    simp only [Multiset.mem_filter, Function.comp] at hx
    simp only [Function.comp, id]
    omega
  have h2 : Multiset.replicate (c - (s.filter ((0 < ·) ∘ (· - 1))).card) 1 =
      s.filter fun x => ¬ ((0 < ·) ∘ (· - 1)) x := by
    symm
    refine Multiset.eq_replicate.2 ⟨?_, fun b hb => ?_⟩
    · have h := congrArg Multiset.card (Multiset.filter_add_not ((0 < ·) ∘ (· - 1)) s)
      rw [Multiset.card_add] at h
      omega
    · simp only [Multiset.mem_filter, Function.comp] at hb
      have := hs b hb.1
      omega
  rw [h1, h2, Multiset.filter_add_not]

/-- Removing the first column after adding one recovers a multiset of positive parts. -/
theorem map_sub_one_filter_add_replicate (m : ℕ) (t : Multiset ℕ) (ht : ∀ x ∈ t, 0 < x) :
    ((t.map (· + 1) + Multiset.replicate m 1).map (· - 1)).filter (0 < ·) = t := by
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate, Multiset.filter_add]
  simp only [Function.comp, Nat.add_sub_cancel, Multiset.map_id']
  rw [Multiset.filter_eq_self.mpr ht]
  simp only [Nat.sub_self, add_eq_left, Multiset.filter_eq_nil]
  intro a ha
  rw [Multiset.eq_of_mem_replicate ha]
  simp

/-- Removing the first column: partitions of `m + c` with exactly `c` parts, each at most `j + 1`,
correspond to partitions of `m` with at most `c` parts, each at most `j`. -/
theorem card_filter_card_parts_eq (m c j : ℕ) :
    (univ.filter fun l : Nat.Partition (m + c) =>
        l.parts.card = c ∧ ∀ i ∈ l.parts, i ≤ j + 1).card =
      (univ.filter fun l : Nat.Partition m => l.parts.card ≤ c ∧ ∀ i ∈ l.parts, i ≤ j).card := by
  refine Finset.card_bij'
    (fun l hl => ⟨(l.parts.map (· - 1)).filter (0 < ·), fun hi => (Multiset.mem_filter.1 hi).2,
      by
        have := sum_filter_map_sub_one_add_card l.parts fun x hx => l.parts_pos hx
        simp only [mem_filter, mem_univ, true_and] at hl
        rw [l.parts_sum, hl.1] at this
        omega⟩)
    (fun l hl => ⟨l.parts.map (· + 1) + Multiset.replicate (c - l.parts.card) 1,
      fun hi => by
        rcases Multiset.mem_add.1 hi with h | h
        · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
          omega
        · rw [Multiset.eq_of_mem_replicate h]
          omega,
      by
        simp only [mem_filter, mem_univ, true_and] at hl
        have h := l.parts_sum
        simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_map_add,
          Multiset.map_const', Multiset.map_id', smul_eq_mul, mul_one] at h ⊢
        omega⟩) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    refine ⟨?_, fun i hi => ?_⟩
    · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [hl.1])
    · obtain ⟨hi, hpos⟩ := Multiset.mem_filter.1 hi
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
      have := hl.2 a ha
      omega
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    refine ⟨by simp; omega, fun i hi => ?_⟩
    rcases Multiset.mem_add.1 hi with h | h
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 h
      have := hl.2 a ha
      omega
    · rw [Multiset.eq_of_mem_replicate h]
      omega
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    ext1
    exact filter_map_sub_one_map_add_one c l.parts (fun x hx => l.parts_pos hx) hl.1
  · intro l hl
    ext1
    exact map_sub_one_filter_add_replicate _ l.parts (fun x hx => l.parts_pos hx)

/-- Splitting the partitions with at most `k + 1` parts by whether they have exactly `k + 1`. -/
theorem card_filter_card_parts_le_succ (n k : ℕ) (P : Nat.Partition n → Prop) [DecidablePred P] :
    (univ.filter fun l : Nat.Partition n => l.parts.card ≤ k + 1 ∧ P l).card =
      (univ.filter fun l : Nat.Partition n => l.parts.card ≤ k ∧ P l).card +
        (univ.filter fun l : Nat.Partition n => l.parts.card = k + 1 ∧ P l).card := by
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and, ← or_and_right]
    exact and_congr_left fun _ => by omega
  · rw [Finset.disjoint_filter]
    intro l _ h1 h2
    omega

/-- `p_c(N)` with the (vacuous) extra condition that every part is at most `J ≥ N`. -/
theorem numPartitionsParts_eq_card_filter_le (N c J : ℕ) (hJ : N ≤ J) :
    numPartitionsParts N c =
      (univ.filter fun l : Nat.Partition N => l.parts.card = c ∧ ∀ i ∈ l.parts, i ≤ J).card := by
  unfold numPartitionsParts
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and, iff_self_and]
  exact fun _ i hi => (Nat.Partition.le_of_mem_parts hi).trans hJ

/-- `p_c(N) = 0` for `N < c`. -/
theorem numPartitionsParts_eq_zero_of_lt {N c : ℕ} (h : N < c) : numPartitionsParts N c = 0 := by
  unfold numPartitionsParts
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l _ hl
  have := card_parts_le l
  omega

/-- The recurrence `p_k(n) = p_{k-1}(n-1) + p_k(n-k)`, written for `k + 1` and `n + 1` (with
`p_{k+1}(0) = 0`). -/
@[enumerative_combinatorics "lem_1_7_p65_pk_recurrence"]
theorem numPartitionsParts_succ_succ (n k : ℕ) :
    numPartitionsParts (n + 1) (k + 1) =
      numPartitionsParts n k + numPartitionsParts (n - k) (k + 1) := by
  rcases le_or_gt k n with hkn | hnk
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
    rw [show m + k + 1 = m + (k + 1) by ring, Nat.add_sub_cancel,
      numPartitionsParts_eq_card_filter_le _ _ (m + k + 1) (by omega),
      numPartitionsParts_eq_card_filter_le (m + k) k (m + k + 1) le_self_add,
      numPartitionsParts_eq_card_filter_le m (k + 1) (m + k) le_self_add,
      card_filter_card_parts_eq, card_filter_card_parts_eq, card_filter_card_parts_le_succ]
  · rw [numPartitionsParts_eq_zero_of_lt (by omega), numPartitionsParts_eq_zero_of_lt hnk,
      numPartitionsParts_eq_zero_of_lt (by omega)]

/-- Splitting the partitions in a `(k+1) × (j+1)` box by whether they have `k + 1` parts:
`p(j+1, k+1, n) = p(j+1, k, n) + p(j, k+1, n-k-1)`, the last term absent when `n < k + 1`. -/
@[enumerative_combinatorics "lem_1_7_p65_box_recurrence"]
theorem numPartitionsBox_succ_succ (j k n : ℕ) :
    numPartitionsBox (j + 1) (k + 1) n =
      numPartitionsBox (j + 1) k n +
        if k + 1 ≤ n then numPartitionsBox j (k + 1) (n - (k + 1)) else 0 := by
  unfold numPartitionsBox
  rw [card_filter_card_parts_le_succ n k (fun l => ∀ i ∈ l.parts, i ≤ j + 1)]
  congr 1
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + (k + 1) := ⟨n - (k + 1), by omega⟩
    rw [Nat.add_sub_cancel, card_filter_card_parts_eq]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ hl
    have := card_parts_le l
    omega

/-- `(n n) = 1`, from the defining recurrence. -/
private theorem qBinom_self_aux (R : Type*) [Semiring R] (n : ℕ) : qBinom R n n = 1 := by
  have qBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qBinom R n k = 0 := by
    intro n k h
    induction n generalizing k with
    | zero =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rfl
    | succ n ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [qBinom, ih (by omega), ih (by omega), mul_zero, add_zero]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), ih, Nat.sub_self, pow_zero,
      one_mul, zero_add]

/-- A partition of `n` has no parts if and only if `n = 0`. -/
theorem parts_eq_zero_iff {n : ℕ} (l : Nat.Partition n) : l.parts = 0 ↔ n = 0 := by
  refine ⟨fun h => by rw [← l.parts_sum, h, Multiset.sum_zero], ?_⟩
  rintro rfl
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have h1 := l.parts_pos hx
  have h2 := Nat.Partition.le_of_mem_parts hx
  omega

/-- `p(j, 0, n) = δ_{n,0}`. -/
theorem numPartitionsBox_zero_right (j n : ℕ) :
    numPartitionsBox j 0 n = if n = 0 then 1 else 0 := by
  unfold numPartitionsBox
  split_ifs with h
  · subst h
    rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_unique]
    intro l _
    simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ hl
    exact h ((parts_eq_zero_iff l).1 (Multiset.card_eq_zero.1 (Nat.le_zero.1 hl.1)))

/-- `p(0, k, n) = δ_{n,0}`. -/
theorem numPartitionsBox_zero_left (k n : ℕ) :
    numPartitionsBox 0 k n = if n = 0 then 1 else 0 := by
  unfold numPartitionsBox
  split_ifs with h
  · subst h
    rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_unique]
    intro l _
    simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ hl
    refine h ((parts_eq_zero_iff l).1 (Multiset.eq_zero_of_forall_notMem fun x hx => ?_))
    have h1 := l.parts_pos hx
    have h2 := hl.2 x hx
    omega

/-- **Proposition 1.7.3.** `∑_n p(j, k, n) q ^ n = (j+k j)`: the coefficient of `q ^ n` in the
q-binomial coefficient `(j+k j)` is the number of partitions of `n` into at most `k` parts with
largest part at most `j`. -/
@[enumerative_combinatorics "prop_1_7_3"]
theorem coeff_qBinom_eq_numPartitionsBox (R : Type*) [Semiring R] (j k n : ℕ) :
    (qBinom R (j + k) j).coeff n = (numPartitionsBox j k n : R) := by
  induction j generalizing k n with
  | zero =>
    rw [zero_add, show qBinom R k 0 = 1 by cases k <;> rfl, numPartitionsBox_zero_left,
      coeff_one]
    split_ifs <;> simp_all
  | succ j ih =>
    induction k generalizing n with
    | zero =>
      rw [add_zero, qBinom_self_aux, numPartitionsBox_zero_right, coeff_one]
      split_ifs <;> simp_all [eq_comm]
    | succ k ihk =>
      rw [show j + 1 + (k + 1) = j + 1 + k + 1 by ring, qBinom, coeff_add, coeff_X_pow_mul', ihk,
        show j + 1 + k - j = k + 1 by omega, show j + 1 + k = j + (k + 1) by ring,
        numPartitionsBox_succ_succ]
      split_ifs <;> simp [ih]

/-- `p(j, k, n)` is the number of permutations of the multiset `{1 ^ j, 2 ^ k}` with `n`
inversions. -/
@[enumerative_combinatorics "lem_1_7_p67_box_inversions"]
theorem numPartitionsBox_eq_card_numInversions (j k n : ℕ) :
    numPartitionsBox j k n = ((wordsOf ![j, k]).filter fun w => numInversions w = n).card := by
  have h := congrArg (fun p => Polynomial.coeff p n) (sum_wordsOf_pair ℕ j k)
  simp only [finsetSum_coeff, coeff_X_pow, Finset.sum_boole,
    coeff_qBinom_eq_numPartitionsBox, Nat.cast_id] at h
  rw [← h]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => eq_comm)

/-- In a weakly decreasing list, more than `t` entries exceed `j` iff the `t`-th entry does. -/
theorem lt_countP_iff_lt_getD {L : List ℕ} (hL : L.Pairwise (· ≥ ·)) (t j : ℕ) :
    t < L.countP (fun x => decide (j < x)) ↔ j < L.getD t 0 := by
  induction L generalizing t with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    by_cases hja : j < a
    · rw [List.countP_cons_of_pos (by simpa using hja)]
      cases t with
      | zero => simpa using hja
      | succ t => simpa using ih hL.2 t
    · have h0 : L.countP (fun x => decide (j < x)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have := hL.1 x hx
        simp only [decide_eq_true_eq]
        omega
      rw [List.countP_cons_of_neg (by simpa using hja), h0]
      cases t with
      | zero => simpa using hja
      | succ t =>
        simp only [List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD]
        cases h : L[t]? with
        | none => simp
        | some x =>
          have := hL.1 x (List.mem_of_getElem? h)
          simp only [Option.getD_some]
          omega

/-- The Ferrers diagram of `λ`, read by rows and by columns: `t < #{i : λ_i > j} ↔ j < λ_{t+1}`. -/
theorem lt_card_filter_parts_iff {n : ℕ} (l : Nat.Partition n) (t j : ℕ) :
    t < (l.parts.filter (j < ·)).card ↔ j < partitionPart l t := by
  rw [← Multiset.countP_eq_card_filter, ← Multiset.sort_eq l.parts (· ≥ ·), Multiset.coe_countP]
  exact lt_countP_iff_lt_getD (Multiset.pairwise_sort _ _) t j

/-- `#{x ∈ s : x = b + 1} + #{x ∈ s : x > b + 1} = #{x ∈ s : x > b}`. -/
theorem count_add_card_filter_lt (s : Multiset ℕ) (b : ℕ) :
    s.count (b + 1) + (s.filter (b + 1 < ·)).card = (s.filter (b < ·)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Multiset.filter_cons, Multiset.card_add]
    split_ifs <;> simp <;> omega

/-- A multiset of positive naturals is determined by the numbers `#{x ∈ s : x > t}`. -/
theorem multiset_eq_of_card_filter_lt {s s' : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x)
    (hs' : ∀ x ∈ s', 0 < x) (h : ∀ t, (s.filter (t < ·)).card = (s'.filter (t < ·)).card) :
    s = s' := by
  ext a
  cases a with
  | zero =>
    rw [Multiset.count_eq_zero.mpr fun h0 => (hs 0 h0).ne rfl,
      Multiset.count_eq_zero.mpr fun h0 => (hs' 0 h0).ne rfl]
  | succ b =>
    have h1 := count_add_card_filter_lt s b
    have h2 := count_add_card_filter_lt s' b
    rw [h b, h (b + 1)] at h1
    omega

/-- `#{j : λ'_j > t} = λ_{t+1}`. -/
theorem card_filter_parts_partitionConjugate {n : ℕ} (l : Nat.Partition n) (t : ℕ) :
    ((partitionConjugate l).parts.filter (t < ·)).card = partitionPart l t := by
  have hle : partitionPart l t ≤ n := by
    unfold partitionPart
    rw [List.getD_eq_getElem?_getD]
    cases h : (l.parts.sort (· ≥ ·))[t]? with
    | none => simp
    | some x =>
      simp only [Option.getD_some]
      exact Nat.Partition.le_of_mem_parts
        ((Multiset.mem_sort _).mp (List.mem_of_getElem? h))
  simp only [partitionConjugate, Nat.Partition.ofSums, Multiset.filter_filter]
  rw [Multiset.filter_congr (q := fun x => t < x)
      fun x _ => ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩,
    Multiset.filter_map, Multiset.card_map]
  change ((range n).filter fun j => t < (l.parts.filter (j < ·)).card).card = _
  rw [Finset.filter_congr fun j _ => lt_card_filter_parts_iff l t j,
    show (range n).filter (· < partitionPart l t) = range (partitionPart l t) by
      ext j
      simp only [mem_filter, mem_range]
      omega]
  simp

/-- Conjugation is an involution: `λ'' = λ`. -/
@[enumerative_combinatorics "lem_1_8_p68_conjugate_conjugate"]
theorem partitionConjugate_partitionConjugate {n : ℕ} (l : Nat.Partition n) :
    partitionConjugate (partitionConjugate l) = l := by
  apply Nat.Partition.ext
  refine multiset_eq_of_card_filter_lt (fun x hx => (partitionConjugate _).parts_pos hx)
    (fun x hx => l.parts_pos hx) fun t => ?_
  rw [card_filter_parts_partitionConjugate]
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← lt_card_filter_parts_iff, card_filter_parts_partitionConjugate, ← lt_card_filter_parts_iff]

/-- The number of parts of `λ'` equal to `i + 1` is `λ_{i+1} - λ_{i+2}`. -/
@[enumerative_combinatorics "lem_1_8_p68_conjugate_mult"]
theorem count_parts_partitionConjugate {n : ℕ} (l : Nat.Partition n) (i : ℕ) :
    (partitionConjugate l).parts.count (i + 1) = partitionPart l i - partitionPart l (i + 1) := by
  have := count_add_card_filter_lt (partitionConjugate l).parts i
  rw [card_filter_parts_partitionConjugate, card_filter_parts_partitionConjugate] at this
  omega

/-- `λ` has at most `k` parts if and only if every part of `λ'` is at most `k`. -/
@[enumerative_combinatorics "lem_1_8_p68_parts_le_conj"]
theorem card_parts_le_iff_partitionConjugate {n : ℕ} (l : Nat.Partition n) (k : ℕ) :
    l.parts.card ≤ k ↔ ∀ i ∈ (partitionConjugate l).parts, i ≤ k := by
  have h1 : (∀ i ∈ (partitionConjugate l).parts, i ≤ k) ↔ partitionPart l k = 0 := by
    rw [← card_filter_parts_partitionConjugate, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    simp
  have h3 := lt_card_filter_parts_iff l k 0
  rw [Multiset.filter_eq_self.mpr fun x hx => l.parts_pos hx] at h3
  rw [h1]
  omega

open PowerSeries.WithPiTopology in
/-- The geometric series `∑_j q ^ (m j) = 1 / (1 - q ^ m)` for `m = i + 1`, in the coefficientwise
topology. -/
theorem tsum_X_pow_succ_mul_eq_inv (i : ℕ) :
    ∑' j : ℕ, (PowerSeries.X : PowerSeries ℚ) ^ ((i + 1) * j) =
      (1 - PowerSeries.X ^ (i + 1))⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [map_sub, map_pow])]
  simp_rw [pow_mul]
  exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

/-- The generating function of partitions with every part at most `k`:
`∑_n #{λ ⊢ n : λ_1 ≤ k} q ^ n = ∏_{i=1}^{k} 1 / (1 - q ^ i)`. -/
@[enumerative_combinatorics "lem_1_8_p68_gf_largest_le"]
theorem powerSeries_card_parts_le_eq (k : ℕ) :
    PowerSeries.mk (fun n =>
        (((univ : Finset (Nat.Partition n)).filter fun l => ∀ i ∈ l.parts, i ≤ k).card : ℚ)) =
      (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1)))⁻¹ := by
  open PowerSeries.WithPiTopology in
  have h := (Nat.Partition.hasProd_powerSeriesMk_card_restricted ℚ (· ≤ k)).tprod_eq
  rw [tprod_eq_prod (s := range k) fun b hb => by
    simp at hb
    simp
    omega] at h
  change PowerSeries.mk (fun n => ((Nat.Partition.restricted n (· ≤ k)).card : ℚ)) = _
  rw [← h, PowerSeries.eq_inv_iff_mul_eq_one (by simp [map_prod]), ← prod_mul_distrib]
  refine prod_eq_one fun i hi => ?_
  rw [if_pos (by simpa using hi), tsum_X_pow_succ_mul_eq_inv,
    PowerSeries.inv_mul_cancel _ (by simp)]

/-- (1.76): `∑_n p_{≤k}(n) q ^ n = 1 / ((1 - q)(1 - q ^ 2) ⋯ (1 - q ^ k))`, where
`p_{≤k}(n)` is the number of partitions of `n` into at most `k` parts. -/
@[enumerative_combinatorics "lem_1_8_p68_gf_parts_le"]
theorem powerSeries_card_length_le_eq (k : ℕ) :
    PowerSeries.mk (fun n =>
        (((univ : Finset (Nat.Partition n)).filter fun l => l.parts.card ≤ k).card : ℚ)) =
      (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1)))⁻¹ := by
  rw [← powerSeries_card_parts_le_eq k]
  congr 1
  funext n
  congr 1
  exact Finset.card_nbij' partitionConjugate partitionConjugate
    (fun l hl => by simpa [card_parts_le_iff_partitionConjugate] using hl)
    (fun l hl => by
      simpa [card_parts_le_iff_partitionConjugate, partitionConjugate_partitionConjugate] using hl)
    (fun l _ => partitionConjugate_partitionConjugate l)
    (fun l _ => partitionConjugate_partitionConjugate l)

open PowerSeries.WithPiTopology in
/-- (1.77): `∑_n p(n) q ^ n = ∏_{i ≥ 1} 1 / (1 - q ^ i)`. -/
@[enumerative_combinatorics "lem_1_8_p68_partition_gf"]
theorem powerSeries_numPartitions_eq_tprod :
    PowerSeries.mk (fun n => (numPartitions n : ℚ)) =
      ∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℚ)⁻¹ := by
  have h := (Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℚ fun _ => True)
  simp only [if_true, tsum_X_pow_succ_mul_eq_inv] at h
  rw [← h]
  congr 1
  funext n
  simp [numPartitions, Nat.Partition.restricted]

end EnumerativeCombinatorics
