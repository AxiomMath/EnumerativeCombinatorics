/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Two-line arrays

## The two-line array of an `ℕ`-matrix

The two-line array `twoLineArray A` of an `ℕ`-matrix of finite support `A : ℕ × ℕ →₀ ℕ`
(Stanley, *Enumerative Combinatorics* Vol. 2, (7.38), p. 318) is the lexicographically sorted
list in which each pair `(i, j)` occurs `A (i, j)` times. We show that it is characterized by
these two properties: a list of pairs is `twoLineArray A` if and only if it is
lexicographically sorted and has the multiset `A.toMultiset`. Consequently `A ↦ twoLineArray A`
is a bijection onto the lexicographically sorted lists.

### Main results

* `twoLineArray_spec`: the two-line array is sorted, has the right
  multiplicities, and every sorted list is the two-line array of a unique `A`.
* `EnumerativeCombinatorics.twoLineArray_eq_iff`: the characterization above.
* `EnumerativeCombinatorics.twoLineArray_add_single`: adding a lexicographically
  maximal entry appends it to the two-line array.

### References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]

## The two-line array as a multiset

The two-line array `w_A` of an `ℕ`-matrix `A` of finite support (Stanley, *Enumerative
Combinatorics* Vol. 2, (7.38), p. 318) lists the columns `(i, j)`, each `A (i, j)` times: as a
multiset it is `A.toMultiset`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

/-- The multiset of entries of `twoLineArray A` is `A.toMultiset`. -/
theorem coe_twoLineArray (A : ℕ × ℕ →₀ ℕ) :
    (twoLineArray A : Multiset (ℕ × ℕ)) = A.toMultiset := by
  unfold twoLineArray
  rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  exact Multiset.map_id' _

/-- The two-line array is lexicographically sorted. -/
theorem pairwise_twoLineArray (A : ℕ × ℕ →₀ ℕ) :
    (twoLineArray A).Pairwise (fun p q => toLex p ≤ toLex q) :=
  List.pairwise_map.2 (Multiset.pairwise_sort (A.toMultiset.map toLex) (· ≤ ·))

/-- A pair occurs in `twoLineArray A` exactly `A p` times. -/
theorem count_twoLineArray (A : ℕ × ℕ →₀ ℕ) (p : ℕ × ℕ) :
    (twoLineArray A).count p = A p := by
  -- `Finsupp.count_toMultiset` carries its own `DecidableEq` instance, hence the `convert`.
  rw [← Finsupp.count_toMultiset, ← coe_twoLineArray, Multiset.coe_count]
  convert rfl

/-- A pair lies in `twoLineArray A` if and only if it lies in the support of `A`. -/
theorem mem_twoLineArray {A : ℕ × ℕ →₀ ℕ} {p : ℕ × ℕ} :
    p ∈ twoLineArray A ↔ p ∈ A.support := by
  rw [← Multiset.mem_coe, coe_twoLineArray, Finsupp.mem_toMultiset]

/-- The length of `twoLineArray A` is the sum of the entries of `A`. -/
theorem length_twoLineArray (A : ℕ × ℕ →₀ ℕ) :
    (twoLineArray A).length = A.sum fun _ v => v := by
  rw [← Multiset.coe_card, coe_twoLineArray, Finsupp.card_toMultiset]
  rfl

/-- A list of pairs is the two-line array of `A` if and only if it is lexicographically sorted
and its multiset of entries is `A.toMultiset`. -/
theorem twoLineArray_eq_iff {A : ℕ × ℕ →₀ ℕ} {w : List (ℕ × ℕ)} :
    twoLineArray A = w ↔
      w.Pairwise (fun p q => toLex p ≤ toLex q) ∧ (w : Multiset (ℕ × ℕ)) = A.toMultiset := by
  constructor
  · rintro rfl
    exact ⟨pairwise_twoLineArray A, coe_twoLineArray A⟩
  · rintro ⟨hw, hm⟩
    refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => toLex.injective (le_antisymm hab hba))
      (pairwise_twoLineArray A) hw ?_
    rw [← Multiset.coe_eq_coe, coe_twoLineArray, hm]

/-- Adding one copy of a pair that is lexicographically at least every pair in the support of
`A` appends that pair to the two-line array. -/
theorem twoLineArray_add_single {A : ℕ × ℕ →₀ ℕ} {p : ℕ × ℕ}
    (hp : ∀ q ∈ A.support, toLex q ≤ toLex p) :
    twoLineArray (A + Finsupp.single p 1) = twoLineArray A ++ [p] := by
  rw [twoLineArray_eq_iff]
  refine ⟨List.pairwise_append.2 ⟨pairwise_twoLineArray A, List.pairwise_singleton _ _, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain rfl := List.mem_singleton.1 hb
    exact hp a (mem_twoLineArray.1 ha)
  · rw [← Multiset.coe_add, coe_twoLineArray, map_add, Finsupp.toMultiset_single, one_nsmul]
    rfl

end

/-- The two-line array of an `ℕ`-matrix (p. 318, "it is easily seen"): `twoLineArray A` is in
lexicographic order ((7.38)(a), (b)) and contains each `(i, j)` exactly `A (i, j)` times
((7.38)(c)); conversely every lexicographically ordered list of pairs is `twoLineArray A` for a
unique `A`. -/
@[enumerative_combinatorics "lem_7_11_p318_two_line_array_bij"]
theorem twoLineArray_spec :
    (∀ A : ℕ × ℕ →₀ ℕ, (twoLineArray A).Pairwise (fun p q => toLex p ≤ toLex q) ∧
      ∀ p, (twoLineArray A).count p = A p) ∧
    ∀ w : List (ℕ × ℕ), w.Pairwise (fun p q => toLex p ≤ toLex q) →
      ∃! A : ℕ × ℕ →₀ ℕ, twoLineArray A = w := by
  refine ⟨fun A => ⟨pairwise_twoLineArray A, count_twoLineArray A⟩, fun w hw => ?_⟩
  refine ⟨Multiset.toFinsupp w, twoLineArray_eq_iff.2 ⟨hw, (Multiset.toFinsupp_toMultiset _).symm⟩,
    fun B hB => ?_⟩
  rw [(twoLineArray_eq_iff.1 hB).2, Finsupp.toMultiset_toFinsupp]

end EnumerativeCombinatorics
