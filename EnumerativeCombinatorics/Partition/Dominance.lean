/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.Restricted

/-!
# Dominance order and reverse lexicographic order

The facts about the two orders on `Par(n)` of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), pp. 288-289, that the proof of Theorem 7.4.4 uses:

* a partition is determined by its sequence of parts `λ_1, λ_2, …`;
* dominance order `DominanceLE` is a partial order on `Par(n)` (p. 288);
* conjugation reverses dominance: `μ ≤ λ ↔ λ' ≤ μ'` (p. 288);
* reverse lexicographic order `RevLexLE` is a linear order on `Par(n)` (p. 289);
* reverse lexicographic order extends dominance order (p. 289).

Parts are `0`-indexed: the book's `λ_i` is `partitionPart λ (i - 1)`.

The partial sums of the conjugate are computed by reading the Ferrers diagram by columns:
`λ'_1 + ⋯ + λ'_i = ∑_k min(λ_k, i)` (`sum_range_partitionPart_partitionConjugate`). For every
`m`, `∑_k min(λ_k, i) + (λ_1 + ⋯ + λ_m) ≤ m i + n`, with equality when `m = λ'_{i+1}`; together
with dominance this gives that conjugation reverses dominance.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The conjugate's `t`-th part counts the rows of length exceeding `t`. -/
theorem partitionPart_partitionConjugate_eq_card {n : ℕ} (l : n.Partition) (t : ℕ) :
    partitionPart (partitionConjugate l) t =
      ((range n).filter fun k => t < partitionPart l k).card := by
  rw [Finset.filter_congr fun k _ =>
      lt_partitionPart_iff_lt_partitionPart_partitionConjugate l t k,
    show (range n).filter (· < partitionPart (partitionConjugate l) t) =
        range (partitionPart (partitionConjugate l) t) by
      ext k; simp only [mem_filter, mem_range]
      have := partitionPart_le (partitionConjugate l) t; omega]
  simp

/-- `λ'_1 + ⋯ + λ'_i = ∑_{k < n} min(λ_{k+1}, i)`. -/
theorem sum_range_partitionPart_partitionConjugate {n : ℕ} (l : n.Partition) (i : ℕ) :
    ∑ t ∈ range i, partitionPart (partitionConjugate l) t =
      ∑ k ∈ range n, min (partitionPart l k) i := by
  simp_rw [partitionPart_partitionConjugate_eq_card, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.card_filter, show (range i).filter (· < partitionPart l k) =
      range (min (partitionPart l k) i) by ext t; simp [and_comm]]
  simp

/-- The parts of the conjugate below index `n` sum to `n`. -/
theorem sum_range_partitionPart_partitionConjugate_self {n : ℕ} (l : n.Partition) :
    ∑ t ∈ range n, partitionPart (partitionConjugate l) t = n := by
  have h := sum_range_card_filter_parts l
  change ∑ j ∈ range n, (l.parts.filter (j < ·)).card = n at h
  refine (Finset.sum_congr rfl fun t _ => ?_).trans h
  rw [← card_filter_parts_partitionConjugate, partitionConjugate_partitionConjugate]

/-- The parts of a partition of `n` below index `n` sum to `n`. -/
theorem sum_range_partitionPart_self {n : ℕ} (l : n.Partition) :
    ∑ k ∈ range n, partitionPart l k = n := by
  refine Eq.trans ?_ (sum_range_partitionPart_partitionConjugate_self l)
  rw [sum_range_partitionPart_partitionConjugate]
  exact Finset.sum_congr rfl fun k _ => (min_eq_left (partitionPart_le l k)).symm

/-- `∑_{k<n} min(λ_{k+1}, i) + (λ_1 + ⋯ + λ_m) ≤ m i + n` for `m ≤ n`. -/
theorem sum_min_add_sum_le {n : ℕ} (l : n.Partition) (i : ℕ) {m : ℕ} (hm : m ≤ n) :
    ∑ k ∈ range n, min (partitionPart l k) i + ∑ k ∈ range m, partitionPart l k ≤
      m * i + n := by
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  conv_rhs => rw [← sum_range_partitionPart_self l, ← Finset.sum_range_add_sum_Ico _ hm]
  have h1 : ∑ k ∈ range m, min (partitionPart l k) i ≤ m * i := by
    calc ∑ k ∈ range m, min (partitionPart l k) i ≤ ∑ _k ∈ range m, i :=
          Finset.sum_le_sum fun k _ => min_le_right _ _
      _ = m * i := by simp
  have h2 : ∑ k ∈ Ico m n, min (partitionPart l k) i ≤ ∑ k ∈ Ico m n, partitionPart l k :=
    Finset.sum_le_sum fun k _ => min_le_left _ _
  omega

/-- Equality in `sum_min_add_sum_le` holds for `m = λ'_{i+1}`. -/
theorem sum_min_add_sum_partitionConjugate {n : ℕ} (l : n.Partition) (i : ℕ) :
    ∑ k ∈ range n, min (partitionPart l k) i +
        ∑ k ∈ range (partitionPart (partitionConjugate l) i), partitionPart l k =
      partitionPart (partitionConjugate l) i * i + n := by
  set m := partitionPart (partitionConjugate l) i
  have hm : m ≤ n := partitionPart_le _ _
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  conv_rhs => rw [← sum_range_partitionPart_self l, ← Finset.sum_range_add_sum_Ico _ hm]
  have h1 : ∑ k ∈ range m, min (partitionPart l k) i = m * i := by
    rw [Finset.sum_congr rfl fun k hk => min_eq_right (le_of_lt
      ((lt_partitionPart_iff_lt_partitionPart_partitionConjugate l i k).mpr
        (mem_range.mp hk)))]
    rw [sum_const, card_range, smul_eq_mul]
  have h2 : ∑ k ∈ Ico m n, min (partitionPart l k) i = ∑ k ∈ Ico m n, partitionPart l k := by
    refine Finset.sum_congr rfl fun k hk => min_eq_left ?_
    have := (lt_partitionPart_iff_lt_partitionPart_partitionConjugate l i k).not.mpr
      (by simp only [mem_Ico] at hk; omega)
    omega
  omega

/-- Conjugation reverses dominance (one direction). -/
theorem dominanceLE_partitionConjugate_of_dominanceLE {n : ℕ} {μ l : n.Partition}
    (h : DominanceLE μ l) : DominanceLE (partitionConjugate l) (partitionConjugate μ) := by
  intro i
  rw [sum_range_partitionPart_partitionConjugate, sum_range_partitionPart_partitionConjugate]
  have e := sum_min_add_sum_partitionConjugate μ i
  have le := sum_min_add_sum_le l i (partitionPart_le (partitionConjugate μ) i)
  have hd := h (partitionPart (partitionConjugate μ) i)
  omega

/-- The first index of difference is unique. -/
theorem revLex_index_unique {n : ℕ} {μ l : n.Partition} {i i' : ℕ}
    (h : ∀ j < i, partitionPart μ j = partitionPart l j)
    (hi : partitionPart μ i ≠ partitionPart l i)
    (h' : ∀ j < i', partitionPart μ j = partitionPart l j)
    (hi' : partitionPart μ i' ≠ partitionPart l i') : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd (h' i hlt) hi
  · exact heq
  · exact absurd (h i' hgt) hi'

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- A partition is determined by its parts: if `μ_i = λ_i` for every `i`, then `μ = λ`. -/
@[enumerative_combinatorics "lem_7_2_p288_partitionPart_injective"]
theorem partitionPart_injective (n : ℕ) :
    Function.Injective (partitionPart : n.Partition → ℕ → ℕ) := by
  intro μ l h
  apply Nat.Partition.ext
  refine multiset_eq_of_card_filter_lt (fun x hx => μ.parts_pos hx)
    (fun x hx => l.parts_pos hx) fun t => ?_
  refine eq_of_forall_lt_iff fun k => ?_
  rw [lt_card_filter_parts_iff, lt_card_filter_parts_iff, h]

/-- Two partitions with the same partial sums of parts are equal. -/
theorem eq_of_sum_range_partitionPart_eq {n : ℕ} {μ l : n.Partition}
    (h : ∀ i, ∑ j ∈ Finset.range i, partitionPart μ j = ∑ j ∈ Finset.range i, partitionPart l j) :
    μ = l := by
  refine partitionPart_injective n (funext fun i => ?_)
  have := h (i + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h i] at this
  omega

/-- Two distinct partitions differ at a first index. -/
theorem exists_partitionPart_ne_of_ne {n : ℕ} {μ l : n.Partition} (h : μ ≠ l) :
    ∃ i, (∀ j < i, partitionPart μ j = partitionPart l j) ∧
      partitionPart μ i ≠ partitionPart l i := by
  have hex : ∃ i, partitionPart μ i ≠ partitionPart l i := by
    by_contra hc
    push Not at hc
    exact h (partitionPart_injective n (funext hc))
  classical
  exact ⟨Nat.find hex, fun j hj => not_not.mp (Nat.find_min hex hj), Nat.find_spec hex⟩

/-- Dominance order is a partial order on `Par(n)` (p. 288). -/
@[enumerative_combinatorics "lem_7_2_p288_dominance_partialOrder"]
theorem isPartialOrder_dominanceLE (n : ℕ) : IsPartialOrder n.Partition DominanceLE where
  refl _ _ := le_rfl
  trans _ _ _ h₁ h₂ i := (h₁ i).trans (h₂ i)
  antisymm _ _ h₁ h₂ := eq_of_sum_range_partitionPart_eq fun i => le_antisymm (h₁ i) (h₂ i)

/-- Conjugation is an anti-automorphism of dominance order (p. 288): `μ ≤ λ` if and only if
`λ' ≤ μ'`. -/
@[enumerative_combinatorics "lem_7_2_p288_conjugate_antitone"]
theorem dominanceLE_iff_partitionConjugate {n : ℕ} (μ l : n.Partition) :
    DominanceLE μ l ↔ DominanceLE (partitionConjugate l) (partitionConjugate μ) := by
  refine ⟨dominanceLE_partitionConjugate_of_dominanceLE, fun h => ?_⟩
  have := dominanceLE_partitionConjugate_of_dominanceLE h
  rwa [partitionConjugate_partitionConjugate, partitionConjugate_partitionConjugate] at this

/-- Reverse lexicographic order is a linear order on `Par(n)` (p. 289). -/
@[enumerative_combinatorics "lem_7_2_p289_revlex_linear"]
theorem isLinearOrder_revLexLE (n : ℕ) : IsLinearOrder n.Partition RevLexLE where
  refl _ := Or.inl rfl
  trans a b c hab hbc := by
    rcases hab with rfl | ⟨i, hi, hlt⟩
    · exact hbc
    rcases hbc with rfl | ⟨i', hi', hlt'⟩
    · exact Or.inr ⟨i, hi, hlt⟩
    refine Or.inr ⟨min i i', fun j hj => ?_, ?_⟩
    · rw [hi j (lt_of_lt_of_le hj (min_le_left _ _)),
        hi' j (lt_of_lt_of_le hj (min_le_right _ _))]
    · rcases lt_trichotomy i i' with h | h | h
      · rw [min_eq_left h.le, ← hi' i h]; exact hlt
      · subst h; rw [min_self]; exact hlt.trans hlt'
      · rw [min_eq_right h.le, hi i' h]; exact hlt'
  antisymm a b hab hba := by
    rcases hab with rfl | ⟨i, hi, hlt⟩
    · rfl
    rcases hba with h | ⟨i', hi', hlt'⟩
    · exact h.symm
    have := revLex_index_unique hi hlt.ne (fun j hj => (hi' j hj).symm) hlt'.ne'
    subst this
    exact absurd hlt' (lt_asymm hlt)
  total a b := by
    by_cases h : a = b
    · exact Or.inl (Or.inl h)
    obtain ⟨i, hi, hne⟩ := exists_partitionPart_ne_of_ne h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Or.inr ⟨i, hi, hlt⟩)
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hi j hj).symm, hgt⟩)

/-- Reverse lexicographic order is a linear extension of dominance order (p. 289): `μ ≤ λ`
implies `μ ≤^R λ`. -/
@[enumerative_combinatorics "lem_7_2_p289_dominance_le_revlex"]
theorem revLexLE_of_dominanceLE {n : ℕ} {μ l : n.Partition} (h : DominanceLE μ l) :
    RevLexLE μ l := by
  by_cases he : μ = l
  · exact Or.inl he
  obtain ⟨i, hi, hne⟩ := exists_partitionPart_ne_of_ne he
  refine Or.inr ⟨i, hi, lt_of_le_of_ne ?_ hne⟩
  have hs := h (i + 1)
  have he' : ∑ j ∈ Finset.range i, partitionPart μ j = ∑ j ∈ Finset.range i, partitionPart l j :=
    Finset.sum_congr rfl fun j hj => hi j (Finset.mem_range.mp hj)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, he'] at hs
  omega

end EnumerativeCombinatorics
