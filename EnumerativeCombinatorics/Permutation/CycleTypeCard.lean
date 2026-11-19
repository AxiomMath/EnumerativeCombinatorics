/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Cycle types, `z_λ` and `ε_λ`

Section 7.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 298-299.
The cycle type `ρ(w) ⊢ n` of `w ∈ 𝔖_n` is Mathlib's `Equiv.Perm.partition` (fixed points
included). Since `w.partition` is a partition of `Fintype.card (Fin n)` rather than of `n`, the
condition `ρ(w) = λ` for `λ ⊢ n` is written `w.partition.parts = λ.parts`. The number of
permutations of cycle type `ρ` is `n!/z_ρ` ((7.18)), `z_λ` is the order of the centralizer of a
permutation of cycle type `λ` (Proposition 7.7.3), `ε_λ = (-1)^{n - ℓ(λ)}` ((7.19)) and
`ε_{ρ(w)}` is the sign of `w`.

## Main results

* `EnumerativeCombinatorics.card_partition_eq_div_zee`: (7.18).
* `EnumerativeCombinatorics.exists_partition_parts_eq`: every `λ ⊢ n` is a cycle type.
* `EnumerativeCombinatorics.card_commute_eq_zee`: Proposition 7.7.3.
* `EnumerativeCombinatorics.partitionSign_eq`: (7.19), `ε_λ = (-1)^{n - ℓ(λ)}`.
* `EnumerativeCombinatorics.sign_eq_partitionSign`: `ε_{ρ(w)} = sgn w`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- `z_μ` is the product of the parts of `μ` times the product of the factorials of the
multiplicities. -/
theorem zee_eq_prod_mul_prod_factorial {n : ℕ} (μ : n.Partition) :
    zee μ = μ.parts.prod * ∏ i ∈ μ.parts.toFinset, (μ.parts.count i).factorial := by
  rw [zee, Finset.prod_mul_distrib, ← Finset.prod_multiset_count]

/-- Adding `k` parts equal to `1` to a multiset of parts `≥ 2` multiplies the product of the
factorials of the multiplicities by `k!`. -/
theorem prod_count_factorial_add_replicate_one {m : Multiset ℕ} (hm : ∀ a ∈ m, 2 ≤ a) (k : ℕ) :
    ∏ i ∈ (m + Multiset.replicate k 1).toFinset,
        ((m + Multiset.replicate k 1).count i).factorial =
      k.factorial * ∏ i ∈ m.toFinset, (m.count i).factorial := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h1 : (1 : ℕ) ∉ m.toFinset := fun h => by
    have := hm 1 (Multiset.mem_toFinset.1 h)
    omega
  have hset : (m + Multiset.replicate k 1).toFinset = insert 1 m.toFinset := by
    ext i
    simp [hk.ne', or_comm]
  rw [hset, Finset.prod_insert h1]
  congr 1
  · rw [Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero.2 fun h => h1 (Multiset.mem_toFinset.2 h), zero_add]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi1 : i ≠ 1 := by
      rintro rfl
      exact h1 hi
    rw [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hi1), add_zero]

/-- `z` of the cycle type of `w` is the order of the centralizer of `w`. -/
theorem zee_partition_eq_nat_card_centralizer {α : Type*} [Fintype α] [DecidableEq α]
    (w : Equiv.Perm α) : zee w.partition = Nat.card (Subgroup.centralizer {w}) := by
  rw [zee_eq_prod_mul_prod_factorial, Equiv.Perm.nat_card_centralizer, Equiv.Perm.parts_partition,
    ← Equiv.Perm.sum_cycleType,
    prod_count_factorial_add_replicate_one fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha]
  simp only [Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
  ring

/-- The cycle type of `w` is `ρ` exactly when the cycles of length `≥ 2` of `w` are the parts
`≥ 2` of `ρ`. -/
theorem partition_parts_eq_iff {n : ℕ} (ρ : n.Partition) (w : Equiv.Perm (Fin n)) :
    w.partition.parts = ρ.parts ↔ w.cycleType = ρ.parts.filter (2 ≤ ·) := by
  refine ⟨fun h => by rw [← h, Equiv.Perm.filter_parts_partition_eq_cycleType], fun h => ?_⟩
  rw [Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType, h, Fintype.card_fin]
  conv_rhs => rw [← Multiset.filter_add_not (2 ≤ ·) ρ.parts]
  congr 1
  have hone : ∀ b ∈ ρ.parts.filter (fun a => ¬ 2 ≤ a), b = 1 := fun b hb => by
    rw [Multiset.mem_filter] at hb
    have := ρ.parts_pos hb.1
    omega
  have hrep := Multiset.eq_replicate_card.2 hone
  have hsum := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) ρ.parts)
  rw [Multiset.sum_add, ρ.parts_sum, hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  rw [hrep]
  congr 1
  omega

/-- Every `λ ⊢ n` is the cycle type of some permutation of `Fin n`. -/
theorem exists_cycleType_eq_filter {n : ℕ} (lam : n.Partition) :
    ∃ w : Equiv.Perm (Fin n), w.cycleType = lam.parts.filter (2 ≤ ·) := by
  rw [Equiv.Perm.exists_with_cycleType_iff, Fintype.card_fin]
  refine ⟨?_, fun a ha => (Multiset.mem_filter.1 ha).2⟩
  calc (lam.parts.filter (2 ≤ ·)).sum
      ≤ (lam.parts.filter (2 ≤ ·)).sum + (lam.parts.filter fun a => ¬ 2 ≤ a).sum :=
        Nat.le_add_right _ _
    _ = n := by rw [← Multiset.sum_add, Multiset.filter_add_not, lam.parts_sum]

/-- `(-1)^{Σ s + |s|}` is `(-1)` to the number of even elements of `s`. -/
theorem neg_one_pow_sum_add_card (s : Multiset ℕ) :
    (-1 : ℤ) ^ (s.sum + Multiset.card s) = (-1) ^ Multiset.card (s.filter Even) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons,
      show a + s.sum + (Multiset.card s + 1) = (s.sum + Multiset.card s) + (a + 1) by ring,
      pow_add, ih]
    by_cases ha : Even a
    · rw [Multiset.filter_cons_of_pos _ ha, Multiset.card_cons, (Even.add_one ha).neg_one_pow,
        pow_succ]
    · rw [Multiset.filter_cons_of_neg _ ha,
        (Nat.not_even_iff_odd.1 ha).add_one.neg_one_pow, mul_one]

/-- (7.18), p. 299: for `ρ ⊢ n`, the number of `w ∈ 𝔖_n` of cycle type `ρ` is `n!/z_ρ`. -/
@[enumerative_combinatorics "lem_7_7_p299_eq7_18"]
theorem card_partition_eq_div_zee {n : ℕ} (ρ : n.Partition) :
    ((univ.filter fun w : Equiv.Perm (Fin n) => w.partition.parts = ρ.parts).card : ℚ) =
      n.factorial / zee ρ := by
  obtain ⟨w, hw⟩ := exists_cycleType_eq_filter ρ
  have hz : zee ρ = Nat.card (Subgroup.centralizer {w}) := by
    rw [← zee_partition_eq_nat_card_centralizer, zee_eq_prod_mul_prod_factorial,
      zee_eq_prod_mul_prod_factorial, (partition_parts_eq_iff ρ w).2 hw]
  have hpos : 0 < zee ρ := hz ▸ Nat.card_pos
  have hc := Equiv.Perm.nat_card_centralizer w
  rw [hw] at hc
  have hmul := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) (ρ.parts.filter (2 ≤ ·))
  rw [if_pos ((Equiv.Perm.exists_with_cycleType_iff (Fin n)).1 ⟨w, hw⟩), ← hc, ← hz,
    Fintype.card_fin] at hmul
  have hfilt : (univ.filter fun v : Equiv.Perm (Fin n) => v.partition.parts = ρ.parts) =
      univ.filter fun v => v.cycleType = ρ.parts.filter (2 ≤ ·) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, partition_parts_eq_iff]
  rw [hfilt, eq_div_iff (by exact_mod_cast hpos.ne'), ← Nat.cast_mul, hmul]

/-- p. 299: every `λ ⊢ n` is the cycle type of some `w ∈ 𝔖_n`. -/
@[enumerative_combinatorics "lem_7_7_p299_cycle_type_witness"]
theorem exists_partition_parts_eq {n : ℕ} (lam : n.Partition) :
    ∃ w : Equiv.Perm (Fin n), w.partition.parts = lam.parts := by
  obtain ⟨w, hw⟩ := exists_cycleType_eq_filter lam
  exact ⟨w, (partition_parts_eq_iff lam w).2 hw⟩

/-- **Proposition 7.7.3**, p. 299: if `λ ⊢ n` and `w ∈ 𝔖_n` has cycle type `λ`, then `z_λ` is
the number of `v ∈ 𝔖_n` with `vw = wv`. -/
@[enumerative_combinatorics "prop_7_7_3"]
theorem card_commute_eq_zee {n : ℕ} (lam : n.Partition) (w : Equiv.Perm (Fin n))
    (hw : w.partition.parts = lam.parts) :
    Nat.card {v : Equiv.Perm (Fin n) // Commute v w} = zee lam := by
  have : Nat.card {v : Equiv.Perm (Fin n) // Commute v w} =
      Nat.card (Subgroup.centralizer {w}) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun v => by
      rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm])
  rw [this, ← zee_partition_eq_nat_card_centralizer, zee_eq_prod_mul_prod_factorial,
    zee_eq_prod_mul_prod_factorial, hw]

/-- (7.19), p. 299: for `λ ⊢ n`, `ε_λ = (-1)^{n - ℓ(λ)}`, `ℓ(λ)` the number of parts of `λ`
(the subtraction is in `ℕ`, and `ℓ(λ) ≤ n`). -/
@[enumerative_combinatorics "lem_7_7_p299_eq7_19"]
theorem partitionSign_eq {n : ℕ} (lam : n.Partition) :
    partitionSign lam = (-1) ^ (n - lam.parts.card) := by
  have hle : Multiset.card lam.parts ≤ n := by
    have := Multiset.card_nsmul_le_sum (s := lam.parts) (a := 1) fun x hx => lam.parts_pos hx
    rwa [smul_eq_mul, mul_one, lam.parts_sum] at this
  rw [partitionSign, ← neg_one_pow_sum_add_card, lam.parts_sum,
    show n + Multiset.card lam.parts = (n - Multiset.card lam.parts) + 2 * Multiset.card lam.parts
      by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- p. 299: for `w ∈ 𝔖_n`, `ε_{ρ(w)}` is the sign of `w`. -/
@[enumerative_combinatorics "lem_7_7_p299_sign"]
theorem sign_eq_partitionSign {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign w : ℤˣ) : ℤ) = partitionSign w.partition := by
  have h0 : (Multiset.replicate (Fintype.card (Fin n) - w.support.card) 1).filter Even = 0 :=
    Multiset.filter_eq_nil.2 fun a ha => by
      rw [Multiset.eq_of_mem_replicate ha]
      exact Nat.not_even_one
  rw [Equiv.Perm.sign_of_cycleType, partitionSign, Equiv.Perm.parts_partition, Multiset.filter_add,
    h0, add_zero, ← neg_one_pow_sum_add_card]
  push_cast
  rfl

end EnumerativeCombinatorics
