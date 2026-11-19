/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Int.Star

/-!
# The pentagonal number theorem and the partition recurrence

Section 1.8 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 75-77). The pentagonal numbers
`k (3k - 1) / 2` are Mathlib's `pentagonal`, and Euler's pentagonal number theorem is Mathlib's
`PowerSeries.WithPiTopology.tprod_one_sub_X_pow` with
`PowerSeries.WithPiTopology.pentagonalSeries_eq_tsum`; it is restated here in the book's form,
followed by the recurrence (1.91) for the partition numbers `p(n)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries PowerSeries.WithPiTopology

/-- **Proposition 1.8.7** (pentagonal number theorem), (1.88):
`∏_{k ≥ 1} (1 - x ^ k) = ∑_{n ∈ ℤ} (-1) ^ n x ^ (n (3n - 1) / 2)`, the product and the series
converging. -/
@[enumerative_combinatorics "prop_1_8_7"]
theorem tprod_one_sub_X_pow_eq_tsum_pentagonal :
    Multipliable (fun k : ℕ => 1 - (X : ℤ⟦X⟧) ^ (k + 1)) ∧
      HasSum (fun n : ℤ => (-1 : ℤ⟦X⟧) ^ n.natAbs * X ^ pentagonal n)
        (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (k + 1))) := by
  refine ⟨multipliable_one_sub_X_pow ℤ, ?_⟩
  rw [tprod_one_sub_X_pow ℤ]
  convert hasSum_pentagonalSeries ℤ using 2 with n
  congr 1
  rcases Int.natAbs_eq n with h | h <;> rw [h] <;> simp [Int.negOnePow_neg, Int.natAbs_abs]

/-- `(∑_n p(n) x ^ n) · ∏_{k ≥ 1} (1 - x ^ k) = 1`, with `∏_{k ≥ 1} (1 - x ^ k)` written as
Mathlib's `pentagonalSeries`. -/
theorem powerSeries_numPartitions_mul_pentagonalSeries_eq_one :
    PowerSeries.mk (fun n => (numPartitions n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : HasProd (fun i : ℕ => ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j))
      (PowerSeries.mk fun n => (numPartitions n : ℤ)) := by
    have e : (PowerSeries.mk fun n => (numPartitions n : ℤ)) =
        PowerSeries.mk fun n => ((Nat.Partition.restricted n fun _ => True).card : ℤ) := by
      ext n
      simp only [coeff_mk]
      change (Fintype.card (Nat.Partition n) : ℤ) = _
      rw [Nat.Partition.restricted, Finset.filter_true_of_mem (by simp), Finset.card_univ]
    rw [e]
    simpa only [if_true] using
      Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have h2 := h1.mul (hasProd_one_sub_X_pow ℤ)
  have h3 : (fun i : ℕ => (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) * (1 - X ^ (i + 1))) = 1 := by
    funext i
    simp_rw [pow_mul]
    exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [h3] at h2
  exact h2.unique hasProd_one

/-- `|k| ≤ k (3k - 1) / 2` for every integer `k`. -/
theorem natAbs_le_pentagonal (k : ℤ) : k.natAbs ≤ pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  suffices (k.natAbs : ℤ) ≤ pentagonal k by omega
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp only [Int.natAbs_natCast]; nlinarith
  · simp only [Int.natAbs_neg, Int.natAbs_natCast]; nlinarith

/-- The recurrence (1.91): for `n ≥ 1`,
`p(n) = ∑_{k ≥ 1} (-1) ^ (k+1) (p(n - k (3k - 1) / 2) + p(n - k (3k + 1) / 2))`, where `p(m) = 0`
for `m < 0`; the terms with `k > n` vanish. -/
@[enumerative_combinatorics "lem_1_8_p77_partition_recurrence"]
theorem numPartitions_eq_sum_pentagonal {n : ℕ} (hn : 1 ≤ n) :
    (numPartitions n : ℤ) =
      ∑ k ∈ Icc 1 n, (-1) ^ (k + 1) *
        ((if pentagonal k ≤ n then (numPartitions (n - pentagonal k) : ℤ) else 0) +
          (if pentagonal (-k) ≤ n then (numPartitions (n - pentagonal (-k)) : ℤ) else 0)) := by
  set P := PowerSeries.mk (fun n => (numPartitions n : ℤ))
  -- the coefficient of `x ^ n` in `P · ∑_k (-1) ^ k x ^ (pentagonal k)`, termwise
  set f : ℤ → ℤ := fun k => (k.negOnePow : ℤ) *
    (if pentagonal k ≤ n then (numPartitions (n - pentagonal k) : ℤ) else 0)
  have hs : HasSum f 0 := by
    have := ((hasSum_pentagonalSeries ℤ).mul_left P).map (coeff n) (continuous_coeff ℤ n)
    rw [powerSeries_numPartitions_mul_pentagonalSeries_eq_one, coeff_one, if_neg (by omega)] at this
    convert this using 1
    funext k
    simp only [Function.comp_apply, f, P]
    rw [mul_left_comm, ← map_intCast (C (R := ℤ)), coeff_C_mul, coeff_mul_X_pow', coeff_mk,
      Int.cast_id]
  have hg := hs.nat_add_neg
  set g : ℕ → ℤ := fun k => f k + f (-k)
  have hzero : ∀ k ∉ range (n + 1), g k = 0 := by
    intro k hk
    simp only [mem_range, not_lt] at hk
    have h1 := natAbs_le_pentagonal k
    have h2 := natAbs_le_pentagonal (-k)
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at h1 h2
    simp only [g, f, if_neg (show ¬ pentagonal (k : ℤ) ≤ n by omega),
      if_neg (show ¬ pentagonal (-(k : ℤ)) ≤ n by omega), mul_zero, add_zero]
  have := hg.unique (hasSum_sum_of_ne_finset_zero hzero)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), zero_add,
    Finset.Ico_add_one_right_eq_Icc] at this
  have hf0 : f 0 = numPartitions n := by simp [f, pentagonal_def]
  have hg0 : g 0 = 2 * numPartitions n := by simp only [g, Nat.cast_zero, neg_zero, hf0]; ring
  rw [zero_add, hf0, hg0] at this
  rw [show (numPartitions n : ℤ) = -∑ k ∈ Icc 1 n, g k by linarith, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [g, f, Int.negOnePow_neg, Int.coe_negOnePow_natCast]
  ring

end EnumerativeCombinatorics
