/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.Basic
public import EnumerativeCombinatorics.Partition.DoublePartitionBijection
public import EnumerativeCombinatorics.Partition.GammaFiber
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# V-partitions and unimodal sequences

Section 2.5 (pp. 238-241) of Stanley, *Enumerative Combinatorics* Vol. 1: the generating function
(2.29) of double partitions, the maps `Γ_i` and the sieve formula
`v(n) = d(n) - d(n - 1) + d(n - 3) - d(n - 6) + ⋯`, and Propositions 2.5.1, 2.5.2 and
Corollary 2.5.3, the product formulas for `V(q) = ∑ v(n) qⁿ` and `U(q) = ∑ u(n) qⁿ`.

The sieve formula rests on the alternating series of triangular powers
`S(q) = ∑_{k ≥ 0} (-1)ᵏ q^(k + 1 choose 2) = 1 - q + q³ - q⁶ + ⋯`: it converges in the
coefficientwise topology `PowerSeries.WithPiTopology`, and so does its product
`∑_k (-1)ᵏ q^(k + 1 choose 2) D(q)` with any power series `D`, whose coefficient of `qⁿ` is the
finite alternating sum `∑_{k ≥ 0} (-1)ᵏ [q^(n - (k + 1 choose 2))] D(q)`. Splitting off the
term `k = 0` gives `1 - S(q) = ∑_{k ≥ 0} (-1)ᵏ q^(k + 2 choose 2)`.

Power series are over `ℚ` in the results on V-partitions and unimodal sequences; infinite sums and
products converge in the coefficientwise topology `PowerSeries.WithPiTopology`.

## Main results

* `EnumerativeCombinatorics.hasSum_neg_one_pow_mul_X_pow_choose_mul`: the coefficientwise sum of
  `(-1)ᵏ q^(k + 1 choose 2) D(q)`.
* `EnumerativeCombinatorics.summable_neg_one_pow_mul_X_pow_choose`: `S(q)` converges.
* `EnumerativeCombinatorics.tsum_neg_one_pow_mul_X_pow_choose_mul`: the coefficients of
  `S(q) D(q)`.
* `EnumerativeCombinatorics.one_sub_tsum_neg_one_pow_mul_X_pow_choose`:
  `1 - S(q) = ∑_{k ≥ 0} (-1)ᵏ q^(k + 2 choose 2)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries PowerSeries.WithPiTopology

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- `k ≤ (k + 1 choose 2)`. -/
theorem le_choose_succ_two (k : ℕ) : k ≤ (k + 1).choose 2 := by
  rcases k with _ | k
  · simp
  · rw [Nat.choose_succ_succ', Nat.choose_one_right]
    exact Nat.le_add_right _ _

/-- The family `(-1)ᵏ q^(k + 1 choose 2) D(q)` sums coefficientwise to the series whose coefficient
of `qⁿ` is `∑_{k ≤ n, (k + 1 choose 2) ≤ n} (-1)ᵏ [q^(n - (k + 1 choose 2))] D(q)`. -/
theorem hasSum_neg_one_pow_mul_X_pow_choose_mul (D : PowerSeries R) :
    HasSum (fun k : ℕ => (-1) ^ k * X ^ ((k + 1).choose 2) * D)
      (PowerSeries.mk fun n => ∑ k ∈ range (n + 1),
        if (k + 1).choose 2 ≤ n then (-1) ^ k * coeff (n - (k + 1).choose 2) D else 0) := by
  rw [hasSum_iff_hasSum_coeff]
  intro n
  rw [coeff_mk]
  have hcoeff : ∀ k : ℕ, coeff n ((-1) ^ k * X ^ ((k + 1).choose 2) * D) =
      if (k + 1).choose 2 ≤ n then (-1) ^ k * coeff (n - (k + 1).choose 2) D else 0 := by
    intro k
    have h : ((-1) ^ k * X ^ ((k + 1).choose 2) * D : PowerSeries R) =
        C ((-1) ^ k) * (X ^ ((k + 1).choose 2) * D) := by
      rw [map_pow, map_neg, map_one, mul_assoc]
    rw [h, coeff_C_mul, coeff_X_pow_mul']
    split_ifs <;> simp
  simp_rw [hcoeff]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [mem_range, not_lt] at hk
  have : n < (k + 1).choose 2 := lt_of_lt_of_le hk (le_choose_succ_two k)
  simp [not_le.mpr this]

/-- The series `∑_k (-1)ᵏ q^(k + 1 choose 2)` converges coefficientwise. -/
theorem summable_neg_one_pow_mul_X_pow_choose :
    Summable (fun k : ℕ => ((-1) ^ k * X ^ ((k + 1).choose 2) : PowerSeries R)) := by
  simpa using (hasSum_neg_one_pow_mul_X_pow_choose_mul (1 : PowerSeries R)).summable

variable [IsTopologicalRing R] [T2Space R]

/-- The coefficient of `qⁿ` in `(∑_k (-1)ᵏ q^(k + 1 choose 2)) D(q)` is
`∑_{k ≤ n, (k + 1 choose 2) ≤ n} (-1)ᵏ [q^(n - (k + 1 choose 2))] D(q)`. -/
theorem tsum_neg_one_pow_mul_X_pow_choose_mul (D : PowerSeries R) :
    (∑' k : ℕ, (-1) ^ k * X ^ ((k + 1).choose 2)) * D =
      PowerSeries.mk fun n => ∑ k ∈ range (n + 1),
        if (k + 1).choose 2 ≤ n then (-1) ^ k * coeff (n - (k + 1).choose 2) D else 0 := by
  rw [← (summable_neg_one_pow_mul_X_pow_choose (R := R)).tsum_mul_right D]
  exact (hasSum_neg_one_pow_mul_X_pow_choose_mul D).tsum_eq

/-- `1 - ∑_{k ≥ 0} (-1)ᵏ q^(k + 1 choose 2) = ∑_{k ≥ 0} (-1)ᵏ q^(k + 2 choose 2)`. -/
theorem one_sub_tsum_neg_one_pow_mul_X_pow_choose :
    1 - ∑' k : ℕ, ((-1) ^ k * X ^ ((k + 1).choose 2) : PowerSeries R) =
      ∑' k : ℕ, (-1) ^ k * X ^ ((k + 2).choose 2) := by
  rw [(summable_neg_one_pow_mul_X_pow_choose (R := R)).tsum_eq_zero_add]
  have h : ∀ b : ℕ, ((-1) ^ (b + 1) * X ^ ((b + 1 + 1).choose 2) : PowerSeries R) =
      -((-1) ^ b * X ^ ((b + 2).choose 2)) := fun b => by
    rw [pow_succ]
    ring
  simp_rw [h, tsum_neg]
  simp

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset PowerSeries PowerSeries.WithPiTopology

/-- `d(n) = ∑_{j + k = n} p(j) p(k)`. -/
theorem numDoublePartitions_eq_sum_antidiagonal (n : ℕ) : numDoublePartitions n =
    ∑ p ∈ antidiagonal n, numPartitions p.1 * numPartitions p.2 := by
  unfold numDoublePartitions doublePartitions
  rw [card_biUnion]
  · refine sum_congr rfl fun p _ => ?_
    rw [card_image_of_injective _ ?_, card_product, card_univ, card_univ]
    · rfl
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only [Prod.mk.injEq] at h
      rw [Nat.Partition.ext h.1, Nat.Partition.ext h.2]
  · intro p _ q _ hpq
    rw [Function.onFun, disjoint_left]
    simp only [mem_image, mem_product, mem_univ, true_and, not_exists]
    rintro _ ⟨⟨a, b⟩, rfl⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    apply hpq
    have h1 := congrArg Multiset.sum h.1
    have h2 := congrArg Multiset.sum h.2
    rw [c.parts_sum, a.parts_sum] at h1
    rw [d.parts_sum, b.parts_sum] at h2
    exact Prod.ext h1.symm h2.symm

/-- (2.29): `∑_n d(n) qⁿ = ∏_{i ≥ 1} (1 - qⁱ)⁻²`. -/
@[enumerative_combinatorics "lem_2_5_p239_double_gf"]
theorem powerSeries_numDoublePartitions_eq_tprod :
    PowerSeries.mk (fun n => (numDoublePartitions n : ℚ)) =
      ∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ 2 := by
  have hm : Multipliable fun i : ℕ => ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) := by
    simpa only [if_true, tsum_X_pow_succ_mul_eq_inv] using
      Nat.Partition.multipliable_powerSeriesMk_card_restricted ℚ fun _ => True
  simp_rw [sq]
  rw [hm.tprod_mul hm, ← powerSeries_numPartitions_eq_tprod]
  ext n
  simp [coeff_mul, numDoublePartitions_eq_sum_antidiagonal]

/-- For `i ≥ 1` and `(i choose 2) ≤ n`, `Γ_i` maps `D_{n - (i choose 2)}` into `V^{i-1}_n`. -/
@[enumerative_combinatorics "lem_2_5_p240_gamma_maps_to"]
theorem gammaMap_mem_vPartitionsStrict {n i : ℕ} (hi : 1 ≤ i) (hn : i.choose 2 ≤ n)
    {x : Multiset ℕ × Multiset ℕ} (hx : x ∈ doublePartitions (n - i.choose 2)) :
    gammaMap i x ∈ vPartitionsStrict n (i - 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨ha, hb, hs⟩ := mem_doublePartitions.mp hx
  dsimp only at ha hb hs
  have hpe := pairwise_gammaList i a
  have hse := sum_gammaList i a
  have hhd : (gammaList i a).headD 0 = (gammaList i a).getD 0 0 := List.headD_eq_getD
  have hlt := fun k (hk : k + 1 < i) => getD_succ_gammaList_lt (i := i) a hk
  rw [gammaMap_eq]
  dsimp only
  split_ifs with h
  · refine mem_filter.mpr ⟨mem_vPartitions.mpr ⟨fun y hy => ?_, fun y hy => ?_, ?_⟩, ?_⟩
    · rw [Multiset.mem_coe, List.mem_filter, decide_eq_true_eq] at hy
      exact ⟨hy.2, le_headD_of_mem_tail hpe hy.1⟩
    · exact ⟨hb y hy, (le_arrayEntry_zero hy).trans h⟩
    · dsimp only
      rw [Multiset.sum_coe, sum_filter_pos]
      have := headD_add_sum_tail (gammaList i a)
      omega
    · intro k hk
      dsimp only
      rw [arrayEntry_coe_filter_pos (List.Pairwise.sublist (List.tail_sublist _) hpe),
        getD_tail]
      split_ifs with hk0
      · rw [hk0, hhd]
        exact hlt 0 (by omega)
      · rw [arrayEntry_coe_filter_pos (List.Pairwise.sublist (List.tail_sublist _) hpe),
          getD_tail, show k - 1 + 1 = k by omega]
        exact hlt k (by omega)
  · replace h := not_le.mp h
    refine mem_filter.mpr ⟨mem_vPartitions.mpr ⟨fun y hy => ?_, fun y hy => ?_, ?_⟩, ?_⟩
    · rw [Multiset.mem_coe, List.mem_filter, decide_eq_true_eq] at hy
      exact ⟨hy.2, (le_headD_of_mem hpe hy.1).trans h.le⟩
    · rw [Multiset.mem_coe] at hy
      refine ⟨hb y ((Multiset.mem_sort _).mp (List.mem_of_mem_tail hy)), ?_⟩
      rw [arrayEntry_zero_eq_headD]
      exact le_headD_of_mem_tail (Multiset.pairwise_sort b _) hy
    · dsimp only
      have h1 := headD_add_sum_tail (b.sort (· ≥ ·))
      have h2 : (b.sort (· ≥ ·)).sum = b.sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]
      rw [← arrayEntry_zero_eq_headD] at h1
      simp only [Multiset.sum_coe, sum_filter_pos]
      omega
    · intro k hk
      dsimp only
      rw [arrayEntry_coe_filter_pos hpe]
      split_ifs with hk0
      · rwa [hk0, ← hhd]
      · rw [arrayEntry_coe_filter_pos hpe]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        exact hlt j (by omega)

/-- For `i ≥ 1` and `(i choose 2) ≤ n`, every element of `V^{i-1}_n` is the image under `Γ_i` of
exactly two elements of `D_{n - (i choose 2)}` if it lies in `V^i_n`, and of exactly one
otherwise. -/
@[enumerative_combinatorics "lem_2_5_p240_gamma_fiber"]
theorem card_filter_gammaMap_eq {n i : ℕ} (hi : 1 ≤ i) (hn : i.choose 2 ≤ n)
    {y : ℕ × Multiset ℕ × Multiset ℕ} (hy : y ∈ vPartitionsStrict n (i - 1)) :
    #{x ∈ doublePartitions (n - i.choose 2) | gammaMap i x = y} =
      if y ∈ vPartitionsStrict n i then 2 else 1 := by
  -- `hn` is part of the statement in the source; the count does not depend on it.
  have _ := hn
  have hmem : ∀ x, x ∈ {x ∈ doublePartitions (n - i.choose 2) | gammaMap i x = y} ↔
      x = gammaPreimageFirst i y ∨ (y ∈ vPartitionsStrict n i ∧ x = gammaPreimageSecond i y) := by
    intro x
    rw [mem_filter]
    refine ⟨fun h => eq_gammaPreimage_of_gammaMap_eq hi hy h.1 h.2, ?_⟩
    rintro (rfl | ⟨hV, rfl⟩)
    · exact ⟨gammaPreimageFirst_mem_doublePartitions hi hy, gammaMap_gammaPreimageFirst hi hy⟩
    · exact ⟨gammaPreimageSecond_mem_doublePartitions hi hV, gammaMap_gammaPreimageSecond hi hV⟩
  split_ifs with hV
  · rw [card_eq_two]
    exact ⟨_, _, gammaPreimageFirst_ne_gammaPreimageSecond i y,
      ext fun x => by simp [hmem, hV]⟩
  · rw [card_eq_one]
    exact ⟨gammaPreimageFirst i y, ext fun x => by simp [hmem, hV]⟩

/-- `V^j_n ⊆ V^i_n` for `i ≤ j`: the strictness conditions for `j` include those for `i`. -/
theorem vPartitionsStrict_antitone (n : ℕ) : Antitone (vPartitionsStrict n) := by
  intro i j hij x hx
  simp only [vPartitionsStrict, mem_filter] at hx ⊢
  exact ⟨hx.1, fun k hk => hx.2 k (hk.trans_le hij)⟩

/-- For `i ≥ 1` and `(i choose 2) ≤ n`, `#V^{i-1}_n = #D_{n - (i choose 2)} - #V^i_n`. -/
@[enumerative_combinatorics "lem_2_5_p240_card_step"]
theorem card_vPartitionsStrict_pred {n i : ℕ} (hi : 1 ≤ i) (hn : i.choose 2 ≤ n) :
    (#(vPartitionsStrict n (i - 1)) : ℤ) =
      numDoublePartitions (n - i.choose 2) - #(vPartitionsStrict n i) := by
  have hsub : vPartitionsStrict n i ⊆ vPartitionsStrict n (i - 1) :=
    vPartitionsStrict_antitone n (Nat.sub_le i 1)
  have hcard : numDoublePartitions (n - i.choose 2) =
      #(vPartitionsStrict n (i - 1)) + #(vPartitionsStrict n i) := by
    rw [numDoublePartitions, card_eq_sum_card_fiberwise
      (fun x hx => gammaMap_mem_vPartitionsStrict hi hn hx),
      sum_congr rfl fun y hy => card_filter_gammaMap_eq hi hn hy]
    have h21 : ∀ y, (if y ∈ vPartitionsStrict n i then 2 else 1) =
        1 + if y ∈ vPartitionsStrict n i then 1 else 0 := fun y => by split_ifs <;> rfl
    simp_rw [h21, sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.2 hsub]
    simp
  omega

/-- `V^i_n` is empty when `n < (i + 1 choose 2)`. -/
@[enumerative_combinatorics "lem_2_5_p240_strict_empty"]
theorem vPartitionsStrict_eq_empty {n i : ℕ} (h : n < (i + 1).choose 2) :
    vPartitionsStrict n i = ∅ :=
  eq_empty_of_forall_notMem fun _ hx =>
    (choose_two_le_of_mem_vPartitionsStrict hx).not_gt h

/-- The sieve formula `v(n) = d(n) - d(n - 1) + d(n - 3) - d(n - 6) + ⋯
= ∑_{i ≥ 0} (-1)ⁱ d(n - (i + 1 choose 2))`, with `d(m) = 0` for `m < 0`. -/
@[enumerative_combinatorics "lem_2_5_p240_v_sieve"]
theorem numVPartitions_eq_sum (n : ℕ) :
    (numVPartitions n : ℤ) =
      ∑ i ∈ range (n + 1),
        if (i + 1).choose 2 ≤ n then (-1) ^ i * (numDoublePartitions (n - (i + 1).choose 2) : ℤ)
        else 0 := by
  have key : ∀ m, (#(vPartitionsStrict n 0) : ℤ) =
      (∑ i ∈ range m,
        if (i + 1).choose 2 ≤ n then (-1) ^ i * (numDoublePartitions (n - (i + 1).choose 2) : ℤ)
        else 0) + (-1) ^ m * #(vPartitionsStrict n m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, sum_range_succ]
      split_ifs with h
      · have := card_vPartitionsStrict_pred (n := n) (i := m + 1) (by omega) h
        simp only [add_tsub_cancel_right] at this
        rw [this, pow_succ]
        ring
      · have h0 : vPartitionsStrict n m = ∅ := vPartitionsStrict_eq_empty (by omega)
        have h1 : vPartitionsStrict n (m + 1) = ∅ :=
          subset_empty.1 (h0 ▸ vPartitionsStrict_antitone n m.le_succ)
        simp [h0, h1]
  have hV : vPartitionsStrict n 0 = vPartitions n := by
    simp [vPartitionsStrict]
  have hE : vPartitionsStrict n (n + 1) = ∅ := by
    apply vPartitionsStrict_eq_empty
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega
  rw [numVPartitions, ← hV, key (n + 1), hE]
  simp

/-- Proposition 2.5.1: `V(q) = (∑_{n ≥ 0} (-1)ⁿ q^(n + 1 choose 2)) ∏_{i ≥ 1} (1 - qⁱ)⁻²`. -/
@[enumerative_combinatorics "prop_2_5_1"]
theorem powerSeries_numVPartitions_eq :
    PowerSeries.mk (fun n => (numVPartitions n : ℚ)) =
      (∑' n : ℕ, (-1) ^ n * X ^ ((n + 1).choose 2)) *
        ∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ 2 := by
  rw [← powerSeries_numDoublePartitions_eq_tprod, tsum_neg_one_pow_mul_X_pow_choose_mul]
  ext n
  simp only [coeff_mk]
  exact_mod_cast numVPartitions_eq_sum n

/-- Proposition 2.5.2: `U(q) + V(q) = ∏_{i ≥ 1} (1 - qⁱ)⁻²`. -/
@[enumerative_combinatorics "prop_2_5_2"]
theorem powerSeries_numUnimodal_add_numVPartitions :
    PowerSeries.mk (fun n => (numUnimodal n : ℚ)) +
        PowerSeries.mk (fun n => (numVPartitions n : ℚ)) =
      ∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ 2 := by
  rw [← powerSeries_numDoublePartitions_eq_tprod]
  ext n
  simp [numDoublePartitions_eq_add n]

/-- Corollary 2.5.3: `U(q) = (∑_{n ≥ 1} (-1)ⁿ⁻¹ q^(n + 1 choose 2)) ∏_{i ≥ 1} (1 - qⁱ)⁻²`; the
sum is written over `n = k + 1`, `k ≥ 0`. -/
@[enumerative_combinatorics "cor_2_5_3"]
theorem powerSeries_numUnimodal_eq :
    PowerSeries.mk (fun n => (numUnimodal n : ℚ)) =
      (∑' k : ℕ, (-1) ^ k * X ^ ((k + 2).choose 2)) *
        ∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ 2 := by
  rw [← one_sub_tsum_neg_one_pow_mul_X_pow_choose, sub_mul, one_mul,
    ← powerSeries_numVPartitions_eq, ← powerSeries_numUnimodal_add_numVPartitions,
    add_sub_cancel_right]

end EnumerativeCombinatorics
