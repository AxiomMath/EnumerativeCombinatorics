/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Combinatorics.Enumerative.Composition
public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Definitions

/-!
# Compositions and weak compositions (Section 1.2)

The partial-sum set `S_α ⊆ [n-1]` of a composition `α` of `n`, which determines `α`, with
`S_{co(S)} = S ∩ [n-1]` for the composition `co(S)` of a set `S`; the counts of compositions
with a given number of parts, of weak compositions, and of nonnegative solutions of
`x₁ + ⋯ + x_k ≤ n`, from Section 1.2 of Stanley, *Enumerative Combinatorics* Vol. 1.
Compositions are Mathlib's `Composition n`; weak compositions of `n` into `k` parts are
`Finset.Nat.antidiagonalTuple k n`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The partial-sum set of a composition of `n` is its set of boundaries, read in `ℕ`, with the
two extreme boundaries `0` and `n` removed. -/
theorem partialSumSet_eq_sdiff {n : ℕ} (c : Composition n) :
    partialSumSet c = c.boundaries.map Fin.valEmbedding \ {0, n} := by
  ext m
  simp only [partialSumSet, mem_image, mem_range, mem_sdiff, mem_map, Composition.boundaries,
    mem_univ, true_and, Fin.valEmbedding_apply, mem_insert, mem_singleton, not_or]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have h0 : (⟨i + 1, by omega⟩ : Fin (c.length + 1)) ≠ 0 := by
      simp [Fin.ext_iff]
    have hl : (⟨i + 1, by omega⟩ : Fin (c.length + 1)) ≠ Fin.last c.length := by
      simp [Fin.ext_iff]
      omega
    refine ⟨⟨c.boundary ⟨i + 1, by omega⟩, ⟨_, rfl⟩, rfl⟩, fun h => h0 ?_, fun h => hl ?_⟩
    · exact c.boundary.injective (Fin.ext (by rwa [c.boundary_zero]))
    · exact c.boundary.injective (Fin.ext (by rwa [c.boundary_last]))
  · rintro ⟨⟨_, ⟨j, rfl⟩, rfl⟩, h0, hl⟩
    have hj0 : (j : ℕ) ≠ 0 := fun h => h0 (by
      rw [show j = 0 from Fin.ext h]; exact congrArg Fin.val c.boundary_zero)
    have hjl : (j : ℕ) ≠ c.length := fun h => hl (by
      rw [show j = Fin.last c.length from Fin.ext h]; exact congrArg Fin.val c.boundary_last)
    have := j.isLt
    refine ⟨j - 1, by omega, ?_⟩
    change c.sizeUpTo (j - 1 + 1) = c.sizeUpTo j
    congr 1
    omega

/-- The extreme values `0` and `n` are boundaries of every composition of `n`. -/
theorem zero_insert_subset_map_boundaries {n : ℕ} (c : Composition n) :
    ({0, n} : Finset ℕ) ⊆ c.boundaries.map Fin.valEmbedding := by
  intro m hm
  simp only [mem_insert, mem_singleton] at hm
  simp only [mem_map, Fin.valEmbedding_apply]
  rcases hm with rfl | rfl
  · exact ⟨0, c.toCompositionAsSet.zero_mem, rfl⟩
  · exact ⟨Fin.last _, c.toCompositionAsSet.getLast_mem, rfl⟩

/-- For `0 < n`, a composition of `n` has one more part than it has partial sums. -/
theorem card_partialSumSet_add_one {n : ℕ} (hn : 0 < n) (c : Composition n) :
    (partialSumSet c).card + 1 = c.length := by
  rw [partialSumSet_eq_sdiff, card_sdiff_of_subset (zero_insert_subset_map_boundaries c),
    card_map, c.card_boundaries_eq_succ_length, card_pair hn.ne]
  have := c.length_pos_of_pos hn
  omega

/-- The partial sums of a composition of `n` lie in `[n-1]`. -/
theorem partialSumSet_subset_Icc {n : ℕ} (α : Composition n) :
    partialSumSet α ⊆ Icc 1 (n - 1) := by
  intro m hm
  rw [partialSumSet_eq_sdiff] at hm
  simp only [mem_sdiff, mem_map, Fin.valEmbedding_apply, mem_insert, mem_singleton,
    not_or] at hm
  obtain ⟨⟨j, _, rfl⟩, h0, hl⟩ := hm
  have := j.isLt
  simp only [mem_Icc]
  omega

/-- A composition of `n` is determined by its set of partial sums. -/
theorem partialSumSet_injective (n : ℕ) :
    Function.Injective (partialSumSet : Composition n → Finset ℕ) := by
  intro c d h
  have hb : c.boundaries.map Fin.valEmbedding = d.boundaries.map Fin.valEmbedding := by
    rw [← sdiff_union_of_subset (zero_insert_subset_map_boundaries c),
      ← sdiff_union_of_subset (zero_insert_subset_map_boundaries d),
      ← partialSumSet_eq_sdiff, ← partialSumSet_eq_sdiff, h]
  refine (compositionEquiv n).injective (CompositionAsSet.ext ?_)
  simpa only [compositionEquiv, Equiv.coe_fn_mk, Composition.toCompositionAsSet_boundaries]
    using map_injective _ hb

/-- `S_{co(S)} = S ∩ [n-1]`: `co` ignores the elements of `S` outside `[n-1]`. -/
theorem partialSumSet_compOfSet_eq_inter (n : ℕ) (S : Finset ℕ) :
    partialSumSet (compOfSet n S) = S ∩ Icc 1 (n - 1) := by
  rw [partialSumSet_eq_sdiff, compOfSet, CompositionAsSet.toComposition_boundaries]
  ext m
  simp only [mem_sdiff, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
    mem_insert, mem_singleton, not_or, mem_inter, mem_Icc]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h0, hl⟩
    have := i.isLt
    rcases hi with hi | hi | hi
    · exact absurd hi h0
    · exact absurd hi hl
    · exact ⟨hi, by omega, by omega⟩
  · rintro ⟨hm, h1, h2⟩
    exact ⟨⟨⟨m, by omega⟩, Or.inr (Or.inr hm), rfl⟩, by omega, by omega⟩

/-- For `n ≥ 1`, `α ↦ S_α` is a bijection from the `k`-compositions of `n` onto the
`(k - 1)`-subsets of `[n - 1]`. -/
@[enumerative_combinatorics "lem_1_2_p25_composition_set_bij"]
theorem bijOn_partialSumSet {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Set.BijOn partialSumSet {c : Composition n | c.length = k}
      {s | s ⊆ Icc 1 (n - 1) ∧ s.card + 1 = k} := by
  refine ⟨fun c (hc : c.length = k) =>
    ⟨partialSumSet_subset_Icc c, by rw [card_partialSumSet_add_one hn, hc]⟩,
    (partialSumSet_injective n).injOn, ?_⟩
  rintro s ⟨hs, hk⟩
  have hsum : partialSumSet (compOfSet n s) = s := by
    rw [partialSumSet_compOfSet_eq_inter, inter_eq_left.2 hs]
  refine ⟨compOfSet n s, ?_, hsum⟩
  have := card_partialSumSet_add_one hn (compOfSet n s)
  rw [hsum] at this
  simp only [Set.mem_ofPred_eq]
  omega

/-- For `n ≥ 1` and `k ≥ 1` (written `k + 1`), there are `(n - 1 choose k - 1)` compositions of
`n` with `k` parts. -/
@[enumerative_combinatorics "lem_1_2_p25_card_k_compositions"]
theorem card_compositions_length {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (univ.filter fun c : Composition n => c.length = k + 1).card = (n - 1).choose k := by
  have h := Set.BijOn.finsetCard_eq (s := univ.filter fun c : Composition n => c.length = k + 1)
    (t := powersetCard k (Icc 1 (n - 1))) partialSumSet (by
      convert bijOn_partialSumSet hn (k + 1) using 1
      · ext c
        simp
      · ext s
        simp [mem_powersetCard])
  rw [h, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- For `k ≥ 1` (written `k + 1`), the number `N(n, k)` of weak `k`-compositions of `n` is
`(n + k - 1 choose k - 1)`. -/
@[enumerative_combinatorics "lem_1_2_p25_card_weak_compositions"]
theorem card_antidiagonalTuple (k n : ℕ) :
    (Finset.Nat.antidiagonalTuple (k + 1) n).card = (n + k).choose k := by
  have h : #((univ : Finset (Fin (k + 1))).finsuppAntidiag n) =
      #((univ : Finset (Fin (k + 1))).piAntidiag n) := by
    simp [finsuppAntidiag]
  rw [← piAntidiag_univ_fin_eq_antidiagonalTuple, ← h, card_finsuppAntidiag_nat_eq_choose,
    card_univ, Fintype.card_fin, show k + 1 + n - 1 = n + k by omega, Nat.choose_symm_add]

/-- The number of `x : Fin k → ℕ` with `x₁ + ⋯ + x_k ≤ n` is `(n + k choose k)`. -/
@[enumerative_combinatorics "lem_1_2_p25_card_weak_le"]
theorem card_sum_le (k n : ℕ) :
    ((Fintype.piFinset fun _ : Fin k => range (n + 1)).filter fun x => ∑ i, x i ≤ n).card =
      (n + k).choose k := by
  rw [← card_antidiagonalTuple]
  refine card_nbij' (fun x => Fin.snoc x (n - ∑ i, x i)) Fin.init ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx
    simp only [mem_coe, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
    omega
  · intro y hy
    simp only [mem_coe, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hy
    simp only [coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq, Fin.init]
    refine ⟨fun i => ?_, by omega⟩
    have := single_le_sum (f := fun j => y (Fin.castSucc j)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
    omega
  · intro x _
    simp
  · intro y hy
    simp only [mem_coe, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hy
    simp only
    conv_rhs => rw [← Fin.snoc_init_self y]
    congr 1
    simp only [Fin.init]
    omega

end EnumerativeCombinatorics
