/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.CompatibleFunction
public import EnumerativeCombinatorics.Counting.Composition

/-!
# Compositions and subsets of `[n-1]`

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 356. The maps
`α ↦ S_α` (the partial sums of a composition) and `S ↦ co(S)` are inverse bijections between
`Comp(n)` and the subsets of `[n-1] = Finset.Icc 1 (n - 1)`.

`S_{co(S)} = S ∩ [n-1]` (`partialSumSet_compOfSet_eq_inter`) and the injectivity of `α ↦ S_α`
are in `EnumerativeCombinatorics.Counting.Composition`.

## Main results

* `EnumerativeCombinatorics.compOfSet_partialSumSet`: `co(S_α) = α`.
* `EnumerativeCombinatorics.partialSumSet_compOfSet`: `S_{co(S)} = S` for `S ⊆ [n-1]`.
* `EnumerativeCombinatorics.compositionEquivSubsets`: `Comp(n)` is in bijection with the
  subsets of `[n-1]`.
* `EnumerativeCombinatorics.partialSumSet_descentComp`: `S_{co(π)} = D(π)`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- "`S_{co(S)} = S`" (p. 356): for `S ⊆ [n-1]`, `S_{co(S)} = S`. -/
@[enumerative_combinatorics "lem_7_19_p356_partialSumSet_compOfSet"]
theorem partialSumSet_compOfSet {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    partialSumSet (compOfSet n S) = S := by
  rw [partialSumSet_compOfSet_eq_inter, inter_eq_left.2 hS]

/-- "It is clear that `co(S_α) = α`" (p. 356): for `α ∈ Comp(n)`, `co(S_α) = α`. -/
@[enumerative_combinatorics "lem_7_19_p356_compOfSet_partialSumSet"]
theorem compOfSet_partialSumSet {n : ℕ} (α : Composition n) :
    compOfSet n (partialSumSet α) = α :=
  partialSumSet_injective n (partialSumSet_compOfSet (partialSumSet_subset_Icc α))

/-- `co(S) = co(T)` iff `S` and `T` agree on `[n-1]`. -/
theorem compOfSet_eq_compOfSet_iff {n : ℕ} {S T : Finset ℕ} :
    compOfSet n S = compOfSet n T ↔ S ∩ Icc 1 (n - 1) = T ∩ Icc 1 (n - 1) := by
  rw [← partialSumSet_compOfSet_eq_inter, ← partialSumSet_compOfSet_eq_inter]
  exact (partialSumSet_injective n).eq_iff.symm

/-- `co` is injective on the subsets of `[n-1]`. -/
theorem compOfSet_injOn (n : ℕ) :
    Set.InjOn (compOfSet n) {S | S ⊆ Icc 1 (n - 1)} := by
  intro S hS T hT h
  rw [← partialSumSet_compOfSet (n := n) hS, h, partialSumSet_compOfSet hT]

/-- `α ↦ S_α` is a bijection from `Comp(n)` onto the subsets of `[n-1]`, with inverse `co`. -/
def compositionEquivSubsets (n : ℕ) : Composition n ≃ {S : Finset ℕ // S ⊆ Icc 1 (n - 1)} where
  toFun α := ⟨partialSumSet α, partialSumSet_subset_Icc α⟩
  invFun S := compOfSet n S.1
  left_inv α := compOfSet_partialSumSet α
  right_inv S := Subtype.ext (partialSumSet_compOfSet S.2)

/-- The image of `α` under `compositionEquivSubsets` is its set of partial sums `S_α`. -/
@[simp]
theorem compositionEquivSubsets_apply_coe {n : ℕ} (α : Composition n) :
    (compositionEquivSubsets n α : Finset ℕ) = partialSumSet α :=
  rfl

/-- The inverse of `compositionEquivSubsets` sends a subset `S` of `[n-1]` to `co(S)`. -/
@[simp]
theorem compositionEquivSubsets_symm_apply {n : ℕ} (S : {S : Finset ℕ // S ⊆ Icc 1 (n - 1)}) :
    (compositionEquivSubsets n).symm S = compOfSet n S.1 :=
  rfl

/-- `S_{co(π)} = D(π)` for `π ∈ 𝔖_n`. -/
theorem partialSumSet_descentComp {n : ℕ} (π : Equiv.Perm (Fin n)) :
    partialSumSet (descentComp π) = descentSet ⇑π :=
  partialSumSet_compOfSet (descentSet_subset_Icc _)

end EnumerativeCombinatorics
