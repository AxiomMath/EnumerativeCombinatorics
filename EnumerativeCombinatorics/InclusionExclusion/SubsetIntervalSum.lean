/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Powerset
public import EnumerativeCombinatorics.Definitions

/-!
# Alternating sums over an interval of subsets

For `T ⊆ Z`, the sums `∑_{T ⊆ Y ⊆ Z} (-1)^{#(Y - T)}` and `∑_{T ⊆ Y ⊆ Z} (-1)^{#(Z - Y)}` are
`1` if `T = Z` and `0` otherwise.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section Transforms

variable {S K : Type*} [Fintype S] [DecidableEq S] [AddCommGroup K]


omit [Fintype S] in
/-- For `T ⊆ Z`, `∑_{T ⊆ Y ⊆ Z} (-1)^{#(Y - T)}` is `1` if `T = Z` and `0` otherwise. -/
theorem sum_Icc_neg_one_pow_card_sdiff_left {T Z : Finset S} (hTZ : T ⊆ Z)
    (s : Finset (Finset S)) (hs : ∀ Y, Y ∈ s ↔ T ⊆ Y ∧ Y ⊆ Z) :
    ∑ Y ∈ s, (-1 : ℤ) ^ #(Y \ T) = if T = Z then 1 else 0 := by
  rw [Finset.sum_nbij' (fun Y => Y \ T) (fun U => U ∪ T) (t := (Z \ T).powerset)
    (g := fun U => (-1 : ℤ) ^ #U)]
  · rw [Finset.sum_powerset_neg_one_pow_card]
    simp only [sdiff_eq_empty_iff_subset]
    exact if_congr ⟨hTZ.antisymm, fun h => h ▸ subset_rfl⟩ rfl rfl
  · intro Y hY
    rw [hs] at hY
    simpa using sdiff_subset_sdiff hY.2 subset_rfl
  · intro U hU
    rw [mem_powerset] at hU
    rw [hs]
    exact ⟨subset_union_right, union_subset (hU.trans sdiff_subset) hTZ⟩
  · intro Y hY
    rw [hs] at hY
    exact sdiff_union_of_subset hY.1
  · intro U hU
    rw [mem_powerset] at hU
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint]
    exact disjoint_of_subset_left hU disjoint_sdiff_self_left
  · exact fun _ _ => rfl

omit [Fintype S] in
/-- For `T ⊆ Z`, `∑_{T ⊆ Y ⊆ Z} (-1)^{#(Z - Y)}` is `1` if `T = Z` and `0` otherwise. -/
theorem sum_Icc_neg_one_pow_card_sdiff_right {T Z : Finset S} (hTZ : T ⊆ Z)
    (s : Finset (Finset S)) (hs : ∀ Y, Y ∈ s ↔ T ⊆ Y ∧ Y ⊆ Z) :
    ∑ Y ∈ s, (-1 : ℤ) ^ #(Z \ Y) = if T = Z then 1 else 0 := by
  rw [← sum_Icc_neg_one_pow_card_sdiff_left hTZ s hs]
  have hmem : ∀ Y ∈ s, Z \ (Y \ T) ∈ s := fun _ _ => (hs _).2
    ⟨fun x hx => mem_sdiff.2 ⟨hTZ hx, fun h => (mem_sdiff.1 h).2 hx⟩, sdiff_subset⟩
  have hinv : ∀ Y ∈ s, Z \ ((Z \ (Y \ T)) \ T) = Y := by
    intro Y hY
    rw [hs] at hY
    ext x
    have h₁ := @hY.1 x
    have h₂ := @hY.2 x
    simp only [mem_sdiff]
    tauto
  refine Finset.sum_nbij' (fun Y => Z \ (Y \ T)) (fun Y => Z \ (Y \ T)) hmem hmem hinv hinv ?_
  intro Y hY
  rw [hs] at hY
  congr 2
  ext x
  simp only [mem_sdiff, not_and, not_not]
  constructor
  · rintro ⟨hxZ, hxY⟩
    exact ⟨⟨hxZ, fun h => absurd h hxY⟩, fun hxT => hxY (hY.1 hxT)⟩
  · rintro ⟨⟨hxZ, h⟩, hxT⟩
    exact ⟨hxZ, fun hxY => hxT (h hxY)⟩

end Transforms

end EnumerativeCombinatorics
