/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse
public import EnumerativeCombinatorics.Poset.Basic

/-!
# The partition sum depends only on the size of the set

The sum (5.3) of Stanley, *Enumerative Combinatorics* Vol. 2, over the partitions of a finite set
`S` is unchanged when `S` is replaced by `[#S]`.

## Main definitions

* `EnumerativeCombinatorics.finpartitionMap`: the image of a partition of `S` under an
  embedding `e`, a partition of `S.map e`.
* `EnumerativeCombinatorics.finpartitionComap`: the preimage of a partition of
  `S.map e`, a partition of `S`.
* `EnumerativeCombinatorics.finpartitionMapEquiv`: the bijection between the two.

## Main results

* `EnumerativeCombinatorics.partitionSum_map`: the partition sum is invariant under
  relabelling along an embedding.
* `EnumerativeCombinatorics.partitionSum_eq_partitionSum_univ_fin`: the partition sum
  over `S` equals that over `Fin #S`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2 (Cambridge, 1999), Section 5.1.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section Transport

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The image of a partition of `S` under an embedding `e`, a partition of `S.map e`. -/
def finpartitionMap (e : α ↪ β) {S : Finset α} (P : Finpartition S) :
    Finpartition (S.map e) where
  parts := P.parts.map (mapEmbedding e).toEmbedding
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [coe_map, Set.mem_image, mem_coe] at hA hB
    obtain ⟨A, hA, rfl⟩ := hA
    obtain ⟨B, hB, rfl⟩ := hB
    simpa [Function.onFun, disjoint_map] using P.disjoint hA hB fun h => hAB (h ▸ rfl)
  sup_parts := by
    ext x
    simp only [mem_sup, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, id_eq,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨B, hB, a, ha, rfl⟩
      exact ⟨a, P.le hB ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨B, hB, haB⟩ := P.exists_mem ha
      exact ⟨B, hB, a, haB, rfl⟩
  bot_notMem := by
    simp only [bot_eq_empty, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
      map_eq_empty, not_exists, not_and]
    rintro B hB rfl
    exact P.bot_notMem hB

/-- The blocks of `finpartitionMap e P` are the images under `e` of the blocks of `P`. -/
@[simp]
theorem parts_finpartitionMap (e : α ↪ β) {S : Finset α} (P : Finpartition S) :
    (finpartitionMap e P).parts = P.parts.map (mapEmbedding e).toEmbedding :=
  rfl

omit [DecidableEq α] [DecidableEq β] in
/-- If `B ⊆ S.map e`, then the image under `e` of the preimage of `B` under `e` is `B`. -/
theorem map_preimage_of_subset_map (e : α ↪ β) {S : Finset α} {B : Finset β}
    (hB : B ⊆ S.map e) : (B.preimage e e.injective.injOn).map e = B := by
  ext b
  simp only [mem_map, mem_preimage]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hb
    obtain ⟨a, -, rfl⟩ := mem_map.1 (hB hb)
    exact ⟨a, hb, rfl⟩

/-- The preimage of a partition of `S.map e` under an embedding `e`, a partition of `S`. -/
noncomputable def finpartitionComap (e : α ↪ β) {S : Finset α} (Q : Finpartition (S.map e)) :
    Finpartition S where
  parts := Q.parts.image fun B => B.preimage e e.injective.injOn
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [coe_image, Set.mem_image, mem_coe] at hA hB
    obtain ⟨A, hA, rfl⟩ := hA
    obtain ⟨B, hB, rfl⟩ := hB
    simp only [Function.onFun, id_eq]
    exact disjoint_left.2 fun a ha hb =>
      disjoint_left.1 (Q.disjoint hA hB fun h => hAB (h ▸ rfl)) (mem_preimage.1 ha)
        (mem_preimage.1 hb)
  sup_parts := by
    ext a
    simp only [mem_sup, mem_image, id_eq, exists_exists_and_eq_and, mem_preimage]
    constructor
    · rintro ⟨B, hB, ha⟩
      simpa using Q.le hB ha
    · intro ha
      exact Q.exists_mem (mem_map_of_mem e ha)
  bot_notMem := by
    simp only [bot_eq_empty, mem_image, not_exists, not_and]
    intro B hB h
    obtain rfl : B = ∅ := by simpa [h] using (map_preimage_of_subset_map e (Q.le hB)).symm
    exact Q.bot_notMem hB

/-- The blocks of `finpartitionComap e Q` are the preimages under `e` of the blocks of `Q`. -/
@[simp]
theorem parts_finpartitionComap (e : α ↪ β) {S : Finset α} (Q : Finpartition (S.map e)) :
    (finpartitionComap e Q).parts = Q.parts.image fun B => B.preimage e e.injective.injOn :=
  rfl

/-- Partitions of `S` correspond to partitions of `S.map e`, by mapping the blocks along `e`. -/
noncomputable def finpartitionMapEquiv (e : α ↪ β) (S : Finset α) :
    Finpartition S ≃ Finpartition (S.map e) where
  toFun := finpartitionMap e
  invFun := finpartitionComap e
  left_inv P := by
    ext B
    simp only [parts_finpartitionComap, parts_finpartitionMap, mem_image, mem_map,
      RelEmbedding.coe_toEmbedding, mapEmbedding_apply, exists_exists_and_eq_and,
      preimage_map, exists_eq_right]
  right_inv Q := by
    ext B
    simp only [parts_finpartitionMap, parts_finpartitionComap, mem_map, mem_image,
      RelEmbedding.coe_toEmbedding, mapEmbedding_apply, exists_exists_and_eq_and]
    constructor
    · rintro ⟨C, hC, rfl⟩
      rwa [map_preimage_of_subset_map e (Q.le hC)]
    · intro hB
      exact ⟨B, hB, map_preimage_of_subset_map e (Q.le hB)⟩

/-- The blocks of `finpartitionMapEquiv e S P` are the images under `e` of the blocks of `P`. -/
@[simp]
theorem parts_finpartitionMapEquiv (e : α ↪ β) (S : Finset α) (P : Finpartition S) :
    (finpartitionMapEquiv e S P).parts = P.parts.map (mapEmbedding e).toEmbedding :=
  rfl

end Transport

variable {K : Type*} [CommRing K] [Algebra ℚ K]

omit [Algebra ℚ K] in
/-- The partition sum is invariant under relabelling the ground set along an embedding. -/
theorem partitionSum_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f g : ℕ → K)
    (e : α ↪ β) (S : Finset α) :
    partitionSum f g (S.map e) = partitionSum f g S := by
  unfold partitionSum
  refine (Fintype.sum_equiv (finpartitionMapEquiv e S) _ _ fun P => ?_).symm
  simp [prod_map]

-- The statement keeps the section's `[Algebra ℚ K]` binder (shared with the other statements of
-- §5.1), which the proof does not use.
set_option linter.unusedSectionVars false in
/-- The partition sum (5.3) on a finite set `S` depends only on `#S`. -/
@[enumerative_combinatorics "lem_5_1_p3_card_invariant"]
theorem partitionSum_eq_partitionSum_univ_fin {α : Type*}
    [DecidableEq α] (f g : ℕ → K) (S : Finset α) :
    partitionSum f g S = partitionSum f g (univ : Finset (Fin #S)) := by
  have h : (univ : Finset (Fin #S)).map
      (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))) = S := by
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
    · intro hx
      exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  conv_lhs => rw [← h]
  exact partitionSum_map f g _ _

end EnumerativeCombinatorics
