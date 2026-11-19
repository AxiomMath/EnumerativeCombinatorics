/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse
public import EnumerativeCombinatorics.Poset.Basic

/-!
# Intervals of the partition lattice (equation (5.11))

For `σ ≤ π`, the interval `[σ, π]` of the lattice of partitions is the product over the blocks
`B` of `π` of the lattices of partitions of `{C ∈ σ : C ⊆ B}` (Stanley, *Enumerative
Combinatorics* Vol. 2, (5.11); Vol. 1, Example 3.10.4).

The forward map sends `τ ∈ [σ, π]` to the family `B ↦ inducedBlockPartition σ π τ B`, whose
blocks are the sets `{C ∈ σ : C ⊆ D}` for the blocks `D ⊆ B` of `τ`. The inverse sends a family
`(ρ_B)_{B ∈ π}` to the partition of `S` whose blocks are the unions `⋃_{C ∈ Q} C`, `Q ∈ ρ_B`.

## Main results

* `bijOn_inducedBlockPartition_parts`: for `σ ≤ τ ≤ π` and `B ∈ π`, the map
  `D ↦ {C ∈ σ : C ⊆ D}` is a bijection from the blocks of `τ` inside `B` onto the blocks of
  `inducedBlockPartition σ π τ B`.
* `exists_orderIso_Icc_inducedBlockPartition`: the order isomorphism
  `[σ, π] ≃o ∏_{B ∈ π} Π({C ∈ σ : C ⊆ B})`, `τ ↦ (inducedBlockPartition σ π τ B)_B`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {α : Type*} [DecidableEq α] {S : Finset α}

/-- The refinement order on partitions of a finset, in terms of the blocks of its elements. -/
theorem finpartition_le_iff_part_subset {P Q : Finpartition S} :
    P ≤ Q ↔ ∀ x ∈ S, P.part x ⊆ Q.part x := by
  refine ⟨fun h x hx => ?_, fun h b hb => ?_⟩
  · obtain ⟨c, hc, hpc⟩ := h (P.part_mem.2 hx)
    rw [Q.part_eq_of_mem hc (hpc (P.mem_part hx))]
    exact hpc
  · obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hb
    have hxS := P.subset hb hx
    refine ⟨Q.part x, Q.part_mem.2 hxS, ?_⟩
    rw [← P.part_eq_of_mem hb hx]
    exact h x hxS

/-- Two partitions of a finset with the same block at every element are equal. -/
theorem finpartition_eq_of_part_eq {P Q : Finpartition S} (h : ∀ x ∈ S, P.part x = Q.part x) :
    P = Q :=
  le_antisymm (finpartition_le_iff_part_subset.2 fun x hx => (h x hx).subset)
    (finpartition_le_iff_part_subset.2 fun x hx => (h x hx).symm.subset)

/-- Two blocks of a partition sharing an element are equal. -/
theorem finpartition_eq_of_mem_of_mem {P : Finpartition S} {p q : Finset α} (hp : p ∈ P.parts)
    (hq : q ∈ P.parts) {x : α} (hxp : x ∈ p) (hxq : x ∈ q) : p = q := by
  rw [← P.part_eq_of_mem hp hxp, P.part_eq_of_mem hq hxq]

/-- If `P ≤ Q`, the block of `P` of an element of a block `D` of `Q` lies in `D`. -/
theorem finpartition_part_subset_of_le {P Q : Finpartition S} (h : P ≤ Q) {D : Finset α}
    (hD : D ∈ Q.parts) {x : α} (hx : x ∈ D) : P.part x ⊆ D := by
  rw [← Q.part_eq_of_mem hD hx]
  exact finpartition_le_iff_part_subset.1 h x (Q.subset hD hx)

open Classical in
/-- If the block `C` of `σ` lies in the block `D` of `τ`, the block of
`inducedBlockPartition σ π τ B` containing `C` is the set of blocks of `σ` inside `D`. -/
theorem inducedBlockPartition_part {σ π τ : Finpartition S} (B : π.parts)
    (C : {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}) {D : Finset α} (hD : D ∈ τ.parts)
    (hCD : C.1 ⊆ D) :
    (inducedBlockPartition σ π τ B).part C =
      ({C' | C'.1 ⊆ D} : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}) := by
  have huniq : ∀ C' : {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}, ∀ D' ∈ τ.parts,
      C'.1 ⊆ D' → ∀ E ∈ τ.parts, (C'.1 ⊆ E ↔ E = D') := by
    intro C' D' hD' hC'D' E hE
    refine ⟨fun hC'E => ?_, fun hED => hED ▸ hC'D'⟩
    obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts (mem_filter.1 C'.2).1
    exact finpartition_eq_of_mem_of_mem hE hD' (hC'E hx) (hC'D' hx)
  ext C'
  rw [inducedBlockPartition, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro heq
    have hmem : D ∈ ({D ∈ τ.parts | C'.1 ⊆ D} : Finset (Finset α)) :=
      heq ▸ mem_filter.2 ⟨hD, hCD⟩
    exact (mem_filter.1 hmem).2
  · intro hC'D
    ext E
    simp only [mem_filter]
    exact and_congr_right fun hE =>
      (huniq C D hD hCD E hE).trans (huniq C' D hD hC'D E hE).symm

/-- For `σ ≤ τ ≤ π` and `B ∈ π`, `D ↦ σ_D` is a bijection from the blocks of `τ` inside `B` onto
the blocks of `inducedBlockPartition σ π τ B`. -/
@[enumerative_combinatorics "lem_5_1_p7_induced_block_parts"]
theorem bijOn_inducedBlockPartition_parts (σ π τ : Finpartition S)
    (hστ : σ ≤ τ) (hτπ : τ ≤ π) (B : π.parts) :
    Set.BijOn
      (fun D : Finset α =>
        ({C | C.1 ⊆ D} : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}))
      {D | D ∈ τ.parts ∧ D ⊆ (B : Finset α)}
      ((inducedBlockPartition σ π τ B).parts : Set _) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro D ⟨hD, hDB⟩
    obtain ⟨x, hx⟩ := τ.nonempty_of_mem_parts hD
    have hCD := finpartition_part_subset_of_le hστ hD hx
    let C : {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}} :=
      ⟨σ.part x, mem_filter.2 ⟨σ.part_mem.2 (τ.subset hD hx), hCD.trans hDB⟩⟩
    dsimp only
    rw [mem_coe, ← inducedBlockPartition_part B C hD hCD]
    exact Finpartition.part_mem _ |>.2 (mem_univ _)
  · rintro D ⟨hD, hDB⟩ D' ⟨hD', -⟩ heq
    obtain ⟨x, hx⟩ := τ.nonempty_of_mem_parts hD
    have hxS := τ.subset hD hx
    have hCD := finpartition_part_subset_of_le hστ hD hx
    let C : {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}} :=
      ⟨σ.part x, mem_filter.2 ⟨σ.part_mem.2 hxS, hCD.trans hDB⟩⟩
    have hC : C ∈ ({C | C.1 ⊆ D} : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}) :=
      mem_filter.2 ⟨mem_univ _, hCD⟩
    simp only at heq
    rw [heq] at hC
    exact finpartition_eq_of_mem_of_mem hD hD' hx ((mem_filter.1 hC).2 (σ.mem_part hxS))
  · intro p hp
    rw [mem_coe] at hp
    obtain ⟨C, hC⟩ := Finpartition.nonempty_of_mem_parts _ hp
    have hCσ := mem_filter.1 C.2
    obtain ⟨D, hD, hCD⟩ := hστ hCσ.1
    obtain ⟨B', hB', hDB'⟩ := hτπ hD
    obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts hCσ.1
    have hBB' : B' = B := finpartition_eq_of_mem_of_mem hB' B.2 (hDB' (hCD hx)) (hCσ.2 hx)
    refine ⟨D, ⟨hD, hBB' ▸ hDB'⟩, ?_⟩
    rw [← Finpartition.part_eq_of_mem _ hp hC, inducedBlockPartition_part B C hD hCD]

/-- On `[σ, π]`, the map `τ ↦ (inducedBlockPartition σ π τ B)_B` preserves and reflects the
order. -/
theorem inducedBlockPartition_le_iff {σ π τ τ' : Finpartition S} (hστ : σ ≤ τ) (hτπ : τ ≤ π)
    (hστ' : σ ≤ τ') :
    (∀ B : π.parts, inducedBlockPartition σ π τ B ≤ inducedBlockPartition σ π τ' B) ↔
      τ ≤ τ' := by
  constructor
  · intro hle
    refine finpartition_le_iff_part_subset.2 fun x hx => ?_
    have hBmem := π.part_mem.2 hx
    have hDx := τ.part_mem.2 hx
    have hD'x := τ'.part_mem.2 hx
    have hCτ := finpartition_part_subset_of_le hστ hDx (τ.mem_part hx)
    have hCτ' := finpartition_part_subset_of_le hστ' hD'x (τ'.mem_part hx)
    have hτxπ := finpartition_part_subset_of_le hτπ hBmem (π.mem_part hx)
    let B : π.parts := ⟨π.part x, hBmem⟩
    let C : {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}} :=
      ⟨σ.part x, mem_filter.2 ⟨σ.part_mem.2 hx, hCτ.trans hτxπ⟩⟩
    have hh := finpartition_le_iff_part_subset.1 (hle B) C (mem_univ _)
    rw [inducedBlockPartition_part B C hDx hCτ,
      inducedBlockPartition_part B C hD'x hCτ'] at hh
    intro y hy
    have hyS := τ.part_subset x hy
    have hCy := finpartition_part_subset_of_le hστ hDx hy
    let Cy : {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}} :=
      ⟨σ.part y, mem_filter.2 ⟨σ.part_mem.2 hyS, hCy.trans hτxπ⟩⟩
    exact (mem_filter.1 (hh (mem_filter.2 ⟨mem_univ Cy, hCy⟩))).2 (σ.mem_part hyS)
  · intro hττ' B
    refine finpartition_le_iff_part_subset.2 fun C _ => ?_
    obtain ⟨D, hD, hCD⟩ := hστ (mem_filter.1 C.2).1
    obtain ⟨D', hD', hDD'⟩ := hττ' hD
    rw [inducedBlockPartition_part B C hD hCD,
      inducedBlockPartition_part B C hD' (hCD.trans hDD')]
    intro C' hC'
    simp only [mem_filter, mem_univ, true_and] at hC' ⊢
    exact hC'.trans hDD'

/-- A union of blocks of `σ` contained in a block of `π` lies in `S`. -/
theorem biUnion_val_subset {σ π : Finpartition S} {B : π.parts}
    (Q : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}) :
    Q.biUnion Subtype.val ⊆ S :=
  biUnion_subset.2 fun C _ _ hy => σ.subset (mem_filter.1 C.2).1 hy

/-- A union of blocks of `σ` contained in a block `B` of `π` lies in `B`. -/
theorem biUnion_val_subset_block {σ π : Finpartition S} {B : π.parts}
    (Q : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}) :
    Q.biUnion Subtype.val ⊆ B :=
  biUnion_subset.2 fun C _ => (mem_filter.1 C.2).2

/-- Two unions of the blocks of a family of partitions of the sets `{C ∈ σ : C ⊆ B}`, `B ∈ π`,
sharing an element are equal. -/
theorem biUnion_eq_of_mem_of_mem {σ π : Finpartition S}
    {ρ : ∀ B : π.parts,
      Finpartition (univ : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}})}
    {B B' : π.parts} {Q Q'} (hQ : Q ∈ (ρ B).parts) (hQ' : Q' ∈ (ρ B').parts) {y : α}
    (hy : y ∈ Q.biUnion Subtype.val) (hy' : y ∈ Q'.biUnion Subtype.val) :
    Q.biUnion Subtype.val = Q'.biUnion Subtype.val := by
  obtain ⟨C, hCQ, hyC⟩ := mem_biUnion.1 hy
  obtain ⟨C', hC'Q', hyC'⟩ := mem_biUnion.1 hy'
  have hC := mem_filter.1 C.2
  have hC' := mem_filter.1 C'.2
  obtain rfl : B = B' :=
    Subtype.ext (finpartition_eq_of_mem_of_mem B.2 B'.2 (hC.2 hyC) (hC'.2 hyC'))
  obtain rfl : C = C' := Subtype.ext (finpartition_eq_of_mem_of_mem hC.1 hC'.1 hyC hyC')
  rw [finpartition_eq_of_mem_of_mem hQ hQ' hCQ hC'Q']

/-- A family of partitions of the sets `{C ∈ σ : C ⊆ B}`, `B ∈ π`, determines a partition of `S`
whose blocks are the unions of the blocks of the family. -/
theorem exists_finpartition_part_eq_biUnion (σ π : Finpartition S)
    (ρ : ∀ B : π.parts,
      Finpartition (univ : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}})) :
    ∃ τ : Finpartition S, ∀ (B : π.parts), ∀ Q ∈ (ρ B).parts, ∀ x : α,
      x ∈ Q.biUnion Subtype.val → τ.part x = Q.biUnion Subtype.val := by
  classical
  let s : Setoid α :=
    { r := fun x y => x = y ∨ ∃ (B : π.parts), ∃ Q ∈ (ρ B).parts,
        x ∈ Q.biUnion Subtype.val ∧ y ∈ Q.biUnion Subtype.val
      iseqv :=
        { refl := fun _ => Or.inl rfl
          symm := by
            rintro x y (rfl | ⟨B, Q, hQ, hx, hy⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨B, Q, hQ, hy, hx⟩
          trans := by
            rintro x y z (rfl | ⟨B, Q, hQ, hx, hy⟩) (rfl | ⟨B', Q', hQ', hy', hz⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨B', Q', hQ', hy', hz⟩
            · exact Or.inr ⟨B, Q, hQ, hx, hy⟩
            · exact Or.inr ⟨B, Q, hQ, hx, (biUnion_eq_of_mem_of_mem hQ hQ' hy hy').symm ▸ hz⟩ } }
  refine ⟨Finpartition.ofSetSetoid s S, fun B Q hQ x hx => ?_⟩
  ext y
  rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
  refine ⟨?_, fun hy =>
    ⟨biUnion_val_subset Q hx, biUnion_val_subset Q hy, Or.inr ⟨B, Q, hQ, hx, hy⟩⟩⟩
  rintro ⟨-, -, rfl | ⟨B', Q', hQ', hx', hy'⟩⟩
  · exact hx
  · exact (biUnion_eq_of_mem_of_mem hQ hQ' hx hx').symm ▸ hy'

/-- If the blocks of `τ` are the unions of the blocks of a family `ρ` of partitions of the sets
`{C ∈ σ : C ⊆ B}`, `B ∈ π`, then `τ` induces `ρ`. -/
theorem inducedBlockPartition_eq_of_part_eq_biUnion {σ π τ : Finpartition S}
    {ρ : ∀ B : π.parts,
      Finpartition (univ : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}})}
    (hτ : ∀ (B : π.parts), ∀ Q ∈ (ρ B).parts, ∀ x : α,
      x ∈ Q.biUnion Subtype.val → τ.part x = Q.biUnion Subtype.val) :
    inducedBlockPartition σ π τ = ρ := by
  funext B
  refine finpartition_eq_of_part_eq fun C _ => ?_
  have hQ := (ρ B).part_mem.2 (mem_univ C)
  have hCQ := (ρ B).mem_part (mem_univ C)
  obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts (mem_filter.1 C.2).1
  have hxU : x ∈ ((ρ B).part C).biUnion Subtype.val := mem_biUnion.2 ⟨C, hCQ, hx⟩
  have hDmem : ((ρ B).part C).biUnion Subtype.val ∈ τ.parts := by
    rw [← hτ B _ hQ x hxU]
    exact τ.part_mem.2 (biUnion_val_subset _ hxU)
  rw [inducedBlockPartition_part B C hDmem (subset_biUnion_of_mem Subtype.val hCQ)]
  ext C'
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun hC' => ?_, fun hC' => subset_biUnion_of_mem Subtype.val hC'⟩
  obtain ⟨y, hy⟩ := σ.nonempty_of_mem_parts (mem_filter.1 C'.2).1
  obtain ⟨C'', hC''Q, hyC''⟩ := mem_biUnion.1 (hC' hy)
  obtain rfl : C' = C'' := Subtype.ext
    (finpartition_eq_of_mem_of_mem (mem_filter.1 C'.2).1 (mem_filter.1 C''.2).1 hy hyC'')
  exact hC''Q

/-- Every family of partitions of the sets `{C ∈ σ : C ⊆ B}`, `B ∈ π`, is induced by some
`τ ∈ [σ, π]`: the partition whose blocks are the unions of the blocks of the family. -/
theorem exists_inducedBlockPartition_eq (σ π : Finpartition S) (h : σ ≤ π)
    (ρ : ∀ B : π.parts,
      Finpartition (univ : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}})) :
    ∃ τ : Finpartition S, σ ≤ τ ∧ τ ≤ π ∧ inducedBlockPartition σ π τ = ρ := by
  have hcover : ∀ x ∈ S, ∃ (B : π.parts), ∃ Q ∈ (ρ B).parts, x ∈ Q.biUnion Subtype.val := by
    intro x hx
    have hBmem := π.part_mem.2 hx
    let B : π.parts := ⟨π.part x, hBmem⟩
    let C : {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}} :=
      ⟨σ.part x, mem_filter.2 ⟨σ.part_mem.2 hx,
        finpartition_part_subset_of_le h hBmem (π.mem_part hx)⟩⟩
    exact ⟨B, (ρ B).part C, (ρ B).part_mem.2 (mem_univ _),
      mem_biUnion.2 ⟨C, (ρ B).mem_part (mem_univ _), σ.mem_part hx⟩⟩
  obtain ⟨τ, hτ⟩ := exists_finpartition_part_eq_biUnion σ π ρ
  refine ⟨τ, finpartition_le_iff_part_subset.2 fun x hx => ?_,
    finpartition_le_iff_part_subset.2 fun x hx => ?_,
    inducedBlockPartition_eq_of_part_eq_biUnion hτ⟩
  · obtain ⟨B, Q, hQ, hxU⟩ := hcover x hx
    obtain ⟨C, hCQ, hxC⟩ := mem_biUnion.1 hxU
    rw [hτ B Q hQ x hxU, σ.part_eq_of_mem (mem_filter.1 C.2).1 hxC]
    exact subset_biUnion_of_mem Subtype.val hCQ
  · obtain ⟨B, Q, hQ, hxU⟩ := hcover x hx
    rw [hτ B Q hQ x hxU, π.part_eq_of_mem B.2 (biUnion_val_subset_block Q hxU)]
    exact biUnion_val_subset_block Q

/-- (5.11), product form (Vol. 1, Example 3.10.4): for `σ ≤ π`, the map
`τ ↦ (inducedBlockPartition σ π τ B)_{B ∈ π}` is an order isomorphism
`[σ, π] ≃o ∏_{B ∈ π} Π({C ∈ σ : C ⊆ B})`. -/
@[enumerative_combinatorics "lem_5_1_p7_interval_decomp"]
theorem exists_orderIso_Icc_inducedBlockPartition
    (σ π : Finpartition S) (h : σ ≤ π) :
    ∃ e : Set.Icc σ π ≃o
        ∀ B : π.parts, Finpartition (univ : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}),
      ∀ τ : Set.Icc σ π, e τ = inducedBlockPartition σ π τ := by
  have hle : ∀ τ τ' : Set.Icc σ π,
      inducedBlockPartition σ π τ ≤ inducedBlockPartition σ π τ' ↔ τ ≤ τ' := fun τ τ' =>
    Pi.le_def.trans (inducedBlockPartition_le_iff τ.2.1 τ.2.2 τ'.2.1)
  have hsurj : Function.Surjective
      (OrderEmbedding.ofMapLEIff (fun τ : Set.Icc σ π => inducedBlockPartition σ π τ) hle) := by
    intro ρ
    obtain ⟨τ, h₁, h₂, h₃⟩ := exists_inducedBlockPartition_eq σ π h ρ
    exact ⟨⟨τ, h₁, h₂⟩, h₃⟩
  exact ⟨RelIso.ofSurjective _ hsurj, fun _ => rfl⟩

end EnumerativeCombinatorics
