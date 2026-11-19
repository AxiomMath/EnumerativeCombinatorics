/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.ExponentialFormula.PartitionLatticeInterval
public import EnumerativeCombinatorics.ExponentialFormula.ExponentialStructure
public import EnumerativeCombinatorics.ExponentialFormula.KerPartition

/-!
# `r`-partitions: the basic facts (Example 5.5.2(d))

## Upper and lower sets of set partitions

The partitions above a set partition `σ` are the partitions of the set of blocks of `σ`, and the
balanced partitions below an `r`-partition `π` are the families of balanced partitions of its
blocks (Stanley, *Enumerative Combinatorics* Vol. 2, Example 5.5.2(d), p. 46).

### Main results

* `EnumerativeCombinatorics.Finpartition.nonempty_orderIso_Ici`: the partitions of `X` above
  `σ` form a poset isomorphic to `Π(σ)`, the partitions of the set of blocks of `σ`.
* `EnumerativeCombinatorics.RPartition.nonempty_orderIso_Iic_pi_balancedPartition`: the
  `r`-partitions below `π` form a poset isomorphic to `∏_{B ∈ π} Bal(B)`.

### Implementation notes

A partition `P` of `s` is handled through the map `P.part`, sending an element to the block
containing it: two partitions are equal when the relations `P.part a = P.part b` agree on `s`, and
`P ≤ Q` when `P.part a ⊆ Q.part a` for every `a ∈ s`. A partition is built back from a map `g` as
the partition of `s` into the nonempty fibres of `g`. The coarsening `τ ≥ σ` corresponds to the
partition of `σ.parts` into the fibres of `B ↦ τ.part b` (`b ∈ B`), and a partition `P` of
`σ.parts` to the partition of `X` into the fibres of `x ↦ P.part (σ.part x)`. Below an
`r`-partition `π`, a refinement `ρ` restricts to the partition of each block `B` into the fibres
of `ρ.part`, and a family of balanced partitions of the blocks glues to `Finpartition.bind`.

### References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]

## `r`-partitions: slices, coarsenings, the top, minimal elements, upper intervals

The basic facts about the `r`-partitions of Example 5.5.2(d) of Stanley, *Enumerative
Combinatorics* Vol. 2 (p. 46).

### Main results

* `RPartition.pairSlice_nonempty_disjoint_biUnion`: for each `j`, the `j`-th slices of the
  blocks of an `r`-partition partition `α`.
* `RPartition.isBalanced_of_le`: every coarsening of an `r`-partition is balanced.
* `RPartition.exists_parts_eq_singleton_univ`: the one-block partition is the top
  `r`-partition.
* `RPartition.nonempty_orderIso_Icc_top`: upper intervals are partition lattices.
* `RPartition.isMin_iff`, `RPartition.card_parts_of_isMin`: the minimal `r`-partitions
  are those whose blocks have one-element slices, and they have `#α` blocks.

### Implementation notes

A minimal `r`-partition is characterised by splitting: a block whose slices have `s ≥ 2`
elements is the disjoint union of a block `D` taking one element of each slice and the rest
`B \ D`, and replacing `B` by `D` and `B \ D` gives a strictly finer `r`-partition.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace Finpartition

variable {β γ : Type*} [DecidableEq β] {s : Finset β}

/-- For `a ∈ s`, the blocks of `P` containing `a` and `b` agree iff `b` is in the block of `a`. -/
theorem part_eq_part_iff (P : Finpartition s) {a b : β} (ha : a ∈ s) :
    P.part a = P.part b ↔ b ∈ P.part a := by
  refine ⟨fun h => ?_, fun h => (P.part_eq_of_mem (P.part_mem.2 ha) h).symm⟩
  have hb : b ∈ s := by
    by_contra hb
    rw [P.part_eq_empty.2 hb] at h
    exact (P.part_nonempty.2 ha).ne_empty h
  rw [h]
  exact P.mem_part hb

/-- For `a ∈ s`, the block of `P` containing `a` consists of the `b ∈ s` lying in the same block
as `a`. -/
theorem part_eq_filter (P : Finpartition s) {a : β} (ha : a ∈ s) :
    P.part a = s.filter fun b => P.part a = P.part b := by
  ext b
  rw [mem_filter, part_eq_part_iff P ha]
  exact ⟨fun h => ⟨P.part_subset a h, h⟩, fun h => h.2⟩

/-- Two partitions of `s` are equal if they induce the same relation "lie in the same block" on
`s`. -/
theorem eq_of_forall_part_eq_iff {P Q : Finpartition s}
    (h : ∀ a ∈ s, ∀ b ∈ s, P.part a = P.part b ↔ Q.part a = Q.part b) : P = Q := by
  refine finpartition_eq_of_part_eq fun a ha => ?_
  rw [part_eq_filter P ha, part_eq_filter Q ha]
  exact filter_congr fun b hb => h a ha b hb

/-- `P ≤ Q` iff any two elements of `s` in the same block of `P` are in the same block of `Q`. -/
theorem le_iff_forall_part_eq_imp {P Q : Finpartition s} :
    P ≤ Q ↔ ∀ a ∈ s, ∀ b ∈ s, P.part a = P.part b → Q.part a = Q.part b := by
  rw [finpartition_le_iff_part_subset]
  refine ⟨fun h a ha b _ hab => ?_, fun h a ha b hb => ?_⟩
  · rw [part_eq_part_iff Q ha]
    exact h a ha ((part_eq_part_iff P ha).1 hab)
  · rw [← part_eq_part_iff Q ha]
    exact h a ha b (P.part_subset a hb) ((part_eq_part_iff P ha).2 hb)

/-- For `a, b ∈ s`, `a` and `b` lie in the same block of `kerPartition g s` iff `g a = g b`. -/
theorem part_kerPartition_eq_iff [DecidableEq γ] {g : β → γ} {a b : β} (ha : a ∈ s)
    (hb : b ∈ s) : (kerPartition g s).part a = (kerPartition g s).part b ↔ g a = g b := by
  rw [part_eq_part_iff _ ha, mem_part_kerPartition]
  simp [ha, hb]

/-- If `σ ≤ τ`, the union of the `τ`-blocks of the elements of a block `B` of `σ` is the
`τ`-block of any `b ∈ B`. -/
theorem sup_part_eq_of_le {σ τ : Finpartition s} (hτ : σ ≤ τ) {B : Finset β}
    (hB : B ∈ σ.parts) {b : β} (hb : b ∈ B) : B.sup τ.part = τ.part b := by
  refine le_antisymm (Finset.sup_le fun b' hb' => ?_) (Finset.le_sup (f := τ.part) hb)
  exact (le_iff_forall_part_eq_imp.1 hτ b' (σ.le hB hb') b (σ.le hB hb)
    (by rw [σ.part_eq_of_mem hB hb, σ.part_eq_of_mem hB hb'])).le

/-- If `ρ ≤ π`, the partition of a block `B` of `π` into the fibres of `ρ.part` has the same
blocks as `ρ`. -/
theorem part_kerPartition_part_of_le {ρ π : Finpartition s} (hρ : ρ ≤ π) {B : Finset β}
    (hB : B ∈ π.parts) {x : β} (hx : x ∈ B) : (kerPartition ρ.part B).part x = ρ.part x := by
  have hxs := π.le hB hx
  ext y
  rw [mem_part_kerPartition, ← part_eq_part_iff ρ hxs]
  refine ⟨fun h => h.2.2, fun h => ⟨hx, ?_, h⟩⟩
  rw [← π.part_eq_of_mem hB hx]
  exact finpartition_le_iff_part_subset.1 hρ x hxs ((part_eq_part_iff ρ hxs).1 h)

/-- The block of `x` in `π.bind Q` is the block of `x` in the partition `Q` assigns to the
`π`-block of `x`. -/
theorem part_bind {π : Finpartition s} (Q : ∀ B ∈ π.parts, Finpartition B) {x : β}
    (hx : x ∈ s) : (π.bind Q).part x = (Q (π.part x) (π.part_mem.2 hx)).part x :=
  (π.bind Q).part_eq_of_mem (Finpartition.mem_bind.2 ⟨_, π.part_mem.2 hx,
    (Q _ _).part_mem.2 (π.mem_part hx)⟩) ((Q _ _).mem_part (π.mem_part hx))

end Finpartition

open EnumerativeCombinatorics.Finpartition

/-- Upper sets of a set partition (Example 5.5.2(d), p. 46): the partitions of `X` above `σ` form
a poset isomorphic to the poset of partitions of the set of blocks of `σ`. -/
@[enumerative_combinatorics "lem_5_5_p46_partition_upper"]
theorem Finpartition.nonempty_orderIso_Ici.{u_2} {β : Type u_2} [DecidableEq β] {X : Finset β}
    (σ : Finpartition X) : Nonempty (Set.Ici σ ≃o Finpartition σ.parts) := by
  let Φ : Finpartition X → Finpartition σ.parts := fun τ =>
    kerPartition (fun B => B.sup τ.part) σ.parts
  let Ψ : Finpartition σ.parts → Finpartition X := fun P =>
    kerPartition (fun x => P.part (σ.part x)) X
  have hΦ : ∀ τ : Finpartition X, σ ≤ τ → ∀ x ∈ X, ∀ y ∈ X,
      (Φ τ).part (σ.part x) = (Φ τ).part (σ.part y) ↔ τ.part x = τ.part y := by
    intro τ hτ x hx y hy
    rw [part_kerPartition_eq_iff (σ.part_mem.2 hx) (σ.part_mem.2 hy),
      sup_part_eq_of_le hτ (σ.part_mem.2 hx) (σ.mem_part hx),
      sup_part_eq_of_le hτ (σ.part_mem.2 hy) (σ.mem_part hy)]
  have hΨ : ∀ P : Finpartition σ.parts, ∀ x ∈ X, ∀ y ∈ X,
      (Ψ P).part x = (Ψ P).part y ↔ P.part (σ.part x) = P.part (σ.part y) :=
    fun P x hx y hy => part_kerPartition_eq_iff hx hy
  have hσΨ : ∀ P, σ ≤ Ψ P := fun P => le_iff_forall_part_eq_imp.2 fun x hx y hy hxy =>
    (hΨ P x hx y hy).2 (by rw [hxy])
  have hblock : ∀ B ∈ σ.parts, ∃ b ∈ X, σ.part b = B := fun B hB => by
    obtain ⟨b, hb⟩ := σ.nonempty_of_mem_parts hB
    exact ⟨b, σ.le hB hb, σ.part_eq_of_mem hB hb⟩
  refine ⟨Equiv.toOrderIso
    { toFun := fun τ => Φ τ.1
      invFun := fun P => ⟨Ψ P, hσΨ P⟩
      left_inv := fun τ => Subtype.ext <| eq_of_forall_part_eq_iff fun x hx y hy => by
        rw [hΨ _ x hx y hy, hΦ τ.1 τ.2 x hx y hy]
      right_inv := fun P => eq_of_forall_part_eq_iff fun B hB B' hB' => by
        obtain ⟨b, hb, rfl⟩ := hblock B hB
        obtain ⟨b', hb', rfl⟩ := hblock B' hB'
        rw [hΦ _ (hσΨ P) b hb b' hb', hΨ P b hb b' hb'] } ?_ ?_⟩
  · intro τ τ' hττ'
    refine le_iff_forall_part_eq_imp.2 fun B hB B' hB' h => ?_
    obtain ⟨b, hb, rfl⟩ := hblock B hB
    obtain ⟨b', hb', rfl⟩ := hblock B' hB'
    exact (hΦ τ'.1 τ'.2 b hb b' hb').2 <| le_iff_forall_part_eq_imp.1 hττ' b hb b' hb'
      ((hΦ τ.1 τ.2 b hb b' hb').1 h)
  · intro P P' hPP'
    exact le_iff_forall_part_eq_imp.2 fun x hx y hy h =>
      (hΨ P' x hx y hy).2 <| le_iff_forall_part_eq_imp.1 hPP' _ (σ.part_mem.2 hx) _
        (σ.part_mem.2 hy) ((hΨ P x hx y hy).1 h)

/-- Lower sets of `r`-partitions as a product (Example 5.5.2(d), p. 46): the `r`-partitions below
`π` form a poset isomorphic to the product over the blocks `B` of `π` of `Bal(B)`. -/
@[enumerative_combinatorics "lem_5_5_p46_lower_prod"]
theorem RPartition.nonempty_orderIso_Iic_pi_balancedPartition {r : ℕ} {α : Type*}
    [DecidableEq α] [Fintype α] (π : RPartition r α) :
    Nonempty (Set.Iic π ≃o ((B : π.1.parts) → BalancedPartition r (B : Finset (Fin r × α)))) := by
  have hFbal : ∀ ρ : Set.Iic π, ∀ B : π.1.parts,
      IsBalanced (kerPartition ρ.1.1.part (B : Finset (Fin r × α))) := by
    intro ρ B C hC
    obtain ⟨x, hx, rfl⟩ := (kerPartition ρ.1.1.part (B : Finset (Fin r × α))).part_surjOn hC
    rw [part_kerPartition_part_of_le ρ.2 B.2 hx]
    exact ρ.1.2 _ (ρ.1.1.part_mem.2 (mem_univ x))
  let F : Set.Iic π → (B : π.1.parts) → BalancedPartition r (B : Finset (Fin r × α)) :=
    fun ρ B => ⟨kerPartition ρ.1.1.part B, hFbal ρ B⟩
  let G₀ : ((B : π.1.parts) → BalancedPartition r (B : Finset (Fin r × α))) →
      Finpartition (univ : Finset (Fin r × α)) := fun Q => π.1.bind fun B hB => (Q ⟨B, hB⟩).1
  have hG : ∀ Q x, (G₀ Q).part x =
      (Q ⟨π.1.part x, π.1.part_mem.2 (mem_univ x)⟩).1.part x := fun Q x =>
    part_bind (π := π.1) _ (mem_univ x)
  have hGbal : ∀ Q, IsBalanced (G₀ Q) := by
    intro Q C hC
    obtain ⟨B, hB, hC⟩ := Finpartition.mem_bind.1 hC
    exact (Q ⟨B, hB⟩).2 C hC
  have hGle : ∀ Q, (⟨G₀ Q, hGbal Q⟩ : RPartition r α) ≤ π := by
    intro Q C hC
    obtain ⟨B, hB, hC⟩ := Finpartition.mem_bind.1 hC
    exact ⟨B, hB, (Q ⟨B, hB⟩).1.le hC⟩
  let G : ((B : π.1.parts) → BalancedPartition r (B : Finset (Fin r × α))) → Set.Iic π :=
    fun Q => ⟨⟨G₀ Q, hGbal Q⟩, hGle Q⟩
  refine ⟨Equiv.toOrderIso
    { toFun := F
      invFun := G
      left_inv := fun ρ => Subtype.ext <| Subtype.ext <| finpartition_eq_of_part_eq fun x _ => by
        change (G₀ (F ρ)).part x = ρ.1.1.part x
        rw [hG]
        exact part_kerPartition_part_of_le ρ.2 (π.1.part_mem.2 (mem_univ x))
          (π.1.mem_part (mem_univ x))
      right_inv := fun Q => funext fun B => Subtype.ext <| finpartition_eq_of_part_eq fun x hx => by
        change (kerPartition (G₀ Q).part B).part x = (Q B).1.part x
        rw [part_kerPartition_part_of_le (hGle Q) B.2 hx, hG]
        exact congrArg (fun B' => (Q B').1.part x) (Subtype.ext (π.1.part_eq_of_mem B.2 hx)) }
      ?_ ?_⟩
  · intro ρ ρ' hρρ' B
    change kerPartition ρ.1.1.part B ≤ kerPartition ρ'.1.1.part B
    refine finpartition_le_iff_part_subset.2 fun x hx => ?_
    rw [part_kerPartition_part_of_le ρ.2 B.2 hx, part_kerPartition_part_of_le ρ'.2 B.2 hx]
    exact finpartition_le_iff_part_subset.1 hρρ' x (mem_univ x)
  · intro Q Q' hQQ'
    change G₀ Q ≤ G₀ Q'
    refine finpartition_le_iff_part_subset.2 fun x _ => ?_
    rw [hG, hG]
    exact finpartition_le_iff_part_subset.1 (hQQ' ⟨π.1.part x, π.1.part_mem.2 (mem_univ x)⟩) x
      (π.1.mem_part (mem_univ x))

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

variable {r : ℕ} {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- An element `x` lies in the `j`-th slice of `C` if and only if `(j, x) ∈ C`. -/
theorem mem_pairSlice {C : Finset (Fin r × α)} {j : Fin r} {x : α} :
    x ∈ pairSlice C j ↔ (j, x) ∈ C := by
  simp [pairSlice]

omit [Fintype α] in
/-- If `C ⊆ C'`, then the `j`-th slice of `C` is contained in the `j`-th slice of `C'`. -/
theorem pairSlice_mono {C C' : Finset (Fin r × α)} (h : C ⊆ C') (j : Fin r) :
    pairSlice C j ⊆ pairSlice C' j := fun _ hx => mem_pairSlice.2 (h (mem_pairSlice.1 hx))

/-- The slices of an `r`-partition (Example 5.5.2(d)(i), p. 46): for every `j`, the `j`-th slices
of the blocks of `π` are nonempty, pairwise disjoint, and cover `α`. -/
@[enumerative_combinatorics "lem_5_5_p46_slices"]
theorem RPartition.pairSlice_nonempty_disjoint_biUnion (π : RPartition r α) (j : Fin r) :
    (∀ B ∈ π.1.parts, (pairSlice B j).Nonempty) ∧
      (∀ B ∈ π.1.parts, ∀ B' ∈ π.1.parts, B ≠ B' → Disjoint (pairSlice B j) (pairSlice B' j)) ∧
      π.1.parts.biUnion (fun B => pairSlice B j) = univ := by
  refine ⟨fun B hB => ?_, fun B hB B' hB' hne => ?_, ?_⟩
  · obtain ⟨⟨i, x⟩, hx⟩ := π.1.nonempty_of_mem_parts hB
    have : 0 < #(pairSlice B i) := card_pos.2 ⟨x, mem_pairSlice.2 hx⟩
    rw [π.2 B hB i j] at this
    exact card_pos.1 this
  · exact Finset.disjoint_left.2 fun x hx hx' =>
      hne (π.1.eq_of_mem_parts hB hB' (mem_pairSlice.1 hx) (mem_pairSlice.1 hx'))
  · ext x
    simp only [mem_biUnion, mem_univ, iff_true]
    obtain ⟨B, hB, hx⟩ := π.1.exists_mem (mem_univ (j, x))
    exact ⟨B, hB, mem_pairSlice.2 hx⟩

/-- Coarsenings of `r`-partitions are `r`-partitions (Example 5.5.2(d), p. 46): a partition of
`[r] × α` above an `r`-partition is balanced. -/
@[enumerative_combinatorics "lem_5_5_p46_coarsen"]
theorem RPartition.isBalanced_of_le (π : RPartition r α)
    {σ : Finpartition (univ : Finset (Fin r × α))} (h : π.1 ≤ σ) : IsBalanced σ := by
  intro C hC j j'
  have key : ∀ i, pairSlice C i = (π.1.parts.filter (· ⊆ C)).biUnion (pairSlice · i) := by
    intro i
    ext x
    simp only [mem_biUnion, mem_filter, mem_pairSlice]
    refine ⟨fun hx => ?_, fun ⟨_, ⟨_, hBC⟩, hx⟩ => hBC hx⟩
    obtain ⟨B, hB, hxB⟩ := π.1.exists_mem (mem_univ (i, x))
    obtain ⟨D, hD, hBD⟩ := h hB
    have hDC : D = C := σ.eq_of_mem_parts hD hC (hBD hxB) hx
    exact ⟨B, ⟨hB, hDC ▸ hBD⟩, hxB⟩
  have hd : ∀ i, ((π.1.parts.filter (· ⊆ C) : Finset _) : Set _).PairwiseDisjoint
      (pairSlice · i) := fun i B hB B' hB' hne =>
    (RPartition.pairSlice_nonempty_disjoint_biUnion π i).2.1 B (mem_filter.1 hB).1 B'
      (mem_filter.1 hB').1 hne
  rw [key, key, card_biUnion (hd j), card_biUnion (hd j')]
  exact sum_congr rfl fun B hB => π.2 B (mem_filter.1 hB).1 j j'

/-- The greatest `r`-partition (Example 5.5.2(d), p. 46): for nonempty `α`, the partition of
`[r] × α` with the single block `[r] × α` is an `r`-partition and lies above every
`r`-partition. -/
@[enumerative_combinatorics "lem_5_5_p46_top"]
theorem RPartition.exists_parts_eq_singleton_univ (hr : 0 < r) [Nonempty α] :
    ∃ t : RPartition r α, t.1.parts = {univ} ∧ ∀ σ : RPartition r α, σ ≤ t := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hne : (univ : Finset (Fin r × α)) ≠ ⊥ := univ_nonempty.ne_empty
  have hslice : ∀ i, pairSlice (univ : Finset (Fin r × α)) i = univ := fun i => by
    ext x
    simp [mem_pairSlice]
  refine ⟨⟨Finpartition.indiscrete hne, ?_⟩, Finpartition.indiscrete_parts hne, ?_⟩
  · intro C hC j j'
    rw [Finpartition.indiscrete_parts, mem_singleton] at hC
    subst hC
    rw [hslice, hslice]
  · intro σ
    change σ.1 ≤ Finpartition.indiscrete hne
    intro B _
    exact ⟨univ, by simp, subset_univ _⟩

/-- Upper intervals of `r`-partitions, axiom (E2) for Example 5.5.2(d) (p. 46): for nonempty `α`,
the interval from `π` to the one-block `r`-partition is isomorphic to `Π_{#π}`. -/
@[enumerative_combinatorics "lem_5_5_p46_upper_interval"]
theorem RPartition.nonempty_orderIso_Icc_top (hr : 0 < r) [Nonempty α] (π t : RPartition r α)
    (ht : t.1.parts = {univ}) :
    Nonempty (Set.Icc π t ≃o SetPartitionLattice #π.1.parts) := by
  obtain ⟨t', ht', htop⟩ := RPartition.exists_parts_eq_singleton_univ (α := α) hr
  obtain rfl : t = t' := Subtype.ext (Finpartition.ext (ht.trans ht'.symm))
  let e : Set.Icc π t ≃o Set.Ici π.1 :=
    { toFun := fun σ => ⟨σ.1.1, σ.2.1⟩
      invFun := fun σ => ⟨⟨σ.1, RPartition.isBalanced_of_le π σ.2⟩, σ.2, htop _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  obtain ⟨f⟩ := Finpartition.nonempty_orderIso_Ici π.1
  obtain ⟨g⟩ := Finpartition.nonempty_orderIso_of_equiv (X := π.1.parts)
    (Y := (univ : Finset (Fin #π.1.parts)))
    (π.1.parts.equivFin.trans (Equiv.subtypeUnivEquiv mem_univ).symm)
  exact ⟨e.trans (f.trans g)⟩

/-- Splitting a block `B` of a partition into `D ⊆ B` and `B \ D` (both nonempty) gives a finer
partition whose blocks are `D`, `B \ D` and the other blocks. -/
theorem Finpartition.exists_le_parts_split {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (P : Finpartition s) {B D : Finset ι} (hB : B ∈ P.parts) (hDB : D ⊆ B) (hD : D ≠ ⊥)
    (hE : B \ D ≠ ⊥) :
    ∃ Q : Finpartition s, Q ≤ P ∧
      ∀ C, C ∈ Q.parts ↔ C = D ∨ C = B \ D ∨ (C ∈ P.parts ∧ C ≠ B) := by
  let split : Finpartition B :=
    (Finpartition.indiscrete hD).extend hE disjoint_sdiff_self_right (sup_sdiff_cancel_right hDB)
  have hsplit : split.parts = {B \ D, D} := by
    simp only [split, Finpartition.extend_parts, Finpartition.indiscrete_parts]
  let Q : ∀ A ∈ P.parts, Finpartition A := fun A hA =>
    if h : B = A then split.copy h else Finpartition.indiscrete (P.ne_bot hA)
  refine ⟨P.bind Q, fun C hC => ?_, fun C => ?_⟩
  · obtain ⟨A, hA, hC⟩ := Finpartition.mem_bind.1 hC
    exact ⟨A, hA, (Q A hA).le hC⟩
  rw [Finpartition.mem_bind]
  constructor
  · rintro ⟨A, hA, hC⟩
    by_cases h : B = A
    · simp only [Q, h, dite_true, Finpartition.copy_parts] at hC
      subst h
      rw [hsplit, mem_insert, mem_singleton] at hC
      tauto
    · simp only [Q, h, dite_false, Finpartition.indiscrete_parts, mem_singleton] at hC
      subst hC
      exact Or.inr (Or.inr ⟨hA, Ne.symm h⟩)
  · rintro (rfl | rfl | ⟨hC, hCB⟩)
    iterate 2
      refine ⟨B, hB, ?_⟩
      simp only [Q, dite_true, Finpartition.copy_parts, hsplit, mem_insert, mem_singleton]
      tauto
    · refine ⟨C, hC, ?_⟩
      simp only [Q, Ne.symm hCB, dite_false, Finpartition.indiscrete_parts, mem_singleton]

/-- An `r`-partition with a block whose `j₀`-th slice has at least two elements is not minimal. -/
theorem RPartition.not_isMin_of_two_le_card_pairSlice (π : RPartition r α)
    {B : Finset (Fin r × α)} (hB : B ∈ π.1.parts) (j₀ : Fin r) (hs : 2 ≤ #(pairSlice B j₀)) :
    ¬IsMin π := by
  intro hmin
  choose f hf using fun j => (RPartition.pairSlice_nonempty_disjoint_biUnion π j).1 B hB
  let D : Finset (Fin r × α) := univ.image fun j => (j, f j)
  have hmemD : ∀ j x, (j, x) ∈ D ↔ x = f j := by
    intro j x
    simp [D, eq_comm]
  have hDB : D ⊆ B := by
    intro p hp
    simp only [D, mem_image, mem_univ, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    exact mem_pairSlice.1 (hf j)
  have hsD : ∀ j, pairSlice D j = {f j} := by
    intro j
    ext x
    rw [mem_pairSlice, hmemD, mem_singleton]
  have hsE : ∀ j, pairSlice (B \ D) j = (pairSlice B j).erase (f j) := by
    intro j
    ext x
    rw [mem_pairSlice, mem_sdiff, hmemD, mem_erase, mem_pairSlice]
    tauto
  have hcE : ∀ j, #(pairSlice (B \ D) j) = #(pairSlice B j) - 1 := fun j => by
    rw [hsE, card_erase_of_mem (hf j)]
  have hDne : D ≠ ⊥ := by
    rw [bot_eq_empty, ← nonempty_iff_ne_empty]
    exact ⟨(j₀, f j₀), (hmemD _ _).2 rfl⟩
  have hEne : B \ D ≠ ⊥ := by
    rw [bot_eq_empty, ← nonempty_iff_ne_empty]
    have : 0 < #(pairSlice (B \ D) j₀) := by
      rw [hcE]
      omega
    obtain ⟨x, hx⟩ := card_pos.1 this
    exact ⟨_, mem_pairSlice.1 hx⟩
  obtain ⟨Q, hQ, hmemQ⟩ := Finpartition.exists_le_parts_split π.1 hB hDB hDne hEne
  have hbal : IsBalanced Q := by
    intro C hC j j'
    rcases (hmemQ C).1 hC with rfl | rfl | ⟨hC, -⟩
    · rw [hsD, hsD, card_singleton, card_singleton]
    · rw [hcE, hcE, π.2 B hB j j']
    · exact π.2 C hC j j'
  obtain ⟨C, hC, hBC⟩ := hmin (show (⟨Q, hbal⟩ : RPartition r α) ≤ π from hQ) hB
  rcases (hmemQ C).1 hC with rfl | rfl | ⟨hC, hCB⟩
  · have := card_le_card (pairSlice_mono hBC j₀)
    rw [hsD, card_singleton] at this
    omega
  · have h0 := hBC (hDB ((hmemD j₀ (f j₀)).2 rfl))
    exact (mem_sdiff.1 h0).2 ((hmemD _ _).2 rfl)
  · obtain ⟨p, hp⟩ := π.1.nonempty_of_mem_parts hB
    exact hCB (π.1.eq_of_mem_parts hC hB (hBC hp) hp)

/-- An `r`-partition whose blocks all have one-element first slices is minimal. -/
theorem RPartition.isMin_of_card_pairSlice_eq_one (hr : 0 < r) (π : RPartition r α)
    (h : ∀ B ∈ π.1.parts, #(pairSlice B ⟨0, hr⟩) = 1) : IsMin π := by
  intro σ hσ
  change π.1 ≤ σ.1
  intro B hB
  obtain ⟨⟨i, x⟩, hx⟩ := π.1.nonempty_of_mem_parts hB
  obtain ⟨C, hC, hxC⟩ := σ.1.exists_mem (mem_univ (i, x))
  have hCB : C ⊆ B := by
    obtain ⟨D, hD, hCD⟩ := hσ hC
    rwa [π.1.eq_of_mem_parts hD hB (hCD hxC) hx] at hCD
  refine ⟨C, hC, ?_⟩
  rintro ⟨j, y⟩ hy
  obtain ⟨z, hz⟩ := (RPartition.pairSlice_nonempty_disjoint_biUnion σ j).1 C hC
  obtain ⟨w, hw⟩ := card_eq_one.1 ((π.2 B hB j ⟨0, hr⟩).trans (h B hB))
  have hyw : y ∈ pairSlice B j := mem_pairSlice.2 hy
  have hzw : z ∈ pairSlice B j := pairSlice_mono hCB j hz
  rw [hw, mem_singleton] at hyw hzw
  rw [hyw, ← hzw]
  exact mem_pairSlice.1 hz

/-- Minimal `r`-partitions (Example 5.5.2(d), p. 46): `π` is minimal if and only if the first
slice of every block of `π` has exactly one element. -/
@[enumerative_combinatorics "lem_5_5_p46_minimal_iff"]
theorem RPartition.isMin_iff (hr : 0 < r) (π : RPartition r α) :
    IsMin π ↔ ∀ B ∈ π.1.parts, #(pairSlice B ⟨0, hr⟩) = 1 := by
  refine ⟨fun hmin B hB => ?_, isMin_of_card_pairSlice_eq_one hr π⟩
  have hpos := card_pos.2 ((RPartition.pairSlice_nonempty_disjoint_biUnion π ⟨0, hr⟩).1 B hB)
  by_contra hne
  exact not_isMin_of_two_le_card_pairSlice π hB ⟨0, hr⟩ (by omega) hmin

/-- Minimal `r`-partitions of `α` have `#α` blocks (Example 5.5.2(d), p. 46). -/
@[enumerative_combinatorics "lem_5_5_p46_minimal_card"]
theorem RPartition.card_parts_of_isMin (hr : 0 < r) {ρ : RPartition r α} (hρ : IsMin ρ) :
    #ρ.1.parts = Fintype.card α := by
  have h1 := (RPartition.isMin_iff hr ρ).1 hρ
  obtain ⟨-, hd, hu⟩ := RPartition.pairSlice_nonempty_disjoint_biUnion ρ ⟨0, hr⟩
  have hd' : (ρ.1.parts : Set (Finset (Fin r × α))).PairwiseDisjoint
      (pairSlice · ⟨0, hr⟩) := fun B hB B' hB' hne => hd B hB B' hB' hne
  rw [← card_univ, ← hu, card_biUnion hd', sum_congr rfl h1, card_eq_sum_ones]

end EnumerativeCombinatorics
