/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# The partition of a finite set into the cycles of a permutation

`permCyclePartition w`, the partition of `α` into the cycles of `w` (fixed points included), its
blocks, and the functions invariant under `w` as the functions on its cycles.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

noncomputable section

attribute [local instance] arrowAction

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### The partition of `S` into the cycles of a permutation -/

section CyclePartition

open Equiv Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The partition of `α` into the cycles of `w` (fixed points included). -/
def permCyclePartition (w : Perm α) : Finpartition (univ : Finset α) :=
  letI : DecidableRel (SameCycle.setoid w) := inferInstanceAs (DecidableRel w.SameCycle)
  Finpartition.ofSetoid (SameCycle.setoid w)

/-- `y` lies in the block of `permCyclePartition w` containing `x` if and only if `x` and `y`
lie in the same cycle of `w`. -/
theorem mem_part_permCyclePartition_iff (w : Perm α) (x y : α) :
    y ∈ (permCyclePartition w).part x ↔ w.SameCycle x y := by
  let : DecidableRel (SameCycle.setoid w) := inferInstanceAs (DecidableRel w.SameCycle)
  exact Finpartition.mem_part_ofSetoid_iff_rel (s := SameCycle.setoid w)

/-- The block of `permCyclePartition w` containing `x` is the set of `y` in the same cycle of `w`
as `x`. -/
theorem part_permCyclePartition (w : Perm α) (x : α) :
    (permCyclePartition w).part x = ({y | w.SameCycle x y} : Finset α) := by
  ext y
  simp [mem_part_permCyclePartition_iff]

/-- For `x` moved by `w`, the support of the cycle of `w` through `x` is the block of
`permCyclePartition w` containing `x`. -/
theorem support_cycleOf_eq_part_permCyclePartition {w : Perm α} {x : α} (hx : x ∈ w.support) :
    (w.cycleOf x).support = (permCyclePartition w).part x := by
  rw [part_permCyclePartition]
  ext y
  rw [mem_support_cycleOf_iff, mem_filter]
  simp [hx]

/-- For a fixed point `x` of `w`, the block of `permCyclePartition w` containing `x` is `{x}`. -/
theorem singleton_eq_part_permCyclePartition {w : Perm α} {x : α} (hx : x ∉ w.support) :
    ({x} : Finset α) = (permCyclePartition w).part x := by
  rw [part_permCyclePartition]
  ext y
  simp only [mem_singleton, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h ▸ SameCycle.refl w x, fun h => (h.eq_of_left (notMem_support.1 hx)).symm⟩

/-- The blocks of `permCyclePartition w` are the supports of the cycles of `w` together with
the singletons of its fixed points. -/
theorem mem_parts_permCyclePartition_iff (w : Perm α) (B : Finset α) :
    B ∈ (permCyclePartition w).parts ↔
      B ∈ w.cycleFactorsFinset.image support ∨
        B ∈ w.supportᶜ.image fun x => ({x} : Finset α) := by
  refine ⟨fun hB => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (permCyclePartition w).nonempty_of_mem_parts hB
    rw [← ((permCyclePartition w).part_eq_iff_mem hB).2 hx]
    by_cases hxs : x ∈ w.support
    · exact Or.inl (mem_image.2 ⟨_, cycleOf_mem_cycleFactorsFinset_iff.2 hxs,
        support_cycleOf_eq_part_permCyclePartition hxs⟩)
    · exact Or.inr (mem_image.2 ⟨x, mem_compl.2 hxs, singleton_eq_part_permCyclePartition hxs⟩)
  · rintro (hA | hC)
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 hA
      obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
      have hcx := cycle_is_cycleOf hx hc
      rw [hcx, support_cycleOf_eq_part_permCyclePartition
        (cycleOf_mem_cycleFactorsFinset_iff.1 (hcx ▸ hc))]
      exact (permCyclePartition w).part_mem.2 (mem_univ x)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
      rw [singleton_eq_part_permCyclePartition (mem_compl.1 hx)]
      exact (permCyclePartition w).part_mem.2 (mem_univ x)

/-- The cycle lengths of `w` (fixed points included) are the sizes of the blocks of the partition
of `α` into the cycles of `w`. -/
theorem parts_partition_eq_map_card_permCyclePartition (w : Perm α) :
    w.partition.parts = (permCyclePartition w).parts.val.map card := by
  set A := w.cycleFactorsFinset.image support
  set C := w.supportᶜ.image fun x => ({x} : Finset α)
  have hdisj : Disjoint A C := by
    rw [disjoint_left]
    intro B hA hC
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hA
    obtain ⟨x, -, hx⟩ := mem_image.1 hC
    have h2 := (mem_cycleFactorsFinset_iff.1 hc).1.two_le_card_support
    rw [← hx, card_singleton] at h2
    omega
  have hparts : (permCyclePartition w).parts = A.disjUnion C hdisj := by
    ext B
    rw [mem_disjUnion]
    exact mem_parts_permCyclePartition_iff w B
  have hAinj : Set.InjOn support (w.cycleFactorsFinset : Set (Perm α)) := by
    intro c hc d hd hcd
    obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
    rw [cycle_is_cycleOf hx hc, cycle_is_cycleOf (hcd ▸ hx : x ∈ d.support) hd]
  rw [hparts, disjUnion_val, Multiset.map_add, image_val_of_injOn hAinj,
    image_val_of_injOn singleton_injective.injOn, Multiset.map_map, Multiset.map_map,
    parts_partition, cycleType_def]
  congr 1
  rw [show (card ∘ fun x : α => ({x} : Finset α)) = fun _ => 1 from
    funext card_singleton, Multiset.map_const', card_val, card_compl]

/-- The points `w x` and `x` lie in the same block of `permCyclePartition w`. -/
theorem part_permCyclePartition_apply (w : Perm α) (x : α) :
    (permCyclePartition w).part (w x) = (permCyclePartition w).part x := by
  ext y
  rw [mem_part_permCyclePartition_iff, mem_part_permCyclePartition_iff, sameCycle_apply_left]

/-- The block of `permCyclePartition w` containing `x` is a block of `permCyclePartition w`. -/
theorem mem_part_permCyclePartition_self (w : Perm α) (x : α) :
    (permCyclePartition w).part x ∈ (permCyclePartition w).parts :=
  (permCyclePartition w).part_mem.2 (mem_univ x)

omit [Fintype α] [DecidableEq α] in
/-- A function invariant under `w` is constant on the cycles of `w`. -/
theorem apply_eq_of_sameCycle [Finite α] {β : Type*} {w : Perm α} {f : α → β}
    (hf : ∀ s, f (w s) = f s) {x y : α} (h : w.SameCycle x y) : f x = f y := by
  obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
  clear h
  induction i with
  | zero => rfl
  | succ i ih => rw [ih, pow_succ', Perm.mul_apply, hf]

/-- The content of the coloring that is constant with value `g(B)` on each cycle `B` of `w`. -/
theorem funContent_comp_part_permCyclePartition (w : Perm α)
    (g : (permCyclePartition w).parts → ℕ) :
    funContent (fun x => g ⟨_, mem_part_permCyclePartition_self w x⟩) =
      ∑ B : (permCyclePartition w).parts, Finsupp.single (g B) (card B.1) := by
  have key := sum_biUnion (f := fun x => Finsupp.single
    (g ⟨_, mem_part_permCyclePartition_self w x⟩) 1) (permCyclePartition w).disjoint
  rw [(permCyclePartition w).biUnion_parts] at key
  rw [funContent, key, ← Finset.sum_coe_sort (permCyclePartition w).parts]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by
    rw [show (⟨_, mem_part_permCyclePartition_self w x⟩ : (permCyclePartition w).parts) = B
      from Subtype.ext ((permCyclePartition w).part_eq_of_mem B.2 hx)]]
  rw [sum_const, Finsupp.smul_single, smul_eq_mul, mul_one, id]

/-- The functions invariant under `w` are the functions constant on the cycles of `w`: they
correspond to the functions on the set of cycles. -/
theorem bijective_comp_part_permCyclePartition (w : Perm α) (β : Type*) :
    Function.Bijective (fun g : (permCyclePartition w).parts → β =>
      (⟨fun x => g ⟨_, mem_part_permCyclePartition_self w x⟩,
        fun s => congrArg g (Subtype.ext (part_permCyclePartition_apply w s))⟩ :
          {f : α → β // ∀ s, f (w s) = f s})) := by
  refine ⟨fun g g' h => funext fun B => ?_, fun f => ?_⟩
  · obtain ⟨x, hx⟩ := (permCyclePartition w).nonempty_of_mem_parts B.2
    have h' := congrFun (congrArg Subtype.val h) x
    simp only at h'
    rwa [show (⟨_, mem_part_permCyclePartition_self w x⟩ : (permCyclePartition w).parts) = B
      from Subtype.ext ((permCyclePartition w).part_eq_of_mem B.2 hx)] at h'
  · refine ⟨fun B => f.1 ((permCyclePartition w).nonempty_of_mem_parts B.2).choose,
      Subtype.ext (funext fun x => ?_)⟩
    have hmem := ((permCyclePartition w).nonempty_of_mem_parts
      (mem_part_permCyclePartition_self w x)).choose_spec
    rw [mem_part_permCyclePartition_iff] at hmem
    exact (apply_eq_of_sameCycle f.2 hmem).symm

/-- The functions invariant under `w`, as an equivalence with the functions on its cycles. -/
noncomputable def fixedFunEquivPartsFun (w : Perm α) (β : Type*) :
    ((permCyclePartition w).parts → β) ≃ {f : α → β // ∀ s, f (w s) = f s} :=
  Equiv.ofBijective _ (bijective_comp_part_permCyclePartition w β)

end CyclePartition

end

end EnumerativeCombinatorics
