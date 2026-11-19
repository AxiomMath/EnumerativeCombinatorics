/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Cycle types of permutations preserving a partition of their domain

The cycle type `ρ(w) = w.partition` (fixed points included) of a permutation is unchanged by
relabelling the underlying set, and the cycle type of a permutation that preserves each fibre of
a map `g : α → ι` is the union of the cycle types of its restrictions to the fibres. These are the
facts behind the steps `Ψ(uv) = Ψ(u) Ψ(v)` of Proposition 7.18.2 and `𝔖_α ≅ ∏ᵢ 𝔖_{αᵢ}` of
Corollary 7.18.3 in Stanley, *Enumerative Combinatorics* Vol. 2, p. 353.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Equiv Finset

/-- The parts of `ρ(σ)` are the cycle type of `σ` together with one `1` for each fixed point. -/
theorem parts_partition_eq_cycleType_add {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) :
    σ.partition.parts =
      σ.cycleType + Multiset.replicate (Fintype.card α - σ.cycleType.sum) 1 := by
  rw [Perm.parts_partition, Perm.sum_cycleType]

/-- Relabelling the underlying set along `e` does not change the cycle type `ρ`. -/
theorem parts_partition_of_semiconj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) {σ : Perm α} {τ : Perm β} (h : ∀ x, e (σ x) = τ (e x)) :
    σ.partition.parts = τ.partition.parts := by
  let f : α ≃ {b : β // True} := e.trans (Equiv.subtypeUnivEquiv fun _ => trivial).symm
  have hτ : σ.extendDomain f = τ := by
    ext b
    rw [Perm.extendDomain_apply_subtype _ _ trivial]
    have := h (e.symm b)
    simp only [Equiv.apply_symm_apply] at this
    simp [f, this]
  have hct : σ.cycleType = τ.cycleType := by rw [← hτ, Perm.cycleType_extendDomain]
  rw [parts_partition_eq_cycleType_add, parts_partition_eq_cycleType_add, hct,
    Fintype.card_congr e]

/-- Conjugation does not change the cycle type `ρ`. -/
theorem parts_partition_conj {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Perm α) :
    (τ * σ * τ⁻¹).partition.parts = σ.partition.parts := by
  rw [parts_partition_eq_cycleType_add, parts_partition_eq_cycleType_add, Perm.cycleType_conj]

/-- The cycle type of a permutation preserving the fibres of `g` is the sum of the cycle types of
its restrictions to the fibres. -/
theorem cycleType_eq_sum_fibers {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (g : α → ι) (σ : Perm α) (hσ : ∀ x, g (σ x) = g x) :
    σ.cycleType =
      ∑ i, (σ.subtypePerm (p := fun x => g x = i) fun x => by rw [hσ]).cycleType := by
  have ofSub : ∀ (p : α → Prop) [DecidablePred p] (hp : ∀ x, p (σ x) ↔ p x) (x : α),
      Perm.ofSubtype (σ.subtypePerm hp) x = if p x then σ x else x := by
    intro p _ hp x
    split_ifs with h
    · rw [Perm.ofSubtype_apply_of_mem _ h]
      rfl
    · exact Perm.ofSubtype_apply_of_not_mem _ h
  have key : ∀ s : Finset ι, (Perm.ofSubtype (σ.subtypePerm (p := fun x => g x ∈ s)
      fun x => by rw [hσ])).cycleType =
      ∑ i ∈ s, (σ.subtypePerm (p := fun x => g x = i) fun x => by rw [hσ]).cycleType := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Perm.cycleType_ofSubtype, sum_empty]
      have : IsEmpty {x // g x ∈ (∅ : Finset ι)} := ⟨fun x => by simpa using x.2⟩
      rw [Subsingleton.elim (σ.subtypePerm _) 1, Perm.cycleType_one]
    | insert a s ha ih =>
      rw [sum_insert ha, ← ih, ← Perm.cycleType_ofSubtype (p := fun x => g x = a)
        (g := σ.subtypePerm (p := fun x => g x = a) fun x => by rw [hσ])]
      rw [← Perm.Disjoint.cycleType_mul]
      · congr 1
        ext x
        rw [Perm.coe_mul, Function.comp_apply, ofSub, ofSub, ofSub]
        by_cases hxa : g x = a
        · simp [hxa, ha]
        · by_cases hxs : g x ∈ s
          · simp [hxa, hxs, hσ]
          · simp [hxa, hxs]
      · intro x
        rw [ofSub, ofSub]
        by_cases hxa : g x = a
        · right
          simp [hxa, ha]
        · left
          simp [hxa]
  rw [← key univ]
  congr 1
  ext x
  rw [ofSub]
  simp

/-- The cycle type `ρ` of a permutation preserving the fibres of `g` is the union of the cycle
types of its restrictions to the fibres. -/
theorem parts_partition_eq_sum_fibers {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (g : α → ι) (σ : Perm α) (hσ : ∀ x, g (σ x) = g x) :
    σ.partition.parts =
      ∑ i, (σ.subtypePerm (p := fun x => g x = i) fun x => by rw [hσ]).partition.parts := by
  simp_rw [parts_partition_eq_cycleType_add, sum_add_distrib, ← cycleType_eq_sum_fibers g σ hσ]
  congr 1
  have hle : ∀ i, (σ.subtypePerm (p := fun x => g x = i) fun x => by rw [hσ]).cycleType.sum ≤
      Fintype.card {x // g x = i} := fun i => by
    rw [Perm.sum_cycleType]
    exact card_le_univ _
  have hrep : ∀ (s : Finset ι) (k : ι → ℕ), ∑ i ∈ s, Multiset.replicate (k i) (1 : ℕ) =
      Multiset.replicate (∑ i ∈ s, k i) 1 := by
    intro s k
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ih, Multiset.replicate_add]
  rw [hrep, sum_tsub_distrib _ fun i _ => hle i, cycleType_eq_sum_fibers g σ hσ,
    Multiset.sum_sum]
  congr 2
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv g)]

/-- The cycle type `ρ` of `u ⊕ v` is the union of the cycle types of `u` and `v`. -/
theorem parts_partition_sumCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (u : Perm α) (v : Perm β) :
    (Perm.sumCongr u v).partition.parts = u.partition.parts + v.partition.parts := by
  rw [parts_partition_eq_sum_fibers Sum.isLeft _ (by rintro (a | b) <;> rfl), Fintype.sum_bool]
  congr 1
  · symm
    refine parts_partition_of_semiconj
      (Equiv.ofBijective (fun a : α => (⟨Sum.inl a, rfl⟩ : {x : α ⊕ β // x.isLeft = true}))
        ⟨fun a b h => Sum.inl_injective (congrArg Subtype.val h), ?_⟩) fun a => rfl
    rintro ⟨a | b, h⟩
    · exact ⟨a, rfl⟩
    · simp at h
  · symm
    refine parts_partition_of_semiconj
      (Equiv.ofBijective (fun b : β => (⟨Sum.inr b, rfl⟩ : {x : α ⊕ β // x.isLeft = false}))
        ⟨fun a b h => Sum.inr_injective (congrArg Subtype.val h), ?_⟩) fun a => rfl
    rintro ⟨a | b, h⟩
    · simp at h
    · exact ⟨b, rfl⟩

/-- The permutations preserving the fibres of `g` are the families of permutations of the
fibres. -/
def fiberPermEquiv {α ι : Type*} (g : α → ι) :
    {σ : Perm α // ∀ x, g (σ x) = g x} ≃ ((i : ι) → Perm {a // g a = i}) where
  toFun σ i := σ.1.subtypePerm fun x => by rw [σ.2]
  invFun f := ⟨Equiv.ofFiberEquiv f, Equiv.ofFiberEquiv_map f⟩
  left_inv σ := by
    ext x
    simp only [Equiv.ofFiberEquiv_apply]
    rfl
  right_inv f := by
    funext i
    ext ⟨a, rfl⟩
    rfl

/-- The `i`-th block of a composition `α`, as the fibre of `Composition.index` over `i`. -/
noncomputable def compositionBlockEquiv {n : ℕ} (α : Composition n) (i : Fin α.length) :
    Fin (α.blocksFun i) ≃ {j : Fin n // α.index j = i} :=
  Equiv.ofBijective (fun j => ⟨α.embedding i j, α.index_embedding i j⟩)
    ⟨fun a b h => (α.embedding i).injective (congrArg Subtype.val h), fun ⟨j, hj⟩ => by
      obtain ⟨k, hk⟩ := (α.mem_range_embedding_iff' (i := i) (j := j)).2 hj.symm
      exact ⟨k, Subtype.ext hk⟩⟩

end EnumerativeCombinatorics
