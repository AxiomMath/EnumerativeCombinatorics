/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse
public import EnumerativeCombinatorics.Polyhedral.MagicSquare
public import EnumerativeCombinatorics.ExponentialFormula.MultiplicativeFunction
public import EnumerativeCombinatorics.Poset.RankExamples

/-!
# Exponential structures (Definition 5.5.1)

## Section 5.5: definitions

The objects of Section 5.5 of Stanley, *Enumerative Combinatorics* Vol. 2 (pp. 44-54):
exponential structures (Definition 5.5.1) with their denominator sequence `M(n)`, the type of an
element and its number of parts `|π|`, the generating function `∑ a(n) xⁿ / (n! M(n))`; the
`r`-partitions of Example 5.5.2(d), encoded as partitions of `Fin r × α` with balanced blocks; and
the matrices with equal line sums of pp. 51-53 with their components, irreducible components and
the counts `h_r(a)`, `f_r(n)`, `H*(n, r)` are in `EnumerativeCombinatorics.Definitions`. This
file adds the single-block count `N_k(P)` and the finiteness of the posets of balanced partitions;
the block type of a set partition is `Finpartition.blockType`, in
`EnumerativeCombinatorics.Counting.SetPartitionBlockType`.

## Exponential structures: the vocabulary of Definition 5.5.1

The lemmas accompanying Definition 5.5.1 (p. 45): partition lattices of equinumerous sets are
isomorphic, lower intervals of `Π_n` are products of partition lattices, maximal chains of two
adjacent intervals concatenate, the upper interval of a minimal element is `Π_n`, the type of an
element is realized, products of partition lattices are graded, and `[π, 1̂] ≅ Π_{|π|}`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

open Classical in
/-- The single-block count `N_k(P)`: the number of elements of rank `k - 1` lying above exactly
`C(k, 2)` elements of rank `1` (p. 45). -/
@[enumerative_combinatorics "def_5_5_p45_single_block_count"]
noncomputable def singleBlockCount (P : Type*) [PartialOrder P] [Fintype P] (k : ℕ) : ℕ :=
  #{x : P | posetRank x = k - 1 ∧ #{y : P | y ≤ x ∧ posetRank y = 1} = k.choose 2}

/-! ### `r`-partitions (Example 5.5.2(d)) -/

section RPartitions

variable {r : ℕ} {α : Type*} [DecidableEq α]

/-- The balanced partitions of a finite set `X ⊆ Fin r × α` form a finite type. -/
noncomputable instance instFintypeBalancedPartition (X : Finset (Fin r × α)) :
    Fintype (BalancedPartition r X) := by
  unfold BalancedPartition; classical exact inferInstance

end RPartitions

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

universe u

/-! ### Relabelling partitions -/

namespace Finpartition

variable {α β : Type*} [DecidableEq α] {X : Finset α} {Y : Finset β}

/-- The image `f(C ∩ X)` of a finset `C` under a bijection `f : X ≃ Y`. -/
def relabelFinset (f : X ≃ Y) (C : Finset α) : Finset β :=
  (C.subtype (· ∈ X)).map (f.toEmbedding.trans (Function.Embedding.subtype _))

/-- A point `y` lies in `relabelFinset f C` iff `y ∈ Y` and `f⁻¹(y) ∈ C`. -/
theorem mem_relabelFinset {f : X ≃ Y} {C : Finset α} {y : β} :
    y ∈ relabelFinset f C ↔ ∃ hy : y ∈ Y, (f.symm ⟨y, hy⟩ : α) ∈ C := by
  simp only [relabelFinset, Finset.mem_map, Finset.mem_subtype, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(f x).2, by simpa using hx⟩
  · rintro ⟨hy, h⟩
    exact ⟨f.symm ⟨y, hy⟩, h, by simp⟩

/-- The relabelled finset `relabelFinset f C` is contained in `Y`. -/
theorem relabelFinset_subset (f : X ≃ Y) (C : Finset α) : relabelFinset f C ⊆ Y := fun _ hy =>
  (mem_relabelFinset.1 hy).1

/-- Relabelling along `f` is monotone with respect to inclusion. -/
theorem relabelFinset_mono (f : X ≃ Y) {C D : Finset α} (h : C ⊆ D) :
    relabelFinset f C ⊆ relabelFinset f D :=
  Finset.map_subset_map.2 fun _ hx => by
    simp only [Finset.mem_subtype] at hx ⊢
    exact h hx

variable [DecidableEq β]

/-- Relabelling a subset `C ⊆ X` along `f` and then along `f.symm` gives back `C`. -/
theorem relabelFinset_symm_relabelFinset (f : X ≃ Y) {C : Finset α} (hC : C ⊆ X) :
    relabelFinset f.symm (relabelFinset f C) = C := by
  ext x
  simp only [mem_relabelFinset, Equiv.symm_symm, Subtype.coe_eta, Equiv.symm_apply_apply]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hC h, (f _).2, h⟩⟩

/-- The partition `{f(C) : C ∈ P}` of `Y` obtained by relabelling a partition `P` of `X` along a
bijection `f : X ≃ Y`. -/
def relabel (f : X ≃ Y) (P : Finpartition X) : Finpartition Y :=
  _root_.Finpartition.ofExistsUnique (P.parts.image (relabelFinset f))
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨C, -, rfl⟩
      exact relabelFinset_subset f C)
    (by
      intro y hy
      obtain ⟨C, ⟨hC, hxC⟩, hu⟩ := P.existsUnique_mem (f.symm ⟨y, hy⟩).2
      refine ⟨relabelFinset f C, ⟨Finset.mem_image_of_mem _ hC,
        mem_relabelFinset.2 ⟨hy, hxC⟩⟩, ?_⟩
      rintro _ ⟨hD', hyD⟩
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hD'
      obtain ⟨_, hxD⟩ := mem_relabelFinset.1 hyD
      rw [hu D ⟨hD, hxD⟩])
    (by
      simp only [Finset.mem_image, not_exists, not_and]
      intro C hC h
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
      have hxX : x ∈ X := P.le hC hx
      have : (f ⟨x, hxX⟩ : β) ∈ relabelFinset f C :=
        mem_relabelFinset.2 ⟨(f _).2, by simpa using hx⟩
      simp [h] at this)

/-- The blocks of `relabel f P` are the images `relabelFinset f C` of the blocks `C` of `P`. -/
theorem parts_relabel (f : X ≃ Y) (P : Finpartition X) :
    (relabel f P).parts = P.parts.image (relabelFinset f) := rfl

/-- Relabelling a partition along `f` and then along `f.symm` gives back the partition. -/
theorem relabel_symm_relabel (f : X ≃ Y) (P : Finpartition X) :
    relabel f.symm (relabel f P) = P := by
  ext C
  rw [parts_relabel, parts_relabel, Finset.image_image, Finset.mem_image]
  constructor
  · rintro ⟨D, hD, rfl⟩
    rwa [Function.comp_apply, relabelFinset_symm_relabelFinset f (P.le hD)]
  · intro hC
    exact ⟨C, hC, relabelFinset_symm_relabelFinset f (P.le hC)⟩

/-- Relabelling partitions along `f` is monotone with respect to refinement. -/
theorem relabel_mono (f : X ≃ Y) {P Q : Finpartition X} (h : P ≤ Q) :
    relabel f P ≤ relabel f Q := by
  intro C hC
  rw [parts_relabel, Finset.mem_image] at hC
  obtain ⟨C, hC, rfl⟩ := hC
  obtain ⟨D, hD, hCD⟩ := h hC
  exact ⟨relabelFinset f D, Finset.mem_image_of_mem _ hD, relabelFinset_mono f hCD⟩

/-- Relabelling partitions along a bijection `f : X ≃ Y`, as an order isomorphism
`Π(X) ≃o Π(Y)`. -/
def relabelOrderIso (f : X ≃ Y) : Finpartition X ≃o Finpartition Y where
  toFun := relabel f
  invFun := relabel f.symm
  left_inv := relabel_symm_relabel f
  right_inv P := by simpa using relabel_symm_relabel f.symm P
  map_rel_iff' {P Q} := by
    change relabel f P ≤ relabel f Q ↔ P ≤ Q
    refine ⟨fun h => ?_, relabel_mono f⟩
    simpa only [relabel_symm_relabel] using relabel_mono f.symm h

end Finpartition

/-- For `C ⊆ X`, relabelling `C` along a bijection `f : X ≃ Y` that agrees with `f'` is the
image `f'(C)`. -/
theorem Finpartition.relabelFinset_eq_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} (f : X ≃ Y) (f' : α → β) (hf : ∀ x : X, (f x : β) = f' x)
    {C : Finset α} (hC : C ⊆ X) : Finpartition.relabelFinset f C = C.image f' := by
  ext y
  rw [Finpartition.mem_relabelFinset, mem_image]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨_, h, by rw [← hf, Equiv.apply_symm_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    have hy : f' x ∈ Y := hf ⟨x, hC hx⟩ ▸ (f _).2
    have : f.symm ⟨f' x, hy⟩ = ⟨x, hC hx⟩ :=
      f.symm_apply_eq.2 (Subtype.ext (hf ⟨x, hC hx⟩).symm)
    exact ⟨hy, by rw [this]; exact hx⟩

/-- `relabelUniv e` (a partition of a whole finite type, relabelled along `e : T ≃ T'`) is
`relabel f` for any bijection `f` of the `univ`s that agrees with `e`. -/
theorem Finpartition.relabelUniv_eq_relabel {T T' : Type*} [Fintype T] [Fintype T']
    [DecidableEq T] [DecidableEq T'] (e : T ≃ T') (f : (univ : Finset T) ≃ (univ : Finset T'))
    (hf : ∀ x, (f x : T') = e x) (P : Finpartition (univ : Finset T)) :
    Finpartition.relabelUniv e P = Finpartition.relabel f P := by
  ext1
  rw [Finpartition.parts_relabelUniv, Finpartition.parts_relabel, map_eq_image]
  refine image_congr fun C _ => ?_
  rw [Finpartition.relabelFinset_eq_image f e hf (subset_univ C)]
  simp [finsetCongrOrderIso, Equiv.finsetCongr_apply, map_eq_image]

/-- The image `finpartitionMap e P` of a partition along an embedding `e` is `relabel f P` for
any bijection `f : S ≃ S.map e` that agrees with `e`. -/
theorem finpartitionMap_eq_relabel {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    {S : Finset α} (f : S ≃ S.map e) (hf : ∀ x, (f x : β) = e x) (P : Finpartition S) :
    finpartitionMap e P = Finpartition.relabel f P := by
  ext1
  rw [parts_finpartitionMap, Finpartition.parts_relabel, map_eq_image]
  refine image_congr fun C hC => ?_
  rw [Finpartition.relabelFinset_eq_image f e hf (P.le hC)]
  simp [map_eq_image]

/-- Relabelling partitions along a bijection (p. 45): a bijection `f : X → Y` of finite sets gives
an isomorphism `Π(X) ≅ Π(Y)`. -/
@[enumerative_combinatorics "lem_5_5_p45_partition_relabel"]
theorem Finpartition.nonempty_orderIso_of_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} (f : X ≃ Y) : Nonempty (Finpartition X ≃o Finpartition Y) :=
  ⟨Finpartition.relabelOrderIso f⟩

/-! ### Products of posets -/

/-- Order isomorphisms of the factors give an order isomorphism of the products. -/
def OrderIso.piCongrRight' {ι : Type*} {β γ : ι → Type*} [∀ i, LE (β i)] [∀ i, LE (γ i)]
    (e : ∀ i, β i ≃o γ i) : ((i : ι) → β i) ≃o ((i : ι) → γ i) where
  toEquiv := Equiv.piCongrRight fun i => (e i).toEquiv
  map_rel_iff' {f g} := by
    simp only [Equiv.piCongrRight_apply, Pi.le_def]
    exact forall_congr' fun i => (e i).le_iff_le

/-- Reindexing a product along a bijection of the index types is an order isomorphism. -/
def OrderIso.piCongrLeft' {ι ι' : Type*} (β : ι' → Type*) [∀ i, LE (β i)] (e : ι ≃ ι') :
    ((i : ι) → β (e i)) ≃o ((i : ι') → β i) where
  toEquiv := Equiv.piCongrLeft β e
  map_rel_iff' {f g} := by
    simp only [Pi.le_def]
    constructor
    · intro h i
      simpa only [Equiv.piCongrLeft_apply_apply] using h (e i)
    · intro h i'
      obtain ⟨i, rfl⟩ := e.surjective i'
      simpa only [Equiv.piCongrLeft_apply_apply] using h i

/-- In `Π(S)` the blocks of `0̂` inside a finset `B` are as many as the elements of `B`. -/
theorem Finpartition.card_filter_parts_bot_subset {α : Type*} [DecidableEq α] (S B : Finset α)
    (hB : B ⊆ S) : #{C ∈ (⊥ : Finpartition S).parts | C ⊆ B} = #B := by
  rw [Finpartition.parts_bot, Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp only [Finset.mem_filter, Function.comp_apply, Function.Embedding.coeFn_mk,
    Finset.singleton_subset_iff]
  exact ⟨fun h => h.2, fun h => ⟨hB h, h⟩⟩

/-- Lower intervals of the partition lattice (p. 45): if `σ ∈ Π_n` has the distinct blocks
`B₁, …, B_k`, then `[0̂, σ] ≅ Π_{#B₁} × ⋯ × Π_{#B_k}`. -/
@[enumerative_combinatorics "lem_5_5_p45_partition_interval"]
theorem SetPartitionLattice.nonempty_orderIso_Icc_bot {n : ℕ} (σ : SetPartitionLattice n) {k : ℕ}
    (B : Fin k ≃ σ.parts) :
    Nonempty (Set.Icc (⊥ : SetPartitionLattice n) σ ≃o
      ((i : Fin k) → SetPartitionLattice #(B i).1)) := by
  obtain ⟨e₁, -⟩ := exists_orderIso_Icc_inducedBlockPartition (⊥ : SetPartitionLattice n) σ bot_le
  have hcard (b : σ.parts) :
      Fintype.card (univ : Finset {C // C ∈ {C ∈ (⊥ : SetPartitionLattice n).parts |
        C ⊆ (b : Finset (Fin n))}}) = Fintype.card (univ : Finset (Fin #b.1)) := by
    simp only [Fintype.card_coe, card_univ, Fintype.card_fin]
    exact Finpartition.card_filter_parts_bot_subset _ _ (subset_univ _)
  let e₂ := OrderIso.piCongrRight' fun b : σ.parts =>
    Finpartition.relabelOrderIso (Fintype.equivOfCardEq (hcard b))
  exact ⟨e₁.trans (e₂.trans (OrderIso.piCongrLeft'
    (fun b : σ.parts => SetPartitionLattice #b.1) B).symm)⟩

/-! ### Graded posets -/

/-- Being graded of rank `n` is invariant under order isomorphism. -/
theorem IsGradedOfRank.map_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β] {n : ℕ}
    (h : IsGradedOfRank α n) (e : α ≃o β) : IsGradedOfRank β n := fun C hC => by
  rw [← e.symm.injective.encard_image C]
  exact h _ (hC.image e.symm)

/-- A one-element poset is graded of rank `0`. -/
theorem isGradedOfRank_zero_of_subsingleton {α : Type*} [PartialOrder α] [Finite α] [Nonempty α]
    [Subsingleton α] : IsGradedOfRank α 0 :=
  (isGradedOfRank_of_rankFn (fun _ : α => 0) (fun _ _ => rfl)
    (fun s t hst => absurd (Subsingleton.elim s t) hst.ne) fun _ _ => rfl).1

/-- `Π_{b₁} × ⋯ × Π_{b_m}` is graded of rank `∑ⱼ (bⱼ - 1)` (with `Π_0` the one-element poset). -/
theorem isGradedOfRank_pi_finpartition : ∀ {m : ℕ} (b : Fin m → ℕ),
    IsGradedOfRank ((j : Fin m) → SetPartitionLattice (b j)) (∑ j, (b j - 1))
  | 0, b => by
    simpa using isGradedOfRank_zero_of_subsingleton (α := (j : Fin 0) → SetPartitionLattice (b j))
  | m + 1, b => by
    rw [Fin.sum_univ_castSucc, add_comm (∑ i : Fin m, _)]
    exact (isGradedOfRank_prod (isGradedOfRank_finpartition (b (Fin.last m)))
      (isGradedOfRank_pi_finpartition fun j : Fin m => b j.castSucc)).map_orderIso
      (Fin.snocOrderIso fun j => SetPartitionLattice (b j))

/-! ### Maximal chains -/

/-- An element comparable with every element of a maximal chain lies in it. -/
theorem IsMaxChain.mem_of_forall_le_or_le {α : Type*} [Preorder α] {C : Set α}
    (hC : IsMaxChain (· ≤ ·) C) {a : α} (ha : ∀ b ∈ C, a ≤ b ∨ b ≤ a) : a ∈ C := by
  rw [hC.2 (hC.1.insert fun b hb _ => ha b hb) (Set.subset_insert _ _)]
  exact Set.mem_insert _ _

/-- Concatenating maximal chains of two intervals (p. 45): if `s ≤ t ≤ u` with `s` minimal and
`u` greatest, a maximal chain of `[s, t]` together with a maximal chain of `[t, u]` is a maximal
chain of the whole poset. -/
@[enumerative_combinatorics "lem_5_5_p45_chain_concat"]
theorem isMaxChain_union_image_val_Icc {P : Type*} [PartialOrder P] {s t u : P} (hs : IsMin s)
    (hu : ∀ x, x ≤ u) (hst : s ≤ t) (htu : t ≤ u) {C₁ : Set (Set.Icc s t)}
    {C₂ : Set (Set.Icc t u)} (h₁ : IsMaxChain (· ≤ ·) C₁) (h₂ : IsMaxChain (· ≤ ·) C₂) :
    IsMaxChain (· ≤ ·) (Subtype.val '' C₁ ∪ Subtype.val '' C₂) := by
  have hst' : s ∈ Set.Icc s t := ⟨le_rfl, hst⟩
  have htt : t ∈ Set.Icc s t := ⟨hst, le_rfl⟩
  have htu' : t ∈ Set.Icc t u := ⟨le_rfl, htu⟩
  have ht₁ : (⟨t, htt⟩ : Set.Icc s t) ∈ C₁ :=
    IsMaxChain.mem_of_forall_le_or_le h₁ fun b _ => Or.inr b.2.2
  have ht₂ : (⟨t, htu'⟩ : Set.Icc t u) ∈ C₂ :=
    IsMaxChain.mem_of_forall_le_or_le h₂ fun b _ => Or.inl b.2.1
  have hs₁ : (⟨s, hst'⟩ : Set.Icc s t) ∈ C₁ :=
    IsMaxChain.mem_of_forall_le_or_le h₁ fun b _ => Or.inl b.2.1
  have hchain : IsChain (· ≤ ·) (Subtype.val '' C₁ ∪ Subtype.val '' C₂) := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) hxy
    · exact h₁.1.total hx hy
    · exact Or.inl (x.2.2.trans y.2.1)
    · exact Or.inr (y.2.2.trans x.2.1)
    · exact h₂.1.total hx hy
  refine ⟨hchain, fun D hD hsub => Set.Subset.antisymm hsub fun v hv => ?_⟩
  have htD : t ∈ D := hsub (Or.inl ⟨_, ht₁, rfl⟩)
  have hsD : s ∈ D := hsub (Or.inl ⟨_, hs₁, rfl⟩)
  rcases hD.total hv htD with hvt | htv
  · have hsv : s ≤ v := by
      rcases hD.total hv hsD with hvs | hsv
      · exact (hs.eq_of_le hvs).symm ▸ le_rfl
      · exact hsv
    refine Or.inl ⟨⟨v, hsv, hvt⟩, IsMaxChain.mem_of_forall_le_or_le h₁ fun b hb => ?_, rfl⟩
    exact hD.total hv (hsub (Or.inl ⟨b, hb, rfl⟩))
  · refine Or.inr ⟨⟨v, htv, hu v⟩, IsMaxChain.mem_of_forall_le_or_le h₂ fun b hb => ?_, rfl⟩
    exact hD.total hv (hsub (Or.inr ⟨b, hb, rfl⟩))

/-- The one-element interval `[t, t]` is its own maximal chain. -/
theorem isMaxChain_univ_Icc_self {P : Type*} [PartialOrder P] (t : P) :
    IsMaxChain (· ≤ ·) (Set.univ : Set (Set.Icc t t)) :=
  ⟨fun x _ y _ _ => Or.inl (x.2.2.trans y.2.1), fun _ _ h => (Set.univ_subset_iff.1 h).symm⟩

/-! ### Partition lattices with at most one element -/

/-- `Π_0` and `Π_1` have exactly one element. -/
theorem subsingleton_setPartitionLattice {k : ℕ} (hk : k ≤ 1) :
    Subsingleton (SetPartitionLattice k) := by
  have key (P : SetPartitionLattice k) (C : Finset (Fin k)) :
      C ∈ P.parts → C = univ := fun hC =>
    Finset.eq_of_subset_of_card_le (subset_univ C) <| by
      rw [card_univ, Fintype.card_fin]
      exact hk.trans (Finset.one_le_card.2 (P.nonempty_of_mem_parts hC))
  have hmem (P : SetPartitionLattice k) (C : Finset (Fin k)) :
      C ∈ P.parts ↔ C = univ ∧ C.Nonempty := by
    refine ⟨fun hC => ⟨key P C hC, P.nonempty_of_mem_parts hC⟩, ?_⟩
    rintro ⟨rfl, x, -⟩
    have hx := P.part_mem.2 (mem_univ x)
    rwa [key P _ hx] at hx
  exact ⟨fun P Q => Finpartition.ext (by ext C; rw [hmem P, hmem Q])⟩

/-- Any two one-element posets are order isomorphic. -/
def orderIsoOfSubsingleton {α β : Type*} [PartialOrder α] [PartialOrder β] [Subsingleton α]
    [Subsingleton β] (a : α) (b : β) : α ≃o β where
  toFun _ := b
  invFun _ := a
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_rel_iff' {x y} := by
    rw [Subsingleton.elim x y]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- If `m = (k - 1) + 1`, i.e. `m = k`, or `k = 0` and `m = 1`, then `Π_k ≅ Π_m`. -/
theorem nonempty_orderIso_setPartitionLattice_of_eq {k m : ℕ} (h : (m : ℕ∞) = (k - 1 : ℕ) + 1) :
    Nonempty (SetPartitionLattice k ≃o SetPartitionLattice m) := by
  have h' : m = k - 1 + 1 := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton (SetPartitionLattice 0) := subsingleton_setPartitionLattice zero_le_one
    have : Subsingleton (SetPartitionLattice m) := subsingleton_setPartitionLattice (by omega)
    exact ⟨orderIsoOfSubsingleton ⊥ ⊥⟩
  · obtain rfl : m = k := by omega
    exact ⟨OrderIso.refl _⟩

/-- A maximal chain of a poset isomorphic to `Π_k` has `(k - 1) + 1` elements. -/
theorem encard_of_isMaxChain_of_orderIso {α : Type*} [PartialOrder α] {k : ℕ}
    (e : α ≃o SetPartitionLattice k) {C : Set α} (hC : IsMaxChain (· ≤ ·) C) :
    C.encard = (k - 1 : ℕ) + 1 := by
  rw [← e.injective.encard_image]
  exact isGradedOfRank_finpartition k _ (hC.image e)

variable {Q : ℕ → Type u} [∀ n, PartialOrder (Q n)] [∀ n, Finite (Q n)]

/-- The upper interval of a minimal element (p. 45): in an exponential structure, if `ρ` is a
minimal element of `Q n` (`n ≥ 1`) and `1̂` its greatest element, then `[ρ, 1̂] ≅ Π_n`. -/
@[enumerative_combinatorics "lem_5_5_p45_rho_interval"]
theorem IsExponentialStructure.nonempty_orderIso_Icc_of_isMin (hQ : IsExponentialStructure Q)
    {n : ℕ} (hn : 0 < n) {ρ t : Q n} (hρ : IsMin ρ) (ht : ∀ x, x ≤ t) :
    Nonempty (Set.Icc ρ t ≃o SetPartitionLattice n) := by
  obtain ⟨k, ⟨φ⟩⟩ := hQ.exists_orderIso_Icc_top n hn ρ t ht
  obtain ⟨C, hC, -⟩ :=
    (Set.subsingleton_empty.isChain : IsChain (· ≤ ·) (∅ : Set (Set.Icc ρ t))).exists_maxChain
  have hcat := isMaxChain_union_image_val_Icc hρ ht (ht ρ) le_rfl hC
    (isMaxChain_univ_Icc_self t)
  have htC : (⟨t, ht ρ, le_rfl⟩ : Set.Icc ρ t) ∈ C :=
    IsMaxChain.mem_of_forall_le_or_le hC fun b _ => Or.inr b.2.2
  have hunion : Subtype.val '' C ∪ Subtype.val '' (Set.univ : Set (Set.Icc t t)) =
      Subtype.val '' C := by
    refine Set.union_eq_left.2 ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨_, htC, (le_antisymm x.2.2 x.2.1).symm⟩
  have hcard := hQ.ncard_of_isMaxChain n hn _ hcat
  rw [hunion] at hcard
  have hn' : (n : ℕ∞) = (k - 1 : ℕ) + 1 := by
    rw [← encard_of_isMaxChain_of_orderIso φ hC, ← Subtype.val_injective.encard_image,
      ← (Set.toFinite _).cast_ncard_eq, hcard]
  obtain ⟨ψ⟩ := nonempty_orderIso_setPartitionLattice_of_eq hn'
  exact ⟨φ.trans ψ⟩

/-- The type is realized (p. 45): for `π ∈ Q n` (`n ≥ 1`) there are a minimal `ρ ≤ π` and
positive `b₁, …, b_m` with `∑ bⱼ = n`, listing the parts of `λ(π)`, such that
`[ρ, π] ≅ Π_{b₁} × ⋯ × Π_{b_m}` and `Λ_π ≅ Q_{b₁} × ⋯ × Q_{b_m}`. -/
@[enumerative_combinatorics "lem_5_5_p45_type_spec"]
theorem IsExponentialStructure.exists_realization_expType (hQ : IsExponentialStructure Q)
    {n : ℕ} (hn : 0 < n) (π : Q n) :
    ∃ (ρ : Q n) (m : ℕ) (b : Fin m → ℕ), IsMin ρ ∧ ρ ≤ π ∧ (∀ j, 0 < b j) ∧ ∑ j, b j = n ∧
      univ.val.map b = (expType π).parts ∧
      Nonempty (Set.Icc ρ π ≃o ((j : Fin m) → SetPartitionLattice (b j))) ∧
      Nonempty (Set.Iic π ≃o ((j : Fin m) → Q (b j))) := by
  obtain ⟨ρ, hρπ, hρ⟩ := Finite.exists_le_minimal (p := fun _ : Q n => True) (a := π) trivial
  obtain ⟨m, b, hb, hsum, he₁, he₂⟩ :=
    hQ.exists_decomposition n hn π ρ (fun c hc => hρ.2 trivial hc) hρπ
  have h : ∃ μ, IsRealizedType π μ := by
    refine ⟨⟨univ.val.map b, fun hi => ?_, ?_⟩, ρ, m, b, fun c hc => hρ.2 trivial hc, hρπ, rfl,
      he₁, he₂⟩
    · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hi
      exact hb j
    · rw [← Finset.sum_eq_multiset_sum, hsum]
  obtain ⟨ρ', m', b', hρ', hρπ', hparts, he₁', he₂'⟩ : IsRealizedType π (expType π) := by
    rw [expType, dif_pos h]
    exact Classical.choose_spec h
  refine ⟨ρ', m', b', hρ', hρπ', fun j => (expType π).parts_pos ?_, ?_, hparts, he₁', he₂'⟩
  · rw [← hparts]
    exact Multiset.mem_map_of_mem b' (mem_univ j)
  · rw [Finset.sum_eq_multiset_sum, hparts, (expType π).parts_sum]

/-- Products of partition lattices are graded (p. 45): for positive `b₁, …, b_m`, the product
`Π_{b₁} × ⋯ × Π_{b_m}` is graded of rank `∑ⱼ (bⱼ - 1)`. -/
@[enumerative_combinatorics "lem_5_5_p45_prod_partition_graded"]
theorem isGradedOfRank_pi_setPartitionLattice {m : ℕ} (b : Fin m → ℕ) (hb : ∀ j, 0 < b j) :
    IsGradedOfRank ((j : Fin m) → SetPartitionLattice (b j)) (∑ j, (b j - 1)) := by
  -- positivity of the `bⱼ` is not needed: `Π_0` has one element, so it is graded of rank `0 - 1`
  have _hb := hb
  exact isGradedOfRank_pi_finpartition b

/-- The upper interval of an element (p. 45): in an exponential structure, for `π ∈ Q n`
(`n ≥ 1`) and the greatest element `1̂` of `Q n`, `[π, 1̂] ≅ Π_{|π|}`. -/
@[enumerative_combinatorics "lem_5_5_p45_abs_iso"]
theorem IsExponentialStructure.nonempty_orderIso_Icc_expRank (hQ : IsExponentialStructure Q)
    {n : ℕ} (hn : 0 < n) (π : Q n) {t : Q n} (ht : ∀ x, x ≤ t) :
    Nonempty (Set.Icc π t ≃o SetPartitionLattice (expRank π)) := by
  obtain ⟨ρ, m, b, hρ, hρπ, hb, hsum, hparts, ⟨α⟩, -⟩ := hQ.exists_realization_expType hn π
  have hrank : expRank π = m := by
    rw [expRank, ← hparts, Multiset.card_map, card_val, card_univ, Fintype.card_fin]
  rw [hrank]
  obtain ⟨k, ⟨β⟩⟩ := hQ.exists_orderIso_Icc_top n hn π t ht
  obtain ⟨C₁, hC₁, -⟩ :=
    (Set.subsingleton_empty.isChain : IsChain (· ≤ ·) (∅ : Set (Set.Icc ρ π))).exists_maxChain
  obtain ⟨C₂, hC₂, -⟩ :=
    (Set.subsingleton_empty.isChain : IsChain (· ≤ ·) (∅ : Set (Set.Icc π t))).exists_maxChain
  have hcard := hQ.ncard_of_isMaxChain n hn _
    (isMaxChain_union_image_val_Icc hρ ht hρπ (ht π) hC₁ hC₂)
  have hC₁card : C₁.encard = (∑ j, (b j - 1) : ℕ) + 1 := by
    rw [← α.injective.encard_image]
    exact isGradedOfRank_pi_setPartitionLattice b hb _ (hC₁.image α)
  have hπ₁ : (⟨π, hρπ, le_rfl⟩ : Set.Icc ρ π) ∈ C₁ :=
    IsMaxChain.mem_of_forall_le_or_le hC₁ fun c _ => Or.inr c.2.2
  have hπ₂ : (⟨π, le_rfl, ht π⟩ : Set.Icc π t) ∈ C₂ :=
    IsMaxChain.mem_of_forall_le_or_le hC₂ fun c _ => Or.inl c.2.1
  have hinter : Subtype.val '' C₁ ∩ Subtype.val '' C₂ = {π} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      exact le_antisymm x.2.2 (hyx ▸ y.2.1)
    · rintro _ rfl
      exact ⟨⟨_, hπ₁, rfl⟩, ⟨_, hπ₂, rfl⟩⟩
  have hunion := Set.encard_union_add_encard_inter (Subtype.val '' C₁) (Subtype.val '' C₂)
  rw [hinter, Set.encard_singleton, ← (Set.toFinite _).cast_ncard_eq, hcard,
    Subtype.val_injective.encard_image, Subtype.val_injective.encard_image, hC₁card,
    ← (Set.toFinite C₂).cast_ncard_eq] at hunion
  have hS : ∑ j, (b j - 1) + m = n := by
    have h1 : ∀ j, b j = (b j - 1) + 1 := fun j => (Nat.sub_add_cancel (hb j)).symm
    conv_rhs => rw [← hsum, Finset.sum_congr rfl fun j _ => h1 j]
    rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hC₂card : C₂.ncard = m := by
    have : n + 1 = ∑ j, (b j - 1) + 1 + C₂.ncard := by exact_mod_cast hunion
    omega
  have hk : (m : ℕ∞) = (k - 1 : ℕ) + 1 := by
    rw [← encard_of_isMaxChain_of_orderIso β hC₂, ← (Set.toFinite C₂).cast_ncard_eq, hC₂card]
  obtain ⟨ψ⟩ := nonempty_orderIso_setPartitionLattice_of_eq hk
  exact ⟨β.trans ψ⟩

end EnumerativeCombinatorics
