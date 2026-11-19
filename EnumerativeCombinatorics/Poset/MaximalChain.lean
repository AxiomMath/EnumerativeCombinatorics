/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Basic

/-!
# Maximal chains

Elementary facts about maximal chains, used for binomial posets (Section 3.18) and Eulerian
posets: a maximal chain contains every element comparable to all others (in particular the
endpoints of an interval), the trace of a maximal chain of `[s,t]` through `u` on `[s,u]` and on
`[u,t]` is a maximal chain, and such a chain is the union of these two traces, which meet only in
`u`; the number of maximal chains is invariant under order isomorphisms.

## Main results

* `EnumerativeCombinatorics.isMaxChain_preimage_of_le_or_le`: the preimage of a maximal chain
  under an order embedding is a maximal chain, provided the points outside the range are
  comparable to all points of the range.
* `EnumerativeCombinatorics.eq_image_union_image_of_mem`: a chain of `[s,t]` through `u` is the
  union of its traces on `[s,u]` and `[u,t]`.
* `EnumerativeCombinatorics.numMaxChains_eq_one_of_isChain_univ`: a totally ordered poset has
  exactly one maximal chain.
* `EnumerativeCombinatorics.numMaxChains_congr`: isomorphic posets have the same number of
  maximal chains.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 1][stanley2012], Section 3.18
-/

@[expose] public section

namespace EnumerativeCombinatorics

section General

variable {α β : Type*}

/-- A maximal chain contains every element comparable to all elements. -/
theorem mem_of_isMaxChain_of_le_or_le [LE α] {C : Set α} (hC : IsMaxChain (· ≤ ·) C) {x : α}
    (hx : ∀ y, x ≤ y ∨ y ≤ x) : x ∈ C := by
  have h := hC.2 (hC.1.insert fun b _ _ => hx b) (Set.subset_insert x C)
  rw [h]
  exact Set.mem_insert x C

/-- The preimage of a maximal chain `C` under an order embedding `f` is a maximal chain, provided
every point of `C` outside the range of `f` is comparable to every point of the range. -/
theorem isMaxChain_preimage_of_le_or_le [PartialOrder α] [Preorder β] {f : α → β}
    (hf : ∀ a b, f a ≤ f b ↔ a ≤ b) {C : Set β} (hC : IsMaxChain (· ≤ ·) C)
    (h : ∀ a, ∀ c ∈ C, c ∉ Set.range f → f a ≤ c ∨ c ≤ f a) :
    IsMaxChain (· ≤ ·) (f ⁻¹' C) := by
  have hinj : Function.Injective f := fun a b hab =>
    le_antisymm ((hf a b).1 hab.le) ((hf b a).1 hab.ge)
  refine ⟨fun a ha b hb hab => ?_, fun D hD hsub => ?_⟩
  · simpa only [hf] using hC.1 ha hb (hinj.ne hab)
  · have key : ∀ c ∈ C, ∀ d ∈ D, f d ≤ c ∨ c ≤ f d := by
      intro c hc d hd
      by_cases hcr : c ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hcr
        simpa only [hf] using hD.total hd (hsub hc)
      · exact h d c hc hcr
    have hchain : IsChain (· ≤ ·) (C ∪ f '' D) := by
      rintro x (hx | ⟨d, hd, rfl⟩) y (hy | ⟨d', hd', rfl⟩) hxy
      · exact hC.1 hx hy hxy
      · exact (key x hx d' hd').symm
      · exact key y hy d hd
      · simpa only [hf] using hD.total hd hd'
    have hCD := hC.2 hchain Set.subset_union_left
    refine hsub.antisymm fun d hd => ?_
    change f d ∈ C
    rw [hCD]
    exact Or.inr ⟨d, hd, rfl⟩

/-- A poset that is a chain has exactly one maximal chain. -/
theorem numMaxChains_eq_one_of_isChain_univ [PartialOrder α]
    (h : IsChain (· ≤ ·) (Set.univ : Set α)) : numMaxChains α = 1 := by
  have hmax : IsMaxChain (· ≤ ·) (Set.univ : Set α) :=
    ⟨h, fun D _ hD => (Set.univ_subset_iff.1 hD).symm⟩
  rw [numMaxChains, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun C D => Subtype.ext ((C.2.2 h (Set.subset_univ _)).trans
    (D.2.2 h (Set.subset_univ _)).symm)⟩, ⟨⟨_, hmax⟩⟩⟩

/-- A finite poset has a maximal chain. -/
theorem numMaxChains_pos [PartialOrder α] [Finite α] : 0 < numMaxChains α := by
  obtain ⟨M, hM, -⟩ := (IsChain.empty (r := ((· ≤ ·) : α → α → Prop))).exists_maxChain
  exact Nat.card_pos_iff.2 ⟨⟨⟨M, hM⟩⟩, inferInstance⟩

/-- The number of maximal chains is invariant under order isomorphisms. -/
theorem numMaxChains_congr {X Y : Type*} [PartialOrder X] [PartialOrder Y] (e : X ≃o Y) :
    numMaxChains X = numMaxChains Y :=
  Nat.card_congr <| (Equiv.Set.congr e.toEquiv).subtypeEquiv fun C =>
    ⟨fun h => IsMaxChain.image e h, fun h => by
      simpa [Equiv.Set.congr] using IsMaxChain.image e.symm h⟩

end General

section Interval

variable {α : Type*} [PartialOrder α] {s u t : α}

/-- A maximal chain of `[s,u]` contains `u`. -/
theorem top_mem_of_isMaxChain_Icc (hsu : s ≤ u) {C : Set (Set.Icc s u)}
    (hC : IsMaxChain (· ≤ ·) C) : (⟨u, hsu, le_rfl⟩ : Set.Icc s u) ∈ C :=
  mem_of_isMaxChain_of_le_or_le hC fun y => Or.inr y.2.2

/-- A maximal chain of `[s,u]` contains `s`. -/
theorem bot_mem_of_isMaxChain_Icc (hsu : s ≤ u) {C : Set (Set.Icc s u)}
    (hC : IsMaxChain (· ≤ ·) C) : (⟨s, le_rfl, hsu⟩ : Set.Icc s u) ∈ C :=
  mem_of_isMaxChain_of_le_or_le hC fun y => Or.inl y.2.1

/-- A point of `[s,u]` and a point of `[u,t]` that agree in `[s,t]` are both `u`. -/
theorem eq_of_inclusion_eq_inclusion (hsu : s ≤ u) (hut : u ≤ t) {x : Set.Icc s u}
    {y : Set.Icc u t}
    (h : Set.inclusion (Set.Icc_subset_Icc_right hut) x =
      Set.inclusion (Set.Icc_subset_Icc_left hsu) y) :
    (x : α) = u ∧ (y : α) = u := by
  have hxy : (x : α) = y := congrArg Subtype.val h
  have hx : (x : α) = u := le_antisymm x.2.2 (hxy ▸ y.2.1)
  exact ⟨hx, hxy ▸ hx⟩

/-- If `C` is a maximal chain of `[s,t]` containing `u`, then the elements of `C` lying in
`[s,u]` form a maximal chain of `[s,u]`. -/
theorem isMaxChain_preimage_inclusion_Icc_left (hut : u ≤ t) {C : Set (Set.Icc s t)}
    (hC : IsMaxChain (· ≤ ·) C) {c₀ : Set.Icc s t} (hc₀ : c₀ ∈ C) (hu : (c₀ : α) = u) :
    IsMaxChain (· ≤ ·) (Set.inclusion (Set.Icc_subset_Icc_right hut) ⁻¹' C) := by
  subst hu
  refine isMaxChain_preimage_of_le_or_le (f := Set.inclusion (Set.Icc_subset_Icc_right hut))
    (fun a b => Iff.rfl) hC fun a c hc hcr => Or.inl ?_
  rcases hC.1.total hc₀ hc with h | h
  · exact a.2.2.trans (Subtype.coe_le_coe.2 h)
  · exact absurd ⟨⟨c, c.2.1, Subtype.coe_le_coe.2 h⟩, rfl⟩ hcr

/-- If `C` is a maximal chain of `[s,t]` containing `u`, then the elements of `C` lying in
`[u,t]` form a maximal chain of `[u,t]`. -/
theorem isMaxChain_preimage_inclusion_Icc_right (hsu : s ≤ u) {C : Set (Set.Icc s t)}
    (hC : IsMaxChain (· ≤ ·) C) {c₀ : Set.Icc s t} (hc₀ : c₀ ∈ C) (hu : (c₀ : α) = u) :
    IsMaxChain (· ≤ ·) (Set.inclusion (Set.Icc_subset_Icc_left hsu) ⁻¹' C) := by
  subst hu
  refine isMaxChain_preimage_of_le_or_le (f := Set.inclusion (Set.Icc_subset_Icc_left hsu))
    (fun a b => Iff.rfl) hC fun a c hc hcr => Or.inr ?_
  rcases hC.1.total hc₀ hc with h | h
  · exact absurd ⟨⟨c, Subtype.coe_le_coe.2 h, c.2.2⟩, rfl⟩ hcr
  · exact (Subtype.coe_le_coe.2 h).trans a.2.1

/-- A chain of `[s,t]` containing `u` is the union of its elements in `[s,u]` and in `[u,t]`. -/
theorem eq_image_union_image_of_mem (hsu : s ≤ u) (hut : u ≤ t) {C : Set (Set.Icc s t)}
    (hC : IsChain (· ≤ ·) C) {c₀ : Set.Icc s t} (hc₀ : c₀ ∈ C) (hu : (c₀ : α) = u) :
    C = Set.inclusion (Set.Icc_subset_Icc_right hut) ''
        (Set.inclusion (Set.Icc_subset_Icc_right hut) ⁻¹' C) ∪
      Set.inclusion (Set.Icc_subset_Icc_left hsu) ''
        (Set.inclusion (Set.Icc_subset_Icc_left hsu) ⁻¹' C) := by
  subst hu
  rw [Set.image_preimage_eq_inter_range, Set.image_preimage_eq_inter_range,
    ← Set.inter_union_distrib_left]
  refine (Set.inter_eq_left.2 fun c hc => ?_).symm
  rcases hC.total hc hc₀ with h | h
  · exact Or.inl ⟨⟨c, c.2.1, Subtype.coe_le_coe.2 h⟩, rfl⟩
  · exact Or.inr ⟨⟨c, Subtype.coe_le_coe.2 h, c.2.2⟩, rfl⟩

/-- The images in `[s,t]` of maximal chains of `[s,u]` and `[u,t]` meet exactly in `u`. -/
theorem image_inter_image_eq_singleton (hsu : s ≤ u) (hut : u ≤ t) {C₁ : Set (Set.Icc s u)}
    {C₂ : Set (Set.Icc u t)} (h₁ : IsMaxChain (· ≤ ·) C₁) (h₂ : IsMaxChain (· ≤ ·) C₂) :
    Set.inclusion (Set.Icc_subset_Icc_right hut) '' C₁ ∩
        Set.inclusion (Set.Icc_subset_Icc_left hsu) '' C₂ =
      {⟨u, hsu, hut⟩} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, -, rfl⟩, ⟨y, -, hy⟩⟩
    exact Subtype.ext (eq_of_inclusion_eq_inclusion hsu hut hy.symm).1
  · rintro _ rfl
    exact ⟨⟨_, top_mem_of_isMaxChain_Icc hsu h₁, rfl⟩, ⟨_, bot_mem_of_isMaxChain_Icc hut h₂, rfl⟩⟩

/-- The elements of `[s,u]` in the union of the images of chains `C₁` of `[s,u]` and `C₂` of
`[u,t]` are those of `C₁`, when `C₁` is maximal. -/
theorem preimage_inclusion_left_union (hsu : s ≤ u) (hut : u ≤ t) {C₁ : Set (Set.Icc s u)}
    (h₁ : IsMaxChain (· ≤ ·) C₁) (C₂ : Set (Set.Icc u t)) :
    Set.inclusion (Set.Icc_subset_Icc_right hut) ⁻¹'
        (Set.inclusion (Set.Icc_subset_Icc_right hut) '' C₁ ∪
          Set.inclusion (Set.Icc_subset_Icc_left hsu) '' C₂) = C₁ := by
  rw [Set.preimage_union, (Set.inclusion_injective _).preimage_image, Set.union_eq_left]
  rintro x ⟨y, -, hy⟩
  have hx : x = ⟨u, hsu, le_rfl⟩ := Subtype.ext (eq_of_inclusion_eq_inclusion hsu hut hy.symm).1
  exact hx ▸ top_mem_of_isMaxChain_Icc hsu h₁

/-- The elements of `[u,t]` in the union of the images of chains `C₁` of `[s,u]` and `C₂` of
`[u,t]` are those of `C₂`, when `C₂` is maximal. -/
theorem preimage_inclusion_right_union (hsu : s ≤ u) (hut : u ≤ t) (C₁ : Set (Set.Icc s u))
    {C₂ : Set (Set.Icc u t)} (h₂ : IsMaxChain (· ≤ ·) C₂) :
    Set.inclusion (Set.Icc_subset_Icc_left hsu) ⁻¹'
        (Set.inclusion (Set.Icc_subset_Icc_right hut) '' C₁ ∪
          Set.inclusion (Set.Icc_subset_Icc_left hsu) '' C₂) = C₂ := by
  rw [Set.preimage_union, (Set.inclusion_injective _).preimage_image, Set.union_eq_right]
  rintro y ⟨x, -, hx⟩
  have hy : y = ⟨u, le_rfl, hut⟩ := Subtype.ext (eq_of_inclusion_eq_inclusion hsu hut hx).2
  exact hy ▸ bot_mem_of_isMaxChain_Icc hut h₂

end Interval

end EnumerativeCombinatorics
