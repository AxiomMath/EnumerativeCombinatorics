/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.ExponentialFormula.ExponentialStructureType
public import EnumerativeCombinatorics.ExponentialFormula.RPartitionBasic
public import EnumerativeCombinatorics.Poset.RankExamples

/-!
# Section 5.5: `r`-partitions

The `r`-partitions of Example 5.5.2(d) of Stanley, *Enumerative Combinatorics* Vol. 2 (p. 46):
their slices, greatest element, minimal elements, upper intervals, lower sets and maximal chains;
that they form an exponential structure with denominator `M(n) = n!^(r-1)`; and their types.

## Main results

* `RPartition.ncard_of_isMaxChain`: maximal chains of `r`-partitions of `α` have `#α` elements.
* `RPartition.nonempty_orderIso_Iic`: the `r`-partitions below `π` form the product over the
  blocks `B` of `π` of the posets `Q_{#B₁}`.
* `RPartition.nonempty_orderIso_Icc_of_isMin`: for minimal `ρ ≤ π`,
  `[ρ, π] ≅ ∏_{B ∈ π} Π_{#B₁}`.
* `isExponentialStructure_rPartition`: the `r`-partitions form an exponential structure.
* `denomSeq_rPartition`: its denominator sequence is `M(n) = n!^(r-1)`.
* `expType_rPartition`: the type of an `r`-partition is the block type of any slice partition.

## Implementation notes

A partition of a set `X ⊆ [r] × α` is relabelled along a bijection `X → Y` preserving the first
coordinate (`Finpartition.transport`); this identifies the balanced partitions of a balanced block
`B` with first slice of size `k` with the `r`-partitions of `Fin k`. The minimal `r`-partitions
of `α` are the partitions `{{(j, w j a) | j} | a ∈ α}` for families `w` of permutations of `α`
with `w 0 = 1`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999], Example 5.5.2(d)
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Order isomorphisms of products and intervals -/

section OrderIsoAux

/-- Reindexing a product of posets along a bijection of the index sets. -/
private def orderIsoPiCongrLeft {ι κ : Type*} {P : ι → Type*} [∀ i, Preorder (P i)]
    (e : ι ≃ κ) : ((i : ι) → P i) ≃o ((k : κ) → P (e.symm k)) where
  toEquiv := Equiv.piCongrLeft' P e
  map_rel_iff' := by
    intro f g
    simp only [Equiv.piCongrLeft'_apply, Pi.le_def]
    refine ⟨fun h i => ?_, fun h k => h _⟩
    have := h (e i)
    rwa [Equiv.symm_apply_apply] at this

/-- An order isomorphism maps the interval `[x, y]` isomorphically onto `[e x, e y]`. -/
private def orderIsoIcc {P R : Type*} [Preorder P] [Preorder R] (e : P ≃o R) (x y : P) :
    Set.Icc x y ≃o Set.Icc (e x) (e y) where
  toFun z := ⟨e z, e.monotone z.2.1, e.monotone z.2.2⟩
  invFun z := ⟨e.symm z, e.le_symm_apply.2 z.2.1, e.symm_apply_le.2 z.2.2⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := e.le_iff_le

/-- An interval in a product of posets is the product of the intervals of the coordinates. -/
private def orderIsoIccPi {ι : Type*} {P : ι → Type*} [∀ i, Preorder (P i)] (x y : ∀ i, P i) :
    Set.Icc x y ≃o ((i : ι) → Set.Icc (x i) (y i)) where
  toFun z i := ⟨z.1 i, z.2.1 i, z.2.2 i⟩
  invFun w := ⟨fun i => (w i).1, fun i => (w i).2.1, fun i => (w i).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The interval `[x, y]` of `P` is the interval `[x, y]` of the lower set `Iic y`. -/
private def orderIsoIccIic {P : Type*} [Preorder P] {x y : P} (h : x ≤ y) :
    Set.Icc x y ≃o Set.Icc (⟨x, h⟩ : Set.Iic y) ⟨y, le_rfl⟩ where
  toFun z := ⟨⟨z.1, z.2.2⟩, z.2.1, z.2.2⟩
  invFun z := ⟨z.1.1, z.2.1, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end OrderIsoAux

/-! ### Relabelling partitions along a bijection -/

section Transport

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ] {X : Finset β} {Y : Finset γ}

private theorem image_image_eq_self {f : β → γ} {g : γ → β} (hgf : ∀ x ∈ X, g (f x) = x)
    {p : Finset β} (hp : p ⊆ X) : (p.image f).image g = p := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
    rwa [hgf x' (hp hx')]
  · intro hx
    exact ⟨f x, ⟨x, hx, rfl⟩, hgf x (hp hx)⟩

/-- The partition of `Y` obtained from a partition `P` of `X` by relabelling along `f`, where
`f : X → Y` and `g : Y → X` are mutually inverse. Its parts are the images `f(p)`, `p ∈ P`. -/
def Finpartition.transport (f : β → γ) (g : γ → β) (hf : ∀ x ∈ X, f x ∈ Y)
    (hg : ∀ y ∈ Y, g y ∈ X) (hgf : ∀ x ∈ X, g (f x) = x) (hfg : ∀ y ∈ Y, f (g y) = y)
    (P : Finpartition X) : Finpartition Y :=
  Finpartition.ofExistsUnique (P.parts.image (·.image f))
    (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact hf x (P.subset hq hx))
    (by
      intro y hy
      have hgy := hg y hy
      refine ⟨(P.part (g y)).image f,
        ⟨mem_image_of_mem _ (P.part_mem.2 hgy), mem_image.2 ⟨g y, P.mem_part hgy, hfg y hy⟩⟩, ?_⟩
      rintro t ⟨ht, hyt⟩
      obtain ⟨q, hq, rfl⟩ := mem_image.1 ht
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hyt
      rw [hgf x (P.subset hq hx), P.part_eq_of_mem hq hx])
    (by
      intro h
      obtain ⟨q, hq, hq0⟩ := mem_image.1 h
      exact ((P.nonempty_of_mem_parts hq).image f).ne_empty hq0)

section

variable {f : β → γ} {g : γ → β} {hf : ∀ x ∈ X, f x ∈ Y} {hg : ∀ y ∈ Y, g y ∈ X}
  {hgf : ∀ x ∈ X, g (f x) = x} {hfg : ∀ y ∈ Y, f (g y) = y}

/-- The parts of the relabelled partition are the images `f(p)` of the parts `p` of `P`. -/
theorem Finpartition.transport_parts (P : Finpartition X) :
    (Finpartition.transport f g hf hg hgf hfg P).parts = P.parts.image (·.image f) :=
  Finpartition.ofExistsUnique_parts _ _ _ _

/-- Relabelling along `f` and then back along `g` recovers the original partition. -/
theorem Finpartition.transport_transport (P : Finpartition X) :
    Finpartition.transport g f hg hf hfg hgf (Finpartition.transport f g hf hg hgf hfg P) = P := by
  ext1
  rw [Finpartition.transport_parts, Finpartition.transport_parts]
  ext p
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rwa [image_image_eq_self hgf (P.subset hq)]
  · intro hp
    exact ⟨p.image f, ⟨p, hp, rfl⟩, image_image_eq_self hgf (P.subset hp)⟩

/-- Relabelling partitions along `f` is monotone with respect to refinement. -/
theorem Finpartition.transport_mono {P Q : Finpartition X} (h : P ≤ Q) :
    Finpartition.transport f g hf hg hgf hfg P ≤ Finpartition.transport f g hf hg hgf hfg Q := by
  intro t ht
  rw [Finpartition.transport_parts] at ht ⊢
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
  obtain ⟨q, hq, hpq⟩ := h hp
  exact ⟨q.image f, mem_image_of_mem _ hq, image_subset_image hpq⟩

end

/-- Relabelling along mutually inverse maps `X → Y`, `Y → X` is an order isomorphism of the
partition lattices. -/
def Finpartition.transportOrderIso (f : β → γ) (g : γ → β) (hf : ∀ x ∈ X, f x ∈ Y)
    (hg : ∀ y ∈ Y, g y ∈ X) (hgf : ∀ x ∈ X, g (f x) = x) (hfg : ∀ y ∈ Y, f (g y) = y) :
    Finpartition X ≃o Finpartition Y :=
  Equiv.toOrderIso
    { toFun := Finpartition.transport f g hf hg hgf hfg
      invFun := Finpartition.transport g f hg hf hfg hgf
      left_inv := Finpartition.transport_transport
      right_inv := Finpartition.transport_transport }
    (fun _ _ => Finpartition.transport_mono (hf := hf) (hg := hg) (hgf := hgf) (hfg := hfg))
    (fun _ _ => Finpartition.transport_mono (hf := hg) (hg := hf) (hgf := hfg) (hfg := hgf))

end Transport

/-- Relabelling along mutually inverse maps (`transport f g`) is `relabel e` for any bijection
`e : X ≃ Y` that agrees with `f`. -/
theorem Finpartition.transport_eq_relabel {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {X : Finset β} {Y : Finset γ} {f : β → γ} {g : γ → β} {hf : ∀ x ∈ X, f x ∈ Y}
    {hg : ∀ y ∈ Y, g y ∈ X} {hgf : ∀ x ∈ X, g (f x) = x} {hfg : ∀ y ∈ Y, f (g y) = y}
    (e : X ≃ Y) (he : ∀ x : X, (e x : γ) = f x) (P : Finpartition X) :
    Finpartition.transport f g hf hg hgf hfg P = Finpartition.relabel e P := by
  ext1
  rw [Finpartition.transport_parts, Finpartition.parts_relabel]
  exact image_congr fun C hC => (Finpartition.relabelFinset_eq_image e f he (P.le hC)).symm

/-! ### Slices -/

section Slices

variable {r : ℕ} {α : Type*} [DecidableEq α]

/-- The `j`-th slice of `C ⊆ [r] × α` has as many elements as there are elements of `C` with
first coordinate `j`. -/
theorem card_pairSlice (C : Finset (Fin r × α)) (j : Fin r) :
    #(pairSlice C j) = #(C.filter fun x => x.1 = j) := by
  unfold pairSlice
  refine card_image_of_injOn fun x hx y hy h => ?_
  simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
  exact Prod.ext (hx.2.trans hy.2.symm) h

/-- Relabelling along a map preserving first coordinates and injective on `C` preserves the
sizes of the slices of `C`. -/
theorem card_pairSlice_image {α' : Type*} [DecidableEq α'] {f : Fin r × α → Fin r × α'}
    (hf : ∀ x, (f x).1 = x.1) {C : Finset (Fin r × α)} (hinj : Set.InjOn f C) (j : Fin r) :
    #(pairSlice (C.image f) j) = #(pairSlice C j) := by
  rw [card_pairSlice, card_pairSlice, filter_image, card_image_of_injOn]
  · simp only [hf]
  · exact hinj.mono (coe_subset.2 (filter_subset _ _))

variable {α' : Type*} [DecidableEq α'] {X : Finset (Fin r × α)} {Y : Finset (Fin r × α')}

/-- Relabelling a balanced partition along mutually inverse maps preserving first coordinates
gives a balanced partition. -/
theorem isBalanced_transport {f : Fin r × α → Fin r × α'} {g : Fin r × α' → Fin r × α}
    {hf : ∀ x ∈ X, f x ∈ Y} {hg : ∀ y ∈ Y, g y ∈ X} {hgf : ∀ x ∈ X, g (f x) = x}
    {hfg : ∀ y ∈ Y, f (g y) = y} (hf1 : ∀ x, (f x).1 = x.1) {σ : Finpartition X}
    (hσ : IsBalanced σ) : IsBalanced (Finpartition.transport f g hf hg hgf hfg σ) := by
  intro C hC j j'
  rw [Finpartition.transport_parts] at hC
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hC
  have hinj : Set.InjOn f p := fun x hx y hy h => by
    rw [← hgf x (σ.subset hp hx), ← hgf y (σ.subset hp hy), h]
  rw [card_pairSlice_image hf1 hinj, card_pairSlice_image hf1 hinj]
  exact hσ p hp j j'

/-- Relabelling along mutually inverse maps preserving first coordinates is an order
isomorphism of the posets of balanced partitions. -/
def BalancedPartition.transportOrderIso (f : Fin r × α → Fin r × α') (g : Fin r × α' → Fin r × α)
    (hf : ∀ x ∈ X, f x ∈ Y) (hg : ∀ y ∈ Y, g y ∈ X) (hgf : ∀ x ∈ X, g (f x) = x)
    (hfg : ∀ y ∈ Y, f (g y) = y) (hf1 : ∀ x, (f x).1 = x.1) (hg1 : ∀ y, (g y).1 = y.1) :
    BalancedPartition r X ≃o BalancedPartition r Y :=
  Equiv.toOrderIso
    { toFun := fun σ => ⟨Finpartition.transport f g hf hg hgf hfg σ.1,
        isBalanced_transport (hf := hf) (hg := hg) (hgf := hgf) (hfg := hfg) hf1 σ.2⟩
      invFun := fun τ => ⟨Finpartition.transport g f hg hf hfg hgf τ.1,
        isBalanced_transport (hf := hg) (hg := hf) (hgf := hfg) (hfg := hgf) hg1 τ.2⟩
      left_inv := fun σ => Subtype.ext
        (Finpartition.transport_transport (hf := hf) (hg := hg) (hgf := hgf) (hfg := hfg) σ.1)
      right_inv := fun τ => Subtype.ext
        (Finpartition.transport_transport (hf := hg) (hg := hf) (hgf := hfg) (hfg := hgf) τ.1) }
    (fun _ _ h => Finpartition.transport_mono (hf := hf) (hg := hg) (hgf := hgf) (hfg := hfg) h)
    (fun _ _ h => Finpartition.transport_mono (hf := hg) (hg := hf) (hgf := hfg) (hfg := hgf) h)

/-- The balanced partitions of a set `B ⊆ [r] × α` all of whose slices have `k ≥ 1` elements
form a poset isomorphic to the `r`-partitions of `Fin k`. -/
theorem BalancedPartition.nonempty_orderIso_rPartition {B : Finset (Fin r × α)} {k : ℕ}
    (hB : ∀ j, #(pairSlice B j) = k) (hk : 0 < k) :
    Nonempty (BalancedPartition r B ≃o RPartition r (Fin k)) := by
  let e : ∀ j, pairSlice B j ≃ Fin k := fun j => Finset.equivFinOfCardEq (hB j)
  let g : Fin r × Fin k → Fin r × α := fun y => (y.1, ((e y.1).symm y.2).1)
  let f : Fin r × α → Fin r × Fin k := fun x =>
    if h : x.2 ∈ pairSlice B x.1 then (x.1, e x.1 ⟨x.2, h⟩) else (x.1, ⟨0, hk⟩)
  have hf1 : ∀ x, (f x).1 = x.1 := fun x => by
    simp only [f]
    split_ifs <;> rfl
  have hgf : ∀ x ∈ B, g (f x) = x := by
    rintro ⟨j, a⟩ hx
    have h : a ∈ pairSlice B j := mem_pairSlice.2 hx
    simp only [f, g, dif_pos h, Equiv.symm_apply_apply]
  have hfg : ∀ y ∈ (univ : Finset (Fin r × Fin k)), f (g y) = y := by
    rintro ⟨j, i⟩ -
    simp only [f, g, dif_pos ((e j).symm i).2, Subtype.coe_eta, Equiv.apply_symm_apply]
  have hg : ∀ y ∈ (univ : Finset (Fin r × Fin k)), g y ∈ B := by
    rintro ⟨j, i⟩ -
    exact mem_pairSlice.1 ((e j).symm i).2
  exact ⟨BalancedPartition.transportOrderIso f g (fun _ _ => mem_univ _) hg hgf hfg hf1
    (fun _ => rfl)⟩

end Slices

section RPartitions

variable {r : ℕ} {α : Type*} [DecidableEq α] [Fintype α]

/-- The sizes of the `j`-th slices of the blocks of an `r`-partition of `α` add up to `#α`. -/
theorem RPartition.sum_card_pairSlice (π : RPartition r α) (j : Fin r) :
    ∑ B ∈ π.1.parts, #(pairSlice B j) = Fintype.card α := by
  obtain ⟨-, hdisj, hU⟩ := RPartition.pairSlice_nonempty_disjoint_biUnion π j
  rw [← card_biUnion fun B hB B' hB' hne => hdisj B hB B' hB' hne, hU, card_univ]

/-- `RPartition.sum_card_pairSlice`, with the blocks enumerated along a bijection. -/
theorem RPartition.sum_card_pairSlice_equiv (π : RPartition r α) (j : Fin r) {m : ℕ}
    (e : π.1.parts ≃ Fin m) :
    ∑ i, #(pairSlice (e.symm i : Finset (Fin r × α)) j) = Fintype.card α := by
  rw [Fintype.sum_equiv e.symm _ (fun B : π.1.parts => #(pairSlice (B : Finset (Fin r × α)) j))
    (fun _ => rfl), sum_coe_sort π.1.parts (fun B => #(pairSlice B j)),
    RPartition.sum_card_pairSlice]

/-- Maximal chains of `r`-partitions, axiom (E1) for Example 5.5.2(d) (p. 46): for nonempty `α`,
every maximal chain of `r`-partitions of `α` has `#α` elements. -/
@[enumerative_combinatorics "lem_5_5_p46_max_chain"]
theorem RPartition.ncard_of_isMaxChain (hr : 0 < r) [Nonempty α] {c : Set (RPartition r α)}
    (hc : IsMaxChain (· ≤ ·) c) : c.ncard = Fintype.card α := by
  obtain ⟨t, ht, htop⟩ := RPartition.exists_parts_eq_singleton_univ (α := α) hr
  have : Nonempty (RPartition r α) := ⟨t⟩
  obtain ⟨ρ, hρc, hρ⟩ := IsMaxChain.exists_isMin_mem hc (IsMaxChain.nonempty hc)
  have hsub : c ⊆ Set.Icc ρ t := fun x hx =>
    ⟨(hc.1.total hρc hx).elim id fun h => hρ h, htop x⟩
  set c' : Set (Set.Icc ρ t) := Subtype.val ⁻¹' c with hc'
  have himage : Subtype.val '' c' = c := by
    rw [hc', Subtype.image_preimage_coe, Set.inter_eq_right.2 hsub]
  have hc'max : IsMaxChain (· ≤ ·) c' := by
    refine ⟨fun x hx y hy hne => hc.1 hx hy (Subtype.coe_ne_coe.2 hne), fun d hd hcd => ?_⟩
    have hd' : IsChain (· ≤ ·) (Subtype.val '' d) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact hd hx hy fun h => hne (congrArg _ h)
    have hcd' : c ⊆ Subtype.val '' d := fun x hx => ⟨⟨x, hsub hx⟩, hcd hx, rfl⟩
    have heq := hc.2 hd' hcd'
    refine Set.Subset.antisymm hcd fun z hz => ?_
    rw [hc', Set.mem_preimage, heq]
    exact ⟨z, hz, rfl⟩
  obtain ⟨e⟩ := RPartition.nonempty_orderIso_Icc_top hr ρ t ht
  rw [RPartition.card_parts_of_isMin hr hρ] at e
  have h := isGradedOfRank_finpartition (Fintype.card α) _ (hc'max.image e)
  rw [e.injective.injOn.encard_image, ← Subtype.val_injective.injOn.encard_image, himage] at h
  rw [Set.ncard_def, h, ← Nat.cast_add_one, ENat.toNat_natCast,
    Nat.sub_add_cancel Fintype.card_pos]

/-- Lower sets of `r`-partitions, axiom (E3) for Example 5.5.2(d) (p. 46): the `r`-partitions
below `π` form a poset isomorphic to the product over the blocks `B` of `π` of `Q_{#B₁}`. -/
@[enumerative_combinatorics "lem_5_5_p46_lower"]
theorem RPartition.nonempty_orderIso_Iic (hr : 0 < r) (π : RPartition r α) :
    Nonempty (Set.Iic π ≃o
      ((B : π.1.parts) → RPartition r (Fin #(pairSlice (B : Finset (Fin r × α)) ⟨0, hr⟩)))) := by
  obtain ⟨E⟩ := RPartition.nonempty_orderIso_Iic_pi_balancedPartition π
  exact ⟨E.trans (OrderIso.piCongrRight' fun B =>
    (BalancedPartition.nonempty_orderIso_rPartition (fun j => π.2 B B.2 j ⟨0, hr⟩)
      (card_pos.2 ((RPartition.pairSlice_nonempty_disjoint_biUnion π _).1 B B.2))).some)⟩

/-- Intervals above a minimal `r`-partition, axiom (E3) for Example 5.5.2(d) (p. 46): for minimal
`ρ ≤ π`, the interval `[ρ, π]` is isomorphic to the product over the blocks `B` of `π` of
`Π_{#B₁}`. -/
@[enumerative_combinatorics "lem_5_5_p46_interval"]
theorem RPartition.nonempty_orderIso_Icc_of_isMin (hr : 0 < r) {ρ π : RPartition r α}
    (hρ : IsMin ρ) (hρπ : ρ ≤ π) :
    Nonempty (Set.Icc ρ π ≃o
      ((B : π.1.parts) → SetPartitionLattice #(pairSlice (B : Finset (Fin r × α)) ⟨0, hr⟩))) := by
  classical
  obtain ⟨E⟩ := RPartition.nonempty_orderIso_Iic hr π
  set x : Set.Iic π := ⟨ρ, hρπ⟩
  set y : Set.Iic π := ⟨π, Set.mem_Iic.2 le_rfl⟩
  have hx : IsMin (E x) := E.isMin_apply.2 fun z hz => hρ hz
  have hy : ∀ z, z ≤ E y := fun z => E.symm_apply_le.1 (E.symm z).2
  have hfac : ∀ B : π.1.parts, Nonempty (Set.Icc (E x B) (E y B) ≃o
      SetPartitionLattice #(pairSlice (B : Finset (Fin r × α)) ⟨0, hr⟩)) := by
    intro B
    have hkpos : 0 < #(pairSlice (B : Finset (Fin r × α)) ⟨0, hr⟩) :=
      card_pos.2 ((RPartition.pairSlice_nonempty_disjoint_biUnion π _).1 B B.2)
    have : Nonempty (Fin #(pairSlice (B : Finset (Fin r × α)) ⟨0, hr⟩)) := ⟨⟨0, hkpos⟩⟩
    obtain ⟨t, ht, htop⟩ := RPartition.exists_parts_eq_singleton_univ
      (α := Fin #(pairSlice (B : Finset (Fin r × α)) ⟨0, hr⟩)) hr
    have hyB : E y B = t := le_antisymm (htop _) (by
      simpa using hy (Function.update (E y) B t) B)
    have hxB : IsMin (E x B) := by
      intro z hz
      have hle : Function.update (E x) B z ≤ E x := update_le_iff.2 ⟨hz, fun _ _ => le_rfl⟩
      simpa using hx hle B
    obtain ⟨e⟩ := RPartition.nonempty_orderIso_Icc_top hr (E x B) t ht
    rw [RPartition.card_parts_of_isMin hr hxB, Fintype.card_fin] at e
    rw [hyB]
    exact ⟨e⟩
  exact ⟨(orderIsoIccIic hρπ).trans ((orderIsoIcc E x y).trans
    ((orderIsoIccPi (E x) (E y)).trans (OrderIso.piCongrRight' fun B => (hfac B).some)))⟩

/-! ### Minimal `r`-partitions and permutations -/

/-- The block `{(j, w j a) | j ∈ [r]}` of `[r] × α`, for a family `w` of permutations of `α`. -/
def permBlock (w : Fin r → Equiv.Perm α) (a : α) : Finset (Fin r × α) :=
  univ.image fun j => (j, w j a)

omit [Fintype α] in
/-- A pair `(j, b)` lies in `permBlock w a` if and only if `b = w j a`. -/
theorem mem_permBlock {w : Fin r → Equiv.Perm α} {a : α} {x : Fin r × α} :
    x ∈ permBlock w a ↔ x.2 = w x.1 a := by
  obtain ⟨j, b⟩ := x
  simp only [permBlock, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨j', rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨j, rfl, rfl⟩

omit [Fintype α] in
/-- The `j`-th slice of `permBlock w a` is the singleton `{w j a}`. -/
theorem pairSlice_permBlock (w : Fin r → Equiv.Perm α) (a : α) (j : Fin r) :
    pairSlice (permBlock w a) j = {w j a} := by
  ext b
  rw [mem_pairSlice, mem_permBlock, mem_singleton]

/-- The partition of `[r] × α` into the blocks `{(j, w j a) | j}`, `a ∈ α`. -/
def permPartition (hr : 0 < r) (w : Fin r → Equiv.Perm α) :
    Finpartition (univ : Finset (Fin r × α)) :=
  Finpartition.ofExistsUnique (univ.image (permBlock w)) (fun _ _ => subset_univ _)
    (by
      rintro ⟨j, b⟩ -
      refine ⟨permBlock w ((w j).symm b), ⟨mem_image_of_mem _ (mem_univ _), ?_⟩, ?_⟩
      · rw [mem_permBlock]
        simp
      · rintro t ⟨ht, hjt⟩
        obtain ⟨a, -, rfl⟩ := mem_image.1 ht
        rw [mem_permBlock] at hjt
        simp only at hjt
        subst hjt
        simp)
    (by
      intro h
      obtain ⟨a, -, ha⟩ := mem_image.1 h
      have hmem : ((⟨0, hr⟩ : Fin r), w ⟨0, hr⟩ a) ∈ permBlock w a := mem_permBlock.2 rfl
      rw [ha] at hmem
      exact notMem_empty _ hmem)

/-- The parts of `permPartition hr w` are the blocks `permBlock w a`, `a ∈ α`. -/
theorem permPartition_parts (hr : 0 < r) (w : Fin r → Equiv.Perm α) :
    (permPartition hr w).parts = univ.image (permBlock w) :=
  Finpartition.ofExistsUnique_parts _ _ _ _

/-- The partition `permPartition hr w` is balanced: each block meets every slice in exactly one
element. -/
theorem isBalanced_permPartition (hr : 0 < r) (w : Fin r → Equiv.Perm α) :
    IsBalanced (permPartition hr w) := by
  intro C hC j j'
  rw [permPartition_parts] at hC
  obtain ⟨a, -, rfl⟩ := mem_image.1 hC
  rw [pairSlice_permBlock, pairSlice_permBlock, card_singleton, card_singleton]

/-- The `r`-partition of `α` into the blocks `{(j, w j a) | j}`, `a ∈ α`. -/
def permRPartition (hr : 0 < r) (w : Fin r → Equiv.Perm α) : RPartition r α :=
  ⟨permPartition hr w, isBalanced_permPartition hr w⟩

/-- The underlying partition of `permRPartition hr w` is `permPartition hr w`. -/
@[simp] theorem permRPartition_val (hr : 0 < r) (w : Fin r → Equiv.Perm α) :
    (permRPartition hr w).1 = permPartition hr w := rfl

/-- The `r`-partition `permRPartition hr w` is minimal among `r`-partitions. -/
theorem isMin_permRPartition (hr : 0 < r) (w : Fin r → Equiv.Perm α) :
    IsMin (permRPartition hr w) := by
  rw [RPartition.isMin_iff hr]
  intro B hB
  rw [permRPartition_val, permPartition_parts] at hB
  obtain ⟨a, -, rfl⟩ := mem_image.1 hB
  rw [pairSlice_permBlock, card_singleton]

/-- Families of permutations `w`, `w'` with `w 0 = w' 0 = 1` giving the same `r`-partition are
equal. -/
theorem eq_of_permRPartition_eq (hr : 0 < r) {w w' : Fin r → Equiv.Perm α}
    (hw : w ⟨0, hr⟩ = 1) (hw' : w' ⟨0, hr⟩ = 1) (h : permRPartition hr w = permRPartition hr w') :
    w = w' := by
  have hparts : univ.image (permBlock w) = univ.image (permBlock w') := by
    rw [← permPartition_parts hr w, ← permPartition_parts hr w']
    exact congrArg (fun σ : RPartition r α => σ.1.parts) h
  have hblock : ∀ a, permBlock w a = permBlock w' a := by
    intro a
    have hmem : permBlock w a ∈ univ.image (permBlock w') :=
      hparts ▸ mem_image_of_mem _ (mem_univ a)
    obtain ⟨a', -, ha'⟩ := mem_image.1 hmem
    have h0 : ((⟨0, hr⟩ : Fin r), a) ∈ permBlock w a := mem_permBlock.2 (by simp [hw])
    rw [← ha', mem_permBlock] at h0
    simp only [hw', Equiv.Perm.coe_one, id_eq] at h0
    rw [← ha', h0]
  funext j
  ext a
  have hmem : (j, w j a) ∈ permBlock w' a := hblock a ▸ mem_permBlock.2 rfl
  exact mem_permBlock.1 hmem

/-- Every minimal `r`-partition is `permRPartition hr w` for a family `w` of permutations with
`w 0 = 1`. -/
theorem exists_permRPartition_eq_of_isMin (hr : 0 < r) {ρ : RPartition r α} (hρ : IsMin ρ) :
    ∃ w : Fin r → Equiv.Perm α, w ⟨0, hr⟩ = 1 ∧ permRPartition hr w = ρ := by
  have hone : ∀ B ∈ ρ.1.parts, ∀ j, #(pairSlice B j) = 1 := fun B hB j =>
    (ρ.2 B hB j ⟨0, hr⟩).trans ((RPartition.isMin_iff hr ρ).1 hρ B hB)
  set blk : α → Finset (Fin r × α) := fun a => ρ.1.part ((⟨0, hr⟩ : Fin r), a) with hblk
  have hblk_mem : ∀ a, blk a ∈ ρ.1.parts := fun a => ρ.1.part_mem.2 (mem_univ _)
  have hex : ∀ j a, ∃ b, pairSlice (blk a) j = {b} := fun j a =>
    card_eq_one.1 (hone _ (hblk_mem a) j)
  choose u hu using hex
  have hu0 : ∀ a, u ⟨0, hr⟩ a = a := fun a => by
    have : a ∈ pairSlice (blk a) ⟨0, hr⟩ := mem_pairSlice.2 (ρ.1.mem_part (mem_univ _))
    rw [hu] at this
    exact (mem_singleton.1 this).symm
  have hmem_u : ∀ j a, (j, u j a) ∈ blk a := fun j a =>
    mem_pairSlice.1 (by simp [hu])
  have hinj : ∀ j, Function.Injective (u j) := by
    intro j a a' h
    have hb : blk a = blk a' :=
      ρ.1.eq_of_mem_parts (hblk_mem a) (hblk_mem a') (hmem_u j a) (h ▸ hmem_u j a')
    have := hu ⟨0, hr⟩ a
    rw [hb, hu] at this
    rw [← hu0 a, ← hu0 a', (singleton_injective this).symm]
  let w : Fin r → Equiv.Perm α := fun j =>
    Equiv.ofBijective (u j) (Finite.injective_iff_bijective.1 (hinj j))
  have hw : ∀ j a, w j a = u j a := fun _ _ => rfl
  refine ⟨w, Equiv.ext fun a => by rw [hw, hu0]; rfl, Subtype.ext (Finpartition.ext ?_)⟩
  change (permPartition hr w).parts = ρ.1.parts
  have hpb : ∀ a, permBlock w a = blk a := by
    intro a
    ext ⟨j, b⟩
    rw [mem_permBlock, hw, ← mem_pairSlice, hu, mem_singleton]
  rw [permPartition_parts]
  ext B
  simp only [mem_image, mem_univ, true_and, hpb]
  constructor
  · rintro ⟨a, rfl⟩
    exact hblk_mem a
  · intro hB
    obtain ⟨a, ha⟩ := (RPartition.pairSlice_nonempty_disjoint_biUnion ρ ⟨0, hr⟩).1 B hB
    exact ⟨a, ρ.1.part_eq_of_mem hB (mem_pairSlice.1 ha)⟩

/-- The number of minimal `r`-partitions of `α` is `(#α)!^(r-1)`. -/
theorem RPartition.ncard_setOf_isMin (hr : 0 < r) :
    {ρ : RPartition r α | IsMin ρ}.ncard = (Fintype.card α).factorial ^ (r - 1) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [add_tsub_cancel_right]
  let Φ : (Fin r' → Equiv.Perm α) → RPartition (r' + 1) α := fun v =>
    permRPartition hr (Fin.cons 1 v : Fin (r' + 1) → Equiv.Perm α)
  have hΦ : Function.Injective Φ := by
    intro v v' h
    have := eq_of_permRPartition_eq hr (Fin.cons_zero _ _) (Fin.cons_zero _ _) h
    funext i
    simpa using congrFun this i.succ
  have hrange : {ρ : RPartition (r' + 1) α | IsMin ρ} = Set.range Φ := by
    ext ρ
    constructor
    · intro hρ
      obtain ⟨w, hw0, rfl⟩ := exists_permRPartition_eq_of_isMin hr hρ
      refine ⟨Fin.tail w, ?_⟩
      simp only [Φ]
      congr 1
      rw [← Fin.cons_self_tail w]
      congr 1
      exact hw0.symm
    · rintro ⟨v, rfl⟩
      exact isMin_permRPartition hr _
  rw [hrange, Set.ncard_range_of_injective hΦ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin]

end RPartitions

/-- Example 5.5.2(d) (p. 46): for `r ≥ 1`, the posets `Q_n` of `r`-partitions of `[n]` form an
exponential structure. -/
@[enumerative_combinatorics "ex_5_5_2d"]
theorem isExponentialStructure_rPartition {r : ℕ} (hr : 0 < r) :
    IsExponentialStructure (fun n => RPartition r (Fin n)) where
  exists_greatest n hn := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨t, -, ht⟩ := RPartition.exists_parts_eq_singleton_univ (α := Fin n) hr
    exact ⟨t, ht⟩
  ncard_of_isMaxChain n hn c hc := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simpa using RPartition.ncard_of_isMaxChain hr hc
  exists_orderIso_Icc_top n hn π t ht := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨t', ht', htop'⟩ := RPartition.exists_parts_eq_singleton_univ (α := Fin n) hr
    obtain rfl : t = t' := le_antisymm (htop' t) (ht t')
    exact ⟨_, RPartition.nonempty_orderIso_Icc_top hr π t ht'⟩
  exists_decomposition n hn π ρ hρ hρπ := by
    let eq := Fintype.equivFin π.1.parts
    refine ⟨Fintype.card π.1.parts,
      fun j => #(pairSlice (eq.symm j : Finset (Fin r × Fin n)) ⟨0, hr⟩),
      fun j => card_pos.2 ((RPartition.pairSlice_nonempty_disjoint_biUnion π _).1 _ (eq.symm j).2),
      ?_, ?_, ?_⟩
    · rw [RPartition.sum_card_pairSlice_equiv, Fintype.card_fin]
    · obtain ⟨e⟩ := RPartition.nonempty_orderIso_Icc_of_isMin hr hρ hρπ
      exact ⟨e.trans (orderIsoPiCongrLeft eq)⟩
    · obtain ⟨e⟩ := RPartition.nonempty_orderIso_Iic hr π
      exact ⟨e.trans (orderIsoPiCongrLeft eq)⟩

/-- The denominator sequence of `r`-partitions (Example 5.5.2(d), p. 46): `M(n) = n!^(r-1)` for
every `n`. -/
@[enumerative_combinatorics "lem_5_5_p46_rpartition_denominator"]
theorem denomSeq_rPartition {r : ℕ} (hr : 0 < r) (n : ℕ) :
    denomSeq (fun n => RPartition r (Fin n)) n = n.factorial ^ (r - 1) := by
  unfold denomSeq
  split_ifs with hn
  · subst hn
    simp
  · rw [RPartition.ncard_setOf_isMin hr, Fintype.card_fin]

/-- The type of an `r`-partition (Example 5.5.2(d), p. 46): for `n ≥ 1` and any `j`, the parts of
the type `λ(π)` are the sizes of the blocks of the slice partition `π_j`. -/
@[enumerative_combinatorics "lem_5_5_p46_rpartition_type"]
theorem expType_rPartition {r n : ℕ} (hr : 0 < r) (hn : 0 < n) (π : RPartition r (Fin n))
    (j : Fin r) :
    (expType (Q := fun n => RPartition r (Fin n)) π).parts =
      (π.slicePartition j).val.map card := by
  obtain ⟨ρ, m, b, hρ, hρπ, hb, hsum, hmap, ⟨e₁⟩, -⟩ :=
    (isExponentialStructure_rPartition hr).exists_realization_expType hn π
  obtain ⟨e₂⟩ := RPartition.nonempty_orderIso_Icc_of_isMin hr hρ hρπ
  let eq := Fintype.equivFin π.1.parts
  let c : Fin (Fintype.card π.1.parts) → ℕ :=
    fun i => #(pairSlice (eq.symm i : Finset (Fin r × Fin n)) ⟨0, hr⟩)
  have hc : ∀ i, 0 < c i := fun i =>
    card_pos.2 ((RPartition.pairSlice_nonempty_disjoint_biUnion π _).1 _ (eq.symm i).2)
  have hcsum : ∑ i, c i = n := by
    rw [RPartition.sum_card_pairSlice_equiv, Fintype.card_fin]
  have key := multiset_map_eq_of_orderIso_pi_setPartitionLattice b c hb hc
    (hsum.trans hcsum.symm) (e₁.symm.trans (e₂.trans (orderIsoPiCongrLeft eq)))
  rw [← hmap, key]
  obtain ⟨hne, hdisj, -⟩ := RPartition.pairSlice_nonempty_disjoint_biUnion π j
  have hinj : Set.InjOn (fun B => pairSlice B j) (π.1.parts : Set (Finset (Fin r × Fin n))) := by
    intro B hB B' hB' h
    by_contra hBB'
    have hd := hdisj B hB B' hB' hBB'
    simp only at h
    rw [h, disjoint_self, bot_eq_empty] at hd
    exact (hne B' hB').ne_empty hd
  have h1 : (univ : Finset (Fin (Fintype.card π.1.parts))).val.map c =
      (univ : Finset π.1.parts).val.map fun B : π.1.parts => #(pairSlice B.1 ⟨0, hr⟩) := by
    rw [← Finset.map_univ_equiv eq.symm, Finset.map_val, Multiset.map_map]
    rfl
  have h2 : (univ : Finset π.1.parts).val.map (fun B : π.1.parts => #(pairSlice B.1 ⟨0, hr⟩)) =
      π.1.parts.val.map fun B => #(pairSlice B ⟨0, hr⟩) := by
    rw [univ_eq_attach, attach_val]
    exact Multiset.attach_map_val' π.1.parts.val fun B => #(pairSlice B ⟨0, hr⟩)
  rw [h1, h2, RPartition.slicePartition, image_val_of_injOn hinj, Multiset.map_map]
  exact Multiset.map_congr rfl fun B hB => π.2 B hB _ _

end EnumerativeCombinatorics
