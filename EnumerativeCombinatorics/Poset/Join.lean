/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Eulerian.Basic
public import EnumerativeCombinatorics.Poset.MaximalChain
public import EnumerativeCombinatorics.Poset.Graded
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusComputation
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusInversion

/-!
# The join of two posets, and maximal chains of ordinal sums

The join `P * Q = (P - {1̂}) ⊕ (Q - {0̂})` (ordinal sum) of two posets with `0̂, 1̂` (Stanley,
*Enumerative Combinatorics* Vol. 1, Section 3.17, (3.86)), with its order, bounds and finiteness.

The maximal chains of an ordinal sum `X ⊕ₗ Y` are exactly the unions of a maximal chain of `X`
and a maximal chain of `Y`, so `numMaxChains (X ⊕ₗ Y) = numMaxChains X * numMaxChains Y`. For
finite graded posets `P`, `Q` with `0̂, 1̂` of ranks `p, q ≥ 1`, the join
`P * Q` is graded of rank `p + q - 1`, with rank `ρ_P(x)` at
`x ∈ P - {1̂}` and `p - 1 + ρ_Q(y)` at `y ∈ Q - {0̂}`. Splitting a set of ranks of `P * Q` as
`S₁ ∪ (S₂ + (p - 1))` with `S₁ ⊆ [1, p - 1]`, the flag vectors of `P * Q` are products of those
of `P` and `Q`. Finally, a finite graded poset with `0̂, 1̂` is Eulerian if and only if
`∑_{u ∈ [s,t]} (-1)^{ρ(u)} = 0` for all `s < t`.

## Main definitions

* `posetJoin`: the join `P * Q`.
* `posetJoin.ofLeft`, `posetJoin.ofRight`: the inclusions of `P - {1̂}` and `Q - {0̂}` in `P * Q`.
* `maxChainsLexEquiv`: maximal chains of an ordinal sum as pairs of maximal chains.

## Main results

* `IsChain.isMaxChain_of_forall_comparable`: a chain containing every element comparable with
  all its elements is maximal.
* `numMaxChains_lex`: maximal chains of an ordinal sum.
* `posetJoin.isGradedOfRank_and_posetRank`, `posetJoin.posetRank_ofLeft`,
  `posetJoin.posetRank_ofRight`: the rank function of a join.
* `posetJoin.flagF_union_image_add`, `posetJoin.flagH_union_image_add`: flag vectors of a join.
* `charMonomial_union_image_add`: characteristic monomials of split rank sets.

## References

* Stanley, *Enumerative Combinatorics* Vol. 1, Section 3.17, (3.86), (3.87), Exercise 3.191.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### The join `P * Q` (Section 3.17, (3.86)) -/

section Join

variable (β γ : Type*) [PartialOrder β] [PartialOrder γ] [BoundedOrder β] [BoundedOrder γ]

/-- The join `P * Q = (P - {1̂}) ⊕ (Q - {0̂})` (ordinal sum) of two posets with `0̂, 1̂`. -/
@[enumerative_combinatorics "def_3_17_p362_join"]
def posetJoin : Type _ := {x : β // x ≠ ⊤} ⊕ₗ {y : γ // y ≠ ⊥}

namespace posetJoin

/-- The join is ordered lexicographically: every element of `P - {1̂}` lies below every element
of `Q - {0̂}`. -/
instance : PartialOrder (posetJoin β γ) :=
  inferInstanceAs (PartialOrder ({x : β // x ≠ ⊤} ⊕ₗ {y : γ // y ≠ ⊥}))

/-- `0̂ = 0̂_P` and `1̂ = 1̂_Q` when both posets have rank `≥ 1`. -/
instance [Nontrivial β] [Nontrivial γ] : BoundedOrder (posetJoin β γ) where
  bot := toLex (Sum.inl ⟨⊥, bot_ne_top⟩)
  bot_le x := by
    change toLex (Sum.inl ⟨⊥, bot_ne_top⟩) ≤ (x : {x : β // x ≠ ⊤} ⊕ₗ {y : γ // y ≠ ⊥})
    induction x using Lex.rec with
    | h x =>
      cases x with
      | inl a => exact Sum.Lex.inl_le_inl_iff.2 (bot_le (a := (a : β)))
      | inr b => exact (Sum.Lex.inl_lt_inr _ _).le
  top := toLex (Sum.inr ⟨⊤, top_ne_bot⟩)
  le_top x := by
    change (x : {x : β // x ≠ ⊤} ⊕ₗ {y : γ // y ≠ ⊥}) ≤ toLex (Sum.inr ⟨⊤, top_ne_bot⟩)
    induction x using Lex.rec with
    | h x =>
      cases x with
      | inl a => exact (Sum.Lex.inl_lt_inr _ _).le
      | inr b => exact Sum.Lex.inr_le_inr_iff.2 (le_top (a := (b : γ)))

/-- The join of two finite posets is finite. -/
instance [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ] : Fintype (posetJoin β γ) :=
  inferInstanceAs (Fintype ({x : β // x ≠ ⊤} ⊕ {y : γ // y ≠ ⊥}))

/-- Equality in the join is decidable when it is decidable in both factors. -/
instance [DecidableEq β] [DecidableEq γ] : DecidableEq (posetJoin β γ) :=
  inferInstanceAs (DecidableEq ({x : β // x ≠ ⊤} ⊕ {y : γ // y ≠ ⊥}))

open Classical in
/-- The order on the join is (classically) decidable. -/
noncomputable instance : DecidableLE (posetJoin β γ) := fun _ _ => inferInstance

open Classical in
/-- The join of two finite posets is locally finite. -/
noncomputable instance [Fintype β] [Fintype γ] : LocallyFiniteOrder (posetJoin β γ) :=
  Fintype.toLocallyFiniteOrder

end posetJoin

end Join

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-! ### Maximal chains of ordinal sums -/

section MaxChain

variable {X Y : Type*} [PartialOrder X] [PartialOrder Y]

/-- A chain containing every element comparable with all its elements is a maximal chain. -/
theorem IsChain.isMaxChain_of_forall_comparable {C : Set X} (hC : IsChain (· ≤ ·) C)
    (h : ∀ y, (∀ c ∈ C, c ≤ y ∨ y ≤ c) → y ∈ C) : IsMaxChain (· ≤ ·) C :=
  ⟨hC, fun _ hD hCD => Set.Subset.antisymm hCD fun y hy =>
    h y fun _ hc => hD.total (hCD hc) hy⟩

/-- A maximal chain of `X ⊕ₗ Y` restricts to a maximal chain of `X`. -/
theorem IsMaxChain.preimage_toLex_inl {C : Set (X ⊕ₗ Y)} (hC : IsMaxChain (· ≤ ·) C) :
    IsMaxChain (· ≤ ·) ((fun x : X => toLex (Sum.inl x : X ⊕ Y)) ⁻¹' C) := by
  refine IsChain.isMaxChain_of_forall_comparable (fun a ha b hb hab => ?_) fun y hy => ?_
  · simpa only [Sum.Lex.inl_le_inl_iff] using
      hC.1 ha hb fun h => hab (Sum.inl_injective (toLex.injective h))
  · refine IsMaxChain.mem_of_forall_comparable hC fun c hc => ?_
    induction c using Lex.rec with
    | h c =>
      cases c with
      | inl x => simpa only [Sum.Lex.inl_le_inl_iff] using hy x hc
      | inr z => exact Or.inr (Sum.Lex.inl_le_inr _ _)

/-- A maximal chain of `X ⊕ₗ Y` restricts to a maximal chain of `Y`. -/
theorem IsMaxChain.preimage_toLex_inr {C : Set (X ⊕ₗ Y)} (hC : IsMaxChain (· ≤ ·) C) :
    IsMaxChain (· ≤ ·) ((fun y : Y => toLex (Sum.inr y : X ⊕ Y)) ⁻¹' C) := by
  refine IsChain.isMaxChain_of_forall_comparable (fun a ha b hb hab => ?_) fun y hy => ?_
  · simpa only [Sum.Lex.inr_le_inr_iff] using
      hC.1 ha hb fun h => hab (Sum.inr_injective (toLex.injective h))
  · refine IsMaxChain.mem_of_forall_comparable hC fun c hc => ?_
    induction c using Lex.rec with
    | h c =>
      cases c with
      | inl x => exact Or.inl (Sum.Lex.inl_le_inr _ _)
      | inr z => simpa only [Sum.Lex.inr_le_inr_iff] using hy z hc

/-- The union of a maximal chain of `X` and a maximal chain of `Y` is a maximal chain of
`X ⊕ₗ Y`. -/
theorem IsMaxChain.lex_union {C₁ : Set X} {C₂ : Set Y} (h₁ : IsMaxChain (· ≤ ·) C₁)
    (h₂ : IsMaxChain (· ≤ ·) C₂) :
    IsMaxChain (· ≤ ·) ((fun x : X => toLex (Sum.inl x : X ⊕ Y)) '' C₁ ∪
      (fun y : Y => toLex (Sum.inr y : X ⊕ Y)) '' C₂) := by
  refine IsChain.isMaxChain_of_forall_comparable ?_ fun z hz => ?_
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) hab
    · simpa only [Sum.Lex.inl_le_inl_iff] using h₁.1 ha hb fun h => hab (h ▸ rfl)
    · exact Or.inl (Sum.Lex.inl_le_inr _ _)
    · exact Or.inr (Sum.Lex.inl_le_inr _ _)
    · simpa only [Sum.Lex.inr_le_inr_iff] using h₂.1 ha hb fun h => hab (h ▸ rfl)
  · induction z using Lex.rec with
    | h z =>
      cases z with
      | inl x =>
        refine Or.inl ⟨x, IsMaxChain.mem_of_forall_comparable h₁ fun c hc => ?_, rfl⟩
        simpa only [Sum.Lex.inl_le_inl_iff] using hz _ (Or.inl ⟨c, hc, rfl⟩)
      | inr y =>
        refine Or.inr ⟨y, IsMaxChain.mem_of_forall_comparable h₂ fun c hc => ?_, rfl⟩
        simpa only [Sum.Lex.inr_le_inr_iff] using hz _ (Or.inr ⟨c, hc, rfl⟩)

variable (X Y) in
/-- The maximal chains of an ordinal sum `X ⊕ₗ Y` are the unions of a maximal chain of `X` and
a maximal chain of `Y`. -/
def maxChainsLexEquiv : {C : Set (X ⊕ₗ Y) // IsMaxChain (· ≤ ·) C} ≃
    {C : Set X // IsMaxChain (· ≤ ·) C} × {C : Set Y // IsMaxChain (· ≤ ·) C} where
  toFun C := (⟨_, IsMaxChain.preimage_toLex_inl C.2⟩, ⟨_, IsMaxChain.preimage_toLex_inr C.2⟩)
  invFun C := ⟨_, IsMaxChain.lex_union C.1.2 C.2.2⟩
  left_inv C := by
    refine Subtype.ext (Set.ext fun z => ?_)
    induction z using Lex.rec with
    | h z => cases z <;> simp
  right_inv C := by
    refine Prod.ext (Subtype.ext (Set.ext fun x => ?_)) (Subtype.ext (Set.ext fun y => ?_)) <;>
      simp

variable (X Y) in
/-- The number of maximal chains of an ordinal sum is the product of the numbers of maximal
chains of its summands. -/
theorem numMaxChains_lex : numMaxChains (X ⊕ₗ Y) = numMaxChains X * numMaxChains Y := by
  rw [numMaxChains, Nat.card_congr (maxChainsLexEquiv X Y), Nat.card_prod]
  rfl

omit [PartialOrder X] [PartialOrder Y] in
/-- The cardinality of a subset of `X ⊕ₗ Y` is the sum of the cardinalities of its parts in `X`
and in `Y`. -/
theorem encard_eq_encard_preimage_toLex_inl_add (C : Set (X ⊕ₗ Y)) :
    C.encard = ((fun x : X => toLex (Sum.inl x : X ⊕ Y)) ⁻¹' C).encard +
      ((fun y : Y => toLex (Sum.inr y : X ⊕ Y)) ⁻¹' C).encard := by
  have hsplit : C = (fun x : X => toLex (Sum.inl x : X ⊕ Y)) ''
      ((fun x : X => toLex (Sum.inl x : X ⊕ Y)) ⁻¹' C) ∪
      (fun y : Y => toLex (Sum.inr y : X ⊕ Y)) ''
      ((fun y : Y => toLex (Sum.inr y : X ⊕ Y)) ⁻¹' C) := by
    ext z
    induction z using Lex.rec with
    | h z => cases z <;> simp
  have hl : Function.Injective fun x : X => toLex (Sum.inl x : X ⊕ Y) :=
    fun _ _ h => Sum.inl_injective (toLex.injective h)
  have hr : Function.Injective fun y : Y => toLex (Sum.inr y : X ⊕ Y) :=
    fun _ _ h => Sum.inr_injective (toLex.injective h)
  conv_lhs => rw [hsplit]
  rw [Set.encard_union_eq, hl.encard_image, hr.encard_image]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
  exact Sum.inr_ne_inl (toLex.injective h)

variable (X Y) in
/-- A subtype of an ordinal sum is the ordinal sum of the corresponding subtypes. -/
def lexSubtypeOrderIso (P : X ⊕ₗ Y → Prop) :
    {z // P z} ≃o {x : X // P (toLex (Sum.inl x))} ⊕ₗ {y : Y // P (toLex (Sum.inr y))} where
  toEquiv := (Equiv.subtypeSum (p := P)).trans toLex
  map_rel_iff' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · exact Sum.Lex.inl_le_inl_iff.trans (Sum.Lex.inl_le_inl_iff (a := a) (b := b) (β := Y)).symm
    · exact iff_of_true (Sum.Lex.inl_le_inr _ _) (Sum.Lex.inl_le_inr _ _)
    · exact iff_of_false Sum.Lex.not_inr_le_inl Sum.Lex.not_inr_le_inl
    · exact Sum.Lex.inr_le_inr_iff.trans (Sum.Lex.inr_le_inr_iff (a := a) (b := b) (α := X)).symm

/-- A subtype of a subtype, as a subtype. -/
def subtypeSubtypeOrderIso {A : X → Prop} {B : Subtype A → Prop} {C : X → Prop}
    (h : ∀ x, C x ↔ ∃ hx : A x, B ⟨x, hx⟩) : {x : Subtype A // B x} ≃o {x // C x} where
  toFun x := ⟨x.1.1, (h _).2 ⟨x.1.2, x.2⟩⟩
  invFun x := ⟨⟨x.1, ((h _).1 x.2).1⟩, ((h _).1 x.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end MaxChain

/-! ### Maximal chains and ranks of the join -/

section Join

variable {β γ : Type*} [PartialOrder β] [PartialOrder γ] [BoundedOrder β] [BoundedOrder γ]

/-- A maximal chain of `P - {1̂}` together with `1̂` is a maximal chain of `P`. -/
theorem IsMaxChain.insert_top_image_val {D : Set {x : β // x ≠ ⊤}}
    (hD : IsMaxChain (· ≤ ·) D) : IsMaxChain (· ≤ ·) (insert ⊤ (Subtype.val '' D)) := by
  refine IsChain.isMaxChain_of_forall_comparable
    ((hD.1.image (OrderEmbedding.subtype _)).insert fun _ _ _ => Or.inr le_top)
    fun z hz => ?_
  by_cases h : z = ⊤
  · exact Or.inl h
  · exact Or.inr ⟨⟨z, h⟩, IsMaxChain.mem_of_forall_comparable hD fun c hc =>
      hz c (Or.inr ⟨c, hc, rfl⟩), rfl⟩

/-- A maximal chain of `Q - {0̂}` together with `0̂` is a maximal chain of `Q`. -/
theorem IsMaxChain.insert_bot_image_val {D : Set {y : γ // y ≠ ⊥}}
    (hD : IsMaxChain (· ≤ ·) D) : IsMaxChain (· ≤ ·) (insert ⊥ (Subtype.val '' D)) := by
  refine IsChain.isMaxChain_of_forall_comparable
    ((hD.1.image (OrderEmbedding.subtype _)).insert fun _ _ _ => Or.inl bot_le)
    fun z hz => ?_
  by_cases h : z = ⊥
  · exact Or.inl h
  · exact Or.inr ⟨⟨z, h⟩, IsMaxChain.mem_of_forall_comparable hD fun c hc =>
      hz c (Or.inr ⟨c, hc, rfl⟩), rfl⟩

/-- Adding `1̂` to a subset `D` of `P - {1̂}` increases its cardinality by one. -/
theorem encard_insert_top_image_val (D : Set {x : β // x ≠ ⊤}) :
    (insert ⊤ (Subtype.val '' D)).encard = D.encard + 1 := by
  rw [Set.encard_insert_of_notMem (by rintro ⟨x, -, hx⟩; exact x.2 hx),
    Subtype.val_injective.encard_image]

/-- Adding `0̂` to a subset `D` of `Q - {0̂}` increases its cardinality by one. -/
theorem encard_insert_bot_image_val (D : Set {y : γ // y ≠ ⊥}) :
    (insert ⊥ (Subtype.val '' D)).encard = D.encard + 1 := by
  rw [Set.encard_insert_of_notMem (by rintro ⟨x, -, hx⟩; exact x.2 hx),
    Subtype.val_injective.encard_image]

namespace posetJoin

/-- The inclusion of `P - {1̂}` in the join `P * Q`. -/
def ofLeft (a : {x : β // x ≠ ⊤}) : posetJoin β γ := toLex (Sum.inl a)

/-- The inclusion of `Q - {0̂}` in the join `P * Q`. -/
def ofRight (b : {y : γ // y ≠ ⊥}) : posetJoin β γ := toLex (Sum.inr b)

/-- Every element of `P * Q` comes from `P - {1̂}` or from `Q - {0̂}`. -/
@[elab_as_elim]
theorem induction_on {motive : posetJoin β γ → Prop} (z : posetJoin β γ)
    (left : ∀ a, motive (ofLeft a)) (right : ∀ b, motive (ofRight b)) : motive z := by
  induction z using Lex.rec with
  | h z =>
    cases z with
    | inl a => exact left a
    | inr b => exact right b

/-- Every element of `P * Q` is `ofLeft a` for some `a ∈ P - {1̂}` or `ofRight b` for some
`b ∈ Q - {0̂}`. -/
theorem eq_ofLeft_or_eq_ofRight (z : posetJoin β γ) :
    (∃ a, z = ofLeft a) ∨ ∃ b, z = ofRight b :=
  induction_on z (fun a => Or.inl ⟨a, rfl⟩) fun b => Or.inr ⟨b, rfl⟩

/-- `ofLeft a ≤ ofLeft b` in `P * Q` if and only if `a ≤ b` in `P`. -/
theorem ofLeft_le_ofLeft {a b : {x : β // x ≠ ⊤}} :
    (ofLeft a : posetJoin β γ) ≤ ofLeft b ↔ (a : β) ≤ b :=
  Sum.Lex.inl_le_inl_iff

/-- `ofRight a ≤ ofRight b` in `P * Q` if and only if `a ≤ b` in `Q`. -/
theorem ofRight_le_ofRight {a b : {y : γ // y ≠ ⊥}} :
    (ofRight a : posetJoin β γ) ≤ ofRight b ↔ (a : γ) ≤ b :=
  Sum.Lex.inr_le_inr_iff

/-- `ofLeft a < ofLeft b` in `P * Q` if and only if `a < b` in `P`. -/
theorem ofLeft_lt_ofLeft {a b : {x : β // x ≠ ⊤}} :
    (ofLeft a : posetJoin β γ) < ofLeft b ↔ (a : β) < b :=
  Sum.Lex.inl_lt_inl_iff

/-- `ofRight a < ofRight b` in `P * Q` if and only if `a < b` in `Q`. -/
theorem ofRight_lt_ofRight {a b : {y : γ // y ≠ ⊥}} :
    (ofRight a : posetJoin β γ) < ofRight b ↔ (a : γ) < b :=
  Sum.Lex.inr_lt_inr_iff

/-- Every element of `P - {1̂}` lies strictly below every element of `Q - {0̂}` in `P * Q`. -/
theorem ofLeft_lt_ofRight (a : {x : β // x ≠ ⊤}) (b : {y : γ // y ≠ ⊥}) :
    (ofLeft a : posetJoin β γ) < ofRight b :=
  Sum.Lex.inl_lt_inr _ _

/-- Every element of `P - {1̂}` lies below every element of `Q - {0̂}` in `P * Q`. -/
theorem ofLeft_le_ofRight (a : {x : β // x ≠ ⊤}) (b : {y : γ // y ≠ ⊥}) :
    (ofLeft a : posetJoin β γ) ≤ ofRight b :=
  Sum.Lex.inl_le_inr _ _

/-- No element of `Q - {0̂}` lies below an element of `P - {1̂}` in `P * Q`. -/
theorem not_ofRight_le_ofLeft (a : {y : γ // y ≠ ⊥}) (b : {x : β // x ≠ ⊤}) :
    ¬ (ofRight a : posetJoin β γ) ≤ ofLeft b :=
  Sum.Lex.not_inr_le_inl

/-- If `ofLeft b` covers `ofLeft a` in `P * Q`, then `b` covers `a` in `P`. -/
theorem covBy_of_ofLeft_covBy {a b : {x : β // x ≠ ⊤}}
    (h : (ofLeft a : posetJoin β γ) ⋖ ofLeft b) : (a : β) ⋖ b :=
  ⟨ofLeft_lt_ofLeft.1 h.1, fun c hac hcb =>
    h.2 (c := ofLeft ⟨c, (hcb.trans_le le_top).ne⟩)
      (ofLeft_lt_ofLeft.2 hac) (ofLeft_lt_ofLeft.2 hcb)⟩

/-- If `ofRight b` covers `ofRight a` in `P * Q`, then `b` covers `a` in `Q`. -/
theorem covBy_of_ofRight_covBy {a b : {y : γ // y ≠ ⊥}}
    (h : (ofRight a : posetJoin β γ) ⋖ ofRight b) : (a : γ) ⋖ b :=
  ⟨ofRight_lt_ofRight.1 h.1, fun c hac hcb =>
    h.2 (c := ofRight ⟨c, (bot_le.trans_lt hac).ne'⟩)
      (ofRight_lt_ofRight.2 hac) (ofRight_lt_ofRight.2 hcb)⟩

/-- If `ofRight b` covers `ofLeft a` in `P * Q`, then `1̂` covers `a` in `P` and `b` covers `0̂`
in `Q`. -/
theorem covBy_top_and_bot_covBy {a : {x : β // x ≠ ⊤}} {b : {y : γ // y ≠ ⊥}}
    (h : (ofLeft a : posetJoin β γ) ⋖ ofRight b) :
    (a : β) ⋖ ⊤ ∧ (⊥ : γ) ⋖ b :=
  ⟨⟨lt_top_iff_ne_top.2 a.2, fun c hac hct =>
    h.2 (c := ofLeft ⟨c, hct.ne⟩) (ofLeft_lt_ofLeft.2 hac) (ofLeft_lt_ofRight _ _)⟩,
   ⟨bot_lt_iff_ne_bot.2 b.2, fun c hbc hcb =>
    h.2 (c := ofRight ⟨c, hbc.ne'⟩) (ofLeft_lt_ofRight _ _) (ofRight_lt_ofRight.2 hcb)⟩⟩

/-- No element of `P - {1̂}` covers an element of `Q - {0̂}` in `P * Q`. -/
theorem not_ofRight_covBy_ofLeft {a : {y : γ // y ≠ ⊥}} {b : {x : β // x ≠ ⊤}} :
    ¬ (ofRight a : posetJoin β γ) ⋖ ofLeft b :=
  fun h => not_ofRight_le_ofLeft a b h.1.le

variable [Nontrivial β] [Nontrivial γ]

/-- The bottom element of `P * Q` is the image of `0̂ ∈ P`. -/
theorem bot_eq_ofLeft : (⊥ : posetJoin β γ) = ofLeft ⟨⊥, bot_ne_top⟩ := rfl

/-- The top element of `P * Q` is the image of `1̂ ∈ Q`. -/
theorem top_eq_ofRight : (⊤ : posetJoin β γ) = ofRight ⟨⊤, top_ne_bot⟩ := rfl

/-- For finite graded `P, Q` with `0̂, 1̂` of ranks `p, q`, the join `P * Q` is graded of rank
`p + q - 1`, with rank `ρ_P(x)` at `x ∈ P - {1̂}` and `p - 1 + ρ_Q(y)` at `y ∈ Q - {0̂}`. -/
theorem isGradedOfRank_and_posetRank [Finite β] [Finite γ] {p q : ℕ}
    (hβ : IsGradedOfRank β p) (hγ : IsGradedOfRank γ q) :
    IsGradedOfRank (posetJoin β γ) (p + q - 1) ∧
      (∀ a, posetRank (ofLeft a : posetJoin β γ) = posetRank (a : β)) ∧
      ∀ b, posetRank (ofRight b : posetJoin β γ) = p - 1 + posetRank (b : γ) := by
  have : Finite (posetJoin β γ) :=
    inferInstanceAs (Finite ({x : β // x ≠ ⊤} ⊕ {y : γ // y ≠ ⊥}))
  have : Nonempty (posetJoin β γ) := ⟨⊥⟩
  obtain ⟨-, hgβ, hmaxβ⟩ := isGradedOfRank_iff.1 hβ
  obtain ⟨-, -, hmaxγ⟩ := isGradedOfRank_iff.1 hγ
  have hpβ : posetRank (⊤ : β) = p := hmaxβ ⊤ isMax_top
  have hqγ : posetRank (⊤ : γ) = q := hmaxγ ⊤ isMax_top
  have hp : 1 ≤ p := by
    have := hgβ.posetRank_strictMono (bot_lt_top : (⊥ : β) < ⊤)
    omega
  have hcovβ := (posetRank_spec_of_isGradedOfRank hβ).2.1
  have hcovγ := (posetRank_spec_of_isGradedOfRank hγ).2.1
  have h0β : posetRank (⊥ : β) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  have h0γ : posetRank (⊥ : γ) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  let ρ : posetJoin β γ → ℕ := fun z =>
    Sum.elim (fun a : {x : β // x ≠ ⊤} => posetRank (a : β))
      (fun b : {y : γ // y ≠ ⊥} => p - 1 + posetRank (b : γ))
      (ofLex (α := {x : β // x ≠ ⊤} ⊕ {y : γ // y ≠ ⊥}) z)
  suffices H : IsGradedOfRank (posetJoin β γ) (p + q - 1) ∧ ∀ s, posetRank s = ρ s from
    ⟨H.1, fun a => H.2 (ofLeft a), fun b => H.2 (ofRight b)⟩
  refine isGradedOfRank_of_rankFn ρ (fun s hs => ?_) (fun s t hst => ?_) (fun s hs => ?_)
  · rw [hs.eq_bot]
    exact h0β
  · induction s using induction_on with
    | left a =>
      induction t using induction_on with
      | left b => exact hcovβ _ _ (covBy_of_ofLeft_covBy hst)
      | right b =>
        obtain ⟨h1, h2⟩ := covBy_top_and_bot_covBy hst
        have h3 := hcovβ _ _ h1
        have h4 := hcovγ _ _ h2
        change p - 1 + posetRank (b : γ) = posetRank (a : β) + 1
        omega
    | right a =>
      induction t using induction_on with
      | left b => exact absurd hst not_ofRight_covBy_ofLeft
      | right b =>
        have h3 := hcovγ _ _ (covBy_of_ofRight_covBy hst)
        change p - 1 + posetRank (b : γ) = p - 1 + posetRank (a : γ) + 1
        omega
  · rw [hs.eq_top]
    change p - 1 + posetRank (⊤ : γ) = p + q - 1
    omega

/-- For finite graded `P, Q` with `0̂, 1̂`, the rank of `x ∈ P - {1̂}` in `P * Q` is `ρ_P(x)`. -/
theorem posetRank_ofLeft [Finite β] [Finite γ] {p q : ℕ} (hβ : IsGradedOfRank β p)
    (hγ : IsGradedOfRank γ q) (a : {x : β // x ≠ ⊤}) :
    posetRank (ofLeft a : posetJoin β γ) = posetRank (a : β) :=
  (isGradedOfRank_and_posetRank hβ hγ).2.1 a

/-- For finite graded `P, Q` with `0̂, 1̂` and `P` of rank `p`, the rank of `y ∈ Q - {0̂}` in
`P * Q` is `p - 1 + ρ_Q(y)`. -/
theorem posetRank_ofRight [Finite β] [Finite γ] {p q : ℕ} (hβ : IsGradedOfRank β p)
    (hγ : IsGradedOfRank γ q) (b : {y : γ // y ≠ ⊥}) :
    posetRank (ofRight b : posetJoin β γ) = p - 1 + posetRank (b : γ) :=
  (isGradedOfRank_and_posetRank hβ hγ).2.2 b

omit [Nontrivial β] [Nontrivial γ] in
/-- A sum over the join `P * Q` splits as a sum over `P - {1̂}` and a sum over `Q - {0̂}`. -/
theorem sum_eq_sum_add_sum [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {M : Type*} [AddCommMonoid M] (F : posetJoin β γ → M) :
    ∑ z, F z = ∑ a : {x : β // x ≠ ⊤}, F (ofLeft a) + ∑ b : {y : γ // y ≠ ⊥}, F (ofRight b) :=
  Fintype.sum_sum_type _

end posetJoin

/-- A sum over `P - {1̂}` is the sum over `P` minus the term at `1̂`. -/
theorem sum_subtype_ne_top [Fintype β] [DecidableEq β] {M : Type*} [AddCommGroup M]
    (g : β → M) : ∑ a : {x : β // x ≠ ⊤}, g a = ∑ x, g x - g ⊤ := by
  rw [← Finset.sum_erase_eq_sub (mem_univ ⊤)]
  exact (Finset.sum_subtype _ (fun x => by simp) g).symm

/-- A sum over `Q - {0̂}` is the sum over `Q` minus the term at `0̂`. -/
theorem sum_subtype_ne_bot [Fintype γ] [DecidableEq γ] {M : Type*} [AddCommGroup M]
    (g : γ → M) : ∑ a : {y : γ // y ≠ ⊥}, g a = ∑ y, g y - g ⊥ := by
  rw [← Finset.sum_erase_eq_sub (mem_univ ⊥)]
  exact (Finset.sum_subtype _ (fun x => by simp) g).symm

end Join

open Classical in
/-- A sum over an interval of a finite poset, as a sum of an indicator over the poset. -/
theorem sum_Icc_eq_sum_ite {δ M : Type*} [PartialOrder δ] [Fintype δ] [LocallyFiniteOrder δ]
    [AddCommMonoid M] (s t : δ) (f : δ → M) :
    ∑ u ∈ Icc s t, f u = ∑ u, if s ≤ u ∧ u ≤ t then f u else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp

/-! ### Splitting sets of ranks -/

section Split

/-- A set of ranks `S₁ ∪ (S₂ + k)`, with `S₁ ⊆ [0, k]` and `S₂ ⊆ [1, ∞)`, determines `S₁`. -/
theorem filter_le_union_image_add {S₁ S₂ : Finset ℕ} {k : ℕ} (h₁ : ∀ x ∈ S₁, x ≤ k)
    (h₂ : ∀ x ∈ S₂, 1 ≤ x) : (S₁ ∪ S₂.image (· + k)).filter (· ≤ k) = S₁ := by
  ext x
  simp only [mem_filter, mem_union, mem_image]
  constructor
  · rintro ⟨h | ⟨y, hy, rfl⟩, hx⟩
    · exact h
    · have := h₂ y hy
      omega
  · exact fun h => ⟨Or.inl h, h₁ x h⟩

/-- A set of ranks `S₁ ∪ (S₂ + k)`, with `S₁ ⊆ [0, k]` and `S₂ ⊆ [1, ∞)`, determines `S₂`. -/
theorem image_sub_filter_lt_union_image_add {S₁ S₂ : Finset ℕ} {k : ℕ} (h₁ : ∀ x ∈ S₁, x ≤ k)
    (h₂ : ∀ x ∈ S₂, 1 ≤ x) :
    ((S₁ ∪ S₂.image (· + k)).filter (k < ·)).image (· - k) = S₂ := by
  ext x
  simp only [mem_image, mem_filter, mem_union]
  constructor
  · rintro ⟨y, ⟨h | ⟨z, hz, rfl⟩, hy⟩, rfl⟩
    · have := h₁ y h
      omega
    · simpa using hz
  · intro hx
    have := h₂ x hx
    exact ⟨x + k, ⟨Or.inr ⟨x, hx, rfl⟩, by omega⟩, by omega⟩

/-- For `S₁ ⊆ [0, k]` and `S₂ ⊆ [1, ∞)`, the set `S₁ ∪ (S₂ + k)` has `#S₁ + #S₂` elements. -/
theorem card_union_image_add {S₁ S₂ : Finset ℕ} {k : ℕ} (h₁ : ∀ x ∈ S₁, x ≤ k)
    (h₂ : ∀ x ∈ S₂, 1 ≤ x) : #(S₁ ∪ S₂.image (· + k)) = #S₁ + #S₂ := by
  rw [card_union_of_disjoint, card_image_of_injective _ (add_left_injective k)]
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
  have := h₁ _ hx
  have := h₂ y hy
  omega

/-- Every set of naturals is recovered from its part `≤ k` and its shifted part `> k`. -/
theorem filter_le_union_image_image_sub_filter_lt (S : Finset ℕ) (k : ℕ) :
    S.filter (· ≤ k) ∪ ((S.filter (k < ·)).image (· - k)).image (· + k) = S := by
  ext x
  simp only [mem_union, mem_filter, mem_image]
  constructor
  · rintro (⟨h, -⟩ | ⟨y, ⟨z, ⟨hz, hzk⟩, rfl⟩, rfl⟩)
    · exact h
    · rwa [Nat.sub_add_cancel hzk.le]
  · intro hx
    by_cases hxk : x ≤ k
    · exact Or.inl ⟨hx, hxk⟩
    · exact Or.inr ⟨x - k, ⟨x, ⟨hx, by omega⟩, rfl⟩, by omega⟩

/-- For `A ⊆ [0, k]` and `B ⊆ [1, ∞)`, a sum over subsets of `A ∪ (B + k)` is the double sum
over `S₁ ⊆ A`, `S₂ ⊆ B` of the summand at `S₁ ∪ (S₂ + k)`. -/
theorem sum_powerset_union_image_add {M : Type*} [AddCommMonoid M] {A B : Finset ℕ} {k : ℕ}
    (hA : ∀ x ∈ A, x ≤ k) (hB : ∀ x ∈ B, 1 ≤ x) (f : Finset ℕ → M) :
    ∑ S ∈ (A ∪ B.image (· + k)).powerset, f S =
      ∑ S₁ ∈ A.powerset, ∑ S₂ ∈ B.powerset, f (S₁ ∪ S₂.image (· + k)) := by
  rw [← sum_product']
  refine sum_nbij' (fun S => (S.filter (· ≤ k), (S.filter (k < ·)).image (· - k)))
    (fun x => x.1 ∪ x.2.image (· + k)) (fun S hS => ?_) (fun x hx => ?_) (fun S hS => ?_)
    (fun x hx => ?_) (fun S hS => ?_)
  · rw [mem_powerset] at hS
    simp only [mem_product, mem_powerset]
    constructor
    · intro x hx
      obtain ⟨hxS, hxk⟩ := mem_filter.1 hx
      rcases (mem_union.1 (hS hxS)).imp_right mem_image.1 with h | ⟨y, hy, rfl⟩
      · exact h
      · have := hB y hy
        omega
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨hyS, hyk⟩ := mem_filter.1 hy
      rcases (mem_union.1 (hS hyS)).imp_right mem_image.1 with h | ⟨z, hz, rfl⟩
      · have := hA y h
        omega
      · simpa using hz
  · simp only [mem_product, mem_powerset] at hx
    rw [mem_powerset]
    exact union_subset_union hx.1 (image_subset_image hx.2)
  · exact filter_le_union_image_image_sub_filter_lt S k
  · simp only [mem_product, mem_powerset] at hx
    have hA' : ∀ y ∈ x.1, y ≤ k := fun y hy => hA y (hx.1 hy)
    have hB' : ∀ y ∈ x.2, 1 ≤ y := fun y hy => hB y (hx.2 hy)
    rw [filter_le_union_image_add hA' hB', image_sub_filter_lt_union_image_add hA' hB']
  · exact congrArg f (filter_le_union_image_image_sub_filter_lt S k).symm

/-- The characteristic monomial of `S₁ ∪ (S₂ + (p - 1))` in rank `p + q - 1` is the product of
those of `S₁` in rank `p` and `S₂` in rank `q`. -/
theorem charMonomial_union_image_add {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {S₁ S₂ : Finset ℕ}
    (h₁ : ∀ x ∈ S₁, x ≤ p - 1) (h₂ : ∀ x ∈ S₂, 1 ≤ x) :
    charMonomial (p + q - 1) (S₁ ∪ S₂.image (· + (p - 1))) =
      charMonomial p S₁ * charMonomial q S₂ := by
  unfold charMonomial
  have hsplit : List.range' 1 (p + q - 1 - 1) =
      List.range' 1 (p - 1) ++ (List.range' 1 (q - 1)).map ((p - 1) + ·) := by
    have h : List.range' 1 (p - 1) ++ List.range' (1 + 1 * (p - 1)) (q - 1) =
        List.range' 1 (p - 1 + (q - 1)) := List.range'_append
    rw [List.map_add_range', show p - 1 + 1 = 1 + 1 * (p - 1) by omega, h]
    congr 1
    omega
  rw [hsplit, List.map_append, List.prod_append, List.map_map]
  congr 2
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range'_1] at hi
    congr 2
    refine propext ⟨fun h => ?_, fun h => mem_union_left _ h⟩
    rcases (mem_union.1 h).imp_right mem_image.1 with h | ⟨y, hy, hyi⟩
    · exact h
    · have := h₂ y hy
      omega
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range'_1] at hi
    simp only [Function.comp_apply]
    congr 2
    refine propext ⟨fun h => ?_, fun h => mem_union_right _ (mem_image.2 ⟨i, h, by omega⟩)⟩
    rcases (mem_union.1 h).imp_right mem_image.1 with h | ⟨y, hy, hyi⟩
    · have := h₁ _ h
      omega
    · rwa [show i = y by omega]

end Split

/-! ### Flag vectors of the join -/

section JoinFlag

variable {β γ : Type*} [PartialOrder β] [PartialOrder γ] [BoundedOrder β] [BoundedOrder γ]
  [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ] [Nontrivial β] [Nontrivial γ]

namespace posetJoin

/-- An element of `P - {1̂}` is rank-selected by `S₁` in `P` iff it is rank-selected by
`S₁ ∪ (S₂ + (p - 1))` in the join. -/
theorem mem_rankSelected_ofLeft_iff {p q : ℕ} (hβ : IsGradedOfRank β p)
    (hγ : IsGradedOfRank γ q) {S₁ S₂ : Finset ℕ} (h₁ : ∀ x ∈ S₁, x ≤ p - 1)
    (h₂ : ∀ x ∈ S₂, 1 ≤ x) (x : β) :
    x ∈ rankSelected β S₁ ↔ ∃ hx : x ≠ ⊤, (ofLeft ⟨x, hx⟩ : posetJoin β γ) ∈
      rankSelected (posetJoin β γ) (S₁ ∪ S₂.image (· + (p - 1))) := by
  obtain ⟨-, hgβ, hmaxβ⟩ := isGradedOfRank_iff.1 hβ
  have htop : posetRank (⊤ : β) = p := hmaxβ ⊤ isMax_top
  have hlt : ∀ x : β, x ≠ ⊤ → posetRank x < p := fun x hx =>
    htop ▸ hgβ.posetRank_strictMono (lt_top_iff_ne_top.2 hx)
  have hp : 1 ≤ p := by
    have := hlt ⊥ bot_ne_top
    omega
  simp only [mem_rankSelected_iff, posetRank_ofLeft hβ hγ]
  constructor
  · intro hx
    refine ⟨fun h => ?_, mem_union_left _ hx⟩
    rw [h, htop] at hx
    have := h₁ _ hx
    omega
  · rintro ⟨hne, h⟩
    rcases (mem_union.1 h).imp_right mem_image.1 with h | ⟨y, hy, hyx⟩
    · exact h
    · have := hlt x hne
      have := h₂ y hy
      omega

/-- An element of `Q - {0̂}` is rank-selected by `S₂` in `Q` iff it is rank-selected by
`S₁ ∪ (S₂ + (p - 1))` in the join. -/
theorem mem_rankSelected_ofRight_iff {p q : ℕ} (hβ : IsGradedOfRank β p)
    (hγ : IsGradedOfRank γ q) {S₁ S₂ : Finset ℕ} (h₁ : ∀ x ∈ S₁, x ≤ p - 1)
    (h₂ : ∀ x ∈ S₂, 1 ≤ x) (y : γ) :
    y ∈ rankSelected γ S₂ ↔ ∃ hy : y ≠ ⊥, (ofRight ⟨y, hy⟩ : posetJoin β γ) ∈
      rankSelected (posetJoin β γ) (S₁ ∪ S₂.image (· + (p - 1))) := by
  obtain ⟨-, hgβ, hmaxβ⟩ := isGradedOfRank_iff.1 hβ
  obtain ⟨-, hgγ, -⟩ := isGradedOfRank_iff.1 hγ
  have hp : 1 ≤ p := by
    have := hgβ.posetRank_strictMono (bot_lt_top : (⊥ : β) < ⊤)
    have := hmaxβ ⊤ isMax_top
    omega
  have h0 : posetRank (⊥ : γ) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  have hpos : ∀ y : γ, y ≠ ⊥ → 1 ≤ posetRank y := fun y hy => by
    have := hgγ.posetRank_strictMono (bot_lt_iff_ne_bot.2 hy)
    omega
  simp only [mem_rankSelected_iff, posetRank_ofRight hβ hγ]
  constructor
  · intro hy
    have := h₂ _ hy
    refine ⟨fun h => ?_, mem_union_right _ (mem_image.2 ⟨_, hy, by omega⟩)⟩
    rw [h, h0] at this
    omega
  · rintro ⟨hne, h⟩
    rcases (mem_union.1 h).imp_right mem_image.1 with h | ⟨z, hz, hzy⟩
    · have := h₁ _ h
      have := hpos y hne
      omega
    · rwa [show posetRank y = z by omega]

/-- The flag `f`-vector of a join: for `S₁ ⊆ [0, p - 1]` and `S₂ ⊆ [1, ∞)`,
`α_{P * Q}(S₁ ∪ (S₂ + (p - 1))) = α_P(S₁) α_Q(S₂)`. -/
theorem flagF_union_image_add {p q : ℕ} (hβ : IsGradedOfRank β p) (hγ : IsGradedOfRank γ q)
    {S₁ S₂ : Finset ℕ} (h₁ : ∀ x ∈ S₁, x ≤ p - 1) (h₂ : ∀ x ∈ S₂, 1 ≤ x) :
    flagF (posetJoin β γ) (S₁ ∪ S₂.image (· + (p - 1))) = flagF β S₁ * flagF γ S₂ := by
  set S := S₁ ∪ S₂.image (· + (p - 1))
  let P : posetJoin β γ → Prop := fun z => z ∈ rankSelected (posetJoin β γ) S
  unfold flagF
  refine (numMaxChains_congr (X := ↥(rankSelected (posetJoin β γ) S))
    (lexSubtypeOrderIso {x : β // x ≠ ⊤} {y : γ // y ≠ ⊥} P)).trans ?_
  rw [numMaxChains_lex]
  congr 1
  · exact numMaxChains_congr (subtypeSubtypeOrderIso fun x =>
      mem_rankSelected_ofLeft_iff hβ hγ h₁ h₂ x)
  · exact numMaxChains_congr (subtypeSubtypeOrderIso fun y =>
      mem_rankSelected_ofRight_iff hβ hγ h₁ h₂ y)

/-- The flag `h`-vector of a join: for `S₁ ⊆ [0, p - 1]` and `S₂ ⊆ [1, ∞)`,
`β_{P * Q}(S₁ ∪ (S₂ + (p - 1))) = β_P(S₁) β_Q(S₂)`. -/
theorem flagH_union_image_add {p q : ℕ} (hβ : IsGradedOfRank β p) (hγ : IsGradedOfRank γ q)
    {S₁ S₂ : Finset ℕ} (h₁ : ∀ x ∈ S₁, x ≤ p - 1) (h₂ : ∀ x ∈ S₂, 1 ≤ x) :
    flagH (posetJoin β γ) (S₁ ∪ S₂.image (· + (p - 1))) = flagH β S₁ * flagH γ S₂ := by
  unfold flagH
  rw [sum_powerset_union_image_add h₁ h₂, sum_mul_sum]
  refine sum_congr rfl fun T₁ hT₁ => sum_congr rfl fun T₂ hT₂ => ?_
  rw [mem_powerset] at hT₁ hT₂
  have h₁' : ∀ x ∈ T₁, x ≤ p - 1 := fun x hx => h₁ x (hT₁ hx)
  have h₂' : ∀ x ∈ T₂, 1 ≤ x := fun x hx => h₂ x (hT₂ hx)
  have := card_le_card hT₁
  have := card_le_card hT₂
  rw [flagF_union_image_add hβ hγ h₁' h₂',
    card_sdiff_of_subset (union_subset_union hT₁ (image_subset_image hT₂)),
    card_union_image_add h₁ h₂, card_union_image_add h₁' h₂', card_sdiff_of_subset hT₁,
    card_sdiff_of_subset hT₂, show #S₁ + #S₂ - (#T₁ + #T₂) = (#S₁ - #T₁) + (#S₂ - #T₂) by omega,
    pow_add]
  push_cast
  ring

end posetJoin

end JoinFlag

end EnumerativeCombinatorics
