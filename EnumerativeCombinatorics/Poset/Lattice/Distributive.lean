/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Lattice.Basic

/-!
# Distributive lattices (Section 3.4)

The fundamental theorem for finite distributive lattices and its finitary version, the covers
and the rank function of `J(P)`, and Young's lattice, from Section 3.4 of Stanley, *Enumerative
Combinatorics* Vol. 1. Order ideals `J(P)` are Mathlib's `LowerSet α`, join-irreducibles are
`SupIrred`, and `J_f(P)` is `finiteLowerSets α`.

## Main statements

* `exists_distribLattice_iff`: the book's definition of a distributive lattice.
* `lowerSet_distrib_coe_sup_coe_inf_coe_bot`: `J(P)` is distributive, with `∨ = ∪`, `∧ = ∩`.
* `supIrred_iff_ne_bot_and_forall`: the book's definition of a join-irreducible element.
* `exists_finset_eq_supIrred_le_sup_eq`: every element is the join of the join-irreducibles
  below it.
* `exists_orderIso_lowerSet_supIrred`, `nonempty_orderIso_of_orderIso_lowerSet`: existence and
  uniqueness in the FTFDL (Theorem 3.4.1).
* `exists_orderIso_supIrred_lowerSet`: `P` is the poset of join-irreducibles of `J(P)`, and
  `nonempty_orderIso_lowerSet_iff`: `J(P) ≅ J(Q)` iff `P ≅ Q` (Proposition 3.4.2).
* `finite_Icc_finiteLowerSets`, `finiteLowerSets_finitary_representation`: Proposition 3.4.3.
* `covBy_iff_exists_minimal_insert`: the covers of an order ideal.
* `isGradedOfRank_lowerSet`, `posetRank_lowerSet`: Proposition 3.4.5.
* `youngLattice`, `youngDiagramOrderIso`: Young's lattice `Y = J_f(ℕ × ℕ)` and its identification
  with Mathlib's `YoungDiagram`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- A lattice is distributive (p. 290) iff both distributive laws (3.8) hold: Mathlib's
`DistribLattice`, whose defining field is one inequality, is the book's notion. -/
@[enumerative_combinatorics "def_3_4_p290_distributive"]
theorem exists_distribLattice_iff {L : Type*} [Lattice L] :
    (∃ D : DistribLattice L, D.toLattice = ‹Lattice L›) ↔
      (∀ s t u : L, s ⊔ t ⊓ u = (s ⊔ t) ⊓ (s ⊔ u)) ∧
        ∀ s t u : L, s ⊓ (t ⊔ u) = s ⊓ t ⊔ s ⊓ u := by
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨fun _ _ _ => sup_inf_left _ _ _, fun _ _ _ => inf_sup_left _ _ _⟩
  · rintro ⟨-, h⟩
    exact ⟨DistribLattice.ofInfSupLe fun a b c => (h a b c).le, rfl⟩

/-- `J(P)` is a distributive lattice (p. 290), with `I ∨ I' = I ∪ I'`, `I ∧ I' = I ∩ I'` and
`0̂ = ∅`. The lattice is Mathlib's `LowerSet.completelyDistribLattice`. -/
@[enumerative_combinatorics "lem_3_4_p290_JP_distrib"]
theorem lowerSet_distrib_coe_sup_coe_inf_coe_bot :
    (∀ I I' I'' : LowerSet α, I ⊔ I' ⊓ I'' = (I ⊔ I') ⊓ (I ⊔ I'')) ∧
      (∀ I I' I'' : LowerSet α, I ⊓ (I' ⊔ I'') = I ⊓ I' ⊔ I ⊓ I'') ∧
      (∀ I I' : LowerSet α, ((I ⊔ I' : LowerSet α) : Set α) = (I : Set α) ∪ I') ∧
      (∀ I I' : LowerSet α, ((I ⊓ I' : LowerSet α) : Set α) = (I : Set α) ∩ I') ∧
      ((⊥ : LowerSet α) : Set α) = ∅ :=
  ⟨fun _ _ _ => sup_inf_left _ _ _, fun _ _ _ => inf_sup_left _ _ _, LowerSet.coe_sup,
    LowerSet.coe_inf, LowerSet.coe_bot⟩

/-- In a lattice with `0̂`, `s` is join-irreducible (p. 290) iff `s ≠ 0̂` and `s` is not the join
of two elements strictly below it. -/
@[enumerative_combinatorics "def_3_4_p290_join_irreducible"]
theorem supIrred_iff_ne_bot_and_forall {L : Type*} [Lattice L] [OrderBot L] {s : L} :
    SupIrred s ↔ s ≠ ⊥ ∧ ∀ t u : L, t < s → u < s → s ≠ t ⊔ u := by
  rw [SupIrred, isMin_iff_eq_bot]
  refine and_congr Iff.rfl ⟨fun h t u ht hu hs => ?_, fun h t u hs => ?_⟩
  · exact (h hs.symm).elim ht.ne hu.ne
  · by_contra! hne
    exact h t u (lt_of_le_of_ne (hs ▸ le_sup_left) hne.1)
      (lt_of_le_of_ne (hs ▸ le_sup_right) hne.2) hs.symm

/-- Every element is the join of the join-irreducibles below it (p. 290): in a lattice with `0̂`
whose principal order ideals are finite, `t` is the join of the finite set
`{s : s join-irreducible, s ≤ t}`. -/
@[enumerative_combinatorics "lem_3_4_p290_join_of_join_irreducibles"]
theorem exists_finset_eq_supIrred_le_sup_eq {L : Type*} [Lattice L] [OrderBot L]
    (h : ∀ t : L, (Set.Iic t).Finite) (t : L) :
    ∃ A : Finset L, (A : Set L) = {s | SupIrred s ∧ s ≤ t} ∧ A.sup id = t := by
  have : WellFoundedLT L := ⟨Subrelation.wf (fun {a b} (hab : a < b) =>
      (Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.2 hab) (h b) :
        (Set.Iic a).ncard < (Set.Iic b).ncard))
    (InvImage.wf (fun x => (Set.Iic x).ncard) wellFounded_lt)⟩
  have hfin : {s | SupIrred s ∧ s ≤ t}.Finite := (h t).subset fun _ hs => hs.2
  refine ⟨hfin.toFinset, by simp, le_antisymm (Finset.sup_le fun b hb => by simp_all) ?_⟩
  obtain ⟨S, hS, hirr⟩ := exists_supIrred_decomposition t
  calc t = S.sup id := hS.symm
    _ ≤ hfin.toFinset.sup id := Finset.sup_mono fun b hb => by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨hirr hb, hS ▸ Finset.le_sup (f := id) hb⟩

/-- Order isomorphisms of lattices preserve and reflect join-irreducibility. -/
theorem supIrred_orderIso_apply_iff {L M : Type*} [SemilatticeSup L] [SemilatticeSup M]
    (e : L ≃o M) {a : L} :
    SupIrred (e a) ↔ SupIrred a := by
  refine ⟨fun h => ⟨fun hm => h.1 (e.isMin_apply.2 hm), fun b c hbc => ?_⟩,
    fun h => ⟨fun hm => h.1 (e.isMin_apply.1 hm), fun b c hbc => ?_⟩⟩
  · simpa using h.2 (show e b ⊔ e c = e a by rw [← e.map_sup, hbc])
  · simpa [e.symm_apply_eq] using
      h.2 (show e.symm b ⊔ e.symm c = a by rw [← e.symm.map_sup, hbc, e.symm_apply_apply])

/-- For finite posets `P` and `Q`, an isomorphism `J(P) ≅ J(Q)` yields an isomorphism `P ≅ Q`. -/
theorem nonempty_orderIso_of_lowerSet_orderIso [Finite α] [Finite β]
    (e : LowerSet α ≃o LowerSet β) : Nonempty (α ≃o β) := by
  let f : {s : LowerSet α // SupIrred s} ≃o {s : LowerSet β // SupIrred s} :=
    { toEquiv := e.toEquiv.subtypeEquiv fun s => (supIrred_orderIso_apply_iff e).symm
      map_rel_iff' := fun {_ _} => e.le_iff_le }
  exact ⟨(OrderIso.supIrredLowerSet.trans f).trans OrderIso.supIrredLowerSet.symm⟩

/-- **Theorem 3.4.1** (FTFDL, existence, p. 290). A finite distributive lattice `L` with a `0̂` is
isomorphic to `J(P)`, `P` the subposet of its join-irreducibles, by `t ↦ {s ∈ P : s ≤ t}`. This is
Mathlib's `OrderIso.lowerSetSupIrred`. -/
@[enumerative_combinatorics "thm_3_4_1a"]
theorem exists_orderIso_lowerSet_supIrred {L : Type*} [DistribLattice L] [Finite L] [OrderBot L] :
    ∃ e : L ≃o LowerSet {a : L // SupIrred a},
      ∀ t : L, (e t : Set {a : L // SupIrred a}) = {s : {a : L // SupIrred a} | (s : L) ≤ t} := by
  classical
  have := Fintype.ofFinite L
  exact ⟨OrderIso.lowerSetSupIrred, fun _ => rfl⟩

/-- **Proposition 3.4.2** (first sentence, p. 290). For a finite poset `P`, `s ↦ Λ_s` is an
isomorphism from `P` onto the subposet of join-irreducibles of `J(P)`. This is Mathlib's
`OrderIso.supIrredLowerSet`. -/
@[enumerative_combinatorics "prop_3_4_2a"]
theorem exists_orderIso_supIrred_lowerSet [Finite α] :
    ∃ e : α ≃o {I : LowerSet α // SupIrred I}, ∀ s : α, (e s : LowerSet α) = LowerSet.Iic s :=
  ⟨OrderIso.supIrredLowerSet, fun _ => rfl⟩

/-- **Theorem 3.4.1** (FTFDL, uniqueness, p. 290). The finite poset `P` with `L ≅ J(P)` is unique
up to isomorphism. -/
@[enumerative_combinatorics "thm_3_4_1b"]
theorem nonempty_orderIso_of_orderIso_lowerSet {L : Type*} [PartialOrder L] [Finite α]
    [Finite β] (e₁ : L ≃o LowerSet α) (e₂ : L ≃o LowerSet β) : Nonempty (α ≃o β) :=
  nonempty_orderIso_of_lowerSet_orderIso (e₁.symm.trans e₂)

/-- **Proposition 3.4.2** (second sentence, p. 290). For finite posets `P` and `Q`,
`J(P) ≅ J(Q)` if and only if `P ≅ Q`. -/
@[enumerative_combinatorics "prop_3_4_2b"]
theorem nonempty_orderIso_lowerSet_iff [Finite α] [Finite β] :
    Nonempty (LowerSet α ≃o LowerSet β) ↔ Nonempty (α ≃o β) :=
  ⟨fun ⟨e⟩ => nonempty_orderIso_of_lowerSet_orderIso e, fun ⟨e⟩ => ⟨LowerSet.map e⟩⟩

/-- The empty order ideal is the `0̂` of `J_f(P)`. -/
instance instOrderBotFiniteLowerSets : OrderBot (finiteLowerSets α) where
  bot := ⟨⊥, show ((⊥ : LowerSet α) : Set α).Finite by simp⟩
  bot_le I := show (⊥ : LowerSet α) ≤ I from bot_le

/-- The bottom element of `finiteLowerSets α` is the empty lower set. -/
@[simp]
theorem coe_bot_finiteLowerSets : ((⊥ : finiteLowerSets α) : LowerSet α) = ⊥ := rfl

/-- **Proposition 3.4.3** (first sentence, p. 291). `J_f(P)` is a finitary distributive lattice:
it is distributive (`Sublattice.instDistribLatticeCoe`), has a `0̂` (the empty order ideal,
`instOrderBotFiniteLowerSets`), and is locally finite. The book's hypothesis that every
principal order ideal of `P` is finite is not needed. -/
@[enumerative_combinatorics "prop_3_4_3a"]
theorem finite_Icc_finiteLowerSets (I J : finiteLowerSets α) : (Set.Icc I J).Finite := by
  have : Set.Icc I J ⊆ (fun K : finiteLowerSets α => ((K : LowerSet α) : Set α)) ⁻¹'
      {S | S ⊆ ((J : LowerSet α) : Set α)} := fun K hK => hK.2
  exact Set.Finite.subset (Set.Finite.preimage
    (fun _ _ _ _ h => Subtype.ext (SetLike.coe_injective h)) (Set.Finite.finite_subsets J.2)) this

/-- **Proposition 3.4.3** (converse, p. 291). Let `L` be a finitary distributive lattice and `P`
its subposet of join-irreducibles. Then every principal order ideal of `P` is finite, and
`t ↦ I_t = {s ∈ P : s ≤ t}` is an isomorphism `L ≅ J_f(P)`. -/
@[enumerative_combinatorics "prop_3_4_3b"]
theorem finiteLowerSets_finitary_representation (L : Type*) [DistribLattice L] [OrderBot L]
    [LocallyFiniteOrder L] :
    (∀ t : {a : L // SupIrred a}, (Set.Iic t).Finite) ∧
      ∃ e : L ≃o finiteLowerSets {a : L // SupIrred a},
        ∀ t : L, (((e t : LowerSet {a : L // SupIrred a})) : Set {a : L // SupIrred a}) =
          {s : {a : L // SupIrred a} | (s : L) ≤ t} := by
  set f : L → finiteLowerSets {a : L // SupIrred a} := fun t =>
    ⟨⟨{s | (s : L) ≤ t}, fun _ _ hab hb => le_trans hab hb⟩,
      show {s : {a : L // SupIrred a} | (s : L) ≤ t}.Finite from
        (Set.finite_Iic t).preimage Subtype.val_injective.injOn⟩
  have hle : ∀ a b : L, f a ≤ f b ↔ a ≤ b := by
    intro a b
    refine ⟨fun hab => ?_, fun hab s hs => le_trans (show (s : L) ≤ a from hs) hab⟩
    obtain ⟨A, hA, hAa⟩ := exists_finset_eq_supIrred_le_sup_eq Set.finite_Iic a
    rw [← hAa]
    refine Finset.sup_le fun s hs => ?_
    have hs' : s ∈ (A : Set L) := hs
    rw [hA] at hs'
    exact (hab (show (⟨s, hs'.1⟩ : {a : L // SupIrred a}) ∈
      ((f a : LowerSet {a : L // SupIrred a}) : Set {a : L // SupIrred a}) from hs'.2) :)
  have hsurj : Function.Surjective f := by
    intro I
    have hI : ((I : LowerSet {a : L // SupIrred a}) : Set {a : L // SupIrred a}).Finite := I.2
    refine ⟨hI.toFinset.sup Subtype.val, Subtype.ext (SetLike.coe_injective ?_)⟩
    change {s : {a : L // SupIrred a} | (s : L) ≤ hI.toFinset.sup Subtype.val} = _
    ext s
    simp only [Set.mem_ofPred_eq]
    rw [s.2.supPrime.le_finset_sup]
    exact ⟨fun ⟨i, hi, hsi⟩ => (I : LowerSet _).lower (show s ≤ i from hsi)
      (hI.mem_toFinset.1 hi),
      fun hs => ⟨s, hI.mem_toFinset.2 hs, le_rfl⟩⟩
  exact ⟨fun t => (Set.finite_Iic (t : L)).preimage Subtype.val_injective.injOn |>.subset
    fun s hs => hs, RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hle) hsurj, fun _ => rfl⟩

/-- Along a cover `I ⋖ J` of order ideals, every `u ∈ J - I` generates `J` together with `I`. -/
theorem LowerSet.mem_or_le_of_covBy {I J : LowerSet α} (h : I ⋖ J) {u x : α} (huJ : u ∈ J)
    (huI : u ∉ I) (hxJ : x ∈ J) : x ∈ I ∨ x ≤ u := by
  by_contra hx
  rw [not_or] at hx
  refine h.2 (c := I ⊔ LowerSet.Iic u) ?_ ?_
  · refine lt_of_le_of_ne le_sup_left fun h => huI ?_
    rw [h]
    exact LowerSet.mem_sup_iff.2 (Or.inr (LowerSet.mem_Iic_iff.2 le_rfl))
  · refine lt_of_le_of_ne (sup_le h.1.le (LowerSet.Iic_le.2 huJ)) fun h => ?_
    rcases LowerSet.mem_sup_iff.1 (h ▸ hxJ : x ∈ I ⊔ LowerSet.Iic u) with h₁ | h₁
    · exact hx.1 h₁
    · exact hx.2 (LowerSet.mem_Iic_iff.1 h₁)

/-- The covers of an order ideal (p. 291): `I ⋖ J` in `J(P)` iff `J = I ∪ {t}` for some minimal
element `t` of `P - I`. -/
@[enumerative_combinatorics "lem_3_4_p291_covBy"]
theorem covBy_iff_exists_minimal_insert {I J : LowerSet α} :
    I ⋖ J ↔ ∃ t, Minimal (fun s => s ∉ I) t ∧ (J : Set α) = insert t (I : Set α) := by
  constructor
  · intro h
    obtain ⟨t, htJ, htI⟩ := Set.exists_of_ssubset (LowerSet.coe_ssubset_coe.2 h.1)
    refine ⟨t, ⟨htI, fun s hs hst => ?_⟩, ?_⟩
    · exact (LowerSet.mem_or_le_of_covBy h (J.lower hst htJ) hs htJ).resolve_left htI
    · ext x
      refine ⟨fun hxJ => ?_, fun hx => ?_⟩
      · by_cases hxI : x ∈ I
        · exact Or.inr hxI
        · exact Or.inl <| le_antisymm
            ((LowerSet.mem_or_le_of_covBy h htJ htI hxJ).resolve_left hxI)
            ((LowerSet.mem_or_le_of_covBy h hxJ hxI htJ).resolve_left htI)
      · rcases hx with rfl | hx
        · exact htJ
        · exact h.1.le hx
  · rintro ⟨t, ht, hJ⟩
    let f : LowerSet α ↪o Set α := OrderEmbedding.ofMapLEIff (fun s => (s : Set α))
      fun _ _ => LowerSet.coe_subset_coe
    exact CovBy.of_image f (Set.covBy_iff_exists_insert.2 ⟨t, ht.1, hJ.symm⟩)

/-- Along a cover `I ⋖ J` of order ideals with `I` finite, `#J = #I + 1`. -/
theorem ncard_coe_lowerSet_of_covBy {I J : LowerSet α} (h : I ⋖ J) (hI : (I : Set α).Finite) :
    (J : Set α).ncard = (I : Set α).ncard + 1 := by
  obtain ⟨t, ht, hJ⟩ := covBy_iff_exists_minimal_insert.1 h
  rw [hJ, Set.ncard_insert_of_notMem ht.1 hI]

/-- **Proposition 3.4.5** (first sentence, p. 291). If `P` has `n` elements, then `J(P)` is
graded of rank `n`. -/
@[enumerative_combinatorics "prop_3_4_5a"]
theorem isGradedOfRank_lowerSet [Finite α] {n : ℕ} (hn : Nat.card α = n) :
    IsGradedOfRank (LowerSet α) n := by
  simpa [Set.ncard_univ, hn] using
    isGradedOfRank_of_covBy (fun I : LowerSet α => (I : Set α).ncard) (by simp)
      fun _ _ hab => ncard_coe_lowerSet_of_covBy hab (Set.toFinite _)

/-- **Proposition 3.4.5** (second sentence, p. 291). The rank of an order ideal `I` is `#I`;
stated for every finite order ideal of an arbitrary poset. -/
@[enumerative_combinatorics "prop_3_4_5b"]
theorem posetRank_lowerSet {I : LowerSet α} (hI : (I : Set α).Finite) :
    posetRank I = Nat.card I := by
  rw [posetRank_eq_of_covBy (fun J : LowerSet α => (J : Set α).ncard) (by simp)
    ((hI.finite_subsets.preimage SetLike.coe_injective.injOn).subset
      fun J hJ => LowerSet.coe_subset_coe.2 hJ)
    fun a b hab hb => ncard_coe_lowerSet_of_covBy hab
      (hI.subset (LowerSet.coe_subset_coe.2 (hab.le.trans hb)))]
  exact (Nat.card_coe_set_eq _).symm

/-- **Young's lattice** `Y = J_f(ℕ × ℕ)` (Example 3.4.4(b), p. 291). -/
@[enumerative_combinatorics "def_3_4_p291_young_lattice"]
abbrev youngLattice : Type := finiteLowerSets (ℕ × ℕ)

/-- Mathlib's Young diagrams are the elements of Young's lattice: a Young diagram corresponds to
the finite order ideal of `ℕ × ℕ` formed by its cells. -/
@[enumerative_combinatorics "def_3_4_p291_young_diagram_iso"]
noncomputable def youngDiagramOrderIso : YoungDiagram ≃o youngLattice where
  toFun μ := ⟨⟨μ.cells, μ.isLowerSet⟩,
    show ((μ.cells : Set (ℕ × ℕ))).Finite from μ.cells.finite_toSet⟩
  invFun I :=
    { cells := (show ((I : LowerSet (ℕ × ℕ)) : Set (ℕ × ℕ)).Finite from I.2).toFinset
      isLowerSet := by
        simp [(I : LowerSet (ℕ × ℕ)).lower] }
  left_inv μ := by
    ext x
    simp
  right_inv I := by
    apply Subtype.ext
    apply SetLike.coe_injective
    simp
  map_rel_iff' {μ ν} := by
    change (μ.cells : Set (ℕ × ℕ)) ⊆ ν.cells ↔ μ ≤ ν
    rw [Finset.coe_subset, YoungDiagram.cells_subset_iff]

/-- The finite order ideal corresponding to a Young diagram `μ` has `μ.cells` as its underlying
set. -/
@[simp]
theorem coe_youngDiagramOrderIso (μ : YoungDiagram) :
    (((youngDiagramOrderIso μ : youngLattice) : LowerSet (ℕ × ℕ)) : Set (ℕ × ℕ)) = μ.cells :=
  rfl

end EnumerativeCombinatorics
