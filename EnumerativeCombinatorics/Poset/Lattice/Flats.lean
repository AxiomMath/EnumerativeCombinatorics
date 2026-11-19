/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Lattice.Basic

/-!
# The lattice of flats of a finite set of vectors (Section 3.3)

For a finite subset `S` of a vector space `V` over a division ring `K`, the lattice `L(S)` of the
sets `S ∩ W`, `W` a linear subspace of `V`, ordered by inclusion (p. 288 of Stanley,
*Enumerative Combinatorics* Vol. 1), and the statement that it is a geometric lattice.

The lattice `Flats K S`, with meet `T ∩ T'` and join `S ∩ span (T ∪ T')`, is in
`EnumerativeCombinatorics.Definitions`.

## Main results

* `Flats.coe_eq_inter_span`: a flat `T` is `S ∩ span T`.
* `Flats.finite_and_exists_isLUB_isGLB`: `L(S)` is a finite lattice.
* `Flats.finrank_span_of_covBy`: covers raise the dimension of the span by one.
* `Flats.isGradedOfRank_flats`, `Flats.posetRank_eq_finrank_span`: `L(S)` is graded of rank
  `dim ⟨S⟩`, and the rank of a flat is the dimension of its span.
* `isGeometricLattice_flats`: `L(S)` is a geometric lattice.
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

namespace Flats

variable {K} {S : Finset V}

/-- Two flats are equal if they have the same underlying set. -/
@[ext]
theorem ext {T T' : Flats K S} (h : (T : Finset V) = T') : T = T' := Subtype.ext h

/-- The order on flats is inclusion of the underlying sets. -/
@[simp]
theorem coe_le_coe {T T' : Flats K S} : (T : Finset V) ≤ T' ↔ T ≤ T' := Iff.rfl

/-- A flat is cut out by its span (p. 288): `T = S ∩ ⟨T⟩` for every `T ∈ L(S)`. -/
@[enumerative_combinatorics "lem_3_3_p288_flats_closure"]
theorem coe_eq_inter_span (T : Flats K S) :
    ((T : Finset V) : Set V) = (S : Set V) ∩ (Submodule.span K ((T : Finset V) : Set V) : Set V) :=
  have h := (exists_eq_inter_iff (T : Finset V)).1 T.2
  Set.Subset.antisymm (fun _ hx => ⟨h.1 hx, Submodule.subset_span hx⟩) h.2

/-- The meet of two flats is their intersection. -/
@[simp]
theorem coe_inf [DecidableEq V] (T T' : Flats K S) :
    ((T ⊓ T' : Flats K S) : Finset V) = (T : Finset V) ∩ T' := by
  ext x
  exact (@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)) _ _ _).trans
    Finset.mem_inter.symm

/-- The join of two flats is the closure of their union. -/
theorem sup_eq_closure (T T' : Flats K S) : T ⊔ T' = closure S ((T : Set V) ∪ T') := rfl

/-- A vector lies in the join `T ⊔ T'` if and only if it lies in `S` and in the span of
`T ∪ T'`. -/
@[simp]
theorem mem_sup {T T' : Flats K S} {x : V} :
    x ∈ ((T ⊔ T' : Flats K S) : Finset V) ↔
      x ∈ S ∧ x ∈ Submodule.span K ((T : Set V) ∪ T') :=
  mem_closure

/-- The ground set `S` is the greatest flat. -/
instance instOrderTop : OrderTop (Flats K S) where
  top := ⟨S, ⊤, by simp⟩
  le_top T := T.subset_ground

/-- The greatest flat is `S`. -/
@[simp]
theorem coe_top : ((⊤ : Flats K S) : Finset V) = S := rfl

/-- A vector lies in the least flat iff it lies in `S` and is zero. -/
@[simp]
theorem mem_bot {x : V} : x ∈ ((⊥ : Flats K S) : Finset V) ↔ x ∈ S ∧ x = 0 := by
  change x ∈ (closure S ∅ : Finset V) ↔ _
  simp

/-- The flats of `S` form a bounded order. -/
noncomputable instance instBoundedOrder : BoundedOrder (Flats K S) where

/-- There are finitely many flats of `S`. -/
instance instFinite : Finite (Flats K S) :=
  Finite.of_injective (fun T : Flats K S => (⟨T, Finset.mem_powerset.2 T.subset_ground⟩ :
    S.powerset)) fun _ _ h => Flats.ext (by simpa using congrArg Subtype.val h)

/-- The flats of `S` form a finite type. -/
noncomputable instance instFintype : Fintype (Flats K S) := Fintype.ofFinite _

/-- **`L(S)` is a finite lattice** (p. 288): the poset `L(S)` is finite, and any two flats have
a least upper bound and a greatest lower bound. -/
@[enumerative_combinatorics "lem_3_3_p288_flats_lattice"]
theorem finite_and_exists_isLUB_isGLB :
    Finite (Flats K S) ∧
      ∀ T T' : Flats K S, (∃ U, IsLUB {T, T'} U) ∧ ∃ U, IsGLB {T, T'} U :=
  ⟨inferInstance, fun T T' => ⟨⟨T ⊔ T', isLUB_pair⟩, ⟨T ⊓ T', isGLB_pair⟩⟩⟩

/-- Adjoining a vector outside the span raises the dimension of a finite span by one. -/
theorem finrank_span_insert_of_notMem_span {A : Set V} (hA : A.Finite) {x : V}
    (hx : x ∉ Submodule.span K A) :
    Module.finrank K (Submodule.span K (insert x A)) =
      Module.finrank K (Submodule.span K A) + 1 := by
  have := FiniteDimensional.span_of_finite K hA
  have hx0 : x ≠ 0 := fun h => hx (h ▸ Submodule.zero_mem _)
  have hdisj : Disjoint (K ∙ x) (Submodule.span K A) :=
    (Submodule.disjoint_span_singleton.2 fun h => absurd h hx).symm
  have := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ x) (Submodule.span K A)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx0] at this
  rw [Submodule.span_insert, this, add_comm]

/-- An element of `S` outside a flat `T` is outside the span of `T`. -/
theorem notMem_span_of_notMem {T : Flats K S} {x : V} (hxS : x ∈ S)
    (hxT : x ∉ (T : Finset V)) : x ∉ Submodule.span K ((T : Finset V) : Set V) := fun h =>
  hxT (((exists_eq_inter_iff (T : Finset V)).1 T.2).2 ⟨hxS, h⟩)

/-- The flat `S ∩ ⟨T ∪ {x}⟩` generated by a flat `T` and a vector `x`. -/
noncomputable def adjoin (T : Flats K S) (x : V) : Flats K S :=
  closure S (insert x ((T : Finset V) : Set V))

/-- A flat is contained in the flat obtained by adjoining a vector of `S`. -/
theorem le_adjoin (T : Flats K S) {x : V} (hxS : x ∈ S) : T ≤ T.adjoin x :=
  fun _ hy => subset_closure (Set.insert_subset hxS T.subset_ground) (Set.mem_insert_of_mem _ hy)

/-- A vector of `S` lies in the flat obtained by adjoining it. -/
theorem mem_adjoin_self (T : Flats K S) {x : V} (hxS : x ∈ S) : x ∈ (T.adjoin x : Finset V) :=
  subset_closure (Set.insert_subset hxS T.subset_ground) (Set.mem_insert _ _)

/-- If `T ≤ U` and `x ∈ U`, then the flat obtained by adjoining `x` to `T` is contained in `U`. -/
theorem adjoin_le {T U : Flats K S} {x : V} (hTU : T ≤ U) (hx : x ∈ (U : Finset V)) :
    T.adjoin x ≤ U :=
  closure_le (Set.insert_subset hx hTU)

/-- The span of `T.adjoin x` is the span of `T ∪ {x}`, for `x ∈ S`. -/
theorem span_adjoin (T : Flats K S) {x : V} (hxS : x ∈ S) :
    Submodule.span K (((T.adjoin x : Flats K S) : Finset V) : Set V) =
      Submodule.span K (insert x ((T : Finset V) : Set V)) := by
  refine le_antisymm (Submodule.span_le.2 fun y hy => (mem_closure.1 hy).2) ?_
  exact Submodule.span_mono (subset_closure (Set.insert_subset hxS T.subset_ground))

/-- Adjoining a vector of `S` outside a flat gives a cover. -/
theorem covBy_adjoin {T : Flats K S} {x : V} (hxS : x ∈ S) (hxT : x ∉ (T : Finset V)) :
    T ⋖ T.adjoin x := by
  refine ⟨lt_of_le_of_ne (T.le_adjoin hxS) fun h => hxT (h ▸ T.mem_adjoin_self hxS), ?_⟩
  intro U hTU hU
  obtain ⟨y, hyU, hyT⟩ := Set.exists_of_ssubset (Finset.coe_ssubset.2 hTU)
  have hyS : y ∈ S := U.subset_ground hyU
  have hy : y ∈ Submodule.span K (insert x ((T : Finset V) : Set V)) :=
    (mem_closure.1 (hU.le hyU)).2
  have hxy := mem_span_insert_exchange hy (notMem_span_of_notMem hyS hyT)
  have hxU : x ∈ (U : Finset V) :=
    ((exists_eq_inter_iff (U : Finset V)).1 U.2).2
      ⟨hxS, Submodule.span_mono (Set.insert_subset hyU hTU.le) hxy⟩
  exact hU.not_ge (adjoin_le hTU.le hxU)

/-- A cover `T ⋖ T'` is obtained by adjoining to `T` any vector of `T' \ T`. -/
theorem eq_adjoin_of_covBy {T T' : Flats K S} (h : T ⋖ T') {x : V} (hxT' : x ∈ (T' : Finset V))
    (hxT : x ∉ (T : Finset V)) : T' = T.adjoin x := by
  have hle : T.adjoin x ≤ T' := adjoin_le h.le hxT'
  refine (h.eq_or_eq (T.le_adjoin (T'.subset_ground hxT')) hle).resolve_left ?_ |>.symm
  exact fun he => hxT (he ▸ T.mem_adjoin_self (T'.subset_ground hxT'))

/-- The dimension of the span of a flat obtained by adjoining a vector outside it. -/
theorem finrank_span_adjoin {T : Flats K S} {x : V} (hxS : x ∈ S) (hxT : x ∉ (T : Finset V)) :
    Module.finrank K (Submodule.span K (((T.adjoin x : Flats K S) : Finset V) : Set V)) =
      Module.finrank K (Submodule.span K ((T : Finset V) : Set V)) + 1 := by
  rw [span_adjoin T hxS]
  exact finrank_span_insert_of_notMem_span (Finset.finite_toSet _)
    (notMem_span_of_notMem hxS hxT)

/-- Covers of flats raise the dimension by one (p. 288): if `T ⋖ T'` in `L(S)`, then
`dim ⟨T'⟩ = dim ⟨T⟩ + 1`. -/
@[enumerative_combinatorics "lem_3_3_p288_flats_cover_dim"]
theorem finrank_span_of_covBy {T T' : Flats K S} (h : T ⋖ T') :
    Module.finrank K (Submodule.span K ((T' : Finset V) : Set V)) =
      Module.finrank K (Submodule.span K ((T : Finset V) : Set V)) + 1 := by
  obtain ⟨x, hxT', hxT⟩ := Set.exists_of_ssubset (Finset.coe_ssubset.2 h.lt)
  rw [eq_adjoin_of_covBy h hxT' hxT]
  exact finrank_span_adjoin (T'.subset_ground hxT') hxT

/-- The least flat spans the zero subspace. -/
theorem finrank_span_bot :
    Module.finrank K (Submodule.span K (((⊥ : Flats K S) : Finset V) : Set V)) = 0 := by
  rw [(Submodule.span_eq_bot).2 fun x hx => (mem_bot.1 hx).2, finrank_bot]

/-- **`L(S)` is graded** (p. 288) of rank `dim ⟨S⟩`. -/
@[enumerative_combinatorics "lem_3_3_p288_flats_graded"]
theorem isGradedOfRank_flats :
    IsGradedOfRank (Flats K S) (Module.finrank K (Submodule.span K (S : Set V))) :=
  isGradedOfRank_of_covBy (fun T : Flats K S => Module.finrank K
    (Submodule.span K ((T : Finset V) : Set V))) finrank_span_bot
    fun _ _ h => finrank_span_of_covBy h

/-- The rank of a flat (p. 288): `ρ(T) = dim ⟨T⟩` in `L(S)`. -/
@[enumerative_combinatorics "lem_3_3_p288_flats_rank"]
theorem posetRank_eq_finrank_span (T : Flats K S) :
    posetRank T = Module.finrank K (Submodule.span K ((T : Finset V) : Set V)) :=
  posetRank_eq_of_covBy (fun T : Flats K S => Module.finrank K
    (Submodule.span K ((T : Finset V) : Set V))) finrank_span_bot (Set.toFinite _)
    fun _ _ h _ => finrank_span_of_covBy h

/-- Semimodularity of `L(S)`: if `a ⊓ b ⋖ b`, then `a ⋖ a ⊔ b`. -/
theorem covBy_sup_of_inf_covBy_right {a b : Flats K S} (h : a ⊓ b ⋖ b) : a ⋖ a ⊔ b := by
  obtain ⟨x, hxb, hxab⟩ := Set.exists_of_ssubset (Finset.coe_ssubset.2 h.lt)
  have hxa : x ∉ (a : Finset V) := fun hxa => hxab (by
    classical
    simp only [Finset.mem_coe, coe_inf, Finset.mem_inter]
    exact ⟨hxa, hxb⟩)
  have hxS : x ∈ S := b.subset_ground hxb
  have hb := eq_adjoin_of_covBy h hxb hxab
  have : a ⊔ b = a.adjoin x := by
    refine le_antisymm (sup_le (a.le_adjoin hxS) ?_)
      (adjoin_le le_sup_left ((le_sup_right : b ≤ a ⊔ b) hxb))
    rw [hb]
    exact adjoin_le (inf_le_left.trans (a.le_adjoin hxS)) (a.mem_adjoin_self hxS)
  rw [this]
  exact covBy_adjoin hxS hxa

/-- A flat `T` is the least upper bound of the flats `⊥.adjoin x` for `x ∈ T \ ⊥`. -/
theorem isLUB_adjoin_bot (T : Flats K S) :
    IsLUB {A | ∃ x ∈ (T : Finset V), x ∉ ((⊥ : Flats K S) : Finset V) ∧
      A = (⊥ : Flats K S).adjoin x} T := by
  refine ⟨?_, fun U hU x hxT => ?_⟩
  · rintro _ ⟨x, hxT, -, rfl⟩
    exact adjoin_le bot_le hxT
  · by_cases hx : x ∈ ((⊥ : Flats K S) : Finset V)
    · exact bot_le (a := U) hx
    · exact hU ⟨x, hxT, hx, rfl⟩ ((⊥ : Flats K S).mem_adjoin_self (T.subset_ground hxT))

end Flats

/-- **`L(S)` is a geometric lattice** (p. 288, "a basic example of a geometric lattice"): for a
finite set `S` of vectors in a vector space over a division ring `K`, the lattice of the sets
`S ∩ W`, `W` a linear subspace, is semimodular and atomistic. -/
@[enumerative_combinatorics "lem_3_3_p288_flats_geometric"]
theorem isGeometricLattice_flats (S : Finset V) : IsGeometricLattice (Flats K S) where
  covBy_sup_of_inf_covBy_covBy _ h := Flats.covBy_sup_of_inf_covBy_right h
  isLUB_atoms T := ⟨_, T.isLUB_adjoin_bot, by
    rintro _ ⟨x, hxT, hx, rfl⟩
    exact bot_covBy_iff.1 (Flats.covBy_adjoin (T.subset_ground hxT) hx)⟩

end EnumerativeCombinatorics
