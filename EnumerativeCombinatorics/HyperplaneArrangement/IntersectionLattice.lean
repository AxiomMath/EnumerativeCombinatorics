/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.HyperplaneArrangement.Basic
public import EnumerativeCombinatorics.Poset.Lattice.Basic

/-!
# Intervals of the intersection poset are geometric lattices

The order-theoretic facts behind Proposition 3.11.2 of Stanley, *Enumerative Combinatorics*
Vol. 1: an elementary criterion for a finite poset to be a geometric lattice, stated through
joins, covers and atoms only (so that it passes along order isomorphisms), and its verification
for an interval `[s, t]` of the intersection poset `L(A)` of an arrangement.

## Main results

* `isGeometricPoset_of_orderIso_of_forall`: a finite poset order-isomorphic to a poset with a
  bottom element, binary joins, the semimodular covering property and every element the join of
  the atoms below it, is a geometric lattice.
* `Arrangement.exists_join_Icc`, `Arrangement.covBy_join`, `Arrangement.le_of_forall_atom`:
  these three properties for `[s, t] ⊆ L(A)`.

## Implementation notes

In `[s, t]` the join of two flats `u, w` is their intersection `u ∩ w`, and `w` covers `u` if and
only if `w ⊆ u` and `dim w + 1 = dim u`; the dimension is the rank function. Meets are not
constructed: a finite join-semilattice with a `0̂` is a lattice (Proposition 3.3.1).

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Module Finset

section Criterion

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- A finite poset with a bottom element `b`, binary joins, the semimodular covering property
and every element the join of the atoms below it is a geometric lattice. -/
theorem isGeometricPoset_of_forall [Finite α] (b : α) (hb : IsBot b)
    (hj : ∀ u w : α, ∃ j, u ≤ j ∧ w ≤ j ∧ ∀ v, u ≤ v → w ≤ v → j ≤ v)
    (hsm : ∀ u w m j : α, u ≠ w → m ⋖ u → m ⋖ w → u ≤ j → w ≤ j →
      (∀ v, u ≤ v → w ≤ v → j ≤ v) → u ⋖ j)
    (hat : ∀ x v : α, (∀ a, b ⋖ a → a ≤ x → a ≤ v) → x ≤ v) : IsGeometricPoset α := by
  have hJ : IsJoinSemilatticePoset α := fun u w => by
    obtain ⟨j, huj, hwj, hj'⟩ := hj u w
    refine ⟨j, ?_, fun v hv => hj' v (hv (by simp)) (hv (by simp))⟩
    rintro x (rfl | rfl)
    exacts [huj, hwj]
  have hL := isLatticePoset_of_finite_of_isJoinSemilatticePoset hJ ⟨b, hb⟩
  let : Lattice α := hL.toLattice
  let : OrderBot α := { bot := b, bot_le := hb }
  refine ⟨hL.toLattice, inferInstance, rfl, ?_⟩
  refine { covBy_sup_of_inf_covBy_covBy := fun {a c} h1 h2 => ?_, isLUB_atoms := fun x => ?_ }
  · have hne : a ≠ c := by
      rintro rfl
      exact h1.lt.ne (inf_idem a)
    exact hsm a c (a ⊓ c) (a ⊔ c) hne h1 h2 le_sup_left le_sup_right fun v => sup_le
  · exact ⟨{a | IsAtom a ∧ a ≤ x}, ⟨fun a ha => ha.2,
      fun v hv => hat x v fun a ha hax => hv ⟨bot_covBy_iff.1 ha, hax⟩⟩, fun a ha => ha.1⟩

/-- The criterion of `isGeometricPoset_of_forall`, pulled back along an order isomorphism. -/
theorem isGeometricPoset_of_orderIso_of_forall [Finite α] (e : α ≃o β) (b : β) (hb : IsBot b)
    (hj : ∀ u w : β, ∃ j, u ≤ j ∧ w ≤ j ∧ ∀ v, u ≤ v → w ≤ v → j ≤ v)
    (hsm : ∀ u w m j : β, u ≠ w → m ⋖ u → m ⋖ w → u ≤ j → w ≤ j →
      (∀ v, u ≤ v → w ≤ v → j ≤ v) → u ⋖ j)
    (hat : ∀ x v : β, (∀ a, b ⋖ a → a ≤ x → a ≤ v) → x ≤ v) : IsGeometricPoset α := by
  refine isGeometricPoset_of_forall (e.symm b) (fun x => e.symm_apply_le.2 (hb _)) ?_ ?_ ?_
  · intro u w
    obtain ⟨j, huj, hwj, hj'⟩ := hj (e u) (e w)
    refine ⟨e.symm j, e.le_symm_apply.2 huj, e.le_symm_apply.2 hwj, fun v hu hw => ?_⟩
    exact e.symm_apply_le.2 (hj' _ (e.le_iff_le.2 hu) (e.le_iff_le.2 hw))
  · intro u w m j hne hu hw huj hwj hj'
    rw [← apply_covBy_apply_iff e]
    refine hsm (e u) (e w) (e m) (e j) (e.injective.ne hne) ((apply_covBy_apply_iff e).2 hu)
      ((apply_covBy_apply_iff e).2 hw) (e.le_iff_le.2 huj) (e.le_iff_le.2 hwj) fun v h1 h2 => ?_
    rw [← e.apply_symm_apply v, e.le_iff_le]
    exact hj' _ (e.le_symm_apply.2 h1) (e.le_symm_apply.2 h2)
  · intro x v h
    rw [← e.le_iff_le]
    refine hat _ _ fun a ha hax => ?_
    rw [← e.apply_symm_apply a, e.le_iff_le]
    refine h _ ?_ (e.symm_apply_le.2 hax)
    rwa [← apply_covBy_apply_iff e, e.apply_symm_apply, e.apply_symm_apply]

end Criterion

namespace Arrangement

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] (A : Arrangement K V)

/-- A subspace is a flat of `A` iff it is the nonempty intersection `A.meet B` of some subset `B`
of the hyperplanes. -/
theorem mem_flats_iff_exists_nonempty_meet {X : AffineSubspace K V} :
    X ∈ A.flats ↔ ∃ B ⊆ A.hyperplanes, (A.meet B : Set V).Nonempty ∧ A.meet B = X := by
  classical
  simp only [flats, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, IsCentralSubset,
    and_assoc]

variable {A}

/-- Every flat of `A` is contained in the ambient space. -/
theorem le_ambient_of_mem_flats {X : AffineSubspace K V} (hX : X ∈ A.flats) : X ≤ A.ambient := by
  obtain ⟨B, -, -, rfl⟩ := (mem_flats_iff_exists_nonempty_meet A).1 hX
  exact inf_le_left

/-- Every flat of `A` is nonempty. -/
theorem nonempty_of_mem_flats {X : AffineSubspace K V} (hX : X ∈ A.flats) :
    (X : Set V).Nonempty := by
  obtain ⟨B, -, hne, rfl⟩ := (mem_flats_iff_exists_nonempty_meet A).1 hX
  exact hne

/-- A flat `X` is the intersection of the hyperplanes containing it: every `Y ⊆ E` contained in
all of them lies in `X`. -/
theorem le_of_mem_flats_of_forall_hyperplane {X Y : AffineSubspace K V} (hX : X ∈ A.flats)
    (hY : Y ≤ A.ambient) (h : ∀ H ∈ A.hyperplanes, X ≤ H → Y ≤ H) : Y ≤ X := by
  obtain ⟨B, hB, -, rfl⟩ := (mem_flats_iff_exists_nonempty_meet A).1 hX
  refine le_inf hY (Finset.le_inf fun H hH => h H (hB hH) ?_)
  exact inf_le_right.trans (Finset.inf_le hH)

/-- The intersection of two flats of `A`, if nonempty, is a flat of `A`. -/
theorem inf_mem_flats {X Y : AffineSubspace K V} (hX : X ∈ A.flats) (hY : Y ∈ A.flats)
    (hne : ((X ⊓ Y : AffineSubspace K V) : Set V).Nonempty) : X ⊓ Y ∈ A.flats := by
  classical
  obtain ⟨B, hB, -, rfl⟩ := (mem_flats_iff_exists_nonempty_meet A).1 hX
  obtain ⟨B', hB', -, rfl⟩ := (mem_flats_iff_exists_nonempty_meet A).1 hY
  have hm : A.meet (B ∪ B') = A.meet B ⊓ A.meet B' := by
    simp only [meet, Finset.inf_union]
    rw [inf_inf_distrib_left]
  refine (mem_flats_iff_exists_nonempty_meet A).2 ⟨B ∪ B', Finset.union_subset hB hB', ?_, hm⟩
  rwa [hm]

/-- Every hyperplane of `A` is a flat of `A`. -/
theorem hyperplane_mem_flats {H : AffineSubspace K V} (hH : H ∈ A.hyperplanes) :
    H ∈ A.flats := by
  have hm : A.meet {H} = H := by
    simp [meet, inf_eq_right.2 (A.le_ambient H hH)]
  exact (mem_flats_iff_exists_nonempty_meet A).2
    ⟨{H}, by simpa using hH, hm.symm ▸ A.nonempty_hyp H hH, hm⟩

/-- The intersection of a flat and a hyperplane of `A`, if nonempty, is a flat of `A`. -/
theorem inf_hyperplane_mem_flats {X H : AffineSubspace K V} (hX : X ∈ A.flats)
    (hH : H ∈ A.hyperplanes) (hne : ((X ⊓ H : AffineSubspace K V) : Set V).Nonempty) :
    X ⊓ H ∈ A.flats :=
  inf_mem_flats hX (hyperplane_mem_flats hH) hne

/-- If `x < y` in `L(A)`, then the direction of `y` has strictly smaller dimension than that
of `x`. -/
theorem finrank_direction_lt_of_lt [FiniteDimensional K V] {x y : A.L} (h : x < y) :
    finrank K (OrderDual.ofDual y.1).direction < finrank K (OrderDual.ofDual x.1).direction := by
  have h' : OrderDual.ofDual y.1 < OrderDual.ofDual x.1 := h
  exact Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty h' (nonempty_of_mem_flats y.2))

variable {s t : A.L}

/-- The element of `[s, t]` given by a flat between `t` and `s`. -/
def mkIcc (X : AffineSubspace K V) (hX : X ∈ A.flats) (hs : X ≤ OrderDual.ofDual s.1)
    (ht : OrderDual.ofDual t.1 ≤ X) : Set.Icc s t :=
  ⟨⟨OrderDual.toDual X, hX⟩, hs, ht⟩

/-- In `[s, t]`, `y` covers `x` when the flat `y` is contained in the flat `x` and has dimension
one less. -/
theorem covBy_of_finrank_direction_add_one [FiniteDimensional K V] {x y : Set.Icc s t}
    (h : OrderDual.ofDual y.1.1 ≤ OrderDual.ofDual x.1.1)
    (hd : finrank K (OrderDual.ofDual y.1.1).direction + 1 =
      finrank K (OrderDual.ofDual x.1.1).direction) : x ⋖ y := by
  refine ⟨lt_of_le_of_ne h fun he => ?_, fun v hxv hvy => ?_⟩
  · rw [he] at hd
    omega
  · have h1 := finrank_direction_lt_of_lt (show x.1 < v.1 from hxv)
    have h2 := finrank_direction_lt_of_lt (show v.1 < y.1 from hvy)
    omega

/-- If `y` covers `x` in `[s, t]`, then the flat `y` is strictly contained in the flat `x` and has
dimension one less. -/
theorem finrank_direction_add_one_of_covBy [FiniteDimensional K V] {x y : Set.Icc s t}
    (hxy : x ⋖ y) :
    OrderDual.ofDual y.1.1 < OrderDual.ofDual x.1.1 ∧
      finrank K (OrderDual.ofDual y.1.1).direction + 1 =
        finrank K (OrderDual.ofDual x.1.1).direction := by
  have hlt : OrderDual.ofDual y.1.1 < OrderDual.ofDual x.1.1 := show x.1 < y.1 from hxy.lt
  refine ⟨hlt, ?_⟩
  obtain ⟨H, hH, hyH, hxH⟩ : ∃ H ∈ A.hyperplanes,
      OrderDual.ofDual y.1.1 ≤ H ∧ ¬ OrderDual.ofDual x.1.1 ≤ H := by
    by_contra! hcon
    exact hlt.not_ge
      (le_of_mem_flats_of_forall_hyperplane y.1.2 (le_ambient_of_mem_flats x.1.2) hcon)
  have hyZ : OrderDual.ofDual y.1.1 ≤ OrderDual.ofDual x.1.1 ⊓ H := le_inf hlt.le hyH
  have hne : ((OrderDual.ofDual x.1.1 ⊓ H : AffineSubspace K V) : Set V).Nonempty :=
    (nonempty_of_mem_flats y.1.2).mono hyZ
  let z : Set.Icc s t := mkIcc _ (inf_hyperplane_mem_flats x.1.2 hH hne) (inf_le_left.trans x.2.1)
    ((show OrderDual.ofDual t.1 ≤ OrderDual.ofDual y.1.1 from y.2.2).trans hyZ)
  have hxz : x < z :=
    show OrderDual.ofDual x.1.1 ⊓ H < OrderDual.ofDual x.1.1 from inf_lt_left.2 hxH
  rw [← (show z ≤ y from hyZ).lt_or_eq.resolve_left (hxy.2 hxz)]
  exact finrank_direction_inf_add_one (le_ambient_of_mem_flats x.1.2) (A.le_ambient H hH)
    (A.finrank_hyp H hH) hxH hne

/-- The join in `[s, t]` of `u` and `w` is the flat `u ∩ w`. -/
theorem exists_join_Icc (u w : Set.Icc s t) :
    ∃ j : Set.Icc s t, OrderDual.ofDual j.1.1 = OrderDual.ofDual u.1.1 ⊓ OrderDual.ofDual w.1.1 ∧
      u ≤ j ∧ w ≤ j ∧ ∀ v : Set.Icc s t, u ≤ v → w ≤ v → j ≤ v := by
  have htle : OrderDual.ofDual t.1 ≤ OrderDual.ofDual u.1.1 ⊓ OrderDual.ofDual w.1.1 :=
    le_inf u.2.2 w.2.2
  refine ⟨mkIcc _ (inf_mem_flats u.1.2 w.1.2 ((nonempty_of_mem_flats t.2).mono htle))
    (inf_le_left.trans u.2.1) htle, rfl,
    show OrderDual.ofDual u.1.1 ⊓ OrderDual.ofDual w.1.1 ≤ _ from inf_le_left,
    show OrderDual.ofDual u.1.1 ⊓ OrderDual.ofDual w.1.1 ≤ _ from inf_le_right, fun v hu hw =>
    show OrderDual.ofDual v.1.1 ≤ OrderDual.ofDual u.1.1 ⊓ OrderDual.ofDual w.1.1 from
      le_inf hu hw⟩

/-- A least upper bound `j` of `u` and `w` in `[s, t]` is the flat `u ∩ w`. -/
theorem eq_inf_of_isJoin {u w j : Set.Icc s t} (huj : u ≤ j) (hwj : w ≤ j)
    (hj : ∀ v : Set.Icc s t, u ≤ v → w ≤ v → j ≤ v) :
    OrderDual.ofDual j.1.1 = OrderDual.ofDual u.1.1 ⊓ OrderDual.ofDual w.1.1 := by
  obtain ⟨j₀, hj₀, hu₀, hw₀, -⟩ := exists_join_Icc u w
  have h1 : OrderDual.ofDual j₀.1.1 ≤ OrderDual.ofDual j.1.1 := hj j₀ hu₀ hw₀
  exact le_antisymm (le_inf huj hwj) (hj₀ ▸ h1)

/-- Semimodularity of `[s, t]`. -/
theorem covBy_join [FiniteDimensional K V] {u w m j : Set.Icc s t} (hne : u ≠ w) (hu : m ⋖ u)
    (hw : m ⋖ w)
    (huj : u ≤ j) (hwj : w ≤ j) (hj : ∀ v : Set.Icc s t, u ≤ v → w ≤ v → j ≤ v) : u ⋖ j := by
  have hjeq := eq_inf_of_isJoin huj hwj hj
  obtain ⟨hum, hdu⟩ := finrank_direction_add_one_of_covBy hu
  obtain ⟨hwm, hdw⟩ := finrank_direction_add_one_of_covBy hw
  obtain ⟨p, hp⟩ := nonempty_of_mem_flats t.2
  have hpu : p ∈ OrderDual.ofDual u.1.1 := u.2.2 hp
  have hpw : p ∈ OrderDual.ofDual w.1.1 := w.2.2 hp
  have hpuw : p ∈ OrderDual.ofDual u.1.1 ⊓ OrderDual.ofDual w.1.1 :=
    (AffineSubspace.mem_inf_iff _ _ _).2 ⟨hpu, hpw⟩
  have hdir : (OrderDual.ofDual j.1.1).direction =
      (OrderDual.ofDual u.1.1).direction ⊓ (OrderDual.ofDual w.1.1).direction := by
    rw [hjeq, AffineSubspace.direction_inf_of_mem_inf hpuw]
  have hdne : (OrderDual.ofDual u.1.1).direction ≠ (OrderDual.ofDual w.1.1).direction := by
    intro he
    apply hne
    have := AffineSubspace.ext_of_direction_eq he ⟨p, hpu, hpw⟩
    exact Subtype.ext (Subtype.ext (congrArg OrderDual.toDual this))
  have hsup : (OrderDual.ofDual u.1.1).direction ⊔ (OrderDual.ofDual w.1.1).direction ≤
      (OrderDual.ofDual m.1.1).direction :=
    sup_le (AffineSubspace.direction_le hum.le) (AffineSubspace.direction_le hwm.le)
  have hlt : (OrderDual.ofDual u.1.1).direction <
      (OrderDual.ofDual u.1.1).direction ⊔ (OrderDual.ofDual w.1.1).direction := by
    refine lt_of_le_of_ne le_sup_left fun he => hdne ?_
    have hwu : (OrderDual.ofDual w.1.1).direction ≤ (OrderDual.ofDual u.1.1).direction :=
      he ▸ le_sup_right
    exact (Submodule.eq_of_le_of_finrank_eq hwu (by omega)).symm
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_mono hsup
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (OrderDual.ofDual u.1.1).direction
    (OrderDual.ofDual w.1.1).direction
  refine covBy_of_finrank_direction_add_one (hjeq ▸ inf_le_left) ?_
  rw [hdir]
  omega

/-- Every element of `[s, t]` is the join of the atoms below it. -/
theorem le_of_forall_atom [FiniteDimensional K V] (hst : s ≤ t) (x v : Set.Icc s t)
    (h : ∀ a : Set.Icc s t, (⟨s, le_rfl, hst⟩ : Set.Icc s t) ⋖ a → a ≤ x → a ≤ v) : x ≤ v := by
  change OrderDual.ofDual v.1.1 ≤ OrderDual.ofDual x.1.1
  refine le_of_mem_flats_of_forall_hyperplane x.1.2 (le_ambient_of_mem_flats v.1.2)
    fun H hH hxH => ?_
  by_cases hsH : OrderDual.ofDual s.1 ≤ H
  · exact (show OrderDual.ofDual v.1.1 ≤ OrderDual.ofDual s.1 from v.2.1).trans hsH
  have hxZ : OrderDual.ofDual x.1.1 ≤ OrderDual.ofDual s.1 ⊓ H := le_inf x.2.1 hxH
  have hne : ((OrderDual.ofDual s.1 ⊓ H : AffineSubspace K V) : Set V).Nonempty :=
    (nonempty_of_mem_flats x.1.2).mono hxZ
  have hd := finrank_direction_inf_add_one (le_ambient_of_mem_flats s.2) (A.le_ambient H hH)
    (A.finrank_hyp H hH) hsH hne
  let a : Set.Icc s t := mkIcc _ (inf_hyperplane_mem_flats s.2 hH hne) inf_le_left
    ((show OrderDual.ofDual t.1 ≤ OrderDual.ofDual x.1.1 from x.2.2).trans hxZ)
  have hva : OrderDual.ofDual v.1.1 ≤ OrderDual.ofDual s.1 ⊓ H :=
    h a (covBy_of_finrank_direction_add_one (x := ⟨s, le_rfl, hst⟩) (y := a) inf_le_left hd) hxZ
  exact hva.trans inf_le_right

/-- A poset order-isomorphic to an interval `[s, t]` of `L(A)` is a geometric lattice. -/
theorem isGeometricPoset_of_orderIso_Icc [FiniteDimensional K V] {α : Type*} [PartialOrder α]
    [Finite α] (hst : s ≤ t)
    (e : α ≃o Set.Icc s t) : IsGeometricPoset α :=
  isGeometricPoset_of_orderIso_of_forall e ⟨s, le_rfl, hst⟩ (fun x => x.2.1)
    (fun u w => by
      obtain ⟨j, -, h⟩ := exists_join_Icc u w
      exact ⟨j, h⟩)
    (fun _ _ _ _ hne hu hw huj hwj hj => covBy_join hne hu hw huj hwj hj)
    (le_of_forall_atom hst)

/-- For a central arrangement, the intersection `c` of all hyperplanes is a flat. -/
theorem meet_mem_flats (hA : A.IsCentral) : A.meet A.hyperplanes ∈ A.flats :=
  (mem_flats_iff_exists_nonempty_meet A).2 ⟨A.hyperplanes, subset_rfl, hA, rfl⟩

/-- For a central arrangement, `L(A)` is the interval `[0̂, c]`, `c = ⋂ A`. -/
def orderIsoIcc (hA : A.IsCentral) :
    A.L ≃o Set.Icc A.bot ⟨OrderDual.toDual (A.meet A.hyperplanes), meet_mem_flats hA⟩ where
  toFun u := ⟨u, show OrderDual.ofDual u.1 ≤ A.ambient from le_ambient_of_mem_flats u.2, by
    obtain ⟨B, hB, -, hBu⟩ := (mem_flats_iff_exists_nonempty_meet A).1 u.2
    change A.meet A.hyperplanes ≤ OrderDual.ofDual u.1
    rw [← hBu]
    exact inf_le_inf_left _ (Finset.inf_mono hB)⟩
  invFun u := u.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Arrangement

end EnumerativeCombinatorics
