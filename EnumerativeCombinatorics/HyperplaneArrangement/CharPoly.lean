/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.HyperplaneArrangement.Basic
public import EnumerativeCombinatorics.HyperplaneArrangement.IntersectionLattice

/-!
# The intersection poset and the characteristic polynomial of an arrangement

Subsections 3.11.1-3.11.2 of Stanley, *Enumerative Combinatorics* Vol. 1: the comparison of
affine hyperplanes and of the rank with the book's coordinate definitions, the intersection
poset `L(A)` and its intervals as geometric lattices (Proposition 3.11.2), Whitney's formula for
the characteristic polynomial (Proposition 3.11.3) and the deletion-restriction recurrence
(Proposition 3.11.5).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Module Polynomial Finset

/-! ### Subsection 3.11.1 -/

section Field

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A nonempty affine subspace `H = {v : f v = a}` has direction `ker f`. -/
theorem direction_eq_ker_of_coe_eq {H : AffineSubspace K V} {f : Module.Dual K V} {a : K}
    (hH : (H : Set V) = {v | f v = a}) {p : V} (hp : p ∈ H) :
    H.direction = LinearMap.ker f := by
  have hp' : f p = a := by
    have : p ∈ (H : Set V) := hp
    rwa [hH] at this
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp, LinearMap.mem_ker]
  change v +ᵥ p ∈ (H : Set V) ↔ _
  rw [hH]
  change f (v + p) = a ↔ _
  rw [map_add, hp']
  simp

/-- An affine subspace `H` of a finite-dimensional space `V` is an affine hyperplane
`{v : f v = a}` (`f ≠ 0`) if and only if it is nonempty and its direction has dimension
`dim V - 1` (p. 321). -/
@[enumerative_combinatorics "lem_3_11_p321_hyperplane_iff"]
theorem isAffineHyperplane_iff [FiniteDimensional K V] (H : AffineSubspace K V) :
    IsAffineHyperplane K H ↔
      (H : Set V).Nonempty ∧ finrank K H.direction + 1 = finrank K V := by
  constructor
  · rintro ⟨f, hf, a, hH⟩
    obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
      by_contra! hcon
      exact hf (LinearMap.ext hcon)
    have hsurj : Function.Surjective f := fun c =>
      ⟨(c / f w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
    obtain ⟨p, hp⟩ := hsurj a
    have hpH : p ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact hp
    refine ⟨⟨p, hpH⟩, ?_⟩
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self] at this
    rw [direction_eq_ker_of_coe_eq hH hpH]
    omega
  · rintro ⟨⟨p, hp⟩, hdim⟩
    have hq := Submodule.finrank_quotient_add_finrank H.direction
    have h1 : finrank K (V ⧸ H.direction) = finrank K K := by
      rw [Module.finrank_self]
      omega
    let e : (V ⧸ H.direction) ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ h1
    let f : Module.Dual K V := e.toLinearMap ∘ₗ H.direction.mkQ
    have hker : LinearMap.ker f = H.direction := by
      rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
    refine ⟨f, ?_, f p, ?_⟩
    · intro hf0
      have : H.direction = ⊤ := by rw [← hker, hf0, LinearMap.ker_zero]
      rw [this, finrank_top] at hdim
      omega
    · ext v
      change v ∈ H ↔ f v = f p
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp v, ← hker, LinearMap.mem_ker,
        vsub_eq_sub, map_sub, sub_eq_zero]

/-- The **sum of signs over nonempty subsets**: for a nonempty finite set `S`,
`∑_{∅ ≠ T ⊆ S} (-1)^{#T} = -1` (p. 325, proof of Proposition 3.11.5). -/
@[enumerative_combinatorics "lem_3_11_p325_sign_sum"]
theorem sum_powerset_nonempty_neg_one_pow_card {α : Type*} {S : Finset α}
    (hS : S.Nonempty) :
    ∑ T ∈ S.powerset with T.Nonempty, (-1 : ℤ) ^ #T = -1 := by
  classical
  have h0 := Finset.sum_powerset_neg_one_pow_card_of_nonempty hS
  rw [← Finset.sum_filter_add_sum_filter_not S.powerset Finset.Nonempty] at h0
  have h1 : ∑ T ∈ S.powerset with ¬ T.Nonempty, (-1 : ℤ) ^ #T = 1 := by
    rw [Finset.sum_eq_single_of_mem ∅ (by simp)]
    · simp
    · intro T hT hne
      simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hT
      exact absurd hT.2 hne
  omega

namespace Arrangement

variable (A : Arrangement K V)

/-- For an arrangement in `V` (ambient flat `⊤`) whose hyperplanes are `H = {v : f H v = a H}`,
the rank is the dimension of the span of the normals `f H` in the dual space (p. 321). -/
@[enumerative_combinatorics "lem_3_11_p321_rank_eq_span"]
theorem rank_eq_finrank_span [FiniteDimensional K V] (hA : A.ambient = ⊤)
    (f : AffineSubspace K V → Module.Dual K V) (a : AffineSubspace K V → K)
    (hf : ∀ H ∈ A.hyperplanes, (H : Set V) = {v | f H v = a H}) :
    A.rank = finrank K (Submodule.span K (f '' (A.hyperplanes : Set (AffineSubspace K V)))) := by
  set W := Submodule.span K (f '' (A.hyperplanes : Set (AffineSubspace K V)))
  have hdir : ∀ H ∈ A.hyperplanes, H.direction = LinearMap.ker (f H) := by
    intro H hH
    obtain ⟨p, hp⟩ := A.nonempty_hyp H hH
    exact direction_eq_ker_of_coe_eq (hf H hH) hp
  have hlin : A.lineality = W.dualCoannihilator := by
    apply SetLike.coe_injective
    rw [Submodule.coe_dualCoannihilator_span]
    ext v
    simp only [lineality, hA, AffineSubspace.direction_top, top_inf_eq, SetLike.mem_coe,
      Finset.inf_eq_iInf, Submodule.mem_iInf, Set.mem_ofPred_eq, Set.forall_mem_image]
    refine forall₂_congr fun H hH => ?_
    rw [hdir H hH, LinearMap.mem_ker]
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  have hdim : A.dim = finrank K V := by
    rw [dim, hA, AffineSubspace.direction_top, finrank_top]
  rw [rank, hlin, hdim]
  omega

/-! ### Subsection 3.11.2 -/

/-- **Proposition 3.11.2**, second sentence (p. 322): for any arrangement `A` and `s ≤ t` in
`L(A)`, the interval `[s, t]` is a (finite) geometric lattice. -/
@[enumerative_combinatorics "prop_3_11_2b"]
theorem isGeometricPoset_Icc [FiniteDimensional K V] (s t : A.L) (hst : s ≤ t) :
    IsGeometricPoset (Set.Icc s t) :=
  isGeometricPoset_of_orderIso_Icc hst (OrderIso.refl _)

/-- **Proposition 3.11.2**, first sentence (p. 322): if `A` is central, then `L(A)` is a
(finite) geometric lattice. -/
@[enumerative_combinatorics "prop_3_11_2a"]
theorem isGeometricPoset_of_isCentral [FiniteDimensional K V] (hA : A.IsCentral) :
    IsGeometricPoset A.L :=
  isGeometricPoset_of_orderIso_Icc
    (show A.bot ≤ _ from ((orderIsoIcc hA) A.bot).2.2)
    (orderIsoIcc hA)

/-- Every hyperplane of `B` contains the intersection `⋂ B`. -/
theorem cpw_meet_le {B : Finset (AffineSubspace K V)} {H : AffineSubspace K V} (hH : H ∈ B) :
    A.meet B ≤ H :=
  inf_le_right.trans (Finset.inf_le (f := id) hH)

/-- If `B ⊆ A` is central, then its intersection `A.meet B` is a flat of `A`. -/
theorem cpw_meet_mem_flats {B : Finset (AffineSubspace K V)} (hB : B ⊆ A.hyperplanes)
    (hc : A.IsCentralSubset B) : A.meet B ∈ A.flats := by
  classical
  unfold flats
  convert Finset.mem_image.2 ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB, hc⟩, rfl⟩

/-- Every flat of `A` is the intersection `A.meet B` of some central subset `B ⊆ A`. -/
theorem cpw_exists_of_mem_flats {s : AffineSubspace K V} (hs : s ∈ A.flats) :
    ∃ B ⊆ A.hyperplanes, A.IsCentralSubset B ∧ A.meet B = s := by
  classical
  unfold flats at hs
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨hB, hc⟩ := Finset.mem_filter.1 hB
  exact ⟨B, Finset.mem_powerset.1 hB, hc, rfl⟩

/-- A hyperplane lies in the localization `A.localization t` if and only if it belongs to `A`
and contains `t`. -/
theorem cpw_mem_localization {t H : AffineSubspace K V} :
    H ∈ A.localization t ↔ H ∈ A.hyperplanes ∧ t ≤ H := by
  classical
  unfold localization
  convert Finset.mem_filter (s := A.hyperplanes) (p := (t ≤ ·)) (a := H)

/-- If `t` lies in the ambient space and in every hyperplane of `B ⊆ A.localization t`, then
`t` is contained in the intersection `A.meet B`. -/
theorem cpw_le_meet {t : AffineSubspace K V} {B : Finset (AffineSubspace K V)}
    (htA : t ≤ A.ambient) (hB : B ⊆ A.localization t) : t ≤ A.meet B :=
  le_inf htA (Finset.le_inf fun _ hH => ((A.cpw_mem_localization).1 (hB hH)).2)

/-- Every element of `L(A)` is contained in the ambient space. -/
theorem cpw_le_ambient (t : A.L) : OrderDual.ofDual t.1 ≤ A.ambient := by
  obtain ⟨B, -, -, hB⟩ := A.cpw_exists_of_mem_flats t.2
  rw [← hB]
  exact inf_le_left

/-- Every element of `L(A)` is a nonempty affine subspace. -/
theorem cpw_nonempty (t : A.L) :
    ((OrderDual.ofDual t.1 : AffineSubspace K V) : Set V).Nonempty := by
  obtain ⟨B, -, hc, hB⟩ := A.cpw_exists_of_mem_flats t.2
  rw [← hB]
  exact hc

/-- The ambient space `A.bot` is the least element `0̂` of `L(A)`. -/
theorem cpw_bot_le (t : A.L) : A.bot ≤ t :=
  show OrderDual.ofDual t.1 ≤ A.ambient from A.cpw_le_ambient t

/-- The element `⋂ B` of `L(A)` for a central `B ⊆ A` (and `0̂` otherwise). -/
private noncomputable def cpwToL (B : Finset (AffineSubspace K V)) : A.L :=
  open Classical in
  if h : A.meet B ∈ A.flats then
    (⟨OrderDual.toDual (A.meet B), (OrderDual.ofDual_toDual (A.meet B)).symm ▸ h⟩ : A.L)
  else A.bot

private theorem cpwToL_eq_iff {B : Finset (AffineSubspace K V)} (h : A.meet B ∈ A.flats)
    (t : A.L) : A.cpwToL B = t ↔ A.meet B = OrderDual.ofDual t.1 := by
  have e : A.cpwToL B = (⟨OrderDual.toDual (A.meet B),
      (OrderDual.ofDual_toDual (A.meet B)).symm ▸ h⟩ : A.L) := dif_pos h
  rw [e]
  constructor
  · rintro rfl
    rfl
  · exact fun e => Subtype.ext e

/-- The localization of `A` at `t ∈ L(A)` is empty if and only if `t = 0̂`. -/
theorem cpw_localization_eq_empty_iff (t : A.L) :
    A.localization (OrderDual.ofDual t.1) = ∅ ↔ A.bot = t := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨B, hBA, -, hB⟩ := A.cpw_exists_of_mem_flats t.2
    obtain rfl | ⟨H, hH⟩ := B.eq_empty_or_nonempty
    · apply hne
      apply Subtype.ext
      change OrderDual.toDual A.ambient = t.1
      rw [← OrderDual.ofDual_inj]
      simpa [meet] using hB
    · have : H ∈ A.localization (OrderDual.ofDual t.1) :=
        (A.cpw_mem_localization).2 ⟨hBA hH, hB ▸ A.cpw_meet_le hH⟩
      simp [h] at this
  · rintro rfl
    rw [Finset.eq_empty_iff_forall_notMem]
    intro H hH
    obtain ⟨hHA, hle⟩ := (A.cpw_mem_localization).1 hH
    have hEq : H = A.ambient := le_antisymm (A.le_ambient H hHA) hle
    have := A.finrank_hyp H hHA
    rw [hEq] at this
    omega

/-- If `B ⊆ A_t` for some `t ∈ L(A)`, then `⋂ B` is a flat of `A`. -/
theorem cpw_meet_mem_flats_of_subset {t : A.L} {B : Finset (AffineSubspace K V)}
    (hB : B ⊆ A.localization (OrderDual.ofDual t.1)) : A.meet B ∈ A.flats := by
  refine A.cpw_meet_mem_flats (fun H hH => ((A.cpw_mem_localization).1 (hB hH)).1) ?_
  obtain ⟨p, hp⟩ := A.cpw_nonempty t
  exact ⟨p, A.cpw_le_meet (A.cpw_le_ambient t) hB hp⟩

open Classical in
/-- The **Möbius function of `L(A)` as a crosscut sum** (p. 324, proof of Proposition 3.11.3):
for `t ∈ L(A)`, `μ(0̂, t) = ∑ (-1)^{#B}` over the sets `B ⊆ A_t` with `⋂_{H ∈ B} H = t`. -/
@[enumerative_combinatorics "lem_3_11_p324_mu_crosscut"]
theorem mu_bot_eq_sum (t : A.L) :
    IncidenceAlgebra.mu ℤ A.bot t =
      ∑ B ∈ (A.localization (OrderDual.ofDual t.1)).powerset with
        A.meet B = OrderDual.ofDual t.1, (-1 : ℤ) ^ #B := by
  set f : A.L → ℤ := fun s => ∑ B ∈ (A.localization (OrderDual.ofDual s.1)).powerset with
    A.meet B = OrderDual.ofDual s.1, (-1 : ℤ) ^ #B
  have claim : ∀ t : A.L, ∑ s ∈ Icc A.bot t, f s = if A.bot = t then 1 else 0 := by
    intro t
    calc ∑ s ∈ Icc A.bot t, f s
        = ∑ s ∈ Icc A.bot t, ∑ B ∈ (A.localization (OrderDual.ofDual t.1)).powerset with
            A.cpwToL B = s, (-1 : ℤ) ^ #B := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hts : OrderDual.ofDual t.1 ≤ OrderDual.ofDual s.1 := (Finset.mem_Icc.1 hs).2
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext B
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨hB, hm⟩
            have hBt : B ⊆ A.localization (OrderDual.ofDual t.1) := fun H hH => by
              obtain ⟨h1, h2⟩ := (A.cpw_mem_localization).1 (hB hH)
              exact (A.cpw_mem_localization).2 ⟨h1, hts.trans h2⟩
            exact ⟨hBt, (A.cpwToL_eq_iff (A.cpw_meet_mem_flats_of_subset hBt) s).2 hm⟩
          · rintro ⟨hB, hm⟩
            have hm := (A.cpwToL_eq_iff (A.cpw_meet_mem_flats_of_subset hB) s).1 hm
            exact ⟨fun H hH => (A.cpw_mem_localization).2
              ⟨((A.cpw_mem_localization).1 (hB hH)).1, hm ▸ A.cpw_meet_le hH⟩, hm⟩
      _ = ∑ B ∈ (A.localization (OrderDual.ofDual t.1)).powerset, (-1 : ℤ) ^ #B := by
          refine Finset.sum_fiberwise_of_maps_to (fun B hB => ?_) _
          rw [Finset.mem_Icc]
          refine ⟨A.cpw_bot_le _, ?_⟩
          have e := (A.cpwToL_eq_iff (A.cpw_meet_mem_flats_of_subset
            (Finset.mem_powerset.1 hB)) (A.cpwToL B)).1 rfl
          change OrderDual.ofDual t.1 ≤ OrderDual.ofDual (A.cpwToL B).1
          rw [← e]
          exact A.cpw_le_meet (A.cpw_le_ambient t) (Finset.mem_powerset.1 hB)
      _ = _ := by
          rw [Finset.sum_powerset_neg_one_pow_card]
          exact if_congr (A.cpw_localization_eq_empty_iff t) rfl rfl
  change IncidenceAlgebra.mu ℤ A.bot t = f t
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    have h := claim t
    rw [← Finset.Ico_insert_right (A.cpw_bot_le t), Finset.sum_insert (by simp)] at h
    rw [IncidenceAlgebra.mu_apply]
    split_ifs at h ⊢ with hb
    · subst hb
      simpa using h.symm
    · rw [Finset.sum_congr rfl fun s hs => ih s (Finset.mem_Ico.1 hs).2]
      linarith

/-- The direction of a finite intersection of affine subspaces with a common point is the
intersection of their directions. -/
theorem cpLinalg_direction_finset_inf
    (B : Finset (AffineSubspace K V)) {p : V} (hp : p ∈ B.inf id) :
    (B.inf id).direction = B.inf (·.direction) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert H B _ ih =>
    rw [Finset.inf_insert, id] at hp ⊢
    rw [Finset.inf_insert, AffineSubspace.direction_inf_of_mem_inf hp,
      ih ((AffineSubspace.mem_inf_iff _ _ _).1 hp).2]

/-- The direction of the meet of a central set `B` is `dir(ambient) ∩ ⋂_{H ∈ B} dir(H)`. -/
theorem cpLinalg_direction_meet {B : Finset (AffineSubspace K V)} (hB : A.IsCentralSubset B) :
    (A.meet B).direction = A.ambient.direction ⊓ B.inf (·.direction) := by
  obtain ⟨p, hp⟩ := hB
  rw [meet, AffineSubspace.direction_inf_of_mem_inf hp,
    cpLinalg_direction_finset_inf B ((AffineSubspace.mem_inf_iff _ _ _).1 hp).2]

/-- If `B` is a central set of hyperplanes, then `rank(B) = dim(A) - dim(⋂_{H ∈ B} H)`
(p. 324, proof of Proposition 3.11.3). -/
@[enumerative_combinatorics "lem_3_11_p324_rank_meet"]
theorem rankOf_eq_dim_sub_finrank_meet {B : Finset (AffineSubspace K V)}
    (hB : A.IsCentralSubset B) :
    A.rankOf B = A.dim - finrank K (A.meet B).direction := by
  rw [rankOf, A.cpLinalg_direction_meet hB]

/-- For a central set `B`, `dim(A) - rank(B) = dim(⋂ B)`. -/
theorem cpw_dim_sub_rankOf [FiniteDimensional K V] {B : Finset (AffineSubspace K V)}
    (hB : A.IsCentralSubset B) :
    A.dim - A.rankOf B = finrank K (A.meet B).direction := by
  rw [A.rankOf_eq_dim_sub_finrank_meet hB]
  have : finrank K (A.meet B).direction ≤ A.dim :=
    Submodule.finrank_mono (AffineSubspace.direction_le inf_le_left)
  omega

open Classical in
/-- Whitney's formula with the exponent written as `dim(⋂ B)`. -/
theorem cpw_charPoly_eq_sum_meet [FiniteDimensional K V] :
    A.charPoly = ∑ B ∈ A.hyperplanes.powerset with A.IsCentralSubset B,
      C ((-1 : ℤ) ^ #B) * X ^ finrank K (A.meet B).direction := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := A.cpwToL)
    (fun _ _ => Finset.mem_univ _)]
  unfold charPoly
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [A.mu_bot_eq_sum t, map_sum, Finset.sum_mul, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun B hB => ?_
  · ext B
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hB, hm⟩
      have hBA : B ⊆ A.hyperplanes := fun H hH => ((A.cpw_mem_localization).1 (hB hH)).1
      have hc : A.IsCentralSubset B := by
        rw [IsCentralSubset, hm]
        exact A.cpw_nonempty t
      exact ⟨hBA, hc, (A.cpwToL_eq_iff (A.cpw_meet_mem_flats hBA hc) t).2 hm⟩
    · rintro ⟨hBA, hc, hm⟩
      have hm := (A.cpwToL_eq_iff (A.cpw_meet_mem_flats hBA hc) t).1 hm
      exact ⟨fun H hH => (A.cpw_mem_localization).2 ⟨hBA hH, hm ▸ A.cpw_meet_le hH⟩, hm⟩
  · obtain ⟨hBA, hc, hm⟩ := by simpa only [Finset.mem_filter, Finset.mem_powerset] using hB
    have hm := (A.cpwToL_eq_iff (A.cpw_meet_mem_flats hBA hc) t).1 hm
    rw [flatDim, ← hm]

open Classical in
/-- **Proposition 3.11.3** (Whitney's formula, (3.42), p. 323): for an arrangement `A` in an
`n`-dimensional space, `χ_A(x) = ∑_{B ⊆ A central} (-1)^{#B} x^{n - rank(B)}`. -/
@[enumerative_combinatorics "prop_3_11_3"]
theorem charPoly_eq_sum_central [FiniteDimensional K V] :
    A.charPoly = ∑ B ∈ A.hyperplanes.powerset with A.IsCentralSubset B,
      C ((-1 : ℤ) ^ #B) * X ^ (A.dim - A.rankOf B) := by
  rw [A.cpw_charPoly_eq_sum_meet]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [A.cpw_dim_sub_rankOf (Finset.mem_filter.1 hB).2]

/-- Intersecting a hyperplane `H` of the ambient flat `s` with a flat `t ≤ s` not contained in
`H` and meeting it drops the dimension by one (p. 324: each `t ∩ H` in `A^t` is a hyperplane
of `t`). The Lean content is `finrank_direction_inf_add_one` of the definitions file. -/
@[enumerative_combinatorics "lem_3_11_p324_inf_hyperplane_dim"]
theorem finrank_direction_inf_hyperplane_add_one [FiniteDimensional K V]
    {t H : AffineSubspace K V} (htA : t ≤ A.ambient) (hH : H ∈ A.hyperplanes) (htH : ¬ t ≤ H)
    (hne : ((t ⊓ H : AffineSubspace K V) : Set V).Nonempty) :
    finrank K (t ⊓ H).direction + 1 = finrank K t.direction :=
  finrank_direction_inf_add_one htA (A.le_ambient H hH) (A.finrank_hyp H hH) htH hne

open Classical in
/-- For `H₀ ∈ B ⊆ A`, the set `B₁ = {H₀ ∩ H : H ∈ B - {H₀}}` has, in the restriction `A^{H₀}`,
the same intersection as `B` in `A` (p. 325, proof of Proposition 3.11.5). -/
@[enumerative_combinatorics "lem_3_11_p325_restriction_meet"]
theorem meet_restrict_image [FiniteDimensional K V] {H₀ : AffineSubspace K V}
    (h : H₀ ∈ A.hyperplanes) {B : Finset (AffineSubspace K V)} (hH₀B : H₀ ∈ B) :
    (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).meet
        ((B.erase H₀).image (H₀ ⊓ ·)) = A.meet B := by
  change H₀ ⊓ ((B.erase H₀).image (H₀ ⊓ ·)).inf id = A.ambient ⊓ B.inf id
  have hS : H₀ ⊓ (B.erase H₀).inf (id ∘ (H₀ ⊓ ·)) = H₀ ⊓ (B.erase H₀).inf id := by
    refine le_antisymm (inf_le_inf_left _ (Finset.inf_mono_fun fun H _ => inf_le_right)) ?_
    refine le_inf inf_le_left (Finset.le_inf fun H hH => ?_)
    exact inf_le_inf_left _ (Finset.inf_le (f := id) hH)
  rw [Finset.inf_image, hS]
  conv_rhs => rw [← Finset.insert_erase hH₀B, Finset.inf_insert, id, ← inf_assoc,
    inf_eq_right.2 (A.le_ambient H₀ h)]

open Classical in
/-- For a central set `B ⊆ A` containing `H₀`, every `H₀ ∩ H` with `H ∈ B - {H₀}` is a
hyperplane of the restriction `A^{H₀}` (p. 325, proof of Proposition 3.11.5). -/
@[enumerative_combinatorics "lem_3_11_p325_restriction_subset"]
theorem image_inf_subset_restrict [FiniteDimensional K V] {H₀ : AffineSubspace K V}
    (h : H₀ ∈ A.hyperplanes) {B : Finset (AffineSubspace K V)} (hB : B ⊆ A.hyperplanes)
    (hH₀B : H₀ ∈ B) (hBc : A.IsCentralSubset B) :
    (B.erase H₀).image (H₀ ⊓ ·) ⊆
      (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).hyperplanes := by
  intro x hx
  obtain ⟨H, hH, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hHH₀, hHB⟩ := Finset.mem_erase.1 hH
  obtain ⟨p, hp⟩ := hBc
  have hpB : p ∈ B.inf id := ((AffineSubspace.mem_inf_iff _ _ _).1 hp).2
  have hpH₀ : p ∈ H₀ := SetLike.le_def.1 (Finset.inf_le (f := id) hH₀B) hpB
  have hpH : p ∈ H := SetLike.le_def.1 (Finset.inf_le (f := id) hHB) hpB
  have hnot : ¬ H₀ ≤ H := by
    intro hle
    have hd : H₀.direction = H.direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
        (by
          have := A.finrank_hyp H₀ h
          have := A.finrank_hyp H (hB hHB)
          omega)
    exact hHH₀ (AffineSubspace.ext_of_direction_eq hd ⟨p, hpH₀, hpH⟩).symm
  simp only [restrict, Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨H, ⟨hB hHB, hnot⟩, rfl⟩, ⟨p, (AffineSubspace.mem_inf_iff _ _ _).2 ⟨hpH₀, hpH⟩⟩⟩

open Classical in
/-- For a central set `B ⊆ A` containing `H₀`, the set `B₁ = (B - {H₀})^{H₀}` of hyperplanes of
`A^{H₀}` has `rank(B₁) = rank(B) - 1` (p. 325, proof of Proposition 3.11.5). -/
@[enumerative_combinatorics "lem_3_11_p325_restriction_rank"]
theorem rankOf_restrict_image [FiniteDimensional K V] {H₀ : AffineSubspace K V}
    (h : H₀ ∈ A.hyperplanes) {B : Finset (AffineSubspace K V)} (hH₀B : H₀ ∈ B)
    (hBc : A.IsCentralSubset B) :
    (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).rankOf
        ((B.erase H₀).image (H₀ ⊓ ·)) = A.rankOf B - 1 := by
  have hm := A.meet_restrict_image h hH₀B
  have hc : (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).IsCentralSubset
      ((B.erase H₀).image (H₀ ⊓ ·)) := by
    rw [IsCentralSubset, hm]
    exact hBc
  have hd : (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).dim =
      finrank K H₀.direction := rfl
  have hdA : A.dim = finrank K A.ambient.direction := rfl
  have h1 := A.finrank_hyp H₀ h
  rw [rankOf_eq_dim_sub_finrank_meet _ hc, hm, A.rankOf_eq_dim_sub_finrank_meet hBc, hd, hdA]
  omega

omit [Module K V] in
/-- For `f : α → β`, `∑_{D ⊆ S, f(D) = C} (-1)^{#D}` is `(-1)^{#C}` if `C ⊆ f(S)` and `0`
otherwise (expand the product over `c ∈ C` of the sums over nonempty subsets of the fibres). -/
theorem cpw_sum_powerset_image_eq {α β : Type*} [DecidableEq β] (f : α → β)
    (S : Finset α) (C : Finset β) :
    ∑ D ∈ S.powerset with D.image f = C, (-1 : ℤ) ^ #D =
      if C ⊆ S.image f then (-1) ^ #C else 0 := by
  classical
  induction S using Finset.induction_on generalizing C with
  | empty =>
    rw [Finset.sum_filter, Finset.powerset_empty, Finset.sum_singleton, Finset.image_empty]
    simp only [Finset.subset_empty]
    by_cases hC : C = ∅
    · simp [hC]
    · rw [if_neg (Ne.symm hC), if_neg hC]
  | insert a S ha ih =>
    rw [Finset.sum_filter, Finset.sum_powerset_insert ha]
    have hcard : ∀ D ∈ S.powerset, #(insert a D) = #D + 1 := fun D hD =>
      Finset.card_insert_of_notMem fun haD => ha (Finset.mem_powerset.1 hD haD)
    rw [← Finset.sum_filter, ih, Finset.image_insert]
    simp only [Finset.subset_insert_iff]
    by_cases hfa : f a ∈ C
    · have hne : C ≠ C.erase (f a) := fun e => Finset.notMem_erase (f a) C (e ▸ hfa)
      have h2 : ∀ D ∈ S.powerset,
          (if (insert a D).image f = C then (-1 : ℤ) ^ #(insert a D) else 0) =
            -((if D.image f = C then (-1 : ℤ) ^ #D else 0) +
              (if D.image f = C.erase (f a) then (-1 : ℤ) ^ #D else 0)) := by
        intro D hD
        rw [hcard D hD, Finset.image_insert]
        by_cases h1 : D.image f = C
        · rw [if_pos (by rw [h1, Finset.insert_eq_of_mem hfa]), if_pos h1,
            if_neg (h1 ▸ hne)]
          ring
        · by_cases h3 : D.image f = C.erase (f a)
          · rw [if_pos (by rw [h3, Finset.insert_erase hfa]), if_neg h1, if_pos h3]
            ring
          · rw [if_neg h1, if_neg h3, if_neg]
            · ring
            intro e
            by_cases hm : f a ∈ D.image f
            · exact h1 (by rwa [Finset.insert_eq_of_mem hm] at e)
            · exact h3 (by rw [← e, Finset.erase_insert hm])
      rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib, Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter, ih, ih, Finset.card_erase_of_mem hfa]
      obtain ⟨k, hk⟩ : ∃ k, #C = k + 1 :=
        Nat.exists_eq_add_one.2 (Finset.card_pos.2 ⟨_, hfa⟩)
      rw [hk, Nat.add_sub_cancel, pow_succ]
      split_ifs <;> ring
    · have h2 : ∀ D ∈ S.powerset,
          (if (insert a D).image f = C then (-1 : ℤ) ^ #(insert a D) else 0) = 0 := by
        intro D _
        rw [if_neg]
        intro e
        exact hfa (e ▸ Finset.mem_image_of_mem f (Finset.mem_insert_self a D))
      rw [Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]
      simp only [Finset.erase_eq_of_notMem hfa]

omit [Module K V] in
/-- `B ⊆ S \ {a}` if and only if `B ⊆ S` and `a ∉ B`. -/
theorem cpw_subset_erase_iff {α : Type*} [DecidableEq α] {B S : Finset α} {a : α} :
    B ⊆ S.erase a ↔ B ⊆ S ∧ a ∉ B :=
  ⟨fun h => ⟨h.trans (Finset.erase_subset a S), fun ha => Finset.notMem_erase a S (h ha)⟩,
    fun ⟨h, ha⟩ _ hx => Finset.mem_erase.2 ⟨fun e => ha (e ▸ hx), h hx⟩⟩

/-- Every hyperplane of the restriction `A.restrict t` has the form `t ⊓ H` for some
hyperplane `H` of `A` not containing `t`. -/
theorem cpw_mem_restrict_hyperplanes [FiniteDimensional K V] {t c : AffineSubspace K V}
    (ht : (t : Set V).Nonempty) (htA : t ≤ A.ambient) (hc : c ∈ (A.restrict t ht htA).hyperplanes) :
    ∃ H ∈ A.hyperplanes, ¬ t ≤ H ∧ t ⊓ H = c := by
  classical
  unfold restrict at hc
  simp only [Finset.mem_filter, Finset.mem_image] at hc
  obtain ⟨⟨H, ⟨hH, hn⟩, rfl⟩, -⟩ := hc
  exact ⟨H, hH, hn, rfl⟩

open Classical in
/-- For `D ⊆ A - {H₀}`, the set `{H₀ ∩ H : H ∈ D}` has, in the restriction `A^{H₀}`, the same
intersection as `D ∪ {H₀}` in `A`. -/
theorem meet_restrict_image_insert [FiniteDimensional K V] {H₀ : AffineSubspace K V}
    (h : H₀ ∈ A.hyperplanes) {D : Finset (AffineSubspace K V)}
    (hD : D ⊆ A.hyperplanes.erase H₀) :
    (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).meet (D.image (H₀ ⊓ ·)) =
      A.meet (insert H₀ D) := by
  have := A.meet_restrict_image h (Finset.mem_insert_self H₀ D)
  rwa [Finset.erase_insert fun hm => Finset.notMem_erase H₀ _ (hD hm)] at this

open Classical in
/-- Removing `H₀` turns the central sets `B ⊆ A` containing `H₀` into the sets `D ⊆ A - {H₀}`
with `D ∪ {H₀}` central, the intersection of `B` being that of `{H₀ ∩ H : H ∈ D}` in `A^{H₀}`. -/
theorem sum_central_mem_eq_sum_erase [FiniteDimensional K V] {H₀ : AffineSubspace K V}
    (h : H₀ ∈ A.hyperplanes) :
    ∑ B ∈ (A.hyperplanes.powerset.filter A.IsCentralSubset).filter (fun B => H₀ ∈ B),
        C ((-1 : ℤ) ^ #B) * X ^ finrank K (A.meet B).direction =
      ∑ D ∈ (A.hyperplanes.erase H₀).powerset.filter (fun D => A.IsCentralSubset (insert H₀ D)),
        C (-(-1 : ℤ) ^ #D) * X ^ finrank K ((A.restrict H₀ (A.nonempty_hyp H₀ h)
          (A.le_ambient H₀ h)).meet (D.image (H₀ ⊓ ·))).direction := by
  refine Finset.sum_nbij' (fun B => B.erase H₀) (insert H₀) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
    refine ⟨Finset.erase_subset_erase _ hB.1.1, ?_⟩
    rw [Finset.insert_erase hB.2]
    exact hB.1.2
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_powerset] at hD ⊢
    exact ⟨⟨Finset.insert_subset h (hD.1.trans (Finset.erase_subset _ _)), hD.2⟩,
      Finset.mem_insert_self _ _⟩
  · intro B hB
    exact Finset.insert_erase (Finset.mem_filter.1 hB).2
  · intro D hD
    exact Finset.erase_insert fun hm =>
      Finset.notMem_erase H₀ _ ((Finset.mem_powerset.1 (Finset.mem_filter.1 hD).1) hm)
  · intro B hB
    have hH₀B := (Finset.mem_filter.1 hB).2
    have hB' : B.erase H₀ ⊆ A.hyperplanes.erase H₀ :=
      Finset.erase_subset_erase _ (Finset.mem_powerset.1
        (Finset.mem_filter.1 (Finset.mem_filter.1 hB).1).1)
    rw [A.meet_restrict_image_insert h hB', Finset.insert_erase hH₀B,
      ← Finset.card_erase_add_one hH₀B, pow_succ]
    congr 2
    ring

open Classical in
/-- The central sets `B ⊆ A` containing `H₀` contribute `-χ_{A^{H₀}}` to Whitney's formula
(p. 325, proof of Proposition 3.11.5). -/
theorem sum_central_mem_eq_neg_restrict [FiniteDimensional K V] {H₀ : AffineSubspace K V}
    (h : H₀ ∈ A.hyperplanes) :
    ∑ B ∈ (A.hyperplanes.powerset.filter A.IsCentralSubset).filter (fun B => H₀ ∈ B),
        C ((-1 : ℤ) ^ #B) * X ^ finrank K (A.meet B).direction =
      -∑ B ∈ (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).hyperplanes.powerset.filter
          (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).IsCentralSubset,
        C ((-1 : ℤ) ^ #B) * X ^ finrank K
          ((A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).meet B).direction := by
  rw [A.sum_central_mem_eq_sum_erase h]
  set A'' := A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)
  have hmeet : ∀ D ⊆ A.hyperplanes.erase H₀,
      A''.meet (D.image (H₀ ⊓ ·)) = A.meet (insert H₀ D) := fun _ hD =>
    A.meet_restrict_image_insert h hD
  have hins : ∀ D ⊆ A.hyperplanes.erase H₀, insert H₀ D ⊆ A.hyperplanes := fun D hD =>
    Finset.insert_subset h (hD.trans (Finset.erase_subset _ _))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun D => D.image (H₀ ⊓ ·))
    (t := A''.hyperplanes.powerset.filter A''.IsCentralSubset), ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun Cs hCs => ?_
    obtain ⟨hCsA, hCsc⟩ := Finset.mem_filter.1 hCs
    have hCsA := Finset.mem_powerset.1 hCsA
    have hset : ((A.hyperplanes.erase H₀).powerset.filter
          fun D => A.IsCentralSubset (insert H₀ D)).filter (fun D => D.image (H₀ ⊓ ·) = Cs) =
        (A.hyperplanes.erase H₀).powerset.filter (fun D => D.image (H₀ ⊓ ·) = Cs) := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, ?_⟩, h3⟩⟩
      rw [IsCentralSubset, ← hmeet D h1, h3]
      exact hCsc
    rw [hset, Finset.sum_congr rfl fun D hD => by rw [(Finset.mem_filter.1 hD).2],
      ← Finset.sum_mul, ← map_sum, Finset.sum_neg_distrib,
      cpw_sum_powerset_image_eq, if_pos, map_neg, neg_mul]
    intro c hc
    obtain ⟨H, hH, hn, rfl⟩ := A.cpw_mem_restrict_hyperplanes _ _ (hCsA hc)
    exact Finset.mem_image_of_mem _
      (Finset.mem_erase.2 ⟨fun e => hn (e ▸ le_rfl), hH⟩)
  · intro D hD
    obtain ⟨hD1, hD2⟩ := Finset.mem_filter.1 hD
    have hD1 := Finset.mem_powerset.1 hD1
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩
    · have := A.image_inf_subset_restrict h (hins D hD1) (Finset.mem_insert_self H₀ D) hD2
      rwa [Finset.erase_insert fun hm => Finset.notMem_erase H₀ _ (hD1 hm)] at this
    · rw [IsCentralSubset, hmeet D hD1]
      exact hD2

/-- **Proposition 3.11.5** (deletion-restriction, p. 324): for a triple `(A, A', A'')` with
distinguished hyperplane `H₀`, `χ_A(x) = χ_{A'}(x) - χ_{A''}(x)`. The book states it for real
arrangements; the statement and proof hold over any field. -/
@[enumerative_combinatorics "prop_3_11_5"]
theorem charPoly_eq_deletion_sub_restrict [FiniteDimensional K V] {H₀ : AffineSubspace K V}
    (h : H₀ ∈ A.hyperplanes) :
    A.charPoly = (A.deletion H₀).charPoly -
      (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).charPoly := by
  classical
  have hdel : (A.deletion H₀).hyperplanes = A.hyperplanes.erase H₀ := by
    ext H
    simp [deletion, sub]
  rw [A.cpw_charPoly_eq_sum_meet, (A.deletion H₀).cpw_charPoly_eq_sum_meet,
    (A.restrict H₀ _ _).cpw_charPoly_eq_sum_meet,
    ← Finset.sum_filter_add_sum_filter_not _ (fun B => H₀ ∈ B), sub_eq_add_neg, add_comm]
  congr 1
  · refine Finset.sum_congr ?_ fun B _ => rfl
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, hdel, cpw_subset_erase_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · exact A.sum_central_mem_eq_neg_restrict h

end Arrangement

end Field

end EnumerativeCombinatorics
