/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.HyperplaneArrangement.CellTopology
public import EnumerativeCombinatorics.HyperplaneArrangement.DeletionRestriction

/-!
# Regions of a real arrangement (Section 3.11.3)

The regions and relatively bounded regions of a real hyperplane arrangement, their
deletion-restriction recurrences (Lemma 3.11.6), Zaslavsky's theorem (Theorem 3.11.7), and the
region counts of an arrangement in general position (Proposition 3.11.8(b), (c)), from Stanley,
*Enumerative Combinatorics* Vol. 1.

For a hyperplane `H₀` of `A`, the triple of Section 3.11.2 is
`(A, A.deletion H₀, A.restrict H₀ _ _)`. The regions are described through the sign cells of a
choice of equations of the hyperplanes, and relative boundedness of a cell through its cone of
recession directions.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Module Polynomial Finset Pointwise

namespace Arrangement

/-! ### Regions (pp. 325-326) -/

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : Arrangement ℝ V)

/-- Every hyperplane of a real arrangement admits an equation, chosen simultaneously for all
hyperplanes. -/
theorem regions_exists_equations :
    ∃ (φ : AffineSubspace ℝ V → Module.Dual ℝ V) (a : AffineSubspace ℝ V → ℝ),
      ∀ H ∈ A.hyperplanes, (H : Set V) = (A.ambient : Set V) ∩ {x | φ H x = a H} := by
  classical
  refine ⟨fun H => if h : H ∈ A.hyperplanes then (A.exists_dual_eq_inter h).choose else 0,
    fun H => if h : H ∈ A.hyperplanes then (A.exists_dual_eq_inter h).choose_spec.choose else 0,
    fun H hH => ?_⟩
  simp only [dif_pos hH]
  exact (A.exists_dual_eq_inter hH).choose_spec.choose_spec.2

omit [FiniteDimensional ℝ V] in
/-- A sign cell lies in the complement of the hyperplanes. -/
theorem regions_signCell_subset_complement (φ : AffineSubspace ℝ V → Module.Dual ℝ V)
    (a : AffineSubspace ℝ V → ℝ)
    (hφ : ∀ H ∈ A.hyperplanes, (H : Set V) = (A.ambient : Set V) ∩ {x | φ H x = a H})
    (S : Finset (AffineSubspace ℝ V)) :
    {x | x ∈ A.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧
      ∀ H ∈ A.hyperplanes, H ∉ S → φ H x < a H} ⊆ A.complement := by
  rintro x ⟨hxE, hS, hT⟩
  refine ⟨hxE, ?_⟩
  simp only [Set.mem_iUnion, not_exists]
  intro H hH hxH
  have hx : φ H x = a H := ((Set.ext_iff.1 (hφ H hH) x).1 hxH).2
  by_cases hHS : H ∈ S
  · exact (hS H hHS).ne' hx
  · exact (hT H hH hHS).ne hx

omit [FiniteDimensional ℝ V] in
/-- Every point of the complement lies in a sign cell. -/
theorem regions_exists_signCell (φ : AffineSubspace ℝ V → Module.Dual ℝ V)
    (a : AffineSubspace ℝ V → ℝ)
    (hφ : ∀ H ∈ A.hyperplanes, (H : Set V) = (A.ambient : Set V) ∩ {x | φ H x = a H})
    {x : V} (hx : x ∈ A.complement) :
    ∃ S ⊆ A.hyperplanes, x ∈ {x | x ∈ A.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧
      ∀ H ∈ A.hyperplanes, H ∉ S → φ H x < a H} := by
  classical
  refine ⟨A.hyperplanes.filter (fun H => a H < φ H x), Finset.filter_subset _ _, hx.1,
    fun H hH => (Finset.mem_filter.1 hH).2, fun H hH hHS => ?_⟩
  have hne : φ H x ≠ a H := fun h =>
    hx.2 (Set.mem_iUnion₂.2 ⟨H, hH, (Set.ext_iff.1 (hφ H hH) x).2 ⟨hx.1, h⟩⟩)
  exact lt_of_le_of_ne (not_lt.1 fun h => hHS (Finset.mem_filter.2 ⟨hH, h⟩)) hne

omit [FiniteDimensional ℝ V] in
/-- A sign cell is convex. -/
theorem regions_convex_signCell (φ : AffineSubspace ℝ V → Module.Dual ℝ V)
    (a : AffineSubspace ℝ V → ℝ) (S : Finset (AffineSubspace ℝ V)) :
    Convex ℝ {x | x ∈ A.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧
      ∀ H ∈ A.hyperplanes, H ∉ S → φ H x < a H} := by
  intro x hx y hy s t hs ht hst
  refine ⟨A.ambient.convex hx.1 hy.1 hs ht hst, fun H hH => ?_, fun H hH hHS => ?_⟩
  · exact convex_halfSpace_gt (φ H).isLinear (a H) (hx.2.1 H hH) (hy.2.1 H hH) hs ht hst
  · exact convex_halfSpace_lt (φ H).isLinear (a H) (hx.2.2 H hH hHS) (hy.2.2 H hH hHS) hs ht
      hst

/-- A sign cell is the trace of an open set on the ambient flat, and on the complement. -/
theorem regions_signCell_isOpen (φ : AffineSubspace ℝ V → Module.Dual ℝ V)
    (a : AffineSubspace ℝ V → ℝ)
    (hφ : ∀ H ∈ A.hyperplanes, (H : Set V) = (A.ambient : Set V) ∩ {x | φ H x = a H})
    (S : Finset (AffineSubspace ℝ V)) :
    ∃ U : Set V, IsOpen U ∧
      {x | x ∈ A.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧
        ∀ H ∈ A.hyperplanes, H ∉ S → φ H x < a H} = U ∩ A.ambient ∧
      {x | x ∈ A.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧
        ∀ H ∈ A.hyperplanes, H ∉ S → φ H x < a H} = U ∩ A.complement := by
  classical
  refine ⟨(⋂ H ∈ S, {x | a H < φ H x}) ∩ ⋂ H ∈ A.hyperplanes \ S, {x | φ H x < a H}, ?_, ?_, ?_⟩
  · exact (isOpen_biInter_finset fun H _ =>
      isOpen_lt continuous_const (φ H).continuous_of_finiteDimensional).inter
      (isOpen_biInter_finset fun H _ =>
        isOpen_lt (φ H).continuous_of_finiteDimensional continuous_const)
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
      SetLike.mem_coe]
    constructor
    · rintro ⟨hE, h1, h2⟩
      exact ⟨⟨h1, fun H hH => h2 H hH.1 hH.2⟩, hE⟩
    · rintro ⟨⟨h1, h2⟩, hE⟩
      exact ⟨hE, h1, fun H hH hHS => h2 H ⟨hH, hHS⟩⟩
  · ext y
    constructor
    · intro hy
      exact ⟨⟨Set.mem_iInter₂.2 fun H hH => hy.2.1 H hH, Set.mem_iInter₂.2 fun H hH =>
        hy.2.2 H (Finset.mem_sdiff.1 hH).1 (Finset.mem_sdiff.1 hH).2⟩,
        A.regions_signCell_subset_complement φ a hφ S hy⟩
    · rintro ⟨⟨h1, h2⟩, hc⟩
      exact ⟨hc.1, fun H hH => Set.mem_iInter₂.1 h1 H hH,
        fun H hH hHS => Set.mem_iInter₂.1 h2 H (Finset.mem_sdiff.2 ⟨hH, hHS⟩)⟩

/-- The connected component in the complement of a point of a sign cell is that sign cell. -/
theorem regions_connectedComponentIn_eq_signCell (φ : AffineSubspace ℝ V → Module.Dual ℝ V)
    (a : AffineSubspace ℝ V → ℝ)
    (hφ : ∀ H ∈ A.hyperplanes, (H : Set V) = (A.ambient : Set V) ∩ {x | φ H x = a H})
    {S : Finset (AffineSubspace ℝ V)} (hS : S ⊆ A.hyperplanes) {x : V}
    (hx : x ∈ {x | x ∈ A.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧
      ∀ H ∈ A.hyperplanes, H ∉ S → φ H x < a H}) :
    connectedComponentIn A.complement x = {x | x ∈ A.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧
      ∀ H ∈ A.hyperplanes, H ∉ S → φ H x < a H} := by
  let P : {T : Finset (AffineSubspace ℝ V) // T ⊆ A.hyperplanes} → Set V := fun T =>
    {x | x ∈ A.ambient ∧ (∀ H ∈ T.1, a H < φ H x) ∧ ∀ H ∈ A.hyperplanes, H ∉ T.1 → φ H x < a H}
  refine connectedComponentIn_eq_of_iUnion (P := P) (i := ⟨S, hS⟩) ?_ ?_ ?_ ?_ hx
  · ext y
    constructor
    · intro hy
      obtain ⟨T, hT, hyT⟩ := A.regions_exists_signCell φ a hφ hy
      exact Set.mem_iUnion.2 ⟨⟨T, hT⟩, hyT⟩
    · intro hy
      obtain ⟨T, hyT⟩ := Set.mem_iUnion.1 hy
      exact A.regions_signCell_subset_complement φ a hφ T.1 hyT
  · intro T T' hTT'
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨-, h1, h2⟩ ⟨-, h1', h2'⟩
    refine hTT' (Subtype.ext (Finset.ext fun H => ⟨fun hH => ?_, fun hH => ?_⟩))
    · by_contra hH'
      exact lt_asymm (h1 H hH) (h2' H (T.2 hH) hH')
    · by_contra hH'
      exact lt_asymm (h1' H hH) (h2 H (T'.2 hH) hH')
  · exact fun T => (A.regions_convex_signCell φ a T.1).isPreconnected
  · exact fun T => (A.regions_signCell_isOpen φ a hφ T.1).imp fun _ hU => ⟨hU.1, hU.2.2⟩

/-- The regions are the nonempty sign cells, for any choice of equations. -/
theorem regions_mem_iff_signCell (φ : AffineSubspace ℝ V → Module.Dual ℝ V)
    (a : AffineSubspace ℝ V → ℝ)
    (hφ : ∀ H ∈ A.hyperplanes, (H : Set V) = (A.ambient : Set V) ∩ {x | φ H x = a H})
    {R : Set V} :
    R ∈ A.regions ↔ R.Nonempty ∧ ∃ S ⊆ A.hyperplanes,
      R = {x | x ∈ A.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧
        ∀ H ∈ A.hyperplanes, H ∉ S → φ H x < a H} := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨S, hS, hxS⟩ := A.regions_exists_signCell φ a hφ hx
    exact ⟨⟨x, mem_connectedComponentIn hx⟩, S, hS,
      A.regions_connectedComponentIn_eq_signCell φ a hφ hS hxS⟩
  · rintro ⟨⟨x, hx⟩, S, hS, rfl⟩
    exact ⟨x, A.regions_signCell_subset_complement φ a hφ S hx,
      A.regions_connectedComponentIn_eq_signCell φ a hφ hS hx⟩

/-- **Regions are open** (p. 326): every region of a real arrangement is open in the ambient
flat. -/
@[enumerative_combinatorics "lem_3_11_p326_region_open_convex"]
theorem isOpen_preimage_of_mem_regions {R : Set V} (hR : R ∈ A.regions) :
    IsOpen (((↑) : A.ambient → V) ⁻¹' R) := by
  obtain ⟨φ, a, hφ⟩ := A.regions_exists_equations
  obtain ⟨-, S, -, rfl⟩ := (A.regions_mem_iff_signCell φ a hφ).1 hR
  obtain ⟨U, hU, hUE, -⟩ := A.regions_signCell_isOpen φ a hφ S
  rw [hUE]
  convert hU.preimage continuous_subtype_val using 1
  ext x
  simp

/-- **Regions are convex** (p. 326): every region of a real arrangement is convex. -/
@[enumerative_combinatorics "lem_3_11_p326_region_convex"]
theorem convex_of_mem_regions {R : Set V} (hR : R ∈ A.regions) : Convex ℝ R := by
  obtain ⟨φ, a, hφ⟩ := A.regions_exists_equations
  obtain ⟨-, S, -, rfl⟩ := (A.regions_mem_iff_signCell φ a hφ).1 hR
  exact A.regions_convex_signCell φ a S

/-- **Finitely many regions** (p. 326): a real arrangement has finitely many regions, so that
`r(A) = #R(A)` is the number of regions. -/
@[enumerative_combinatorics "lem_3_11_p326_regions_finite"]
theorem finite_regions : A.regions.Finite := by
  obtain ⟨φ, a, hφ⟩ := A.regions_exists_equations
  refine ((A.hyperplanes.powerset : Set (Finset (AffineSubspace ℝ V))).toFinite.image
    (fun S => {x | x ∈ A.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧
      ∀ H ∈ A.hyperplanes, H ∉ S → φ H x < a H})).subset ?_
  intro R hR
  obtain ⟨-, S, hS, rfl⟩ := (A.regions_mem_iff_signCell φ a hφ).1 hR
  exact ⟨S, Finset.mem_coe.2 (Finset.mem_powerset.2 hS), rfl⟩

/-- **Regions are the sign cells** (p. 326): if every hyperplane `H` of `A` is the set of points
of the ambient flat where `φ H = a H`, then the regions of `A` are exactly the nonempty sets of
points `x` of the ambient flat with `a H < φ H x` for `H ∈ S` and `φ H x < a H` for the other
hyperplanes, `S` a set of hyperplanes of `A`. -/
@[enumerative_combinatorics "lem_3_11_p325_regions_sign_cells"]
theorem mem_regions_iff_sign (φ : AffineSubspace ℝ V → Module.Dual ℝ V)
    (a : AffineSubspace ℝ V → ℝ)
    (hφ : ∀ H ∈ A.hyperplanes, (H : Set V) = (A.ambient : Set V) ∩ {x | φ H x = a H})
    {R : Set V} :
    R ∈ A.regions ↔ R.Nonempty ∧ ∃ S ⊆ A.hyperplanes,
      R = {x | x ∈ A.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧
        ∀ H ∈ A.hyperplanes, H ∉ S → φ H x < a H} :=
  A.regions_mem_iff_signCell φ a hφ

/-! #### Deletion, complements and regions -/

omit [FiniteDimensional ℝ V] in
/-- The hyperplanes of `A.deletion H₀` are the hyperplanes of `A` other than `H₀`. -/
theorem rgdel_mem_deletion {H₀ H : AffineSubspace ℝ V} :
    H ∈ (A.deletion H₀).hyperplanes ↔ H ≠ H₀ ∧ H ∈ A.hyperplanes := by
  classical
  simp [deletion, sub]

omit [FiniteDimensional ℝ V] in
/-- Deleting a hyperplane does not change the ambient space. -/
@[simp] theorem rgdel_deletion_ambient (H₀ : AffineSubspace ℝ V) :
    (A.deletion H₀).ambient = A.ambient := rfl

omit [FiniteDimensional ℝ V] in
/-- A vector lies in the lineality space of `B` iff it lies in the direction of the ambient space
and in the direction of every hyperplane of `B`. -/
theorem rgdel_mem_lineality (B : Arrangement ℝ V) {v : V} :
    v ∈ B.lineality ↔ v ∈ B.ambient.direction ∧ ∀ H ∈ B.hyperplanes, v ∈ H.direction := by
  simp [lineality, Submodule.mem_inf, Submodule.mem_finsetInf]

omit [FiniteDimensional ℝ V] in
/-- A point lies in the complement of `B` iff it lies in the ambient space and in no hyperplane of
`B`. -/
theorem rgdel_mem_complement (B : Arrangement ℝ V) {x : V} :
    x ∈ B.complement ↔ x ∈ B.ambient ∧ ∀ H ∈ B.hyperplanes, x ∉ H := by
  simp [complement]

omit [FiniteDimensional ℝ V] in
/-- Every region of `B` is contained in the complement of `B`. -/
theorem rgdel_subset_complement {B : Arrangement ℝ V} {R : Set V} (hR : R ∈ B.regions) :
    R ⊆ B.complement := by
  obtain ⟨x, -, rfl⟩ := hR
  exact connectedComponentIn_subset _ _

omit [FiniteDimensional ℝ V] in
/-- Every region of `B` is contained in the ambient space of `B`. -/
theorem rgdel_subset_ambient {B : Arrangement ℝ V} {R : Set V} (hR : R ∈ B.regions) :
    R ⊆ B.ambient := fun _ hx => ((B.rgdel_mem_complement).1 (rgdel_subset_complement hR hx)).1

omit [FiniteDimensional ℝ V] in
/-- Every region of an arrangement is nonempty. -/
theorem rgdel_nonempty {B : Arrangement ℝ V} {R : Set V} (hR : R ∈ B.regions) : R.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact ⟨x, mem_connectedComponentIn hx⟩

omit [FiniteDimensional ℝ V] in
/-- Two regions of an arrangement that intersect are equal. -/
theorem rgdel_eq_of_inter {B : Arrangement ℝ V} {R₁ R₂ : Set V} (h₁ : R₁ ∈ B.regions)
    (h₂ : R₂ ∈ B.regions) (h : (R₁ ∩ R₂).Nonempty) : R₁ = R₂ := by
  obtain ⟨x, -, rfl⟩ := h₁
  obtain ⟨y, -, rfl⟩ := h₂
  obtain ⟨z, hz1, hz2⟩ := h
  exact (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm

/-- Equations for all hyperplanes, with a prescribed equation for `H₀`. -/
theorem rgdel_exists_eqns {H₀ : AffineSubspace ℝ V} (φ₀ : Module.Dual ℝ V) (a₀ : ℝ)
    (hH₀ : (H₀ : Set V) = (A.ambient : Set V) ∩ {x | φ₀ x = a₀}) :
    ∃ φ : AffineSubspace ℝ V → Module.Dual ℝ V, ∃ a : AffineSubspace ℝ V → ℝ,
      φ H₀ = φ₀ ∧ a H₀ = a₀ ∧
      ∀ H ∈ A.hyperplanes, (H : Set V) = (A.ambient : Set V) ∩ {x | φ H x = a H} := by
  classical
  have : ∀ H ∈ A.hyperplanes, ∃ φ : Module.Dual ℝ V, ∃ a : ℝ,
      (H : Set V) = (A.ambient : Set V) ∩ {x | φ x = a} := fun H hH => by
    obtain ⟨φ, a, -, h⟩ := A.exists_dual_eq_inter hH
    exact ⟨φ, a, h⟩
  choose! φ a hφ using this
  refine ⟨Function.update φ H₀ φ₀, Function.update a H₀ a₀, by simp, by simp, fun H hH => ?_⟩
  by_cases hH' : H = H₀
  · subst hH'
    simpa using hH₀
  · simpa [Function.update_of_ne hH'] using hφ H hH

omit [FiniteDimensional ℝ V] in
/-- The equation of `H₀` is not constant on the ambient flat. -/
theorem rgdel_exists_ne_zero {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    (φ₀ : Module.Dual ℝ V) (a₀ : ℝ)
    (hH₀ : (H₀ : Set V) = (A.ambient : Set V) ∩ {x | φ₀ x = a₀}) :
    ∃ v ∈ A.ambient.direction, φ₀ v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hdir := direction_eq_inf_ker hH₀ (A.nonempty_hyp H₀ h)
  have heq : H₀.direction = A.ambient.direction := by
    rw [hdir]
    exact inf_eq_left.2 fun v hv => LinearMap.mem_ker.2 (hcon v hv)
  have := A.finrank_hyp H₀ h
  rw [heq] at this
  omega

/-- **Regions cut by `H₀`** (proof of Lemma 3.11.6, p. 327): for a triple `(A, A', A'')` with
distinguished hyperplane `H₀ = {x ∈ ambient : φ₀ x = a₀}`, a region `R'` of `A'` meets `H₀` if
and only if it has points on both sides of `H₀`. -/
@[enumerative_combinatorics "lem_3_11_p326_region_cut"]
theorem inter_nonempty_iff_of_mem_regions_deletion {H₀ : AffineSubspace ℝ V}
    (h : H₀ ∈ A.hyperplanes) (φ₀ : Module.Dual ℝ V) (a₀ : ℝ)
    (hH₀ : (H₀ : Set V) = (A.ambient : Set V) ∩ {x | φ₀ x = a₀}) {R' : Set V}
    (hR' : R' ∈ (A.deletion H₀).regions) :
    (R' ∩ H₀).Nonempty ↔
      (R' ∩ {x | a₀ < φ₀ x}).Nonempty ∧ (R' ∩ {x | φ₀ x < a₀}).Nonempty := by
  have hR'E : R' ⊆ A.ambient := rgdel_subset_ambient (B := A.deletion H₀) hR'
  constructor
  · rintro ⟨p, hpR, hpH⟩
    have hpE : p ∈ A.ambient := hR'E hpR
    have hp0 : φ₀ p = a₀ := ((Set.ext_iff.1 hH₀ p).1 hpH).2
    obtain ⟨v, hvE, hv⟩ := A.rgdel_exists_ne_zero h φ₀ a₀ hH₀
    have hopen : IsOpen (((↑) : A.ambient → V) ⁻¹' R') :=
      (A.deletion H₀).isOpen_preimage_of_mem_regions hR'
    let f : ℝ → A.ambient := fun t =>
      ⟨t • v +ᵥ p, AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hvE) hpE⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      fun_prop
    have h0 : (0 : ℝ) ∈ f ⁻¹' (((↑) : A.ambient → V) ⁻¹' R') := by
      simp [f, hpR]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hf) 0 h0
    have hmem : ∀ t : ℝ, |t| < ε → t • v + p ∈ R' := fun t ht =>
      hball (by simpa [Real.dist_eq] using ht)
    have hval : ∀ t : ℝ, φ₀ (t • v + p) = t * φ₀ v + a₀ := fun t => by
      simp [hp0]
    have h1 : |ε / 2| < ε := (abs_of_pos (half_pos hε)).trans_lt (half_lt_self hε)
    have h2 : |-(ε / 2)| < ε := by rwa [abs_neg]
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · refine ⟨⟨_, hmem _ h2, ?_⟩, ⟨_, hmem _ h1, ?_⟩⟩ <;>
        simp only [Set.mem_ofPred_eq, hval] <;> nlinarith
    · refine ⟨⟨_, hmem _ h1, ?_⟩, ⟨_, hmem _ h2, ?_⟩⟩ <;>
        simp only [Set.mem_ofPred_eq, hval] <;> nlinarith
  · rintro ⟨⟨y, hyR, hy⟩, ⟨z, hzR, hz⟩⟩
    have hconv := (A.deletion H₀).convex_of_mem_regions hR'
    have hcont : ContinuousOn φ₀ R' :=
      (LinearMap.continuous_of_finiteDimensional φ₀).continuousOn
    obtain ⟨w, hwR, hw⟩ := hconv.isPreconnected.intermediate_value hzR hyR hcont
      ⟨hz.le, hy.le⟩
    refine ⟨w, hwR, ?_⟩
    rw [hH₀]
    exact ⟨hR'E hwR, hw⟩

/-- **Regions of `A` from regions of `A'`** (proof of Lemma 3.11.6, p. 327): for a triple
`(A, A', A'')` with distinguished hyperplane `H₀ = {x ∈ ambient : φ₀ x = a₀}`, the regions of `A`
are exactly the nonempty sets `R' ∩ {a₀ < φ₀}` and `R' ∩ {φ₀ < a₀}` for regions `R'` of `A'`. -/
@[enumerative_combinatorics "lem_3_11_p326_regions_deletion"]
theorem mem_regions_iff_deletion {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    (φ₀ : Module.Dual ℝ V) (a₀ : ℝ)
    (hH₀ : (H₀ : Set V) = (A.ambient : Set V) ∩ {x | φ₀ x = a₀}) {R : Set V} :
    R ∈ A.regions ↔ R.Nonempty ∧ ∃ R' ∈ (A.deletion H₀).regions,
      (R = R' ∩ {x | a₀ < φ₀ x} ∨ R = R' ∩ {x | φ₀ x < a₀}) := by
  classical
  obtain ⟨φ, a, hφ₀, ha₀, hφ⟩ := A.rgdel_exists_eqns φ₀ a₀ hH₀
  have hφ' : ∀ H ∈ (A.deletion H₀).hyperplanes,
      (H : Set V) = ((A.deletion H₀).ambient : Set V) ∩ {x | φ H x = a H} :=
    fun H hH => hφ H ((A.rgdel_mem_deletion).1 hH).2
  have key1 : ∀ S' ⊆ (A.deletion H₀).hyperplanes,
      {x | x ∈ A.ambient ∧ (∀ H ∈ insert H₀ S', a H < φ H x) ∧
        ∀ H ∈ A.hyperplanes, H ∉ insert H₀ S' → φ H x < a H} =
      {x | x ∈ (A.deletion H₀).ambient ∧ (∀ H ∈ S', a H < φ H x) ∧
        ∀ H ∈ (A.deletion H₀).hyperplanes, H ∉ S' → φ H x < a H} ∩ {x | a₀ < φ₀ x} := by
    intro S' hS'
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.forall_mem_insert, hφ₀, ha₀]
    simp only [Finset.mem_insert, not_or, A.rgdel_mem_deletion, rgdel_deletion_ambient]
    constructor
    · rintro ⟨hx, ⟨h0, hS⟩, hn⟩
      exact ⟨⟨hx, hS, fun H ⟨hne, hH⟩ hHS => hn H hH ⟨hne, hHS⟩⟩, h0⟩
    · rintro ⟨⟨hx, hS, hn⟩, h0⟩
      exact ⟨hx, ⟨h0, hS⟩, fun H hH ⟨hne, hHS⟩ => hn H ⟨hne, hH⟩ hHS⟩
  have key2 : ∀ S' ⊆ (A.deletion H₀).hyperplanes,
      {x | x ∈ A.ambient ∧ (∀ H ∈ S', a H < φ H x) ∧
        ∀ H ∈ A.hyperplanes, H ∉ S' → φ H x < a H} =
      {x | x ∈ (A.deletion H₀).ambient ∧ (∀ H ∈ S', a H < φ H x) ∧
        ∀ H ∈ (A.deletion H₀).hyperplanes, H ∉ S' → φ H x < a H} ∩ {x | φ₀ x < a₀} := by
    intro S' hS'
    have hH₀S' : H₀ ∉ S' := fun hm => ((A.rgdel_mem_deletion).1 (hS' hm)).1 rfl
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A.rgdel_mem_deletion, rgdel_deletion_ambient]
    constructor
    · rintro ⟨hx, hS, hn⟩
      have h0 := hn H₀ h hH₀S'
      rw [hφ₀, ha₀] at h0
      exact ⟨⟨hx, hS, fun H ⟨_, hH⟩ hHS => hn H hH hHS⟩, h0⟩
    · rintro ⟨⟨hx, hS, hn⟩, h0⟩
      refine ⟨hx, hS, fun H hH hHS => ?_⟩
      by_cases hHH : H = H₀
      · subst hHH
        rw [hφ₀, ha₀]
        exact h0
      · exact hn H ⟨hHH, hH⟩ hHS
  rw [A.mem_regions_iff_sign φ a hφ]
  constructor
  · rintro ⟨hne, S, hS, rfl⟩
    have hS' : S.erase H₀ ⊆ (A.deletion H₀).hyperplanes := fun H hH =>
      (A.rgdel_mem_deletion).2 ⟨Finset.ne_of_mem_erase hH, hS (Finset.mem_of_mem_erase hH)⟩
    by_cases hH0S : H₀ ∈ S
    · rw [← Finset.insert_erase hH0S, key1 _ hS'] at hne ⊢
      exact ⟨hne, _, ((A.deletion H₀).mem_regions_iff_sign φ a hφ').2
        ⟨hne.mono Set.inter_subset_left, _, hS', rfl⟩, Or.inl rfl⟩
    · rw [Finset.erase_eq_of_notMem hH0S] at hS'
      rw [key2 _ hS'] at hne ⊢
      exact ⟨hne, _, ((A.deletion H₀).mem_regions_iff_sign φ a hφ').2
        ⟨hne.mono Set.inter_subset_left, _, hS', rfl⟩, Or.inr rfl⟩
  · rintro ⟨hne, R', hR', hor⟩
    obtain ⟨-, S', hS', rfl⟩ := ((A.deletion H₀).mem_regions_iff_sign φ a hφ').1 hR'
    have hS'A : S' ⊆ A.hyperplanes := fun H hH => ((A.rgdel_mem_deletion).1 (hS' hH)).2
    rcases hor with rfl | rfl
    · exact ⟨hne, insert H₀ S', Finset.insert_subset_iff.2 ⟨h, hS'A⟩, (key1 S' hS').symm⟩
    · exact ⟨hne, S', hS'A, (key2 S' hS').symm⟩

/-- The hyperplanes of the restriction of `A` to a hyperplane `H₀ ∈ A` are the nonempty
intersections `H₀ ⊓ H` with `H` a hyperplane of `A` not containing `H₀`. -/
theorem rgdel_mem_restrict {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    {G : AffineSubspace ℝ V} :
    G ∈ (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).hyperplanes ↔
      (∃ H ∈ A.hyperplanes, ¬ H₀ ≤ H ∧ H₀ ⊓ H = G) ∧ (G : Set V).Nonempty := by
  classical
  simp [restrict, and_assoc]

/-- The complement of the restriction is the trace on `H₀` of the complement of the deletion. -/
theorem rgdel_mem_complement_restrict {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    {x : V} :
    x ∈ (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).complement ↔
      x ∈ (H₀ : Set V) ∧ x ∈ (A.deletion H₀).complement := by
  rw [rgdel_mem_complement, rgdel_mem_complement]
  simp only [rgdel_deletion_ambient, A.rgdel_mem_deletion, A.rgdel_mem_restrict h]
  change x ∈ H₀ ∧ _ ↔ _
  constructor
  · rintro ⟨hx, hG⟩
    refine ⟨hx, A.le_ambient H₀ h hx, fun H ⟨hne, hH⟩ hxH => ?_⟩
    have hle : ¬ H₀ ≤ H := fun hle => hne (A.eq_of_le_of_mem h hH hle).symm
    exact hG (H₀ ⊓ H) ⟨⟨H, hH, hle, rfl⟩, ⟨x, hx, hxH⟩⟩ ⟨hx, hxH⟩
  · rintro ⟨hx, -, hH⟩
    refine ⟨hx, ?_⟩
    rintro G ⟨⟨H, hHA, hle, rfl⟩, -⟩ hxG
    have hne : H ≠ H₀ := fun he => hle (he ▸ le_rfl)
    exact hH H ⟨hne, hHA⟩ hxG.2

/-- A region is the trace on the ambient flat of an open set. -/
theorem rgdel_exists_isOpen {B : Arrangement ℝ V} {R : Set V} (hR : R ∈ B.regions) :
    ∃ U : Set V, IsOpen U ∧ R = U ∩ B.ambient := by
  obtain ⟨φ, a, hφ⟩ := B.regions_exists_equations
  obtain ⟨-, S, -, rfl⟩ := (B.regions_mem_iff_signCell φ a hφ).1 hR
  obtain ⟨U, hU, hUE, -⟩ := B.regions_signCell_isOpen φ a hφ S
  exact ⟨U, hU, hUE⟩

/-- **Regions of `A''` from regions of `A'`** (proof of Lemma 3.11.6, p. 327): for a triple
`(A, A', A'')` with distinguished hyperplane `H₀`, the regions of `A''` are exactly the nonempty
sets `R' ∩ H₀` for regions `R'` of `A'`. -/
@[enumerative_combinatorics "lem_3_11_p326_regions_restriction"]
theorem regions_restrict {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes) :
    (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).regions =
      {R | R.Nonempty ∧ ∃ R' ∈ (A.deletion H₀).regions, R = R' ∩ (H₀ : Set V)} := by
  have hcc : ∀ R' ∈ (A.deletion H₀).regions, ∀ x ∈ R' ∩ (H₀ : Set V),
      connectedComponentIn
        (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).complement x = R' ∩ H₀ := by
    intro R' hR' x hx
    let P : (A.deletion H₀).regions → Set V := fun R => R.1 ∩ H₀
    refine connectedComponentIn_eq_of_iUnion (P := P) (i := ⟨R', hR'⟩) ?_ ?_ ?_ ?_ hx
    · ext y
      rw [A.rgdel_mem_complement_restrict h, Set.mem_iUnion]
      constructor
      · rintro ⟨hyH, hyc⟩
        exact ⟨⟨_, ⟨y, hyc, rfl⟩⟩, mem_connectedComponentIn hyc, hyH⟩
      · rintro ⟨R, hyR, hyH⟩
        exact ⟨hyH, rgdel_subset_complement R.2 hyR⟩
    · intro R₁ R₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro y ⟨hy1, -⟩ ⟨hy2, -⟩
      exact hne (Subtype.ext (rgdel_eq_of_inter R₁.2 R₂.2 ⟨y, hy1, hy2⟩))
    · intro R
      exact (((A.deletion H₀).convex_of_mem_regions R.2).inter H₀.convex).isPreconnected
    · intro R
      obtain ⟨U, hU, hRU⟩ := rgdel_exists_isOpen R.2
      refine ⟨U, hU, ?_⟩
      ext y
      simp only [P, Set.mem_inter_iff, A.rgdel_mem_complement_restrict h]
      constructor
      · rintro ⟨hyR, hyH⟩
        exact ⟨(hRU ▸ hyR : y ∈ U ∩ _).1, hyH, rgdel_subset_complement R.2 hyR⟩
      · rintro ⟨hyU, hyH, -⟩
        refine ⟨?_, hyH⟩
        rw [hRU]
        exact ⟨hyU, A.le_ambient H₀ h hyH⟩
  ext R
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := (A.rgdel_mem_complement_restrict h).1 hx
    refine ⟨⟨x, mem_connectedComponentIn hx⟩, _, ⟨x, hx'.2, rfl⟩, ?_⟩
    exact hcc _ ⟨x, hx'.2, rfl⟩ x ⟨mem_connectedComponentIn hx'.2, hx'.1⟩
  · rintro ⟨⟨x, hx⟩, R', hR', rfl⟩
    refine ⟨x, (A.rgdel_mem_complement_restrict h).2 ⟨hx.2, rgdel_subset_complement hR' hx.1⟩,
      hcc R' hR' x hx⟩

/-- **Relatively bounded = bounded for essential arrangements** (p. 326): if `A` is essential,
then a set is relatively bounded if and only if it is bounded. -/
@[enumerative_combinatorics "lem_3_11_p326_rel_bounded_essential"]
theorem isRelBounded_iff_isBounded_of_isEssential (hA : A.IsEssential) (R : Set V) :
    A.IsRelBounded R ↔ Bornology.IsBounded R := by
  have hle : finrank ℝ A.lineality ≤ A.dim := Submodule.finrank_mono inf_le_left
  have h0 : A.lineality = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    unfold IsEssential rank at hA
    omega
  unfold IsRelBounded
  rw [h0, Submodule.bot_coe]
  simp only [Set.add_singleton, add_zero, Set.image_id']
  exact ⟨fun ⟨B, hB, h⟩ => hB.subset h, fun h => ⟨R, h, subset_rfl⟩⟩

/-! #### Counting regions through the regions of the deletion -/

omit [FiniteDimensional ℝ V] in
open Classical in
/-- Counting the nonempty traces `R' ∩ Q` (satisfying `P`) of the regions `R'` of `B`. -/
theorem rgdel_ncard_inter {B : Arrangement ℝ V} (hF : B.regions.Finite) (Q : Set V)
    (P : Set V → Prop) :
    {R | R.Nonempty ∧ P R ∧ ∃ R' ∈ B.regions, R = R' ∩ Q}.ncard =
      ∑ R' ∈ hF.toFinset, if (R' ∩ Q).Nonempty ∧ P (R' ∩ Q) then 1 else 0 := by
  classical
  rw [← Finset.card_filter]
  have hinj : Set.InjOn (· ∩ Q)
      ↑(hF.toFinset.filter fun R' => (R' ∩ Q).Nonempty ∧ P (R' ∩ Q)) := by
    intro R₁ h₁ R₂ h₂ heq
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₁ h₂
    obtain ⟨x, hx1, hxQ⟩ := h₁.2.1
    have hx2 : x ∈ R₂ ∩ Q := (show R₁ ∩ Q = R₂ ∩ Q from heq) ▸ ⟨hx1, hxQ⟩
    exact rgdel_eq_of_inter h₁.1 h₂.1 ⟨x, hx1, hx2.1⟩
  rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
  congr 1
  ext R
  simp only [Finset.coe_image, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hne, hP, R', hR', rfl⟩
    exact ⟨R', ⟨hR', hne, hP⟩, rfl⟩
  · rintro ⟨R', ⟨hR', hne, hP⟩, rfl⟩
    exact ⟨hne, hP, R', hR', rfl⟩

omit [FiniteDimensional ℝ V] in
open Classical in
/-- Counting the regions of `B` satisfying `P`. -/
theorem rgdel_ncard_sep {B : Arrangement ℝ V} (hF : B.regions.Finite) (P : Set V → Prop) :
    {R ∈ B.regions | P R}.ncard = ∑ R' ∈ hF.toFinset, if P R' then 1 else 0 := by
  classical
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext R
  simp

open Classical in
/-- Counting the regions of `A` satisfying `P` through the regions of the deletion. -/
theorem rgdel_ncard_sep_of_deletion {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    (φ₀ : Module.Dual ℝ V) (a₀ : ℝ)
    (hH₀ : (H₀ : Set V) = (A.ambient : Set V) ∩ {x | φ₀ x = a₀})
    (hF : (A.deletion H₀).regions.Finite) (P : Set V → Prop) :
    {R ∈ A.regions | P R}.ncard = ∑ R' ∈ hF.toFinset,
      ((if (R' ∩ {x | a₀ < φ₀ x}).Nonempty ∧ P (R' ∩ {x | a₀ < φ₀ x}) then 1 else 0) +
        (if (R' ∩ {x | φ₀ x < a₀}).Nonempty ∧ P (R' ∩ {x | φ₀ x < a₀}) then 1 else 0)) := by
  have hsplit : {R ∈ A.regions | P R} =
      {R | R.Nonempty ∧ P R ∧ ∃ R' ∈ (A.deletion H₀).regions, R = R' ∩ {x | a₀ < φ₀ x}} ∪
      {R | R.Nonempty ∧ P R ∧ ∃ R' ∈ (A.deletion H₀).regions, R = R' ∩ {x | φ₀ x < a₀}} := by
    ext R
    simp only [Set.mem_union, Set.mem_ofPred_eq,
      A.mem_regions_iff_deletion h φ₀ a₀ hH₀]
    constructor
    · rintro ⟨⟨hne, R', hR', h1 | h1⟩, hP⟩
      · exact Or.inl ⟨hne, hP, R', hR', h1⟩
      · exact Or.inr ⟨hne, hP, R', hR', h1⟩
    · rintro (⟨hne, hP, R', hR', h1⟩ | ⟨hne, hP, R', hR', h1⟩)
      · exact ⟨⟨hne, R', hR', Or.inl h1⟩, hP⟩
      · exact ⟨⟨hne, R', hR', Or.inr h1⟩, hP⟩
  have hsub1 : {R | R.Nonempty ∧ P R ∧
      ∃ R' ∈ (A.deletion H₀).regions, R = R' ∩ {x | a₀ < φ₀ x}} ⊆ A.regions := by
    rintro R ⟨hne, -, R', hR', h1⟩
    exact (A.mem_regions_iff_deletion h φ₀ a₀ hH₀).2 ⟨hne, R', hR', Or.inl h1⟩
  have hsub2 : {R | R.Nonempty ∧ P R ∧
      ∃ R' ∈ (A.deletion H₀).regions, R = R' ∩ {x | φ₀ x < a₀}} ⊆ A.regions := by
    rintro R ⟨hne, -, R', hR', h1⟩
    exact (A.mem_regions_iff_deletion h φ₀ a₀ hH₀).2 ⟨hne, R', hR', Or.inr h1⟩
  have hdisj : Disjoint
      {R | R.Nonempty ∧ P R ∧ ∃ R' ∈ (A.deletion H₀).regions, R = R' ∩ {x | a₀ < φ₀ x}}
      {R | R.Nonempty ∧ P R ∧ ∃ R' ∈ (A.deletion H₀).regions, R = R' ∩ {x | φ₀ x < a₀}} := by
    rw [Set.disjoint_left]
    rintro R ⟨⟨x, hx⟩, -, R₁, -, rfl⟩ ⟨-, -, R₂, -, h2⟩
    have hx2 : x ∈ R₂ ∩ {x | φ₀ x < a₀} := h2 ▸ hx
    exact lt_asymm (show a₀ < φ₀ x from hx.2) (show φ₀ x < a₀ from hx2.2)
  rw [hsplit, Set.ncard_union_eq hdisj (A.finite_regions.subset hsub1)
    (A.finite_regions.subset hsub2), rgdel_ncard_inter hF, rgdel_ncard_inter hF,
    ← Finset.sum_add_distrib]

open Classical in
/-- Counting the regions of the restriction satisfying `P` through the regions of the
deletion. -/
theorem rgdel_ncard_sep_of_restrict {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    (hF : (A.deletion H₀).regions.Finite) (P : Set V → Prop) :
    {R ∈ (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).regions | P R}.ncard =
      ∑ R' ∈ hF.toFinset, if (R' ∩ (H₀ : Set V)).Nonempty ∧ P (R' ∩ H₀) then 1 else 0 := by
  rw [← rgdel_ncard_inter hF (H₀ : Set V) P, A.regions_restrict h]
  congr 1
  ext R
  simp only [Set.mem_ofPred_eq]
  tauto

/-- **Lemma 3.11.6**, first recurrence (p. 326): for a triple `(A, A', A'')` of real
arrangements with distinguished hyperplane `H₀`, `r(A) = r(A') + r(A'')`. -/
@[enumerative_combinatorics "lem_3_11_6a"]
theorem numRegions_eq_add {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes) :
    A.numRegions = (A.deletion H₀).numRegions +
      (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).numRegions := by
  obtain ⟨φ₀, a₀, -, hH₀⟩ := A.exists_dual_eq_inter h
  have hF := (A.deletion H₀).finite_regions
  have h1 := A.rgdel_ncard_sep_of_deletion h φ₀ a₀ hH₀ hF (fun _ => True)
  have h2 := rgdel_ncard_sep hF (fun _ => True)
  have h3 := A.rgdel_ncard_sep_of_restrict h hF (fun _ => True)
  simp only [Set.ofPred_mem_eq, and_true] at h1 h2 h3
  rw [numRegions, numRegions, numRegions, h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R' hR' => ?_
  rw [Set.Finite.mem_toFinset] at hR'
  rw [A.inter_nonempty_iff_of_mem_regions_deletion h φ₀ a₀ hH₀ hR']
  have hor : (R' ∩ {x | a₀ < φ₀ x}).Nonempty ∨ (R' ∩ {x | φ₀ x < a₀}).Nonempty := by
    obtain ⟨x, hx⟩ := rgdel_nonempty hR'
    rcases lt_trichotomy (φ₀ x) a₀ with hlt | heq | hgt
    · exact Or.inr ⟨x, hx, hlt⟩
    · have hxH : (R' ∩ (H₀ : Set V)).Nonempty := by
        refine ⟨x, hx, ?_⟩
        rw [hH₀]
        exact ⟨rgdel_subset_ambient hR' hx, heq⟩
      exact Or.inl ((A.inter_nonempty_iff_of_mem_regions_deletion h φ₀ a₀ hH₀ hR').1 hxH).1
    · exact Or.inl ⟨x, hx, hgt⟩
  by_cases hp : (R' ∩ {x | a₀ < φ₀ x}).Nonempty <;>
    by_cases hn : (R' ∩ {x | φ₀ x < a₀}).Nonempty <;> simp_all

/-! #### Relative boundedness of sign cells -/

omit [FiniteDimensional ℝ V] in
open Classical in
/-- A sign cell written with one strict inequality per hyperplane. -/
theorem rgdel_signed_cell (B : Arrangement ℝ V) (φ : AffineSubspace ℝ V → Module.Dual ℝ V)
    (a : AffineSubspace ℝ V → ℝ) {S : Finset (AffineSubspace ℝ V)} (hS : S ⊆ B.hyperplanes)
    (ψ : B.hyperplanes → Module.Dual ℝ V) (c : B.hyperplanes → ℝ)
    (hψ : ∀ i, ψ i = if i.1 ∈ S then φ i.1 else -φ i.1)
    (hc : ∀ i, c i = if i.1 ∈ S then a i.1 else -a i.1) :
    {x | x ∈ B.ambient ∧ (∀ H ∈ S, a H < φ H x) ∧ ∀ H ∈ B.hyperplanes, H ∉ S → φ H x < a H} =
      {x | x ∈ B.ambient ∧ ∀ i, c i < ψ i x} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ i => ?_, fun h => ⟨fun H hH => ?_,
    fun H hH hHS => ?_⟩⟩
  · rw [hψ, hc]
    by_cases hi : i.1 ∈ S
    · simp only [if_pos hi]
      exact h1 _ hi
    · simp only [if_neg hi, LinearMap.neg_apply, neg_lt_neg_iff]
      exact h2 _ i.2 hi
  · have := h ⟨H, hS hH⟩
    rw [hψ, hc] at this
    simp only [if_pos hH] at this
    exact this
  · have := h ⟨H, hH⟩
    rw [hψ, hc] at this
    simp only [if_neg hHS, LinearMap.neg_apply, neg_lt_neg_iff] at this
    exact this

omit [FiniteDimensional ℝ V] in
/-- The lineality space in terms of signed equations of the hyperplanes. -/
theorem rgdel_mem_lineality_signed (B : Arrangement ℝ V)
    (φ : AffineSubspace ℝ V → Module.Dual ℝ V) (a : AffineSubspace ℝ V → ℝ)
    (hφ : ∀ H ∈ B.hyperplanes, (H : Set V) = (B.ambient : Set V) ∩ {x | φ H x = a H})
    (ψ : B.hyperplanes → Module.Dual ℝ V) (hψ : ∀ i, ψ i = φ i.1 ∨ ψ i = -φ i.1) (v : V) :
    v ∈ B.lineality ↔ v ∈ B.ambient.direction ∧ ∀ i, ψ i v = 0 := by
  rw [rgdel_mem_lineality]
  have hdir : ∀ H ∈ B.hyperplanes, H.direction = B.ambient.direction ⊓ LinearMap.ker (φ H) :=
    fun H hH => direction_eq_inf_ker (hφ H hH) (B.nonempty_hyp H hH)
  constructor
  · rintro ⟨hv, hH⟩
    refine ⟨hv, fun i => ?_⟩
    have := hH i.1 i.2
    rw [hdir i.1 i.2] at this
    have h0 : φ i.1 v = 0 := (Submodule.mem_inf.1 this).2
    rcases hψ i with h' | h' <;> simp [h', h0]
  · rintro ⟨hv, hi⟩
    refine ⟨hv, fun H hH => ?_⟩
    rw [hdir H hH]
    refine Submodule.mem_inf.2 ⟨hv, LinearMap.mem_ker.2 ?_⟩
    have := hi ⟨H, hH⟩
    rcases hψ ⟨H, hH⟩ with h' | h' <;> simpa [h'] using this

/-- Relative boundedness of a nonempty cell, through its recession directions, for a subspace
`L` described by the equations of the cell. -/
theorem rgdel_relBounded_iff {ι : Type*} [Finite ι] (E : AffineSubspace ℝ V)
    (ψ : ι → Module.Dual ℝ V) (c : ι → ℝ) (L : Submodule ℝ V)
    (hL : ∀ v, v ∈ L ↔ v ∈ E.direction ∧ ∀ i, ψ i v = 0) {C : Set V}
    (hC : C = {x | x ∈ E ∧ ∀ i, c i < ψ i x}) (hne : C.Nonempty) :
    (∃ B : Set V, Bornology.IsBounded B ∧ C ⊆ B + (L : Set V)) ↔
      ∀ d ∈ E.direction, (∀ i, 0 ≤ ψ i d) → ∀ i, ψ i d = 0 := by
  have hL' : L = E.direction ⊓ ⨅ i, LinearMap.ker (ψ i) := by
    ext v
    simp [hL, Submodule.mem_iInf]
  subst hC hL'
  exact exists_isBounded_subset_add_iff E ψ c hne

omit [FiniteDimensional ℝ V] in
/-- If the cone `{d ∈ P | ψ ≥ 0}` meets `ker φ₀` trivially, then it is trivial on one of the two
closed half-spaces `φ₀ ≥ 0`, `φ₀ ≤ 0`. -/
theorem rgdel_cone_half {ι : Type*} (P : Submodule ℝ V) (ψ : ι → Module.Dual ℝ V)
    (φ₀ : Module.Dual ℝ V) (hz' : ∀ d ∈ P, φ₀ d = 0 → (∀ i, 0 ≤ ψ i d) → ∀ i, ψ i d = 0) :
    (∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → 0 ≤ φ₀ d → ∀ i, ψ i d = 0) ∨
      ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → φ₀ d ≤ 0 → ∀ i, ψ i d = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨d, hd, hDd, hφd, i, hi⟩, ⟨e, he, hDe, hφe, k, hk⟩⟩ := hc
  have hφd' : 0 < φ₀ d := lt_of_le_of_ne hφd fun h0 => hi (hz' d hd h0.symm hDd i)
  have hφe' : φ₀ e < 0 := lt_of_le_of_ne hφe fun h0 => hk (hz' e he h0 hDe k)
  have hf : φ₀ d • e + (-φ₀ e) • d ∈ P := P.add_mem (P.smul_mem _ he) (P.smul_mem _ hd)
  have hf0 : φ₀ (φ₀ d • e + (-φ₀ e) • d) = 0 := by
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hfD : ∀ j, 0 ≤ ψ j (φ₀ d • e + (-φ₀ e) • d) := by
    intro j
    simp only [map_add, map_smul, smul_eq_mul]
    have := mul_nonneg hφd'.le (hDe j)
    have := mul_nonneg (neg_nonneg.2 hφe'.le) (hDd j)
    linarith
  have := hz' _ hf hf0 hfD i
  simp only [map_add, map_smul, smul_eq_mul] at this
  have hpos : 0 < ψ i d := lt_of_le_of_ne (hDd i) (Ne.symm hi)
  have := mul_nonneg hφd'.le (hDe i)
  have := mul_pos (neg_pos.2 hφe') hpos
  linarith

omit [FiniteDimensional ℝ V] in
open Classical in
/-- The counting identity of the proof of Lemma 3.11.6 for a region of `A'` meeting `H₀`, in
terms of recession cones: `[D₊ ⊆ Λ] + [D₋ ⊆ Λ] = [D ⊆ Λ] + [D₀ ⊆ Λ]`. -/
theorem rgdel_cone_count {ι : Type*} (P P₀ : Submodule ℝ V) (ψ : ι → Module.Dual ℝ V)
    (φ₀ : Module.Dual ℝ V) (hP₀ : ∀ v, v ∈ P₀ ↔ v ∈ P ∧ φ₀ v = 0)
    (hZ : ∀ d ∈ P, (∀ i, ψ i d = 0) → φ₀ d = 0) :
    ((if ∀ d ∈ P, (∀ j : Option ι, 0 ≤ (j.elim φ₀ ψ) d) → ∀ j : Option ι, (j.elim φ₀ ψ) d = 0
        then 1 else 0) +
      (if ∀ d ∈ P, (∀ j : Option ι, 0 ≤ (j.elim (-φ₀) ψ) d) →
          ∀ j : Option ι, (j.elim (-φ₀) ψ) d = 0 then 1 else 0) : ℕ) =
      (if ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → ∀ i, ψ i d = 0 then 1 else 0) +
        (if ∀ d ∈ P₀, (∀ i, 0 ≤ ψ i d) → ∀ i, ψ i d = 0 then 1 else 0) := by
  have hp : (∀ d ∈ P, (∀ j : Option ι, 0 ≤ (j.elim φ₀ ψ) d) →
      ∀ j : Option ι, (j.elim φ₀ ψ) d = 0) ↔
      ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → 0 ≤ φ₀ d → ∀ i, ψ i d = 0 := by
    simp only [Option.forall, Option.elim_none, Option.elim_some]
    exact ⟨fun H d hd h1 h2 => (H d hd ⟨h2, h1⟩).2,
      fun H d hd h12 => ⟨hZ d hd (H d hd h12.2 h12.1), H d hd h12.2 h12.1⟩⟩
  have hn : (∀ d ∈ P, (∀ j : Option ι, 0 ≤ (j.elim (-φ₀) ψ) d) →
      ∀ j : Option ι, (j.elim (-φ₀) ψ) d = 0) ↔
      ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → φ₀ d ≤ 0 → ∀ i, ψ i d = 0 := by
    simp only [Option.forall, Option.elim_none, Option.elim_some, LinearMap.neg_apply,
      neg_nonneg, neg_eq_zero]
    exact ⟨fun H d hd h1 h2 => (H d hd ⟨h2, h1⟩).2,
      fun H d hd h12 => ⟨hZ d hd (H d hd h12.2 h12.1), H d hd h12.2 h12.1⟩⟩
  have hz : (∀ d ∈ P₀, (∀ i, 0 ≤ ψ i d) → ∀ i, ψ i d = 0) ↔
      ∀ d ∈ P, φ₀ d = 0 → (∀ i, 0 ≤ ψ i d) → ∀ i, ψ i d = 0 := by
    simp only [hP₀]
    exact ⟨fun H d hd h0 => H d ⟨hd, h0⟩, fun H d hd => H d hd.1 hd.2⟩
  simp only [hp, hn, hz]
  by_cases hb : ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → ∀ i, ψ i d = 0
  · have h1 : ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → 0 ≤ φ₀ d → ∀ i, ψ i d = 0 :=
      fun d hd h _ => hb d hd h
    have h2 : ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → φ₀ d ≤ 0 → ∀ i, ψ i d = 0 :=
      fun d hd h _ => hb d hd h
    have h3 : ∀ d ∈ P, φ₀ d = 0 → (∀ i, 0 ≤ ψ i d) → ∀ i, ψ i d = 0 :=
      fun d hd _ h => hb d hd h
    simp only [if_pos hb, if_pos h1, if_pos h2, if_pos h3]
  by_cases hz' : ∀ d ∈ P, φ₀ d = 0 → (∀ i, 0 ≤ ψ i d) → ∀ i, ψ i d = 0
  · have hpn : ¬ ((∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → 0 ≤ φ₀ d → ∀ i, ψ i d = 0) ∧
        ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → φ₀ d ≤ 0 → ∀ i, ψ i d = 0) := fun ⟨hp', hn'⟩ =>
      hb fun d hd h1 => (le_total 0 (φ₀ d)).elim (hp' d hd h1) (hn' d hd h1)
    rcases rgdel_cone_half P ψ φ₀ hz' with hp' | hn'
    · have hn' : ¬ ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → φ₀ d ≤ 0 → ∀ i, ψ i d = 0 :=
        fun hn' => hpn ⟨hp', hn'⟩
      simp only [if_pos hp', if_neg hn', if_neg hb, if_pos hz']
    · have hp' : ¬ ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → 0 ≤ φ₀ d → ∀ i, ψ i d = 0 :=
        fun hp' => hpn ⟨hp', hn'⟩
      simp only [if_neg hp', if_pos hn', if_neg hb, if_pos hz']
  · have hp' : ¬ ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → 0 ≤ φ₀ d → ∀ i, ψ i d = 0 :=
      fun hp' => hz' fun d hd h0 h1 => hp' d hd h1 h0.symm.le
    have hn' : ¬ ∀ d ∈ P, (∀ i, 0 ≤ ψ i d) → φ₀ d ≤ 0 → ∀ i, ψ i d = 0 :=
      fun hn' => hz' fun d hd h0 h1 => hn' d hd h1 h0.le
    simp only [if_neg hp', if_neg hn', if_neg hb, if_neg hz']

/-- If the deletion `A'` of `H₀` has the same rank as `A`, then it has the same lineality space. -/
theorem lineality_deletion_eq_of_rank_eq {H₀ : AffineSubspace ℝ V}
    (hrank : A.rank = (A.deletion H₀).rank) : (A.deletion H₀).lineality = A.lineality := by
  have hle : A.lineality ≤ (A.deletion H₀).lineality := by
    intro v hv
    rw [rgdel_mem_lineality] at hv ⊢
    exact ⟨hv.1, fun H hH => hv.2 H ((A.rgdel_mem_deletion).1 hH).2⟩
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 : finrank ℝ A.lineality ≤ A.dim :=
    Submodule.finrank_mono (show A.lineality ≤ A.ambient.direction from inf_le_left)
  have h2 : finrank ℝ (A.deletion H₀).lineality ≤ A.dim :=
    Submodule.finrank_mono
      (show (A.deletion H₀).lineality ≤ A.ambient.direction from inf_le_left)
  have h3 : A.dim - finrank ℝ A.lineality = A.dim - finrank ℝ (A.deletion H₀).lineality :=
    hrank
  omega

open Classical in
/-- The per-region count of the proof of Lemma 3.11.6 for a region `R'` of `A'` meeting `H₀`,
when `A'` and `A` have the same lineality space. -/
theorem rgdel_count_of_inter_nonempty {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    {φ₀ : Module.Dual ℝ V} {a₀ : ℝ} (hH₀ : (H₀ : Set V) = (A.ambient : Set V) ∩ {x | φ₀ x = a₀})
    (hlin' : (A.deletion H₀).lineality = A.lineality) {R' : Set V}
    (hR' : R' ∈ (A.deletion H₀).regions) (hz : (R' ∩ (H₀ : Set V)).Nonempty) :
    ((if A.IsRelBounded (R' ∩ {x | a₀ < φ₀ x}) then 1 else 0) +
        if A.IsRelBounded (R' ∩ {x | φ₀ x < a₀}) then 1 else 0 : ℕ) =
      (if A.IsRelBounded R' then 1 else 0) +
        if A.IsRelBounded (R' ∩ (H₀ : Set V)) then 1 else 0 := by
  obtain ⟨hp, hn⟩ := (A.inter_nonempty_iff_of_mem_regions_deletion h φ₀ a₀ hH₀ hR').1 hz
  obtain ⟨φ, a, -, -, hφ⟩ := A.rgdel_exists_eqns φ₀ a₀ hH₀
  have hφ' : ∀ H ∈ (A.deletion H₀).hyperplanes,
      (H : Set V) = ((A.deletion H₀).ambient : Set V) ∩ {x | φ H x = a H} :=
    fun H hH => hφ H ((A.rgdel_mem_deletion).1 hH).2
  have hdir0 : H₀.direction = A.ambient.direction ⊓ LinearMap.ker φ₀ :=
    direction_eq_inf_ker hH₀ (A.nonempty_hyp H₀ h)
  obtain ⟨-, S', hS', hR'e⟩ := ((A.deletion H₀).mem_regions_iff_sign φ a hφ').1 hR'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (A.deletion H₀).hyperplanes → Module.Dual ℝ V,
      ∀ i, ψ i = if i.1 ∈ S' then φ i.1 else -φ i.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : (A.deletion H₀).hyperplanes → ℝ,
      ∀ i, c i = if i.1 ∈ S' then a i.1 else -a i.1 := ⟨_, fun _ => rfl⟩
  rw [(A.deletion H₀).rgdel_signed_cell φ a hS' ψ c hψ hc, rgdel_deletion_ambient] at hR'e
  have hψ' : ∀ i, ψ i = φ i.1 ∨ ψ i = -φ i.1 := fun i => by
    rw [hψ i]
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  have hL : ∀ v, v ∈ A.lineality ↔ v ∈ A.ambient.direction ∧ ∀ i, ψ i v = 0 := fun v => by
    rw [← hlin']
    exact (A.deletion H₀).rgdel_mem_lineality_signed φ a hφ' ψ hψ' v
  have hdir0' : ∀ v, v ∈ H₀.direction ↔ v ∈ A.ambient.direction ∧ φ₀ v = 0 := fun v => by
    rw [hdir0, Submodule.mem_inf, LinearMap.mem_ker]
  have hZ : ∀ d ∈ A.ambient.direction, (∀ i, ψ i d = 0) → φ₀ d = 0 := fun d hd h0 =>
    ((hdir0' d).1 (((rgdel_mem_lineality A).1 ((hL d).2 ⟨hd, h0⟩)).2 H₀ h)).2
  have hLp : ∀ v, v ∈ A.lineality ↔
      v ∈ A.ambient.direction ∧ ∀ j : Option (A.deletion H₀).hyperplanes,
        (j.elim φ₀ ψ) v = 0 := fun v => by
    rw [hL, Option.forall]
    simp only [Option.elim_none, Option.elim_some]
    exact ⟨fun ⟨hv, h0⟩ => ⟨hv, hZ v hv h0, h0⟩, fun ⟨hv, _, h0⟩ => ⟨hv, h0⟩⟩
  have hLn : ∀ v, v ∈ A.lineality ↔
      v ∈ A.ambient.direction ∧ ∀ j : Option (A.deletion H₀).hyperplanes,
        (j.elim (-φ₀) ψ) v = 0 := fun v => by
    rw [hL, Option.forall]
    simp only [Option.elim_none, Option.elim_some, LinearMap.neg_apply, neg_eq_zero]
    exact ⟨fun ⟨hv, h0⟩ => ⟨hv, hZ v hv h0, h0⟩, fun ⟨hv, _, h0⟩ => ⟨hv, h0⟩⟩
  have hL0 : ∀ v, v ∈ A.lineality ↔ v ∈ H₀.direction ∧ ∀ i, ψ i v = 0 := fun v => by
    rw [hL, hdir0']
    exact ⟨fun ⟨hv, h0⟩ => ⟨⟨hv, hZ v hv h0⟩, h0⟩, fun ⟨⟨hv, _⟩, h0⟩ => ⟨hv, h0⟩⟩
  have hpe : R' ∩ {x | a₀ < φ₀ x} = {x | x ∈ A.ambient ∧
      ∀ j : Option (A.deletion H₀).hyperplanes, (j.elim a₀ c) < (j.elim φ₀ ψ) x} := by
    rw [hR'e]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Option.forall, Option.elim_none,
      Option.elim_some]
    tauto
  have hne : R' ∩ {x | φ₀ x < a₀} = {x | x ∈ A.ambient ∧
      ∀ j : Option (A.deletion H₀).hyperplanes, (j.elim (-a₀) c) < (j.elim (-φ₀) ψ) x} := by
    rw [hR'e]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Option.forall, Option.elim_none,
      Option.elim_some, LinearMap.neg_apply, neg_lt_neg_iff]
    tauto
  have hze : R' ∩ (H₀ : Set V) = {x | x ∈ H₀ ∧ ∀ i, c i < ψ i x} := by
    rw [hR'e]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact ⟨fun ⟨⟨_, hc'⟩, hx⟩ => ⟨hx, hc'⟩, fun ⟨hx, hc'⟩ => ⟨⟨A.le_ambient H₀ h hx, hc'⟩, hx⟩⟩
  have hR'ne := rgdel_nonempty hR'
  unfold IsRelBounded
  rw [rgdel_relBounded_iff A.ambient _ _ A.lineality hLp hpe hp,
    rgdel_relBounded_iff A.ambient _ _ A.lineality hLn hne hn,
    rgdel_relBounded_iff A.ambient _ _ A.lineality hL hR'e hR'ne,
    rgdel_relBounded_iff H₀ _ _ A.lineality hL0 hze hz]
  exact rgdel_cone_count A.ambient.direction H₀.direction ψ φ₀ hdir0' hZ

/-- **Lemma 3.11.6**, second recurrence, first case (p. 326): for a triple `(A, A', A'')` of real
arrangements with distinguished hyperplane `H₀`, if `rank(A) = rank(A')` then
`b(A) = b(A') + b(A'')`. -/
@[enumerative_combinatorics "lem_3_11_6b"]
theorem numRelBoundedRegions_eq_add {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    (hrank : A.rank = (A.deletion H₀).rank) :
    A.numRelBoundedRegions = (A.deletion H₀).numRelBoundedRegions +
      (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).numRelBoundedRegions := by
  classical
  obtain ⟨φ₀, a₀, -, hH₀⟩ := A.exists_dual_eq_inter h
  -- the three lineality spaces agree
  have hlin' := A.lineality_deletion_eq_of_rank_eq hrank
  have hlin'' := A.lineality_restrict h
  have hRB' : ∀ R, (A.deletion H₀).IsRelBounded R ↔ A.IsRelBounded R := fun R => by
    unfold IsRelBounded
    rw [hlin']
  have hRB'' : ∀ R, (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).IsRelBounded R ↔
      A.IsRelBounded R := fun R => by
    unfold IsRelBounded
    rw [hlin'']
  have hF := (A.deletion H₀).finite_regions
  rw [numRelBoundedRegions, numRelBoundedRegions, numRelBoundedRegions,
    A.rgdel_ncard_sep_of_deletion h φ₀ a₀ hH₀ hF, rgdel_ncard_sep hF,
    A.rgdel_ncard_sep_of_restrict h hF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R' hR' => ?_
  rw [Set.Finite.mem_toFinset] at hR'
  simp only [hRB', hRB'']
  have hcut := A.inter_nonempty_iff_of_mem_regions_deletion h φ₀ a₀ hH₀ hR'
  by_cases hz : (R' ∩ (H₀ : Set V)).Nonempty
  · -- a region of `A'` cut by `H₀`: the recession cone computation
    obtain ⟨hp, hn⟩ := hcut.1 hz
    simp only [hp, hn, hz, true_and]
    exact A.rgdel_count_of_inter_nonempty h hH₀ hlin' hR' hz
  · -- a region of `A'` on one side of `H₀`
    have hside : ∀ y ∈ R', φ₀ y ≠ a₀ := fun y hy hya => hz ⟨y, hy, by
      rw [hH₀]
      exact ⟨rgdel_subset_ambient hR' hy, hya⟩⟩
    have hR'ne := rgdel_nonempty hR'
    obtain ⟨x, hx⟩ := hR'ne
    rcases lt_or_gt_of_ne (hside x hx) with hlt | hgt
    · have hall : R' ∩ {x | φ₀ x < a₀} = R' := Set.inter_eq_left.2 fun y hy => by
        rcases lt_or_gt_of_ne (hside y hy) with h1 | h1
        · exact h1
        · exact absurd (hcut.2 ⟨⟨y, hy, h1⟩, ⟨x, hx, hlt⟩⟩) hz
      have hpe : ¬ (R' ∩ {x | a₀ < φ₀ x}).Nonempty := fun hp => hz (hcut.2 ⟨hp, ⟨x, hx, hlt⟩⟩)
      rw [hall]
      simp [hpe, hz, show R'.Nonempty from ⟨x, hx⟩]
    · have hall : R' ∩ {x | a₀ < φ₀ x} = R' := Set.inter_eq_left.2 fun y hy => by
        rcases lt_or_gt_of_ne (hside y hy) with h1 | h1
        · exact absurd (hcut.2 ⟨⟨x, hx, hgt⟩, ⟨y, hy, h1⟩⟩) hz
        · exact h1
      have hne : ¬ (R' ∩ {x | φ₀ x < a₀}).Nonempty := fun hn => hz (hcut.2 ⟨⟨x, hx, hgt⟩, hn⟩)
      rw [hall]
      simp [hne, hz, show R'.Nonempty from ⟨x, hx⟩]

/-- **Lemma 3.11.6**, second recurrence, second case (p. 326): for a triple `(A, A', A'')` of real
arrangements with distinguished hyperplane `H₀`, if `rank(A) = rank(A') + 1` then `b(A) = 0`. -/
@[enumerative_combinatorics "lem_3_11_6c"]
theorem numRelBoundedRegions_eq_zero {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    (hrank : A.rank = (A.deletion H₀).rank + 1) :
    A.numRelBoundedRegions = 0 := by
  classical
  obtain ⟨φ₀, a₀, -, hH₀⟩ := A.exists_dual_eq_inter h
  obtain ⟨φ, a, hφ₀, -, hφ⟩ := A.rgdel_exists_eqns φ₀ a₀ hH₀
  have hdir0 : H₀.direction = A.ambient.direction ⊓ LinearMap.ker φ₀ :=
    direction_eq_inf_ker hH₀ (A.nonempty_hyp H₀ h)
  obtain ⟨u, huL, huH⟩ : ∃ u ∈ (A.deletion H₀).lineality, u ∉ H₀.direction := by
    by_contra hcon
    push Not at hcon
    have heq : A.lineality = (A.deletion H₀).lineality := by
      apply le_antisymm
      · intro v hv
        rw [rgdel_mem_lineality] at hv ⊢
        exact ⟨hv.1, fun H hH => hv.2 H ((A.rgdel_mem_deletion).1 hH).2⟩
      · intro v hv
        have hv0 := hcon v hv
        rw [rgdel_mem_lineality] at hv ⊢
        refine ⟨hv.1, fun H hH => ?_⟩
        by_cases hHH : H = H₀
        · subst hHH
          exact hv0
        · exact hv.2 H ((A.rgdel_mem_deletion).2 ⟨hHH, hH⟩)
    have : A.rank = (A.deletion H₀).rank := by
      unfold rank dim
      rw [heq]
      rfl
    omega
  rw [rgdel_mem_lineality] at huL
  simp only [rgdel_deletion_ambient, A.rgdel_mem_deletion] at huL
  have hu0 : φ₀ u ≠ 0 := fun h0 => huH (hdir0 ▸ Submodule.mem_inf.2 ⟨huL.1, h0⟩)
  have huH' : ∀ H ∈ A.hyperplanes, H ≠ H₀ → φ H u = 0 := by
    intro H hH hne
    have := huL.2 H ⟨hne, hH⟩
    rw [direction_eq_inf_ker (hφ H hH) (A.nonempty_hyp H hH)] at this
    exact (Submodule.mem_inf.1 this).2
  rw [numRelBoundedRegions]
  convert Set.ncard_empty (Set V)
  rw [Set.eq_empty_iff_forall_notMem]
  rintro R ⟨hR, hRB⟩
  obtain ⟨hne, S, hS, hRe⟩ := (A.mem_regions_iff_sign φ a hφ).1 hR
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A.hyperplanes → Module.Dual ℝ V,
      ∀ i, ψ i = if i.1 ∈ S then φ i.1 else -φ i.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : A.hyperplanes → ℝ,
      ∀ i, c i = if i.1 ∈ S then a i.1 else -a i.1 := ⟨_, fun _ => rfl⟩
  rw [A.rgdel_signed_cell φ a hS ψ c hψ hc] at hRe
  have hψ' : ∀ i, ψ i = φ i.1 ∨ ψ i = -φ i.1 := fun i => by
    rw [hψ i]
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  have key := (rgdel_relBounded_iff A.ambient ψ c A.lineality
    (A.rgdel_mem_lineality_signed φ a hφ ψ hψ') hRe hne).1 hRB
  have hψu : ∀ i : A.hyperplanes, i.1 ≠ H₀ → ψ i u = 0 := by
    intro i hi
    rcases hψ' i with h' | h' <;> simp [h', huH' i.1 i.2 hi]
  have hψ0 : ψ ⟨H₀, h⟩ u ≠ 0 := by
    rcases hψ' ⟨H₀, h⟩ with h' | h' <;> simp [h', hφ₀, hu0]
  rcases lt_or_gt_of_ne hψ0 with hlt | hgt
  · have hd := key (-u) (Submodule.neg_mem _ huL.1) (fun i => by
      by_cases hi : i.1 = H₀
      · obtain rfl : i = ⟨H₀, h⟩ := Subtype.ext hi
        rw [map_neg]
        linarith
      · rw [map_neg, hψu i hi, neg_zero]) ⟨H₀, h⟩
    rw [map_neg] at hd
    linarith
  · have hd := key u huL.1 (fun i => by
      by_cases hi : i.1 = H₀
      · obtain rfl : i = ⟨H₀, h⟩ := Subtype.ext hi
        exact hgt.le
      · rw [hψu i hi]) ⟨H₀, h⟩
    linarith

omit [FiniteDimensional ℝ V] in
/-- An arrangement with no hyperplanes has the single flat `ambient`, so `χ_A(x) = x^{dim A}`. -/
theorem zas_charPoly_of_eq_empty (h : A.hyperplanes = ∅) : A.charPoly = X ^ A.dim := by
  have hL : ∀ t : A.L, t = A.bot := by
    classical
    rintro ⟨s, hs⟩
    apply Subtype.ext
    obtain ⟨B, hB, hBs⟩ := Finset.mem_image.1 hs
    have hB0 : B = ∅ := by
      have := Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1
      rw [h] at this
      exact Finset.subset_empty.1 this
    subst hB0
    change s = OrderDual.toDual A.ambient
    rw [← OrderDual.toDual_ofDual s, ← hBs]
    simp [meet]
  rw [charPoly, Finset.sum_eq_single A.bot (fun t _ ht => absurd (hL t) ht) (by simp),
    IncidenceAlgebra.mu_self, map_one, one_mul]
  rfl

omit [FiniteDimensional ℝ V] in
/-- An arrangement with no hyperplanes has the single region `ambient` (convex, hence
connected). -/
theorem zas_regions_of_eq_empty (h : A.hyperplanes = ∅) :
    A.regions = {(A.ambient : Set V)} := by
  have hc : A.complement = A.ambient := by simp [complement, h]
  have hconn : IsPreconnected (A.ambient : Set V) :=
    (AffineSubspace.convex A.ambient).isPreconnected
  ext R
  simp only [regions, hc, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hconn.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := A.nonempty_ambient
    exact ⟨x, hx, hconn.connectedComponentIn hx⟩

omit [FiniteDimensional ℝ V] in
/-- The lineality space of an arrangement with no hyperplanes is the ambient direction. -/
theorem zas_lineality_of_eq_empty (h : A.hyperplanes = ∅) :
    A.lineality = A.ambient.direction := by
  simp [lineality, h]

omit [FiniteDimensional ℝ V] in
/-- An arrangement with no hyperplanes has rank zero. -/
theorem zas_rank_of_eq_empty (h : A.hyperplanes = ∅) : A.rank = 0 := by
  rw [rank, zas_lineality_of_eq_empty A h, dim, Nat.sub_self]

omit [FiniteDimensional ℝ V] in
/-- An arrangement with no hyperplanes has one region, which is relatively bounded. -/
theorem zas_numRelBoundedRegions_of_eq_empty (h : A.hyperplanes = ∅) :
    A.numRelBoundedRegions = 1 := by
  have hb : A.IsRelBounded (A.ambient : Set V) := by
    obtain ⟨p, hp⟩ := A.nonempty_ambient
    refine ⟨{p}, Bornology.isBounded_singleton, fun x hx => ?_⟩
    rw [zas_lineality_of_eq_empty A h]
    refine Set.mem_add.2 ⟨p, rfl, x - p, ?_, by abel⟩
    exact AffineSubspace.vsub_mem_direction hx hp
  have : {R ∈ A.regions | A.IsRelBounded R} = {(A.ambient : Set V)} := by
    rw [zas_regions_of_eq_empty A h]
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun hR => ⟨hR, hR ▸ hb⟩⟩
  rw [numRelBoundedRegions, this, Set.ncard_singleton]

omit [FiniteDimensional ℝ V] in
/-- The deletion has fewer hyperplanes. -/
theorem zas_card_deletion_lt {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes) :
    #(A.deletion H₀).hyperplanes < #A.hyperplanes := by
  classical
  simp only [deletion, sub]
  exact Finset.card_erase_lt_of_mem h

/-- The restriction has fewer hyperplanes. -/
theorem zas_card_restrict_lt {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes) :
    #(A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).hyperplanes <
      #A.hyperplanes := by
  classical
  simp only [restrict]
  refine (Finset.card_filter_le _ _).trans_lt ((Finset.card_image_le).trans_lt ?_)
  exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨H₀, h, by simp⟩)

/-- The dimension of the restriction to a hyperplane is one less. -/
theorem zas_dim_restrict_add_one {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes) :
    (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).dim + 1 = A.dim :=
  A.finrank_hyp H₀ h

/-- An arrangement with a hyperplane has positive rank. -/
theorem zas_one_le_rank {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes) : 1 ≤ A.rank := by
  have hle : A.lineality ≤ H₀.direction :=
    inf_le_right.trans (Finset.inf_le (f := (·.direction)) h)
  have h1 := Submodule.finrank_mono hle
  have h2 := A.finrank_hyp H₀ h
  rw [rank, dim]
  omega

/-- **Theorem 3.11.7**, (3.46) (p. 327, Zaslavsky): for an arrangement `A` in an `n`-dimensional
real space, `r(A) = (−1)ⁿ χ_A(−1)`. -/
@[enumerative_combinatorics "thm_3_11_7a"]
theorem numRegions_eq : (A.numRegions : ℤ) = (-1) ^ A.dim * A.charPoly.eval (-1) := by
  induction hn : #A.hyperplanes using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  rcases A.hyperplanes.eq_empty_or_nonempty with h | ⟨H₀, h⟩
  · rw [zas_charPoly_of_eq_empty A h, numRegions, zas_regions_of_eq_empty A h,
      Set.ncard_singleton]
    simp [← mul_pow]
  · have h1 := ih _ (hn ▸ zas_card_deletion_lt A h) (A.deletion H₀) rfl
    have h2 := ih _ (hn ▸ zas_card_restrict_lt A h) _ rfl
    have hd1 : (A.deletion H₀).dim = A.dim := rfl
    rw [hd1] at h1
    rw [A.numRegions_eq_add h, A.charPoly_eq_deletion_sub_restrict h, eval_sub,
      ← zas_dim_restrict_add_one A h]
    rw [← zas_dim_restrict_add_one A h] at h1
    push_cast
    rw [h1, h2]
    ring

/-- **Theorem 3.11.7**, (3.47) (p. 327, Zaslavsky): for a real arrangement `A`,
`b(A) = (−1)^{rank(A)} χ_A(1)`. -/
@[enumerative_combinatorics "thm_3_11_7b"]
theorem numRelBoundedRegions_eq :
    (A.numRelBoundedRegions : ℤ) = (-1) ^ A.rank * A.charPoly.eval 1 := by
  induction hn : #A.hyperplanes using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  rcases A.hyperplanes.eq_empty_or_nonempty with h | ⟨H₀, h⟩
  · rw [zas_charPoly_of_eq_empty A h, zas_numRelBoundedRegions_of_eq_empty A h,
      zas_rank_of_eq_empty A h]
    simp
  · rcases A.rank_eq_or_eq_rank_deletion_add_one H₀ with hr | hr
    · have h1 := ih _ (hn ▸ zas_card_deletion_lt A h) (A.deletion H₀) rfl
      have h2 := ih _ (hn ▸ zas_card_restrict_lt A h) _ rfl
      rw [A.rank_restrict_eq_rank_sub_one h] at h2
      rw [← hr] at h1
      have hpos := zas_one_le_rank A h
      obtain ⟨r, hr'⟩ : ∃ r, A.rank = r + 1 := ⟨A.rank - 1, by omega⟩
      rw [hr', Nat.add_sub_cancel] at h2
      rw [hr'] at h1
      rw [A.numRelBoundedRegions_eq_add h hr, A.charPoly_eq_deletion_sub_restrict h, eval_sub,
        hr']
      push_cast
      rw [h1, h2]
      ring
    · rw [A.numRelBoundedRegions_eq_zero h hr, A.charPoly_eval_one_eq_zero h hr]
      simp

/-- **Proposition 3.11.8** (p. 328): a real `n`-dimensional arrangement of `m` hyperplanes in
general position has `r(A) = 1 + m + (m choose 2) + ⋯ + (m choose n)` regions. -/
@[enumerative_combinatorics "prop_3_11_8b"]
theorem numRegions_of_inGeneralPosition (hA : A.InGeneralPosition) :
    A.numRegions = ∑ k ∈ range (A.dim + 1), (#A.hyperplanes).choose k := by
  have h := A.numRegions_eq
  rw [A.charPoly_of_inGeneralPosition hA, eval_finsetSum, Finset.mul_sum] at h
  have : (A.numRegions : ℤ) = ∑ k ∈ range (A.dim + 1), ((#A.hyperplanes).choose k : ℤ) := by
    rw [h]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨j, hj⟩ : ∃ j, A.dim = k + j := ⟨A.dim - k, by simp at hk; omega⟩
    rw [hj, Nat.add_sub_cancel_left]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have hk2 : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    have hj2 : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
    linear_combination (((-1 : ℤ) ^ j) ^ 2 * ((#A.hyperplanes).choose k : ℤ)) * hk2 +
      ((#A.hyperplanes).choose k : ℤ) * hj2
  exact_mod_cast this

/-- The alternating partial sum of binomial coefficients:
`∑_{j ≤ k} (−1)^j (m + 1 choose j) = (−1)^k (m choose k)`. -/
theorem zas_sum_range_neg_one_pow_mul_choose (m k : ℕ) :
    ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) = (-1) ^ k * (m.choose k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

/-- An arrangement in general position with more hyperplanes than its dimension is
essential. -/
theorem zas_rank_eq_dim_of_inGeneralPosition (hA : A.InGeneralPosition)
    (hlt : A.dim < #A.hyperplanes) : A.rank = A.dim := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hlt.le
  obtain ⟨hc, hf⟩ := (hA B hBA).1 hB.le
  rw [hB, Nat.sub_self, A.cpLinalg_direction_meet hc] at hf
  have hle : A.lineality ≤ A.ambient.direction ⊓ B.inf (·.direction) :=
    inf_le_inf_left _ (Finset.inf_mono hBA)
  have h0 := Submodule.finrank_mono hle
  rw [rank]
  omega

/-- **Proposition 3.11.8** (p. 328): a real `n`-dimensional arrangement of `m ≥ 1` hyperplanes in
general position has `b(A) = (−1)ⁿ (1 − m + (m choose 2) − ⋯ + (−1)ⁿ (m choose n))` relatively
bounded regions. (The hypothesis `m ≥ 1` is needed: the empty arrangement in `ℝ¹` has
`b = 1`, while the right-hand side is `−1`.) -/
@[enumerative_combinatorics "prop_3_11_8c"]
theorem numRelBoundedRegions_of_inGeneralPosition (hA : A.InGeneralPosition)
    (hm : A.hyperplanes.Nonempty) :
    (A.numRelBoundedRegions : ℤ) =
      (-1) ^ A.dim * ∑ k ∈ range (A.dim + 1), (-1 : ℤ) ^ k * ((#A.hyperplanes).choose k : ℤ) := by
  have hS : ∑ k ∈ range (A.dim + 1), (-1 : ℤ) ^ k * ((#A.hyperplanes).choose k : ℤ) =
      (-1) ^ A.dim * ((#A.hyperplanes - 1).choose A.dim : ℤ) := by
    have hm' : #A.hyperplanes = (#A.hyperplanes - 1) + 1 := by
      have := hm.card_pos
      omega
    rw [hm']
    exact zas_sum_range_neg_one_pow_mul_choose _ _
  have hev : A.charPoly.eval 1 =
      ∑ k ∈ range (A.dim + 1), (-1 : ℤ) ^ k * ((#A.hyperplanes).choose k : ℤ) := by
    rw [A.charPoly_of_inGeneralPosition hA, eval_finsetSum]
    simp
  rw [A.numRelBoundedRegions_eq, hev]
  rcases lt_or_ge A.dim #A.hyperplanes with hlt | hge
  · rw [zas_rank_eq_dim_of_inGeneralPosition A hA hlt]
  · have : (#A.hyperplanes - 1).choose A.dim = 0 :=
      Nat.choose_eq_zero_of_lt (by have := hm.card_pos; omega)
    rw [hS, this]
    simp

/-- **Proposition 3.11.8** (p. 328): a real `n`-dimensional arrangement of `m ≥ 1` hyperplanes in
general position has `b(A) = (m − 1 choose n)` relatively bounded regions. -/
@[enumerative_combinatorics "lem_3_11_p328_rel_bounded_choose"]
theorem numRelBoundedRegions_eq_choose_of_inGeneralPosition (hA : A.InGeneralPosition)
    (hm : A.hyperplanes.Nonempty) :
    A.numRelBoundedRegions = (#A.hyperplanes - 1).choose A.dim := by
  have h := A.numRelBoundedRegions_of_inGeneralPosition hA hm
  have hm' : #A.hyperplanes = (#A.hyperplanes - 1) + 1 := by
    have := hm.card_pos
    omega
  rw [hm', zas_sum_range_neg_one_pow_mul_choose, ← mul_assoc, ← mul_pow] at h
  have : (A.numRelBoundedRegions : ℤ) = ((#A.hyperplanes - 1).choose A.dim : ℤ) := by
    rw [h]
    simp
  exact_mod_cast this

end Real

/-! ### Relatively bounded regions in an inner product space (p. 326) -/

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (A : Arrangement ℝ V)

/-- **The span of the normals** (p. 326): for an arrangement in the whole space `V`, the
orthogonal complement of the lineality space is the span `W` of the normals of the hyperplanes,
the normal line of `H` being `(direction H)ᗮ`. -/
@[enumerative_combinatorics "lem_3_11_p326_lineality_orthogonal"]
theorem orthogonal_lineality_eq_iSup (hA : A.ambient = ⊤) :
    (A.lineality)ᗮ = ⨆ H ∈ A.hyperplanes, (H.direction)ᗮ := by
  have h : A.lineality = (⨆ H ∈ A.hyperplanes, (H.direction)ᗮ)ᗮ := by
    rw [lineality, hA, AffineSubspace.direction_top, top_inf_eq, Finset.inf_eq_iInf]
    rw [← Submodule.iInf_orthogonal]
    refine iInf_congr fun H => ?_
    by_cases hH : H ∈ A.hyperplanes
    · rw [iInf_pos hH, iSup_pos hH, Submodule.orthogonal_orthogonal]
    · rw [iInf_neg hH, iSup_neg hH, Submodule.bot_orthogonal_eq_top]
  rw [h, Submodule.orthogonal_orthogonal]

omit [FiniteDimensional ℝ V] in
/-- Translating a point of a region by a vector of the lineality space stays in the region. -/
theorem rgCone_add_mem_of_mem_regions {R : Set V} (hR : R ∈ A.regions) {x l : V} (hx : x ∈ R)
    (hl : l ∈ A.lineality) : x + l ∈ R := by
  obtain ⟨x₀, -, rfl⟩ := hR
  dsimp only at hx ⊢
  have hxc : x ∈ A.complement := connectedComponentIn_subset _ _ hx
  rw [connectedComponentIn_eq hx]
  have hl' := Submodule.mem_inf.1 hl
  refine (convex_segment x (x + l)).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ x (x + l)) ?_ (right_mem_segment ℝ x (x + l))
  rw [segment_eq_image']
  rintro _ ⟨t, -, rfl⟩
  simp only [add_sub_cancel_left]
  obtain ⟨hxA, hxH⟩ := hxc
  refine ⟨?_, ?_⟩
  · rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (A.ambient.direction.smul_mem t hl'.1) hxA
  · intro hz
    apply hxH
    obtain ⟨H, hz⟩ := Set.mem_iUnion.1 hz
    obtain ⟨hH, hz⟩ := Set.mem_iUnion.1 hz
    refine Set.mem_iUnion.2 ⟨H, Set.mem_iUnion.2 ⟨hH, ?_⟩⟩
    have hlH : l ∈ H.direction := SetLike.le_def.1 (Finset.inf_le (f := (·.direction)) hH) hl'.2
    have := AffineSubspace.vadd_mem_of_mem_direction (H.direction.smul_mem (-t) hlH) hz
    rwa [vadd_eq_add, neg_smul, neg_add_cancel_comm_assoc] at this

-- The hypothesis `hA` (the book's setting) is not needed by the proof, which works for any
-- ambient flat; the statement keeps it.
set_option linter.unusedVariables false in
/-- **Relatively bounded regions** (p. 326): for an arrangement in the whole space `V`, a region
`R` is relatively bounded if and only if `R ∩ W` is bounded, `W = (lineality A)ᗮ` the span of the
normals. -/
@[enumerative_combinatorics "lem_3_11_p326_rel_bounded_iff"]
theorem isRelBounded_iff_isBounded_inter_orthogonal (hA : A.ambient = ⊤) {R : Set V}
    (hR : R ∈ A.regions) :
    A.IsRelBounded R ↔ Bornology.IsBounded (R ∩ ((A.lineality)ᗮ : Set V)) := by
  constructor
  · rintro ⟨B, hB, hsub⟩
    obtain ⟨r, hr⟩ := hB.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : V)) (r := r)).subset ?_
    rintro x ⟨hxR, hxW⟩
    obtain ⟨b, hb, l, hl, rfl⟩ := Set.mem_add.1 (hsub hxR)
    have hb' := hr hb
    rw [Metric.mem_closedBall, dist_zero_right] at hb' ⊢
    have hi : inner ℝ l (b + l) = 0 := Submodule.inner_right_of_mem_orthogonal hl hxW
    have hsq := norm_sub_sq_real (b + l) l
    rw [real_inner_comm, hi, add_sub_cancel_right] at hsq
    have h2 : ‖b + l‖ ^ 2 ≤ ‖b‖ ^ 2 := by nlinarith [sq_nonneg ‖l‖]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).trans hb'
  · intro hb
    refine ⟨R ∩ ((A.lineality)ᗮ : Set V), hb, ?_⟩
    intro x hx
    obtain ⟨l, hl, w, hw, hxlw⟩ := Submodule.exists_add_mem_mem_orthogonal (K := A.lineality) x
    have hwR : w ∈ R := by
      have := A.rgCone_add_mem_of_mem_regions hR hx (A.lineality.neg_mem hl)
      rwa [hxlw, add_neg_cancel_comm] at this
    exact Set.mem_add.2 ⟨w, ⟨hwR, hw⟩, l, hl, by rw [hxlw, add_comm]⟩

end InnerProduct

end Arrangement

end EnumerativeCombinatorics
