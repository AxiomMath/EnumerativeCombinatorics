/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Polyhedral.RationalPolytope
public import EnumerativeCombinatorics.Polyhedral.SolutionMonoid
public import EnumerativeCombinatorics.Polyhedral.EhrhartRationality

/-!
# Rational and real spans, and the monoid `E_P`

Auxiliary results for the dimension of the monoid `E_P` of a polytope and for the integer system
describing `i(P, n)` and `ī(P, n)` (Section 4.6.2 of Stanley, *Enumerative Combinatorics* Vol. 1,
p. 568).

## Main definitions

* `EnumerativeCombinatorics.IsTight`: an inequality `α · δᵢ ≤ aᵢ` holding with equality on all
  of `P`.
* `EnumerativeCombinatorics.ehrhartSystem`: the integer system in the variables `(γ, t, w)`
  made of the equations `L(γ · δᵢ - aᵢ t) = 0` for the tight rows and the slack equations
  `L(aᵢ t - γ · δᵢ) - wᵢ = 0` for the others, `L` a common denominator.

## Main results

* `EnumerativeCombinatorics.finrank_span_ratVec_image`: the real span of a set of rational
  vectors has the same dimension as its rational span.
* `EnumerativeCombinatorics.finrank_span_natPairCast_ehrhartMonoid`: for `P ≥ 0`, the monoid
  `E_P` spans a rational space of dimension `dim P + 1`.
* `EnumerativeCombinatorics.mem_intrinsicInterior_hPolyhedron_iff`: the relative interior of
  `P = {α : α · δ ≤ a}` is cut out of `P` by the strict forms of the inequalities that are not
  tight on `P`.
* `exists_isPositiveMonoid_ehrhartCount_eq_levelCount_of_isRationalPolytope`: `i(P, n)`
  and `ī(P, n)` are level counts of the solutions, and of the positive solutions, of a
  positive integer system whose solution cone has dimension `dim P + 1`.

## Implementation notes

The polytope is first translated by an integral vector into `{α : αⱼ ≥ 1}`, so that every
coordinate of a positive solution is positive; equations holding on all of `P` are kept as
equations and get no slack variable, so that the positive solutions correspond to the lattice
points of the dilated relative interior.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Pointwise

variable {κ : Type*}

/-- The coordinatewise inclusion `ℚ^κ → ℝ^κ` as a `ℚ`-linear map. -/
noncomputable def ratVecLinear (κ : Type*) : (κ → ℚ) →ₗ[ℚ] (κ → ℝ) :=
  LinearMap.pi fun k => (Algebra.linearMap ℚ ℝ).comp (LinearMap.proj k)

/-- `ratVecLinear κ` is the coordinatewise cast `ratVec`. -/
theorem ratVecLinear_apply (v : κ → ℚ) : ratVecLinear κ v = ratVec v := by
  funext k
  simp [ratVecLinear, ratVec]

/-- The real span of a set of rational vectors has the same dimension as its rational span. -/
theorem finrank_span_ratVec_image [Finite κ] (X : Set (κ → ℚ)) :
    Module.finrank ℝ (Submodule.span ℝ (ratVec '' X)) =
      Module.finrank ℚ (Submodule.span ℚ X) := by
  obtain ⟨b, hbX, hspan, hli⟩ := exists_linearIndependent ℚ X
  have hli' : LinearIndependent ℝ (fun x : b => ratVec (x : κ → ℚ)) :=
    (linearIndependent_algebraMap_comp_iff (v := fun x : b => (x : κ → ℚ))).2 hli
  have heq : Submodule.span ℝ (ratVec '' X) =
      Submodule.span ℝ (Set.range fun x : b => ratVec (x : κ → ℚ)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Submodule.span ℚ b := hspan ▸ Submodule.subset_span hx
      have h1 : ratVecLinear κ x ∈ (Submodule.span ℚ b).map (ratVecLinear κ) :=
        Submodule.mem_map_of_mem hx'
      rw [Submodule.map_span] at h1
      have h2 := Submodule.span_le_restrictScalars ℚ ℝ (ratVecLinear κ '' b) h1
      rw [ratVecLinear_apply] at h2
      have h3 : ratVecLinear κ '' b = Set.range fun x : b => ratVec (x : κ → ℚ) := by
        ext y
        simp [ratVecLinear_apply]
      rwa [h3] at h2
    · exact Submodule.span_mono (Set.range_subset_iff.2 fun x => ⟨x, hbX x.2, rfl⟩)
  rw [heq]
  unfold Module.finrank
  rw [rank_span hli', ← hspan, rank_span_set hli, Cardinal.mk_range_eq _ hli'.injective]

/-- A rational vector lying in the real span of a set of rational vectors lies in its rational
span. -/
theorem mem_span_of_ratVec_mem_span [Finite κ] {X : Set (κ → ℚ)} {x : κ → ℚ}
    (hx : ratVec x ∈ Submodule.span ℝ (ratVec '' X)) : x ∈ Submodule.span ℚ X := by
  have hle : Submodule.span ℚ X ≤ Submodule.span ℚ (insert x X) :=
    Submodule.span_mono (Set.subset_insert x X)
  have hrank : Module.finrank ℚ (Submodule.span ℚ X) =
      Module.finrank ℚ (Submodule.span ℚ (insert x X)) := by
    rw [← finrank_span_ratVec_image, ← finrank_span_ratVec_image, Set.image_insert_eq,
      Submodule.span_insert_eq_span hx]
  rw [Submodule.eq_of_le_of_finrank_eq hle hrank]
  exact Submodule.subset_span (Set.mem_insert x X)

/-! ### Denominators -/

/-- If the denominator of `q` divides `L`, then `L q` is an integer. -/
theorem exists_mul_eq_intCast_of_den_dvd {q : ℚ} {L : ℕ} (h : q.den ∣ L) :
    ∃ z : ℤ, (L : ℚ) * q = z := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * q.num, ?_⟩
  rw [hc, Nat.cast_mul, mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ),
    Rat.mul_den_eq_num]
  push_cast
  ring

/-- Each coordinate of `vecDen a • a` is an integer. -/
theorem exists_vecDen_mul_eq_intCast [Fintype κ] (a : κ → ℚ) (j : κ) :
    ∃ z : ℤ, (vecDen a : ℚ) * a j = z :=
  exists_mul_eq_intCast_of_den_dvd (Finset.dvd_lcm (Finset.mem_univ j))

/-! ### The dimension of `E_P` -/

section DimMonoid

variable {ι : Type*} [Fintype ι]

/-- The cast `ℕ^ι × ℕ → ℚ^ι × ℚ`. -/
def natPairCast (x : (ι → ℕ) × ℕ) : (ι → ℚ) × ℚ := ((fun j => (x.1 j : ℚ)), (x.2 : ℚ))

omit [Fintype ι] in
/-- For `v` in the vector span of `s`, the vector `(v, 0)` lies in the span of the vectors
`(a, 1)`, `a ∈ s`. -/
theorem inl_mem_span_of_mem_vectorSpan {s : Set (ι → ℚ)} {v : ι → ℚ}
    (hv : v ∈ vectorSpan ℚ s) :
    ((v, 0) : (ι → ℚ) × ℚ) ∈ Submodule.span ℚ ((fun a => ((a, 1) : (ι → ℚ) × ℚ)) '' s) := by
  have : vectorSpan ℚ s ≤ (Submodule.span ℚ ((fun a => ((a, 1) : (ι → ℚ) × ℚ)) '' s)).comap
      (LinearMap.inl ℚ (ι → ℚ) ℚ) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.inl_apply]
    have : ((a -ᵥ b, 0) : (ι → ℚ) × ℚ) = (a, 1) - (b, 1) := by simp
    rw [this]
    exact sub_mem (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)
  exact this hv

omit [Fintype ι] in
/-- The span of the vectors `(a, 1)`, `a ∈ s`, has dimension `dim (vectorSpan s) + 1`. -/
theorem finrank_span_lift_eq [Finite ι] {s : Set (ι → ℚ)} {a₀ : ι → ℚ} (ha₀ : a₀ ∈ s) :
    Module.finrank ℚ (Submodule.span ℚ ((fun a => ((a, 1) : (ι → ℚ) × ℚ)) '' s)) =
      Module.finrank ℚ (vectorSpan ℚ s) + 1 := by
  set T := Submodule.span ℚ ((fun a => ((a, 1) : (ι → ℚ) × ℚ)) '' s)
  set W := (vectorSpan ℚ s).map (LinearMap.inl ℚ (ι → ℚ) ℚ)
  set L := Submodule.span ℚ {((a₀, 1) : (ι → ℚ) × ℚ)}
  have hW : Module.finrank ℚ W = Module.finrank ℚ (vectorSpan ℚ s) :=
    (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm
  have hL : Module.finrank ℚ L = 1 := finrank_span_singleton (by simp [Prod.ext_iff])
  have hWL : W ⊓ L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxW, hxL⟩
    obtain ⟨v, -, rfl⟩ := hxW
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hxL
    have h2 := congrArg Prod.snd hc
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, LinearMap.inl_apply] at h2
    subst h2
    simpa using hc.symm
  have hT : T = W ⊔ L := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      have : ((a, 1) : (ι → ℚ) × ℚ) = LinearMap.inl ℚ (ι → ℚ) ℚ (a - a₀) + (a₀, 1) := by simp
      rw [SetLike.mem_coe]
      change ((a, 1) : (ι → ℚ) × ℚ) ∈ W ⊔ L
      rw [this]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℚ ha ha₀))
        (Submodule.mem_span_singleton_self _)
    · refine sup_le ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        exact inl_mem_span_of_mem_vectorSpan hv
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨a₀, ha₀, rfl⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq W L
  rwa [hWL, finrank_bot, add_zero, hW, hL, ← hT] at this

omit [Fintype ι] in
/-- Translating the real image of a set of rational vectors by `-a₀` is the real image of its
translate by `-a₀`. -/
theorem image_vsub_ratVec (s : Set (ι → ℚ)) (a₀ : ι → ℚ) :
    (· -ᵥ ratVec a₀) '' (ratVec '' s) = ratVec '' ((· -ᵥ a₀) '' s) := by
  rw [Set.image_image, Set.image_image]
  congr 1
  funext x j
  simp [ratVec]

/-- Every vector `natPairCast x`, `x ∈ E_P`, lies in the span of the vectors `(a, 1)` for `a` in
a rational set `s` whose real convex hull is `P = {α : α · δᵢ ≤ aᵢ}`. -/
theorem natPairCast_mem_span_lift {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    (hne : (hPolyhedron δ a).Nonempty) (hb : Bornology.IsBounded (hPolyhedron δ a))
    {s : Set (ι → ℚ)} (hs : hPolyhedron δ a = convexHull ℝ (ratVec '' s)) {a₀ : ι → ℚ}
    (ha₀ : a₀ ∈ s) {x : (ι → ℕ) × ℕ} (hx : x ∈ ehrhartMonoid δ a) :
    natPairCast x ∈ Submodule.span ℚ ((fun a => ((a, 1) : (ι → ℚ) × ℚ)) '' s) := by
  by_cases hx0 : x = 0
  · subst hx0
    have : natPairCast (0 : (ι → ℕ) × ℕ) = 0 := by
      ext <;> simp [natPairCast]
    rw [this]
    exact zero_mem _
  obtain ⟨ht, hxP⟩ := (mem_ehrhartMonoid_iff rfl hne hb hx0).1 hx
  set y : ι → ℚ := fun j => (x.1 j : ℚ) / x.2
  have ha₀' : ratVec a₀ ∈ ratVec '' s := Set.mem_image_of_mem ratVec ha₀
  have hyP : ratVec y ∈ hPolyhedron δ a := by
    convert hxP using 1
    funext j
    simp [y, ratVec]
  have hyA : ratVec y ∈ affineSpan ℝ (ratVec '' s) := by
    have := subset_affineSpan ℝ (hPolyhedron δ a) hyP
    rwa [hs, affineSpan_convexHull] at this
  have hdir := (AffineSubspace.vsub_right_mem_direction_iff_mem
    (subset_affineSpan ℝ _ ha₀') (ratVec y)).2 hyA
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ ha₀',
    image_vsub_ratVec] at hdir
  have hq : y - a₀ ∈ vectorSpan ℚ s := by
    rw [vectorSpan_eq_span_vsub_set_right ℚ ha₀]
    apply mem_span_of_ratVec_mem_span
    convert hdir using 1
    funext j
    simp [ratVec]
  have ht' : (x.2 : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hcast : natPairCast x = (x.2 : ℚ) • ((a₀, 1) + (y - a₀, 0)) := by
    ext j
    · simp [natPairCast, y]
      field_simp
    · simp [natPairCast]
  rw [hcast]
  exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span ⟨a₀, ha₀, rfl⟩)
    (inl_mem_span_of_mem_vectorSpan hq))

/-- A nonnegative rational point `b` of `P = {α : α · δᵢ ≤ aᵢ}` gives a vector `(b, 1)` in the
rational span of `E_P`. -/
theorem prod_one_mem_span_natPairCast_ehrhartMonoid {k : ℕ} {δ : Fin k → ι → ℚ}
    {a : Fin k → ℚ} {b : ι → ℚ} (hbP : ratVec b ∈ hPolyhedron δ a) (hbnn : ∀ j, 0 ≤ b j) :
    ((b, 1) : (ι → ℚ) × ℚ) ∈ Submodule.span ℚ (natPairCast '' ehrhartMonoid δ a) := by
  choose z hz using exists_vecDen_mul_eq_intCast b
  set q := vecDen b
  have hzq : ∀ j, (((z j).toNat : ℕ) : ℚ) = q * b j := fun j => by
    have h0 : (0 : ℚ) ≤ z j := hz j ▸ mul_nonneg (Nat.cast_nonneg _) (hbnn j)
    have h0' : 0 ≤ z j := by exact_mod_cast h0
    rw [hz j]
    exact_mod_cast Int.toNat_of_nonneg h0'
  let x : (ι → ℕ) × ℕ := (fun j => (z j).toNat, q)
  have hxE : x ∈ ehrhartMonoid δ a := by
    intro i
    have h1 := hbP i
    simp only [ratVec] at h1
    have h' : ∑ j, b j * δ i j ≤ a i := by exact_mod_cast h1
    change ∑ j, (((z j).toNat : ℕ) : ℚ) * δ i j ≤ a i * q
    simp only [hzq]
    calc ∑ j, (q : ℚ) * b j * δ i j = q * ∑ j, b j * δ i j := by
          rw [Finset.mul_sum]
          congr 1
          funext j
          ring
      _ ≤ q * a i := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
      _ = a i * q := mul_comm _ _
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (vecDen_pos b).ne'
  have hcast : ((b, 1) : (ι → ℚ) × ℚ) = (q : ℚ)⁻¹ • natPairCast x := by
    ext j
    · simp [natPairCast, x, hzq, hq0]
    · simp [natPairCast, x, hq0]
  rw [hcast]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hxE, rfl⟩)

/-- If the nonempty bounded polyhedron `P = {α : α · δᵢ ≤ aᵢ}` lies in the nonnegative orthant,
then `E_P` spans a rational vector space of dimension `dim P + 1`. -/
theorem finrank_span_natPairCast_ehrhartMonoid {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {P : Set (ι → ℝ)} (hPδ : P = hPolyhedron δ a) (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j) :
    Module.finrank ℚ (Submodule.span ℚ (natPairCast '' ehrhartMonoid δ a)) =
      polytopeDim P + 1 := by
  obtain ⟨s, hs⟩ := exists_finset_hPolyhedron_eq_convexHull δ a (hPδ ▸ hb)
  have hsP : P = convexHull ℝ (ratVec '' (s : Set (ι → ℚ))) := hPδ.trans hs
  obtain ⟨a₀, ha₀⟩ : (s : Set (ι → ℚ)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [hsP, h, Set.image_empty, convexHull_empty] at hne
    exact Set.not_nonempty_empty hne
  have hsub : ∀ b ∈ (s : Set (ι → ℚ)), ratVec b ∈ P := fun b hb =>
    hsP ▸ subset_convexHull ℝ _ ⟨b, hb, rfl⟩
  have ha₀' : ratVec a₀ ∈ ratVec '' (s : Set (ι → ℚ)) := Set.mem_image_of_mem ratVec ha₀
  have hdim : polytopeDim P = Module.finrank ℚ (vectorSpan ℚ (s : Set (ι → ℚ))) := by
    rw [polytopeDim, hsP, affineSpan_convexHull, direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ ha₀', vectorSpan_eq_span_vsub_set_right ℚ ha₀,
      image_vsub_ratVec, finrank_span_ratVec_image]
  have hUT : Submodule.span ℚ (natPairCast '' ehrhartMonoid δ a) =
      Submodule.span ℚ ((fun a => ((a, 1) : (ι → ℚ) × ℚ)) '' (s : Set (ι → ℚ))) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact natPairCast_mem_span_lift (hPδ ▸ hne) (hPδ ▸ hb) hs ha₀ hx
    · rw [Submodule.span_le]
      rintro _ ⟨b, hb, rfl⟩
      exact prod_one_mem_span_natPairCast_ehrhartMonoid (hPδ ▸ hsub b hb)
        fun j => by simpa [ratVec] using hnonneg _ (hsub b hb) j
  rw [hUT, finrank_span_lift_eq ha₀, hdim]

end DimMonoid

/-! ### Renaming the variables and equations of a system -/

section Reindex

variable {X Y R C : Type*} [Fintype X] [Fintype C]

/-- `β ∈ E_Φ` if and only if `Φβ = 0`. -/
theorem mem_solMonoid_iff' {Φ : Matrix Y X ℤ} {β : X → ℕ} :
    β ∈ solMonoid Φ ↔ Φ.mulVec (fun i => (β i : ℤ)) = 0 := Iff.rfl

/-- `α` solves the system whose rows and columns are reindexed by `eR` and `eC` if and only if
`α ∘ eC⁻¹` solves `Φ`. -/
theorem mem_solMonoid_submatrix_iff (Φ : Matrix Y X ℤ) (eR : R ≃ Y) (eC : C ≃ X) (α : C → ℕ) :
    α ∈ solMonoid (Φ.submatrix eR eC) ↔ α ∘ eC.symm ∈ solMonoid Φ := by
  rw [mem_solMonoid_iff', mem_solMonoid_iff', Matrix.submatrix_mulVec_equiv]
  constructor
  · intro h
    funext y
    simpa [Function.comp_def] using congrFun h (eR.symm y)
  · intro h
    funext y
    simpa [Function.comp_def] using congrFun h (eR y)

omit [Fintype X] [Fintype C] in
/-- Precomposition with `eC⁻¹` preserves the cardinality of a set of vectors. -/
theorem ncard_setOf_comp_symm_mem (S : Set (X → ℕ)) (eC : C ≃ X) :
    {α : C → ℕ | α ∘ eC.symm ∈ S}.ncard = S.ncard :=
  Set.ncard_preimage_of_injective_subset_range (f := fun α : C → ℕ => α ∘ eC.symm)
    eC.symm.surjective.injective_comp_right (fun β _ => ⟨β ∘ eC, by ext; simp⟩)

/-- The level counts of `Φ` in the coordinate `x₀` are unchanged by reindexing its rows and
columns. -/
theorem levelCount_submatrix [DecidableEq C] (Φ : Matrix Y X ℤ) (eR : R ≃ Y) (eC : C ≃ X)
    (x₀ : X) (n : ℕ) :
    levelCount (Φ.submatrix eR eC) (Pi.single (eC.symm x₀) 1) n =
      {β | β ∈ solMonoid Φ ∧ β x₀ = n}.ncard := by
  rw [levelCount, ← ncard_setOf_comp_symm_mem _ eC]
  congr 1
  ext α
  simp [mem_solMonoid_submatrix_iff, Pi.single_apply]

/-- The number of positive solutions with `x₀`-coordinate `n` is unchanged by reindexing the rows
and columns of `Φ`. -/
theorem ncard_posSolSet_submatrix (Φ : Matrix Y X ℤ) (eR : R ≃ Y) (eC : C ≃ X) (x₀ : X)
    (n : ℕ) :
    {α | α ∈ posSolSet (Φ.submatrix eR eC) ∧ α (eC.symm x₀) = n}.ncard =
      {β | β ∈ posSolSet Φ ∧ β x₀ = n}.ncard := by
  rw [← ncard_setOf_comp_symm_mem _ eC]
  congr 1
  ext α
  simp only [posSolSet, Set.mem_ofPred_eq, mem_solMonoid_submatrix_iff, Function.comp_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun x => h2 _⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, fun c => ?_⟩, h3⟩
    simpa using h2 (eC c)

/-- Reindexing the rows and columns of `Φ` does not change whether `E_Φ` is positive. -/
theorem isPositiveMonoid_submatrix_iff (Φ : Matrix Y X ℤ) (eR : R ≃ Y) (eC : C ≃ X) :
    IsPositiveMonoid (Φ.submatrix eR eC) ↔ IsPositiveMonoid Φ := by
  constructor
  · rintro ⟨α, h1, h2⟩
    exact ⟨α ∘ eC.symm, (mem_solMonoid_submatrix_iff Φ eR eC α).1 h1, fun x => h2 _⟩
  · rintro ⟨β, h1, h2⟩
    refine ⟨β ∘ eC, (mem_solMonoid_submatrix_iff Φ eR eC _).2 ?_, fun c => h2 _⟩
    simpa [Function.comp_def] using h1

/-- Reindexing the rows and columns of `Φ` does not change the dimension of its solution cone. -/
theorem solDim_submatrix (Φ : Matrix Y X ℤ) (eR : R ≃ Y) (eC : C ≃ X) :
    solDim (Φ.submatrix eR eC) = solDim Φ := by
  let e := LinearEquiv.funCongrLeft ℚ ℚ eC
  have he : ∀ v, e v = v ∘ eC := fun v => rfl
  have hset : (solCone (Φ.submatrix eR eC) : Set (C → ℚ)) = e '' (solCone Φ : Set (X → ℚ)) := by
    ext v
    have key : ∀ w : X → ℚ, w ∈ (solCone Φ : Set (X → ℚ)) ↔
        (∀ i, 0 ≤ w i) ∧ (Φ.map (Int.cast : ℤ → ℚ)).mulVec w = 0 := fun w => Iff.rfl
    have key' : v ∈ (solCone (Φ.submatrix eR eC) : Set (C → ℚ)) ↔
        (∀ i, 0 ≤ v i) ∧ ((Φ.map (Int.cast : ℤ → ℚ)).submatrix eR eC).mulVec v = 0 := by
      rw [Matrix.submatrix_map]
      exact Iff.rfl
    rw [key', Matrix.submatrix_mulVec_equiv]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨v ∘ eC.symm, (key _).2 ⟨fun x => h1 _, ?_⟩, by funext c; simp [he]⟩
      funext y
      simpa using congrFun h2 (eR.symm y)
    · rintro ⟨w, hw, rfl⟩
      rw [key] at hw
      refine ⟨fun c => hw.1 _, ?_⟩
      have : (e w) ∘ eC.symm = w := by funext x; simp [he]
      rw [this, hw.2]
      rfl
  unfold solDim
  have hspan := Submodule.span_image (R := ℚ) (s := (solCone Φ : Set (X → ℚ))) e.toLinearMap
  rw [LinearEquiv.coe_coe] at hspan
  rw [hset, hspan]
  exact LinearEquiv.finrank_map_eq e _

end Reindex

/-! ### Slack variables -/

/-- `β = (x, w)` solves the slack system `[Φ₀ 0; Ψ -I]` if and only if `Φ₀ x = 0` and
`Ψ x = w`. -/
theorem mem_solMonoid_slackMatrix_iff {X κ μ : Type*} [Fintype X] [Fintype μ] [DecidableEq μ]
    (Φ₀ : Matrix κ X ℤ) (Ψ : Matrix μ X ℤ) (β : X ⊕ μ → ℕ) :
    β ∈ solMonoid (slackMatrix Φ₀ Ψ) ↔
      Φ₀.mulVec (fun i => (β (Sum.inl i) : ℤ)) = 0 ∧
        ∀ i, Ψ.mulVec (fun i => (β (Sum.inl i) : ℤ)) i = β (Sum.inr i) := by
  rw [mem_solMonoid_iff', slackMatrix, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, Matrix.neg_mulVec, Matrix.one_mulVec,
    Function.comp_def]
  constructor
  · intro h
    refine ⟨funext fun i => congrFun h (Sum.inl i), fun i => ?_⟩
    have := congrFun h (Sum.inr i)
    simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
    linarith
  · rintro ⟨h1, h2⟩
    funext x
    cases x with
    | inl i => simpa [Function.comp_def] using congrFun h1 i
    | inr i => simp [h2 i]

/-- The solution of the slack system lying over a solution of `Φα = 0`, `Ψα ≥ 0`. -/
def liftSlack {X μ : Type*} [Fintype X] (Ψ : Matrix μ X ℤ) (x : X → ℕ) : X ⊕ μ → ℕ :=
  Sum.elim x fun i => (Ψ.mulVec (fun j => (x j : ℤ)) i).toNat

/-- The lift `(x, Ψx)` of a solution `x` of `Φ₀x = 0`, `Ψx ≥ 0` solves the slack system. -/
theorem liftSlack_mem_solMonoid {X κ μ : Type*} [Fintype X] [Fintype μ] [DecidableEq μ]
    {Φ₀ : Matrix κ X ℤ} {Ψ : Matrix μ X ℤ} {x : X → ℕ} (hx : x ∈ ineqSolSet Φ₀ Ψ) :
    liftSlack Ψ x ∈ solMonoid (slackMatrix Φ₀ Ψ) := by
  rw [mem_solMonoid_slackMatrix_iff]
  refine ⟨hx.1, fun i => ?_⟩
  simp only [liftSlack, Sum.elim_inl, Sum.elim_inr]
  exact (Int.toNat_of_nonneg (hx.2 i)).symm

/-- The first block `x` of a solution `(x, w)` of the slack system satisfies `Φ₀x = 0`,
`Ψx ≥ 0`. -/
theorem comp_inl_mem_ineqSolSet {X κ μ : Type*} [Fintype X] [Fintype μ] [DecidableEq μ]
    {Φ₀ : Matrix κ X ℤ} {Ψ : Matrix μ X ℤ} {β : X ⊕ μ → ℕ}
    (hβ : β ∈ solMonoid (slackMatrix Φ₀ Ψ)) : β ∘ Sum.inl ∈ ineqSolSet Φ₀ Ψ := by
  rw [mem_solMonoid_slackMatrix_iff] at hβ
  refine ⟨hβ.1, fun i => ?_⟩
  change 0 ≤ Ψ.mulVec (fun j => (β (Sum.inl j) : ℤ)) i
  rw [hβ.2 i]
  exact Int.natCast_nonneg _

/-! ### The relative interior of a polyhedron -/

section RelInterior

variable {ι : Type*} [Fintype ι] {k : ℕ} (δ : Fin k → ι → ℚ) (a : Fin k → ℚ)

/-- The linear form `v ↦ v · c` on `ℝ^ι`. -/
def dotLin (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, v j * c j
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.mul_sum, mul_assoc]

/-- `dotLin c v = v · c`. -/
theorem dotLin_apply (c v : ι → ℝ) : dotLin c v = ∑ j, v j * c j := rfl

/-- The `i`-th inequality `α · δᵢ ≤ aᵢ` holds with equality on all of `P = {α : α · δ ≤ a}`. -/
def IsTight (i : Fin k) : Prop :=
  ∀ α ∈ hPolyhedron δ a, ∑ j, α j * (δ i j : ℝ) = a i

variable {δ a}

/-- A tight equation holds on the affine span of the polyhedron. -/
theorem IsTight.eq_of_mem_affineSpan {i : Fin k} (hi : IsTight δ a i) {v : ι → ℝ}
    (hv : v ∈ affineSpan ℝ (hPolyhedron δ a)) : ∑ j, v j * (δ i j : ℝ) = a i := by
  obtain ⟨p, hp⟩ := (affineSpan_nonempty ℝ).1 ⟨v, hv⟩
  have hdir : v -ᵥ p ∈ (affineSpan ℝ (hPolyhedron δ a)).direction :=
    AffineSubspace.vsub_mem_direction hv (subset_affineSpan ℝ _ hp)
  rw [direction_affineSpan, vectorSpan_def] at hdir
  have hle : Submodule.span ℝ (hPolyhedron δ a -ᵥ hPolyhedron δ a) ≤
      LinearMap.ker (dotLin fun j => (δ i j : ℝ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, dotLin_apply,
      hi u hu, hi w hw, sub_self]
  have h0 := hle hdir
  rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero, dotLin_apply, dotLin_apply,
    hi p hp] at h0

/-- A point of the relative interior of `P = {α : α · δᵢ ≤ aᵢ}` satisfying the `i`-th inequality
with equality forces it to be tight on `P`. -/
theorem isTight_of_mem_intrinsicInterior {i : Fin k} {x : ι → ℝ}
    (hx : x ∈ intrinsicInterior ℝ (hPolyhedron δ a))
    (heq : ∑ j, x j * (δ i j : ℝ) = a i) : IsTight δ a i := by
  by_contra hi
  obtain ⟨q, hq, hqne⟩ : ∃ q ∈ hPolyhedron δ a, ∑ j, q j * (δ i j : ℝ) ≠ a i := by
    by_contra h
    exact hi fun α hα => not_not.1 fun hne => h ⟨α, hα, hne⟩
  have hqlt : ∑ j, q j * (δ i j : ℝ) < a i := lt_of_le_of_ne (hq i) hqne
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hx
  have hdir : (y : ι → ℝ) -ᵥ q ∈ (affineSpan ℝ (hPolyhedron δ a)).direction :=
    AffineSubspace.vsub_mem_direction y.2 (subset_affineSpan ℝ _ hq)
  let f : ℝ → affineSpan ℝ (hPolyhedron δ a) := fun ε =>
    ⟨ε • ((y : ι → ℝ) -ᵥ q) +ᵥ (y : ι → ℝ), AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ (hPolyhedron δ a)).direction.smul_mem ε hdir) y.2⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    simp only [vsub_eq_sub, vadd_eq_add]
    fun_prop
  have hf0 : f 0 = y := by
    apply Subtype.ext
    simp [f]
  have hopen : IsOpen (f ⁻¹' interior
      ((↑) ⁻¹' hPolyhedron δ a : Set (affineSpan ℝ (hPolyhedron δ a)))) :=
    isOpen_interior.preimage hf
  have h0 : (0 : ℝ) ∈ f ⁻¹' interior
      ((↑) ⁻¹' hPolyhedron δ a : Set (affineSpan ℝ (hPolyhedron δ a))) := by
    rwa [Set.mem_preimage, hf0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hzi := interior_subset (hball hmem) i
  simp only [f, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul] at hzi
  have hpos := mul_pos (half_pos hε) (sub_pos.2 hqlt)
  have hcalc : ∑ j, (ε / 2 * ((y : ι → ℝ) j - q j) + (y : ι → ℝ) j) * (δ i j : ℝ) =
      ε / 2 * (∑ j, (y : ι → ℝ) j * (δ i j : ℝ) - ∑ j, q j * (δ i j : ℝ)) +
        ∑ j, (y : ι → ℝ) j * (δ i j : ℝ) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hcalc, heq] at hzi
  linarith

/-- The relative interior of `P = {α : α · δᵢ ≤ aᵢ}` consists of the points of `P` satisfying
every inequality that is not tight on `P` strictly. -/
theorem mem_intrinsicInterior_hPolyhedron_iff {x : ι → ℝ} :
    x ∈ intrinsicInterior ℝ (hPolyhedron δ a) ↔
      x ∈ hPolyhedron δ a ∧ ∀ i, ¬ IsTight δ a i → ∑ j, x j * (δ i j : ℝ) < a i := by
  constructor
  · intro hx
    have hxP : x ∈ hPolyhedron δ a := intrinsicInterior_subset hx
    exact ⟨hxP, fun i hi =>
      (hxP i).lt_of_ne fun h => hi (isTight_of_mem_intrinsicInterior hx h)⟩
  · rintro ⟨hxP, hstrict⟩
    rw [mem_intrinsicInterior]
    refine ⟨⟨x, subset_affineSpan ℝ _ hxP⟩, ?_, rfl⟩
    rw [mem_interior]
    let O : Set (ι → ℝ) := {v | ∀ i, ¬ IsTight δ a i → ∑ j, v j * (δ i j : ℝ) < a i}
    have hO : IsOpen O := by
      have : O = ⋂ i, {v | ¬ IsTight δ a i → ∑ j, v j * (δ i j : ℝ) < a i} := by
        ext v
        simp [O]
      rw [this]
      refine isOpen_iInter_of_finite fun i => ?_
      by_cases hi : IsTight δ a i
      · simp [hi]
      · simp only [hi, not_false_eq_true, forall_const]
        exact isOpen_lt (by fun_prop) continuous_const
    refine ⟨Subtype.val ⁻¹' O, ?_, hO.preimage continuous_subtype_val, hstrict⟩
    rintro w hw i
    by_cases hi : IsTight δ a i
    · exact (hi.eq_of_mem_affineSpan w.2).le
    · exact (hw i hi).le

end RelInterior

/-! ### Rational points of a polyhedron -/

section RatPoints

variable {ι : Type*} [Fintype ι] {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}

/-- The real cast of the rational number `y · δᵢ` is `ratVec y · δᵢ`. -/
theorem sum_ratVec_mul (δ : Fin k → ι → ℚ) (y : ι → ℚ) (i : Fin k) :
    ∑ j, ratVec y j * (δ i j : ℝ) = ((∑ j, y j * δ i j : ℚ) : ℝ) := by
  push_cast
  rfl

/-- A rational vector `y` lies in `P = {α : α · δ ≤ a}` if and only if `y · δᵢ ≤ aᵢ` for every
`i`. -/
theorem ratVec_mem_hPolyhedron_iff {y : ι → ℚ} :
    ratVec y ∈ hPolyhedron δ a ↔ ∀ i, ∑ j, y j * δ i j ≤ a i := by
  refine forall_congr' fun i => ?_
  rw [sum_ratVec_mul]
  exact Rat.cast_le

/-- A tight inequality holds with equality at every rational point of `P`. -/
theorem IsTight.sum_eq {i : Fin k} (hi : IsTight δ a i) {y : ι → ℚ}
    (hy : ratVec y ∈ hPolyhedron δ a) : ∑ j, y j * δ i j = a i := by
  have := hi _ hy
  rw [sum_ratVec_mul] at this
  exact_mod_cast this

/-- A rational vector `y` lies in the relative interior of `P = {α : α · δ ≤ a}` if and only if
it lies in `P` and `y · δᵢ < aᵢ` for every row `i` that is not tight. -/
theorem ratVec_mem_intrinsicInterior_iff {y : ι → ℚ} :
    ratVec y ∈ intrinsicInterior ℝ (hPolyhedron δ a) ↔
      ratVec y ∈ hPolyhedron δ a ∧ ∀ i, ¬ IsTight δ a i → ∑ j, y j * δ i j < a i := by
  rw [mem_intrinsicInterior_hPolyhedron_iff]
  refine and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [sum_ratVec_mul]
  exact Rat.cast_lt

/-- The rational point `z / n`. -/
def ptQ (z : ι → ℤ) (n : ℕ) : ι → ℚ := fun j => (z j : ℚ) / n

omit [Fintype ι] in
/-- For `n > 0`, an integer vector `z` lies in `n • S` if and only if `z / n` lies in `S`. -/
theorem intVec_mem_smul_iff {z : ι → ℤ} {n : ℕ} (hn : 0 < n) (S : Set (ι → ℝ)) :
    intVec z ∈ (n : ℝ) • S ↔ ratVec (ptQ z n) ∈ S := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hn']
  have : (n : ℝ)⁻¹ • intVec z = ratVec (ptQ z n) := by
    funext j
    simp [intVec, ratVec, ptQ, div_eq_inv_mul]
  rw [this]

end RatPoints

/-! ### The integer system of a polyhedron -/

section System

variable {ι : Type*} [Fintype ι] {k : ℕ} (δ : Fin k → ι → ℚ) (a : Fin k → ℚ)
  (D : Fin k → ι → ℤ) (A : Fin k → ℤ)

/-- Tightness of a row, decided classically. -/
noncomputable instance decidablePredIsTight : DecidablePred (IsTight δ a) :=
  Classical.decPred _

/-- The integer rows `(γ, t) ↦ γ · Dᵢ - Aᵢ t`. -/
def rowMat : Matrix (Fin k) (Option ι) ℤ := fun i o => o.elim (-A i) (D i)

/-- The rows that are tight on `P`. -/
abbrev TightRow := {i : Fin k // IsTight δ a i}

/-- The rows that are not tight on `P`. -/
abbrev LooseRow := {i : Fin k // ¬ IsTight δ a i}

/-- The equations `γ · Dᵢ - Aᵢ t = 0` for the tight rows. -/
def tightMat : Matrix (TightRow δ a) (Option ι) ℤ := fun i => rowMat D A i.1

/-- The inequalities `Aᵢ t - γ · Dᵢ ≥ 0` for the rows that are not tight. -/
def looseMat : Matrix (LooseRow δ a) (Option ι) ℤ := fun i o => -rowMat D A i.1 o

/-- The integer system `Φ` with variables `(γ, t, w)` whose `ℕ`-solutions describe `P`. -/
noncomputable def ehrhartSystem :
    Matrix (TightRow δ a ⊕ LooseRow δ a) (Option ι ⊕ LooseRow δ a) ℤ :=
  slackMatrix (tightMat δ a D A) (looseMat δ a D A)

/-- The value `γ · δᵢ - aᵢ t` of the `i`-th row at `x = (γ, t)`. -/
def rowVal (x : Option ι → ℕ) (i : Fin k) : ℚ :=
  ∑ j, (x (some j) : ℚ) * δ i j - a i * x none

variable {δ a D A} {L : ℕ} (hD : ∀ i j, (D i j : ℚ) = L * δ i j) (hA : ∀ i, (A i : ℚ) = L * a i)

include hD hA

/-- The `i`-th row of `rowMat D A` at `x` is `L` times `rowVal δ a x i`. -/
theorem rowMat_mulVec (x : Option ι → ℕ) (i : Fin k) :
    ((rowMat D A).mulVec (fun o => (x o : ℤ)) i : ℚ) = L * rowVal δ a x i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, rowMat, Option.elim, rowVal]
  push_cast
  simp only [hA, hD]
  have h : ∑ j, (L : ℚ) * δ i j * (x (some j) : ℚ) = L * ∑ j, (x (some j) : ℚ) * δ i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  ring

/-- The row of `looseMat δ a D A` indexed by `i` at `x` is `-L` times `rowVal δ a x i`. -/
theorem looseMat_mulVec (x : Option ι → ℕ) (i : LooseRow δ a) :
    ((looseMat δ a D A).mulVec (fun o => (x o : ℤ)) i : ℚ) = -(L * rowVal δ a x i.1) := by
  rw [← rowMat_mulVec hD hA]
  simp [looseMat, Matrix.mulVec, dotProduct]

/-- For `L > 0`, `x` solves `tightMat δ a D A x = 0`, `looseMat δ a D A x ≥ 0` if and only if
`rowVal δ a x i` vanishes on the tight rows and is nonpositive on the others. -/
theorem mem_ineqSolSet_iff (hL : 0 < L) (x : Option ι → ℕ) :
    x ∈ ineqSolSet (tightMat δ a D A) (looseMat δ a D A) ↔
      (∀ i, IsTight δ a i → rowVal δ a x i = 0) ∧ ∀ i, ¬ IsTight δ a i → rowVal δ a x i ≤ 0 := by
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have hzero : ∀ i : TightRow δ a,
      (tightMat δ a D A).mulVec (fun o => (x o : ℤ)) i = 0 ↔ rowVal δ a x i.1 = 0 := by
    intro i
    rw [← (Int.cast_injective (α := ℚ)).eq_iff, Int.cast_zero]
    change ((rowMat D A).mulVec (fun o => (x o : ℤ)) i.1 : ℚ) = 0 ↔ _
    rw [rowMat_mulVec hD hA, mul_eq_zero]
    simp [hL'.ne']
  have hle : ∀ i : LooseRow δ a,
      0 ≤ (looseMat δ a D A).mulVec (fun o => (x o : ℤ)) i ↔ rowVal δ a x i.1 ≤ 0 := by
    intro i
    have h0 := looseMat_mulVec hD hA x i
    constructor
    · intro h
      have h' : (0 : ℚ) ≤ ((looseMat δ a D A).mulVec (fun o => (x o : ℤ)) i : ℚ) := by
        exact_mod_cast h
      rw [h0] at h'
      nlinarith
    · intro h
      have h' : (0 : ℚ) ≤ ((looseMat δ a D A).mulVec (fun o => (x o : ℤ)) i : ℚ) := by
        rw [h0]
        nlinarith
      exact_mod_cast h'
  change ((tightMat δ a D A).mulVec _ = 0 ∧ ∀ j, 0 ≤ (looseMat δ a D A).mulVec _ j) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => (hzero ⟨i, hi⟩).1 (congrFun h1 ⟨i, hi⟩),
      fun i hi => (hle ⟨i, hi⟩).1 (h2 ⟨i, hi⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨funext fun i => (hzero i).2 (h1 i.1 i.2), fun i => (hle i).2 (h2 i.1 i.2)⟩

/-- For `L > 0`, every row value `rowVal δ a x i` of a solution `x` of
`tightMat δ a D A x = 0`, `looseMat δ a D A x ≥ 0` is nonpositive. -/
theorem rowVal_nonpos_of_mem_ineqSolSet (hL : 0 < L) {x : Option ι → ℕ}
    (hx : x ∈ ineqSolSet (tightMat δ a D A) (looseMat δ a D A)) (i : Fin k) :
    rowVal δ a x i ≤ 0 := by
  obtain ⟨h1, h2⟩ := (mem_ineqSolSet_iff hD hA hL x).1 hx
  by_cases hi : IsTight δ a i
  · exact (h1 i hi).le
  · exact h2 i hi

omit hD hA in
/-- If `x none = n > 0`, then `rowVal δ a x i = n ((γ / n) · δᵢ - aᵢ)`, where `γ` is the
restriction of `x` to `ι`. -/
theorem rowVal_eq_of_pos {x : Option ι → ℕ} {n : ℕ} (hn : 0 < n) (hx : x none = n)
    (i : Fin k) :
    rowVal δ a x i = n * (∑ j, ptQ (fun j => (x (some j) : ℤ)) n j * δ i j - a i) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [rowVal, ptQ, hx]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  · ring

/-- The coordinates `γ` of a solution `(γ, t, w)`. -/
def gammaOf (β : Option ι ⊕ LooseRow δ a → ℕ) : ι → ℤ := fun j => β (Sum.inl (some j))

/-- A solution `(γ, n, w)` with `n > 0` gives the point `γ / n` of `P`, and its slack
coordinates are `wᵢ = L n (aᵢ - (γ / n) · δᵢ)`. -/
theorem ptQ_mem_of_mem_solMonoid (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    {β : Option ι ⊕ LooseRow δ a → ℕ} (hβ : β ∈ solMonoid (ehrhartSystem δ a D A))
    (hβn : β (Sum.inl none) = n) :
    ratVec (ptQ (gammaOf β) n) ∈ hPolyhedron δ a ∧ ∀ i : LooseRow δ a,
      (β (Sum.inr i) : ℚ) = -(L * (n * (∑ j, ptQ (gammaOf β) n j * δ i.1 j - a i.1))) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hr := fun i => rowVal_eq_of_pos (δ := δ) (a := a) (x := β ∘ Sum.inl) hn hβn i
  refine ⟨ratVec_mem_hPolyhedron_iff.2 fun i => ?_, fun i => ?_⟩
  · have h := rowVal_nonpos_of_mem_ineqSolSet hD hA hL (comp_inl_mem_ineqSolSet hβ) i
    rw [hr i] at h
    exact le_of_not_gt fun hlt => absurd h (not_le.2 (mul_pos hn' (sub_pos.2 hlt)))
  · have hslack := hβ
    rw [ehrhartSystem, mem_solMonoid_slackMatrix_iff] at hslack
    have h1 := hslack.2 i
    have h2 := looseMat_mulVec hD hA (β ∘ Sum.inl) i
    have h3 := hr i.1
    change rowVal δ a (β ∘ Sum.inl) i.1 =
      n * (∑ j, ptQ (gammaOf β) n j * δ i.1 j - a i.1) at h3
    rw [← h3]
    have h4 : (((β (Sum.inr i) : ℕ) : ℤ) : ℚ) = -(L * rowVal δ a (β ∘ Sum.inl) i.1) := by
      rw [← h1]
      exact h2
    exact_mod_cast h4

/-- A lattice point `z` with `z / n ∈ P`, `n > 0`, comes from a solution `(z, n, w)`. -/
theorem exists_mem_solMonoid_of_ptQ_mem (hL : 0 < L)
    (hge : ∀ α ∈ hPolyhedron δ a, ∀ j, 1 ≤ α j) {n : ℕ} (hn : 0 < n) {z : ι → ℤ}
    (hz : ratVec (ptQ z n) ∈ hPolyhedron δ a) :
    ∃ β ∈ solMonoid (ehrhartSystem δ a D A), β (Sum.inl none) = n ∧ gammaOf β = z ∧
      ∀ j, 0 < β (Sum.inl (some j)) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hzpos : ∀ j, 0 < z j := by
    intro j
    have h1 := hge _ hz j
    simp only [ratVec, ptQ] at h1
    have h2 : (1 : ℚ) ≤ z j / n := by exact_mod_cast h1
    rw [le_div_iff₀ hn', one_mul] at h2
    have : (0 : ℚ) < z j := lt_of_lt_of_le hn' h2
    exact_mod_cast this
  let x : Option ι → ℕ := fun o => o.elim n fun j => (z j).toNat
  have hxz : (fun j => ((x (some j) : ℕ) : ℤ)) = z :=
    funext fun j => Int.toNat_of_nonneg (hzpos j).le
  have hr : ∀ i, rowVal δ a x i = n * (∑ j, ptQ z n j * δ i j - a i) := by
    intro i
    rw [rowVal_eq_of_pos hn rfl i, hxz]
  have hxmem : x ∈ ineqSolSet (tightMat δ a D A) (looseMat δ a D A) := by
    rw [mem_ineqSolSet_iff hD hA hL]
    refine ⟨fun i hi => ?_, fun i _ => ?_⟩
    · rw [hr i, hi.sum_eq hz, sub_self, mul_zero]
    · rw [hr i]
      exact mul_nonpos_of_nonneg_of_nonpos hn'.le
        (sub_nonpos.2 (ratVec_mem_hPolyhedron_iff.1 hz i))
  exact ⟨liftSlack (looseMat δ a D A) x, liftSlack_mem_solMonoid hxmem, rfl, hxz,
    fun j => Int.lt_toNat.2 (hzpos j)⟩

omit hD hA in
/-- A solution `(γ, t, w)` is determined by `γ` and `t`. -/
theorem injOn_gammaOf (n : ℕ) :
    Set.InjOn gammaOf
      {β | β ∈ solMonoid (ehrhartSystem δ a D A) ∧ β (Sum.inl none) = n} := by
  rintro β ⟨hβ, hβn⟩ β' ⟨hβ', hβn'⟩ hg
  have hinl : ∀ o, β (Sum.inl o) = β' (Sum.inl o) := by
    rintro (_ | j)
    · rw [hβn, hβn']
    · have := congrFun hg j
      simp only [gammaOf] at this
      exact_mod_cast this
  rw [ehrhartSystem, mem_solMonoid_slackMatrix_iff] at hβ hβ'
  funext c
  rcases c with o | i
  · exact hinl o
  · have h1 := hβ.2 i
    have h2 := hβ'.2 i
    have hf : (fun j => (β (Sum.inl j) : ℤ)) = fun j => (β' (Sum.inl j) : ℤ) :=
      funext fun o => by rw [hinl o]
    rw [hf, h2] at h1
    exact_mod_cast h1.symm

/-- For `n > 0`, `gammaOf` maps the solutions of `ehrhartSystem δ a D A` with `t = n` onto the
lattice points of `n P`. -/
theorem image_gammaOf_levelSet (hL : 0 < L) (hge : ∀ α ∈ hPolyhedron δ a, ∀ j, 1 ≤ α j)
    {n : ℕ} (hn : 0 < n) :
    gammaOf '' {β | β ∈ solMonoid (ehrhartSystem δ a D A) ∧ β (Sum.inl none) = n} =
      latticePoints ((n : ℝ) • hPolyhedron δ a) := by
  ext z
  constructor
  · rintro ⟨β, ⟨hβ, hβn⟩, rfl⟩
    exact (intVec_mem_smul_iff hn _).2 (ptQ_mem_of_mem_solMonoid hD hA hL hn hβ hβn).1
  · intro hz
    obtain ⟨β, hβ, hβn, hg, -⟩ :=
      exists_mem_solMonoid_of_ptQ_mem hD hA hL hge hn ((intVec_mem_smul_iff hn _).1 hz)
    exact ⟨β, ⟨hβ, hβn⟩, hg⟩

/-- For `n > 0`, `gammaOf` maps the positive solutions of `ehrhartSystem δ a D A` with `t = n`
onto the lattice points of the dilated relative interior `n P°`. -/
theorem image_gammaOf_posLevelSet (hL : 0 < L) (hge : ∀ α ∈ hPolyhedron δ a, ∀ j, 1 ≤ α j)
    {n : ℕ} (hn : 0 < n) :
    gammaOf '' {β | β ∈ posSolSet (ehrhartSystem δ a D A) ∧ β (Sum.inl none) = n} =
      latticePoints ((n : ℝ) • intrinsicInterior ℝ (hPolyhedron δ a)) := by
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  ext z
  constructor
  · rintro ⟨β, ⟨⟨hβ, hpos⟩, hβn⟩, rfl⟩
    obtain ⟨hP, hw⟩ := ptQ_mem_of_mem_solMonoid hD hA hL hn hβ hβn
    refine (intVec_mem_smul_iff hn _).2 (ratVec_mem_intrinsicInterior_iff.2 ⟨hP, fun i hi => ?_⟩)
    have h2 : (0 : ℚ) < β (Sum.inr ⟨i, hi⟩) := by exact_mod_cast hpos _
    rw [hw ⟨i, hi⟩] at h2
    refine lt_of_not_ge fun hge' => ?_
    have := mul_nonneg hL'.le (mul_nonneg hn'.le (sub_nonneg.2 hge'))
    linarith
  · intro hz
    obtain ⟨hP, hstrict⟩ := ratVec_mem_intrinsicInterior_iff.1 ((intVec_mem_smul_iff hn _).1 hz)
    obtain ⟨β, hβ, hβn, hg, hγpos⟩ := exists_mem_solMonoid_of_ptQ_mem hD hA hL hge hn hP
    have hw := (ptQ_mem_of_mem_solMonoid hD hA hL hn hβ hβn).2
    refine ⟨β, ⟨⟨hβ, fun c => ?_⟩, hβn⟩, hg⟩
    rcases c with (_ | j) | i
    · exact hβn ▸ hn
    · exact hγpos j
    · have h1 := hw i
      rw [hg] at h1
      have hs := hstrict i.1 i.2
      have : (0 : ℚ) < β (Sum.inr i) := by
        rw [h1]
        have := mul_pos hL' (mul_pos hn' (sub_pos.2 hs))
        linarith
      exact_mod_cast this

/-- For `n > 0`, `i(P, n)` is the number of solutions of `ehrhartSystem δ a D A` with `t = n`. -/
theorem ehrhartCount_hPolyhedron_eq (hL : 0 < L) (hge : ∀ α ∈ hPolyhedron δ a, ∀ j, 1 ≤ α j)
    {n : ℕ} (hn : 0 < n) :
    ehrhartCount (hPolyhedron δ a) n =
      {β | β ∈ solMonoid (ehrhartSystem δ a D A) ∧ β (Sum.inl none) = n}.ncard := by
  rw [ehrhartCount, ← image_gammaOf_levelSet hD hA hL hge hn,
    (injOn_gammaOf n).ncard_image]

/-- For `n > 0`, `ī(P, n)` is the number of positive solutions of `ehrhartSystem δ a D A` with
`t = n`. -/
theorem interiorEhrhartCount_hPolyhedron_eq (hL : 0 < L)
    (hge : ∀ α ∈ hPolyhedron δ a, ∀ j, 1 ≤ α j) {n : ℕ} (hn : 0 < n) :
    interiorEhrhartCount (hPolyhedron δ a) n =
      {β | β ∈ posSolSet (ehrhartSystem δ a D A) ∧ β (Sum.inl none) = n}.ncard := by
  have hinj : Set.InjOn gammaOf
      {β | β ∈ posSolSet (ehrhartSystem δ a D A) ∧ β (Sum.inl none) = n} :=
    (injOn_gammaOf (δ := δ) (a := a) (D := D) (A := A) n).mono <| by
      rintro β ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
  rw [interiorEhrhartCount, ← image_gammaOf_posLevelSet hD hA hL hge hn,
    hinj.ncard_image]

/-- A solution `(γ, t, w)` gives the element `(γ, t)` of `E_P`. -/
theorem pair_mem_ehrhartMonoid (hL : 0 < L) {β : Option ι ⊕ LooseRow δ a → ℕ}
    (hβ : β ∈ solMonoid (ehrhartSystem δ a D A)) :
    ((fun j => β (Sum.inl (some j))), β (Sum.inl none)) ∈ ehrhartMonoid δ a := by
  intro i
  have h := rowVal_nonpos_of_mem_ineqSolSet hD hA hL (comp_inl_mem_ineqSolSet hβ) i
  simp only [rowVal, Function.comp_apply] at h
  change ∑ j, (β (Sum.inl (some j)) : ℚ) * δ i j ≤ a i * β (Sum.inl none)
  linarith

/-- For `P` nonempty and bounded, the only solution of `ehrhartSystem δ a D A` with `t = 0` is
`0`. -/
theorem levelSet_zero (hL : 0 < L) (hne : (hPolyhedron δ a).Nonempty)
    (hb : Bornology.IsBounded (hPolyhedron δ a)) :
    {β | β ∈ solMonoid (ehrhartSystem δ a D A) ∧ β (Sum.inl none) = 0} = {0} := by
  ext β
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hβ, hβ0⟩
    let x : (ι → ℕ) × ℕ := (fun j => β (Sum.inl (some j)), β (Sum.inl none))
    have hxE : x ∈ ehrhartMonoid δ a := pair_mem_ehrhartMonoid hD hA hL hβ
    have hx0 : x = 0 := by
      by_contra hx0
      have := ((mem_ehrhartMonoid_iff rfl hne hb hx0).1 hxE).1
      simp [x, hβ0] at this
    have hinl : ∀ o, β (Sum.inl o) = 0 := by
      rintro (_ | j)
      · exact hβ0
      · exact congrFun (congrArg Prod.fst hx0) j
    rw [ehrhartSystem, mem_solMonoid_slackMatrix_iff] at hβ
    funext c
    rcases c with o | i
    · exact hinl o
    · have h1 := hβ.2 i
      have hf : (fun j => (β (Sum.inl j) : ℤ)) = 0 := funext fun o => by simp [hinl o]
      rw [hf, Matrix.mulVec_zero] at h1
      simp only [Pi.zero_apply] at h1
      exact_mod_cast h1.symm
  · rintro rfl
    exact ⟨zero_mem _, rfl⟩

/-- If the relative interior of `P` contains a rational point and every point of `P` has all
coordinates at least `1`, then the monoid of `ehrhartSystem δ a D A` is positive. -/
theorem isPositiveMonoid_ehrhartSystem (hL : 0 < L)
    (hge : ∀ α ∈ hPolyhedron δ a, ∀ j, 1 ≤ α j) {p : ι → ℚ}
    (hp : ratVec p ∈ intrinsicInterior ℝ (hPolyhedron δ a)) :
    IsPositiveMonoid (ehrhartSystem δ a D A) := by
  choose z hz using exists_vecDen_mul_eq_intCast p
  have hn := vecDen_pos p
  have hpz : ptQ z (vecDen p) = p := by
    funext j
    have hn' : (vecDen p : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [ptQ, ← hz j]
    field_simp
  have hmem : z ∈ latticePoints ((vecDen p : ℝ) • intrinsicInterior ℝ (hPolyhedron δ a)) := by
    change intVec z ∈ (vecDen p : ℝ) • intrinsicInterior ℝ (hPolyhedron δ a)
    rwa [intVec_mem_smul_iff hn, hpz]
  rw [← image_gammaOf_posLevelSet hD hA hL hge hn] at hmem
  obtain ⟨β, ⟨hβ, -⟩, -⟩ := hmem
  exact ⟨β, hβ⟩

/-- An element `(γ, t)` of `E_P` comes from a solution `(γ, t, w)`. -/
theorem exists_mem_solMonoid_of_mem_ehrhartMonoid (hL : 0 < L)
    (hne : (hPolyhedron δ a).Nonempty) (hb : Bornology.IsBounded (hPolyhedron δ a))
    {x : (ι → ℕ) × ℕ} (hx : x ∈ ehrhartMonoid δ a) :
    ∃ β ∈ solMonoid (ehrhartSystem δ a D A),
      (fun j => β (Sum.inl (some j))) = x.1 ∧ β (Sum.inl none) = x.2 := by
  let y : Option ι → ℕ := fun o => o.elim x.2 x.1
  have hy : y ∈ ineqSolSet (tightMat δ a D A) (looseMat δ a D A) := by
    rw [mem_ineqSolSet_iff hD hA hL]
    refine ⟨fun i hi => ?_, fun i _ => ?_⟩
    · by_cases hx0 : x = 0
      · subst hx0
        simp [rowVal, y]
      obtain ⟨ht, hxP⟩ := (mem_ehrhartMonoid_iff rfl hne hb hx0).1 hx
      rw [rowVal_eq_of_pos ht rfl i]
      have hpt : ratVec (ptQ (fun j => ((y (some j) : ℕ) : ℤ)) x.2) ∈ hPolyhedron δ a := by
        convert hxP using 1
        funext j
        simp [ratVec, ptQ, y]
      rw [hi.sum_eq hpt, sub_self, mul_zero]
    · have := hx i
      simp only [rowVal, y, Option.elim]
      linarith
  refine ⟨liftSlack (looseMat δ a D A) y, liftSlack_mem_solMonoid hy, rfl, rfl⟩

omit hD hA in
/-- The projection `(γ, t, w) ↦ (γ, t)`. -/
def pairProj : ((Option ι ⊕ LooseRow δ a) → ℚ) →ₗ[ℚ] (ι → ℚ) × ℚ :=
  (LinearMap.pi fun j => LinearMap.proj (Sum.inl (some j))).prod (LinearMap.proj (Sum.inl none))

omit hD hA in
/-- `pairProj v` is `(γ, t)` for `v = (γ, t, w)`. -/
theorem pairProj_apply (v : (Option ι ⊕ LooseRow δ a) → ℚ) :
    pairProj v = ((fun j => v (Sum.inl (some j))), v (Sum.inl none)) := rfl

/-- The projection `(γ, t, w) ↦ (γ, t)` of the solution cone of `ehrhartSystem δ a D A` spans the
rational span of `E_P`. -/
theorem span_image_pairProj_solCone (hL : 0 < L) (hne : (hPolyhedron δ a).Nonempty)
    (hb : Bornology.IsBounded (hPolyhedron δ a)) :
    Submodule.span ℚ (pairProj ''
        (solCone (ehrhartSystem δ a D A) : Set ((Option ι ⊕ LooseRow δ a) → ℚ))) =
      Submodule.span ℚ (natPairCast '' ehrhartMonoid δ a) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, ⟨hv0, hvΦ⟩, rfl⟩
    choose z hz using exists_vecDen_mul_eq_intCast v
    have hM' : (vecDen v : ℚ) ≠ 0 := by exact_mod_cast (vecDen_pos v).ne'
    have hz0 : ∀ c, 0 ≤ z c := fun c => by
      have : (0 : ℚ) ≤ z c := hz c ▸ mul_nonneg (Nat.cast_nonneg _) (hv0 c)
      exact_mod_cast this
    let w : (Option ι ⊕ LooseRow δ a) → ℕ := fun c => (z c).toNat
    have hwc : ∀ c, (w c : ℚ) = vecDen v * v c := fun c => by
      rw [hz c]
      exact_mod_cast Int.toNat_of_nonneg (hz0 c)
    have hw : w ∈ solMonoid (ehrhartSystem δ a D A) := by
      refine mem_solMonoid_iff_castQ_mem_solCone.2 ⟨fun _ => Nat.cast_nonneg _, ?_⟩
      have : castQ w = (vecDen v : ℚ) • v := funext hwc
      rw [this, Matrix.mulVec_smul, hvΦ, smul_zero]
    have hE := pair_mem_ehrhartMonoid hD hA hL hw
    have : pairProj v = (vecDen v : ℚ)⁻¹ •
        natPairCast ((fun j => w (Sum.inl (some j))), w (Sum.inl none)) := by
      rw [pairProj_apply]
      ext j
      · simp only [natPairCast, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, hwc]
        field_simp
      · simp only [natPairCast, Prod.smul_snd, smul_eq_mul, hwc]
        field_simp
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hE, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨γ, t⟩, hx, rfl⟩
    obtain ⟨β, hβ, h1, h2⟩ := exists_mem_solMonoid_of_mem_ehrhartMonoid hD hA hL hne hb hx
    refine Submodule.subset_span ⟨castQ β, mem_solMonoid_iff_castQ_mem_solCone.1 hβ, ?_⟩
    dsimp only at h1 h2
    subst h1 h2
    rfl

/-- The solution cone of the system has dimension `dim P + 1`. -/
theorem solDim_ehrhartSystem (hL : 0 < L) (hne : (hPolyhedron δ a).Nonempty)
    (hb : Bornology.IsBounded (hPolyhedron δ a))
    (hge : ∀ α ∈ hPolyhedron δ a, ∀ j, 1 ≤ α j) :
    solDim (ehrhartSystem δ a D A) = polytopeDim (hPolyhedron δ a) + 1 := by
  have hspan := span_image_pairProj_solCone hD hA hL hne hb
  set Φ := ehrhartSystem δ a D A with hΦ
  set C := Submodule.span ℚ (solCone Φ : Set ((Option ι ⊕ LooseRow δ a) → ℚ)) with hC
  have hker : C ≤ LinearMap.ker (Φ.map (Int.cast : ℤ → ℚ)).mulVecLin :=
    Submodule.span_le.2 fun w hw => hw.2
  have hinj : ∀ v ∈ C, pairProj v = 0 → v = 0 := by
    intro v hv h0
    have hk : (Φ.map (Int.cast : ℤ → ℚ)).mulVec v = 0 := hker hv
    have hinl : ∀ o, v (Sum.inl o) = 0 := by
      rintro (_ | j)
      · exact congrArg Prod.snd h0
      · exact congrFun (congrArg Prod.fst h0) j
    funext c
    rcases c with o | i
    · exact hinl o
    · have := congrFun hk (Sum.inr i)
      simpa [hΦ, ehrhartSystem, slackMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks, hinl, Matrix.one_apply] using this
  have hrange : LinearMap.range (pairProj ∘ₗ C.subtype) =
      Submodule.span ℚ (pairProj '' (solCone Φ : Set ((Option ι ⊕ LooseRow δ a) → ℚ))) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hC, Submodule.map_span]
  have hfinj : Function.Injective (pairProj ∘ₗ C.subtype) := by
    intro u u' huu
    have h0 : pairProj ((u : (Option ι ⊕ LooseRow δ a) → ℚ) -
        (u' : (Option ι ⊕ LooseRow δ a) → ℚ)) = 0 := by
      rw [map_sub, sub_eq_zero]
      simpa using huu
    exact Subtype.ext (sub_eq_zero.1 (hinj _ (sub_mem u.2 u'.2) h0))
  have hnonneg : ∀ α ∈ hPolyhedron δ a, ∀ j, 0 ≤ α j := fun α hα j =>
    zero_le_one.trans (hge α hα j)
  unfold solDim
  rw [← hC, ← LinearMap.finrank_range_of_inj hfinj, hrange, hspan,
    finrank_span_natPairCast_ehrhartMonoid rfl hne hb hnonneg]

omit [Fintype ι] hD hA in
/-- There is a positive `L : ℕ` such that `L δ` and `L a` have integer entries. -/
theorem exists_integer_scaling [Finite ι] (δ : Fin k → ι → ℚ) (a : Fin k → ℚ) :
    ∃ L : ℕ, 0 < L ∧ (∃ D : Fin k → ι → ℤ, ∀ i j, (D i j : ℚ) = L * δ i j) ∧
      ∃ A : Fin k → ℤ, ∀ i, (A i : ℚ) = L * a i := by
  have := Fintype.ofFinite ι
  refine ⟨∏ i, vecDen (δ i) * (a i).den, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => Nat.mul_pos (vecDen_pos _) (a i).den_pos
  · have : ∀ i j, ∃ z : ℤ, ((∏ i, vecDen (δ i) * (a i).den : ℕ) : ℚ) * δ i j = z := by
      intro i j
      exact exists_mul_eq_intCast_of_den_dvd <|
        ((Finset.dvd_lcm (Finset.mem_univ j)).trans (dvd_mul_right _ _)).trans
          (Finset.dvd_prod_of_mem (fun i => vecDen (δ i) * (a i).den) (Finset.mem_univ i))
    choose D hD using this
    exact ⟨D, fun i j => (hD i j).symm⟩
  · have : ∀ i, ∃ z : ℤ, ((∏ i, vecDen (δ i) * (a i).den : ℕ) : ℚ) * a i = z := by
      intro i
      exact exists_mul_eq_intCast_of_den_dvd <| (dvd_mul_left _ _).trans
        (Finset.dvd_prod_of_mem (fun i => vecDen (δ i) * (a i).den) (Finset.mem_univ i))
    choose A hA using this
    exact ⟨A, fun i => (hA i).symm⟩

end System

section Assembly

variable {ι : Type*} [Fintype ι] {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}

/-- The integer system for a nonempty bounded polyhedron `P ≥ 1` with a rational point in its
relative interior. -/
theorem exists_system_of_hPolyhedron (hne : (hPolyhedron δ a).Nonempty)
    (hb : Bornology.IsBounded (hPolyhedron δ a)) (hge : ∀ α ∈ hPolyhedron δ a, ∀ j, 1 ≤ α j)
    {p : ι → ℚ} (hp : ratVec p ∈ intrinsicInterior ℝ (hPolyhedron δ a)) :
    ∃ (m r : ℕ) (Φ : Matrix (Fin r) (Fin m) ℤ) (t₀ : Fin m),
      IsPositiveMonoid Φ ∧ solDim Φ = polytopeDim (hPolyhedron δ a) + 1 ∧
      (∀ n, ehrhartCount (hPolyhedron δ a) n = levelCount Φ (Pi.single t₀ 1) n) ∧
      ∀ n, 0 < n → interiorEhrhartCount (hPolyhedron δ a) n =
        {α | α ∈ posSolSet Φ ∧ α t₀ = n}.ncard := by
  obtain ⟨L, hL, ⟨D, hD⟩, ⟨A, hA⟩⟩ := exists_integer_scaling δ a
  let eC := (Fintype.equivFin (Option ι ⊕ LooseRow δ a)).symm
  let eR := (Fintype.equivFin (TightRow δ a ⊕ LooseRow δ a)).symm
  refine ⟨_, _, (ehrhartSystem δ a D A).submatrix eR eC, eC.symm (Sum.inl none), ?_, ?_, ?_, ?_⟩
  · exact (isPositiveMonoid_submatrix_iff _ eR eC).2
      (isPositiveMonoid_ehrhartSystem hD hA hL hge hp)
  · rw [solDim_submatrix]
    exact solDim_ehrhartSystem hD hA hL hne hb hge
  · intro n
    rw [levelCount_submatrix]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [levelSet_zero hD hA hL hne hb, ehrhartCount_zero hne, Set.ncard_singleton]
    · exact ehrhartCount_hPolyhedron_eq hD hA hL hge hn
  · intro n hn
    rw [ncard_posSolSet_submatrix]
    exact interiorEhrhartCount_hPolyhedron_eq hD hA hL hge hn

/-- The barycenter of the vertices of a rational polytope `P = conv s` is a rational point of
its relative interior. -/
theorem exists_ratVec_mem_intrinsicInterior {s : Finset (ι → ℚ)} (hs : s.Nonempty)
    (hP : hPolyhedron δ a = convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))) :
    ∃ p : ι → ℚ, ratVec p ∈ intrinsicInterior ℝ (hPolyhedron δ a) := by
  have hsP : ∀ b ∈ s, ∀ i, ∑ j, b j * δ i j ≤ a i := fun b hb =>
    ratVec_mem_hPolyhedron_iff.1 (hP ▸ subset_convexHull ℝ _ ⟨b, hb, rfl⟩)
  have hloose : ∀ i, ¬ IsTight δ a i → ∃ b ∈ s, ∑ j, b j * δ i j < a i := by
    intro i hi
    by_contra h
    apply hi
    have hall : ∀ b ∈ s, ∑ j, b j * δ i j = a i := fun b hb =>
      le_antisymm (hsP b hb i) (not_lt.1 fun hlt => h ⟨b, hb, hlt⟩)
    intro α hα
    have hconv : Convex ℝ ((dotLin fun j => (δ i j : ℝ)) ⁻¹' {(a i : ℝ)}) :=
      (convex_singleton _).linear_preimage _
    have hsub : ratVec '' (s : Set (ι → ℚ)) ⊆ (dotLin fun j => (δ i j : ℝ)) ⁻¹' {(a i : ℝ)} := by
      rintro _ ⟨b, hb, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, dotLin_apply, sum_ratVec_mul]
      exact_mod_cast hall b hb
    rw [hP] at hα
    have := convexHull_min hsub hconv hα
    simpa [dotLin_apply] using this
  have hN : (0 : ℚ) < s.card := by exact_mod_cast Finset.card_pos.2 hs
  let p : ι → ℚ := fun j => (s.card : ℚ)⁻¹ * ∑ b ∈ s, b j
  have hpdot : ∀ i, ∑ j, p j * δ i j = (s.card : ℚ)⁻¹ * ∑ b ∈ s, ∑ j, b j * δ i j := by
    intro i
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Finset.sum_mul]
  have hconst : ∀ i, ∑ _b ∈ s, a i = s.card * a i := fun i => by
    rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨p, ratVec_mem_intrinsicInterior_iff.2
    ⟨ratVec_mem_hPolyhedron_iff.2 fun i => ?_, fun i hi => ?_⟩⟩
  · rw [hpdot, inv_mul_le_iff₀ hN, ← hconst]
    exact Finset.sum_le_sum fun b hb => hsP b hb i
  · rw [hpdot, inv_mul_lt_iff₀ hN, ← hconst]
    exact Finset.sum_lt_sum (fun b hb => hsP b hb i) (hloose i hi)

end Assembly

/-- Translation does not change the dimension of a polytope. -/
theorem polytopeDim_vadd {ι : Type*} (v : ι → ℝ) (P : Set (ι → ℝ)) :
    polytopeDim (v +ᵥ P) = polytopeDim P := by
  rw [polytopeDim, polytopeDim, direction_affineSpan, direction_affineSpan, vectorSpan_vadd]

/-- The counts `i(P, n)` and `ī(P, n)` of a nonempty rational polytope are level counts of a
positive integer system whose solution cone has dimension `dim P + 1`. -/
theorem exists_isPositiveMonoid_ehrhartCount_eq_levelCount_of_isRationalPolytope {ι : Type*}
    [Finite ι] {P : Set (ι → ℝ)} (hP : IsRationalPolytope P) (hne : P.Nonempty) :
    ∃ (m r : ℕ) (Φ : Matrix (Fin r) (Fin m) ℤ) (t₀ : Fin m),
      IsPositiveMonoid Φ ∧ solDim Φ = polytopeDim P + 1 ∧
      (∀ n, ehrhartCount P n = levelCount Φ (Pi.single t₀ 1) n) ∧
      ∀ n, 0 < n → interiorEhrhartCount P n = {α | α ∈ posSolSet Φ ∧ α t₀ = n}.ncard := by
  cases nonempty_fintype ι
  obtain ⟨s, hs⟩ := hP
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [hs] at hne
  let γ₀ : ι → ℤ := fun j => ⌈1 - s.inf' hsne (fun b => b j)⌉
  let c : ι → ℚ := fun j => (γ₀ j : ℚ)
  let s' := s.image (· + c)
  have hP' : intVec γ₀ +ᵥ P = convexHull ℝ (ratVec '' (s' : Set (ι → ℚ))) := by
    rw [hs, ← convexHull_vadd]
    congr 1
    rw [← Set.image_vadd, Finset.coe_image, Set.image_image, Set.image_image]
    congr 1
    funext b j
    simp [intVec, ratVec, c, add_comm]
  have hs'ge : ∀ b ∈ s', ∀ j, 1 ≤ b j := by
    intro b hb j
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hb
    have h1 := Finset.inf'_le (fun b => b j) hb₀
    have h2 := Int.le_ceil (1 - s.inf' hsne fun b => b j)
    simp only [Pi.add_apply, c, γ₀]
    linarith
  have hge : ∀ α ∈ intVec γ₀ +ᵥ P, ∀ j, 1 ≤ α j := by
    have hconv : Convex ℝ {α : ι → ℝ | ∀ j, 1 ≤ α j} := by
      have : {α : ι → ℝ | ∀ j, 1 ≤ α j} =
          ⋂ j, (LinearMap.proj j : (ι → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Set.Ici 1 := by
        ext
        simp
      rw [this]
      exact convex_iInter fun j => (convex_Ici 1).linear_preimage _
    have hsub : ratVec '' (s' : Set (ι → ℚ)) ⊆ {α | ∀ j, 1 ≤ α j} := by
      rintro _ ⟨b, hb, rfl⟩ j
      simp only [ratVec]
      exact_mod_cast hs'ge b hb j
    intro α hα
    rw [hP'] at hα
    exact convexHull_min hsub hconv hα
  obtain ⟨k, δ, a, hPδ, hb⟩ :=
    (isRationalPolytope_iff_exists_hPolyhedron (intVec γ₀ +ᵥ P)).1 ⟨s', hP'⟩
  obtain ⟨p, hp⟩ := exists_ratVec_mem_intrinsicInterior (hsne.image _) (hPδ.symm.trans hP')
  obtain ⟨x, hx⟩ := hne
  have hne' : (hPolyhedron δ a).Nonempty := hPδ ▸ ⟨_, Set.vadd_mem_vadd_set hx⟩
  obtain ⟨m, r, Φ, t₀, h1, h2, h3, h4⟩ :=
    exists_system_of_hPolyhedron hne' (hPδ ▸ hb) (hPδ ▸ hge) hp
  refine ⟨m, r, Φ, t₀, h1, ?_, fun n => ?_, fun n hn => ?_⟩
  · rw [h2, ← hPδ, polytopeDim_vadd]
  · rw [← h3 n, ← hPδ, ehrhartCount_intVec_vadd]
  · rw [← h4 n hn, ← hPδ, interiorEhrhartCount_intVec_vadd]

end EnumerativeCombinatorics
