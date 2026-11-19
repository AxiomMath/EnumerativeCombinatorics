/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Classification.CharacterEquivalence
public import EnumerativeCombinatorics.GLRepresentation.TensorProductCharacter
public import EnumerativeCombinatorics.SymmetricFunction.SchurPositive
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.SchurPolyBasis
public import EnumerativeCombinatorics.SymmetricFunction.Schur.LittlewoodRichardsonCoeff

/-!
# Multiplicities of irreducible polynomial representations of `GL(n, ℂ)`

The multiplicity formulas of Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics*
Vol. 2 (Cambridge, 1999), pp. 442-446:

* `multiplicity_eq_schurScalarProduct`: if `φ` is a polynomial representation of `GL(n, ℂ)` and
  `ℓ(λ) ≤ n`, the multiplicity `dim Hom_GL(φ^λ, φ)` of `φ^λ` in `φ` is `⟨char φ, s_λ⟩_n`;
* `multiplicity_tprod_eq_lrCoeff`: the multiplicity of `φ^λ` in `φ^μ ⊗ φ^ν` is the
  Littlewood-Richardson coefficient `c^λ_{μν}`.

Both rest on the decomposition of a polynomial representation `φ` into irreducible ones: there is
a multiset `S` of shapes of length at most `n` with `char φ = ∑_{μ ∈ S} s_μ(x_1, …, x_n)` and
`dim Hom_GL(φ^λ, φ)` the multiplicity of `λ` in `S`. It is proved by induction on `dim φ`,
splitting off an invariant complement, and uses that the character and the multiplicity are
additive in direct sums and invariant under equivalence.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module
open scoped TensorProduct

noncomputable section

universe u

variable {n : ℕ}

section

section

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-! ## Polynomial representations -/

/-- The tensor product of two finite-dimensional polynomial representations is polynomial. -/
theorem isPolynomialRep_tprod [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {σ : Representation ℂ (GL (Fin n) ℂ) V} {τ : Representation ℂ (GL (Fin n) ℂ) W}
    (hσ : IsPolynomialRep σ) (hτ : IsPolynomialRep τ) : IsPolynomialRep (σ.tprod τ) := by
  intro v f
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0, fun g => by simp⟩
  | tmul x y =>
    let b := Module.finBasis ℂ V
    let c := Module.finBasis ℂ W
    choose p hp using fun i => hσ x (b.coord i)
    choose q hq using fun j => hτ y (c.coord j)
    refine ⟨∑ i, ∑ j, C (f (b i ⊗ₜ[ℂ] c j)) * p i * q j, fun g => ?_⟩
    rw [Representation.tprod_apply, TensorProduct.map_tmul, ← b.sum_repr (σ g x),
      ← c.sum_repr (τ g y)]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
      map_sum, map_smul, smul_eq_mul, eval_mul, eval_C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hp i g, ← hq j g, Basis.coord_apply, Basis.coord_apply]
    ring
  | add v w hv hw =>
    obtain ⟨p, hp⟩ := hv
    obtain ⟨q, hq⟩ := hw
    exact ⟨p + q, fun g => by rw [map_add, map_add, hp g, hq g, map_add]⟩

/-! ## Weight spaces and characters -/

/-- The dimension of a product of submodules is the sum of their dimensions. -/
theorem finrank_submoduleProd [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (p : Submodule ℂ V) (q : Submodule ℂ W) :
    finrank ℂ (p.prod q) = finrank ℂ p + finrank ℂ q := by
  let e : p.prod q ≃ₗ[ℂ] p × q :=
    { toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun y := ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [e.finrank_eq, Module.finrank_prod]

/-- The torus weight spaces of a direct sum are the products of those of the summands. -/
theorem torusWeightSpace_prod (σ : Representation ℂ (GL (Fin n) ℂ) V)
    (τ : Representation ℂ (GL (Fin n) ℂ) W) (a : Fin n →₀ ℤ) :
    torusWeightSpace (σ.prod τ) a = (torusWeightSpace σ a).prod (torusWeightSpace τ a) := by
  ext ⟨x, y⟩
  simp only [torusWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    Representation.prod_apply_apply, Submodule.mem_prod, Prod.smul_mk, Prod.mk.injEq, forall_and]

/-- An intertwining map sends torus weight spaces into torus weight spaces. -/
theorem map_torusWeightSpace_le {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {σ : Representation ℂ (GL (Fin n) ℂ) W} (e : ρ.IntertwiningMap σ) (a : Fin n →₀ ℤ) :
    (torusWeightSpace ρ a).map e.toLinearMap ≤ torusWeightSpace σ a := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, torusWeightSpace, Submodule.mem_iInf] at hx
  rw [torusWeightSpace, Submodule.mem_iInf]
  intro θ
  have h := LinearMap.congr_fun (e.isIntertwining' (diagGL θ)) x
  simp only [LinearMap.comp_apply] at h
  rw [Module.End.mem_eigenspace_iff, ← h, Module.End.mem_eigenspace_iff.1 (hx θ), map_smul]

/-- Equivalent representations have torus weight spaces of the same dimensions. -/
theorem finrank_torusWeightSpace_eq [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {σ : Representation ℂ (GL (Fin n) ℂ) W}
    (e : ρ.Equiv σ) (a : Fin n →₀ ℤ) :
    finrank ℂ (torusWeightSpace ρ a) = finrank ℂ (torusWeightSpace σ a) := by
  refine le_antisymm ?_ ?_
  · rw [← LinearEquiv.finrank_map_eq e.toLinearEquiv]
    exact Submodule.finrank_mono (map_torusWeightSpace_le e.toIntertwiningMap a)
  · rw [← LinearEquiv.finrank_map_eq e.symm.toLinearEquiv]
    exact Submodule.finrank_mono (map_torusWeightSpace_le e.symm.toIntertwiningMap a)

/-- The character only depends on the dimensions of the torus weight spaces. -/
theorem charLaurent_congr {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {σ : Representation ℂ (GL (Fin n) ℂ) W}
    (h : ∀ a, finrank ℂ (torusWeightSpace ρ a) = finrank ℂ (torusWeightSpace σ a)) :
    charLaurent ρ = charLaurent σ := by
  have hfun : (fun a => (finrank ℂ (torusWeightSpace ρ a) : ℂ)) =
      fun a => (finrank ℂ (torusWeightSpace σ a) : ℂ) := funext fun a => by rw [h a]
  unfold charLaurent
  rw [hfun]

/-- The coefficient of `x^a` in the character is `dim V_a`, when only finitely many weight
spaces are nonzero. -/
theorem coeff_charLaurent_of_finite {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (h : (Function.support fun a => (finrank ℂ (torusWeightSpace ρ a) : ℂ)).Finite)
    (a : Fin n →₀ ℤ) :
    (charLaurent ρ).coeff a = finrank ℂ (torusWeightSpace ρ a) := by
  rw [charLaurent, dif_pos h, AddMonoidAlgebra.coeff_ofCoeff]
  rfl

/-- The weight spaces of a direct sum: its support is the union of the supports. -/
theorem support_finrank_torusWeightSpace_prod [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (GL (Fin n) ℂ) V) (τ : Representation ℂ (GL (Fin n) ℂ) W) :
    (Function.support fun a => (finrank ℂ (torusWeightSpace (σ.prod τ) a) : ℂ)) =
      (Function.support fun a => (finrank ℂ (torusWeightSpace σ a) : ℂ)) ∪
        Function.support fun a => (finrank ℂ (torusWeightSpace τ a) : ℂ) := by
  ext a
  simp only [Function.mem_support, Set.mem_union, ne_eq, Nat.cast_eq_zero]
  rw [torusWeightSpace_prod, finrank_submoduleProd]
  omega

/-- The character of a direct sum is the sum of the characters (when each summand has only
finitely many nonzero weight spaces). -/
theorem charLaurent_prod [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {σ : Representation ℂ (GL (Fin n) ℂ) V} {τ : Representation ℂ (GL (Fin n) ℂ) W}
    (hσ : (Function.support fun a => (finrank ℂ (torusWeightSpace σ a) : ℂ)).Finite)
    (hτ : (Function.support fun a => (finrank ℂ (torusWeightSpace τ a) : ℂ)).Finite) :
    charLaurent (σ.prod τ) = charLaurent σ + charLaurent τ := by
  have h : (Function.support fun a => (finrank ℂ (torusWeightSpace (σ.prod τ) a) : ℂ)).Finite :=
    support_finrank_torusWeightSpace_prod σ τ ▸ hσ.union hτ
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_charLaurent_of_finite h,
    coeff_charLaurent_of_finite hσ, coeff_charLaurent_of_finite hτ, torusWeightSpace_prod,
    finrank_submoduleProd, Nat.cast_add]

/-! ## Multiplicities -/

/-- The multiplicity of `σ` in `ρ` only depends on `ρ` up to equivalence. -/
theorem multiplicity_eq_of_equiv {G : Type*} [Monoid G] (X : Representation ℂ G U)
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    multiplicity X ρ = multiplicity X σ := by
  let E : X.IntertwiningMap ρ ≃ₗ[ℂ] X.IntertwiningMap σ :=
    { toFun f := e.toIntertwiningMap.comp f
      invFun f := e.symm.toIntertwiningMap.comp f
      map_add' f g := Representation.IntertwiningMap.add_comp _ _ _ _ _ _
      map_smul' c f := Representation.IntertwiningMap.comp_smul _ _ _ _ _ _
      left_inv f := by
        ext v
        simp
      right_inv f := by
        ext v
        simp }
  exact E.finrank_eq

/-- The multiplicity in a direct sum is the sum of the multiplicities. -/
theorem multiplicity_prod {G : Type*} [Monoid G] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (X : Representation ℂ G U) (σ : Representation ℂ G V)
    (τ : Representation ℂ G W) :
    multiplicity X (σ.prod τ) = multiplicity X σ + multiplicity X τ := by
  let E : X.IntertwiningMap (σ.prod τ) ≃ₗ[ℂ] X.IntertwiningMap σ × X.IntertwiningMap τ :=
    { toFun f := ((Representation.IntertwiningMap.fst ℂ σ τ).comp f,
        (Representation.IntertwiningMap.snd ℂ σ τ).comp f)
      invFun p := p.1.prod p.2
      map_add' f g := by
        simp only [Representation.IntertwiningMap.add_comp, Prod.mk_add_mk]
      map_smul' c f := by
        simp only [Representation.IntertwiningMap.comp_smul, RingHom.id_apply, Prod.smul_mk]
      left_inv f := by
        ext v <;> rfl
      right_inv p := by
        ext v <;> rfl }
  rw [multiplicity, multiplicity, multiplicity, E.finrank_eq, Module.finrank_prod]

/-- Nothing has a nonzero multiplicity in a representation on the zero space. -/
theorem multiplicity_eq_zero_of_subsingleton {G : Type*} [Monoid G] [Subsingleton V]
    (X : Representation ℂ G U) (ρ : Representation ℂ G V) : multiplicity X ρ = 0 := by
  have : Subsingleton (X.IntertwiningMap ρ) :=
    ⟨fun f g => Representation.IntertwiningMap.toLinearMap_injective _ _ (Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

/-- A representation is equivalent to the direct sum of two complementary subrepresentations. -/
def equivProdOfIsCompl {G : Type*} [Monoid G] {ρ : Representation ℂ G V}
    {S T : Subrepresentation ρ} (h : IsCompl S.toSubmodule T.toSubmodule) :
    (S.toRepresentation.prod T.toRepresentation).Equiv ρ :=
  Representation.Equiv.mk'
    ⟨(Submodule.prodEquivOfIsCompl _ _ h).toLinearMap, fun g => LinearMap.ext fun x => by
      simp [Representation.prod_apply_apply, Subrepresentation.toRepresentation]⟩
    (Submodule.prodEquivOfIsCompl _ _ h).symm
    (fun x => (Submodule.prodEquivOfIsCompl _ _ h).symm_apply_apply x)
    (fun x => (Submodule.prodEquivOfIsCompl _ _ h).apply_symm_apply x)

/-! ## Schur polynomials -/

/-- The Schur polynomial over `ℂ` is the image of the Schur polynomial over `ℚ`. -/
theorem map_schurPoly (lam : YoungDiagram) :
    MvPolynomial.map (algebraMap ℚ ℂ) (schurPoly ℚ n lam) = schurPoly ℂ n lam := by
  ext β
  rw [MvPolynomial.coeff_map, schurPoly, schurPoly, MvPowerSeries.coeff_truncTotal_eq_ite,
    MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs
  · rw [restrictVars, restrictVars, MvPowerSeries.coeff_killCompl,
      MvPowerSeries.coeff_killCompl]
    change algebraMap ℚ ℂ ((kostka lam _ : ℕ) : ℚ) = ((kostka lam _ : ℕ) : ℂ)
    simp
  · simp

/-- `s_λ(x_1, …, x_n) ≠ 0` when `ℓ(λ) ≤ n`. -/
theorem schurPoly_ne_zero {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n) :
    schurPoly ℂ n lam ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis_schurPoly ℂ n
  intro h
  exact b.ne_zero ⟨lam, hlam⟩ (Subtype.ext ((hb _).trans h))

/-- `s_λ(x_1, …, x_n) = 0` when `ℓ(λ) > n`. -/
theorem schurPoly_eq_zero {lam : YoungDiagram} (hlam : n < lam.colLen 0) :
    schurPoly ℚ n lam = 0 := by
  apply MvPolynomial.coe_injective
  rw [coe_schurPoly, restrictVars_schurFun_eq_zero ℚ hlam, MvPolynomial.coe_zero]

/-- The product `s_μ(x_1, …, x_n) s_ν(x_1, …, x_n)` expanded in Schur polynomials with the
Littlewood-Richardson coefficients: the restriction of (7.64) to `n` variables. -/
theorem schurPoly_mul_schurPoly (mu nu : YoungDiagram) :
    schurPoly ℚ n mu * schurPoly ℚ n nu =
      ∑ kap : (mu.cells.card + nu.cells.card).Partition,
        lrCoeff (youngDiagramOf kap) mu nu • schurPoly ℚ n (youngDiagramOf kap) := by
  apply MvPolynomial.coe_injective
  rw [MvPolynomial.coe_mul, coe_schurPoly, coe_schurPoly, ← map_mul,
    schurFun_mul_schurFun_eq_sum_lrCoeff_smul, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun kap _ => ?_
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_smul, coe_schurPoly]

open Classical in
/-- For a scalar product `⟨ , ⟩_n` and `ℓ(λ) ≤ n`, `⟨s_κ(x_1, …, x_n), s_λ(x_1, …, x_n)⟩_n` is
`1` if `κ = λ` and `0` otherwise, for every shape `κ`. -/
theorem apply_schurPoly_schurPoly {B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ)}
    (hB : IsSchurScalarProduct n B) {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    (kap : YoungDiagram) :
    B (schurPoly ℚ n kap) (schurPoly ℚ n lam) = if kap = lam then 1 else 0 := by
  by_cases hk : kap.colLen 0 ≤ n
  · rw [hB _ _ hk hlam]
  · rw [schurPoly_eq_zero (not_le.mp hk), map_zero, LinearMap.zero_apply,
      if_neg fun h : kap = lam => hk (h ▸ hlam)]

open Classical in
/-- `⟨∑_{μ ∈ S} s_μ, s_λ⟩_n` is the multiplicity of `λ` in the multiset `S` of shapes. -/
theorem apply_sum_schurPoly {B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ)}
    (hB : IsSchurScalarProduct n B) {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    (s : Multiset YoungDiagram) :
    B (s.map (schurPoly ℚ n)).sum (schurPoly ℚ n lam) = s.count lam := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons μ s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply,
      apply_schurPoly_schurPoly hB hlam, ih, Multiset.count_cons]
    obtain rfl | h := eq_or_ne μ lam
    · simp [add_comm]
    · simp [h, h.symm]

/-! ## Decomposition of a polynomial representation -/

/-- Complementary subrepresentations have complementary underlying submodules. -/
theorem isCompl_toSubmodule {G : Type*} [Monoid G] {ρ : Representation ℂ G V}
    {S T : Subrepresentation ρ} (h : IsCompl S T) : IsCompl S.toSubmodule T.toSubmodule :=
  ⟨by rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, disjoint_iff.1 h.disjoint]; rfl,
    by rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, codisjoint_iff.1 h.codisjoint]; rfl⟩

/-- A reducible representation on a nonzero space has a proper nonzero subrepresentation. -/
theorem exists_ne_bot_ne_top_of_not_isIrreducible {G : Type*} [Monoid G]
    {ρ : Representation ℂ G V} (h0 : finrank ℂ V ≠ 0) (hirr : ¬ ρ.IsIrreducible) :
    ∃ S : Subrepresentation ρ, S ≠ ⊥ ∧ S ≠ ⊤ := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  refine hirr (show IsSimpleOrder (Subrepresentation ρ) from
    { toNontrivial := ⟨⊥, ⊤, fun h => h0 ?_⟩
      eq_bot_or_eq_top := fun S => (Classical.em (S = ⊥)).imp_right (hcon S) })
  have h' : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h
  rw [← finrank_top ℂ V, ← h', finrank_bot]

open Classical in
/-- A representation on the zero space decomposes as the empty multiset of shapes. -/
theorem exists_multiset_decomposition_of_subsingleton [Subsingleton V]
    (X : Representation ℂ (GL (Fin n) ℂ) W) (lam : YoungDiagram)
    (ρ : Representation ℂ (GL (Fin n) ℂ) V) :
    ∃ s : Multiset YoungDiagram, (∀ μ ∈ s, μ.colLen 0 ≤ n) ∧
      (Function.support fun a => (finrank ℂ (torusWeightSpace ρ a) : ℂ)).Finite ∧
      charLaurent ρ = (s.map fun μ => toLaurentMv n (schurPoly ℂ n μ)).sum ∧
      multiplicity X ρ = s.count lam := by
  have hz : ∀ a, finrank ℂ (torusWeightSpace ρ a) = 0 := fun a =>
    Module.finrank_zero_of_subsingleton
  have hfin : (Function.support fun a => (finrank ℂ (torusWeightSpace ρ a) : ℂ)).Finite := by
    simp [hz]
  refine ⟨0, by simp, hfin, AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_), ?_⟩
  · rw [coeff_charLaurent_of_finite hfin, hz a]
    simp
  · rw [multiplicity_eq_zero_of_subsingleton]
    simp

open Classical in
/-- An irreducible polynomial representation decomposes as a single shape `μ`, its character
being `s_μ(x_1, …, x_n)`. -/
theorem exists_multiset_decomposition_of_isIrreducible {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    {X : Representation ℂ (GL (Fin n) ℂ) W} (hX : IsPolynomialRep X) (hXirr : X.IsIrreducible)
    (hXchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam))
    {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsPolynomialRep ρ) (hirr : ρ.IsIrreducible) :
    ∃ s : Multiset YoungDiagram, (∀ μ ∈ s, μ.colLen 0 ≤ n) ∧
      (Function.support fun a => (finrank ℂ (torusWeightSpace ρ a) : ℂ)).Finite ∧
      charLaurent ρ = (s.map fun μ => toLaurentMv n (schurPoly ℂ n μ)).sum ∧
      multiplicity X ρ = s.count lam := by
  have := hirr
  have := hXirr
  obtain ⟨μ, hμ, hχ⟩ := irreducible_polynomialRep_classification.2.1 V ρ hρ hirr
  have hfin : (Function.support fun a => (finrank ℂ (torusWeightSpace ρ a) : ℂ)).Finite := by
    by_contra hinf
    have h : charLaurent ρ = 0 := by rw [charLaurent, dif_neg hinf]
    exact schurPoly_ne_zero hμ (toLaurentMv_injective (by rw [← hχ, h, map_zero]))
  refine ⟨{μ}, by simpa using hμ, hfin, by simpa using hχ, ?_⟩
  rw [Multiset.count_singleton]
  split_ifs with h
  · subst h
    obtain ⟨e⟩ := (nonempty_equiv_iff_charLaurent_eq
      (isRationalRep_of_isPolynomialRep hX)
      (isRationalRep_of_isPolynomialRep hρ)).2 (hXchar.trans hχ.symm)
    rw [multiplicity_eq_of_equiv X e.symm]
    exact Representation.IsIrreducible.finrank_intertwiningMap_self X
  · have : IsEmpty (X.Equiv ρ) := ⟨fun e => h
      (irreducible_polynomialRep_classification.{u}.2.2 lam μ hlam hμ
        (toLaurentMv_injective (hXchar.symm.trans
          ((charLaurent_congr (finrank_torusWeightSpace_eq e)).trans hχ))))⟩
    rw [multiplicity]
    exact Module.finrank_zero_of_subsingleton

open Classical in
/-- A finite-dimensional polynomial representation `φ` of `GL(n, ℂ)` decomposes into irreducible
ones: there is a multiset `S` of shapes of length at most `n` such that only finitely many weight
spaces of `φ` are nonzero, `char φ = ∑_{μ ∈ S} s_μ(x_1, …, x_n)`, and the multiplicity in `φ` of
an irreducible polynomial representation `X` with character `s_λ(x_1, …, x_n)` is the
multiplicity of `λ` in `S`. Stated for every `φ` of dimension `d`, by induction on `d`. -/
theorem exists_multiset_decomposition {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    {X : Representation ℂ (GL (Fin n) ℂ) W} (hX : IsPolynomialRep X) (hXirr : X.IsIrreducible)
    (hXchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam)) (d : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (GL (Fin n) ℂ) V), finrank ℂ V = d → IsPolynomialRep ρ →
      ∃ s : Multiset YoungDiagram, (∀ μ ∈ s, μ.colLen 0 ≤ n) ∧
        (Function.support fun a => (finrank ℂ (torusWeightSpace ρ a) : ℂ)).Finite ∧
        charLaurent ρ = (s.map fun μ => toLaurentMv n (schurPoly ℂ n μ)).sum ∧
        multiplicity X ρ = s.count lam := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ ρ hd hρ
  by_cases h0 : finrank ℂ V = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp h0
    exact exists_multiset_decomposition_of_subsingleton X lam ρ
  by_cases hirr : ρ.IsIrreducible
  · exact exists_multiset_decomposition_of_isIrreducible hlam hX hXirr hXchar hρ hirr
  obtain ⟨S, hS0, hST⟩ := exists_ne_bot_ne_top_of_not_isIrreducible h0 hirr
  obtain ⟨T, hT⟩ := (isCompletelyReducible_and_exists_isInternal_of_isRationalRep
    (isRationalRep_of_isPolynomialRep hρ)).1 S
  have hc := isCompl_toSubmodule hT
  have hSpos : finrank ℂ S.toSubmodule ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero]
    exact fun h => hS0 (Subrepresentation.toSubmodule_injective h)
  have hTpos : finrank ℂ T.toSubmodule ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero]
    exact fun h => hST (codisjoint_bot.1
      ((Subrepresentation.toSubmodule_injective (h.trans rfl) : T = ⊥) ▸ hT.codisjoint))
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  obtain ⟨s₁, hs₁, hf₁, hχ₁, hm₁⟩ := ih _ (by omega) S.toRepresentation rfl
    (isPolynomialRep_toRepresentation hρ S)
  obtain ⟨s₂, hs₂, hf₂, hχ₂, hm₂⟩ := ih _ (by omega) T.toRepresentation rfl
    (isPolynomialRep_toRepresentation hρ T)
  have hw := finrank_torusWeightSpace_eq (equivProdOfIsCompl hc)
  refine ⟨s₁ + s₂, fun μ hμ => (Multiset.mem_add.1 hμ).elim (hs₁ μ) (hs₂ μ), ?_, ?_, ?_⟩
  · have hfun : (fun a => (finrank ℂ (torusWeightSpace ρ a) : ℂ)) = fun a =>
        (finrank ℂ (torusWeightSpace (S.toRepresentation.prod T.toRepresentation) a) : ℂ) :=
      funext fun a => by rw [hw a]
    rw [hfun, support_finrank_torusWeightSpace_prod]
    exact hf₁.union hf₂
  · rw [← charLaurent_congr hw, charLaurent_prod hf₁ hf₂, hχ₁, hχ₂, Multiset.map_add,
      Multiset.sum_add]
  · rw [← multiplicity_eq_of_equiv X (equivProdOfIsCompl hc), multiplicity_prod, hm₁, hm₂,
      Multiset.count_add]

end

/-- The multiplicity formula following Theorem A2.4 (pp. 442-443): if `φ` is a polynomial
representation of `GL(n, ℂ)` and `ℓ(λ) ≤ n`, the multiplicity of `φ^λ` in `φ` is
`⟨φ, φ^λ⟩ = ⟨char φ, s_λ⟩`. Here `φ^λ` is any irreducible polynomial representation `X` with
character `s_λ(x_1, …, x_n)`, its multiplicity in `φ` is `dim Hom_GL(X, φ)` (the book's
`⟨φ, φ^λ⟩` is not defined in the text), `char φ` is the polynomial `f` in `x_1, …, x_n` (with
rational coefficients; it has natural ones), and `⟨ , ⟩` is the scalar product `⟨ , ⟩_n` of
Section 7.15 making the `s_λ(x_1, …, x_n)` orthonormal. -/
@[enumerative_combinatorics "lem_7A2_p443_multiplicity"]
theorem multiplicity_eq_schurScalarProduct
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsPolynomialRep ρ)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    {X : Representation ℂ (GL (Fin n) ℂ) W} (hX : IsPolynomialRep X) (hXirr : X.IsIrreducible)
    (hXchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam))
    {B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ)} (hB : IsSchurScalarProduct n B)
    {f : MvPolynomial (Fin n) ℚ}
    (hf : charLaurent ρ = toLaurentMv n (MvPolynomial.map (algebraMap ℚ ℂ) f)) :
    (multiplicity X ρ : ℚ) = B f (schurPoly ℚ n lam) := by
  classical
  obtain ⟨s, -, -, hχ, hm⟩ :=
    exists_multiset_decomposition hlam hX hXirr hXchar _ ρ rfl hρ
  have hfs : f = (s.map (schurPoly ℚ n)).sum := by
    apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    apply toLaurentMv_injective
    rw [← hf, hχ, map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun μ _ => by
      simp only [Function.comp_apply, map_schurPoly]
  rw [hm, hfs, apply_sum_schurPoly hB hlam]

-- The hypotheses `hmu`, `hnu`, `hYi`, `hZi` (the book's setting) are not needed by the proof;
-- the statement keeps them.
set_option linter.unusedVariables false in
/-- If `λ, μ, ν` are partitions of length at most `n = dim V`, then the multiplicity of `φ^λ`
in `φ^μ ⊗ φ^ν` is the Littlewood-Richardson coefficient `⟨s_λ, s_μ s_ν⟩ = c^λ_{μν}` (p. 446).
Here `φ^λ, φ^μ, φ^ν` are any irreducible polynomial representations `X, Y, Z` of `GL(n, ℂ)`
with characters `s_λ(x_1, …, x_n)`, `s_μ(x_1, …, x_n)`, `s_ν(x_1, …, x_n)`, and the multiplicity
of `X` in `Y ⊗ Z` is `dim Hom_{GL(n, ℂ)}(X, Y ⊗ Z)`. -/
@[enumerative_combinatorics "lem_7A2_p446_lr_multiplicity"]
theorem multiplicity_tprod_eq_lrCoeff {lam mu nu : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n)
    {U V W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {X : Representation ℂ (GL (Fin n) ℂ) U} {Y : Representation ℂ (GL (Fin n) ℂ) V}
    {Z : Representation ℂ (GL (Fin n) ℂ) W}
    (hXp : IsPolynomialRep X) (hXi : X.IsIrreducible)
    (hX : charLaurent X = toLaurentMv n (schurPoly ℂ n lam))
    (hYp : IsPolynomialRep Y) (hYi : Y.IsIrreducible)
    (hY : charLaurent Y = toLaurentMv n (schurPoly ℂ n mu))
    (hZp : IsPolynomialRep Z) (hZi : Z.IsIrreducible)
    (hZ : charLaurent Z = toLaurentMv n (schurPoly ℂ n nu)) :
    (multiplicity X (Y.tprod Z) : ℚ) = lrCoeff lam mu nu := by
  classical
  obtain ⟨B, hB⟩ := exists_isSchurScalarProduct n
  have hχ : charLaurent (Y.tprod Z) = toLaurentMv n
      (MvPolynomial.map (algebraMap ℚ ℂ) (schurPoly ℚ n mu * schurPoly ℚ n nu)) := by
    rw [charLaurent_tprod (isRationalRep_of_isPolynomialRep hYp)
      (isRationalRep_of_isPolynomialRep hZp), hY, hZ, map_mul, map_mul,
      map_schurPoly, map_schurPoly]
  rw [multiplicity_eq_schurScalarProduct (isPolynomialRep_tprod hYp hZp) hlam hXp
    hXi hX hB hχ, schurPoly_mul_schurPoly, map_sum,
    LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, apply_schurPoly_schurPoly hB hlam,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hex : ∃ p : (mu.cells.card + nu.cells.card).Partition, youngDiagramOf p = lam
  · obtain ⟨p, rfl⟩ := hex
    rw [Finset.sum_eq_single p (fun b _ hb => if_neg fun h => hb
      (youngDiagramOf_injective _ h)) (fun h => absurd (Finset.mem_univ p) h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun p _ => if_neg fun h => hex ⟨p, h⟩,
      lrCoeff_eq_zero_of_card_ne fun h => hex (exists_youngDiagramOf_eq lam h)]

end

end

end EnumerativeCombinatorics
