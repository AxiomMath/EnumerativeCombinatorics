/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Character.CharLaurentTransform
public import EnumerativeCombinatorics.GLRepresentation.Character.WeightMultiset

/-!
# Homogeneous components and Theorem A2.4 (III), (V)

A rational representation `φ` of `GL(n, ℂ)` is the direct sum of its homogeneous components
`V^{(k)}`; an irreducible one is therefore homogeneous, and its character is a symmetric
homogeneous Laurent polynomial; the character of a homogeneous polynomial representation of degree
`m` lies in `Λ_n^m`; and an irreducible rational representation is a determinant power times an
irreducible polynomial one (Stanley, *Enumerative Combinatorics* Vol. 2, Appendix 2 to Chapter 7,
p. 442, Theorem A2.4 (III) and (V)).

The scalar matrix `αI` is the diagonal matrix `diag(α, …, α)`, so the torus weight space `V_a`
lies in `V^{(|a|)}`; the components `V^{(k)}` are independent, being contained in the eigenspaces
of `φ(2I)` for the distinct eigenvalues `2^k`; and scalar matrices are central, so each `V^{(k)}`
is a subrepresentation.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

section

/-- In a commutative group, `∏_{i ∈ s} α^{f(i)} = α^{∑_{i ∈ s} f(i)}`. -/
theorem prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G] (α : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, α ^ f i = α ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]

/-- The powers `2^k`, `k ∈ ℤ`, of the unit `2 ∈ ℂˣ` are pairwise distinct. -/
theorem two_zpow_injective :
    Function.Injective fun k : ℤ => (((Units.mk0 (2 : ℂ) two_ne_zero) ^ k : ℂˣ) : ℂ) := by
  intro k l hkl
  have h := congrArg norm hkl
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Complex.norm_ofNat] at h
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h

/-- A vector `v` lies in the homogeneous component `V^{(k)}` if and only if `φ(αI) v = α^k v` for
every `α ∈ ℂˣ`. -/
theorem mem_homogeneousComponentRep_iff {ρ : Representation ℂ (GL (Fin n) ℂ) V} {k : ℤ}
    {v : V} :
    v ∈ homogeneousComponentRep ρ k ↔ ∀ α : ℂˣ, ρ (scalarGL α) v = ((α ^ k : ℂˣ) : ℂ) • v := by
  simp [homogeneousComponentRep, Submodule.mem_iInf]

/-- The torus weight space `V_a` lies in the homogeneous component `V^{(a_1 + ⋯ + a_n)}`. -/
theorem torusWeightSpace_le_homogeneousComponentRep (ρ : Representation ℂ (GL (Fin n) ℂ) V)
    (a : Fin n →₀ ℤ) : torusWeightSpace ρ a ≤ homogeneousComponentRep ρ (∑ i, a i) := by
  intro v hv
  rw [mem_homogeneousComponentRep_iff]
  intro α
  have hv' := (Submodule.mem_iInf _).1 hv fun _ => α
  rw [Module.End.mem_eigenspace_iff] at hv'
  rw [scalarGL_eq_diagGL, hv', monoEval, prod_zpow_eq_zpow_sum]

/-- The homogeneous components are independent: `V^{(k)}` lies in the eigenspace of `φ(2I)` for
the eigenvalue `2^k`. -/
theorem iSupIndep_homogeneousComponentRep (ρ : Representation ℂ (GL (Fin n) ℂ) V) :
    iSupIndep (homogeneousComponentRep ρ) := by
  set two : ℂˣ := Units.mk0 2 two_ne_zero
  refine ((Module.End.eigenspaces_iSupIndep (ρ (scalarGL two))).comp
    two_zpow_injective).mono fun k => ?_
  exact iInf_le (fun α : ℂˣ => Module.End.eigenspace (ρ (scalarGL α)) ((α ^ k : ℂˣ) : ℂ)) two

/-- The homogeneous component `V^{(k)}_φ` of a representation `φ` of `GL(n, ℂ)`, as a
subrepresentation. -/
def homogeneousSubrep (ρ : Representation ℂ (GL (Fin n) ℂ) V) (k : ℤ) : Subrepresentation ρ :=
  ⟨homogeneousComponentRep ρ k, fun g v hv => by
    rw [mem_homogeneousComponentRep_iff] at hv ⊢
    intro α
    rw [← Module.End.mul_apply, ← map_mul, scalarGL_mul_comm, map_mul, Module.End.mul_apply,
      hv, map_smul]⟩

/-- A homogeneous representation of degree `m` has a homogeneous character of degree `m`. -/
theorem isHomogeneousLaurent_charLaurent [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {m : ℤ} (hm : IsHomogeneousRep ρ m) :
    IsHomogeneousLaurent (charLaurent ρ) m := by
  intro a ha
  rw [coeff_charLaurent, Nat.cast_ne_zero] at ha
  have hne : torusWeightSpace ρ a ≠ ⊥ := fun h => ha (by rw [h, finrank_bot])
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set two : ℂˣ := Units.mk0 2 two_ne_zero
  have h1 := (mem_homogeneousComponentRep_iff.1
    (torusWeightSpace_le_homogeneousComponentRep ρ a hv)) two
  have h2 : ρ (scalarGL two) v = ((two ^ m : ℂˣ) : ℂ) • v := by
    simpa using congrArg (fun f => f v) (hm two 1)
  rw [h1] at h2
  exact two_zpow_injective (smul_left_injective ℂ hv0 h2)

/-- Two representations on the same space with the same invariant subspaces are irreducible
together. -/
theorem isIrreducible_of_invariant_iff {ρ ρ' : Representation ℂ (GL (Fin n) ℂ) V}
    (h : ∀ W : Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) ↔ ∀ g, ∀ v ∈ W, ρ' g v ∈ W)
    (hirr : ρ.IsIrreducible) : ρ'.IsIrreducible := by
  have : IsSimpleOrder (Subrepresentation ρ) := hirr
  let e : Subrepresentation ρ' ≃o Subrepresentation ρ :=
    { toFun W := ⟨W.toSubmodule, fun g _ hv =>
        (h W.toSubmodule).2 (fun g _ hv => W.apply_mem_toSubmodule g hv) g _ hv⟩
      invFun W := ⟨W.toSubmodule, fun g _ hv =>
        (h W.toSubmodule).1 (fun g _ hv => W.apply_mem_toSubmodule g hv) g _ hv⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder

/-- The twisted representation `det^m ⊗ φ` sends `g` to `(det g)^m φ(g)`. -/
theorem detTwist_apply (ρ : Representation ℂ (GL (Fin n) ℂ) V) (m : ℤ) (g : GL (Fin n) ℂ) :
    detTwist ρ m g = ((Matrix.GeneralLinearGroup.det g ^ m : ℂˣ) : ℂ) • ρ g :=
  rfl

/-- Twisting back: `det^{-m} ⊗ (det^m ⊗ φ) = φ`. -/
theorem detTwist_detTwist_neg (ρ : Representation ℂ (GL (Fin n) ℂ) V) (m : ℤ) :
    detTwist (detTwist ρ m) (-m) = ρ := by
  ext g v
  simp only [detTwist_apply, smul_smul, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- A subspace invariant under `φ` is invariant under `det^m ⊗ φ`. -/
theorem detTwist_mem {ρ : Representation ℂ (GL (Fin n) ℂ) V} {W : Submodule ℂ V}
    (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) (m : ℤ) : ∀ g, ∀ v ∈ W, detTwist ρ m g v ∈ W :=
  fun g v hv => by
    rw [detTwist_apply, LinearMap.smul_apply]
    exact W.smul_mem _ (hW g v hv)

/-- The exponent vector `(a_i)_+` of `a ∈ ℤ^n`, an element of `ℕ^n`. -/
def toNatVec (a : Fin n →₀ ℤ) : Fin n →₀ ℕ := Finsupp.mapRange Int.toNat (by simp) a

/-- For `a ∈ ℤ^n` with nonnegative entries, casting `toNatVec a` back to `ℤ^n` recovers `a`. -/
theorem cast_toNatVec {a : Fin n →₀ ℤ} (ha : ∀ i, 0 ≤ a i) :
    Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (toNatVec a) = a := by
  ext i
  simp [toNatVec, Int.toNat_of_nonneg (ha i)]

/-- The monomial `c x^s` is sent by `toLaurentMv` to the Laurent monomial `c x^s`, with `s`
regarded as an element of `ℤ^n`. -/
theorem toLaurentMv_monomial (s : Fin n →₀ ℕ) (c : ℂ) :
    toLaurentMv n (monomial s c) =
      AddMonoidAlgebra.single (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) s) c := by
  simp [toLaurentMv, AddMonoidAlgebra.mapDomainAlgHom_apply, ← MvPolynomial.single_eq_monomial,
    AddMonoidAlgebra.mapDomain_single]

/-- The embedding `toLaurentMv` of polynomials into Laurent polynomials is injective. -/
theorem toLaurentMv_injective : Function.Injective (toLaurentMv n) := by
  intro f g h
  rw [toLaurentMv, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomainAlgHom_apply] at h
  exact AddMonoidAlgebra.mapDomain_injective
    (Finsupp.mapRange_injective _ (by simp) Nat.cast_injective) h

/-- Renaming the variables commutes with `toLaurentMv`. -/
theorem toLaurentMv_rename (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) ℂ) :
    toLaurentMv n (rename σ f) =
      AddMonoidAlgebra.domCongr ℂ ℂ (Finsupp.domCongr σ) (toLaurentMv n f) := by
  have : (toLaurentMv n).comp (rename σ) =
      (AddMonoidAlgebra.domCongr ℂ ℂ (Finsupp.domCongr σ)).toAlgHom.comp (toLaurentMv n) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, X, X, toLaurentMv_monomial,
      toLaurentMv_monomial]
    erw [AddMonoidAlgebra.domCongr_single]
    simp
  exact congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] LaurentMv n => φ f) this

/-- The polynomial `∑_{a ∈ M} x^a` of a multiset `M` of exponent vectors (with `a ∈ ℤ^n`
truncated to `ℕ^n`). -/
def weightPoly (M : Multiset (Fin n →₀ ℤ)) : MvPolynomial (Fin n) ℂ :=
  ∑ a ∈ M.toFinset, monomial (toNatVec a) (M.count a : ℂ)

/-- If every element of `M` has nonnegative entries, then `weightPoly M`, viewed as a Laurent
polynomial, is `∑_{a ∈ M} x^a`, each `a` counted with its multiplicity. -/
theorem toLaurentMv_weightPoly {M : Multiset (Fin n →₀ ℤ)} (hM : ∀ a ∈ M, ∀ i, 0 ≤ a i) :
    toLaurentMv n (weightPoly M) = ∑ a ∈ M.toFinset, AddMonoidAlgebra.single a (M.count a : ℂ) := by
  rw [weightPoly, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [toLaurentMv_monomial, cast_toNatVec (hM a (Multiset.mem_toFinset.1 ha))]

end


/-- A rational representation `φ` of `GL(n, ℂ)` on `W` is the internal direct sum of its
homogeneous components `W^{(k)}_φ`, `k ∈ ℤ`. -/
@[enumerative_combinatorics "lem_7A2_p442_homogeneous_decomposition"]
theorem isInternal_homogeneousComponentRep
    [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) :
    DirectSum.IsInternal (homogeneousComponentRep ρ) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_homogeneousComponentRep ρ, eq_top_iff.2 ?_⟩
  rw [← (isInternal_torusWeightSpace hρ).submodule_iSup_eq_top]
  exact iSup_le fun a =>
    (torusWeightSpace_le_homogeneousComponentRep ρ a).trans (le_iSup _ (∑ i, a i))

/-- **Theorem A2.4 (III)**, first sentence (p. 442): an irreducible rational representation `φ` of
`GL(n, ℂ)` is homogeneous, of some degree `m ∈ ℤ`, and `char φ` is a symmetric Laurent polynomial
in `x_1, …, x_n`, homogeneous of degree `m`. -/
@[enumerative_combinatorics "thm_7A2_4c1"]
theorem exists_isHomogeneousRep_of_isIrreducible
    [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) (hirr : ρ.IsIrreducible) :
    ∃ m : ℤ, IsHomogeneousRep ρ m ∧ IsSymmetricLaurent (charLaurent ρ) ∧
      IsHomogeneousLaurent (charLaurent ρ) m := by
  have : IsSimpleOrder (Subrepresentation ρ) := hirr
  obtain ⟨m, hm⟩ : ∃ m, homogeneousComponentRep ρ m ≠ ⊥ := by
    by_contra! hall
    have htop := (isInternal_homogeneousComponentRep hρ).submodule_iSup_eq_top
    rw [show homogeneousComponentRep ρ = fun _ => ⊥ from funext hall, iSup_bot] at htop
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) (Subrepresentation.ext htop)
  have htop : homogeneousComponentRep ρ m = ⊤ := by
    rcases eq_bot_or_eq_top (homogeneousSubrep ρ m) with h | h
    · exact absurd (congrArg Subrepresentation.toSubmodule h) hm
    · exact congrArg Subrepresentation.toSubmodule h
  have hhom : IsHomogeneousRep ρ m := by
    intro α g
    ext v
    rw [map_mul, Module.End.mul_apply,
      mem_homogeneousComponentRep_iff.1 (htop ▸ Submodule.mem_top) α, LinearMap.smul_apply]
  exact ⟨m, hhom, isSymmetricLaurent_charLaurent hρ, isHomogeneousLaurent_charLaurent hhom⟩

/-- **Theorem A2.4 (III)**, "Hence" (p. 442): if `ψ` is a homogeneous polynomial representation of
`GL(n, ℂ)` of degree `m ∈ ℤ`, then `char ψ ∈ Λ_n^m`: it is a symmetric polynomial `f` in
`x_1, …, x_n` (here with complex coefficients), homogeneous of degree `m`: every monomial `x^s`
occurring in `f` has `|s| = m`. For `m ≥ 0` this says `f.IsHomogeneous m`; for `m < 0` it forces
`f = 0` (a homogeneous polynomial representation of negative degree has character `0`). -/
@[enumerative_combinatorics "thm_7A2_4c2"]
theorem exists_symmetric_isHomogeneous_charLaurent_eq
    [FiniteDimensional ℂ V]
    {ψ : Representation ℂ (GL (Fin n) ℂ) V} (m : ℤ) (hψ : IsPolynomialRep ψ)
    (hm : IsHomogeneousRep ψ m) :
    ∃ f ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℂ,
      (∀ s : Fin n →₀ ℕ, MvPolynomial.coeff s f ≠ 0 → ((Finsupp.degree s : ℕ) : ℤ) = m) ∧
        charLaurent ψ = toLaurentMv n f := by
  have hρ := isRationalRep_of_isPolynomialRep hψ
  obtain ⟨M, hMw, hMc⟩ := exists_isWeightMultiset_count_eq_finrank hρ
  obtain ⟨M', -, hM'deg, hM'w⟩ := exists_isWeightMultiset_of_isHomogeneousRep hρ hm
  obtain rfl := isWeightMultiset_unique hMw hM'w
  have hnn := nonneg_of_mem_of_isWeightMultiset hψ hMw
  have hchar : charLaurent ψ = toLaurentMv n (weightPoly M) := by
    rw [toLaurentMv_weightPoly hnn]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
    rw [coeff_charLaurent, ← hMc, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [Multiset.count_eq_zero.2 (by simpa using hb), Nat.cast_zero]
  refine ⟨weightPoly M, ?_, fun s hs => ?_, hchar⟩
  · refine (MvPolynomial.mem_symmetricSubalgebra _).2 fun σ => toLaurentMv_injective ?_
    rw [toLaurentMv_rename, ← hchar, isSymmetricLaurent_charLaurent hρ σ]
  · rw [weightPoly, MvPolynomial.coeff_sum] at hs
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    rw [MvPolynomial.coeff_monomial, ne_eq, ite_eq_right_iff, not_forall] at hne
    obtain ⟨rfl, -⟩ := hne
    rw [Multiset.mem_toFinset] at ha
    rw [← hM'deg a ha, Finsupp.degree_eq_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by simp [toNatVec, Int.toNat_of_nonneg (hnn a ha i)]

/-- **Theorem A2.4 (V)** (p. 442): every irreducible rational representation `φ` of `GL(n, ℂ)` is
of the form `φ(A) = (det A)^m φ'(A)` for some `m ∈ ℤ` and some irreducible polynomial
representation `φ'` (on the same space); hence `char φ = (x_1 ⋯ x_n)^m char φ'`. The Laurent
monomial `(x_1 ⋯ x_n)^m` is `x^a` with `a = (m, …, m)`. -/
@[enumerative_combinatorics "thm_7A2_4e"]
theorem exists_det_zpow_smul_polynomialRep
    [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) (hirr : ρ.IsIrreducible) :
    ∃ (m : ℤ) (ρ' : Representation ℂ (GL (Fin n) ℂ) V),
      IsPolynomialRep ρ' ∧ ρ'.IsIrreducible ∧
        (∀ g : GL (Fin n) ℂ, ρ g = ((Matrix.GeneralLinearGroup.det g ^ m : ℂˣ) : ℂ) • ρ' g) ∧
        charLaurent ρ =
          AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm fun _ => m) (1 : ℂ) *
            charLaurent ρ' := by
  obtain ⟨N, hN⟩ := exists_isPolynomialRep_detTwist_of_isRationalRep hρ
  have hback := detTwist_detTwist_neg ρ N
  refine ⟨-N, detTwist ρ N, hN, isIrreducible_of_invariant_iff (fun W => ⟨fun hW =>
    detTwist_mem hW N, fun hW => hback ▸ detTwist_mem hW (-N)⟩) hirr, fun g => ?_, ?_⟩
  · conv_lhs => rw [← hback]
    rfl
  · rw [← charLaurent_detTwist, hback]

end

end EnumerativeCombinatorics
