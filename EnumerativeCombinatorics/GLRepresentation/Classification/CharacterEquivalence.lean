/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Classification.SchurWeylDecomposition
public import EnumerativeCombinatorics.GLRepresentation.Character.CharLaurentTransform
public import EnumerativeCombinatorics.GLRepresentation.RationalRepBasis
public import EnumerativeCombinatorics.GLRepresentation.Character.WeightMultiset
public import EnumerativeCombinatorics.GLRepresentation.DetDenominator
public import EnumerativeCombinatorics.GLRepresentation.RationalCompleteReducibility
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.SchurPolyBasis
public import EnumerativeCombinatorics.SymmetricFunction.DualCauchyIdentity

/-!
# Theorem A2.4 (II) and (IV): characters classify rational representations of `GL(n, ℂ)`

Theorem A2.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 442:

* (IV) the irreducible polynomial representations of `GL(n, ℂ)` are indexed by the partitions `λ`
  with `ℓ(λ) ≤ n`, with characters the Schur polynomials `s_λ(x_1, …, x_n)`;
* (II) two rational representations of `GL(n, ℂ)` are equivalent if and only if they have the
  same character.

For (II), both representations are first twisted by a power of the determinant to make them
polynomial. A polynomial representation is a direct sum of irreducible ones, each equivalent to
a fixed representative `φ^λ`; its character is then the sum of the corresponding Schur
polynomials, and the linear independence of the Schur polynomials recovers the multiset of the
`λ` from the character.

Along the way: equivalences transport polynomiality and irreducibility, a representation is
equivalent to the direct sum of the pieces of an internal direct sum decomposition, and the direct
sum of a family of representations does not depend on the order of the summands.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

universe u v w

section

/-! ## Equivalences, subrepresentations and direct sums -/

section General

variable {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An equivalence of representations intertwines the actions. -/
theorem representationEquiv_apply_apply {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (g : G) (v : V) : e.toLinearEquiv (ρ g v) = σ g (e.toLinearEquiv v) :=
  LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v

/-- The inverse of an equivalence of representations intertwines the actions. -/
theorem representationEquiv_symm_apply_apply {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (g : G) (w : W) :
    e.toLinearEquiv.symm (σ g w) = ρ g (e.toLinearEquiv.symm w) := by
  apply e.toLinearEquiv.injective
  rw [representationEquiv_apply_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- An equivalence of representations identifies their lattices of subrepresentations. -/
def subrepresentationOrderIso {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) : Subrepresentation ρ ≃o Subrepresentation σ where
  toFun U := ⟨U.toSubmodule.map e.toLinearEquiv.toLinearMap, by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨ρ g v, U.apply_mem_toSubmodule g hv, representationEquiv_apply_apply e g v⟩⟩
  invFun U := ⟨U.toSubmodule.map e.toLinearEquiv.symm.toLinearMap, by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨σ g v, U.apply_mem_toSubmodule g hv, representationEquiv_symm_apply_apply e g v⟩⟩
  left_inv U := Subrepresentation.ext ((Submodule.map_symm_eq_iff e.toLinearEquiv).mpr rfl)
  right_inv U := Subrepresentation.ext ((Submodule.map_symm_eq_iff e.toLinearEquiv).mp rfl)
  map_rel_iff' := Submodule.map_le_map_iff_of_injective e.toLinearEquiv.injective _ _

/-- Irreducibility is invariant under equivalence. -/
theorem isIrreducible_of_equiv {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (h : ρ.IsIrreducible) : σ.IsIrreducible :=
  haveI : IsSimpleOrder (Subrepresentation ρ) := h
  (subrepresentationOrderIso e).symm.isSimpleOrder

/-- A representation transported to a universe-lifted copy of its space. -/
def uliftRep (ρ : Representation ℂ G V) : Representation ℂ G (ULift.{w} V) where
  toFun g := (ULift.moduleEquiv (R := ℂ) (M := V)).symm.toLinearMap ∘ₗ ρ g ∘ₗ
    (ULift.moduleEquiv (R := ℂ) (M := V)).toLinearMap
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp

/-- A representation is equivalent to its universe-lifted copy. -/
def uliftEquiv (ρ : Representation ℂ G V) : ρ.Equiv (uliftRep.{w} ρ) :=
  Representation.Equiv.mk (ULift.moduleEquiv (R := ℂ) (M := V)).symm fun _ => by
    ext v
    rfl

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A representation is equivalent to the direct sum of the summands of an internal direct sum
decomposition of its space into subrepresentations. -/
def directSumEquivOfIsInternal {ρ : Representation ℂ G V} (U : ι → Subrepresentation ρ)
    (h : DirectSum.IsInternal fun i => (U i).toSubmodule) :
    (Representation.directSum fun i => (U i).toRepresentation).Equiv ρ :=
  Representation.Equiv.mk
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (U i).toSubmodule) h) fun g => by
      refine DirectSum.linearMap_ext ℂ fun i => ?_
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.directSum_apply]
      rw [DirectSum.lmap_lof]
      simp only [DirectSum.lof_eq_of]
      change DirectSum.coeLinearMap _ _ = ρ g (DirectSum.coeLinearMap _ _)
      rw [DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
      rfl

/-- Direct sums of componentwise equivalent families of representations are equivalent. -/
def directSumCongr {V' W' : ι → Type*} [∀ i, AddCommGroup (V' i)] [∀ i, Module ℂ (V' i)]
    [∀ i, AddCommGroup (W' i)] [∀ i, Module ℂ (W' i)] {ρ : ∀ i, Representation ℂ G (V' i)}
    {σ : ∀ i, Representation ℂ G (W' i)} (e : ∀ i, (ρ i).Equiv (σ i)) :
    (Representation.directSum ρ).Equiv (Representation.directSum σ) :=
  Representation.Equiv.mk (DFinsupp.mapRange.linearEquiv fun i => (e i).toLinearEquiv) fun g => by
    refine LinearMap.ext fun x => ?_
    ext j
    exact representationEquiv_apply_apply (e j) g (x j)

/-- The direct sum of a family of representations does not depend on the order of the
summands. -/
def directSumReindex {W' : κ → Type*} [∀ j, AddCommGroup (W' j)] [∀ j, Module ℂ (W' j)]
    (σ : ∀ j, Representation ℂ G (W' j)) (e : ι ≃ κ) :
    (Representation.directSum fun i => σ (e i)).Equiv (Representation.directSum σ) :=
  (Representation.Equiv.mk (DirectSum.lequivCongrLeft ℂ (M := W') e.symm) fun g => by
    refine LinearMap.ext fun x => ?_
    ext j
    simp [Representation.directSum_apply, DirectSum.lmap]
    rfl).symm

end General

/-! ## Polynomial representations of `GL(n, ℂ)` -/

section Polynomial

variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Polynomiality is invariant under equivalence. -/
theorem isPolynomialRep_of_equiv {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {σ : Representation ℂ (GL (Fin n) ℂ) W} (e : ρ.Equiv σ) (h : IsPolynomialRep ρ) :
    IsPolynomialRep σ := by
  intro w f
  obtain ⟨p, hp⟩ := h (e.toLinearEquiv.symm w) (f ∘ₗ e.toLinearEquiv.toLinearMap)
  refine ⟨p, fun g => ?_⟩
  rw [← hp, LinearMap.comp_apply, LinearEquiv.coe_coe, representationEquiv_apply_apply,
    LinearEquiv.apply_symm_apply]

/-- Distinct partitions of length at most `n` have distinct Schur polynomials
`s_λ(x_1, …, x_n)`. -/
theorem eq_of_schurPoly_eq {lam mu : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    (hmu : mu.colLen 0 ≤ n) (h : schurPoly ℂ n lam = schurPoly ℂ n mu) : lam = mu := by
  obtain ⟨b, hb⟩ := EnumerativeCombinatorics.exists_basis_schurPoly ℂ n
  have : b ⟨lam, hlam⟩ = b ⟨mu, hmu⟩ := Subtype.ext (by rw [hb, hb, h])
  exact congrArg Subtype.val (b.injective this)

/-- The eigenvalues of the identity matrix are `1, …, 1`. -/
theorem areEigenvalues_coe_one :
    AreEigenvalues ((1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) fun _ => 1 := by
  unfold AreEigenvalues
  rw [Units.val_one, Matrix.charpoly_one, ← Polynomial.C_1, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, Multiset.map_const']
  simp

/-- The character of a nonzero rational representation is nonzero: its value at `1^n` is the
dimension. -/
theorem charLaurent_ne_zero [FiniteDimensional ℂ V] [Nontrivial V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) : charLaurent ρ ≠ 0 := by
  intro h
  have := EnumerativeCombinatorics.laurentEval_charLaurent_eq_trace hρ
    (areEigenvalues_coe_one (n := n))
  rw [h, map_zero, map_one, LinearMap.trace_one] at this
  exact (Module.finrank_pos (R := ℂ) (M := V)).ne' (by exact_mod_cast this.symm)

/-- An irreducible polynomial representation is homogeneous of some degree `k ∈ ℕ`, and so is its
character. -/
theorem exists_nat_isHomogeneousRep [FiniteDimensional ℂ V]
    {σ : Representation ℂ (GL (Fin n) ℂ) V} (hσ : IsPolynomialRep σ) (hirr : σ.IsIrreducible) :
    ∃ k : ℕ, IsHomogeneousRep σ k ∧ IsHomogeneousLaurent (charLaurent σ) k := by
  have := nontrivial_of_isIrreducible hirr
  obtain ⟨m, hm, -, hmL⟩ := exists_isHomogeneousRep_of_isIrreducible
    (isRationalRep_of_isPolynomialRep hσ) hirr
  obtain ⟨f, -, hf, hchar⟩ := exists_symmetric_isHomogeneous_charLaurent_eq m hσ hm
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact charLaurent_ne_zero (isRationalRep_of_isPolynomialRep hσ) (by rw [hchar, map_zero])
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hf0
  have hm0 : 0 ≤ m := by
    rw [← hf s hs]
    positivity
  lift m to ℕ using hm0
  exact ⟨m, hm, hmL⟩

/-- Two irreducible polynomial representations on spaces in the same universe with the same
character are equivalent. -/
theorem nonempty_equiv_of_charLaurent_eq_aux {W₁ W₂ : Type w} [AddCommGroup W₁] [Module ℂ W₁]
    [FiniteDimensional ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    {X : Representation ℂ (GL (Fin n) ℂ) W₁} {Y : Representation ℂ (GL (Fin n) ℂ) W₂}
    (hX : IsPolynomialRep X) (hXi : X.IsIrreducible) (hY : IsPolynomialRep Y)
    (hYi : Y.IsIrreducible) (h : charLaurent X = charLaurent Y) : Nonempty (X.Equiv Y) := by
  have := nontrivial_of_isIrreducible hXi
  obtain ⟨k, hk, hkL⟩ := exists_nat_isHomogeneousRep hX hXi
  obtain ⟨k', hk', hkL'⟩ := exists_nat_isHomogeneousRep hY hYi
  have hkk : k = k' := by
    have hne : (charLaurent X).coeff ≠ 0 := fun h0 =>
      charLaurent_ne_zero (isRationalRep_of_isPolynomialRep hX)
        (AddMonoidAlgebra.coeff_injective (h0.trans (by rfl)))
    obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hne
    have h1 := hkL a ha
    rw [h] at ha
    have h2 := hkL' a ha
    exact_mod_cast h1.symm.trans h2
  subst hkk
  obtain ⟨F, hF, hF'⟩ :=
    exists_homogeneous_polynomialRep_classification.{w} (n := n) k
  obtain ⟨μ, ⟨eX⟩⟩ := hF' W₁ X hX hXi hk
  obtain ⟨μ', ⟨eY⟩⟩ := hF' W₂ Y hY hYi hk'
  have hμ : μ = μ' := by
    have h1 := (charLaurent_eq_of_nonempty_equiv ⟨eX⟩).symm.trans
      (h.trans (charLaurent_eq_of_nonempty_equiv ⟨eY⟩))
    rw [(hF μ).2.2, (hF μ').2.2] at h1
    exact Subtype.ext (youngDiagramOf_injective k
      (eq_of_schurPoly_eq μ.2 μ'.2 (toLaurentMv_injective h1)))
  subst hμ
  exact ⟨eX.trans eY.symm⟩

/-- Two irreducible polynomial representations of `GL(n, ℂ)` with the same character are
equivalent. -/
theorem nonempty_equiv_of_charLaurent_eq {W₁ : Type u} {W₂ : Type v} [AddCommGroup W₁]
    [Module ℂ W₁] [FiniteDimensional ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    [FiniteDimensional ℂ W₂] {X : Representation ℂ (GL (Fin n) ℂ) W₁}
    {Y : Representation ℂ (GL (Fin n) ℂ) W₂} (hX : IsPolynomialRep X) (hXi : X.IsIrreducible)
    (hY : IsPolynomialRep Y) (hYi : Y.IsIrreducible) (h : charLaurent X = charLaurent Y) :
    Nonempty (X.Equiv Y) := by
  obtain ⟨e⟩ := nonempty_equiv_of_charLaurent_eq_aux (X := uliftRep.{v} X) (Y := uliftRep.{u} Y)
    (isPolynomialRep_of_equiv (uliftEquiv X) hX) (isIrreducible_of_equiv (uliftEquiv X) hXi)
    (isPolynomialRep_of_equiv (uliftEquiv Y) hY) (isIrreducible_of_equiv (uliftEquiv Y) hYi)
    ((charLaurent_eq_of_nonempty_equiv ⟨uliftEquiv X⟩).symm.trans
      (h.trans (charLaurent_eq_of_nonempty_equiv ⟨uliftEquiv Y⟩)))
  exact ⟨(uliftEquiv X).trans (e.trans (uliftEquiv Y).symm)⟩

/-- Theorem A2.4 (IV)(i): for `ℓ(λ) ≤ n` there is an irreducible polynomial representation with
character `s_λ(x_1, …, x_n)`. -/
theorem exists_irreducible_fdRep_charLaurent_eq_schurPoly {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) :
    ∃ X : FDRep ℂ (GL (Fin n) ℂ), IsPolynomialRep X.ρ ∧ Representation.IsIrreducible X.ρ ∧
      charLaurent X.ρ = toLaurentMv n (schurPoly ℂ n lam) := by
  obtain ⟨μ, hμ⟩ := exists_youngDiagramOf_eq lam rfl
  obtain ⟨F, hF, -⟩ :=
    exists_homogeneous_polynomialRep_classification.{0} (n := n) lam.cells.card
  obtain ⟨h1, h2, h3⟩ := hF ⟨μ, by rw [hμ]; exact hlam⟩
  exact ⟨F _, h1, h2, h3.trans (by rw [hμ])⟩

/-- Theorem A2.4 (IV)(ii): an irreducible polynomial representation has character
`s_λ(x_1, …, x_n)` for some `λ` with `ℓ(λ) ≤ n`. -/
theorem exists_charLaurent_eq_schurPoly [FiniteDimensional ℂ W]
    {σ : Representation ℂ (GL (Fin n) ℂ) W} (hσ : IsPolynomialRep σ) (hirr : σ.IsIrreducible) :
    ∃ lam : YoungDiagram, lam.colLen 0 ≤ n ∧
      charLaurent σ = toLaurentMv n (schurPoly ℂ n lam) := by
  obtain ⟨k, hk, -⟩ := exists_nat_isHomogeneousRep hσ hirr
  obtain ⟨F, hF, hF'⟩ := exists_homogeneous_polynomialRep_classification (n := n) k
  obtain ⟨μ, ⟨e⟩⟩ := hF' W σ hσ hirr hk
  exact ⟨_, μ.2, (charLaurent_eq_of_nonempty_equiv ⟨e⟩).trans (hF μ).2.2⟩

/-- A fixed irreducible polynomial representation `φ^λ` with character `s_λ(x_1, …, x_n)`, for
`ℓ(λ) ≤ n`. -/
def schurRep (lam : {lam : YoungDiagram // lam.colLen 0 ≤ n}) : FDRep ℂ (GL (Fin n) ℂ) :=
  (exists_irreducible_fdRep_charLaurent_eq_schurPoly lam.2).choose

/-- `φ^λ` is an irreducible polynomial representation with character `s_λ(x_1, …, x_n)`. -/
theorem schurRep_spec (lam : {lam : YoungDiagram // lam.colLen 0 ≤ n}) :
    IsPolynomialRep (schurRep lam).ρ ∧ Representation.IsIrreducible (schurRep lam).ρ ∧
      charLaurent (schurRep lam).ρ = toLaurentMv n (schurPoly ℂ n lam.1) :=
  (exists_irreducible_fdRep_charLaurent_eq_schurPoly lam.2).choose_spec

/-- A polynomial representation is equivalent to a direct sum of the representations `φ^λ`. -/
theorem exists_equiv_directSum_schurRep [FiniteDimensional ℂ V]
    {ψ : Representation ℂ (GL (Fin n) ℂ) V} (hψ : IsPolynomialRep ψ) :
    ∃ (r : ℕ) (lam : Fin r → {lam : YoungDiagram // lam.colLen 0 ≤ n}),
      Nonempty (ψ.Equiv (Representation.directSum fun i => (schurRep (lam i)).ρ)) := by
  obtain ⟨-, r, U, hU, hint⟩ :=
    isCompletelyReducible_and_exists_isInternal_of_isRationalRep
      (isRationalRep_of_isPolynomialRep hψ)
  have hUp : ∀ i, IsPolynomialRep (U i).toRepresentation := fun i =>
    isPolynomialRep_toRepresentation hψ (U i)
  choose lam hlam hchar using fun i => exists_charLaurent_eq_schurPoly (hUp i) (hU i)
  have he : ∀ i, Nonempty ((U i).toRepresentation.Equiv (schurRep ⟨lam i, hlam i⟩).ρ) := by
    intro i
    obtain ⟨hp, hi, hc⟩ := schurRep_spec ⟨lam i, hlam i⟩
    exact nonempty_equiv_of_charLaurent_eq (hUp i) (hU i) hp hi ((hchar i).trans hc.symm)
  refine ⟨r, fun i => ⟨lam i, hlam i⟩, ⟨?_⟩⟩
  exact (directSumEquivOfIsInternal U hint).symm.trans (directSumCongr fun i => (he i).some)

/-- The character of a direct sum of representations `φ^λ` is the sum of the `s_λ`. -/
theorem charLaurent_directSum_schurRep {r : ℕ}
    (lam : Fin r → {lam : YoungDiagram // lam.colLen 0 ≤ n}) :
    charLaurent (Representation.directSum fun i => (schurRep (lam i)).ρ) =
      ∑ i, toLaurentMv n (schurPoly ℂ n (lam i).1) := by
  rw [EnumerativeCombinatorics.charLaurent_directSum]
  exact Finset.sum_congr rfl fun i _ => (schurRep_spec (lam i)).2.2

/-- If two finite sums of Schur polynomials `s_λ(x_1, …, x_n)`, `ℓ(λ) ≤ n`, agree, the two
families of partitions agree up to a reindexing. -/
theorem exists_equiv_of_sum_schurPoly_eq {r r' : ℕ}
    (lam : Fin r → {lam : YoungDiagram // lam.colLen 0 ≤ n})
    (lam' : Fin r' → {lam : YoungDiagram // lam.colLen 0 ≤ n})
    (h : ∑ i, toLaurentMv n (schurPoly ℂ n (lam i).1) =
      ∑ j, toLaurentMv n (schurPoly ℂ n (lam' j).1)) :
    ∃ e : Fin r ≃ Fin r', ∀ i, lam' (e i) = lam i := by
  classical
  obtain ⟨b, hb⟩ := EnumerativeCombinatorics.exists_basis_schurPoly ℂ n
  have h1 : ∑ i, b (lam i) = ∑ j, b (lam' j) := by
    apply Subtype.ext
    apply toLaurentMv_injective
    simp only [AddSubmonoidClass.coe_finsetSum, hb, map_sum]
    exact h
  have h2 := congrArg b.repr h1
  simp only [map_sum, Module.Basis.repr_self] at h2
  have hcard : ∀ ν, Fintype.card {i // lam i = ν} = Fintype.card {j // lam' j = ν} := by
    intro ν
    have h3 := DFunLike.congr_fun h2 ν
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      Finset.sum_boole] at h3
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast h3
  exact ⟨Equiv.ofFiberEquiv fun ν => Fintype.equivOfCardEq (hcard ν),
    Equiv.ofFiberEquiv_map _⟩

/-- Theorem A2.4 (II), "⇐", for polynomial representations. -/
theorem nonempty_equiv_of_isPolynomialRep {V₁ : Type u} {V₂ : Type v} [AddCommGroup V₁]
    [Module ℂ V₁] [FiniteDimensional ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [FiniteDimensional ℂ V₂] {ψ : Representation ℂ (GL (Fin n) ℂ) V₁}
    {ψ' : Representation ℂ (GL (Fin n) ℂ) V₂} (hψ : IsPolynomialRep ψ)
    (hψ' : IsPolynomialRep ψ') (h : charLaurent ψ = charLaurent ψ') :
    Nonempty (ψ.Equiv ψ') := by
  obtain ⟨r, lam, ⟨e⟩⟩ := exists_equiv_directSum_schurRep hψ
  obtain ⟨r', lam', ⟨e'⟩⟩ := exists_equiv_directSum_schurRep hψ'
  have hc := (charLaurent_eq_of_nonempty_equiv ⟨e⟩).symm.trans
    (h.trans (charLaurent_eq_of_nonempty_equiv ⟨e'⟩))
  rw [charLaurent_directSum_schurRep, charLaurent_directSum_schurRep] at hc
  obtain ⟨τ, hτ⟩ := exists_equiv_of_sum_schurPoly_eq lam lam' hc
  obtain rfl : lam = lam' ∘ τ := funext fun i => (hτ i).symm
  exact ⟨e.trans ((directSumReindex (fun j => (schurRep (lam' j)).ρ) τ).trans e'.symm)⟩

/-- A twist of a polynomial representation by a natural power of the determinant is
polynomial. -/
theorem isPolynomialRep_detTwist {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (h : IsPolynomialRep ρ) (N : ℕ) : IsPolynomialRep (detTwist ρ N) := by
  intro v f
  obtain ⟨p, hp⟩ := h v f
  refine ⟨(Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ N * p, fun g => ?_⟩
  rw [detTwist_apply, LinearMap.smul_apply, map_smul, hp, map_mul, map_pow,
    eval_glEntries_det_mvPolynomialX, smul_eq_mul, zpow_natCast, Units.val_pow_eq_pow_val,
    Matrix.GeneralLinearGroup.val_det_apply]

/-- Equivalent twists `det^b ⊗ det^a ⊗ φ` and `det^a ⊗ det^b ⊗ φ'` come from equivalent
`φ`, `φ'`. -/
theorem nonempty_equiv_of_nonempty_equiv_detTwist {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {ρ' : Representation ℂ (GL (Fin n) ℂ) W} {a b : ℤ}
    (h : Nonempty ((detTwist (detTwist ρ a) b).Equiv (detTwist (detTwist ρ' b) a))) :
    Nonempty (ρ.Equiv ρ') := by
  obtain ⟨e⟩ := h
  refine ⟨Representation.Equiv.mk e.toLinearEquiv fun g => LinearMap.ext fun v => ?_⟩
  have h1 := representationEquiv_apply_apply e g v
  simp only [detTwist_apply, LinearMap.smul_apply, map_smul, smul_smul] at h1
  set c : ℂˣ := Matrix.GeneralLinearGroup.det g ^ b * Matrix.GeneralLinearGroup.det g ^ a
  have h2 : ((Matrix.GeneralLinearGroup.det g ^ b : ℂˣ) : ℂ) *
      ((Matrix.GeneralLinearGroup.det g ^ a : ℂˣ) : ℂ) = c := by
    simp [c]
  have h3 : ((Matrix.GeneralLinearGroup.det g ^ a : ℂˣ) : ℂ) *
      ((Matrix.GeneralLinearGroup.det g ^ b : ℂˣ) : ℂ) = c := by
    simp [c, mul_comm]
  rw [h2, h3] at h1
  exact smul_right_injective W c.ne_zero h1

end Polynomial

end

section


variable {n : ℕ}

/-- **Theorem A2.4 (IV)**, the main result (p. 442): the irreducible polynomial representations
`φ^λ` of `GL(n, ℂ)` can be indexed by the partitions `λ` of length at most `n` so that
`char φ^λ = s_λ(x_1, …, x_n)`. That is: (i) for every `λ` with `ℓ(λ) ≤ n` there is an irreducible
polynomial representation with character `s_λ(x_1, …, x_n)`; (ii) every irreducible polynomial
representation has character `s_λ(x_1, …, x_n)` for some `λ` with `ℓ(λ) ≤ n`; (iii) distinct such
`λ` have distinct `s_λ(x_1, …, x_n)` (so, by (II), inequivalent `φ^λ`). -/
@[enumerative_combinatorics "thm_7A2_4d"]
theorem irreducible_polynomialRep_classification :
    (∀ lam : YoungDiagram, lam.colLen 0 ≤ n → ∃ X : FDRep ℂ (GL (Fin n) ℂ),
      IsPolynomialRep X.ρ ∧ Representation.IsIrreducible X.ρ ∧
        charLaurent X.ρ = toLaurentMv n (schurPoly ℂ n lam)) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ (GL (Fin n) ℂ) W), IsPolynomialRep σ → σ.IsIrreducible →
        ∃ lam : YoungDiagram, lam.colLen 0 ≤ n ∧
          charLaurent σ = toLaurentMv n (schurPoly ℂ n lam)) ∧
    (∀ lam mu : YoungDiagram, lam.colLen 0 ≤ n → mu.colLen 0 ≤ n →
      schurPoly ℂ n lam = schurPoly ℂ n mu → lam = mu) :=
  ⟨fun _ hlam => exists_irreducible_fdRep_charLaurent_eq_schurPoly hlam,
    fun _ _ _ _ _ hσ hirr => exists_charLaurent_eq_schurPoly hσ hirr,
    fun _ _ hlam hmu h => eq_of_schurPoly_eq hlam hmu h⟩

/-- **Theorem A2.4 (II)** (p. 442): two rational representations `φ`, `φ'` of `GL(n, ℂ)` are
equivalent if and only if `char φ = char φ'`. (Rationality is needed on both sides: the
character does not detect non-rational representations, p. 441.) -/
@[enumerative_combinatorics "thm_7A2_4b"]
theorem nonempty_equiv_iff_charLaurent_eq
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {ρ' : Representation ℂ (GL (Fin n) ℂ) V'}
    (hρ : IsRationalRep ρ) (hρ' : IsRationalRep ρ') :
    Nonempty (ρ.Equiv ρ') ↔ charLaurent ρ = charLaurent ρ' := by
  refine ⟨charLaurent_eq_of_nonempty_equiv, fun h => ?_⟩
  obtain ⟨N₁, h₁⟩ := exists_isPolynomialRep_detTwist_of_isRationalRep hρ
  obtain ⟨N₂, h₂⟩ := exists_isPolynomialRep_detTwist_of_isRationalRep hρ'
  refine nonempty_equiv_of_nonempty_equiv_detTwist (a := N₁) (b := N₂)
    (nonempty_equiv_of_isPolynomialRep (isPolynomialRep_detTwist h₁ N₂)
      (isPolynomialRep_detTwist h₂ N₁) ?_)
  rw [charLaurent_detTwist, charLaurent_detTwist, charLaurent_detTwist,
    charLaurent_detTwist, h, mul_left_comm]

end

end

end EnumerativeCombinatorics
