/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import EnumerativeCombinatorics.GLRepresentation.Classification.SchurAlgebraAction
public import EnumerativeCombinatorics.SymmetricGroupCharacter.IrreducibleRepresentation
public import EnumerativeCombinatorics.GLRepresentation.SchurWeyl.SchurAlgebra

/-!
# Irreducible representations of a full endomorphism algebra

Let `F ≠ 0` be a finite-dimensional vector space over a field `K`. Every irreducible
representation of the algebra `End(F)` is isomorphic to its natural representation on `F`:
if `Φ : End(F) → End(W)` is a unital algebra homomorphism and `W ≠ 0` has no nontrivial
`Φ`-stable subspace, then there is a linear isomorphism `L : F ≃ W` with
`L (X f) = Φ X (L f)`.

The proof fixes `f₀ ≠ 0` and `φ₀ ∈ F^*` with `φ₀ f₀ = 1` and the rank-one maps
`E f = φ₀(·) f`, which satisfy `X ∘ E f = E (X f)`. Since the identity of `F` is a sum of
maps factoring through `E f₀`, `Φ (E f₀) ≠ 0`; for `w₀ = Φ (E f₀) w ≠ 0` the map
`L f = Φ (E f) w₀` is the required isomorphism.

## Main results

* `exists_linearEquiv_of_algHom_end`: the classification above.
-/

@[expose] public section


namespace EnumerativeCombinatorics

section

open Module

/-- The rank-one maps `x ↦ (b.coord i x) • b i` of a finite basis sum to the identity. -/
theorem sum_coord_smulRight_eq_one {K F ι : Type*} [Field K] [AddCommGroup F] [Module K F]
    [Fintype ι] (b : Basis ι K F) : ∑ i, (b.coord i).smulRight (b i) = 1 := by
  ext x
  simp [Basis.coord_apply, b.sum_repr x]

/-- A unital algebra homomorphism out of `End(F)` into a nontrivial algebra does not kill a
rank-one map `φ₀(·) f₀` with `φ₀ f₀ = 1`. -/
theorem algHom_smulRight_ne_zero {K F A : Type*} [Field K] [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] [Ring A] [Algebra K A] [Nontrivial A]
    (Φ : Module.End K F →ₐ[K] A) {φ₀ : Dual K F} {f₀ : F} (hφ₀ : φ₀ f₀ = 1) :
    Φ (φ₀.smulRight f₀) ≠ 0 := by
  intro h0
  have hrank : ∀ (ψ : Dual K F) (f : F), Φ (ψ.smulRight f) = 0 := by
    intro ψ f
    have : ψ.smulRight f = φ₀.smulRight f * φ₀.smulRight f₀ * ψ.smulRight f₀ := by
      ext x
      simp [LinearMap.smulRight_apply, hφ₀]
    rw [this, map_mul, map_mul, h0, mul_zero, zero_mul]
  refine one_ne_zero (α := A) ?_
  rw [← map_one Φ, ← sum_coord_smulRight_eq_one (Module.finBasis K F), map_sum]
  exact Finset.sum_eq_zero fun i _ => hrank _ _

/-- A unital algebra homomorphism `Φ : End(F) → End(W)`, `F ≠ 0` finite-dimensional, onto a
`W ≠ 0` with no nontrivial `Φ`-stable subspace, comes from a linear isomorphism `F ≃ W`. -/
theorem exists_linearEquiv_of_algHom_end {K F W : Type*} [Field K]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F] [Nontrivial F]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Nontrivial W]
    (Φ : Module.End K F →ₐ[K] Module.End K W)
    (hW : ∀ p : Submodule K W, (∀ X, ∀ w ∈ p, Φ X w ∈ p) → p = ⊥ ∨ p = ⊤) :
    ∃ L : F ≃ₗ[K] W, ∀ (X : Module.End K F) (f : F), L (X f) = Φ X (L f) := by
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : F)
  obtain ⟨φ₀, hφ₀⟩ := Module.Projective.exists_dual_eq_one K hf₀
  set E : F → Module.End K F := fun f => φ₀.smulRight f with hE
  have hXE : ∀ (X : Module.End K F) (f : F), X * E f = E (X f) := by
    intro X f
    ext x
    simp [hE, LinearMap.smulRight_apply]
  have hEf₀ : E f₀ f₀ = f₀ := by simp [hE, hφ₀]
  have hΦE : Φ (E f₀) ≠ 0 := algHom_smulRight_ne_zero Φ hφ₀
  obtain ⟨w, hw⟩ : ∃ w, Φ (E f₀) w ≠ 0 := by
    by_contra h
    push Not at h
    exact hΦE (LinearMap.ext h)
  set w₀ := Φ (E f₀) w with hw₀
  let L : F →ₗ[K] W :=
    { toFun := fun f => Φ (E f) w₀
      map_add' := fun f g => by
        have : E (f + g) = E f + E g := by
          ext x
          simp [hE, LinearMap.smulRight_apply]
        rw [this, map_add, LinearMap.add_apply]
      map_smul' := fun c f => by
        have : E (c • f) = c • E f := by
          ext x
          simp only [hE, LinearMap.smulRight_apply, LinearMap.smul_apply]
          exact smul_comm _ _ _
        rw [this, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hL : ∀ (X : Module.End K F) (f : F), L (X f) = Φ X (L f) := by
    intro X f
    change Φ (E (X f)) w₀ = Φ X (Φ (E f) w₀)
    rw [← hXE, map_mul, Module.End.mul_apply]
  have hLf₀ : L f₀ = w₀ := by
    change Φ (E f₀) (Φ (E f₀) w) = Φ (E f₀) w
    rw [← Module.End.mul_apply, ← map_mul, hXE, hEf₀]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    by_contra hne
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K hne
    have hX : ψ.smulRight f₀ f = f₀ := by simp [LinearMap.smulRight_apply, hψ]
    apply hw
    rw [← hLf₀, ← hX, hL, hf, map_zero]
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    refine (hW (LinearMap.range L) ?_).resolve_left ?_
    · rintro X _ ⟨f, rfl⟩
      exact ⟨X f, hL X f⟩
    · intro hbot
      apply hw
      simpa [hbot, hLf₀] using LinearMap.mem_range_self L f₀
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, hL⟩

end

end EnumerativeCombinatorics

/-!
## The irreducible homogeneous polynomial representations of degree `k`

Let `V = ℂ^n` and let `(U_λ)_{λ ⊢ k}` be irreducible complex representations of `𝔖_k` with
characters `χ^λ`. Write `F^λ = Hom_{𝔖_k}(U_λ, V^{⊗k})`, a representation of `GL(n, ℂ)` by
post-composition with `A^{⊗k}`. Through the isomorphism `C ≅ ∏_λ End(F^λ)` of the centralizer `C`
of `𝔖_k` on `V^{⊗k}`, and since the `A^{⊗k}` generate `C`, we prove:

* each nonzero `F^λ` is irreducible;
* `F^λ` and `F^μ` are inequivalent for `λ ≠ μ` (when `F^λ ≠ 0`);
* every irreducible polynomial representation `ψ` of `GL(n, ℂ)`, homogeneous of degree `k`, is
  equivalent to some nonzero `F^λ`: `ψ` makes its space a module over the Schur algebra `S(n, k)`,
  which is `C ≅ ∏_λ End(F^λ)`; the central idempotents of the product single out one factor,
  through which the action factors, and a simple module over `End(F^λ)` is `F^λ`.
-/


namespace EnumerativeCombinatorics

section

open CategoryTheory Module

noncomputable section

/-! ## Maps intertwining two endomorphisms -/

/-- The pairs `(a, b)` of endomorphisms with `L ∘ a = b ∘ L`, for a linear map `L`. -/
def intertwiningSubalgebra {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] (L : V₁ →ₗ[ℂ] V₂) : Subalgebra ℂ (Module.End ℂ V₁ × Module.End ℂ V₂) where
  carrier := {p | L ∘ₗ p.1 = p.2 ∘ₗ L}
  mul_mem' {p q} hp hq := by
    change L ∘ₗ (p.1 * q.1) = (p.2 * q.2) ∘ₗ L
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      show L ∘ₗ p.1 = p.2 ∘ₗ L from hp, LinearMap.comp_assoc,
      show L ∘ₗ q.1 = q.2 ∘ₗ L from hq, LinearMap.comp_assoc]
  add_mem' {p q} hp hq := by
    change L ∘ₗ (p.1 + q.1) = (p.2 + q.2) ∘ₗ L
    rw [LinearMap.comp_add, LinearMap.add_comp, show L ∘ₗ p.1 = p.2 ∘ₗ L from hp,
      show L ∘ₗ q.1 = q.2 ∘ₗ L from hq]
  algebraMap_mem' c := by
    change L ∘ₗ (algebraMap ℂ (Module.End ℂ V₁) c) = (algebraMap ℂ (Module.End ℂ V₂) c) ∘ₗ L
    ext x
    simp [Module.algebraMap_end_apply]

variable {n k : ℕ}

/-! ## The family `U` -/

/-- `U` is a family of irreducible representations of `𝔖_k`, `U λ` with character `χ^λ`. -/
def IsChiFamily (U : k.Partition → FDRep ℂ (Equiv.Perm (Fin k))) : Prop :=
  ∀ lam, Representation.IsIrreducible (U lam).ρ ∧
    ∀ w, (U lam).character w = ((chi lam w : ℤ) : ℂ)

section Family

variable {U : k.Partition → FDRep ℂ (Equiv.Perm (Fin k))}

/-- Each member of the family is a simple object of `FDRep`. -/
theorem isChiFamily_simple
    (hU : IsChiFamily U)
    (lam : k.Partition) : Simple (U lam) :=
  simple_of_isIrreducible (U lam) (hU lam).1

/-- The members of the family are pairwise non-isomorphic. -/
theorem isChiFamily_dist
    (hU : IsChiFamily U) :
    ∀ i j, Nonempty (U i ≅ U j) → i = j := by
  rintro i j ⟨e⟩
  by_contra h
  exact (isEmpty_equiv_of_ne h (hU i).2 (hU j).2).false (equivOfIso e)

/-- Every simple finite-dimensional representation of `𝔖_k` is isomorphic to a member of the
family. -/
theorem isChiFamily_complete
    (hU : IsChiFamily U) :
    ∀ W : FDRep ℂ (Equiv.Perm (Fin k)), Simple W → ∃ i, Nonempty (W ≅ U i) := by
  intro W hW
  obtain ⟨lam, hlam⟩ := exists_chi_eq_character W
  have := isChiFamily_simple hU lam
  exact ⟨lam, nonempty_iso_of_character_eq W (U lam)
    (funext fun w => (hlam w).trans ((hU lam).2 w).symm)⟩

variable (hU : IsChiFamily U)

include hU

/-- A nonzero `Hom_{𝔖_k}(U_λ, V^{⊗k})` is an irreducible representation of `GL(n, ℂ)`. -/
theorem isIrreducible_schurWeylRho (lam : k.Partition)
    [Nontrivial (HomRep (permTensorPowRep n k) (U lam))] :
    Representation.IsIrreducible (schurWeylRho n (U lam)) := by
  have : ∀ i, Simple (U i) := isChiFamily_simple hU
  refine isIrreducible_of_toSubmodule fun p => ?_
  exact eq_bot_or_eq_top_of_postComp_mem (permTensorPowRep n k) U (isChiFamily_dist hU)
    (isChiFamily_complete hU) lam p.toSubmodule
    fun T f hf => apply_mem_of_mem_adjoin p (postComp_mem_adjoin (U lam) T) hf

/-- The centralizer of `𝔖_k` on `V^{⊗k}` is `∏_λ End(Hom_{𝔖_k}(U_λ, V^{⊗k}))`. -/
abbrev permCentralizerAlgEquiv :
    Subalgebra.centralizer ℂ (Set.range (permTensorPowRep n k)) ≃ₐ[ℂ]
      Π lam, Module.End ℂ (HomRep (permTensorPowRep n k) (U lam)) :=
  haveI : ∀ i, Simple (U i) := isChiFamily_simple hU
  centralizerAlgEquiv (permTensorPowRep n k) U (isChiFamily_dist hU) (isChiFamily_complete hU)

/-- `permCentralizerAlgEquiv` sends `T` to post-composition with `T` on each
`Hom_{𝔖_k}(U_λ, V^{⊗k})`. -/
theorem permCentralizerAlgEquiv_apply
    (T : Subalgebra.centralizer ℂ (Set.range (permTensorPowRep n k))) (lam : k.Partition) :
    permCentralizerAlgEquiv hU T lam = postComp (permTensorPowRep n k) T (U lam) :=
  rfl

/-- `Hom_{𝔖_k}(U_λ, V^{⊗k})` and `Hom_{𝔖_k}(U_μ, V^{⊗k})` are inequivalent representations of
`GL(n, ℂ)` for `λ ≠ μ`, the first being nonzero. -/
theorem isEmpty_equiv_schurWeylRho {lam mu : k.Partition} (hne : lam ≠ mu)
    [Nontrivial (HomRep (permTensorPowRep n k) (U lam))] :
    IsEmpty (Representation.Equiv (schurWeylRho n (U lam)) (schurWeylRho n (U mu))) := by
  classical
  refine ⟨fun e => ?_⟩
  set E : Π nu, Module.End ℂ (HomRep (permTensorPowRep n k) (U nu)) := Pi.single lam 1
  set T := (permCentralizerAlgEquiv hU).symm E
  have hT : ∀ nu, postComp (permTensorPowRep n k) T (U nu) = E nu := fun nu => by
    rw [← permCentralizerAlgEquiv_apply hU, AlgEquiv.apply_symm_apply]
  set Ψ := (postCompAlgHom n (U lam)).prod (postCompAlgHom n (U mu))
  have hgen : Algebra.adjoin ℂ (Set.range fun g => Ψ (tensorPowCentralizer n k g)) ≤
      intertwiningSubalgebra e.toLinearMap := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    change e.toLinearMap ∘ₗ postCompAlgHom n (U lam) (tensorPowCentralizer n k g) =
      postCompAlgHom n (U mu) (tensorPowCentralizer n k g) ∘ₗ e.toLinearMap
    rw [← schurWeylRho_apply, ← schurWeylRho_apply]
    exact e.isIntertwining' g
  have h := hgen (algHom_mem_adjoin Ψ T)
  change e.toLinearMap ∘ₗ postComp (permTensorPowRep n k) T (U lam) =
    postComp (permTensorPowRep n k) T (U mu) ∘ₗ e.toLinearMap at h
  rw [hT, hT] at h
  simp only [E, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm] at h
  obtain ⟨x, hx⟩ := exists_ne (0 : HomRep (permTensorPowRep n k) (U lam))
  apply hx
  apply e.toLinearEquiv.injective
  have := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply, Module.End.one_apply, LinearMap.zero_apply] at this
  rw [map_zero]
  exact this

/-- Every irreducible polynomial representation `ψ` of `GL(n, ℂ)`, homogeneous of degree `k`, is
equivalent to a nonzero `Hom_{𝔖_k}(U_λ, V^{⊗k})`. -/
theorem exists_equiv_schurWeylRho {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ψ : Representation ℂ (GL (Fin n) ℂ) W} (hψ : IsPolynomialRep ψ)
    (hirr : ψ.IsIrreducible) (hk : IsHomogeneousRep ψ k) :
    ∃ lam, Nontrivial (HomRep (permTensorPowRep n k) (U lam)) ∧
      Nonempty (Representation.Equiv ψ (schurWeylRho n (U lam))) := by
  classical
  have := nontrivial_of_isIrreducible hirr
  obtain ⟨Φ, hΦ⟩ := exists_schurAlgebra_algHom hψ hk
  let Φc : Subalgebra.centralizer ℂ (Set.range (permTensorPowRep n k)) →ₐ[ℂ] Module.End ℂ W :=
    Φ.comp (Subalgebra.equivOfEq _ _ centralizer_eq_schurAlgebra).toAlgHom
  have hΦc : ∀ g, Φc (tensorPowCentralizer n k g) = ψ g := hΦ
  let Φ' := Φc.comp (permCentralizerAlgEquiv hU).symm.toAlgHom
  have hΦ' : ∀ g, Φ' (permCentralizerAlgEquiv hU (tensorPowCentralizer n k g)) = ψ g := fun g => by
    change Φc ((permCentralizerAlgEquiv hU).symm
      (permCentralizerAlgEquiv hU (tensorPowCentralizer n k g))) = ψ g
    rw [AlgEquiv.symm_apply_apply, hΦc]
  have hcomm : ∀ (mu : k.Partition)
      (b : Π lam, Module.End ℂ (HomRep (permTensorPowRep n k) (U lam))),
      b * Pi.single mu 1 = Pi.single mu 1 * b := fun mu b => by
    funext nu
    by_cases hn : nu = mu
    · subst hn
      simp
    · simp [Pi.single_eq_of_ne hn]
  obtain ⟨mu, hmu⟩ : ∃ mu, Φ' (Pi.single mu 1) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : Φ' 1 = 0 := by
      rw [← Finset.univ_sum_single (1 : Π lam, Module.End ℂ (HomRep _ (U lam))), map_sum]
      exact Finset.sum_eq_zero fun mu _ => h mu
    rw [map_one] at h1
    exact one_ne_zero h1
  have hrange : LinearMap.range (Φ' (Pi.single mu 1)) = ⊤ := by
    refine (eq_bot_or_eq_top_of_isIrreducible hirr (LinearMap.range (Φ' (Pi.single mu 1)))
      ?_).resolve_left fun h => hmu (LinearMap.range_eq_bot.1 h)
    rintro g _ ⟨x, rfl⟩
    refine ⟨Φ' (permCentralizerAlgEquiv hU (tensorPowCentralizer n k g)) x, ?_⟩
    rw [← hΦ' g, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hcomm]
  have he1 : Φ' (Pi.single mu 1) = 1 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (Φ' (Pi.single mu 1)) := hrange ▸ Submodule.mem_top
    rw [← Module.End.mul_apply, ← map_mul, ← Pi.single_mul, mul_one, Module.End.one_apply]
  have hFnt : Nontrivial (HomRep (permTensorPowRep n k) (U mu)) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply hmu
    have h0 : (Pi.single mu 1 : Π lam, Module.End ℂ (HomRep (permTensorPowRep n k) (U lam))) =
        0 := by
      rw [show (1 : Module.End ℂ (HomRep (permTensorPowRep n k) (U mu))) = 0 from
        LinearMap.ext fun _ => Subsingleton.elim _ _, Pi.single_zero]
    rw [h0, map_zero]
  let Φ'' : Module.End ℂ (HomRep (permTensorPowRep n k) (U mu)) →ₐ[ℂ] Module.End ℂ W :=
    { toFun := fun X => Φ' (Pi.single mu X)
      map_one' := he1
      map_mul' := fun X Y => by
        rw [Pi.single_mul, map_mul]
      map_zero' := by
        rw [Pi.single_zero, map_zero]
      map_add' := fun X Y => by
        rw [Pi.single_add, map_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Pi.single_smul, map_smul, he1,
          Algebra.algebraMap_eq_smul_one] }
  have hkey : ∀ g, Φ'' (schurWeylRho n (U mu) g) = ψ g := fun g => by
    have h1 : permCentralizerAlgEquiv hU (tensorPowCentralizer n k g) * Pi.single mu 1 =
        Pi.single mu (schurWeylRho n (U mu) g) := by
      funext nu
      by_cases hn : nu = mu
      · subst hn
        simp [schurWeylRho_apply, postCompAlgHom_apply]
      · simp [Pi.single_eq_of_ne hn]
    change Φ' (Pi.single mu _) = ψ g
    rw [← h1, map_mul, he1, mul_one, hΦ']
  obtain ⟨L, hL⟩ := exists_linearEquiv_of_algHom_end Φ'' fun p hp =>
    eq_bot_or_eq_top_of_isIrreducible hirr p fun g w hw => hkey g ▸ hp _ w hw
  refine ⟨mu, hFnt, ⟨Representation.Equiv.mk' ⟨L.symm.toLinearMap, fun g => ?_⟩ L
    L.apply_symm_apply L.symm_apply_apply⟩⟩
  refine LinearMap.ext fun w => L.injective ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hL, hkey]

end Family

end

end

end EnumerativeCombinatorics
