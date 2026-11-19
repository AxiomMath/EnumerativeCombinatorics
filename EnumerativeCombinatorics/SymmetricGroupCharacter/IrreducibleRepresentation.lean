/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricGroupCharacter.IrreducibleCharacter
public import EnumerativeCombinatorics.SymmetricGroupCharacter.Representation

/-!
# The irreducible representations of the symmetric group

Theorem 7.18.5 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), restated for
irreducible representations (`Representation.IsIrreducible`) and equivalences of representations
(`Representation.Equiv`):

* for `λ ⊢ k` there is an irreducible finite-dimensional complex representation of `𝔖_k` with
  character `χ^λ` (`exists_isIrreducible_character_eq_chi`), and a chosen one, `symIrrep λ`;
* two such representations are equivalent exactly when their partitions agree
  (`isEmpty_equiv_of_ne`, `nonempty_equiv_of_character_eq_chi`, and for the chosen
  representations `nonempty_equiv_symIrrep_iff`);
* every irreducible finite-dimensional complex representation of `𝔖_k` has character `χ^λ` for
  some `λ ⊢ k` and is equivalent to `symIrrep λ` (`exists_character_eq_chi_of_isIrreducible`,
  `exists_nonempty_equiv_symIrrep`, and for a bare `Representation`
  `exists_trace_eq_chi_and_nonempty_equiv_symIrrep`).

Along the way: a simple object of `FDRep K G` is irreducible, equivalent representations have the
same character, an isomorphism in `FDRep K G` is an equivalence of representations, and two
simple objects with the same character are isomorphic.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open CategoryTheory

universe u

section A2Core

section SymIrreps

variable {K G : Type u} [Field K] [Group G]

/-- A simple object of `FDRep K G` is an irreducible representation. -/
theorem isIrreducible_of_simple (V : FDRep K G) [Simple V] :
    Representation.IsIrreducible V.ρ := by
  have hnt : Nontrivial V.V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    refine Simple.not_isZero V ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
    ext x
    exact Subsingleton.elim _ _
  rw [Representation.IsIrreducible, isSimpleOrder_iff]
  refine ⟨⟨⊥, ⊤, fun h => ?_⟩, fun S => ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : V.V)
    exact hx (h ▸ trivial : x ∈ (⊥ : Subrepresentation V.ρ).toSubmodule)
  let W : FDRep K G := FDRep.of S.toRepresentation
  let ι : W ⟶ V := ⟨FGModuleCat.ofHom S.toSubmodule.subtype, fun g => by ext; rfl⟩
  have : Mono ι := ConcreteCategory.mono_of_injective _ Subtype.val_injective
  by_cases h0 : ι = 0
  · left
    refine eq_bot_iff.2 fun x hx => ?_
    obtain rfl : x = 0 := congrArg (fun f : W ⟶ V => ConcreteCategory.hom f ⟨x, hx⟩) h0
    exact (⊥ : Subrepresentation V.ρ).toSubmodule.zero_mem
  · right
    have : IsIso ι := (Simple.mono_isIso_iff_nonzero ι).2 h0
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso ι).2 x
    exact y.2

/-- An isomorphism in `FDRep K G` gives an equivalence of the representations. -/
noncomputable def equivOfIso {V W : FDRep K G} (i : V ≅ W) : Representation.Equiv V.ρ W.ρ :=
  Representation.Equiv.mk' ⟨(FDRep.isoToLinearEquiv i).toLinearMap, fun g => by
      rw [FDRep.Iso.conj_ρ i g]
      ext x
      simp [LinearEquiv.conj_apply]⟩
    (FDRep.isoToLinearEquiv i).symm (FDRep.isoToLinearEquiv i).left_inv
    (FDRep.isoToLinearEquiv i).right_inv

/-- Equivalent finite-dimensional representations have the same character. -/
theorem character_eq_of_equiv {V W : FDRep K G} (e : Representation.Equiv V.ρ W.ρ) :
    V.character = W.character := by
  ext g
  have h : W.ρ g = e.toLinearEquiv.conj (V.ρ g) := by
    ext x
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
    have := LinearMap.congr_fun (e.isIntertwining' g) y
    have hy : e.invFun (e y) = y := e.left_inv y
    simp only [LinearMap.coe_comp, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.Equiv.coe_toIntertwiningMap, Function.comp_apply, LinearEquiv.coe_mk,
      LinearEquiv.conj_apply, LinearEquiv.symm_mk, LinearMap.coe_mk, AddHom.coe_mk] at this ⊢
    rw [hy]
    exact this.symm
  rw [FDRep.character, FDRep.character, h, LinearMap.trace_conj']

/-- Two simple objects of `FDRep K G` (`G` finite, `K` algebraically closed of characteristic
zero) with the same character are isomorphic. -/
theorem nonempty_iso_of_character_eq [IsAlgClosed K] [CharZero K] [Finite G]
    (V W : FDRep K G) [Simple V] [Simple W] (h : V.character = W.character) :
    Nonempty (V ≅ W) := by
  have := Fintype.ofFinite G
  have : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have h1 := FDRep.char_orthonormal V V
  have h2 := FDRep.char_orthonormal V W
  rw [if_pos ⟨Iso.refl V⟩] at h1
  rw [← h, h1] at h2
  by_contra hne
  rw [if_neg hne] at h2
  exact one_ne_zero h2

end SymIrreps

variable {k : ℕ}

/-- Theorem 7.18.5 (p. 354): for `λ ⊢ k` there is an irreducible finite-dimensional complex
representation of `𝔖_k` with character `χ^λ`. -/
theorem exists_isIrreducible_character_eq_chi (lam : k.Partition) :
    ∃ U : FDRep ℂ (Equiv.Perm (Fin k)), Representation.IsIrreducible U.ρ ∧
      ∀ w, U.character w = ((chi lam w : ℤ) : ℂ) := by
  obtain ⟨U, hU, hchi⟩ := exists_simple_character_eq_chi lam
  exact ⟨U, isIrreducible_of_simple U, hchi⟩

/-- Theorem 7.18.5 (p. 354): finite-dimensional representations of `𝔖_k` with characters `χ^λ`
and `χ^μ`, `λ ≠ μ`, are not equivalent. -/
theorem isEmpty_equiv_of_ne {lam mu : k.Partition} (hne : lam ≠ mu)
    {U U' : FDRep ℂ (Equiv.Perm (Fin k))} (hU : ∀ w, U.character w = ((chi lam w : ℤ) : ℂ))
    (hU' : ∀ w, U'.character w = ((chi mu w : ℤ) : ℂ)) :
    IsEmpty (Representation.Equiv U.ρ U'.ρ) := by
  refine ⟨fun e => hne (chi_injective k (funext fun w => ?_))⟩
  have := congrFun (character_eq_of_equiv e) w
  rw [hU, hU'] at this
  exact_mod_cast this

/-- Theorem 7.18.5 (p. 354): two irreducible finite-dimensional complex representations of `𝔖_k`
with the same character `χ^λ` are equivalent. -/
theorem nonempty_equiv_of_character_eq_chi {lam : k.Partition}
    {U U' : FDRep ℂ (Equiv.Perm (Fin k))} (hUi : Representation.IsIrreducible U.ρ)
    (hU'i : Representation.IsIrreducible U'.ρ)
    (hU : ∀ w, U.character w = ((chi lam w : ℤ) : ℂ))
    (hU' : ∀ w, U'.character w = ((chi lam w : ℤ) : ℂ)) :
    Nonempty (Representation.Equiv U.ρ U'.ρ) := by
  have : Simple U := simple_of_isIrreducible U hUi
  have : Simple U' := simple_of_isIrreducible U' hU'i
  obtain ⟨i⟩ := nonempty_iso_of_character_eq U U' (funext fun w => by rw [hU, hU'])
  exact ⟨equivOfIso i⟩

/-- Theorem 7.18.5 (p. 354): the character of an irreducible finite-dimensional complex
representation of `𝔖_k` is `χ^λ` for some `λ ⊢ k`. -/
theorem exists_character_eq_chi_of_isIrreducible (V : FDRep ℂ (Equiv.Perm (Fin k)))
    (hV : Representation.IsIrreducible V.ρ) :
    ∃ lam : k.Partition, ∀ w, V.character w = ((chi lam w : ℤ) : ℂ) := by
  have : Simple V := simple_of_isIrreducible V hV
  exact exists_chi_eq_character V

/-- A chosen irreducible finite-dimensional complex representation of `𝔖_k` with character
`χ^λ`, `λ ⊢ k`. -/
noncomputable def symIrrep (lam : k.Partition) : FDRep ℂ (Equiv.Perm (Fin k)) :=
  (exists_isIrreducible_character_eq_chi lam).choose

/-- `symIrrep λ` is irreducible. -/
theorem isIrreducible_symIrrep (lam : k.Partition) :
    Representation.IsIrreducible (symIrrep lam).ρ :=
  (exists_isIrreducible_character_eq_chi lam).choose_spec.1

/-- The character of `symIrrep λ` is `χ^λ`. -/
@[simp]
theorem character_symIrrep (lam : k.Partition) (w : Equiv.Perm (Fin k)) :
    (symIrrep lam).character w = ((chi lam w : ℤ) : ℂ) :=
  (exists_isIrreducible_character_eq_chi lam).choose_spec.2 w

/-- `symIrrep λ` and `symIrrep μ` are not equivalent for `λ ≠ μ`. -/
theorem isEmpty_equiv_symIrrep_of_ne {lam mu : k.Partition} (hne : lam ≠ mu) :
    IsEmpty (Representation.Equiv (symIrrep lam).ρ (symIrrep mu).ρ) :=
  isEmpty_equiv_of_ne hne (character_symIrrep lam) (character_symIrrep mu)

/-- `symIrrep λ` and `symIrrep μ` are equivalent if and only if `λ = μ`. -/
theorem nonempty_equiv_symIrrep_iff {lam mu : k.Partition} :
    Nonempty (Representation.Equiv (symIrrep lam).ρ (symIrrep mu).ρ) ↔ lam = mu := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨Representation.Equiv.refl _⟩⟩
  by_contra hne
  exact (isEmpty_equiv_symIrrep_of_ne hne).false e

/-- An irreducible finite-dimensional complex representation of `𝔖_k` with character `χ^λ` is
equivalent to `symIrrep λ`. -/
theorem nonempty_equiv_symIrrep_of_character_eq_chi {lam : k.Partition}
    {V : FDRep ℂ (Equiv.Perm (Fin k))} (hV : Representation.IsIrreducible V.ρ)
    (hchi : ∀ w, V.character w = ((chi lam w : ℤ) : ℂ)) :
    Nonempty (Representation.Equiv V.ρ (symIrrep lam).ρ) :=
  nonempty_equiv_of_character_eq_chi hV (isIrreducible_symIrrep lam) hchi
    (character_symIrrep lam)

/-- Theorem 7.18.5 (p. 354): every irreducible finite-dimensional complex representation of
`𝔖_k` is equivalent to `symIrrep λ` for some `λ ⊢ k`. -/
theorem exists_nonempty_equiv_symIrrep (V : FDRep ℂ (Equiv.Perm (Fin k)))
    (hV : Representation.IsIrreducible V.ρ) :
    ∃ lam : k.Partition, Nonempty (Representation.Equiv V.ρ (symIrrep lam).ρ) := by
  obtain ⟨lam, hlam⟩ := exists_character_eq_chi_of_isIrreducible V hV
  exact ⟨lam, nonempty_equiv_symIrrep_of_character_eq_chi hV hlam⟩

/-- Theorem 7.18.5 for a representation on any finite-dimensional complex vector space: an
irreducible representation `ρ` of `𝔖_k` has trace function `χ^λ` for some `λ ⊢ k` and is
equivalent to `symIrrep λ`. -/
theorem exists_trace_eq_chi_and_nonempty_equiv_symIrrep {W : Type} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ (Equiv.Perm (Fin k)) W)
    (hρ : Representation.IsIrreducible ρ) :
    ∃ lam : k.Partition, (∀ w, LinearMap.trace ℂ W (ρ w) = ((chi lam w : ℤ) : ℂ)) ∧
      Nonempty (Representation.Equiv ρ (symIrrep lam).ρ) := by
  obtain ⟨lam, ⟨e⟩⟩ := exists_nonempty_equiv_symIrrep (FDRep.of ρ) hρ
  exact ⟨lam, fun w => (congrFun (character_eq_of_equiv e) w).trans (character_symIrrep lam w),
    ⟨e⟩⟩

end A2Core

end EnumerativeCombinatorics
