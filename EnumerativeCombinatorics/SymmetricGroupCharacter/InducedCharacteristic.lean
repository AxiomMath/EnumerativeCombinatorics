/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricGroupCharacter.YoungRule

/-!
# The characteristic of an induced function

For a homomorphism `φ : H →* 𝔖_n` of finite groups and a function `ψ : H → ℚ`,

* `charMap_indClassFun_eq_sum`: `ch ind_H^{𝔖_n} ψ = (1/#H) ∑_{h ∈ H} ψ(h) p_{ρ(φ h)}`;
* `charMap_indClassFun_mem_schurNatSpan`: if `ψ` is the character of a
  finite-dimensional complex representation of `H`, then `ch ind_H^{𝔖_n} ψ` is an `ℕ`-linear
  combination of Schur functions.

The second statement follows from Frobenius reciprocity: the multiplicity
`⟨ind ψ, χ^λ⟩ = ⟨ψ, χ^λ ∘ φ⟩` is the dimension of a space of intertwiners, and `ch χ^λ = s_λ`.

## References

* [R. P. Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Appendix 2 of Chapter 7,
  pp. 448-449.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section CharMapInd

open CategoryTheory Finset

/-- The characteristic map of a function induced along `φ : H →* 𝔖_n`:
`ch ind_H^{𝔖_n} ψ = (1/#H) ∑_{h ∈ H} ψ(h) p_{ρ(φ h)}`. -/
@[enumerative_combinatorics "lem_7A2_p449_charMap_ind"]
theorem charMap_indClassFun_eq_sum {H : Type*} [Group H] [Fintype H] {n : ℕ}
    (φ : H →* Equiv.Perm (Fin n)) (ψ : H → ℚ) :
    charMap n (indClassFun φ ψ) =
      (Fintype.card H : ℚ)⁻¹ • ∑ h, ψ h • psumPartFun ℚ (φ h).partition := by
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [charMap, sum_indClassFun_smul _ _ _ (psumPartFun_partition_conj ℚ), smul_smul,
    hcard, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]

/-- If `f` and `g` are the characters of finite-dimensional complex representations `A` and `B`,
with `g(x⁻¹) = g(x)`, then `⟨f, g⟩ = dim Hom_G(B, A)` is a natural number. -/
theorem exists_cfInner_eq_natCast_of_character {G : Type} [Group G] [Fintype G]
    (A B : FDRep ℂ G) {f g : G → ℚ} (hf : ∀ x, A.character x = f x)
    (hg : ∀ x, B.character x = g x) (hinv : ∀ x, g x⁻¹ = g x) :
    ∃ k : ℕ, cfInner f g = k := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
  have h := FDRep.scalar_product_char_eq_finrank_equivariant B A
  simp only [hf, hg, hinv] at h
  have h' : ((cfInner f g : ℚ) : ℂ) = (Module.finrank ℂ (B ⟶ A) : ℂ) := by
    rw [← h, cfInner, Nat.card_eq_fintype_card]
    push_cast
    rfl
  exact ⟨Module.finrank ℂ (B ⟶ A), by exact_mod_cast h'⟩

/-- Let `φ : G → 𝔖_n` be a homomorphism from a finite group and `ψ : G → ℚ` the character of a
finite-dimensional complex representation `V` of `G`. Then the characteristic `ch(ind_φ ψ)` of the
induced function is an `ℕ`-linear combination of Schur functions. -/
@[enumerative_combinatorics "lem_7A2_p448_charMap_ind_mem"]
theorem charMap_indClassFun_mem_schurNatSpan {G : Type} [Group G] [Fintype G] {n : ℕ}
    (φ : G →* Equiv.Perm (Fin n)) (V : FDRep ℂ G) (ψ : G → ℚ)
    (hψ : ∀ g, (ψ g : ℂ) = V.character g) :
    charMap n (indClassFun φ ψ) ∈ schurNatSpan := by
  obtain ⟨a, ha⟩ := exists_eq_sum_chi (indClassFun_mem_classFunctions φ ψ)
  -- Each multiplicity `a μ = ⟨ind ψ, χ^μ⟩ = ⟨ψ, χ^μ ∘ φ⟩` is a natural number.
  have hcoef : ∀ μ : n.Partition, ∃ k : ℕ, a μ = k := by
    intro μ
    have hinner : cfInner (indClassFun φ ψ) (fun w => (chi μ w : ℚ)) = a μ := by
      rw [ha, cfInner_sum_smul_left]
      simp_rw [cfInner_chi, mul_ite, mul_one, mul_zero]
      simp
    obtain ⟨X, -, hX⟩ := exists_simple_character_eq_chi μ
    rw [← hinner, cfInner_indClassFun _ _ (chi_mem_classFunctions μ)]
    refine exists_cfInner_eq_natCast_of_character V ((Action.res _ φ).obj X)
      (fun x => (hψ x).symm) (fun x => ?_) (fun x => ?_)
    · change X.character _ = _
      simp [hX]
    · simp [map_inv, chi_inv]
  choose k hk using hcoef
  rw [ha, charMap_sum]
  refine AddSubmonoid.sum_mem _ fun μ _ => ?_
  rw [charMap_chi, hk, Nat.cast_smul_eq_nsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self _)) _

end CharMapInd

end EnumerativeCombinatorics
