/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.OmegaFin
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.ElementaryBasis
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.MonomialBasis
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.PowerSumBasis

/-!
# Reducing the number of variables

Proposition 7.8.2(a) of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 302:
under `r_n(f) = f(x_1, …, x_n, 0, 0, …)` (`restrictVars`), the images of `m_λ` for `λ ∈ Par_n`,
and of `p_λ`, `h_λ`, `e_λ` for `λ' ∈ Par_n`, are bases of the symmetric polynomials `Λ_n` in
`n` variables, and `r_n(m_λ) = r_n(e_{λ'}) = 0` for `λ ∉ Par_n`.

`Λ_n` is Mathlib's `MvPolynomial.symmetricSubalgebra (Fin n) R`, the book's `x_1, …, x_n` being
`X 0, …, X (n - 1)`. Since `restrictVars` lands in `MvPowerSeries (Fin n) R`, an element of `Λ_n`
is compared with `r_n(f)` through the coercions `Λ_n → MvPolynomial (Fin n) R →
MvPowerSeries (Fin n) R`. `Par_n = {λ ∈ Par : ℓ(λ) ≤ n}` is a subtype of `Par`, and
`λ' ∈ Par_n` is written with Chapter 1's `partitionConjugate`.

The book works over `ℚ`; the bases of `m_λ`, `h_λ`, `e_λ` are stated over any commutative ring,
the basis of `p_λ` over `ℚ`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable (R : Type*) [CommRing R]

/-- Proposition 7.8.2(a), the monomial basis (p. 302): the `r_n(m_λ)` for `λ ∈ Par_n`
(`ℓ(λ) ≤ n`) form a basis of `Λ_n`, the symmetric polynomials in `x_1, …, x_n`. -/
@[enumerative_combinatorics "prop_7_8_2a1"]
theorem exists_basis_restrictVars_monomialSymm (n : ℕ) :
    ∃ b : Module.Basis {lam : Par // lam.2.parts.card ≤ n} R
        (MvPolynomial.symmetricSubalgebra (Fin n) R),
      ∀ lam, ((b lam : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
        restrictVars R n (monomialSymm R lam.1.2) :=
  ⟨basisMonomialSymmPoly R n, fun lam => by
    rw [coe_basisMonomialSymmPoly_apply, restrictVars_monomialSymm]⟩

/-- Proposition 7.8.2(a), the power-sum basis (p. 302): over `ℚ`, the `r_n(p_λ)` for
`λ' ∈ Par_n` (every part of `λ` at most `n`) form a basis of `Λ_n`. -/
@[enumerative_combinatorics "prop_7_8_2a2"]
theorem exists_basis_restrictVars_psumPart (n : ℕ) :
    ∃ b : Module.Basis {lam : Par // (partitionConjugate lam.2).parts.card ≤ n} ℚ
        (MvPolynomial.symmetricSubalgebra (Fin n) ℚ),
      ∀ lam, ((b lam : MvPolynomial (Fin n) ℚ) : MvPowerSeries (Fin n) ℚ) =
        restrictVars ℚ n (psumPartFun ℚ lam.1.2) := by
  refine ⟨((MvPolynomial.basisMonomials (Fin n) ℚ).map
    (LinearEquiv.ofBijective (psumAlgHom n).toLinearMap (psumAlgHom_bijective n))).reindex
    (finsuppEquivParConjugateCardLE n), fun lam => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, MvPolynomial.coe_basisMonomials,
    restrictVars_psumPartFun]
  exact congrArg _ (coe_psumAlgHom_monomial n lam)

/-- Proposition 7.8.2(a), the complete homogeneous basis (p. 302): the `r_n(h_λ)` for
`λ' ∈ Par_n` (every part of `λ` at most `n`) form a basis of `Λ_n`. -/
@[enumerative_combinatorics "prop_7_8_2a3"]
theorem exists_basis_restrictVars_hsymmPart (n : ℕ) :
    ∃ b : Module.Basis {lam : Par // (partitionConjugate lam.2).parts.card ≤ n} R
        (MvPolynomial.symmetricSubalgebra (Fin n) R),
      ∀ lam, ((b lam : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
        restrictVars R n (hsymmPartFun R lam.1.2) := by
  obtain ⟨b, hb⟩ := exists_basis_restrictVars_esymmPart_of_fin R n
  refine ⟨b.map (LinearEquiv.ofBijective (omegaFin R n).toLinearMap (bijective_omegaFin R n)),
    fun lam => ?_⟩
  rw [Module.Basis.map_apply]
  exact omegaFin_esymmPart R n lam.1.2 lam.2 (b lam) (hb lam)

/-- Proposition 7.8.2(a), the elementary basis (p. 302): the `r_n(e_λ)` for `λ' ∈ Par_n`
(every part of `λ` at most `n`) form a basis of `Λ_n`. -/
@[enumerative_combinatorics "prop_7_8_2a4"]
theorem exists_basis_restrictVars_esymmPart (n : ℕ) :
    ∃ b : Module.Basis {lam : Par // (partitionConjugate lam.2).parts.card ≤ n} R
        (MvPolynomial.symmetricSubalgebra (Fin n) R),
      ∀ lam, ((b lam : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
        restrictVars R n (esymmPartFun R lam.1.2) :=
  exists_basis_restrictVars_esymmPart_of_fin R n

/-- Proposition 7.8.2(a), "Moreover" (p. 302): if `λ ∉ Par_n`, i.e. `ℓ(λ) > n`, then
`r_n(m_λ) = 0` and `r_n(e_{λ'}) = 0`. -/
@[enumerative_combinatorics "prop_7_8_2a5"]
theorem restrictVars_monomialSymm_eq_zero (n : ℕ) {k : ℕ} (lam : k.Partition)
    (hlam : ¬ lam.parts.card ≤ n) :
    restrictVars R n (monomialSymm R lam) = 0 ∧
      restrictVars R n (esymmPartFun R (partitionConjugate lam)) = 0 := by
  have h : n < lam.parts.card := by omega
  refine ⟨?_, ?_⟩
  · rw [restrictVars_monomialSymm]
    ext d
    rw [MvPolynomial.coeff_coe, coeff_msymm, map_zero, if_neg]
    intro hd
    have := congrArg Multiset.card hd
    simp only [Multiset.card_map, Finset.card_val] at this
    have := (Finset.card_le_univ d.support).trans (Fintype.card_fin n).le
    omega
  · have hmem := card_parts_mem_partitionConjugate lam (by omega)
    have hdvd : esymmFun R lam.parts.card ∣ esymmPartFun R (partitionConjugate lam) :=
      Multiset.dvd_prod (Multiset.mem_map_of_mem _ hmem)
    obtain ⟨c, hc⟩ := map_dvd (restrictVars R n) hdvd
    rw [hc, restrictVars_esymmFun_eq_zero R n h, zero_mul]

end EnumerativeCombinatorics
