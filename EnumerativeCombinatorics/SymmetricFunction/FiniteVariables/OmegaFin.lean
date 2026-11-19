/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.RestrictVars
public import EnumerativeCombinatorics.Partition.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.OmegaFinPowerSum

/-!
# The involution `ω` in finitely many variables (Section 7.8)

Proposition 7.8.2(b) of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 302,
for the map `ω_n = omegaFin R n` of the symmetric polynomials `Λ_n` in `n` variables:

* `ω_n(e_λ) = h_λ` whenever `λ' ∈ Par_n` (all parts of `λ` at most `n`), so that `omegaFin` is
  the book's linear map `ω_n`;
* `ω_n` is an algebra automorphism and an involution;
* `ω_n(p_λ) = ε_λ p_λ` whenever `λ' ∈ Par_n`.

The book identifies `f ∈ Λ` with its image `r_n(f) ∈ Λ_n`: here `e_λ`, `h_λ`, `p_λ` in `Λ_n` are
the elements of `symmetricSubalgebra (Fin n) R` whose images in `MvPowerSeries (Fin n) R` are
`restrictVars R n` of `esymmPartFun R λ`, `hsymmPartFun R λ`, `psumPartFun R λ`. The book works
over `ℚ`; all three statements hold over every commutative ring `R`.

`ω_n` is the algebra endomorphism of `Λ_n` defined by `ω_n(e_k) = h_k` for `1 ≤ k ≤ n`. From the
relation `∑_{i=0}^k (-1)^i e_i h_{k-i} = 0` (`k ≥ 1`), which is symmetric in `e` and `h`,
induction on `k` gives `ω_n(h_k) = e_k` for `k ≤ n`; hence `ω_n ∘ ω_n` fixes the generators
`e_1, …, e_n` of `Λ_n` and is the identity.

## Main results

* `EnumerativeCombinatorics.omegaFin_esymm`: `ω_n(e_k) = h_k` for `1 ≤ k ≤ n`.
* `EnumerativeCombinatorics.omegaFin_hsymm`: `ω_n(h_k) = e_k` for `k ≤ n`.
* `EnumerativeCombinatorics.omegaFin_esymmPart_eq`: `ω_n(e_λ) = h_λ` when every part of `λ` is at
  most `n`.
* `EnumerativeCombinatorics.omegaFin_comp_omegaFin`: `ω_n ∘ ω_n = id`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Finset

variable (R : Type*) [CommRing R]

/-- The generator `X i` of `R[X_0, …, X_{n-1}]` corresponds to `e_{i+1}` under Mathlib's
fundamental theorem `esymmAlgEquiv`. -/
theorem esymmAlgEquiv_X (n : ℕ) (i : Fin n) :
    esymmAlgEquiv (Fin n) R (Fintype.card_fin n) (X i) =
      ⟨esymm (Fin n) R (i + 1), (mem_symmetricSubalgebra _).2 (esymm_isSymmetric _ _ _)⟩ := by
  apply Subtype.ext
  change (esymmAlgHom (Fin n) R n (X i) : MvPolynomial (Fin n) R) = _
  rw [esymmAlgHom_apply, aeval_X]

/-- `ω_n(e_k) = h_k` for `1 ≤ k ≤ n`. -/
theorem omegaFin_esymm (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    omegaFin R n ⟨esymm (Fin n) R k, (mem_symmetricSubalgebra _).2 (esymm_isSymmetric _ _ _)⟩ =
      ⟨hsymm (Fin n) R k, (mem_symmetricSubalgebra _).2 (hsymm_isSymmetric _ _ _)⟩ := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have := esymmAlgEquiv_X R n ⟨i, by omega⟩
  simp only at this
  rw [← this, omegaFin, AlgHom.comp_apply]
  change aeval _ ((esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm
    (esymmAlgEquiv (Fin n) R (Fintype.card_fin n) (X _))) = _
  rw [AlgEquiv.symm_apply_apply, aeval_X]

/-- `ω_n(h_k) = e_k` for `k ≤ n`. -/
theorem omegaFin_hsymm (n : ℕ) {k : ℕ} (hkn : k ≤ n) :
    omegaFin R n ⟨hsymm (Fin n) R k, (mem_symmetricSubalgebra _).2 (hsymm_isSymmetric _ _ _)⟩ =
      ⟨esymm (Fin n) R k, (mem_symmetricSubalgebra _).2 (esymm_isSymmetric _ _ _)⟩ := by
  set E : ℕ → symmetricSubalgebra (Fin n) R := fun k =>
    ⟨esymm (Fin n) R k, (mem_symmetricSubalgebra _).2 (esymm_isSymmetric _ _ _)⟩ with hE
  set H : ℕ → symmetricSubalgebra (Fin n) R := fun k =>
    ⟨hsymm (Fin n) R k, (mem_symmetricSubalgebra _).2 (hsymm_isSymmetric _ _ _)⟩ with hH
  change omegaFin R n (H k) = E k
  have hE0 : E 0 = 1 := Subtype.ext (by simp [E])
  have hH0 : H 0 = 1 := Subtype.ext (by simp [H])
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hE0, hH0, map_one]
  have hrel : ∑ i ∈ range (k + 1), (-1) ^ i * E i * H (k - i) = 0 := by
    apply Subtype.ext
    simpa [E, H] using sum_range_neg_one_pow_mul_esymm_mul_hsymm (σ := Fin n) R hk
  have hdual : ∑ i ∈ range (k + 1), (-1) ^ i * H i * E (k - i) = 0 := by
    apply Subtype.ext
    simpa [E, H] using sum_range_neg_one_pow_mul_hsymm_mul_esymm (σ := Fin n) R hk
  have hω := congrArg (omegaFin R n) hrel
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero] at hω
  rw [sum_range_succ'] at hω hdual
  have hsum : ∑ i ∈ range k, (-1) ^ (i + 1) * omegaFin R n (E (i + 1)) *
      omegaFin R n (H (k - (i + 1))) =
        ∑ i ∈ range k, (-1) ^ (i + 1) * H (i + 1) * E (k - (i + 1)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show omegaFin R n (E (i + 1)) = H (i + 1) from omegaFin_esymm R n (by omega) (by omega),
      ih (k - (i + 1)) (by omega) (by omega)]
  rw [hE0, map_one, pow_zero, one_mul, one_mul, Nat.sub_zero] at hω
  rw [hH0, pow_zero, one_mul, one_mul, Nat.sub_zero] at hdual
  linear_combination hω - hdual - hsum

/-- If `λ'` has at most `n` parts, every part of `λ` is at most `n`. -/
theorem le_of_mem_parts_of_card_parts_partitionConjugate_le {k n : ℕ} {lam : k.Partition}
    (h : (partitionConjugate lam).parts.card ≤ n) {a : ℕ} (ha : a ∈ lam.parts) : a ≤ n := by
  have := (card_parts_le_iff_partitionConjugate (partitionConjugate lam) n).1 h
  rw [partitionConjugate_partitionConjugate] at this
  exact this a ha

/-- `ω_n(e_λ) = h_λ` when every part of `λ` is at most `n`. -/
theorem omegaFin_esymmPart_eq (n : ℕ) {k : ℕ} (lam : k.Partition)
    (hlam : ∀ a ∈ lam.parts, a ≤ n) (x : symmetricSubalgebra (Fin n) R)
    (hx : (x : MvPolynomial (Fin n) R) = esymmPart (Fin n) R lam) :
    (omegaFin R n x : MvPolynomial (Fin n) R) = hsymmPart (Fin n) R lam := by
  have hxE : x = (lam.parts.map fun a => (⟨esymm (Fin n) R a,
      (mem_symmetricSubalgebra _).2 (esymm_isSymmetric _ _ _)⟩ :
        symmetricSubalgebra (Fin n) R)).prod := by
    apply Subtype.ext
    rw [hx, esymmPart, ← Subalgebra.val_apply, map_multiset_prod, Multiset.map_map]
    rfl
  rw [hxE, map_multiset_prod, Multiset.map_map, ← Subalgebra.val_apply, map_multiset_prod,
    Multiset.map_map, hsymmPart]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  simp only [Function.comp_apply]
  rw [omegaFin_esymm R n (lam.parts_pos ha) (hlam a ha)]
  rfl

/-- `ω_n` is an involution: `ω_n ∘ ω_n = id`. -/
theorem omegaFin_comp_omegaFin (n : ℕ) :
    (omegaFin R n).comp (omegaFin R n) = AlgHom.id R (symmetricSubalgebra (Fin n) R) := by
  set φ := esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  have h : ((omegaFin R n).comp (omegaFin R n)).comp φ.toAlgHom =
      (AlgHom.id R (symmetricSubalgebra (Fin n) R)).comp φ.toAlgHom := by
    refine MvPolynomial.algHom_ext fun i => ?_
    change omegaFin R n (omegaFin R n (φ (X i))) = φ (X i)
    rw [esymmAlgEquiv_X, omegaFin_esymm R n (k := i + 1) (by omega) i.2,
      omegaFin_hsymm R n (k := i + 1) i.2]
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := φ.surjective x
  exact DFunLike.congr_fun h y

/-- `ω_n` is bijective. -/
theorem bijective_omegaFin (n : ℕ) : Function.Bijective (omegaFin R n) :=
  Function.Involutive.bijective fun x => DFunLike.congr_fun (omegaFin_comp_omegaFin R n) x

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPolynomial

variable (R : Type*) [CommRing R]

/-- Proposition 7.8.2(b), first claim (p. 302): if `λ' ∈ Par_n`, i.e. every part of `λ` is at
most `n`, then `ω_n(e_λ) = h_λ` in `Λ_n`, where `e_λ` and `h_λ` stand for their images
`r_n(e_λ)`, `r_n(h_λ)` in `n` variables: for every `x ∈ Λ_n` whose image in
`MvPowerSeries (Fin n) R` is `r_n(e_λ)`, the image of `ω_n(x)` is `r_n(h_λ)`. -/
@[enumerative_combinatorics "prop_7_8_2b1"]
theorem omegaFin_esymmPart (n : ℕ) {k : ℕ} (lam : k.Partition)
    (hlam : (partitionConjugate lam).parts.card ≤ n) (x : symmetricSubalgebra (Fin n) R)
    (hx : ((x : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
      restrictVars R n (esymmPartFun R lam)) :
    ((omegaFin R n x : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
      restrictVars R n (hsymmPartFun R lam) := by
  rw [restrictVars_hsymmPartFun, omegaFin_esymmPart_eq R n lam
    (fun _ ha => le_of_mem_parts_of_card_parts_partitionConjugate_le hlam ha) x
    (coe_injective _ _ (hx.trans (restrictVars_esymmPartFun R n lam)))]

/-- Proposition 7.8.2(b), second claim (p. 302): `ω_n` is an algebra automorphism of `Λ_n`
(a bijective algebra endomorphism) and an involution, `ω_n ∘ ω_n = id`. -/
@[enumerative_combinatorics "prop_7_8_2b2"]
theorem bijective_omegaFin_and_comp_self (n : ℕ) :
    Function.Bijective (omegaFin R n) ∧
      (omegaFin R n).comp (omegaFin R n) = AlgHom.id R (symmetricSubalgebra (Fin n) R) :=
  ⟨bijective_omegaFin R n, omegaFin_comp_omegaFin R n⟩

/-- Proposition 7.8.2(b), third claim (p. 302): if `λ' ∈ Par_n`, i.e. every part of `λ` is at
most `n`, then `ω_n(p_λ) = ε_λ p_λ` in `Λ_n`, where `p_λ` stands for its image `r_n(p_λ)` in
`n` variables: for every `x ∈ Λ_n` whose image in `MvPowerSeries (Fin n) R` is `r_n(p_λ)`,
`ω_n(x) = ε_λ x`. -/
@[enumerative_combinatorics "prop_7_8_2b3"]
theorem omegaFin_psumPart (n : ℕ) {k : ℕ} (lam : k.Partition)
    (hlam : (partitionConjugate lam).parts.card ≤ n) (x : symmetricSubalgebra (Fin n) R)
    (hx : ((x : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
      restrictVars R n (psumPartFun R lam)) :
    omegaFin R n x = (partitionSign lam : R) • x := by
  have hparts : ∀ i ∈ lam.parts, i ≤ n := by
    have := (card_parts_le_iff_partitionConjugate (partitionConjugate lam) n).1 hlam
    rwa [partitionConjugate_partitionConjugate] at this
  have hx' : x = (lam.parts.map (psumSymm n)).prod :=
    Subtype.val_injective (coe_injective _ _ (hx.trans (coe_prod_psumSymm R n lam).symm))
  rw [hx']
  exact omegaFin_prod_psumSymm R n lam hparts

end EnumerativeCombinatorics
