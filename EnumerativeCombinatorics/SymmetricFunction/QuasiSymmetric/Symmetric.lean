/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Basic
public import EnumerativeCombinatorics.YoungTableau.SkewTableau
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.MonomialBasis
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.MonomialBasis

/-!
# Symmetric functions among the quasisymmetric functions (Section 7.19)

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 358.
For a partition `λ ⊢ n`, the monomial symmetric function `m_λ` is the sum of the monomial
quasisymmetric functions `M_α` over the compositions `α` of `n` whose parts are a rearrangement
of the parts of `λ`. Coefficientwise: the sequence of nonzero exponents of a monomial `x^d`,
read in increasing order of the variables, is a composition of `n` exactly when the multiset of
nonzero exponents is that of a partition of `n`, and then it is the unique such composition.

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 357-358.
A homogeneous quasisymmetric function `f = ∑_α c_α M_α` of degree `n` is symmetric if and only if
`c_α = c_β` whenever the compositions `α` and `β` have the same multiset of parts
(Proposition 7.19.2).

If `α` and `β` have the same multiset of parts, some permutation of the variables carries the
monomial `x_1^{α_1} ⋯ x_k^{α_k}` to `x_1^{β_1} ⋯ x_k^{β_k}`, and `c_α`, `c_β` are the
coefficients of these monomials; this gives one direction. Conversely, the coefficient of `x^d`
in `f` is `c_α` for the composition `α` of nonzero exponents of `x^d`, so under the hypothesis it
depends only on the multiset of nonzero exponents of `d`, which a permutation of the variables
does not change.

## Main results

* `EnumerativeCombinatorics.coe_expSeq`: the multiset of entries of `expSeq d` is
  `expMultiset d`.
* `EnumerativeCombinatorics.exists_composition_blocks_eq`: a list of positive integers
  summing to `n` is the list of parts of a composition of `n`.

* `EnumerativeCombinatorics.exists_perm_compExponent_eq`: a permutation of the variables
  carrying `x^α` to `x^β` when `α` and `β` have the same multiset of parts.
* `EnumerativeCombinatorics.coeff_embDomain_sum_smul_monomialQSym`: under the hypothesis of
  Proposition 7.19.2, permuting the variables does not change the coefficients of
  `∑_α c_α M_α`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

/-- The entries of `expSeq d`, as a multiset, are the nonzero exponents `expMultiset d`. -/
theorem coe_expSeq (d : ℕ →₀ ℕ) : (expSeq d : Multiset ℕ) = expMultiset d := by
  rw [expSeq, expMultiset, ← Multiset.map_coe, Finset.sort_eq]

/-- A list of positive integers summing to `n` is the list of parts of a composition of `n`. -/
theorem exists_composition_blocks_eq {n : ℕ} {l : List ℕ} (hpos : ∀ i ∈ l, 0 < i)
    (hsum : l.sum = n) : ∃ α : Composition n, α.blocks = l :=
  ⟨⟨l, fun hi => hpos _ hi, hsum⟩, rfl⟩

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries Finset

/-- If the compositions `α` and `β` have the same multiset of parts, some permutation `σ` of the
variables carries `x_1^{α_1} ⋯ x_k^{α_k}` to `x_1^{β_1} ⋯ x_k^{β_k}`. -/
theorem exists_perm_compExponent_eq {n : ℕ} {α β : Composition n}
    (h : (α.blocks : Multiset ℕ) = β.blocks) :
    ∃ σ : Equiv.Perm ℕ, ∀ i, compExponent β (σ i) = compExponent α i := by
  have H : α.blocks.Perm β.blocks := Multiset.coe_eq_coe.1 h
  have hlen : α.blocks.length = β.blocks.length := H.length_eq
  let σ : Equiv.Perm ℕ :=
    { toFun := fun i => if hi : i < α.blocks.length then (H.idxBij ⟨i, hi⟩ : ℕ) else i
      invFun := fun j => if hj : j < β.blocks.length then (H.symm.idxBij ⟨j, hj⟩ : ℕ) else j
      left_inv := fun i => by
        by_cases hi : i < α.blocks.length
        · simp only [dif_pos hi, Fin.is_lt, dif_pos, Fin.eta, H.idxBij_symm_idxBij]
        · simp only [dif_neg hi, hlen ▸ hi, not_false_eq_true, dif_neg]
      right_inv := fun j => by
        by_cases hj : j < β.blocks.length
        · simp only [dif_pos hj, Fin.is_lt, dif_pos, Fin.eta, H.symm.idxBij_symm_idxBij]
        · have hj' : ¬ j < α.blocks.length := by rwa [hlen]
          simp only [dif_neg hj, dif_neg hj'] }
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : i < α.blocks.length
  · have hσ : σ i = (H.idxBij ⟨i, hi⟩ : ℕ) := dif_pos hi
    rw [hσ, compExponent_apply, compExponent_apply, dif_pos (H.idxBij ⟨i, hi⟩).2, dif_pos hi]
    exact H.getElem_idxBij_eq_getElem ⟨i, hi⟩
  · have hσ : σ i = i := dif_neg hi
    have hi' : ¬ i < β.length := by rwa [Composition.length, ← hlen]
    rw [hσ, compExponent_apply, compExponent_apply, dif_neg hi', dif_neg hi]

/-- Renaming the variables by `σ` and then by `σ⁻¹` gives back the original exponent vector. -/
theorem embDomain_embDomain_symm (σ : Equiv.Perm ℕ) (e : ℕ →₀ ℕ) :
    Finsupp.embDomain σ.toEmbedding (Finsupp.embDomain σ.symm.toEmbedding e) = e := by
  ext j
  simp [Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_equiv_apply]

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^d` in `∑_α c_α M_α` is `c_α` for the composition `α` of nonzero
exponents of `x^d` when `|d| = n`, and `0` otherwise. -/
theorem coeff_sum_smul_monomialQSym {n : ℕ} (c : Composition n → R) (d : ℕ →₀ ℕ) :
    coeff d (∑ α, c α • monomialQSym R α) =
      if hd : d.degree = n then c (compOfExpSeq d hd) else 0 := by
  classical
  simp only [map_sum, map_smul, smul_eq_mul, coeff_monomialQSym]
  split_ifs with hd
  · rw [Finset.sum_eq_single (compOfExpSeq d hd)]
    · rw [if_pos (blocks_compOfExpSeq d hd).symm, mul_one]
    · intro α _ hα
      rw [if_neg, mul_zero]
      intro h
      exact hα (Composition.ext (by rw [← h, blocks_compOfExpSeq]))
    · simp
  · refine Finset.sum_eq_zero fun α _ => ?_
    rw [if_neg, mul_zero]
    intro h
    apply hd
    rw [← sum_expSeq, h, α.blocks_sum]

/-- If `c_α = c_β` whenever `α` and `β` have the same multiset of parts, then permuting the
variables does not change the coefficients of `∑_α c_α M_α`. -/
theorem coeff_embDomain_sum_smul_monomialQSym {n : ℕ} {c : Composition n → R}
    (h : ∀ α β : Composition n, (α.blocks : Multiset ℕ) = β.blocks → c α = c β)
    (σ : Equiv.Perm ℕ) (d : ℕ →₀ ℕ) :
    coeff (Finsupp.embDomain σ.toEmbedding d) (∑ α, c α • monomialQSym R α) =
      coeff d (∑ α, c α • monomialQSym R α) := by
  have hm : expMultiset (Finsupp.embDomain σ.toEmbedding d) = expMultiset d :=
    expMultiset_embDomain σ.toEmbedding d
  have hdeg : (Finsupp.embDomain σ.toEmbedding d).degree = d.degree := by
    rw [degree_eq_sum_expMultiset, degree_eq_sum_expMultiset, hm]
  rw [coeff_sum_smul_monomialQSym, coeff_sum_smul_monomialQSym]
  by_cases hd : d.degree = n
  · rw [dif_pos (hdeg.trans hd), dif_pos hd]
    apply h
    rw [blocks_compOfExpSeq, blocks_compOfExpSeq, coe_expSeq, coe_expSeq, hm]
  · rw [dif_neg (hdeg ▸ hd), dif_neg hd]

end EnumerativeCombinatorics
