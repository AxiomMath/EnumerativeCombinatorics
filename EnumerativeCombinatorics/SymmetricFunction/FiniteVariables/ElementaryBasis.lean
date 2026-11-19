/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic
public import EnumerativeCombinatorics.Partition.Basic
public import EnumerativeCombinatorics.FiniteFieldMatrix.CycleIndicator

/-!
# The elementary basis of the symmetric polynomials in `n` variables

Under `r_n(f) = f(x_1, …, x_n, 0, 0, …)` (`restrictVars`), the elementary symmetric function
`e_k` goes to the elementary symmetric polynomial `e_k(x_1, …, x_n)`, so `r_n(e_λ)` is the
product `e_{λ_1}(x_1, …, x_n) e_{λ_2}(x_1, …, x_n) ⋯`. By the fundamental theorem of symmetric
polynomials (`MvPolynomial.esymmAlgEquiv`), the monomials `e_1^{d_1} ⋯ e_n^{d_n}` form a basis of
`Λ_n`; such a monomial is `r_n(e_λ)` for the partition `λ` with `d_i` parts equal to `i`, and
these `λ` are exactly the partitions whose parts are all at most `n`, i.e. with `ℓ(λ') ≤ n`.

## Main results

* `EnumerativeCombinatorics.coeff_esymm_fin`: the coefficients of `e_k(x_1, …, x_n)`.
* `EnumerativeCombinatorics.restrictVars_esymmPartFun_eq_coe_esymmPart`:
  `r_n(e_λ) = e_λ(x_1, …, x_n)`.
* `EnumerativeCombinatorics.basisEsymmPartFin`, `EnumerativeCombinatorics.coe_basisEsymmPartFin`:
  the basis of `Λ_n` formed by the `e_λ(x_1, …, x_n)`, `λ' ∈ Par_n`.
* `EnumerativeCombinatorics.exists_basis_restrictVars_esymmPart_of_fin`: the `r_n(e_λ)`,
  `λ' ∈ Par_n`, form a basis of `Λ_n`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Proposition 7.8.2(a)
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Finset

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^d` in `e_k(x_1, …, x_n)` is `1` if `d` is a `0/1` vector of degree `k`,
and `0` otherwise. -/
theorem coeff_esymm_fin (n k : ℕ) (d : Fin n →₀ ℕ) :
    coeff d (esymm (Fin n) R k) = if d.degree = k ∧ ∀ i, d i ≤ 1 then 1 else 0 := by
  classical
  have hind : ∀ t : Finset (Fin n), ∀ j, (∑ i ∈ t, Finsupp.single i 1 : Fin n →₀ ℕ) j =
      if j ∈ t then 1 else 0 := by
    intro t j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hiff : ∀ t : Finset (Fin n), (∑ i ∈ t, Finsupp.single i 1 : Fin n →₀ ℕ) = d ↔
      (∀ i, d i ≤ 1) ∧ t = d.support := by
    intro t
    simp only [Finsupp.ext_iff, hind, Finset.ext_iff, Finsupp.mem_support_iff]
    grind
  rw [esymm_eq_sum_monomial, coeff_sum]
  simp_rw [coeff_monomial, hiff]
  by_cases h1 : ∀ i, d i ≤ 1
  · have hdeg : d.degree = d.support.card := by
      rw [Finsupp.degree, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := h1 i
      rw [Finsupp.mem_support_iff] at hi
      omega
    simp [h1, hdeg]
  · simp [h1]

/-- `r_n(e_k) = e_k(x_1, …, x_n)`. -/
theorem restrictVars_esymmFun_eq_coe_esymm (n k : ℕ) :
    restrictVars R n (esymmFun R k) = (esymm (Fin n) R k : MvPowerSeries (Fin n) R) := by
  classical
  ext d
  rw [restrictVars, MvPowerSeries.coeff_killCompl, coeff_coe, coeff_esymm_fin]
  have hdeg : (Finsupp.embDomain Fin.valEmbedding d).degree = d.degree := by
    change ∑ i ∈ _, _ = ∑ i ∈ _, _
    rw [Finsupp.support_embDomain, Finset.sum_map]
    simp only [Finsupp.embDomain_apply_self]
  have hle : (∀ i, (Finsupp.embDomain Fin.valEmbedding d) i ≤ 1) ↔ ∀ i, d i ≤ 1 := by
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · simpa only [Finsupp.embDomain_apply_self] using h (Fin.valEmbedding i)
    by_cases hi : i ∈ Set.range (Fin.valEmbedding (n := n))
    · obtain ⟨j, rfl⟩ := hi
      simpa only [Finsupp.embDomain_apply_self] using h j
    · simp [Finsupp.embDomain_of_notMem_range _ _ _ hi]
  simp only [esymmFun, MvPowerSeries.coeff_apply]
  rw [hdeg]
  exact if_congr (and_congr Iff.rfl hle) rfl rfl

/-- `r_n(e_λ) = e_λ(x_1, …, x_n)`. -/
theorem restrictVars_esymmPartFun_eq_coe_esymmPart (n : ℕ) {k : ℕ} (μ : k.Partition) :
    restrictVars R n (esymmPartFun R μ) =
      (esymmPart (Fin n) R μ : MvPowerSeries (Fin n) R) := by
  rw [esymmPartFun, esymmPart, map_multiset_prod, Multiset.map_map,
    show ((Multiset.map (esymm (Fin n) R) μ.parts).prod : MvPowerSeries (Fin n) R) =
      coeToMvPowerSeries.ringHom (Multiset.map (esymm (Fin n) R) μ.parts).prod from rfl,
    map_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun j _ => ?_)
  simp only [Function.comp_apply, restrictVars_esymmFun_eq_coe_esymm]
  rfl

/-- A multiset of integers in `[1, n]` is the sum of its multiplicities times the singletons. -/
theorem sum_count_nsmul_singleton_fin {n : ℕ} {s : Multiset ℕ}
    (hs : ∀ i ∈ s, 0 < i ∧ i ≤ n) :
    ∑ j : Fin n, s.count ((j : ℕ) + 1) • ({(j : ℕ) + 1} : Multiset ℕ) = s := by
  classical
  ext a
  rw [Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases ha : 0 < a ∧ a ≤ n
  · rw [Finset.sum_eq_single (⟨a - 1, by omega⟩ : Fin n)]
    · simp only
      rw [if_pos (by omega), Nat.sub_add_cancel ha.1, mul_one]
    · intro j _ hj
      rw [if_neg, mul_zero]
      intro h
      exact hj (Fin.ext (by simp only; omega))
    · simp
  · rw [Multiset.count_eq_zero_of_notMem fun h => ha (hs a h)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (by omega), mul_zero]

/-- Every element of `∑ⱼ d_j • {j + 1}` lies in `[1, n]`. -/
theorem pos_and_le_of_mem_sum_nsmul_singleton_fin {n : ℕ} (d : Fin n → ℕ) {i : ℕ}
    (hi : i ∈ ∑ j : Fin n, d j • ({(j : ℕ) + 1} : Multiset ℕ)) : 0 < i ∧ i ≤ n := by
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp hi
  rw [Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hj)]
  omega

/-- Exponent vectors `d` of monomials in `n` variables correspond to partitions `λ` with every
part at most `n`: `λ` has `d i` parts equal to `i + 1`. -/
noncomputable def finsuppEquivParConjugateCardLE (n : ℕ) :
    (Fin n →₀ ℕ) ≃ {lam : Par // (partitionConjugate lam.2).parts.card ≤ n} where
  toFun d := ⟨⟨∑ i : Fin n, d i * ((i : ℕ) + 1),
      ⟨∑ i : Fin n, d i • ({(i : ℕ) + 1} : Multiset ℕ), fun hi =>
        (pos_and_le_of_mem_sum_nsmul_singleton_fin d hi).1,
        by simp [Multiset.sum_sum, Multiset.sum_nsmul]⟩⟩,
    (card_parts_le_iff_partitionConjugate _ n).mpr <| by
      rw [partitionConjugate_partitionConjugate]
      exact fun _ hi => (pos_and_le_of_mem_sum_nsmul_singleton_fin d hi).2⟩
  invFun lam := Finsupp.equivFunOnFinite.symm fun i => lam.1.2.parts.count ((i : ℕ) + 1)
  left_inv d := by
    classical
    ext i
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, Multiset.count_sum']
    simp only [Multiset.count_nsmul, Multiset.count_singleton, add_left_inj, Fin.val_inj,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  right_inv := fun ⟨⟨_, μ⟩, hμ⟩ => Subtype.ext <| par_ext <|
    sum_count_nsmul_singleton_fin fun _ hi =>
      ⟨μ.parts_pos hi, by
        rw [card_parts_le_iff_partitionConjugate, partitionConjugate_partitionConjugate] at hμ
        exact hμ _ hi⟩

/-- The inverse of `finsuppEquivParConjugateCardLE n` sends `λ` to the function `i ↦ m_{i+1}(λ)`,
the multiplicity of `i + 1` as a part of `λ`. -/
@[simp]
theorem finsuppEquivParConjugateCardLE_symm_apply (n : ℕ)
    (lam : {lam : Par // (partitionConjugate lam.2).parts.card ≤ n}) (i : Fin n) :
    (finsuppEquivParConjugateCardLE n).symm lam i = lam.1.2.parts.count ((i : ℕ) + 1) :=
  rfl

/-- If every part of `λ` is at most `n`, then `e_λ(x_1, …, x_n) = ∏ᵢ e_{i+1}^{m_{i+1}(λ)}`, where
`m_j(λ)` is the number of parts of `λ` equal to `j`. -/
theorem esymmPart_eq_prod_esymm_pow_count (n : ℕ) {k : ℕ} (μ : k.Partition)
    (hμ : ∀ i ∈ μ.parts, i ≤ n) :
    esymmPart (Fin n) R μ =
      ∏ i : Fin n, esymm (Fin n) R ((i : ℕ) + 1) ^ μ.parts.count ((i : ℕ) + 1) := by
  classical
  have hinj : Set.InjOn (fun i : Fin n => (i : ℕ) + 1) (Finset.univ : Finset (Fin n)) :=
    fun a _ b _ h => Fin.ext (by simpa using h)
  rw [esymmPart, Finset.prod_multiset_map_count,
    ← Finset.prod_image (f := fun m => esymm (Fin n) R m ^ μ.parts.count m) hinj]
  refine Finset.prod_subset (fun m hm => ?_) fun m _ hm => ?_
  · rw [Multiset.mem_toFinset] at hm
    have h1 := μ.parts_pos hm
    have h2 := hμ m hm
    exact Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
  · rw [Multiset.mem_toFinset] at hm
    rw [Multiset.count_eq_zero_of_notMem hm, pow_zero]

/-- The basis of `Λ_n` formed by the `e_λ(x_1, …, x_n)` with every part of `λ` at most `n`: the
image of the monomial basis under the fundamental theorem `MvPolynomial.esymmAlgEquiv`. -/
noncomputable def basisEsymmPartFin (n : ℕ) :
    Module.Basis {lam : Par // (partitionConjugate lam.2).parts.card ≤ n} R
      (symmetricSubalgebra (Fin n) R) :=
  ((basisMonomials (Fin n) R).map
    (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).toLinearEquiv).reindex
      (finsuppEquivParConjugateCardLE n)

/-- The basis vector of `basisEsymmPartFin R n` indexed by `λ` is `e_λ(x_1, …, x_n)`. -/
theorem coe_basisEsymmPartFin (n : ℕ)
    (lam : {lam : Par // (partitionConjugate lam.2).parts.card ≤ n}) :
    (basisEsymmPartFin R n lam : MvPolynomial (Fin n) R) = esymmPart (Fin n) R lam.1.2 := by
  have hlam := lam.2
  rw [card_parts_le_iff_partitionConjugate, partitionConjugate_partitionConjugate] at hlam
  rw [esymmPart_eq_prod_esymm_pow_count R n lam.1.2 hlam]
  simp only [basisEsymmPartFin, Module.Basis.reindex_apply, Module.Basis.map_apply,
    coe_basisMonomials, AlgEquiv.toLinearEquiv_apply, esymmAlgEquiv_apply, esymmAlgHom,
    aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp

/-- The `r_n(e_λ)` for `λ' ∈ Par_n` (every part of `λ` at most `n`) form a basis of `Λ_n`. -/
theorem exists_basis_restrictVars_esymmPart_of_fin (n : ℕ) :
    ∃ b : Module.Basis {lam : Par // (partitionConjugate lam.2).parts.card ≤ n} R
        (MvPolynomial.symmetricSubalgebra (Fin n) R),
      ∀ lam, ((b lam : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
        restrictVars R n (esymmPartFun R lam.1.2) :=
  ⟨basisEsymmPartFin R n, fun lam => by
    rw [coe_basisEsymmPartFin, restrictVars_esymmPartFun_eq_coe_esymmPart]⟩

end EnumerativeCombinatorics
