/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.MatrixCount
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.KernelProduct
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.DualKernelProduct

/-!
# Sections 7.4-7.5: the Cauchy kernels

Proposition 7.4.3 ((7.4), (7.5), p. 292) and Proposition 7.5.3 ((7.9), (7.10), p. 296) of
Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999): the expansions of the dual Cauchy
kernel `∏_{i,j} (1 + x_i y_j)` and of the Cauchy kernel `∏_{i,j} (1 - x_i y_j)⁻¹` in the bases
`m_λ(x) m_μ(y)`, `m_λ(x) e_λ(y)` and `m_λ(x) h_λ(y)`.

The two kernels are the coefficientwise constants `dualCauchyKernel R` and `cauchyKernel R` of
`EnumerativeCombinatorics.Definitions` in `MvPowerSeries (ℕ ⊕ ℕ) R`, with
`x_i = X (Sum.inl (i - 1))` and `y_j = X (Sum.inr (j - 1))`. Infinite products and sums converge
coefficientwise (`MvPowerSeries.WithPiTopology`), for any topology on the coefficients: every
coefficient of the partial products and partial sums is eventually constant.

Three lemmas serve the proofs: the coefficients of `f(x) g(y)`, and the invariance of
`M_{ab}` and `N_{ab}` under rearranging the exponents `a` and `b`. The finite-product and
convergence lemmas behind them are in
`EnumerativeCombinatorics.SymmetricFunction.Cauchy.DualKernelProduct` and
`EnumerativeCombinatorics.SymmetricFunction.Cauchy.KernelProduct`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

section TwoAlphabets

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^a y^b` in `f(x) g(y)` is the coefficient of `x^a` in `f` times the
coefficient of `y^b` in `g`; the exponent `d` of `MvPowerSeries (ℕ ⊕ ℕ) R` splits as
`(a, b) = sumFinsuppEquivProdFinsupp d`. -/
@[enumerative_combinatorics "lem_7_4_p292_coeff_xVars_mul_yVars"]
theorem coeff_xVars_mul_yVars (f g : MvPowerSeries ℕ R) (d : ℕ ⊕ ℕ →₀ ℕ) :
    coeff d (xVars R f * yVars R g) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 f *
        coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 g := by
  open Finsupp in
  classical
  set a := (sumFinsuppEquivProdFinsupp d).1
  set b := (sumFinsuppEquivProdFinsupp d).2
  have hd : mapDomain Sum.inl a + mapDomain Sum.inr b = d := by
    ext (i | i)
    · simp [a, mapDomain_apply Sum.inl_injective, mapDomain_of_notMem_range]
    · simp [b, mapDomain_apply Sum.inr_injective, mapDomain_of_notMem_range]
  rw [coeff_mul, Finset.sum_eq_single (mapDomain Sum.inl a, mapDomain Sum.inr b)]
  · rw [coeff_mapDomain_inl_xVars, coeff_mapDomain_inr_yVars]
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    by_cases hp : p ∈ Set.range (mapDomain (Sum.inl : ℕ → ℕ ⊕ ℕ))
    · by_cases hq : q ∈ Set.range (mapDomain (Sum.inr : ℕ → ℕ ⊕ ℕ))
      · exfalso
        obtain ⟨a', rfl⟩ := hp
        obtain ⟨b', rfl⟩ := hq
        apply hne
        have h1 : a' = a := by
          ext i
          have := congrArg (fun e => e (Sum.inl i)) hpq
          simpa [a, mapDomain_apply Sum.inl_injective, mapDomain_of_notMem_range] using this
        have h2 : b' = b := by
          ext i
          have := congrArg (fun e => e (Sum.inr i)) hpq
          simpa [b, mapDomain_apply Sum.inr_injective, mapDomain_of_notMem_range] using this
        rw [h1, h2]
      · rw [show coeff q (yVars R g) = 0 from coeff_rename_eq_zero _ _ hq, mul_zero]
    · rw [show coeff p (xVars R f) = 0 from coeff_rename_eq_zero _ _ hp, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hd) h

end TwoAlphabets

/-- `M_{ab}` depends only on the multisets of nonzero entries of `a` and `b`: if these are the
parts of `λ` and `μ`, then `M_{ab} = M_{λμ}` (permuting the rows and the columns of a
`(0,1)`-matrix). -/
@[enumerative_combinatorics "lem_7_4_p292_zeroOneMatrixCount_perm"]
theorem zeroOneMatrixCount_eq_of_expMultiset_eq_parts {a b : ℕ →₀ ℕ} {m n : ℕ}
    {l : m.Partition} {μ : n.Partition} (ha : expMultiset a = l.parts)
    (hb : expMultiset b = μ.parts) :
    zeroOneMatrixCount a b = zeroOneMatrixCount (partitionExp l) (partitionExp μ) :=
  zeroOneMatrixCount_eq_of_expMultiset_eq (ha.trans (expMultiset_partitionExp l).symm)
    (hb.trans (expMultiset_partitionExp μ).symm)

/-- `N_{ab}` depends only on the multisets of nonzero entries of `a` and `b`: if these are the
parts of `λ` and `μ`, then `N_{ab} = N_{λμ}` (permuting the rows and the columns of an
`ℕ`-matrix). -/
@[enumerative_combinatorics "lem_7_5_p296_natMatrixCount_perm"]
theorem natMatrixCount_eq_of_expMultiset_eq_parts {a b : ℕ →₀ ℕ} {m n : ℕ}
    {l : m.Partition} {μ : n.Partition} (ha : expMultiset a = l.parts)
    (hb : expMultiset b = μ.parts) :
    natMatrixCount a b = natMatrixCount (partitionExp l) (partitionExp μ) :=
  natMatrixCount_eq_of_expMultiset_eq (ha.trans (expMultiset_partitionExp l).symm)
    (hb.trans (expMultiset_partitionExp μ).symm)

section DualCauchy

variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- **Proposition 7.4.3, (7.4).** The product `∏_{i,j ≥ 1} (1 + x_i y_j)` converges to the dual
Cauchy kernel, and so does `∑_{λ, μ ∈ Par} M_{λμ} m_λ(x) m_μ(y)`. The factor of the pair
`(i, j)` is `1 + x_{i+1} y_{j+1}` (Lean indices are shifted by one). -/
@[enumerative_combinatorics "prop_7_4_3a"]
theorem hasProd_one_add_and_hasSum_zeroOneMatrixCount_dualCauchyKernel :
    HasProd (fun p : ℕ × ℕ =>
        (1 + X (Sum.inl p.1) * X (Sum.inr p.2) : MvPowerSeries (ℕ ⊕ ℕ) R))
      (dualCauchyKernel R) ∧
    HasSum (fun q : Par × Par =>
        (zeroOneMatrixCount (partitionExp q.1.2) (partitionExp q.2.2) : R) •
          (xVars R (monomialSymm R q.1.2) * yVars R (monomialSymm R q.2.2)))
      (dualCauchyKernel R) := by
  classical
  refine ⟨hasProd_one_add_X_inl_mul_X_inr_dualCauchyKernel R, ?_⟩
  · refine hasSum_of_coeff_eq_sum (fun d =>
      {(⟨_, partitionOfExp (Finsupp.sumFinsuppEquivProdFinsupp d).1 rfl⟩,
        ⟨_, partitionOfExp (Finsupp.sumFinsuppEquivProdFinsupp d).2 rfl⟩)}) ?_ ?_
    · intro d q hq
      rw [coeff_smul, coeff_xVars_mul_yVars, coeff_monomialSymm_eq_ite,
        coeff_monomialSymm_eq_ite]
      split_ifs with h1 h2
      · exact absurd (Finset.mem_singleton.mpr (Prod.ext (par_eq_of_expMultiset_eq_parts h1 rfl)
          (par_eq_of_expMultiset_eq_parts h2 rfl))) hq
      all_goals simp
    · intro d
      simp only [Finset.sum_singleton, coeff_smul, coeff_xVars_mul_yVars,
        coeff_monomialSymm_eq_ite, parts_partitionOfExp, if_true, mul_one]
      rw [coeff_apply, ← zeroOneMatrixCount_eq_of_expMultiset_eq_parts rfl rfl]
      rfl

/-- **Proposition 7.4.3, (7.5).** `∑_{λ ∈ Par} m_λ(x) e_λ(y)` converges to the dual Cauchy
kernel `∏_{i,j} (1 + x_i y_j)`. -/
@[enumerative_combinatorics "prop_7_4_3b"]
theorem hasSum_monomialSymm_mul_esymmPartFun_dualCauchyKernel :
    HasSum (fun l : Par => xVars R (monomialSymm R l.2) * yVars R (esymmPartFun R l.2))
      (dualCauchyKernel R) := by
  classical
  refine hasSum_of_coeff_eq_sum (fun d =>
    {⟨_, partitionOfExp (Finsupp.sumFinsuppEquivProdFinsupp d).1 rfl⟩}) ?_ ?_
  · intro d l hl
    rw [coeff_xVars_mul_yVars, coeff_monomialSymm_eq_ite, if_neg fun h =>
      hl (Finset.mem_singleton.mpr (par_eq_of_expMultiset_eq_parts h rfl)), zero_mul]
  · intro d
    simp only [Finset.sum_singleton, coeff_xVars_mul_yVars, coeff_monomialSymm_eq_ite,
      parts_partitionOfExp, if_true, one_mul]
    rw [esymmPartFun_eq_sum_smul_monomialSymm, map_sum, coeff_apply]
    set a := (Finsupp.sumFinsuppEquivProdFinsupp d).1
    set b := (Finsupp.sumFinsuppEquivProdFinsupp d).2
    change (zeroOneMatrixCount a b : R) = _
    simp only [coeff_smul, coeff_monomialSymm_eq_ite, mul_ite, mul_one, mul_zero]
    by_cases hb : b.degree = a.degree
    · rw [Finset.sum_eq_single (partitionOfExp b hb), parts_partitionOfExp, if_pos rfl,
        ← zeroOneMatrixCount_eq_of_expMultiset_eq_parts rfl rfl]
      · exact fun μ _ hμ => if_neg fun h => hμ (Nat.Partition.ext h.symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, zeroOneMatrixCount_eq_zero_of_degree_ne (Ne.symm hb),
        Nat.cast_zero]
      exact fun μ _ => if_neg fun h => hb (degree_eq_of_expMultiset_eq_parts h)

end DualCauchy

section Cauchy

variable (K : Type*) [Field K] [TopologicalSpace K]

/-- **Proposition 7.5.3, (7.9).** The product `∏_{i,j ≥ 1} (1 - x_i y_j)⁻¹` converges to the
Cauchy kernel, and so does `∑_{λ, μ ∈ Par} N_{λμ} m_λ(x) m_μ(y)`. The factor of the pair
`(i, j)` is `(1 - x_{i+1} y_{j+1})⁻¹`, the inverse in the ring of power series (Lean indices are
shifted by one). -/
@[enumerative_combinatorics "prop_7_5_3a"]
theorem hasProd_inv_one_sub_and_hasSum_natMatrixCount_cauchyKernel :
    HasProd (fun p : ℕ × ℕ =>
        ((1 - X (Sum.inl p.1) * X (Sum.inr p.2))⁻¹ : MvPowerSeries (ℕ ⊕ ℕ) K))
      (cauchyKernel K) ∧
    HasSum (fun q : Par × Par =>
        (natMatrixCount (partitionExp q.1.2) (partitionExp q.2.2) : K) •
          (xVars K (monomialSymm K q.1.2) * yVars K (monomialSymm K q.2.2)))
      (cauchyKernel K) := by
  constructor
  · refine hasProd_of_forall_coeff_prod_eq fun d => ?_
    refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp d).1.support ×ˢ
      (Finsupp.sumFinsuppEquivProdFinsupp d).2.support, fun s hs => ?_⟩
    rw [prod_inv_one_sub_coeff, ncard_supportedNatMatrices_of_subset hs]
    rfl
  · refine hasSum_of_forall_coeff_sum_eq fun d => ?_
    set a := (Finsupp.sumFinsuppEquivProdFinsupp d).1
    set b := (Finsupp.sumFinsuppEquivProdFinsupp d).2
    let q₀ : Par × Par := (⟨a.degree, partitionOfExp a rfl⟩, ⟨b.degree, partitionOfExp b rfl⟩)
    refine ⟨{q₀}, fun s hs => ?_⟩
    rw [map_sum, Finset.sum_eq_single_of_mem q₀ (hs (Finset.mem_singleton_self _))]
    · rw [coeff_smul, coeff_xVars_mul_yVars, coeff_monomialSymm_of_eq rfl,
        coeff_monomialSymm_of_eq rfl, mul_one, mul_one,
        ← natMatrixCount_eq_of_expMultiset_eq_parts (parts_partitionOfExp a rfl).symm
          (parts_partitionOfExp b rfl).symm]
      rfl
    · intro q _ hq
      rw [coeff_smul, coeff_xVars_mul_yVars]
      by_cases ha : expMultiset a = q.1.2.parts
      · have hb : expMultiset b ≠ q.2.2.parts := fun hb => hq (Prod.ext
          (par_eq_of_expMultiset_eq_parts ha rfl) (par_eq_of_expMultiset_eq_parts hb rfl))
        rw [coeff_monomialSymm_of_ne hb, mul_zero, mul_zero]
      · rw [coeff_monomialSymm_of_ne ha, zero_mul, mul_zero]

/-- **Proposition 7.5.3, (7.10).** `∑_{λ ∈ Par} m_λ(x) h_λ(y)` converges to the Cauchy kernel
`∏_{i,j} (1 - x_i y_j)⁻¹`. -/
@[enumerative_combinatorics "prop_7_5_3b"]
theorem hasSum_monomialSymm_mul_hsymmPartFun_cauchyKernel :
    HasSum (fun l : Par => xVars K (monomialSymm K l.2) * yVars K (hsymmPartFun K l.2))
      (cauchyKernel K) := by
  refine hasSum_of_forall_coeff_sum_eq fun d => ?_
  set a := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  set b := (Finsupp.sumFinsuppEquivProdFinsupp d).2
  let l₀ : Par := ⟨a.degree, partitionOfExp a rfl⟩
  refine ⟨{l₀}, fun s hs => ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem l₀ (hs (Finset.mem_singleton_self _))]
  · rw [coeff_xVars_mul_yVars, coeff_monomialSymm_of_eq rfl, one_mul,
      hsymmPartFun_eq_sum_natMatrixCount_smul_monomialSymm, map_sum]
    change _ = (natMatrixCount a b : K)
    by_cases hdeg : b.degree = a.degree
    · let μ : a.degree.Partition := partitionOfExp b hdeg
      rw [Finset.sum_eq_single_of_mem μ (Finset.mem_univ _)]
      · rw [coeff_smul, coeff_monomialSymm_of_eq rfl, mul_one,
          ← natMatrixCount_eq_of_expMultiset_eq_parts (parts_partitionOfExp a rfl).symm
            (parts_partitionOfExp b hdeg).symm]
      · intro ν _ hν
        rw [coeff_smul, coeff_monomialSymm_of_ne, mul_zero]
        intro h
        exact hν (Nat.Partition.ext h.symm)
    · rw [natMatrixCount_eq_zero_of_degree_ne (Ne.symm hdeg), Nat.cast_zero]
      refine Finset.sum_eq_zero fun ν _ => ?_
      rw [coeff_smul, coeff_monomialSymm_of_ne, mul_zero]
      exact fun h => hdeg (degree_eq_of_expMultiset_eq_parts h)
  · intro l _ hl
    rw [coeff_xVars_mul_yVars, coeff_monomialSymm_of_ne, zero_mul]
    exact fun h => hl (par_eq_of_expMultiset_eq_parts h rfl)

end Cauchy

end EnumerativeCombinatorics
