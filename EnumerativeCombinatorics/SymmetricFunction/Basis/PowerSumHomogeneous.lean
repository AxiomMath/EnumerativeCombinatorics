/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basis.FundamentalTheorem
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.Partition.Dominance
public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Power sums lie in `Λⁿ`

Section 7.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 298.
The power sums `p_k` and their products `p_λ` are homogeneous symmetric functions, `p_λ ∈ Λⁿ_R`
for `λ ⊢ n`; and the coordinates of `f ∈ Λⁿ_R` in the monomial basis are its coefficients. With
`EnumerativeCombinatorics.parEquivMultisetPNat` (a partition is the same as a finite multiset of
positive integers), these are the inputs of the basis statements of Corollary 7.7.2.

## Main results

* `EnumerativeCombinatorics.psumFun_eq_monomialSymm`: `p_k = m_{(k)}` for `k ≥ 1`.
* `EnumerativeCombinatorics.psumPartFun_mem_symmetricFunctionsDeg`: `p_λ ∈ Λⁿ_R` for `λ ⊢ n`.
* `EnumerativeCombinatorics.repr_monomialSymm_basis`: the monomial coordinates of `f ∈ Λⁿ_R` are
  its coefficients.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

section Membership

variable (R : Type*) [CommRing R]

/-- For `k ≥ 1`, `p_k = m_{(k)}`: the monomials `x^d` whose only nonzero exponent is `k`. -/
theorem psumFun_eq_monomialSymm {k : ℕ} (hk : k ≠ 0) :
    psumFun R k = monomialSymm R (Nat.Partition.indiscrete k) := by
  classical
  have key : ∀ d : ℕ →₀ ℕ, expMultiset d = {k} ↔ ∃ i, d = Finsupp.single i k := by
    refine fun d => ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, ha0, ha⟩ := Finsupp.card_support_eq_one.1
        (by simpa [expMultiset] using congrArg Multiset.card h)
      have hsupp : d.support = {a} := Finsupp.support_eq_singleton.2 ⟨ha0, ha⟩
      have : ({d a} : Multiset ℕ) = {k} := by
        simpa [expMultiset, hsupp] using h
      exact ⟨a, by rw [ha, Multiset.singleton_inj.1 this]⟩
    · rintro ⟨i, rfl⟩
      simp [expMultiset, hk]
  ext d
  change (if k = 0 then (if d = 0 then (1 : R) else 0) else
      if ∃ i, d = Finsupp.single i k then 1 else 0) =
    if expMultiset d = (Nat.Partition.indiscrete k).parts then 1 else 0
  rw [if_neg hk, Nat.Partition.indiscrete_parts hk]
  exact if_congr (key d).symm rfl rfl

/-- `p_k ∈ Λᵏ_R`. -/
theorem psumFun_mem_symmetricFunctionsDeg (k : ℕ) : psumFun R k ∈ symmetricFunctionsDeg R k := by
  have := symmetricFunctionsDeg_gradedMonoid R
  rcases eq_or_ne k 0 with rfl | hk
  · have h1 : psumFun R 0 = 1 := by
      classical
      ext d
      change (if (0 : ℕ) = 0 then (if d = 0 then (1 : R) else 0) else
        if ∃ i, d = Finsupp.single i 0 then 1 else 0) = _
      rw [if_pos rfl, coeff_one]
    rw [h1]
    exact SetLike.GradedOne.one_mem
  · rw [psumFun_eq_monomialSymm R hk]
    simpa using monomialSymm_mem_symmetricFunctionsDeg R (Nat.Partition.indiscrete k)

/-- A product of power sums `p_{k_1} ⋯ p_{k_r}` lies in `Λ^{k_1 + ⋯ + k_r}_R`. -/
theorem multiset_prod_map_psumFun_mem (s : Multiset ℕ) :
    (s.map (psumFun R)).prod ∈ symmetricFunctionsDeg R s.sum := by
  have := symmetricFunctionsDeg_gradedMonoid R
  induction s using Multiset.induction_on with
  | empty => simpa using SetLike.GradedOne.one_mem (A := symmetricFunctionsDeg R)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact SetLike.GradedMul.mul_mem (psumFun_mem_symmetricFunctionsDeg R a) ih

/-- `p_λ ∈ Λⁿ_R` for `λ ⊢ n`. -/
theorem psumPartFun_mem_symmetricFunctionsDeg {n : ℕ} (lam : n.Partition) :
    psumPartFun R lam ∈ symmetricFunctionsDeg R n := by
  have h := multiset_prod_map_psumFun_mem R lam.parts
  rwa [lam.parts_sum] at h

/-- `Λⁿ_R ⊆ Λ_R`. -/
theorem mem_symmetricFunctions_of_mem_symmetricFunctionsDeg {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R n) : f ∈ symmetricFunctions R :=
  (Submodule.mem_inf.1 hf).1

/-- The degree-`m` component of `f ∈ Λⁿ_R` is `f` if `m = n` and `0` otherwise. -/
theorem homogeneousComponent_of_mem_symmetricFunctionsDeg {n m : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R n) :
    homogeneousComponent m f = if n = m then f else 0 := by
  have hh : f = homogeneousComponent n f := (Submodule.mem_inf.1 hf).2
  split_ifs with hnm
  · exact hnm ▸ hh.symm
  · ext d
    rw [coeff_homogeneousComponent, map_zero]
    split_ifs with hd
    · rw [hh, coeff_homogeneousComponent, if_neg (by omega)]
    · rfl

/-- If `b` is the monomial basis of `Λⁿ_R`, the `b`-coordinate of `f` at `μ` is the coefficient
of `x^μ` in `f`. -/
theorem repr_monomialSymm_basis {n : ℕ} (b : Module.Basis n.Partition R (symmetricFunctionsDeg R n))
    (hb : ∀ μ, (b μ : MvPowerSeries ℕ R) = monomialSymm R μ) (f : symmetricFunctionsDeg R n)
    (μ : n.Partition) : b.repr f μ = coeff (partitionExp μ) (f : MvPowerSeries ℕ R) := by
  have hf : f = ∑ ν, coeff (partitionExp ν) (f : MvPowerSeries ℕ R) • b ν := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb]
    exact eq_sum_coeff_partitionExp_smul_monomialSymm R f.2
  simpa only [b.repr_sum_self] using congrArg (fun g => b.repr g μ) hf

end Membership

end EnumerativeCombinatorics
