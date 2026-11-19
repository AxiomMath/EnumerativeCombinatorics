/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.PlantedForestCount
public import EnumerativeCombinatorics.PowerSeries.Basic

/-!
# The exponential generating function of rooted trees

Let `R(x) = ∑ r(n) xⁿ / n!` be the exponential generating function of rooted trees, where `r(n)`
is the number of rooted trees on `[n]`. This file proves `R(x)^k / k! = ∑ p_k(n) xⁿ / n!`, where
`p_k(n)` counts planted forests with `k` components, the functional equation `R(x) = x e^{R(x)}`,
and that `R(x)` is the compositional inverse of `x e^{-x}`.

## Main results

* `inv_factorial_smul_rootedTreeEGF_pow'`: `R(x)^k / k! = ∑ p_k(n) xⁿ / n!` for every `k`.
* `rootedTreeEGF_eq_X_mul_exp`: `R(x) = x e^{R(x)}`.
* `isCompInverse_rootedTreeEGF`: `x e^{-x}` and `R(x)` are compositional inverses.
* `egf_subst_X_mul_rescale_exp_eq_X`: `∑_{n ≥ 1} n^{n-1} (x e^{-x})ⁿ / n! = x`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999], Proposition 5.3.1
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

/-- There is no rooted tree on the empty set: `r(0) = 0`. -/
theorem numRootedTrees_zero : numRootedTrees 0 = 0 := by
  unfold numRootedTrees numPlantedForests
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ h
  have : #σ.roots ≤ 0 := (Finset.card_le_univ _).trans (by simp)
  omega

section Algebra

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- The `n`-th coefficient of `R(x)` is `r(n) / n!`. -/
theorem coeff_rootedTreeEGF (n : ℕ) :
    coeff n (rootedTreeEGF K) = algebraMap ℚ K (1 / n.factorial) * (numRootedTrees n : K) := by
  simp [rootedTreeEGF, egf]

/-- The constant coefficient of `R(x)` is zero. -/
theorem constantCoeff_rootedTreeEGF : constantCoeff (rootedTreeEGF K) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rootedTreeEGF, numRootedTrees_zero]
  simp

/-- `R(x)` may be substituted into a power series, its constant coefficient being zero. -/
theorem hasSubst_rootedTreeEGF : HasSubst (rootedTreeEGF K) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_rootedTreeEGF K)

/-- `R(x)^k / k! = ∑ p_k(n) xⁿ / n!` for every `k`, including `k = 0`. -/
theorem inv_factorial_smul_rootedTreeEGF_pow' (k : ℕ) :
    (k.factorial : ℚ)⁻¹ • rootedTreeEGF K ^ k = egf fun n => (numPlantedForests k n : K) := by
  induction k with
  | zero =>
    ext n
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, egf, coeff_mk,
      coeff_one, numPlantedForests_zero]
    split_ifs with h <;> simp [h]
  | succ k ih =>
    have h : ((k + 1).factorial : ℚ)⁻¹ • rootedTreeEGF K ^ (k + 1) =
        ((k + 1 : ℕ) : ℚ)⁻¹ • (rootedTreeEGF K * ((k.factorial : ℚ)⁻¹ • rootedTreeEGF K ^ k)) := by
      rw [mul_smul_comm, smul_smul, ← pow_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv]
    rw [h, ih, rootedTreeEGF, egf_mul]
    ext n
    have hrec := congrArg (fun m : ℕ => (m : K))
      (mul_numPlantedForests_eq_sum (k := k + 1) (by omega) n)
    simp only [Nat.cast_mul, Nat.cast_sum, add_tsub_cancel_right] at hrec
    have key : algebraMap ℚ K ((k + 1 : ℕ) : ℚ)⁻¹ * ((k + 1 : ℕ) : K) = 1 := by
      rw [← map_natCast (algebraMap ℚ K), ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
    rw [coeff_smul, egf, coeff_mk, egf, coeff_mk, ← hrec, Algebra.smul_def]
    linear_combination
      (algebraMap ℚ K (1 / n.factorial) * (numPlantedForests (k + 1) n : K)) * key

/-- Proposition 5.3.1, equation (5.40): `R(x)^k / k! = ∑_{n ≥ 0} p_k(n) xⁿ / n!` for `k ≥ 1`
(EC2 p. 23). -/
@[enumerative_combinatorics "prop_5_3_1c"]
theorem inv_factorial_smul_rootedTreeEGF_pow {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℚ)⁻¹ • rootedTreeEGF K ^ k = egf fun n => (numPlantedForests k n : K) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact inv_factorial_smul_rootedTreeEGF_pow' K (j + 1)

/-- Equation (5.42): `R(x) = x P(x)` (EC2 p. 25). -/
@[enumerative_combinatorics "lem_5_3_p25_x_mul"]
theorem rootedTreeEGF_eq_X_mul :
    rootedTreeEGF K = X * egf (fun n => (numAllPlantedForests n : K)) := by
  ext n
  rcases n with _ | n
  · simp [coeff_rootedTreeEGF, numRootedTrees_zero]
  · rw [coeff_succ_X_mul, coeff_rootedTreeEGF, numRootedTrees_eq_mul (by omega),
      add_tsub_cancel_right, egf, coeff_mk, Nat.cast_mul, ← mul_assoc,
      ← map_natCast (algebraMap ℚ K), ← map_mul, Nat.factorial_succ, Nat.cast_mul]
    congr 2
    field_simp

/-- The `n`-th coefficient of `R(x)^d` vanishes when `n < d`. -/
theorem coeff_rootedTreeEGF_pow_eq_zero {n d : ℕ} (h : n < d) :
    coeff n (rootedTreeEGF K ^ d) = 0 := by
  rw [rootedTreeEGF_eq_X_mul, mul_pow, coeff_X_pow_mul', if_neg (by omega)]

/-- Equation (5.42): `P(x) = e^{R(x)}` (EC2 p. 25). -/
@[enumerative_combinatorics "lem_5_3_p25_exp_rooted"]
theorem egf_numAllPlantedForests :
    egf (fun n => (numAllPlantedForests n : K)) = (exp K).subst (rootedTreeEGF K) := by
  ext n
  rw [coeff_subst' (hasSubst_rootedTreeEGF K), finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · have hterm : ∀ d, coeff d (exp K) • coeff n (rootedTreeEGF K ^ d) =
        algebraMap ℚ K (1 / n.factorial) * (numPlantedForests d n : K) := by
      intro d
      have := congrArg (coeff n) (inv_factorial_smul_rootedTreeEGF_pow' K d)
      rw [coeff_smul] at this
      rw [coeff_exp, smul_eq_mul, ← Algebra.smul_def, one_div, this, egf, coeff_mk]
    simp only [hterm, ← mul_sum, egf, coeff_mk, numAllPlantedForests_eq_sum, Nat.cast_sum]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [coe_range, Set.mem_Iio]
    by_contra h
    exact hd (by rw [coeff_rootedTreeEGF_pow_eq_zero K (by omega), smul_zero])

/-- Proposition 5.3.1: `R(x) = x e^{R(x)}` (EC2 p. 23). -/
@[enumerative_combinatorics "prop_5_3_1a"]
theorem rootedTreeEGF_eq_X_mul_exp :
    rootedTreeEGF K = X * (exp K).subst (rootedTreeEGF K) := by
  rw [← egf_numAllPlantedForests, ← rootedTreeEGF_eq_X_mul]

/-- The constant coefficient of `x e^{-x}` is zero. -/
theorem constantCoeff_X_mul_rescale_exp : constantCoeff (X * rescale (-1) (exp K)) = 0 := by
  simp

/-- The coefficient of `x` in `x e^{-x}` is `1`. -/
theorem coeff_one_X_mul_rescale_exp : coeff 1 (X * rescale (-1) (exp K)) = 1 := by
  simp [coeff_succ_X_mul]

/-- Substituting `R(x)` into `x e^{-x}` gives `x`. -/
theorem subst_X_mul_rescale_exp_rootedTreeEGF :
    (X * rescale (-1) (exp K)).subst (rootedTreeEGF K) = X := by
  have hR := hasSubst_rootedTreeEGF K
  have h1 := congrArg (subst (rootedTreeEGF K)) (exp_mul_exp_neg_eq_one (A := K))
  rw [subst_mul hR, ← coe_substAlgHom hR, map_one] at h1
  rw [coe_substAlgHom hR] at h1
  rw [subst_mul hR, subst_X hR]
  nth_rw 1 [rootedTreeEGF_eq_X_mul_exp]
  rw [mul_assoc]
  change X * (subst (rootedTreeEGF K) (exp K) * subst (rootedTreeEGF K) (evalNegHom (exp K))) = X
  rw [h1, mul_one]

/-- Proposition 5.3.1, equation (5.39): `R(x)` is the compositional inverse of
`x e^{-x} = ∑_{n ≥ 0} (-1)ⁿ x^{n+1} / n!` (EC2 p. 23). -/
@[enumerative_combinatorics "prop_5_3_1b"]
theorem isCompInverse_rootedTreeEGF :
    IsCompInverse (X * rescale (-1) (exp K)) (rootedTreeEGF K) := by
  have hu : IsUnit (coeff 1 (X * rescale (-1) (exp K))) := by
    rw [coeff_one_X_mul_rescale_exp]; exact isUnit_one
  have hf := constantCoeff_X_mul_rescale_exp K
  have heq : rootedTreeEGF K = (X * rescale (-1) (exp K)).substInvOfIsUnit hu := by
    calc rootedTreeEGF K = (X : PowerSeries K).subst (rootedTreeEGF K) :=
          (subst_X (hasSubst_rootedTreeEGF K)).symm
      _ = ((X * rescale (-1) (exp K)).substInvOfIsUnit hu).subst
            ((X * rescale (-1) (exp K)).subst (rootedTreeEGF K)) := by
          conv_lhs => rw [← subst_substInvOfIsUnit_left _ hf hu]
          rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf)
            (hasSubst_rootedTreeEGF K)]
      _ = _ := by rw [subst_X_mul_rescale_exp_rootedTreeEGF, X_subst]
  refine ⟨constantCoeff_X_mul_rescale_exp K, constantCoeff_rootedTreeEGF K,
    subst_X_mul_rescale_exp_rootedTreeEGF K, ?_⟩
  rw [heq]
  exact subst_substInvOfIsUnit_left _ (constantCoeff_X_mul_rescale_exp K) hu

end Algebra

/-- Equation (5.44): `T(x e^{-x}) = x` for `T(x) = ∑_{n ≥ 1} n^{n-1} xⁿ / n!` (EC2 p. 28). -/
@[enumerative_combinatorics "lem_5_3_p28_comp_identity"]
theorem egf_subst_X_mul_rescale_exp_eq_X (K : Type*) [CommRing K] [Algebra ℚ K] :
    (egf fun n => if n = 0 then (0 : K) else (n : K) ^ (n - 1)).subst
      (X * rescale (-1) (exp K)) = X := by
  have hT : (egf fun n => if n = 0 then (0 : K) else (n : K) ^ (n - 1)) = rootedTreeEGF K := by
    rw [rootedTreeEGF]
    congr 1
    funext n
    split_ifs with h
    · simp [h, numRootedTrees_zero]
    · rw [numRootedTrees_eq (by omega), Nat.cast_pow]
  rw [hT]
  exact (isCompInverse_rootedTreeEGF K).2.2.2

end EnumerativeCombinatorics
