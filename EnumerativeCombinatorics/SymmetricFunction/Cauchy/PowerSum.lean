/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.Exp
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.ExpFormula

/-!
# The Cauchy kernels in the power sums

Section 7.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 299-300,
Proposition 7.7.4: the Cauchy kernel `∏_{i,j} (1 - x_i y_j)⁻¹` and the dual Cauchy kernel
`∏_{i,j} (1 + x_i y_j)` as exponentials of power-sum series ((7.20), (7.21)) and as sums over all
partitions of `z_λ⁻¹ p_λ(x) p_λ(y)`, resp. `z_λ⁻¹ ε_λ p_λ(x) p_λ(y)`.

The kernels are `EnumerativeCombinatorics.cauchyKernel ℚ` and
`EnumerativeCombinatorics.dualCauchyKernel ℚ`, series in `MvPowerSeries (ℕ ⊕ ℕ) ℚ` (the book's
`x_i` is `X (Sum.inl (i - 1))`, its `y_j` is `X (Sum.inr (j - 1))`). Infinite sums are `HasSum`
in the product topology on coefficients; the exponential of a series `S` is
`(PowerSeries.exp ℚ).subst S`. The coefficient ring is `ℚ`, as in the book (the statements
divide by `n` and by `z_λ`).

## Main results

* `EnumerativeCombinatorics.cauchyKernel_eq_exp`:
  `∏ (1 - x_i y_j)⁻¹ = exp ∑_{n ≥ 1} p_n(x) p_n(y) / n`.
* `EnumerativeCombinatorics.hasSum_psumPartFun_cauchyKernel`: (7.20).
* `EnumerativeCombinatorics.dualCauchyKernel_eq_exp`:
  `∏ (1 + x_i y_j) = exp ∑_{n ≥ 1} (-1)^{n-1} p_n(x) p_n(y) / n`.
* `EnumerativeCombinatorics.hasSum_psumPartFun_dualCauchyKernel`: (7.21).

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open scoped MvPowerSeries.WithPiTopology

/-- Proposition 7.7.4, first equality of (7.20) (p. 299):
`∏_{i,j} (1 - x_i y_j)⁻¹ = exp ∑_{n ≥ 1} (1/n) p_n(x) p_n(y)`. The series
`∑_{n ≥ 1} (1/n) p_n(x) p_n(y)` (indexed by `n + 1`) has a sum `S`, and the Cauchy kernel is
`exp` of `S`. -/
@[enumerative_combinatorics "prop_7_7_4a"]
theorem cauchyKernel_eq_exp :
    ∃ S : MvPowerSeries (ℕ ⊕ ℕ) ℚ,
      HasSum (fun n : ℕ => ((n + 1 : ℚ)⁻¹) •
        (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) S ∧
      cauchyKernel ℚ = (PowerSeries.exp ℚ).subst S := by
  obtain ⟨S, hS, hprod⟩ := exists_hasSum_and_hasProd_exp_subst fun n => (n + 1 : ℚ)⁻¹
  refine ⟨S, hS, (hasProd_inv_one_sub_and_hasSum_natMatrixCount_cauchyKernel ℚ).1.unique ?_⟩
  have hℓ : (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (((n - 1 : ℕ) : ℚ) + 1)⁻¹) =
      PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (n : ℚ)⁻¹ := by
    ext n
    rcases n with _ | n <;> simp
  have hfac : ∀ p : ℕ × ℕ,
      (PowerSeries.exp ℚ).subst ((PowerSeries.mk fun n =>
          if n = 0 then (0 : ℚ) else (((n - 1 : ℕ) : ℚ) + 1)⁻¹).subst
        (MvPowerSeries.X (Sum.inl p.1) * MvPowerSeries.X (Sum.inr p.2) :
          MvPowerSeries (ℕ ⊕ ℕ) ℚ)) =
        (1 - MvPowerSeries.X (Sum.inl p.1) * MvPowerSeries.X (Sum.inr p.2))⁻¹ := fun p => by
    have hu : PowerSeries.HasSubst
        (MvPowerSeries.X (Sum.inl p.1) * MvPowerSeries.X (Sum.inr p.2) :
          MvPowerSeries (ℕ ⊕ ℕ) ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    rw [exp_subst_subst_X_inl_mul_X_inr (by simp) p.1 p.2, hℓ,
      MvPowerSeries.eq_inv_iff_mul_eq_one (by simp), mul_comm]
    have h := congrArg (PowerSeries.substAlgHom hu) one_sub_X_mul_exp_subst_sum_X_pow_div
    rwa [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hu] at h
  simpa only [hfac] using hprod

/-- Proposition 7.7.4, (7.20) (p. 299):
`∏_{i,j} (1 - x_i y_j)⁻¹ = ∑_{λ ∈ Par} z_λ⁻¹ p_λ(x) p_λ(y)`. -/
@[enumerative_combinatorics "prop_7_7_4b"]
theorem hasSum_psumPartFun_cauchyKernel :
    HasSum (fun lam : Par => ((zee lam.2 : ℚ)⁻¹) •
      (xVars ℚ (psumPartFun ℚ lam.2) * yVars ℚ (psumPartFun ℚ lam.2))) (cauchyKernel ℚ) := by
  obtain ⟨S, hS, hC⟩ := cauchyKernel_eq_exp
  have h := hasSum_psumPartFun_of_eq_exp (fun _ => 1) (by simpa only [one_mul] using hS) hC
  simpa only [Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one] using h

/-- Proposition 7.7.4, first equality of (7.21) (p. 299):
`∏_{i,j} (1 + x_i y_j) = exp ∑_{n ≥ 1} (1/n) (-1)^{n-1} p_n(x) p_n(y)`. The series (indexed by
`n + 1`, so the sign is `(-1)^n`) has a sum `S`, and the dual Cauchy kernel is `exp` of `S`. -/
@[enumerative_combinatorics "prop_7_7_4c"]
theorem dualCauchyKernel_eq_exp :
    ∃ S : MvPowerSeries (ℕ ⊕ ℕ) ℚ,
      HasSum (fun n : ℕ => ((-1 : ℚ) ^ n * (n + 1 : ℚ)⁻¹) •
        (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) S ∧
      dualCauchyKernel ℚ = (PowerSeries.exp ℚ).subst S := by
  obtain ⟨S, hS, hprod⟩ :=
    exists_hasSum_and_hasProd_exp_subst fun n => (-1 : ℚ) ^ n * (n + 1 : ℚ)⁻¹
  refine ⟨S, hS, (hasProd_one_add_and_hasSum_zeroOneMatrixCount_dualCauchyKernel ℚ).1.unique ?_⟩
  have hℓ : (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else
      (-1 : ℚ) ^ (n - 1) * (((n - 1 : ℕ) : ℚ) + 1)⁻¹) = PowerSeries.log ℚ := by
    ext n
    rcases n with _ | n
    · simp [PowerSeries.log]
    · simp [PowerSeries.log, pow_succ, div_eq_mul_inv]
  have hfac : ∀ p : ℕ × ℕ,
      (PowerSeries.exp ℚ).subst ((PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else
          (-1 : ℚ) ^ (n - 1) * (((n - 1 : ℕ) : ℚ) + 1)⁻¹).subst
        (MvPowerSeries.X (Sum.inl p.1) * MvPowerSeries.X (Sum.inr p.2) :
          MvPowerSeries (ℕ ⊕ ℕ) ℚ)) =
        1 + MvPowerSeries.X (Sum.inl p.1) * MvPowerSeries.X (Sum.inr p.2) := fun p => by
    have hu : PowerSeries.HasSubst
        (MvPowerSeries.X (Sum.inl p.1) * MvPowerSeries.X (Sum.inr p.2) :
          MvPowerSeries (ℕ ⊕ ℕ) ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    rw [exp_subst_subst_X_inl_mul_X_inr (by simp) p.1 p.2, hℓ, exp_subst_log_eq_one_add_X,
      ← PowerSeries.coe_substAlgHom hu, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hu]
  simpa only [hfac] using hprod

/-- Proposition 7.7.4, (7.21) (p. 299):
`∏_{i,j} (1 + x_i y_j) = ∑_{λ ∈ Par} z_λ⁻¹ ε_λ p_λ(x) p_λ(y)`. -/
@[enumerative_combinatorics "prop_7_7_4d"]
theorem hasSum_psumPartFun_dualCauchyKernel :
    HasSum (fun lam : Par => ((zee lam.2 : ℚ)⁻¹ * (partitionSign lam.2 : ℚ)) •
        (xVars ℚ (psumPartFun ℚ lam.2) * yVars ℚ (psumPartFun ℚ lam.2)))
      (dualCauchyKernel ℚ) := by
  obtain ⟨S, hS, hD⟩ := dualCauchyKernel_eq_exp
  have hS' : HasSum (fun n : ℕ => ((-1 : ℚ) ^ (n + 1 + 1) * (n + 1 : ℚ)⁻¹) •
      (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) S := by
    convert hS using 4 with n
    ring
  convert hasSum_psumPartFun_of_eq_exp (fun k => (-1 : ℚ) ^ (k + 1)) hS' hD using 4 with lam
  rw [prod_map_neg_one_pow_succ, partitionSign]
  push_cast
  rfl

end EnumerativeCombinatorics
