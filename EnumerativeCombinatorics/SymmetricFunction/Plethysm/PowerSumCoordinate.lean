/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Omega
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.ExponentialCoeff
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.QExponential

/-!
# Power-sum coordinates and plethysm (Appendix 2 to Chapter 7)

Over `ℚ` the power sums `p_λ`, `λ ⊢ n`, form a basis of `Λⁿ` (Corollary 7.7.2 of Stanley,
*Enumerative Combinatorics* Vol. 2), so the transition matrix from the `p_λ` to the `m_μ` is
invertible and `basisCoord ℚ (psumPartFun ℚ)` gives the true coordinates in the basis `p_λ`.
From this we derive the facts about the plethysm `g[f]` used on pp. 447-449:

* `g = ∑_{ρ ⊢ n} c_ρ(g) p_ρ` for `g ∈ Λⁿ`;
* the coordinates are linear, see only the degree-`k` part, and are a Kronecker delta on `p_μ`;
* for `g` homogeneous of degree `n`, `g[f]` is its degree-`n` piece `∑_{ρ ⊢ n} c_ρ(g) p_ρ[f]`;
* for `g ∈ Λ`, `g[f]` is a finite sum of its degree pieces;
* `p_μ[F] = ∏_{a ∈ μ} F(x_1^a, x_2^a, …)`.

* `plethysm_psumPartFun`: `p_μ[F] = ∏_{a ∈ μ} F(x_1^a, x_2^a, …)`.

* `eq_sum_basisCoord_psumPartFun_smul`: `g = ∑_{ρ ⊢ n} c_ρ(g) p_ρ` for `g ∈ Λⁿ`;
* `plethysm_eq_plethysmDeg_of_homogeneous`: for `g` homogeneous of degree `n`,
  `g[f] = ∑_{ρ ⊢ n} c_ρ(g) ∏_i f(x_1^{ρ_i}, x_2^{ρ_i}, …)` (p. 448).

## Main results

* `EnumerativeCombinatorics.eq_sum_basisCoord_psumPartFun_smul`
* `EnumerativeCombinatorics.basisCoord_psumPartFun`
* `EnumerativeCombinatorics.plethysm_eq_plethysmDeg_of_homogeneous`
* `EnumerativeCombinatorics.plethysm_eq_sum_plethysmDeg`
* `EnumerativeCombinatorics.plethysm_psumPartFun`

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section PowerSumCoordinate

open MvPowerSeries

/-- On `Λⁿ_ℚ`, `basisCoord` gives the coordinates in the basis `p_λ`:
`g = ∑_{ρ ⊢ n} c_ρ(g) p_ρ` with `c_ρ(g) = basisCoord ℚ (psumPartFun ℚ) g ρ`. -/
@[enumerative_combinatorics "lem_7A2_p448_psum_coord"]
theorem eq_sum_basisCoord_psumPartFun_smul {n : ℕ} {g : MvPowerSeries ℕ ℚ}
    (hg : g ∈ symmetricFunctionsDeg ℚ n) :
    g = ∑ rho : n.Partition, basisCoord ℚ (psumPartFun ℚ) g rho • psumPartFun ℚ rho := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_psumPartFun n
  set M := monomialTransition ℚ (psumPartFun ℚ : n.Partition → MvPowerSeries ℕ ℚ)
  set a := b.repr ⟨g, hg⟩
  have hga : g = ∑ lam, a lam • psumPartFun ℚ lam := by
    have := congrArg Subtype.val (b.sum_repr ⟨g, hg⟩)
    rw [Submodule.coe_sum] at this
    simpa [hb] using this.symm
  have hcoeff : (fun μ => coeff (partitionExp μ) g) = Matrix.vecMul a M := by
    funext μ
    conv_lhs => rw [hga]
    simp [map_sum, Matrix.vecMul, dotProduct, M, monomialTransition]
  have hc : ∀ lam, basisCoord ℚ (psumPartFun ℚ) g lam = a lam := by
    intro lam
    have : basisCoord ℚ (psumPartFun ℚ) g lam =
        Matrix.vecMul (fun μ => coeff (partitionExp μ) g) M⁻¹ lam := rfl
    rw [this, hcoeff, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_det_monomialTransition_psumPartFun n), Matrix.vecMul_one]
  conv_lhs => rw [hga]
  simp only [hc]

/-- The `p`-coordinates are `ℚ`-linear. -/
theorem basisCoord_smul_add_smul {k : ℕ} (a b : ℚ) (f g : MvPowerSeries ℕ ℚ)
    (lam : k.Partition) :
    basisCoord ℚ (psumPartFun ℚ) (a • f + b • g) lam =
      a * basisCoord ℚ (psumPartFun ℚ) f lam + b * basisCoord ℚ (psumPartFun ℚ) g lam := by
  simp only [basisCoord, map_add, map_smul, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

/-- The `p`-coordinates of `p_μ` are the Kronecker delta. -/
theorem basisCoord_psumPartFun {k : ℕ} (mu lam : k.Partition) :
    basisCoord ℚ (psumPartFun ℚ) (psumPartFun ℚ mu) lam = if mu = lam then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv _
    (isUnit_det_monomialTransition_psumPartFun k)) mu) lam
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

/-- The degree-`k` piece of `g[f]` vanishes when `g` is homogeneous of degree `n ≠ k`. -/
theorem plethysmDeg_eq_zero_of_mem_homogeneousSeries {n k : ℕ} (hkn : k ≠ n)
    {g : MvPowerSeries ℕ ℚ} (hg : g ∈ homogeneousSeries ℚ n) (f : MvPowerSeries ℕ ℚ) :
    plethysmDeg k g f = 0 := by
  refine Finset.sum_eq_zero fun lam _ => ?_
  rw [basisCoord_eq_zero_of_mem_homogeneousSeries ℚ hkn hg, zero_smul]

/-- The plethysm with an outer series `g` homogeneous of degree `n` is its degree-`n` term:
`g[f] = ∑_{ρ ⊢ n} c_ρ(g) ∏_{i=1}^{ℓ(ρ)} f(x_1^{ρ_i}, x_2^{ρ_i}, …)`, for every series `f`. -/
@[enumerative_combinatorics "lem_7A2_p448_plethysm_homogeneous"]
theorem plethysm_eq_plethysmDeg_of_homogeneous {n : ℕ} {g : MvPowerSeries ℕ ℚ}
    (hg : g ∈ homogeneousSeries ℚ n) (f : MvPowerSeries ℕ ℚ) :
    plethysm g f = plethysmDeg n g f := by
  ext d
  change ∑ᶠ k : ℕ, coeff d (plethysmDeg k g f) = _
  rw [finsum_eq_single _ n fun k hk => by
    rw [plethysmDeg_eq_zero_of_mem_homogeneousSeries hk hg, map_zero]]

/-- For `g ∈ Λ`, the plethysm is the finite sum of its degree pieces. -/
theorem plethysm_eq_sum_plethysmDeg {g : MvPowerSeries ℕ ℚ} (hg : g ∈ symmetricFunctions ℚ) :
    ∃ N : ℕ, ∀ f : MvPowerSeries ℕ ℚ,
      plethysm g f = ∑ k ∈ Finset.range N, plethysmDeg k g f := by
  obtain ⟨N, hN⟩ := hg.2
  have hzero : ∀ k, N < k → ∀ f, plethysmDeg k g f = 0 := fun k hk f => by
    refine Finset.sum_eq_zero fun lam _ => ?_
    have : basisCoord ℚ (psumPartFun ℚ) g lam = 0 :=
      Finset.sum_eq_zero fun μ _ => by
        rw [hN _ (by rwa [degree_partitionExp]), zero_mul]
    rw [this, zero_smul]
  refine ⟨N + 1, fun f => ?_⟩
  ext d
  change ∑ᶠ k : ℕ, coeff d (plethysmDeg k g f) = _
  rw [map_sum, finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1)) fun k hk => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hk (by simp only [hzero k (by omega) f, map_zero])]

/-- The plethysm of a power sum product: `p_μ[F] = ∏_{a ∈ μ} F(x_1^a, x_2^a, …)`. -/
@[enumerative_combinatorics "lem_7A2_p449_plethysm_psumPart"]
theorem plethysm_psumPartFun (F : MvPowerSeries ℕ ℚ) {j : ℕ} (μ : j.Partition) :
    plethysm (psumPartFun ℚ μ) F = psumPartPlethysm μ F := by
  classical
  rw [plethysm_eq_plethysmDeg_of_homogeneous
    (Submodule.mem_inf.mp (psumPartFun_mem_symmetricFunctionsDeg ℚ μ)).2, plethysmDeg]
  simp only [basisCoord_psumPartFun, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

end PowerSumCoordinate

end EnumerativeCombinatorics
