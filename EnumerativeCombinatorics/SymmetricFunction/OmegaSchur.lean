/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Elementary
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel
public import EnumerativeCombinatorics.SymmetricFunction.Omega.Involution
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka
public import EnumerativeCombinatorics.SymmetricFunction.DualCauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.MonomialBasis

/-!
# The involution `ω` on Schur functions (Section 7.14)

Lemma 7.14.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 332: for a
weak composition `α`, the coefficient of `x^α` in the Cauchy kernel `∏_{i,j} (1 - x_i y_j)⁻¹` is
`h_λ(y)`, where `λ` is the partition whose parts are the nonzero entries of `α`; hence it is a
symmetric function of `y`, and `ω_y ∏_{i,j} (1 - x_i y_j)⁻¹ = ∏_{i,j} (1 + x_i y_j)`, since
`ω h_λ = e_λ` and the coefficient of `x^α` in the dual Cauchy kernel is `e_λ(y)`.

Theorem 7.14.5 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 333: the
involution `ω` sends the Schur function `s_λ` to `s_{λ'}`, over any commutative ring.

Write `K = ∏ (1 - x_i y_j)⁻¹` and `K* = ∏ (1 + x_i y_j)`. Taking `x^α`-coefficients in the
Cauchy identity and in the dual Cauchy identity gives the finite sums
`K_α = ∑_{λ ⊢ n} K_{λα} s_λ` and `K*_α = ∑_{λ ⊢ n} K_{λα} s_{λ'}` (`n = |α|`). Since
`ω_y K = K*`, `ω (K_α) = K*_α`, so `∑_{λ ⊢ n} K_{λα} (ω s_λ - s_{λ'}) = 0` for every `α`. Taking
`y^β`-coefficients, the symmetric function `∑_{λ ⊢ n} c_λ s_λ` vanishes, where
`c_λ = [y^β](ω s_λ - s_{λ'})`; the `s_λ`, `λ ⊢ n`, are linearly independent, so every `c_λ = 0`.

## Main results

* `EnumerativeCombinatorics.coeffX_cauchyKernel`: `[x^α] ∏ (1 - x_i y_j)⁻¹ = h_λ(y)`
  (`EnumerativeCombinatorics.coeffX` takes the coefficient of `x^α` of a two-alphabet series).
* `EnumerativeCombinatorics.coeffX_dualCauchyKernel`: `[x^α] ∏ (1 + x_i y_j) = e_λ(y)`.

* `EnumerativeCombinatorics.coeffX_omegaY`: the `x^α`-coefficient of `ω_y F` is `ω` of
  the `x^α`-coefficient of `F`.
* `EnumerativeCombinatorics.coeffX_eq_sum_of_hasSum`: the `x^α`-coefficient of
  `∑_λ s_λ(x) g_λ(y)` is the finite sum `∑_{λ ⊢ |α|} K_{λα} g_λ`.
* `EnumerativeCombinatorics.eq_zero_of_sum_smul_schurFun_eq_zero`: the `s_λ`, `λ ⊢ n`,
  are linearly independent.

## `ω_y` and the theorems

* `coeffX_cauchyKernel_mem_and_omegaY_cauchyKernel`: Lemma 7.14.4, `ω_y ∏ (1 - x_i y_j)⁻¹ =
  ∏ (1 + x_i y_j)`, the operator `ω_y` (`ω` acting on the `y` variables only, p. 332) read
  coefficientwise in `x` through `coeffX`.
* `omegaInvolution_schurFun`: Theorem 7.14.5, `ω s_λ = s_{λ'}`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Theorem 7.14.5
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp

noncomputable section

variable (R : Type*) [CommRing R]

/-- The entries of a matrix sum to the total of its row sums. -/
theorem degree_rowSums_eq_sum (A : ℕ × ℕ →₀ ℕ) : (rowSums A).degree = A.sum fun _ v => v := by
  change (rowSums A).sum (fun _ v => v) = _
  rw [rowSums, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

/-- The entries of a matrix sum to the total of its column sums. -/
theorem degree_colSums (A : ℕ × ℕ →₀ ℕ) : (colSums A).degree = A.sum fun _ v => v := by
  change (colSums A).sum (fun _ v => v) = _
  rw [colSums, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

/-- `N_{αβ} = 0` unless `|α| = |β|`. -/
theorem natMatrixCount_eq_zero {α β : ℕ →₀ ℕ} (h : α.degree ≠ β.degree) :
    natMatrixCount α β = 0 := by
  rw [natMatrixCount, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨A, hr, hc⟩ => h ?_⟩
  rw [← hr, ← hc, degree_rowSums_eq_sum, degree_colSums]

/-- `M_{αβ} = 0` unless `|α| = |β|`. -/
theorem zeroOneMatrixCount_eq_zero {α β : ℕ →₀ ℕ} (h : α.degree ≠ β.degree) :
    zeroOneMatrixCount α β = 0 := by
  rw [zeroOneMatrixCount, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨A, _, hr, hc⟩ => h ?_⟩
  rw [← hr, ← hc, degree_rowSums_eq_sum, degree_colSums]

/-- The exponent `x^α y^β` splits back into `(α, β)`. -/
theorem sumFinsuppEquivProdFinsupp_sumElim (α β : ℕ →₀ ℕ) :
    sumFinsuppEquivProdFinsupp (Finsupp.sumElim α β) = (α, β) := by
  rw [← sumFinsuppEquivProdFinsupp_symm_apply (α, β), Equiv.apply_symm_apply]

/-- The coefficient of `x^α` in the Cauchy kernel is `h_λ(y)`, `λ` the partition with the
nonzero entries of `α` as its parts: its `y^β`-coefficient is `N_{αβ}`. -/
theorem coeffX_cauchyKernel (α : ℕ →₀ ℕ) :
    coeffX R α (cauchyKernel R) = hsymmPartFun R (partitionOfExpDegree α) := by
  ext β
  change coeff (Finsupp.sumElim α β) (cauchyKernel R) =
    coeff β (hsymmPartFun R (partitionOfExpDegree α))
  change ((natMatrixCount (sumFinsuppEquivProdFinsupp (Finsupp.sumElim α β)).1
    (sumFinsuppEquivProdFinsupp (Finsupp.sumElim α β)).2 : ℕ) : R) = _
  rw [sumFinsuppEquivProdFinsupp_sumElim]
  by_cases hβ : β.degree = α.degree
  · rw [coeff_hsymmPartFun R _ β hβ,
      natMatrixCount_eq_of_expMultiset_eq_parts (partitionOfExp_parts α).symm
        (partitionOfExp_parts β).symm,
      natMatrixCount_eq_of_expMultiset_eq_parts
        (expMultiset_partitionExp (partitionOfExpDegree α))
        (partitionOfExp_parts β).symm]
  · rw [natMatrixCount_eq_zero (Ne.symm hβ), Nat.cast_zero,
      coeff_eq_zero_of_mem_homogeneousSeries R
        (hsymmPartFun_mem_symmetricFunctionsDeg R _).2 hβ]

/-- The coefficient of `x^α` in the dual Cauchy kernel is `e_λ(y)`, `λ` the partition with the
nonzero entries of `α` as its parts: its `y^β`-coefficient is `M_{αβ}`. -/
theorem coeffX_dualCauchyKernel (α : ℕ →₀ ℕ) :
    coeffX R α (dualCauchyKernel R) = esymmPartFun R (partitionOfExpDegree α) := by
  ext β
  change coeff (Finsupp.sumElim α β) (dualCauchyKernel R) =
    coeff β (esymmPartFun R (partitionOfExpDegree α))
  change ((zeroOneMatrixCount (sumFinsuppEquivProdFinsupp (Finsupp.sumElim α β)).1
    (sumFinsuppEquivProdFinsupp (Finsupp.sumElim α β)).2 : ℕ) : R) = _
  rw [sumFinsuppEquivProdFinsupp_sumElim]
  by_cases hβ : β.degree = α.degree
  · rw [coeff_esymmPartFun R _ β hβ,
      zeroOneMatrixCount_eq_of_expMultiset_eq_parts (partitionOfExp_parts α).symm
        (partitionOfExp_parts β).symm,
      zeroOneMatrixCount_eq_of_expMultiset_eq_parts
        (expMultiset_partitionExp (partitionOfExpDegree α)) (partitionOfExp_parts β).symm]
  · rw [zeroOneMatrixCount_eq_zero (Ne.symm hβ), Nat.cast_zero,
      coeff_eq_zero_of_mem_homogeneousSeries R
        (esymmPartFun_mem_symmetricFunctionsDeg R _).2 hβ]

end

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp

open scoped MvPowerSeries.WithPiTopology

noncomputable section

section OmegaY

variable {R : Type*} [CommRing R]

/-- The `y^β`-coefficient of `coeffX α F` is the `x^α y^β`-coefficient of `F`. -/
theorem coeff_coeffX (α β : ℕ →₀ ℕ) (F : MvPowerSeries (ℕ ⊕ ℕ) R) :
    coeff β (coeffX R α F) = coeff (Finsupp.sumElim α β) F :=
  rfl

/-- The `x^α`-coefficient of `ω_y F` is `ω` of the `x^α`-coefficient of `F`. -/
theorem coeffX_omegaY (α : ℕ →₀ ℕ) (F : MvPowerSeries (ℕ ⊕ ℕ) R) :
    coeffX R α (omegaY R F) = omegaInvolution R (coeffX R α F) := by
  ext β
  have h : sumFinsuppEquivProdFinsupp (Finsupp.sumElim α β) = (α, β) := by
    simp [sumFinsuppEquivProdFinsupp]
  rw [coeff_coeffX]
  change coeff (sumFinsuppEquivProdFinsupp (Finsupp.sumElim α β)).2
    (omegaInvolution R (coeffX R (sumFinsuppEquivProdFinsupp (Finsupp.sumElim α β)).1 F)) = _
  rw [h]

end OmegaY

variable {R : Type*} [CommRing R]

/-- The `x^α`-coefficient of `∑_λ s_λ(x) g_λ(y)` is the finite sum `∑_{λ ⊢ |α|} K_{λα} g_λ`. -/
theorem coeffX_eq_sum_of_hasSum [TopologicalSpace R] [T2Space R] {g : Par → MvPowerSeries ℕ R}
    {F : MvPowerSeries (ℕ ⊕ ℕ) R}
    (hF : HasSum (fun l : Par => xVars R (schurFun R (youngDiagramOf l.2)) * yVars R (g l)) F)
    (α : ℕ →₀ ℕ) :
    coeffX R α F = ∑ l : α.degree.Partition,
      (kostka (youngDiagramOf l) α : R) • g ⟨α.degree, l⟩ := by
  ext β
  have hcoeff : ∀ l : Par, coeff (Finsupp.sumElim α β)
      (xVars R (schurFun R (youngDiagramOf l.2)) * yVars R (g l)) =
        (kostka (youngDiagramOf l.2) α : R) * coeff β (g l) := by
    intro l
    have := coeff_sumFinsuppEquivProdFinsupp_symm_xVars_mul_yVars R
      (schurFun R (youngDiagramOf l.2)) (g l) α β
    rwa [sumFinsuppEquivProdFinsupp_symm_apply] at this
  have h2 : HasSum (fun l : Par => coeff (Finsupp.sumElim α β)
      (xVars R (schurFun R (youngDiagramOf l.2)) * yVars R (g l)))
      (∑ l ∈ Finset.univ.map ⟨Sigma.mk α.degree, sigma_mk_injective⟩, coeff (Finsupp.sumElim α β)
        (xVars R (schurFun R (youngDiagramOf l.2)) * yVars R (g l))) := by
    refine hasSum_sum_of_ne_finset_zero fun l hl => ?_
    rw [hcoeff]
    obtain ⟨m, p⟩ := l
    have hm : α.degree ≠ m := by
      rintro rfl
      exact hl (Finset.mem_map_of_mem _ (Finset.mem_univ p))
    simp [kostka_youngDiagramOf_eq_zero p hm]
  rw [coeff_coeffX,
    (hF.map (coeff (Finsupp.sumElim α β)) (WithPiTopology.continuous_coeff R _)).unique h2,
    Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hcoeff]
  rfl

/-- The Schur functions `s_λ`, `λ ⊢ n`, are linearly independent. -/
theorem eq_zero_of_sum_smul_schurFun_eq_zero {n : ℕ} {c : n.Partition → R}
    (h : ∑ l : n.Partition, c l • schurFun R (youngDiagramOf l) = 0) (l : n.Partition) :
    c l = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_schurFun (R := R) n
  have hb0 : ∑ l : n.Partition, c l • b l = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb, Submodule.coe_zero]
    exact h
  exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hb0 l

end

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp

open scoped MvPowerSeries.WithPiTopology

noncomputable section

/-! ### `ω_y` and Lemma 7.14.4 -/

section OmegaY

variable (R : Type*) [CommRing R]

/-- Lemma 7.14.4 (p. 332): `ω_y ∏_{i,j} (1 - x_i y_j)⁻¹ = ∏_{i,j} (1 + x_i y_j)`, over any
commutative ring. "Regard the `x_i` as constants" is read coefficientwise in `x` (the reading
OD19 / E9 of the Chapter 7 interface): for every `α` the `x^α`-coefficient of the Cauchy kernel
is a symmetric function of `y` (it is `h_α(y)`), and `ω_y` of the Cauchy kernel, computed on
these coefficients, is the dual Cauchy kernel. -/
@[enumerative_combinatorics "lem_7_14_4"]
theorem coeffX_cauchyKernel_mem_and_omegaY_cauchyKernel :
    (∀ α : ℕ →₀ ℕ, coeffX R α (cauchyKernel R) ∈ symmetricFunctions R) ∧
      omegaY R (cauchyKernel R) = dualCauchyKernel R := by
  refine ⟨fun α => ?_, ?_⟩
  · rw [coeffX_cauchyKernel]
    exact (hsymmPartFun_mem_symmetricFunctionsDeg R _).1
  · ext d
    change coeff (sumFinsuppEquivProdFinsupp d).2
      (omegaInvolution R (coeffX R (sumFinsuppEquivProdFinsupp d).1 (cauchyKernel R))) =
        coeff d (dualCauchyKernel R)
    rw [coeffX_cauchyKernel, omegaInvolution_hsymmPartFun,
      ← coeffX_dualCauchyKernel]
    change coeff (Finsupp.sumElim _ _) (dualCauchyKernel R) = _
    rw [← sumFinsuppEquivProdFinsupp_symm_apply, Equiv.symm_apply_apply]

/-! ### Theorem 7.14.5 -/

/-- `ω s_λ = s_{λ'}` for every shape `λ` (Theorem 7.14.5, p. 333), over any commutative ring;
`λ'` is the transposed diagram. -/
@[enumerative_combinatorics "thm_7_14_5"]
theorem omegaInvolution_schurFun (lam : YoungDiagram) :
    omegaInvolution R (schurFun R lam) = schurFun R lam.transpose := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  -- `D l = ω s_l - s_{l'}`
  set D : Par → MvPowerSeries ℕ R := fun l =>
    omegaInvolution R (schurFun R (youngDiagramOf l.2)) -
      schurFun R (youngDiagramOf l.2).transpose with hD
  -- `∑_{l ⊢ |α|} K_{lα} D_l = 0` for every `α`
  have hsum : ∀ α : ℕ →₀ ℕ, ∑ l : α.degree.Partition,
      (kostka (youngDiagramOf l) α : R) • D ⟨α.degree, l⟩ = 0 := by
    intro α
    have hK := coeffX_eq_sum_of_hasSum
      (g := fun l => schurFun R (youngDiagramOf l.2)) (hasSum_schurFun_mul_schurFun R) α
    have hKd := coeffX_eq_sum_of_hasSum
      (g := fun l => schurFun R (youngDiagramOf l.2).transpose)
      (hasSum_schurFun_mul_schurFun_transpose_dualCauchyKernel R) α
    have hω : omegaInvolution R (coeffX R α (cauchyKernel R)) =
        coeffX R α (dualCauchyKernel R) := by
      rw [← (coeffX_cauchyKernel_mem_and_omegaY_cauchyKernel R).2, coeffX_omegaY]
    simp only [hK, hKd, map_sum, map_smul] at hω
    simp only [hD, smul_sub, Finset.sum_sub_distrib, hω, sub_self]
  -- coefficientwise linear independence
  have hzero : ∀ (n : ℕ) (β : ℕ →₀ ℕ) (l : n.Partition), coeff β (D ⟨n, l⟩) = 0 := by
    intro n β
    refine eq_zero_of_sum_smul_schurFun_eq_zero ?_
    have hs : ∑ l : n.Partition, coeff β (D ⟨n, l⟩) • schurFun R (youngDiagramOf l) = 0 := by
      ext α
      rw [map_sum, map_zero]
      by_cases hα : α.degree = n
      · subst hα
        have := congrArg (coeff β) (hsum α)
        rw [map_sum, map_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [coeff_smul, mul_comm]
        rfl
      · refine Finset.sum_eq_zero fun l _ => ?_
        change _ * (kostka (youngDiagramOf l) α : R) = 0
        rw [kostka_youngDiagramOf_eq_zero l hα, Nat.cast_zero, mul_zero]
    exact hs
  obtain ⟨l, -, hl⟩ := (bijOn_youngDiagramOf lam.cells.card).surjOn
    (show lam ∈ {μ : YoungDiagram | μ.cells.card = lam.cells.card} from rfl)
  rw [← sub_eq_zero, ← hl]
  ext β
  rw [map_zero]
  exact hzero _ β l

end OmegaY

end

end EnumerativeCombinatorics
