/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic
public import EnumerativeCombinatorics.SymmetricGroupCharacter.Chi
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.PowerSumBasis

/-!
# The Frobenius formula in `n` variables

For `λ ⊢ k`, the Frobenius formula `ch χ^λ = s_λ` of Section 7.18 of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999), p. 354, reads
`s_λ = (1/k!) ∑_{w ∈ 𝔖_k} χ^λ(w) p_{ρ(w)}`. Setting `x_i = 0` for `i > n` gives the same
identity for the Schur polynomial `s_λ(x_1, …, x_n)` and the power-sum polynomials
`p_μ(x_1, …, x_n)`, over `ℂ`.

## Main results

* `EnumerativeCombinatorics.schurPoly_eq_sum_chi_smul_psumPart`:
  `s_λ(x_1, …, x_n) = (1/k!) ∑_{w ∈ 𝔖_k} χ^λ(w) p_{ρ(w)}(x_1, …, x_n)`.

## Implementation notes

The identity `ch χ^λ = s_λ` is proved over `ℚ`; the coefficientwise map `ℚ → ℂ` sends `s_λ` and
`p_μ` over `ℚ` to the same functions over `ℂ`, and the restriction `r_n` sends `p_μ` to the
polynomial `p_μ(x_1, …, x_n)`, of total degree at most `k`, so the truncation defining the Schur
polynomial does not cut it.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Section 7.18 and Appendix 2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial

noncomputable section

/-- The coefficientwise image of the Schur function `s_λ` over `ℚ` is `s_λ` over `ℂ`. -/
theorem map_schurFun (lam : YoungDiagram) :
    MvPowerSeries.map (algebraMap ℚ ℂ) (schurFun ℚ lam) = schurFun ℂ lam := by
  ext d
  rw [MvPowerSeries.coeff_map]
  change algebraMap ℚ ℂ (kostka lam d : ℚ) = (kostka lam d : ℂ)
  simp

/-- The coefficientwise image of the power sum `p_m` over `ℚ` is `p_m` over `ℂ`. -/
theorem map_psumFun (m : ℕ) :
    MvPowerSeries.map (algebraMap ℚ ℂ) (psumFun ℚ m) = psumFun ℂ m := by
  classical
  ext d
  rw [MvPowerSeries.coeff_map]
  change algebraMap ℚ ℂ (psumFun ℚ m d) = psumFun ℂ m d
  unfold psumFun
  split_ifs <;> simp

/-- The coefficientwise image of `p_μ` over `ℚ` is `p_μ` over `ℂ`. -/
theorem map_psumPartFun {m : ℕ} (μ : m.Partition) :
    MvPowerSeries.map (algebraMap ℚ ℂ) (psumPartFun ℚ μ) = psumPartFun ℂ μ := by
  rw [psumPartFun, psumPartFun, map_multiset_prod, Multiset.map_map]
  exact congrArg _ <| Multiset.map_congr rfl fun k _ => map_psumFun k

/-- `p_μ(x_1, …, x_n)` has total degree at most `|μ|`. -/
theorem totalDegree_psumPart_le (σ R : Type*) [CommSemiring R] [Fintype σ] {m : ℕ}
    (μ : m.Partition) : (psumPart σ R μ).totalDegree ≤ m := by
  refine (totalDegree_multiset_prod _).trans ?_
  rw [Multiset.map_map]
  calc (μ.parts.map (totalDegree ∘ psum σ R)).sum ≤ (μ.parts.map id).sum :=
        Multiset.sum_map_le_sum_map _ _ fun k _ => by
          simp only [Function.comp_apply, id]
          refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
          rw [X_pow_eq_monomial]
          exact (totalDegree_monomial_le _ _).trans (by simp)
    _ = m := by simp [μ.parts_sum]

/-- The Frobenius formula in `n` variables: for `λ ⊢ k`,
`s_λ(x_1, …, x_n) = (1/k!) ∑_{w ∈ 𝔖_k} χ^λ(w) p_{ρ(w)}(x_1, …, x_n)`. -/
theorem schurPoly_eq_sum_chi_smul_psumPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    (schurPoly ℂ n (youngDiagramOf lam) : MvPolynomial (Fin n) ℂ) =
      ((k.factorial : ℂ)⁻¹) • ∑ w : Equiv.Perm (Fin k),
        ((chi lam w : ℤ) : ℂ) • MvPolynomial.psumPart (Fin n) ℂ w.partition := by
  set P : MvPolynomial (Fin n) ℂ := ((k.factorial : ℂ)⁻¹) • ∑ w : Equiv.Perm (Fin k),
    ((chi lam w : ℤ) : ℂ) • MvPolynomial.psumPart (Fin n) ℂ w.partition with hP
  have hfun : schurFun ℂ (youngDiagramOf lam) =
      ((k.factorial : ℂ)⁻¹) • ∑ w : Equiv.Perm (Fin k),
        ((chi lam w : ℤ) : ℂ) • psumPartFun ℂ w.partition := by
    ext d
    have hpsum : ∀ w : Equiv.Perm (Fin k), MvPowerSeries.coeff d (psumPartFun ℂ w.partition) =
        algebraMap ℚ ℂ (MvPowerSeries.coeff d (psumPartFun ℚ w.partition)) := fun w => by
      rw [← map_psumPartFun, MvPowerSeries.coeff_map]
    rw [← map_schurFun, MvPowerSeries.coeff_map, ← charMap_chi, charMap]
    simp only [MvPowerSeries.coeff_smul, map_sum, hpsum, map_mul]
    simp
  have hres : restrictVars ℂ n (schurFun ℂ (youngDiagramOf lam)) =
      (P : MvPowerSeries (Fin n) ℂ) := by
    rw [hfun, hP, coe_smul, ← coeToMvPowerSeries.ringHom_apply, map_sum, map_smul, map_sum]
    simp only [map_smul, restrictVars_psumPartFun, psumPart, coeToMvPowerSeries.ringHom_apply,
      coe_smul]
  have hdeg : P.totalDegree < (youngDiagramOf lam).cells.card + 1 := by
    rw [card_cells_youngDiagramOf, Nat.lt_succ_iff, hP]
    refine (totalDegree_smul_le _ _).trans <| (totalDegree_finsetSum _ _).trans <|
      Finset.sup_le fun w _ => (totalDegree_smul_le _ _).trans ?_
    simpa using totalDegree_psumPart_le (Fin n) ℂ w.partition
  rw [schurPoly, hres]
  exact (MvPowerSeries.truncTotal_coe_eq_self_iff P (Nat.succ_ne_zero _)).2 hdeg

end

end EnumerativeCombinatorics
