/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct.Schur
public import EnumerativeCombinatorics.SymmetricFunction.Bialternant

/-!
# Skew Schur functions and the scalar product

Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 337-338: the
expansion `s_ν e_μ = ∑_λ K_{λ'/ν', μ} s_λ` (Corollary 7.15.3), the pairing
`⟨h_μ, s_{λ/ν}⟩ = K_{λ/ν, μ}` ((7.61)), the adjointness `⟨f s_ν, s_λ⟩ = ⟨f, s_{λ/ν}⟩` of
multiplication by `s_ν` and `s_λ ↦ s_{λ/ν}` (Theorem 7.15.4 and (7.60)), and
`ω s_{λ/ν} = s_{λ'/ν'}` (Theorem 7.15.6).

Skew Schur functions and skew Kostka numbers vanish unless the inner shape is contained in the
outer one, so every statement holds for all shapes `λ`, `ν`. Partitions are Young diagrams; the
type `μ` of a tableau is the exponent vector `partitionExp μ`, whose entry `i` is `μ_{i+1}`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

variable {R : Type*} [CommRing R]

/-- **Corollary 7.15.3**, (7.59) (p. 337). For a shape `ν` and a partition `μ ⊢ m`,
`s_ν e_μ = ∑_{λ ⊢ |ν| + m} K_{λ'/ν', μ} s_λ`, over any commutative ring. -/
@[enumerative_combinatorics "cor_7_15_3"]
theorem schurFun_mul_esymmPartFun (nu : YoungDiagram) {m : ℕ} (μ : m.Partition) :
    schurFun R nu * esymmPartFun R μ =
      ∑ lam : (nu.cells.card + m).Partition,
        (skewKostka (youngDiagramOf lam).transpose nu.transpose (partitionExp μ) : R) •
          schurFun R (youngDiagramOf lam) := by
  refine eq_of_restrictVars_eq (nu.cells.card + m) fun n hn => ?_
  rw [map_mul, map_sum, ← coe_schurPoly, restrictVars_esymmPartFun, ← MvPolynomial.coe_mul,
    schurPoly_mul_esymmPart nu μ hn]
  simp only [map_smul, ← coe_schurPoly]
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_smul]

/-- (7.61), second equality (p. 338): `⟨h_μ, s_{λ/ν}⟩ = K_{λ/ν, μ}` for all shapes `λ`, `ν` and
every partition `μ` (both sides vanish unless `ν ⊆ λ` and `|λ/ν| = |μ|`). -/
@[enumerative_combinatorics "lem_7_15_p338_hall_hsymm_skewSchur"]
theorem hallInner_hsymmPartFun_skewSchurFun (lam nu : YoungDiagram) {m : ℕ} (μ : m.Partition) :
    hallInner ℚ (hsymmPartFun ℚ μ) (skewSchurFun ℚ lam nu) =
      skewKostka lam nu (partitionExp μ) := by
  by_cases hle : nu ≤ lam
  swap
  · rw [skewSchurFun_of_not_le ℚ hle, hallInner_zero_right,
      skewKostka_partitionExp_eq_zero μ (fun h => absurd h hle), Nat.cast_zero]
  obtain ⟨n, hn⟩ : ∃ n, (lam.cells \ nu.cells).card = n := ⟨_, rfl⟩
  have hh := mem_symmetricFunctions_of_mem_deg (hsymmPartFun_mem_symmetricFunctionsDeg ℚ μ)
  obtain ⟨N, hN⟩ := exists_degreeLE_of_mem hh
  rw [skewSchurFun_eq_sum_skewKostka_smul_monomialSymm ℚ hle hn,
    hallInner_sum_smul_right_of_degreeLE _ hN]
  have hm (ρ : n.Partition) : hallInner ℚ (hsymmPartFun ℚ μ) (monomialSymm ℚ ρ) =
      if (⟨n, ρ⟩ : Par) = ⟨m, μ⟩ then 1 else 0 := by
    rw [hallInner_comm ℚ hh
      (mem_symmetricFunctions_of_mem_deg (monomialSymm_mem_symmetricFunctionsDeg ℚ ρ))]
    exact hallInner_monomialSymm_hsymmPartFun ℚ ⟨n, ρ⟩ ⟨m, μ⟩
  simp_rw [hm]
  by_cases hnm : n = m
  · subst hnm
    simp
  · rw [skewKostka_partitionExp_eq_zero μ (fun _ => hn ▸ hnm), Nat.cast_zero]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [if_neg (fun h => hnm (congrArg Sigma.fst h)), mul_zero]

/-- **Theorem 7.15.4** (p. 337). For every `f ∈ Λ` and all shapes `λ`, `ν`,
`⟨f s_ν, s_λ⟩ = ⟨f, s_{λ/ν}⟩`. -/
@[enumerative_combinatorics "thm_7_15_4a"]
theorem hallInner_mul_schurFun {f : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (lam nu : YoungDiagram) :
    hallInner ℚ (f * schurFun ℚ nu) (schurFun ℚ lam) = hallInner ℚ f (skewSchurFun ℚ lam nu) := by
  obtain ⟨N, hN⟩ := exists_degreeLE_of_mem (schurFun_mem (R := ℚ) lam)
  obtain ⟨M, hM⟩ := exists_degreeLE_of_mem (skewSchurFun_mem (R := ℚ) lam nu)
  obtain ⟨b, hb⟩ := exists_basis_hsymmPartFun_par ℚ
  let L₁ : symmetricFunctions ℚ →ₗ[ℚ] ℚ :=
    (∑ n ∈ Finset.range (N + 1), (hallInnerDeg ℚ n).flip (schurFun ℚ lam)) ∘ₗ
      LinearMap.mulRight ℚ (schurFun ℚ nu) ∘ₗ (symmetricFunctions ℚ).val.toLinearMap
  let L₂ : symmetricFunctions ℚ →ₗ[ℚ] ℚ :=
    (∑ n ∈ Finset.range (M + 1), (hallInnerDeg ℚ n).flip (skewSchurFun ℚ lam nu)) ∘ₗ
      (symmetricFunctions ℚ).val.toLinearMap
  have hL₁ (g : symmetricFunctions ℚ) :
      L₁ g = hallInner ℚ (g * schurFun ℚ nu) (schurFun ℚ lam) := by
    simp [L₁, hallInner_eq_sum_of_degreeLE_right hN]
  have hL₂ (g : symmetricFunctions ℚ) : L₂ g = hallInner ℚ g (skewSchurFun ℚ lam nu) := by
    simp [L₂, hallInner_eq_sum_of_degreeLE_right hM]
  have hL : L₁ = L₂ := b.ext fun μ => by
    rw [hL₁, hL₂, hb,
      hallInner_hsymmPartFun_mul_schurFun (fun nu _ μ => schurFun_mul_esymmPartFun nu μ),
      hallInner_hsymmPartFun_skewSchurFun]
  simpa [hL₁, hL₂] using LinearMap.congr_fun hL ⟨f, hf⟩

/-- (7.60) (Theorem 7.15.4, p. 337). For all shapes `λ`, `μ`, `ν`,
`⟨s_μ s_ν, s_λ⟩ = ⟨s_μ, s_{λ/ν}⟩`. -/
@[enumerative_combinatorics "thm_7_15_4b"]
theorem hallInner_schurFun_mul_schurFun (lam mu nu : YoungDiagram) :
    hallInner ℚ (schurFun ℚ mu * schurFun ℚ nu) (schurFun ℚ lam) =
      hallInner ℚ (schurFun ℚ mu) (skewSchurFun ℚ lam nu) :=
  hallInner_mul_schurFun (schurFun_mem mu) lam nu

/-- **Theorem 7.15.6** (p. 338). For all shapes `λ`, `ν`, `ω s_{λ/ν} = s_{λ'/ν'}`. Stated over
any commutative ring (the book works over `ℚ`). -/
@[enumerative_combinatorics "thm_7_15_6"]
theorem omegaInvolution_skewSchurFun (lam nu : YoungDiagram) :
    omegaInvolution R (skewSchurFun R lam nu) = skewSchurFun R lam.transpose nu.transpose := by
  -- over `ℚ`, from Theorem 7.15.4: `ω` is an isometric involution of `Λ` and the scalar product
  -- is positive definite
  have hQ (lam nu : YoungDiagram) :
      omegaInvolution ℚ (skewSchurFun ℚ lam nu) =
        skewSchurFun ℚ lam.transpose nu.transpose := by
    have hs := skewSchurFun_mem (R := ℚ) lam nu
    have hA := (omega_spec ℚ).1 _ hs
    have hB := skewSchurFun_mem (R := ℚ) lam.transpose nu.transpose
    have key (f : MvPowerSeries ℕ ℚ) (hf : f ∈ symmetricFunctions ℚ) :
        hallInner ℚ f (omegaInvolution ℚ (skewSchurFun ℚ lam nu)) =
          hallInner ℚ f (skewSchurFun ℚ lam.transpose nu.transpose) := by
      have hωf := (omega_spec ℚ).1 f hf
      calc hallInner ℚ f (omegaInvolution ℚ (skewSchurFun ℚ lam nu))
          = hallInner ℚ (omegaInvolution ℚ (omegaInvolution ℚ f))
              (omegaInvolution ℚ (skewSchurFun ℚ lam nu)) := by
            rw [omegaInvolution_omegaInvolution ℚ hf]
        _ = hallInner ℚ (omegaInvolution ℚ f) (skewSchurFun ℚ lam nu) :=
            hallInner_omegaInvolution hωf hs
        _ = hallInner ℚ (omegaInvolution ℚ f * schurFun ℚ nu) (schurFun ℚ lam) :=
            (hallInner_mul_schurFun hωf lam nu).symm
        _ = hallInner ℚ (omegaInvolution ℚ (omegaInvolution ℚ f * schurFun ℚ nu))
              (omegaInvolution ℚ (schurFun ℚ lam)) :=
            (hallInner_omegaInvolution (mul_mem hωf (schurFun_mem nu)) (schurFun_mem lam)).symm
        _ = hallInner ℚ (f * schurFun ℚ nu.transpose) (schurFun ℚ lam.transpose) := by
            rw [(omega_spec ℚ).2.1 _ hωf _ (schurFun_mem nu),
              omegaInvolution_omegaInvolution ℚ hf, omegaInvolution_schurFun,
              omegaInvolution_schurFun]
        _ = hallInner ℚ f (skewSchurFun ℚ lam.transpose nu.transpose) :=
            hallInner_mul_schurFun hf _ _
    have hAB := sub_mem hA hB
    obtain ⟨N, hN⟩ := exists_degreeLE_of_mem hAB
    have h0 : hallInner ℚ (omegaInvolution ℚ (skewSchurFun ℚ lam nu) -
        skewSchurFun ℚ lam.transpose nu.transpose) (omegaInvolution ℚ (skewSchurFun ℚ lam nu) -
        skewSchurFun ℚ lam.transpose nu.transpose) = 0 := by
      rw [hallInner_sub_right hN, key _ hAB, sub_self]
    exact sub_eq_zero.1 ((hallInner_self_nonneg_and_eq_zero_iff hAB).2.1 h0)
  -- over `ℤ ⊆ ℚ`, and then over every commutative ring, since `ω` commutes with every change of
  -- coefficient ring on `Λ`
  have hZ : omegaInvolution ℤ (skewSchurFun ℤ lam nu) =
      skewSchurFun ℤ lam.transpose nu.transpose := by
    apply map_intCast_injective
    rw [← omegaInvolution_map _ (skewSchurFun_mem lam nu), map_skewSchurFun, map_skewSchurFun,
      hQ]
  rw [← map_skewSchurFun (Int.castRingHom R), omegaInvolution_map _ (skewSchurFun_mem lam nu), hZ,
    map_skewSchurFun]

end EnumerativeCombinatorics
