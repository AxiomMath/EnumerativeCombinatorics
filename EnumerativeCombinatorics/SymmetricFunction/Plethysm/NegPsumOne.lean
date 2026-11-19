/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.ExpandPow
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.PowerSumCoordinate
public import EnumerativeCombinatorics.SymmetricFunction.Omega.PowerSum
public import EnumerativeCombinatorics.SymmetricFunction.Omega.Involution

/-!
# Plethysm with `-s_1` (Appendix 2 to Chapter 7)

For `f ∈ Λⁿ` write `f = ∑_{ρ ⊢ n} c_ρ p_ρ`. Since `p_a[-s_1] = -p_a`, the plethysm with `-s_1`
is `f[-s_1] = ∑_ρ c_ρ ∏_i (-p_{ρ_i}) = ∑_ρ c_ρ (-1)^{ℓ(ρ)} p_ρ`, while `ω p_ρ = ε_ρ p_ρ` with
`ε_ρ = (-1)^{n - ℓ(ρ)}` (Proposition 7.7.5). Hence `f[-s_1] = (-1)^n ω(f)`, (A2.163) of
Stanley, *Enumerative Combinatorics* Vol. 2, p. 448; for `f = h_n` this is
`h_n[-s_1] = (-1)^n e_n` (p. 447).

* `plethysm_hsymmFun_neg_psumFun_one`: `h_n[-s_1] = (-1)^n e_n` (p. 447);
* `plethysm_neg_psumFun_one`: (A2.163), `f[-s_1] = (-1)^n ω(f)` for `f ∈ Λⁿ` (p. 448).

Here `s_1 = p_1 = e_1 = x_1 + x_2 + ⋯`.

## Main results

* `plethysm_neg_psumFun_one`: `f[-s_1] = (-1)^n ω(f)` for `f ∈ Λⁿ`;
* `plethysm_hsymmFun_neg_psumFun_one`: `h_n[-s_1] = (-1)^n e_n`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section NegPsumOne

/-- For a multiset `s` of natural numbers, `(-1)^{|s|} = (-1)^{∑ s} (-1)^{#\{a ∈ s even\}}`. -/
theorem neg_one_pow_card_eq (s : Multiset ℕ) :
    (-1 : ℚ) ^ Multiset.card s =
      (-1 : ℚ) ^ s.sum * (-1 : ℚ) ^ Multiset.card (s.filter Even) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.filter_cons, pow_succ, ih, pow_add]
    rcases Nat.even_or_odd a with ha | ha
    · rw [if_pos ha, Multiset.singleton_add, Multiset.card_cons, ha.neg_one_pow]
      ring
    · rw [if_neg (Nat.not_even_iff_odd.2 ha), zero_add, ha.neg_one_pow]
      ring

/-- `(-1)^{ℓ(ρ)} = (-1)^n ε_ρ` for `ρ ⊢ n`. -/
theorem neg_one_pow_card_parts {n : ℕ} (rho : n.Partition) :
    (-1 : ℚ) ^ Multiset.card rho.parts = (-1 : ℚ) ^ n * (partitionSign rho : ℚ) := by
  rw [neg_one_pow_card_eq, rho.parts_sum, partitionSign]
  push_cast
  rfl

/-- `p_ρ[-s_1] = (-1)^{ℓ(ρ)} p_ρ`. -/
theorem psumPartPlethysm_neg_psumFun_one {n : ℕ} (rho : n.Partition) :
    psumPartPlethysm rho (-psumFun ℚ 1) =
      (-1 : ℚ) ^ Multiset.card rho.parts • psumPartFun ℚ rho := by
  have h : rho.parts.map (fun k => expandPow k (-psumFun ℚ 1)) =
      (rho.parts.map (psumFun ℚ)).map Neg.neg := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun a ha => by
      rw [Function.comp_apply, expandPow_neg, expandPow_psumFun (rho.parts_pos ha), mul_one]
  rw [psumPartPlethysm, h, Multiset.prod_map_neg, Multiset.card_map, psumPartFun,
    Algebra.smul_def, map_pow, map_neg, map_one]

/-- (A2.163) (p. 448): `f[-s_1] = (-1)^n ω(f)` for every `f ∈ Λⁿ`. -/
@[enumerative_combinatorics "lem_7A2_p448_eqA2_163"]
theorem plethysm_neg_psumFun_one {n : ℕ} {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctionsDeg ℚ n) :
    plethysm f (-psumFun ℚ 1) = (-1 : ℚ) ^ n • omegaInvolution ℚ f := by
  rw [plethysm_eq_plethysmDeg_of_homogeneous (Submodule.mem_inf.1 hf).2, plethysmDeg]
  conv_rhs => rw [eq_sum_basisCoord_psumPartFun_smul hf]
  simp only [map_sum, map_smul, omegaInvolution_psumPartFun, Finset.smul_sum,
    psumPartPlethysm_neg_psumFun_one, neg_one_pow_card_parts, smul_smul]
  refine Finset.sum_congr rfl fun rho _ => ?_
  congr 1
  ring

/-- `h_n[-s_1] = (-1)^n e_n` (p. 447): by Proposition 7.7.6,
`h_n[-s_1] = ∑_{λ ⊢ n} z_λ⁻¹ ∏_i (-p_{λ_i}) = ∑_{λ ⊢ n} z_λ⁻¹ (-1)^{ℓ(λ)} p_λ = (-1)^n e_n`. -/
@[enumerative_combinatorics "lem_7A2_p447_hn_neg_s1"]
theorem plethysm_hsymmFun_neg_psumFun_one (n : ℕ) :
    plethysm (hsymmFun ℚ n) (-psumFun ℚ 1) = (-1 : ℚ) ^ n • esymmFun ℚ n := by
  rw [plethysm_neg_psumFun_one (hsymmFun_mem_symmetricFunctionsDeg ℚ n),
    omegaInvolution_hsymmFun]

end NegPsumOne

end EnumerativeCombinatorics
