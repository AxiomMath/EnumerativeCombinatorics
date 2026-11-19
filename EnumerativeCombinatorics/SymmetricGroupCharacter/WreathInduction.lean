/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricGroupCharacter.InducedCharacteristic
public import EnumerativeCombinatorics.SymmetricGroupCharacter.WreathCycles
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.Substitution
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.ExpandPow
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSumHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.PowerSumCoordinate

/-!
# The characteristic map of a character induced from the wreath product

Theorem A2.8 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 449: for
characters `χ` of `𝔖_k` and `θ` of `𝔖_m`,
`ch ind_{N(𝔖_k^m)}^{𝔖_{km}} (χ § θ) = (ch θ)[ch χ]`.

The proof is the standard one (Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I,
Appendix A). Writing `F = ch χ`, the characteristic map of the induced function is
`(1/#G) ∑_{(f, v)} ψ(f, v) p_{ρ(φ(f, v))}`. For fixed `v` with cycle representatives `R`, the
cycle formula for `χ § θ` and the cycle type of the block embedding factor each summand as
`θ(v) ∏_{i ∈ R} χ(g_i) p_{ρ(g_i)}(x_1^{r_i}, x_2^{r_i}, …)`; summing over the base group gives
`(k!)^m θ(v) ∏_{i ∈ R} F(x_1^{r_i}, …) = (k!)^m θ(v) p_{ρ(v)}[F]`, and the linearity of the
plethysm in its outer argument finishes the proof.

## Main results

* `charMap_indClassFun_wreathChar`: Theorem A2.8.

The two power-sum identities it uses, `expandPow_psumPartFun` (`p_μ(x_1^r, x_2^r, …) =
∏_{a ∈ μ} p_{r a}` for `r ≥ 1`) and `plethysm_psumPartFun` (`p_μ[F] = ∏_{a ∈ μ} F(x_1^a,
x_2^a, …)`), are in `EnumerativeCombinatorics.SymmetricFunction.Plethysm.ExpandPow` and
`EnumerativeCombinatorics.SymmetricFunction.Plethysm.PowerSumCoordinate`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section ThmA28

open Finset

variable {k m : ℕ}

/-- The characteristic map takes values in `Λ`. -/
theorem charMap_mem_symmetricFunctions (n : ℕ) (f : Equiv.Perm (Fin n) → ℚ) :
    charMap n f ∈ symmetricFunctions ℚ :=
  Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun w _ => Subalgebra.smul_mem _
    (mem_symmetricFunctions_of_mem_symmetricFunctionsDeg ℚ
      (psumPartFun_mem_symmetricFunctionsDeg ℚ w.partition)) _) _

/-- The plethysm `g[F]` with `F ∈ Λ` is `ℚ`-linear in `g ∈ Λ`, for finite sums. -/
theorem plethysm_sum_smul {ι : Type*} {F : MvPowerSeries ℕ ℚ} (hF : F ∈ symmetricFunctions ℚ)
    (s : Finset ι) (c : ι → ℚ) (g : ι → MvPowerSeries ℕ ℚ)
    (hg : ∀ i ∈ s, g i ∈ symmetricFunctions ℚ) :
    plethysm (∑ i ∈ s, c i • g i) F = ∑ i ∈ s, c i • plethysm (g i) F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := plethysm_smul_add_smul (Subalgebra.zero_mem _) (Subalgebra.zero_mem _) hF 0 0
    simpa using h
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih fun i hi => hg i (mem_insert_of_mem hi)]
    have hs : ∑ i ∈ s, c i • g i ∈ symmetricFunctions ℚ :=
      Subalgebra.sum_mem _ fun i hi => Subalgebra.smul_mem _ (hg i (mem_insert_of_mem hi)) _
    have h := plethysm_smul_add_smul (hg a (mem_insert_self a s)) hs hF (c a) 1
    simpa using h

/-- Expanding the sum defining `k! ch χ`: `∑_g χ(g) p_{ρ(g)}(x_1^r, …) = k! (ch χ)(x_1^r, …)`. -/
theorem sum_smul_expandPow_psumPartFun (r : ℕ) (χ : Equiv.Perm (Fin k) → ℚ) :
    ∑ g, χ g • expandPow r (psumPartFun ℚ g.partition) =
      (k.factorial : ℚ) • expandPow r (charMap k χ) := by
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [charMap, expandPow_smul, expandPow_sum, smul_smul,
    mul_inv_cancel₀ hk, one_smul]
  exact sum_congr rfl fun g _ => (expandPow_smul _ _ _).symm

/-- The value of the wreath character through the cycle formula, in `ℚ`. -/
theorem psi_eq_prod (σ : FDRep ℂ (Equiv.Perm (Fin k))) (ρ : FDRep ℂ (Equiv.Perm (Fin m)))
    (χ : Equiv.Perm (Fin k) → ℚ) (hχ : ∀ w, (χ w : ℂ) = σ.character w)
    (θ : Equiv.Perm (Fin m) → ℚ) (hθ : ∀ v, (θ v : ℂ) = ρ.character v)
    (ψ : Wreath k m → ℚ) (hψ : ∀ x, (ψ x : ℂ) = wreathChar σ ρ x) (x : Wreath k m)
    {R : Finset (Fin m)} (hR : IsCycleReps x.right R) :
    ψ x = θ x.right * ∏ i ∈ R, χ (wreathCycleProduct x i) := by
  apply Rat.cast_injective (α := ℂ)
  rw [hψ, wreathChar_eq_prod σ ρ x hR]
  push_cast
  simp only [hθ, hχ]

/-- The power sum of the cycle type of the block embedding of `x`, factored over the cycle
representatives `R` of `x.right`. -/
theorem psumPartFun_wreathToPerm (x : Wreath k m) {R : Finset (Fin m)}
    (hR : IsCycleReps x.right R) :
    psumPartFun ℚ (wreathToPerm k m x).partition =
      ∏ i ∈ R, expandPow (Function.minimalPeriod x.right i)
        (psumPartFun ℚ (wreathCycleProduct x i).partition) := by
  rw [psumPartFun, parts_partition_wreathToPerm x hR, ← Multiset.coe_mapAddMonoidHom, map_sum,
    Multiset.prod_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [expandPow_psumPartFun (minimalPeriod_perm_pos _ _), Multiset.coe_mapAddMonoidHom,
    Multiset.map_map]
  rfl

/-- The sum over the base group, for a fixed top permutation `v`. -/
theorem sum_fiber (σ : FDRep ℂ (Equiv.Perm (Fin k))) (ρ : FDRep ℂ (Equiv.Perm (Fin m)))
    (χ : Equiv.Perm (Fin k) → ℚ) (hχ : ∀ w, (χ w : ℂ) = σ.character w)
    (θ : Equiv.Perm (Fin m) → ℚ) (hθ : ∀ v, (θ v : ℂ) = ρ.character v)
    (ψ : Wreath k m → ℚ) (hψ : ∀ x, (ψ x : ℂ) = wreathChar σ ρ x) (v : Equiv.Perm (Fin m)) :
    ∑ f : Fin m → Equiv.Perm (Fin k),
        ψ ⟨f, v⟩ • psumPartFun ℚ (wreathToPerm k m ⟨f, v⟩).partition =
      ((k.factorial : ℚ) ^ m * θ v) • plethysm (psumPartFun ℚ v.partition) (charMap k χ) := by
  obtain ⟨R, hR⟩ := exists_isCycleReps v
  set E : Fin m → Equiv.Perm (Fin k) → MvPowerSeries ℕ ℚ := fun i g =>
    MvPowerSeries.C (χ g) * expandPow (Function.minimalPeriod v i) (psumPartFun ℚ g.partition)
  have key : ∀ f : Fin m → Equiv.Perm (Fin k),
      ψ ⟨f, v⟩ • psumPartFun ℚ (wreathToPerm k m ⟨f, v⟩).partition =
        MvPowerSeries.C (θ v) * ∏ i ∈ R, E i (wreathCycleProduct (⟨f, v⟩ : Wreath k m) i) := by
    intro f
    rw [psi_eq_prod σ ρ χ hχ θ hθ ψ hψ _ hR, psumPartFun_wreathToPerm _ hR,
      MvPowerSeries.smul_eq_C_mul, map_mul, map_prod, mul_assoc, ← prod_mul_distrib]
  have hE : ∀ i, ∑ g, E i g =
      (k.factorial : MvPowerSeries ℕ ℚ) * expandPow (Function.minimalPeriod v i) (charMap k χ) := by
    intro i
    simp only [E, ← MvPowerSeries.smul_eq_C_mul]
    rw [sum_smul_expandPow_psumPartFun, MvPowerSeries.smul_eq_C_mul, map_natCast]
  have hP : ∏ i ∈ R, expandPow (Function.minimalPeriod v i) (charMap k χ) =
      plethysm (psumPartFun ℚ v.partition) (charMap k χ) := by
    rw [plethysm_psumPartFun, psumPartPlethysm,
      parts_partition_eq_map_minimalPeriod v hR, Multiset.map_map, prod_eq_multiset_prod]
    rfl
  have hcard : R.card ≤ m := (card_le_univ R).trans_eq (Fintype.card_fin m)
  rw [sum_congr rfl fun f _ => key f, ← mul_sum, sum_prod_wreathCycleProduct v hR E]
  simp only [hE]
  rw [prod_mul_distrib, prod_const, ← mul_assoc ((k.factorial : MvPowerSeries ℕ ℚ) ^ (m - #R)),
    pow_sub_mul_pow _ hcard, hP, MvPowerSeries.smul_eq_C_mul, map_mul, map_pow, map_natCast]
  ring

/-- Theorem A2.8 (p. 449): if `χ` is the character of a representation `σ` of `𝔖_k` and `θ`
the character of a representation `ρ` of `𝔖_m`, then
`ch ind_{N(𝔖_k^m)}^{𝔖_{km}} (χ § θ) = (ch θ)[ch χ]`. The normalizer `N(𝔖_k^m)` is the image of
the injective block embedding `wreathToPerm k m` of `𝔖_k § 𝔖_m`, so inducing along that
embedding is inducing from `N(𝔖_k^m)`. The characters are taken `ℚ`-valued, as `charMap`
requires; the function `ψ` is determined by `hψ`, and it exists because `χ^σ § χ^ρ` is
`ℚ`-valued (`exists_rat_wreathChar`). -/
@[enumerative_combinatorics "thm_7A2_8"]
theorem charMap_indClassFun_wreathChar (σ : FDRep ℂ (Equiv.Perm (Fin k)))
    (ρ : FDRep ℂ (Equiv.Perm (Fin m)))
    (χ : Equiv.Perm (Fin k) → ℚ) (hχ : ∀ w, (χ w : ℂ) = σ.character w)
    (θ : Equiv.Perm (Fin m) → ℚ) (hθ : ∀ v, (θ v : ℂ) = ρ.character v)
    (ψ : Wreath k m → ℚ) (hψ : ∀ x, (ψ x : ℂ) = wreathChar σ ρ x) :
    charMap (k * m) (indClassFun (wreathToPerm k m) ψ) =
      plethysm (charMap m θ) (charMap k χ) := by
  have hcardW : (Fintype.card (Wreath k m) : ℚ) = (k.factorial : ℚ) ^ m * m.factorial := by
    rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hsum : ∑ x : Wreath k m, ψ x • psumPartFun ℚ (wreathToPerm k m x).partition =
      ∑ v : Equiv.Perm (Fin m), ∑ f : Fin m → Equiv.Perm (Fin k),
        ψ ⟨f, v⟩ • psumPartFun ℚ (wreathToPerm k m ⟨f, v⟩).partition := by
    rw [← Fintype.sum_prod_type_right']
    exact Fintype.sum_equiv SemidirectProduct.equivProd _ _ fun _ => rfl
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hθsum : charMap m θ =
      ∑ v, ((m.factorial : ℚ)⁻¹ * θ v) • psumPartFun ℚ v.partition := by
    simp only [charMap, smul_sum, smul_smul]
  rw [charMap_indClassFun_eq_sum, hcardW, hsum, hθsum,
    plethysm_sum_smul (charMap_mem_symmetricFunctions k χ) _ _ _ fun w _ =>
      mem_symmetricFunctions_of_mem_symmetricFunctionsDeg ℚ
        (psumPartFun_mem_symmetricFunctionsDeg ℚ w.partition),
    smul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_fiber σ ρ χ hχ θ hθ ψ hψ v, smul_smul]
  congr 1
  field_simp

end ThmA28

end EnumerativeCombinatorics

