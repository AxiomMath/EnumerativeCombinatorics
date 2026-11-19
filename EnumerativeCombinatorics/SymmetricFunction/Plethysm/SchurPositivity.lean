/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.SchurFunAdd
public import EnumerativeCombinatorics.SymmetricFunction.SchurPositive
public import EnumerativeCombinatorics.SymmetricGroupCharacter.WreathInduction
public import EnumerativeCombinatorics.SymmetricGroupCharacter.WreathNormalizer
public import EnumerativeCombinatorics.SymmetricGroupCharacter.IrreducibleCharacter
public import EnumerativeCombinatorics.SymmetricGroupCharacter.Chi
public import EnumerativeCombinatorics.SymmetricGroupCharacter.PowerSumExpansion
public import EnumerativeCombinatorics.SymmetricGroupCharacter.YoungRule
public import EnumerativeCombinatorics.SymmetricFunction.Schur.LittlewoodRichardsonCoeff
public import EnumerativeCombinatorics.SymmetricGroupCharacter.InducedCharacteristic

/-!
# Plethysm preserves Schur positivity (Theorem A2.7)

Theorem A2.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 448: if `f` and
`g` are `ℕ`-linear combinations of Schur functions, so is the plethysm `g[f]`.

Theorem A2.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 448: if `f` and
`g` are `ℕ`-linear combinations of Schur functions, so is the plethysm `g[f]`
(`plethysm_mem_schurNatSpan`). Its steps are in `SymmetricFunction.Plethysm.PowerSumCoordinate`,
`SymmetricFunction.Plethysm.SchurFunAdd`, `SymmetricFunction.SchurPositive` and
`SymmetricGroupCharacter.InducedCharacteristic` (`charMap_indClassFun_mem_schurNatSpan`: the
characteristic of a character induced along a homomorphism `G → 𝔖_n` is an `ℕ`-linear combination
of Schur functions).

## Main results

* `plethysm_add`: `(g₁ + g₂)[f] = g₁[f] + g₂[f]` for `g₁, g₂` of bounded degree;
* `plethysm_schurFun_schurFun_mem_schurNatSpan`: `s_λ[s_μ] ∈ 𝒩`, from Theorem A2.8;
* `plethysm_schurFun_mem_schurNatSpan`: `s_λ[f] ∈ 𝒩` for `f ∈ 𝒩`;
* `plethysm_mem_schurNatSpan`: Theorem A2.7.

## Implementation notes

The book derives Theorem A2.7 from the classification of the polynomial representations of
`GL(m, ℂ)`. Here it is derived from Theorem A2.8: for `λ ⊢ m` and `μ ⊢ k`, the plethysm
`s_λ[s_μ] = (ch χ^λ)[ch χ^μ]` is the characteristic of the character of `𝔖_{km}` induced from the
wreath product `𝔖_k § 𝔖_m` along its block embedding, hence a nonnegative integral combination of
Schur functions. Additivity of the plethysm in the inner argument (via the Littlewood-Richardson
coefficients) and in the outer argument extends this to all of `𝒩`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section SchurPositivity

open Finset MvPowerSeries

/-- Every `ℕ`-linear combination of Schur functions is a symmetric function. -/
theorem mem_symmetricFunctions_of_mem_schurNatSpan {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ schurNatSpan) : f ∈ symmetricFunctions ℚ := by
  refine (AddSubmonoid.closure_le (S := (symmetricFunctions ℚ).toAddSubmonoid)).mpr ?_ hf
  rintro _ ⟨lam, rfl⟩
  exact (Submodule.mem_inf.mp (schurFun_mem_symmetricFunctionsDeg_card_cells ℚ lam)).1

/-- A natural number, as a constant series, is an `ℕ`-linear combination of Schur functions. -/
theorem C_natCast_mem_schurNatSpan (c : ℕ) :
    MvPowerSeries.C (c : ℚ) ∈ schurNatSpan := by
  have h : MvPowerSeries.C (c : ℚ) = c • schurFun ℚ ⊥ := by
    rw [schurFun_bot, nsmul_eq_mul, mul_one, map_natCast]
  rw [h]
  exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self _)) c

/-- The degree-`k` piece of the plethysm is additive in the outer series. -/
theorem plethysmDeg_add (k : ℕ) (g₁ g₂ f : MvPowerSeries ℕ ℚ) :
    plethysmDeg k (g₁ + g₂) f = plethysmDeg k g₁ f + plethysmDeg k g₂ f := by
  simp only [plethysmDeg, ← sum_add_distrib, ← add_smul]
  refine sum_congr rfl fun lam _ => ?_
  have h := basisCoord_smul_add_smul 1 1 g₁ g₂ lam
  simp only [one_smul, one_mul] at h
  rw [h]

/-- The degree-`k` piece of `g[f]` vanishes when `g` has degree at most `N < k`. -/
theorem plethysmDeg_eq_zero_of_degreeLE {N k : ℕ} (hk : N < k) {g : MvPowerSeries ℕ ℚ}
    (hg : DegreeLE ℚ N g) (f : MvPowerSeries ℕ ℚ) : plethysmDeg k g f = 0 := by
  refine sum_eq_zero fun lam _ => ?_
  have : basisCoord ℚ (psumPartFun ℚ) g lam = 0 :=
    sum_eq_zero fun μ _ => by rw [hg _ (by rwa [degree_partitionExp]), zero_mul]
  rw [this, zero_smul]

/-- For `g` of bounded degree, only finitely many degree pieces of `g[f]` contribute to a given
coefficient. -/
theorem finite_support_coeff_plethysmDeg {g : MvPowerSeries ℕ ℚ} (hg : g ∈ boundedDegree ℚ)
    (f : MvPowerSeries ℕ ℚ) (d : ℕ →₀ ℕ) :
    (Function.support fun k => coeff d (plethysmDeg k g f)).Finite := by
  obtain ⟨N, hN⟩ := hg
  refine (Set.finite_Iic N).subset fun k hk => ?_
  rw [Set.mem_Iic]
  by_contra h
  exact hk (by simp only [plethysmDeg_eq_zero_of_degreeLE (not_le.mp h) hN, map_zero])

/-- The plethysm is additive in outer series of bounded degree:
`(g₁ + g₂)[f] = g₁[f] + g₂[f]`. -/
theorem plethysm_add {g₁ g₂ : MvPowerSeries ℕ ℚ} (hg₁ : g₁ ∈ boundedDegree ℚ)
    (hg₂ : g₂ ∈ boundedDegree ℚ) (f : MvPowerSeries ℕ ℚ) :
    plethysm (g₁ + g₂) f = plethysm g₁ f + plethysm g₂ f := by
  ext d
  change ∑ᶠ k : ℕ, coeff d (plethysmDeg k (g₁ + g₂) f) =
    ∑ᶠ k : ℕ, coeff d (plethysmDeg k g₁ f) + ∑ᶠ k : ℕ, coeff d (plethysmDeg k g₂ f)
  simp only [plethysmDeg_add, map_add]
  exact finsum_add_distrib (finite_support_coeff_plethysmDeg hg₁ f d)
    (finite_support_coeff_plethysmDeg hg₂ f d)

/-- `s_λ[c] ∈ 𝒩` for every natural number `c`, since `s_λ(1^c)` counts tableaux. -/
theorem plethysm_schurFun_natCast_mem_schurNatSpan (lam : YoungDiagram) (c : ℕ) :
    plethysm (schurFun ℚ lam) (c : MvPowerSeries ℕ ℚ) ∈ schurNatSpan := by
  have hhom : ∀ d, coeff d (schurFun ℚ lam) ≠ 0 → d.degree = lam.cells.card := by
    intro d hd
    have h := (Submodule.mem_inf.mp (schurFun_mem_symmetricFunctionsDeg_card_cells ℚ lam)).2
    have h' : coeff d (schurFun ℚ lam) =
        coeff d (homogeneousComponent lam.cells.card (schurFun ℚ lam)) := congrArg (coeff d) h
    rw [coeff_homogeneousComponent] at h'
    by_contra hne
    exact hd (by rw [h', if_neg hne])
  rw [plethysm_schurFun_natCast,
    evalOnes_eq_sum_finsuppAntidiag ℚ c lam.cells.card _ hhom]
  have h : ∑ d ∈ (range c).finsuppAntidiag lam.cells.card, coeff d (schurFun ℚ lam) =
      ((∑ d ∈ (range c).finsuppAntidiag lam.cells.card, kostka lam d : ℕ) : ℚ) := by
    push_cast
    rfl
  rw [h]
  exact C_natCast_mem_schurNatSpan _

/-- `s_λ[s_μ] ∈ 𝒩`: by Theorem A2.8 it is the characteristic of a character induced from
`𝔖_k § 𝔖_m` to `𝔖_{km}`. -/
theorem plethysm_schurFun_schurFun_mem_schurNatSpan (lam mu : YoungDiagram) :
    plethysm (schurFun ℚ lam) (schurFun ℚ mu) ∈ schurNatSpan := by
  obtain ⟨lam', hlam⟩ := exists_youngDiagramOf_eq lam rfl
  obtain ⟨mu', hmu⟩ := exists_youngDiagramOf_eq mu rfl
  obtain ⟨σ, -, hσ⟩ := exists_simple_character_eq_chi mu'
  obtain ⟨ρ, -, hρ⟩ := exists_simple_character_eq_chi lam'
  have hχ : ∀ w, ((chi mu' w : ℚ) : ℂ) = σ.character w := fun w => by
    rw [hσ, Rat.cast_intCast]
  have hθ : ∀ v, ((chi lam' v : ℚ) : ℂ) = ρ.character v := fun v => by
    rw [hρ, Rat.cast_intCast]
  obtain ⟨ψ, hψ⟩ := exists_rat_wreathChar σ ρ _ hχ _ hθ
  have h := charMap_indClassFun_wreathChar σ ρ _ hχ _ hθ ψ hψ
  rw [charMap_chi, charMap_chi, hlam, hmu] at h
  rw [← h]
  exact charMap_indClassFun_mem_schurNatSpan (wreathToPerm _ _)
    (FDRep.of (wreathRep σ ρ)) ψ
    fun x => (hψ x).trans rfl

/-- The Littlewood-Richardson coefficient `c^λ_{μν}`, for `μ ⊢ a`, `ν ⊢ b` and `λ ⊢ N = a + b`,
is a natural number. -/
theorem exists_lrCoeff_eq_natCast_of_add_eq {a b N : ℕ} (h : a + b = N) (lam : N.Partition)
    (mu : a.Partition) (nu : b.Partition) :
    ∃ c : ℕ, lrCoeff (youngDiagramOf lam) (youngDiagramOf mu) (youngDiagramOf nu) = c := by
  subst h
  have h0 := lrCoeff_nonneg mu nu lam
  obtain ⟨c, hc⟩ := exists_lrCoeff_eq_intCast (youngDiagramOf lam) (youngDiagramOf mu)
    (youngDiagramOf nu)
  rw [hc] at h0 ⊢
  refine ⟨c.toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast h0)]

/-- `s_λ[f] ∈ 𝒩` for every `f ∈ 𝒩` and every Young diagram `λ`. -/
theorem plethysm_schurFun_mem_schurNatSpan {f : MvPowerSeries ℕ ℚ} (hf : f ∈ schurNatSpan)
    (lam : YoungDiagram) : plethysm (schurFun ℚ lam) f ∈ schurNatSpan := by
  induction hf using AddSubmonoid.closure_induction generalizing lam with
  | mem f hf =>
    obtain ⟨mu, rfl⟩ := hf
    exact plethysm_schurFun_schurFun_mem_schurNatSpan lam mu
  | zero => simpa using plethysm_schurFun_natCast_mem_schurNatSpan lam 0
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨lam', hlam⟩ := exists_youngDiagramOf_eq lam rfl
    rw [← hlam, plethysm_schurFun_add]
    refine sum_mem fun a ha => sum_mem fun mu _ => sum_mem fun nu _ => ?_
    obtain ⟨c, hc⟩ := exists_lrCoeff_eq_natCast_of_add_eq
      (by rw [mem_range] at ha; omega : a + (lam.cells.card - a) = lam.cells.card) lam' mu nu
    rw [hc, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (mul_mem_schurNatSpan (h₁ _) (h₂ _)) c

/-- Theorem A2.7 (p. 448): if `f` and `g` are `ℕ`-linear combinations of Schur functions, then the
plethysm `g[f]` is also an `ℕ`-linear combination of Schur functions.

The book proves this through polynomial representations of `GL(n, ℂ)`; the proof here goes
instead through Theorem A2.8, the characteristic of an induced character from the wreath product
`𝔖_k ≀ 𝔖_m`, which exhibits `g[f]` for `f, g` characteristics of characters as the characteristic
of a character. -/
@[enumerative_combinatorics "thm_7A2_7"]
theorem plethysm_mem_schurNatSpan {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ schurNatSpan)
    (hg : g ∈ schurNatSpan) : plethysm g f ∈ schurNatSpan := by
  induction hg using AddSubmonoid.closure_induction with
  | mem g hg =>
    obtain ⟨lam, rfl⟩ := hg
    exact plethysm_schurFun_mem_schurNatSpan hf lam
  | zero =>
    have h := plethysm_add (zero_mem (boundedDegree ℚ)) (zero_mem (boundedDegree ℚ)) f
    rw [add_zero, left_eq_add] at h
    rw [h]
    exact zero_mem _
  | add g₁ g₂ hg₁ hg₂ h₁ h₂ =>
    rw [plethysm_add (mem_symmetricFunctions_of_mem_schurNatSpan hg₁).2
      (mem_symmetricFunctions_of_mem_schurNatSpan hg₂).2]
    exact add_mem h₁ h₂

end SchurPositivity

end EnumerativeCombinatorics
