/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Schur.LittlewoodRichardsonCoeff
public import EnumerativeCombinatorics.SymmetricGroupCharacter.YoungRule
public import EnumerativeCombinatorics.SymmetricGroupCharacter.PowerSumExpansion
public import EnumerativeCombinatorics.SymmetricFunction.DualCauchyIdentity
public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSum

/-!
# Schur-positive symmetric functions (Section 7.18, Appendix 2 to Chapter 7)

The Littlewood-Richardson coefficient `c^λ_{μν} = ⟨s_λ, s_μ s_ν⟩` vanishes unless
`|λ| = |μ| + |ν|`: expanding `s_μ s_ν = ∑_{ρ ⊢ |μ| + |ν|} c^ρ_{μν} s_ρ` ((7.64)), the
orthonormality of the Schur functions leaves no term when `|λ| ≠ |μ| + |ν|`. Combined with
Corollary 7.18.6 (`lrCoeff_nonneg`), this gives `c^λ_{μν} ≥ 0` for all shapes `λ, μ, ν`
(Stanley, *Enumerative Combinatorics* Vol. 2, Appendix 2, p. 446).

Two facts used in the proof of Theorem A2.7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 448.

* The `ℕ`-linear combinations of Schur functions are closed under products: by (7.64),
  `s_μ s_ν = ∑_λ c^λ_{μν} s_λ`, and the Littlewood-Richardson coefficients `c^λ_{μν}` are
  integers (p. 338) and nonnegative (Corollary 7.18.6), hence natural numbers.
* In `ℚ[[x, y]]` the products `p_α(x) p_β(y)` are linearly independent: more generally, for any
  linearly independent family `v` of series in `K[[x]]`, the products `v_i(x) v_j(y)` are linearly
  independent, by comparing the coefficients of `x^γ y^δ`.

Two facts about the Littlewood-Richardson coefficients `c^λ_{μν}` used in Appendix 2 to Chapter 7
of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 446, where `c^λ_{μν}` is
taken for all shapes `λ, μ, ν`:

* `lrCoeff_eq_zero_of_card_ne`: `c^λ_{μν} = 0` unless `|λ| = |μ| + |ν|`;
* `lrCoeff_nonneg'`: `c^λ_{μν} ≥ 0` for all `λ, μ, ν`.

* `mul_mem_schurNatSpan`: `ℕ`-linear combinations of Schur functions are closed under products;
* `linearIndependent_xVars_psumPartFun_mul_yVars_psumPartFun`: the products `p_α(x) p_β(y)` are
  linearly independent (p. 448).

## Main results

* `EnumerativeCombinatorics.lrCoeff_eq_zero_of_card_ne`: `c^λ_{μν} = 0` unless
  `|λ| = |μ| + |ν|`;
* `EnumerativeCombinatorics.lrCoeff_nonneg'`: `c^λ_{μν} ≥ 0`.

* `mul_mem_schurNatSpan`: `schurNatSpan` is closed under multiplication.
* `linearIndependent_xVars_mul_yVars`: products of a linearly independent family in
  two alphabets are linearly independent.
* `linearIndependent_xVars_psumPartFun_mul_yVars_psumPartFun`: the products
  `p_α(x) p_β(y)`, `(α, β) ∈ Par × Par`, are linearly independent over `ℚ`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section LittlewoodRichardson

/-- A Littlewood-Richardson coefficient vanishes unless the sizes add up (used on p. 446, where
`c^λ_{μν}` is taken for all `λ, μ, ν`): if `|λ| ≠ |μ| + |ν|`, then `c^λ_{μν} = 0`. No Chapter 7
declaration states this; (7.64) (`schurFun_mul_schurFun_eq_sum_lrCoeff_smul`, in
`EnumerativeCombinatorics.SymmetricFunction.Schur.LittlewoodRichardsonCoeff`)
mentions it only in its docstring. -/
@[enumerative_combinatorics "lem_7A2_p446_lr_coeff_degree"]
theorem lrCoeff_eq_zero_of_card_ne {lam mu nu : YoungDiagram}
    (h : lam.cells.card ≠ mu.cells.card + nu.cells.card) : lrCoeff lam mu nu = 0 := by
  rw [lrCoeff, schurFun_mul_schurFun_eq_sum_lrCoeff_smul,
    hallInner_sum_smul_right _ (schurFun_mem_symmetricFunctions lam)
      fun _ => schurFun_mem_symmetricFunctions _]
  refine Finset.sum_eq_zero fun rho _ => ?_
  rw [hallInner_schurFun_schurFun, if_neg, mul_zero]
  rintro rfl
  exact h (card_cells_youngDiagramOf rho)

/-- The Littlewood-Richardson coefficients are nonnegative (p. 446): `c^λ_{μν} ≥ 0` for all
shapes `λ, μ, ν`. When `|λ| = |μ| + |ν|` this is Corollary 7.18.6 (`lrCoeff_nonneg`); in the
other cases `c^λ_{μν} = 0`, since `s_λ` and `s_μ s_ν` are homogeneous of different degrees. -/
@[enumerative_combinatorics "cor_7A2_p446_lr_nonneg"]
theorem lrCoeff_nonneg' (lam mu nu : YoungDiagram) : 0 ≤ lrCoeff lam mu nu := by
  by_cases h : lam.cells.card = mu.cells.card + nu.cells.card
  · obtain ⟨a, ha⟩ := exists_youngDiagramOf_eq mu rfl
    obtain ⟨b, hb⟩ := exists_youngDiagramOf_eq nu rfl
    obtain ⟨c, hc⟩ := exists_youngDiagramOf_eq lam h
    rw [← ha, ← hb, ← hc]
    exact lrCoeff_nonneg a b c
  · exact (lrCoeff_eq_zero_of_card_ne h).ge

end LittlewoodRichardson

section SchurNatSpan

open Finset MvPowerSeries

/-- The Littlewood-Richardson coefficient `c^λ_{μν}`, for `λ ⊢ |μ| + |ν|`, is a natural number. -/
theorem exists_lrCoeff_eq_natCast (mu nu : YoungDiagram)
    (lam : (mu.cells.card + nu.cells.card).Partition) :
    ∃ c : ℕ, lrCoeff (youngDiagramOf lam) mu nu = c := by
  obtain ⟨p, -, hp⟩ := (bijOn_youngDiagramOf mu.cells.card).surjOn
    (show mu ∈ {κ : YoungDiagram | κ.cells.card = mu.cells.card} from rfl)
  obtain ⟨q, -, hq⟩ := (bijOn_youngDiagramOf nu.cells.card).surjOn
    (show nu ∈ {κ : YoungDiagram | κ.cells.card = nu.cells.card} from rfl)
  have h0 := lrCoeff_nonneg p q lam
  rw [hp, hq] at h0
  obtain ⟨c, hc⟩ := exists_lrCoeff_eq_intCast (youngDiagramOf lam) mu nu
  rw [hc] at h0 ⊢
  refine ⟨c.toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast h0)]

/-- The product of two Schur functions is an `ℕ`-linear combination of Schur functions. -/
theorem schurFun_mul_schurFun_mem_schurNatSpan (mu nu : YoungDiagram) :
    schurFun ℚ mu * schurFun ℚ nu ∈ schurNatSpan := by
  rw [schurFun_mul_schurFun_eq_sum_lrCoeff_smul]
  refine sum_mem fun lam _ => ?_
  obtain ⟨c, hc⟩ := exists_lrCoeff_eq_natCast mu nu lam
  rw [hc, Nat.cast_smul_eq_nsmul]
  exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self _)) c

/-- The product of two `ℕ`-linear combinations of Schur functions is an `ℕ`-linear combination of
Schur functions. -/
@[enumerative_combinatorics "lem_7A2_p448_schurNatSpan_mul"]
theorem mul_mem_schurNatSpan {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ schurNatSpan)
    (hg : g ∈ schurNatSpan) : f * g ∈ schurNatSpan := by
  induction hf using AddSubmonoid.closure_induction with
  | mem f hf =>
    obtain ⟨mu, rfl⟩ := hf
    induction hg using AddSubmonoid.closure_induction with
    | mem g hg =>
      obtain ⟨nu, rfl⟩ := hg
      exact schurFun_mul_schurFun_mem_schurNatSpan mu nu
    | zero => simp
    | add g₁ g₂ _ _ h₁ h₂ => simpa [mul_add] using add_mem h₁ h₂
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ => simpa [add_mul] using add_mem h₁ h₂

/-- If `v` is a linearly independent family in `K[[x]]`, then the products `v_i(x) v_j(y)` are
linearly independent in `K[[x, y]]`. -/
theorem linearIndependent_xVars_mul_yVars {K ι : Type*} [Field K]
    {v : ι → MvPowerSeries ℕ K} (hv : LinearIndependent K v) :
    LinearIndependent K fun ij : ι × ι => xVars K (v ij.1) * yVars K (v ij.2) := by
  classical
  rw [linearIndependent_iff']
  intro s g hs ij hij
  set A := s.image Prod.fst
  set B := s.image Prod.snd
  set g' : ι × ι → K := fun p => if p ∈ s then g p else 0
  have hsub : s ⊆ A ×ˢ B := fun p hp =>
    mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have hs' : ∑ a ∈ A, ∑ b ∈ B, g' (a, b) • (xVars K (v a) * yVars K (v b)) = 0 := by
    rw [← sum_product (f := fun p : ι × ι => g' p • (xVars K (v p.1) * yVars K (v p.2))),
      ← sum_subset hsub (fun p _ hp => by simp [g', hp])]
    rw [← hs]
    exact sum_congr rfl fun p hp => by simp [g', hp]
  -- the coefficient of `x^γ y^δ`
  have hcoeff (γ δ : ℕ →₀ ℕ) :
      ∑ a ∈ A, ∑ b ∈ B, g' (a, b) * (coeff γ (v a) * coeff δ (v b)) = 0 := by
    have := congrArg (coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, δ))) hs'
    simpa [map_sum, coeff_xVars_mul_yVars] using this
  have hrow (δ : ℕ →₀ ℕ) : ∀ a ∈ A, ∑ b ∈ B, g' (a, b) * coeff δ (v b) = 0 := by
    have hzero : ∑ a ∈ A, (∑ b ∈ B, g' (a, b) * coeff δ (v b)) • v a = 0 := by
      ext γ
      rw [map_sum, map_zero, ← hcoeff γ δ]
      refine sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, sum_mul]
      exact sum_congr rfl fun b _ => by ring
    exact linearIndependent_iff'.1 hv A _ hzero
  have hentry : ∀ a ∈ A, ∀ b ∈ B, g' (a, b) = 0 := by
    intro a ha
    have hzero : ∑ b ∈ B, g' (a, b) • v b = 0 := by
      ext δ
      rw [map_sum, map_zero, ← hrow δ a ha]
      exact sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
    exact linearIndependent_iff'.1 hv B _ hzero
  have := hentry ij.1 (mem_image_of_mem _ hij) ij.2 (mem_image_of_mem _ hij)
  simpa [g', hij] using this

/-- In `ℚ[[x, y]]`, the products `p_α(x) p_β(y)`, over all pairs of partitions `(α, β)` of
arbitrary sizes, are linearly independent over `ℚ`. -/
@[enumerative_combinatorics "lem_7A2_p448_psum_xy_independent"]
theorem linearIndependent_xVars_psumPartFun_mul_yVars_psumPartFun :
    LinearIndependent ℚ fun ab : Par × Par =>
      xVars ℚ (psumPartFun ℚ ab.1.2) * yVars ℚ (psumPartFun ℚ ab.2.2) := by
  obtain ⟨b, hb⟩ := exists_basis_psumPartFun_par
  have hli : LinearIndependent ℚ fun l : Par => psumPartFun ℚ l.2 := by
    rw [linearIndependent_iff']
    intro s g hs l hl
    refine linearIndependent_iff'.1 b.linearIndependent s g (Subtype.ext ?_) l hl
    rw [ZeroMemClass.coe_zero, ← hs, AddSubmonoidClass.coe_finsetSum]
    exact sum_congr rfl fun l _ => by rw [SetLike.val_smul, hb]
  exact linearIndependent_xVars_mul_yVars (v := fun l : Par => psumPartFun ℚ l.2) hli

end SchurNatSpan

end EnumerativeCombinatorics
