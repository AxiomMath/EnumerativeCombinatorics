/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Polyhedral.TriangulationPoset
public import EnumerativeCombinatorics.Polyhedral.TriangulationDecomposition

/-!
# Specializations and the valuation at infinity

Tools for Lemma 4.5.17 (ii) of Stanley, *Enumerative Combinatorics* Vol. 1, p. 559: the degree of
the specialization `E(λ^{a₁}, …, λ^{a_m})` is negative.

A power series `F ∈ ℤ[[x]]` *specializes* to `r ∈ ℚ(λ)` when `F · D = N` for polynomials `N, D`
with `D(λ^a) ≠ 0` and `r = N(λ^a) / D(λ^a)`. This value does not depend on `(N, D)`, and it is
additive and `ℤ`-linear in `F`. Degrees of rational functions are read off the valuation at
infinity `v_∞` of `ℚ(λ)`, for which `v_∞(r) = exp (deg r)` when `r ≠ 0`, so that a sum of
rational functions of negative degree again has negative degree (or is zero).

## Main definitions

* `EnumerativeCombinatorics.HasSpecRatValue`: `F` specializes to `r` at `xᵢ ↦ λ^{aᵢ}`.

## Main results

* `EnumerativeCombinatorics.HasSpecRatValue.eq`: the specialized value is unique.
* `EnumerativeCombinatorics.HasSpecRatValue.sum`: specialized values add up.
* `EnumerativeCombinatorics.intDegree_neg_of_inftyValuation_lt_one`: a nonzero rational
  function with `v_∞(r) < 1` has negative degree.
* `EnumerativeCombinatorics.level_pos_of_mem_solMonoid`: under the hypotheses of
  Lemma 4.5.17, every nonzero `β ∈ E` has positive level.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 1][stanley2011]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Polynomial

variable {ι : Type*}

section Valuation

/-- A nonzero rational function whose valuation at infinity is `< 1` has negative degree. -/
theorem intDegree_neg_of_inftyValuation_lt_one [DecidableEq (RatFunc ℚ)]
    {r : RatFunc ℚ} (hr : r ≠ 0) (hv : RatFunc.inftyValuation ℚ r < 1) : r.intDegree < 0 := by
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero ℚ hr,
    ← WithZero.exp_zero] at hv
  exact WithZero.exp_lt_exp.mp hv

/-- The valuation at infinity of an integer is at most `1`. -/
theorem inftyValuation_intCast_le_one [DecidableEq (RatFunc ℚ)] (n : ℤ) :
    RatFunc.inftyValuation ℚ (n : RatFunc ℚ) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [show (n : RatFunc ℚ) = RatFunc.C (n : ℚ) by simp,
      RatFunc.inftyValuation.C ℚ (by exact_mod_cast hn)]

/-- `v_∞(1 - λ^m) = exp m` for `0 < m`. -/
theorem inftyValuation_one_sub_X_zpow [DecidableEq (RatFunc ℚ)] {m : ℤ} (hm : 0 < m) :
    RatFunc.inftyValuation ℚ (1 - RatFunc.X ^ m) = WithZero.exp m := by
  have hlt : RatFunc.inftyValuation ℚ 1 < RatFunc.inftyValuation ℚ (RatFunc.X ^ m) := by
    rw [map_one, RatFunc.inftyValuation.X_zpow, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr hm
  rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hlt,
    RatFunc.inftyValuation.X_zpow]

/-- `exp` turns a finite sum of integers into the product of the `exp`s. -/
theorem withZeroExp_sum {J : Type*} (s : Finset J) (f : J → ℤ) :
    WithZero.exp (∑ j ∈ s, f j) = ∏ j ∈ s, WithZero.exp (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, WithZero.exp_add, ih]

/-- `λ^{∑ⱼ fⱼ} = ∏ⱼ λ^{fⱼ}` in `ℚ(λ)`. -/
theorem ratFuncX_zpow_sum {J : Type*} (s : Finset J) (f : J → ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ (∑ j ∈ s, f j) = ∏ j ∈ s, RatFunc.X ^ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add₀ RatFunc.X_ne_zero, ih]

end Valuation

section Specialization

variable [Fintype ι] in
/-- The specialization of the monomial `x^β` is `λ^{L(β)}`, `L(β) = ∑ aᵢβᵢ`. -/
theorem specRat_monoVec (a : ι → ℤ) (β : ι → ℕ) :
    specRat a (monoVec β) = RatFunc.X ^ (∑ i, a i * (β i : ℤ)) := by
  rw [specRat, monoVec, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    ratFuncX_zpow_sum]
  simp [← zpow_natCast, ← zpow_mul]

variable [Fintype ι] in
/-- The generating function of a finite set is the polynomial `∑_{β ∈ S} x^β`. -/
theorem setGF_eq_coe_sum_monoVec {S : Set (ι → ℕ)} (hS : S.Finite) :
    setGF S = ((∑ β ∈ hS.toFinset, monoVec β : MvPolynomial ι ℤ) : MvPowerSeries ι ℤ) := by
  classical
  ext d
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  change (if ⇑d ∈ S then (1 : ℤ) else 0) = _
  have hc : ∀ β : ι → ℕ, (Finsupp.equivFunOnFinite.symm β = d) = (⇑d = β) := fun β =>
    propext ⟨fun h => h ▸ by simp, fun h => by subst h; simp⟩
  simp only [monoVec, MvPolynomial.coeff_monomial, hc]
  rw [Finset.sum_ite_eq]
  simp [hS.mem_toFinset]

/-- `F ∈ ℤ[[x]]` specializes to `r ∈ ℚ(λ)` at `xᵢ ↦ λ^{aᵢ}`: `F · D = N` for polynomials with
`D(λ^a) ≠ 0` and `r = N(λ^a) / D(λ^a)`. -/
def HasSpecRatValue (a : ι → ℤ) (F : MvPowerSeries ι ℤ) (r : RatFunc ℚ) : Prop :=
  ∃ N D : MvPolynomial ι ℤ, F * (D : MvPowerSeries ι ℤ) = N ∧ specRat a D ≠ 0 ∧
    r = specRat a N / specRat a D

namespace HasSpecRatValue

variable {a : ι → ℤ} {F G : MvPowerSeries ι ℤ} {r s : RatFunc ℚ}

/-- The specialized value of a power series is unique. -/
theorem eq (hr : HasSpecRatValue a F r) (hs : HasSpecRatValue a F s) : r = s := by
  obtain ⟨N, D, hND, hD, rfl⟩ := hr
  obtain ⟨N', D', hND', hD', rfl⟩ := hs
  have key : N * D' = N' * D := by
    apply MvPolynomial.coe_injective
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← hND, ← hND']
    ring
  rw [div_eq_div_iff hD hD', ← map_mul, ← map_mul, key]

/-- The zero power series specializes to `0`. -/
theorem zero (a : ι → ℤ) : HasSpecRatValue a 0 0 :=
  ⟨0, 1, by simp, by simp, by simp⟩

/-- If `F` specializes to `r` and `G` to `s`, then `F + G` specializes to `r + s`. -/
theorem add (hr : HasSpecRatValue a F r) (hs : HasSpecRatValue a G s) :
    HasSpecRatValue a (F + G) (r + s) := by
  obtain ⟨N, D, hND, hD, rfl⟩ := hr
  obtain ⟨N', D', hND', hD', rfl⟩ := hs
  refine ⟨N * D' + N' * D, D * D', ?_, by rw [map_mul]; exact mul_ne_zero hD hD', ?_⟩
  · rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul,
      ← hND, ← hND']
    ring
  · rw [div_add_div _ _ hD hD']
    simp only [map_add, map_mul]
    ring

/-- If `F` specializes to `r`, then `-F` specializes to `-r`. -/
theorem neg (hr : HasSpecRatValue a F r) : HasSpecRatValue a (-F) (-r) := by
  obtain ⟨N, D, hND, hD, rfl⟩ := hr
  refine ⟨-N, D, ?_, hD, by rw [map_neg, neg_div]⟩
  rw [neg_mul, hND]
  exact (map_neg MvPolynomial.coeToMvPowerSeries.ringHom N).symm

/-- If `F` specializes to `r`, then `n • F` specializes to `n • r`. -/
theorem zsmul (n : ℤ) (hr : HasSpecRatValue a F r) : HasSpecRatValue a (n • F) (n • r) := by
  obtain ⟨N, D, hND, hD, rfl⟩ := hr
  refine ⟨n • N, D, ?_, hD, ?_⟩
  · rw [smul_mul_assoc, hND]
    exact (map_zsmul MvPolynomial.coeToMvPowerSeries.ringHom n N).symm
  · rw [map_zsmul, smul_div_assoc]

/-- If each `F j` specializes to `r j`, then `∑ j ∈ s, F j` specializes to `∑ j ∈ s, r j`. -/
theorem sum {J : Type*} (s : Finset J) {F : J → MvPowerSeries ι ℤ} {r : J → RatFunc ℚ}
    (h : ∀ j ∈ s, HasSpecRatValue a (F j) (r j)) :
    HasSpecRatValue a (∑ j ∈ s, F j) (∑ j ∈ s, r j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero a
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end HasSpecRatValue

end Specialization

section Levels

variable {κ : Type*}


variable [Fintype ι]

/-- If the level-`0` set of `E` is finite and some `α₀ ∈ E` has positive level, then every
nonzero `β ∈ E` has positive level `L(β) = ∑ aᵢβᵢ`. -/
theorem level_pos_of_mem_solMonoid {Φ : Matrix κ ι ℤ} {a : ι → ℤ}
    (hfin : {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = (0 : ℕ)}.Finite)
    {α₀ : ι → ℕ} (hα₀ : α₀ ∈ solMonoid Φ) (hlev : 0 < ∑ i, a i * (α₀ i : ℤ))
    {β : ι → ℕ} (hβ : β ∈ solMonoid Φ) (hβ0 : β ≠ 0) : 0 < ∑ i, a i * (β i : ℤ) := by
  by_contra! hs
  set s := ∑ i, a i * (β i : ℤ)
  set r := ∑ i, a i * (α₀ i : ℤ)
  set γ : ι → ℕ := (-s).toNat • α₀ + r.toNat • β with hγ
  have hγE : γ ∈ solMonoid Φ :=
    (solMonoid Φ).add_mem ((solMonoid Φ).nsmul_mem hα₀ _) ((solMonoid Φ).nsmul_mem hβ _)
  have hγL : ∑ i, a i * (γ i : ℤ) = 0 := by
    calc ∑ i, a i * (γ i : ℤ)
        = ((-s).toNat : ℤ) * r + (r.toNat : ℤ) * s := by
          simp only [hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
            mul_add, Finset.sum_add_distrib, r, s, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
          rw [Int.toNat_of_nonneg (show 0 ≤ -s by linarith), Int.toNat_of_nonneg hlev.le]
          ring
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := Function.ne_iff.mp hβ0
  have hγj : γ j ≠ 0 := by
    have := Nat.mul_pos (show 0 < r.toNat by omega) (Nat.pos_of_ne_zero hj)
    simp only [hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega
  refine (Set.infinite_of_injective_forall_mem (f := fun t : ℕ => t • γ)
    (fun t u htu => ?_) fun t => ?_) hfin
  · simpa [hγj] using congrFun htu j
  · refine ⟨(solMonoid Φ).nsmul_mem hγE t, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_zero]
    calc ∑ i, a i * ((t : ℤ) * (γ i : ℤ)) = t * ∑ i, a i * (γ i : ℤ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hγL, mul_zero]

/-- If `solCone Φ` contains a nonzero vector, then `0` lies in its relative boundary. -/
theorem zero_mem_coneBoundary_solCone {Φ : Matrix κ ι ℤ} {v : ι → ℚ}
    (hv : v ∈ solCone Φ) (hv0 : v ≠ 0) : (0 : ι → ℚ) ∈ coneBoundary (solCone Φ) := by
  rw [coneBoundary_eq_biUnion_isFaceOf_ne (dualFG_solCone Φ)]
  simp only [Set.mem_iUnion]
  exact ⟨⊥, bot_isFaceOf (salient_solCone Φ),
    fun h => hv0 ((Submodule.mem_bot _).mp (h ▸ hv)), (⊥ : PointedCone ℚ (ι → ℚ)).zero_mem⟩

end Levels

end EnumerativeCombinatorics
