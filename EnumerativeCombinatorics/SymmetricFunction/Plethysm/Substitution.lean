/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.ExpandPow
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.PowerSumCoordinate
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.QExponential

/-!
# Plethysm as a substitution (Appendix 2 to Chapter 7)

Definition A2.6 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 447, in the
book's form: if `f = ∑_i x^{a^i}` is a sum of monomials, then the plethysm `g[f]` is the
substitution `g(x^{a^1}, x^{a^2}, …)` of `x^{a^i}` for `x_i`.

The family `u` of monomials (with padding terms `u i = 0`) is substitutable: every term has
constant coefficient `0`, and for each exponent `d` only finitely many terms have a nonzero
coefficient of `x^d`, since these coefficients are `0` or `1` and sum to the coefficient of `x^d`
in `f`. The substitution then sends `p_m` to `∑_i (x^{a^i})^m = f(x_1^m, x_2^m, …)`, hence `p_λ`
to `p_λ[f]`, and by linearity `g` to `g[f]`.

* `plethysm_eq_subst`: Definition A2.6 in the book's form, `g[f] = g(x^{a^1}, x^{a^2}, …)` when
  `f = ∑_i x^{a^i}` is a sum of monomials (p. 447).

## Main results

* `hasSubst_of_hasSum_monomial`: the family `u` is substitutable;
* `subst_psumFun`: `p_m(u_1, u_2, …) = f(x_1^m, x_2^m, …)` for `m ≥ 1`;
* `subst_psumPartFun`: `p_λ(u_1, u_2, …) = p_λ[f]`;
* `plethysm_eq_subst`: `g[f] = g(u_1, u_2, …)` for `g ∈ Λ`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Appendix 2 to Chapter 7, p. 447
-/

@[expose] public section

namespace EnumerativeCombinatorics

section Substitution

open MvPowerSeries Finset
open scoped MvPowerSeries.WithPiTopology

/-- A family of series each `0` or a monomial `x^{a^i}` with `a^i ≠ 0`, summing to `f`, can be
substituted: the constant coefficients vanish, and each coefficient is nonzero for only finitely
many terms. -/
theorem hasSubst_of_hasSum_monomial {f : MvPowerSeries ℕ ℚ} (a : ℕ → (ℕ →₀ ℕ))
    (u : ℕ → MvPowerSeries ℕ ℚ)
    (hu : ∀ i, u i = 0 ∨ (a i ≠ 0 ∧ u i = MvPowerSeries.monomial (a i) 1))
    (hsum : HasSum u f) : HasSubst u := by
  classical
  refine HasSubst.mk (fun i => ?_) (fun d => ?_)
  · rcases hu i with h | ⟨ha, h⟩
    · simp [h]
    · rw [h, ← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg (Ne.symm ha)]
      exact IsNilpotent.zero
  · have hd : HasSum (fun i => coeff d (u i)) (coeff d f) := Pi.hasSum.mp hsum d
    have hne : ∀ᶠ i in Filter.cofinite, coeff d (u i) ≠ 1 :=
      hd.summable.tendsto_cofinite_zero.eventually_ne zero_ne_one
    refine (Filter.eventually_cofinite.mp hne).subset fun i hi => ?_
    simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hi ⊢
    rcases hu i with h | ⟨-, h⟩
    · simp [h] at hi
    · rw [h, coeff_monomial] at hi ⊢
      split_ifs at hi ⊢ <;> simp_all

/-- The power sum `p_m` (`m ≥ 1`) becomes `f(x_1^m, x_2^m, …)` under the substitution of a family
of monomials summing to `f`. -/
theorem subst_psumFun {f : MvPowerSeries ℕ ℚ} (a : ℕ → (ℕ →₀ ℕ)) (u : ℕ → MvPowerSeries ℕ ℚ)
    (hu : ∀ i, u i = 0 ∨ (a i ≠ 0 ∧ u i = MvPowerSeries.monomial (a i) 1))
    (hsum : HasSum u f) {m : ℕ} (hm : 0 < m) :
    subst u (psumFun ℚ m) = expandPow m f := by
  classical
  have hsub := hasSubst_of_hasSum_monomial a u hu hsum
  have hpow : HasSubst (u ^ m) := hsub.pow hm.ne'
  ext e
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, ∀ s, coeff e (u s ^ m) ≠ 0 → s ∈ T :=
    ⟨(hpow.coeff_zero e).toFinset, fun s hs => by simpa using hs⟩
  have hpsum : ∀ d, coeff d (psumFun ℚ m) =
      if ∃ i, d = Finsupp.single i m then 1 else 0 := fun d => by
    change (if m = 0 then _ else _) = _
    rw [if_neg hm.ne']
  have hinj : Set.InjOn (fun s => Finsupp.single s m) (T : Set ℕ) := fun s _ t _ hst =>
    (Finsupp.single_left_inj hm.ne').mp hst
  -- the coefficient of `x^e` in the substitution is the finite sum `∑_s [x^e] u_s^m`
  have hsubst : coeff e (subst u (psumFun ℚ m)) = ∑ s ∈ T, coeff e (u s ^ m) := by
    rw [coeff_subst hsub, finsum_eq_sum_of_support_subset _
      (s := T.image fun s => Finsupp.single s m), Finset.sum_image hinj]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [hpsum, if_pos ⟨s, rfl⟩, one_smul, Finsupp.prod_single_index (by simp)]
    · intro d hd
      rw [Function.mem_support, hpsum] at hd
      split_ifs at hd with h
      · obtain ⟨s, rfl⟩ := h
        rw [one_smul, Finsupp.prod_single_index (by simp)] at hd
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hT s hd))
      · simp at hd
  have hexp : HasSum (fun s => coeff e (u s ^ m)) (coeff e (expandPow m f)) :=
    Pi.hasSum.mp (expandPow_hasSum_monomial hm a u hu hsum) e
  rw [hsubst]
  exact (hasSum_sum_of_ne_finset_zero fun s hs => by_contra fun h => hs (hT s h)).unique hexp

/-- The power sum `p_λ` becomes `p_λ[f] = ∏_i f(x_1^{λ_i}, x_2^{λ_i}, …)` under the substitution
of a family of monomials summing to `f`. -/
theorem subst_psumPartFun {f : MvPowerSeries ℕ ℚ} (a : ℕ → (ℕ →₀ ℕ))
    (u : ℕ → MvPowerSeries ℕ ℚ)
    (hu : ∀ i, u i = 0 ∨ (a i ≠ 0 ∧ u i = MvPowerSeries.monomial (a i) 1))
    (hsum : HasSum u f) {n : ℕ} (lam : n.Partition) :
    subst u (psumPartFun ℚ lam) = psumPartPlethysm lam f := by
  have hsub := hasSubst_of_hasSum_monomial a u hu hsum
  rw [← coe_substAlgHom hsub, psumPartFun, map_multiset_prod, Multiset.map_map, psumPartPlethysm]
  congr 1
  refine Multiset.map_congr rfl fun k hk => ?_
  rw [Function.comp_apply, coe_substAlgHom]
  exact subst_psumFun a u hu hsum (lam.parts_pos hk)

/-- A series of degree at most `N` has vanishing `p`-coordinates in every degree `k > N`. -/
theorem basisCoord_psumPartFun_eq_zero_of_degreeLE {N k : ℕ} {g : MvPowerSeries ℕ ℚ}
    (hg : DegreeLE ℚ N g) (hk : N < k) (lam : k.Partition) :
    basisCoord ℚ (psumPartFun ℚ) g lam = 0 := by
  have h0 : homogeneousComponent k g = 0 := by
    ext d
    rw [coeff_homogeneousComponent, map_zero]
    split_ifs with hd
    · exact hg d (hd ▸ hk)
    · rfl
  rw [← basisCoord_homogeneousComponent, h0]
  simp [basisCoord]

set_option linter.unusedVariables false in
/-- Definition A2.6 (p. 447) in the book's form: if `f ∈ Λ` is a sum of monomials,
`f = ∑_{i ≥ 1} x^{a^i}`, and `g ∈ Λ`, then `g[f] = g(x^{a^1}, x^{a^2}, …)`, the substitution
`x_i ↦ x^{a^i}`. The monomials are the nonzero terms of the family `u`; a term `u i = 0` is
padding, so that finite sums of monomials (and `f = 0`) are covered. -/
@[enumerative_combinatorics "lem_7A2_p447_plethysm_eq_subst"]
theorem plethysm_eq_subst {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) (a : ℕ → (ℕ →₀ ℕ)) (u : ℕ → MvPowerSeries ℕ ℚ)
    (hu : ∀ i, u i = 0 ∨ (a i ≠ 0 ∧ u i = MvPowerSeries.monomial (a i) 1))
    (hsum : HasSum u f) :
    plethysm g f = MvPowerSeries.subst u g := by
  have hsub := hasSubst_of_hasSum_monomial a u hu hsum
  obtain ⟨N, hN⟩ := (Algebra.mem_inf.mp hg).2
  -- `g[f]` is the finite sum of its degree pieces of degree `≤ N`
  have hpl : plethysm g f = ∑ k ∈ range (N + 1), plethysmDeg k g f := by
    ext d
    change ∑ᶠ k : ℕ, coeff d (plethysmDeg k g f) = _
    rw [map_sum]
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hkN
    refine hk ?_
    simp [plethysmDeg, basisCoord_psumPartFun_eq_zero_of_degreeLE hN (by omega : N < k)]
  -- `g = ∑_{k ≤ N} ∑_{λ ⊢ k} c_λ(g) p_λ`
  have hexp : g = ∑ k ∈ range (N + 1), ∑ lam : k.Partition,
      basisCoord ℚ (psumPartFun ℚ) g lam • psumPartFun ℚ lam := by
    conv_lhs => rw [← sum_homogeneousComponent_eq_of_degreeLE hN]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_sum_basisCoord_psumPartFun_smul
      (homogeneousComponent_mem_symmetricFunctionsDeg hg k)]
    simp only [basisCoord_homogeneousComponent]
  rw [hpl, ← coe_substAlgHom hsub]
  conv_rhs => rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, plethysmDeg]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [map_smul, coe_substAlgHom, subst_psumPartFun a u hu hsum]

end Substitution

end EnumerativeCombinatorics
