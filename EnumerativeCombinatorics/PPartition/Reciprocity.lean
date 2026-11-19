/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.EulerianNumber
public import EnumerativeCombinatorics.PPartition.GeneratingFunction

/-!
# (P,ω)-partitions: reciprocity

Section 3.15.3 of Stanley, *Enumerative Combinatorics* Vol. 1: the complementary labeling `ω̄`,
the reciprocity of `F_w` (Lemma 3.15.9) and of `F_{P,ω}` (Theorem 3.15.10) as rational functions,
the univariate consequences (3.67), Lemma 3.15.11 and the reciprocity theorem for order polynomials
(Corollary 3.15.12).

A power series `F` "is" the rational function `N / D` when `IsPresentation F N D`; its value at
`1/x` is then `invVars N / invVars D`. Both are presentation-independent
(`IsPresentation.ratFunc_eq`, `IsPresentation.invVars_div_eq`), and presentations exist
(`exists_isPresentation_compatGF`, `exists_isPresentation_pOmegaGF`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {α : Type*} [PartialOrder α] {p : ℕ}

/-- If `ω` is natural, then `ω̄` is dual natural. -/
@[enumerative_combinatorics "lem_3_15_p346_compl_natural"]
theorem strictAnti_complLabeling {ω : α ≃ Fin p} (hω : StrictMono ω) :
    StrictAnti (complLabeling ω) :=
  fun _ _ h => Fin.rev_lt_rev.mpr (hω h)

/-- `D(w̄) = [p-1] - D(w)`. -/
@[enumerative_combinatorics "lem_3_15_p346_descent_compl"]
theorem descentSet_complPerm (w : Equiv.Perm (Fin p)) :
    descentSet ⇑(complPerm w) = Icc 1 (p - 1) \ descentSet ⇑w := by
  ext n
  simp only [descentSet, complPerm, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
    mem_image, mem_filter, mem_univ, true_and, mem_sdiff, mem_Icc, not_exists, not_and]
  constructor
  · rintro ⟨i, ⟨j, hj, hlt⟩, rfl⟩
    refine ⟨⟨by omega, by omega⟩, fun i' ⟨j', hj', hlt'⟩ hi' => ?_⟩
    obtain rfl : i' = i := Fin.ext (by omega)
    obtain rfl : j' = j := Fin.ext (by omega)
    exact lt_asymm hlt hlt'
  · rintro ⟨⟨h1, h2⟩, hn⟩
    refine ⟨⟨n - 1, by omega⟩, ⟨⟨n, by omega⟩, by simp; omega, ?_⟩, by simp; omega⟩
    have hne : w ⟨n - 1, by omega⟩ ≠ w ⟨n, by omega⟩ := by
      rw [Ne, w.injective.eq_iff, Fin.mk.injEq]
      omega
    refine lt_of_le_of_ne (not_lt.mp fun h => hn ⟨n - 1, by omega⟩ ⟨⟨n, by omega⟩, ?_, h⟩ ?_) hne
    · simp
      omega
    · simp
      omega

/-- A polynomial with constant coefficient `1` is nonzero. -/
theorem mvPolynomial_ne_zero_of_constantCoeff_eq_one {σ : Type*} {E : MvPolynomial σ ℤ}
    (hE : MvPolynomial.constantCoeff E = 1) : E ≠ 0 := by
  rintro rfl
  simp at hE

omit [PartialOrder α] in
/-- If `(N, D)` and `(N', D')` present the same power series, then `N D' = N' D`. -/
theorem IsPresentation.mul_eq_mul {F : MvPowerSeries α ℤ} {N D N' D' : MvPolynomial α ℤ}
    (h : IsPresentation F N D) (h' : IsPresentation F N' D') : N * D' = N' * D := by
  rw [← MvPolynomial.coe_inj, MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← h.2, ← h'.2]
  ring

omit [PartialOrder α] in
/-- The denominator of a presentation is nonzero in the field of rational functions. -/
theorem IsPresentation.algebraMap_den_ne_zero {F : MvPowerSeries α ℤ} {N D : MvPolynomial α ℤ}
    (h : IsPresentation F N D) : algebraMap _ (MvRatFunc α) D ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mvPolynomial_ne_zero_of_constantCoeff_eq_one h.1)

-- The statement keeps the section's `[PartialOrder α]`, which its proof does not use.
set_option linter.unusedSectionVars false in
/-- The rational function presented by a power series does not depend on the presentation. -/
@[enumerative_combinatorics "lem_3_15_p346_expansion_unique"]
theorem IsPresentation.ratFunc_eq {F : MvPowerSeries α ℤ} {N D N' D' : MvPolynomial α ℤ}
    (h : IsPresentation F N D) (h' : IsPresentation F N' D') :
    algebraMap _ (MvRatFunc α) N / algebraMap _ (MvRatFunc α) D =
      algebraMap _ (MvRatFunc α) N' / algebraMap _ (MvRatFunc α) D' := by
  rw [div_eq_div_iff h.algebraMap_den_ne_zero h'.algebraMap_den_ne_zero, ← map_mul, ← map_mul,
    h.mul_eq_mul h']

omit [PartialOrder α] in
/-- For `m ≤ M`, `invVars (c x^m) · x^M = c x^{M - m}`. -/
private theorem invVars_monomial_mul_algebraMap {m M : α →₀ ℕ} (hm : m ≤ M) (c : ℤ) :
    invVars (MvPolynomial.monomial m c) *
      algebraMap _ (MvRatFunc α) (MvPolynomial.monomial M (1 : ℤ)) =
      algebraMap _ (MvRatFunc α) (MvPolynomial.monomial (M - m) c) := by
  -- `invVars (x^m) · x^m = 1` in the field of rational functions
  have hinv : invVars (MvPolynomial.monomial m (1 : ℤ)) *
      algebraMap _ (MvRatFunc α) (MvPolynomial.monomial m (1 : ℤ)) = 1 := by
    have hX : ∀ t : α, algebraMap _ (MvRatFunc α) (MvPolynomial.X (R := ℤ) t) ≠ 0 := fun t =>
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero t)
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      map_finsuppProd, ← Finsupp.prod_mul]
    refine Finset.prod_eq_one fun t _ => ?_
    simp only [map_pow, invVars, MvPolynomial.aeval_X, ← mul_pow, inv_mul_cancel₀ (hX t),
      one_pow]
  have hM : MvPolynomial.monomial M (1 : ℤ) =
      MvPolynomial.monomial (M - m) 1 * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.monomial_mul, tsub_add_cancel_of_le hm, one_mul]
  have hc : MvPolynomial.monomial m c = MvPolynomial.C c * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have hc' : MvPolynomial.monomial (M - m) c =
      MvPolynomial.C c * MvPolynomial.monomial (M - m) 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have hC : invVars (MvPolynomial.C (σ := α) c) =
      algebraMap _ (MvRatFunc α) (MvPolynomial.C (σ := α) c) := by
    rw [invVars, MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  rw [hM, hc, hc', map_mul, map_mul, map_mul, hC]
  linear_combination (algebraMap _ (MvRatFunc α) (MvPolynomial.C (σ := α) c) *
    algebraMap _ (MvRatFunc α) (MvPolynomial.monomial (M - m) (1 : ℤ))) *
      hinv

omit [PartialOrder α] in
/-- `invVars E ≠ 0` for a polynomial `E` with constant coefficient `1`. -/
theorem invVars_ne_zero_of_constantCoeff_eq_one {E : MvPolynomial α ℤ}
    (hE : MvPolynomial.constantCoeff E = 1) : invVars E ≠ 0 := by
  classical
  set M : α →₀ ℕ := ∑ m ∈ E.support, m
  have hle : ∀ m ∈ E.support, m ≤ M := fun m hm =>
    Finset.single_le_sum (f := fun m : α →₀ ℕ => m) (fun _ _ => zero_le) hm
  set R : MvPolynomial α ℤ := ∑ m ∈ E.support, MvPolynomial.monomial (M - m) (E.coeff m)
  have hR : invVars E * algebraMap _ (MvRatFunc α) (MvPolynomial.monomial M (1 : ℤ)) =
      algebraMap _ (MvRatFunc α) R := by
    conv_lhs => rw [E.as_sum]
    rw [map_sum, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun m hm => invVars_monomial_mul_algebraMap (hle m hm) _
  have h0 : (0 : α →₀ ℕ) ∈ E.support := by
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq, hE]
    exact one_ne_zero
  have hRM : R.coeff M = 1 := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
    · rw [tsub_zero, MvPolynomial.coeff_monomial, if_pos rfl, ← MvPolynomial.constantCoeff_eq,
        hE]
    · intro m hm hm0
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro hMm
      apply hm0
      ext t
      have h1 := DFunLike.congr_fun hMm t
      simp only [Finsupp.coe_tsub, Pi.sub_apply] at h1
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      have : m t ≤ M t := hle m hm t
      omega
    · exact absurd h0
  intro hzero
  rw [hzero, zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hR
  rw [hR, MvPolynomial.coeff_zero] at hRM
  exact zero_ne_one hRM

-- The statement keeps the section's `[PartialOrder α]`, which its proof does not use.
set_option linter.unusedSectionVars false in
/-- The value `F(1/x)` of the rational function presented by `F` does not depend on the
presentation. -/
@[enumerative_combinatorics "lem_3_15_p346_inv_expansion_unique"]
theorem IsPresentation.invVars_div_eq {F : MvPowerSeries α ℤ} {N D N' D' : MvPolynomial α ℤ}
    (h : IsPresentation F N D) (h' : IsPresentation F N' D') :
    invVars N / invVars D = invVars N' / invVars D' := by
  rw [div_eq_div_iff (invVars_ne_zero_of_constantCoeff_eq_one h.1)
    (invVars_ne_zero_of_constantCoeff_eq_one h'.1), ← map_mul, ← map_mul, h.mul_eq_mul h']

omit [PartialOrder α] in
/-- The denominator `∏_{i=1}^p (1 - x_{w'_1} ⋯ x_{w'_i})` of (3.59) has constant coefficient
`1`. -/
theorem constantCoeff_compatDen (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    MvPolynomial.constantCoeff (compatDen ω w) = 1 := by
  rw [compatDen, map_prod]
  refine Finset.prod_eq_one fun i hi => ?_
  rw [mem_Icc] at hi
  rw [map_sub, map_one, prefixMonomial, map_prod,
    Finset.prod_eq_zero (i := ⟨0, by omega⟩) (by simp; omega) (by simp),
    sub_zero]

/-- `(N_w, D_w)` of (3.59) presents `F_w` (Lemma 3.15.4). -/
theorem isPresentation_compatGF (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    IsPresentation (compatGF ω w) (compatNum ω w) (compatDen ω w) :=
  ⟨constantCoeff_compatDen ω w, compatGF_mul_compatDen ω w⟩

/-- `F_w` is a rational function: it has the presentation of Lemma 3.15.4. -/
@[enumerative_combinatorics "lem_3_15_p346_expansion_exists"]
theorem exists_isPresentation_compatGF (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    ∃ N D, IsPresentation (compatGF ω w) N D :=
  ⟨_, _, isPresentation_compatGF ω w⟩

/-- The constant coefficient of a polynomial, seen as a power series, is its constant
coefficient. -/
theorem mvPowerSeries_constantCoeff_coe {σ R : Type*} [CommSemiring R] (E : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (E : MvPowerSeries σ R) = MvPolynomial.constantCoeff E := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq]

omit [PartialOrder α] in
/-- `N · D⁻¹` is presented by `(N, D)` when `D` has constant coefficient `1`. -/
theorem isPresentation_mul_inverse {N D : MvPolynomial α ℤ}
    (hD : MvPolynomial.constantCoeff D = 1) :
    IsPresentation ((N : MvPowerSeries α ℤ) * Ring.inverse (D : MvPowerSeries α ℤ)) N D := by
  have hu : IsUnit (D : MvPowerSeries α ℤ) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, mvPowerSeries_constantCoeff_coe, hD]
    exact isUnit_one
  exact ⟨hD, by rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]⟩

omit [PartialOrder α] in
/-- A finite sum of presented power series is presented by the sum of the numerators over the
common denominator: `∑ F_i` has the presentation `(∑_i N_i ∏_{j ≠ i} D_j, ∏_i D_i)`. -/
theorem IsPresentation.sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {F : ι → MvPowerSeries α ℤ} {N D : ι → MvPolynomial α ℤ}
    (h : ∀ i ∈ s, IsPresentation (F i) (N i) (D i)) :
    IsPresentation (∑ i ∈ s, F i) (∑ i ∈ s, N i * ∏ j ∈ s.erase i, D j) (∏ i ∈ s, D i) := by
  let φ : MvPolynomial α ℤ →+* MvPowerSeries α ℤ := MvPolynomial.coeToMvPowerSeries.ringHom
  have hφ : ∀ E : MvPolynomial α ℤ, (E : MvPowerSeries α ℤ) = φ E := fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (h i hi).1
  · rw [hφ, hφ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_prod_erase s D hi, map_mul, map_mul, ← mul_assoc, ← hφ, (h i hi).2, hφ]

/-- In a field, `(∑_i a_i ∏_{j ≠ i} b_j) / ∏_i b_i = ∑_i a_i / b_i` when every `b_i ≠ 0`. -/
theorem sum_mul_prod_erase_div_prod {K ι : Type*} [Field K] [DecidableEq ι]
    (s : Finset ι) (a b : ι → K) (hb : ∀ i ∈ s, b i ≠ 0) :
    (∑ i ∈ s, a i * ∏ j ∈ s.erase i, b j) / ∏ i ∈ s, b i = ∑ i ∈ s, a i / b i := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase s b hi, mul_div_mul_right _ _
    (Finset.prod_ne_zero_iff.mpr fun j hj => hb j (Finset.mem_of_mem_erase hj))]

/-- The rational function presented by a finite sum of presented power series is the sum of the
presented rational functions: if `(N_i, D_i)` presents `F_i` and `(N, D)` presents `∑ F_i`, then
`N / D = ∑ N_i / D_i`. -/
theorem IsPresentation.ratFunc_eq_sum {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries α ℤ}
    {N D : ι → MvPolynomial α ℤ} (h : ∀ i ∈ s, IsPresentation (F i) (N i) (D i))
    {N₀ D₀ : MvPolynomial α ℤ} (h₀ : IsPresentation (∑ i ∈ s, F i) N₀ D₀) :
    algebraMap _ (MvRatFunc α) N₀ / algebraMap _ (MvRatFunc α) D₀ =
      ∑ i ∈ s, algebraMap _ (MvRatFunc α) (N i) / algebraMap _ (MvRatFunc α) (D i) := by
  classical
  rw [h₀.ratFunc_eq (IsPresentation.sum s h)]
  simp only [map_sum, map_mul, map_prod]
  exact sum_mul_prod_erase_div_prod s _ _ fun i hi => (h i hi).algebraMap_den_ne_zero

/-- The value at `1/x` of the rational function presented by a finite sum of presented power
series is the sum of the values: if `(N_i, D_i)` presents `F_i` and `(N, D)` presents `∑ F_i`,
then `invVars N / invVars D = ∑ invVars N_i / invVars D_i`. -/
theorem IsPresentation.invVars_div_eq_sum {ι : Type*} (s : Finset ι)
    {F : ι → MvPowerSeries α ℤ} {N D : ι → MvPolynomial α ℤ}
    (h : ∀ i ∈ s, IsPresentation (F i) (N i) (D i))
    {N₀ D₀ : MvPolynomial α ℤ} (h₀ : IsPresentation (∑ i ∈ s, F i) N₀ D₀) :
    invVars N₀ / invVars D₀ = ∑ i ∈ s, invVars (N i) / invVars (D i) := by
  classical
  rw [h₀.invVars_div_eq (IsPresentation.sum s h)]
  simp only [map_sum, map_mul, map_prod]
  exact sum_mul_prod_erase_div_prod s _ _ fun i hi =>
    invVars_ne_zero_of_constantCoeff_eq_one (h i hi).1

/-- `F_{P,ω}` is a rational function: it has a presentation (from Theorem 3.15.5). -/
@[enumerative_combinatorics "lem_3_15_p346_expansion_exists_F"]
theorem exists_isPresentation_pOmegaGF (ω : α ≃ Fin p) :
    ∃ N D, IsPresentation (pOmegaGF ω) N D := by
  classical
  have : Fintype α := Fintype.ofEquiv _ ω.symm
  rw [pOmegaGF_eq_sum]
  exact ⟨_, _, IsPresentation.sum _ fun w _ =>
    isPresentation_mul_inverse (constantCoeff_compatDen ω w)⟩

section Finite

variable [Fintype α]

omit [PartialOrder α] [Fintype α] in
/-- The monomials `x_{w'_1} ⋯ x_{w'_j}` of `(ω̄, w̄)` and of `(ω, w)` agree. -/
theorem prefixMonomial_complLabeling_complPerm (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p))
    (j : ℕ) : prefixMonomial (complLabeling ω) (complPerm w) j = prefixMonomial ω w j := by
  simp [prefixMonomial, complLabeling, complPerm]

omit [PartialOrder α] [Fintype α] in
/-- The denominators `∏_{i=1}^p (1 - x_{w'_1} ⋯ x_{w'_i})` of `(ω̄, w̄)` and of `(ω, w)` agree. -/
theorem compatDen_complLabeling_complPerm (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    compatDen (complLabeling ω) (complPerm w) = compatDen ω w := by
  simp only [compatDen, prefixMonomial_complLabeling_complPerm]

omit [PartialOrder α] [Fintype α] in
/-- The numerator of `(ω̄, w̄)` is `∏_{j ∈ [p-1] - D(w)} x_{w'_1} ⋯ x_{w'_j}`, a product over the
ascents of `w`. -/
theorem compatNum_complLabeling_complPerm (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    compatNum (complLabeling ω) (complPerm w) =
      ∏ j ∈ Icc 1 (p - 1) \ descentSet ⇑w, prefixMonomial ω w j := by
  simp only [compatNum, descentSet_complPerm, prefixMonomial_complLabeling_complPerm]

omit [PartialOrder α] [Fintype α] in
/-- For `1 ≤ j ≤ p`, the monomial `x_{w'_1} ⋯ x_{w'_j}` has constant coefficient `0`. -/
theorem constantCoeff_prefixMonomial (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) {j : ℕ}
    (hj : 1 ≤ j) (hjp : j ≤ p) : MvPolynomial.constantCoeff (prefixMonomial ω w j) = 0 := by
  rw [prefixMonomial, map_prod]
  exact Finset.prod_eq_zero (i := ⟨0, by omega⟩) (by simp; omega) (by simp)

omit [PartialOrder α] in
/-- `x_{w'_1} ⋯ x_{w'_p} = ∏_{t ∈ P} x_t`. -/
theorem prefixMonomial_self (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    prefixMonomial ω w p = ∏ t : α, MvPolynomial.X t := by
  rw [prefixMonomial, filter_true_of_mem (fun k _ => k.isLt)]
  exact Fintype.prod_equiv (w.trans ω.symm) _ _ (fun _ => rfl)

omit [PartialOrder α] [Fintype α] in
/-- Substituting `x_t ↦ 1 / x_t` in `x_{w'_1} ⋯ x_{w'_j}` gives its inverse as a rational
function. -/
theorem invVars_prefixMonomial (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) (j : ℕ) :
    invVars (prefixMonomial ω w j) =
      (algebraMap (MvPolynomial α ℤ) (MvRatFunc α) (prefixMonomial ω w j))⁻¹ := by
  simp [prefixMonomial, invVars, map_prod, prod_inv_distrib]

omit [PartialOrder α] [Fintype α] in
/-- The monomial `x_{w'_1} ⋯ x_{w'_j}` is nonzero as a rational function. -/
theorem algebraMap_prefixMonomial_ne_zero (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) (j : ℕ) :
    algebraMap (MvPolynomial α ℤ) (MvRatFunc α) (prefixMonomial ω w j) ≠ 0 := by
  rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
  exact prod_ne_zero_iff.mpr fun _ _ => MvPolynomial.X_ne_zero _

omit [PartialOrder α] [Fintype α] in
/-- For `1 ≤ j ≤ p`, the rational function `1 - x_{w'_1} ⋯ x_{w'_j}` is nonzero. -/
theorem one_sub_algebraMap_prefixMonomial_ne_zero (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p))
    {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p) :
    1 - algebraMap (MvPolynomial α ℤ) (MvRatFunc α) (prefixMonomial ω w j) ≠ 0 := by
  rw [← map_one (algebraMap (MvPolynomial α ℤ) (MvRatFunc α)), ← map_sub, ne_eq,
    IsFractionRing.to_map_eq_zero_iff, sub_eq_zero]
  intro h
  have := congrArg MvPolynomial.constantCoeff h
  rw [constantCoeff_prefixMonomial ω w hj hjp, map_one] at this
  exact zero_ne_one this.symm

omit [PartialOrder α] [Fintype α] in
/-- Splitting off the last factor: `∏_{i=1}^p m_i = m_p ∏_{i=1}^{p-1} m_i`, where
`m_i = x_{w'_1} ⋯ x_{w'_i}`. -/
theorem prod_Icc_prefixMonomial (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    ∏ i ∈ Icc 1 p, prefixMonomial ω w i =
      prefixMonomial ω w p * ∏ i ∈ Icc 1 (p - 1), prefixMonomial ω w i := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [prefixMonomial]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel, prod_Icc_succ_top (by omega), mul_comm]

omit [PartialOrder α] [Fintype α] in
/-- Substituting `x_t ↦ 1 / x_t` in the denominator `∏_{i=1}^p (1 - x_{w'_1} ⋯ x_{w'_i})` gives a
nonzero rational function. -/
theorem invVars_compatDen_ne_zero (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    invVars (compatDen ω w) ≠ 0 := by
  rw [compatDen, map_prod]
  refine prod_ne_zero_iff.mpr fun i hi => ?_
  rw [mem_Icc] at hi
  rw [map_sub, map_one, invVars_prefixMonomial]
  refine fun h => one_sub_algebraMap_prefixMonomial_ne_zero ω w hi.1 hi.2 ?_
  rw [sub_eq_zero] at h ⊢
  rw [← inv_inv (algebraMap _ _ _), ← h, inv_one]

/-- The identity behind Lemma 3.15.9, for the monomials `m_j = x_{w'_1} ⋯ x_{w'_j}`:
`m_p ∏_{j ∈ [p-1] - S} m_j / ∏_{i=1}^p (1 - m_i) = (-1)^p ∏_{j ∈ S} m_j⁻¹ / ∏ (1 - m_i⁻¹)`. -/
private theorem mul_prod_sdiff_div_prod_one_sub_eq {K : Type*} [Field K] (m : ℕ → K)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 (p - 1)) (hm : ∀ j, m j ≠ 0)
    (h1 : ∀ i ∈ Icc 1 p, 1 - m i ≠ 0)
    (hp : ∏ i ∈ Icc 1 p, m i = m p * ∏ i ∈ Icc 1 (p - 1), m i) :
    m p * ((∏ j ∈ Icc 1 (p - 1) \ S, m j) / ∏ i ∈ Icc 1 p, (1 - m i)) =
      (-1) ^ p * ((∏ j ∈ S, (m j)⁻¹) / ∏ i ∈ Icc 1 p, (1 - (m i)⁻¹)) := by
  have hinv : ∏ i ∈ Icc 1 p, (1 - (m i)⁻¹) =
      (-1) ^ p * ((∏ i ∈ Icc 1 p, (1 - m i)) * (∏ i ∈ Icc 1 p, m i)⁻¹) := by
    rw [← prod_inv_distrib, ← prod_mul_distrib]
    rw [show (-1 : K) ^ p = ∏ _i ∈ Icc 1 p, (-1 : K) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    field_simp [hm i]
    ring
  rw [hinv, hp, ← prod_sdiff hS, prod_inv_distrib]
  have hA : ∏ j ∈ S, m j ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hm j
  have hB : ∏ j ∈ Icc 1 (p - 1) \ S, m j ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hm j
  have hC : ∏ i ∈ Icc 1 p, (1 - m i) ≠ 0 := prod_ne_zero_iff.mpr h1
  have hs : ((-1 : K) ^ p) ≠ 0 := pow_ne_zero _ (by norm_num)
  have := hm p
  field_simp

omit [PartialOrder α] in
/-- Lemma 3.15.9 for the presentations of Lemma 3.15.4. -/
theorem prod_X_mul_compatNum_div_compatDen_compl (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    algebraMap _ (MvRatFunc α) (∏ t : α, MvPolynomial.X (R := ℤ) t) *
        (algebraMap _ (MvRatFunc α) (compatNum (complLabeling ω) (complPerm w)) /
          algebraMap _ (MvRatFunc α) (compatDen (complLabeling ω) (complPerm w))) =
      (-1) ^ p * (invVars (compatNum ω w) / invVars (compatDen ω w)) := by
  rw [compatNum_complLabeling_complPerm, compatDen_complLabeling_complPerm, compatNum,
    compatDen, ← prefixMonomial_self ω w]
  simp only [map_prod, map_sub, map_one, invVars_prefixMonomial]
  refine mul_prod_sdiff_div_prod_one_sub_eq
    (fun j => algebraMap _ (MvRatFunc α) (prefixMonomial ω w j))
    (fun j hj => mem_Icc.mpr ⟨(bounds_of_mem_descentSet hj).1, by
      have := (bounds_of_mem_descentSet hj).2; omega⟩)
    (algebraMap_prefixMonomial_ne_zero ω w)
    (fun i hi => one_sub_algebraMap_prefixMonomial_ne_zero ω w (mem_Icc.mp hi).1
      (mem_Icc.mp hi).2) ?_
  simp only [← map_prod, prod_Icc_prefixMonomial ω w, map_mul]

/-- Lemma 3.15.9: as rational functions,
`x_1 x_2 ⋯ x_p F_{w̄}(x_1, …, x_p) = (-1)^p F_w(1/x_1, …, 1/x_p)`, where `F_{w̄}` is taken with
respect to the complementary labeling `ω̄`. -/
@[enumerative_combinatorics "lem_3_15_9"]
theorem prod_X_mul_compatGF_compl (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p))
    {N D N' D' : MvPolynomial α ℤ} (h : IsPresentation (compatGF ω w) N D)
    (h' : IsPresentation (compatGF (complLabeling ω) (complPerm w)) N' D') :
    algebraMap _ (MvRatFunc α) (∏ t : α, MvPolynomial.X (R := ℤ) t) *
        (algebraMap _ (MvRatFunc α) N' / algebraMap _ (MvRatFunc α) D') =
      (-1) ^ p * (invVars N / invVars D) := by
  rw [h.invVars_div_eq (isPresentation_compatGF ω w),
    h'.ratFunc_eq (isPresentation_compatGF _ _)]
  exact prod_X_mul_compatNum_div_compatDen_compl ω w

omit [PartialOrder α] [Fintype α] in
/-- Complementation of permutations is an involution: the complement of `w̄` is `w`. -/
theorem complPerm_complPerm (w : Equiv.Perm (Fin p)) : complPerm (complPerm w) = w := by
  ext k
  simp [complPerm]

omit [PartialOrder α] [Fintype α] in
/-- `w̄⁻¹ ∘ ω̄ = w⁻¹ ∘ ω`. -/
private theorem complPerm_symm_comp_complLabeling (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    ⇑(complPerm w).symm ∘ ⇑(complLabeling ω) = ⇑w.symm ∘ ⇑ω := by
  funext t
  simp [complPerm, complLabeling]

/-- `w̄ ∈ L(P,ω̄)` if and only if `w ∈ L(P,ω)`. -/
theorem complPerm_mem_jordanHolderSet_complLabeling_iff [DecidableLE α]
    (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    complPerm w ∈ jordanHolderSet (complLabeling ω) ↔ w ∈ jordanHolderSet ω := by
  simp only [jordanHolderSet, mem_filter, mem_univ, true_and, complPerm_symm_comp_complLabeling]

/-- Reindexing a sum over `L(P,ω̄)` by `w ↦ w̄` as a sum over `L(P,ω)`. -/
theorem sum_jordanHolderSet_complLabeling [DecidableLE α] {M : Type*}
    [AddCommMonoid M] (ω : α ≃ Fin p) (f : Equiv.Perm (Fin p) → M) :
    ∑ v ∈ jordanHolderSet (complLabeling ω), f v = ∑ w ∈ jordanHolderSet ω, f (complPerm w) := by
  refine sum_nbij' complPerm complPerm (fun v hv => ?_) (fun w hw => ?_)
    (fun v _ => complPerm_complPerm v) (fun w _ => complPerm_complPerm w) (fun v _ => ?_)
  · rwa [← complPerm_mem_jordanHolderSet_complLabeling_iff, complPerm_complPerm]
  · rwa [complPerm_mem_jordanHolderSet_complLabeling_iff]
  · rw [complPerm_complPerm]

omit [PartialOrder α] [Fintype α] in
/-- Under a ring hom to a field not killing the denominators, the sum of fractions over the
product of the denominators is the sum of the fractions. -/
theorem map_sum_mul_prod_erase_div_map_prod {ι K G : Type*} [DecidableEq ι] [Field K]
    [FunLike G (MvPolynomial α ℤ) K] [RingHomClass G (MvPolynomial α ℤ) K] (φ : G)
    (s : Finset ι) (N D : ι → MvPolynomial α ℤ) (hD : ∀ i ∈ s, φ (D i) ≠ 0) :
    φ (∑ i ∈ s, N i * ∏ j ∈ s.erase i, D j) / φ (∏ i ∈ s, D i) =
      ∑ i ∈ s, φ (N i) / φ (D i) := by
  rw [map_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hE : ∏ j ∈ s.erase i, φ (D j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => hD j (mem_of_mem_erase hj)
  rw [map_mul, map_prod, map_prod, ← mul_prod_erase s (fun j => φ (D j)) hi]
  have := hD i hi
  field_simp

/-- Theorem 3.15.10 (the reciprocity theorem for `(P,ω)`-partitions): as rational functions,
`x_1 x_2 ⋯ x_p F_{P,ω̄}(x_1, …, x_p) = (-1)^p F_{P,ω}(1/x_1, …, 1/x_p)`. -/
@[enumerative_combinatorics "thm_3_15_10"]
theorem prod_X_mul_pOmegaGF_compl (ω : α ≃ Fin p) {N D N' D' : MvPolynomial α ℤ}
    (h : IsPresentation (pOmegaGF ω) N D) (h' : IsPresentation (pOmegaGF (complLabeling ω)) N' D') :
    algebraMap _ (MvRatFunc α) (∏ t : α, MvPolynomial.X (R := ℤ) t) *
        (algebraMap _ (MvRatFunc α) N' / algebraMap _ (MvRatFunc α) D') =
      (-1) ^ p * (invVars N / invVars D) := by
  classical
  have hGF : ∀ (ω : α ≃ Fin p), pOmegaGF ω = ∑ w ∈ jordanHolderSet ω, compatGF ω w := by
    intro ω
    rw [pOmegaGF_eq_sum]
    refine sum_congr rfl fun w _ => ?_
    have hu : IsUnit (compatDen ω w : MvPowerSeries α ℤ) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, mvPowerSeries_constantCoeff_coe,
        constantCoeff_compatDen]
      exact isUnit_one
    rw [← compatGF_mul_compatDen ω w, Ring.mul_inverse_cancel_right _ _ hu]
  have hGF' : pOmegaGF (complLabeling ω) =
      ∑ w ∈ jordanHolderSet ω, compatGF (complLabeling ω) (complPerm w) := by
    rw [hGF, sum_jordanHolderSet_complLabeling]
  rw [hGF] at h
  rw [hGF'] at h'
  rw [IsPresentation.invVars_div_eq_sum _ (fun w _ => isPresentation_compatGF ω w) h,
    IsPresentation.ratFunc_eq_sum _ (fun w _ => isPresentation_compatGF _ _) h', mul_sum, mul_sum]
  exact sum_congr rfl fun w _ => prod_X_mul_compatNum_div_compatDen_compl ω w

variable [DecidableEq α] [DecidableLE α]

/-- The complement map `w ↦ w̄` on permutations of `[p]` is injective. -/
theorem complPerm_injective : Function.Injective (complPerm (p := p)) :=
  Function.LeftInverse.injective complPerm_complPerm

omit [DecidableEq α] in
/-- `L(P,ω̄) = {w̄ : w ∈ L(P,ω)}`. -/
@[enumerative_combinatorics "lem_3_15_p346_jordan_holder_compl"]
theorem image_complPerm_jordanHolderSet (ω : α ≃ Fin p) :
    (jordanHolderSet ω).image complPerm = jordanHolderSet (complLabeling ω) := by
  ext w
  simp only [mem_image, jordanHolderSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [complPerm_symm_comp_complLabeling]
  · intro hw
    refine ⟨complPerm w, ?_, complPerm_complPerm w⟩
    rwa [← complPerm_complPerm w, complPerm_symm_comp_complLabeling] at hw

/-- `∑_{i ∈ [p-1]} i = C(p,2)`. -/
private theorem sum_Icc_one_sub_one_id_eq_choose_two (p : ℕ) :
    ∑ i ∈ Icc 1 (p - 1), i = p.choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id]
  refine Finset.sum_subset (fun i hi => ?_) (fun i hi hi' => ?_)
  · simp only [mem_Icc, mem_range] at hi ⊢
    omega
  · simp only [mem_Icc, mem_range, not_and, not_le] at hi hi'
    omega

/-- `reflect N (∑ x^{f i}) = ∑ x^{N - f i}` when every `f i ≤ N`. -/
theorem reflect_sum_X_pow_of_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (N : ℕ)
    (hf : ∀ i ∈ s, f i ≤ N) :
    reflect N (∑ i ∈ s, (X : ℤ[X]) ^ f i) = ∑ i ∈ s, X ^ (N - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, reflect_add, ih fun i hi => hf i (mem_insert_of_mem hi),
      reflect_monomial, revAt_le (hf a (mem_insert_self a s))]

omit [DecidableEq α] in
/-- (3.67), second line: `W_{P,ω̄}(x) = x^{C(p,2)} W_{P,ω}(1/x)`. -/
@[enumerative_combinatorics "lem_3_15_p347_eq_3_67b"]
theorem pOmegaMajPoly_complLabeling (ω : α ≃ Fin p) :
    pOmegaMajPoly (complLabeling ω) = reflect (p.choose 2) (pOmegaMajPoly ω) := by
  have hle (w : Equiv.Perm (Fin p)) : maj ⇑w ≤ p.choose 2 := by
    rw [maj, ← sum_Icc_one_sub_one_id_eq_choose_two]
    exact Finset.sum_le_sum_of_subset (descentSet_subset_Icc ⇑w)
  -- `maj(w̄) = C(p,2) - maj(w)`
  have hmaj (w : Equiv.Perm (Fin p)) : maj ⇑(complPerm w) = p.choose 2 - maj ⇑w := by
    rw [maj, maj, descentSet_complPerm, ← sum_Icc_one_sub_one_id_eq_choose_two,
      ← Finset.sum_sdiff (descentSet_subset_Icc ⇑w)]
    omega
  rw [pOmegaMajPoly, pOmegaMajPoly, ← image_complPerm_jordanHolderSet,
    sum_image fun v _ w _ h => complPerm_injective h,
    reflect_sum_X_pow_of_le _ _ _ fun w _ => hle w]
  simp_rw [hmaj]

omit [DecidableEq α] in
/-- (3.67), fourth line: for `p ≥ 1`, `A_{P,ω̄}(x) = x^{p+1} A_{P,ω}(1/x)`. (False for the empty
poset, where both sides are `x` and `1`.) -/
@[enumerative_combinatorics "lem_3_15_p347_eq_3_67d"]
theorem pOmegaEulerianPoly_complLabeling [Nonempty α] (ω : α ≃ Fin p) :
    pOmegaEulerianPoly (complLabeling ω) = reflect (p + 1) (pOmegaEulerianPoly ω) := by
  have hp : 0 < p := (ω (Classical.arbitrary α)).pos
  rw [pOmegaEulerianPoly, pOmegaEulerianPoly, ← image_complPerm_jordanHolderSet,
    sum_image fun v _ w _ h => complPerm_injective h,
    reflect_sum_X_pow_of_le _ _ _ fun w _ => by have := des_le_sub_one ⇑w; omega]
  refine Finset.sum_congr rfl fun w _ => ?_
  -- `des(w̄) = p - 1 - des(w)`
  rw [show des ⇑(complPerm w) = p - 1 - des ⇑w by
    rw [des, des, descentSet_complPerm, card_sdiff_of_subset (descentSet_subset_Icc ⇑w)]
    simp]
  have := des_le_sub_one ⇑w
  congr 1
  omega

end Finite

section GFPolySeq

variable {K : Type*} [Field K]

/-- The backward difference `f - f(X - 1)` of a polynomial of degree `< n + 1` has degree `< n`. -/
private theorem degree_sub_comp_X_sub_one_lt {f : K[X]} {n : ℕ} (hf : f.degree < ↑(n + 1)) :
    (f - f.comp (X - 1)).degree < n := by
  have hfn : f.degree ≤ n := by
    rwa [← mem_degreeLE, ← degreeLT_succ_eq_degreeLE, mem_degreeLT]
  rcases eq_or_ne f 0 with rfl | h0
  · simp
  have hX : (X - 1 : K[X]).natDegree = 1 := by
    rw [← C_1, natDegree_X_sub_C]
  have hl : (f.comp (X - 1)).leadingCoeff = f.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [hX]; exact one_ne_zero), ← C_1, leadingCoeff_X_sub_C, one_pow,
      mul_one]
  have hc0 : f.comp (X - 1) ≠ 0 := by
    intro h
    rw [h, leadingCoeff_zero] at hl
    exact h0 (leadingCoeff_eq_zero.mp hl.symm)
  have hd : (f.comp (X - 1)).degree = f.degree := by
    rw [degree_eq_natDegree hc0, degree_eq_natDegree h0, natDegree_comp, hX, mul_one]
  exact (degree_sub_lt_left hd.symm h0 hl.symm).trans_le hfn

/-- `(1 - x) ∑_{m ≥ 1} f(-m) x^m = -x ∑_{m ≥ 1} (f(-m) - f(-m - 1)) x^m + f(-1) x`. -/
private theorem one_sub_X_mul_mk_eval_neg (f : K[X]) :
    (1 - PowerSeries.X) * PowerSeries.mk (fun m => if m = 0 then 0 else f.eval (-(m : K))) =
      -PowerSeries.X * PowerSeries.mk (fun m => if m = 0 then 0 else
        (f - f.comp (X - 1)).eval (-(m : K))) + PowerSeries.C (f.eval (-1)) * PowerSeries.X := by
  ext n
  rcases n with _ | _ | n
  · simp [sub_mul]
  · simp [sub_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
  · simp [sub_mul, PowerSeries.coeff_succ_X_mul]
    congr 1
    ring

/-- `reflect (N + 1) f = x · reflect N f` when `deg f ≤ N`. -/
theorem reflect_succ_of_natDegree_le {f : K[X]} {N : ℕ} (h : f.natDegree ≤ N) :
    reflect (N + 1) f = X * reflect N f := by
  have := reflect_mul f 1 h (show (1 : K[X]).natDegree ≤ 1 by simp)
  rw [mul_one] at this
  rw [this, show (1 : K[X]) = C 1 from rfl, reflect_C]
  simp [mul_comm]

/-- Both parts of Lemma 3.15.11 at once, by induction on the degree bound via backward
differences: for `deg f < n`, `(∑_{m ≥ 0} f(m) x^m)(1 - x)^n = P` with `deg P < n`, and then
`(∑_{m ≥ 1} f(-m) x^m)(1 - x)^n = (-1)^(n+1) x^n P(1/x)`. -/
private theorem exists_mk_eval_mul_one_sub_X_pow_and_neg (n : ℕ) :
    ∀ f : K[X], f.degree < n → ∃ P : K[X], P.degree < n ∧
      PowerSeries.mk (fun m => f.eval (m : K)) * (1 - PowerSeries.X) ^ n = (P : PowerSeries K) ∧
      PowerSeries.mk (fun m => if m = 0 then 0 else f.eval (-(m : K))) *
        (1 - PowerSeries.X) ^ n = (((-1) ^ (n + 1) * reflect n P : K[X]) : PowerSeries K) := by
  induction n with
  | zero =>
    intro f hf
    obtain rfl : f = 0 := degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hf)
    refine ⟨0, by simp, ?_, ?_⟩ <;> ext <;> simp
  | succ n ih =>
    intro f hf
    -- `(1 - x) ∑_{m ≥ 0} f(m) x^m = ∑_{m ≥ 0} (f(m) - f(m - 1)) x^m + f(-1)`
    have hmk : (1 - PowerSeries.X) * PowerSeries.mk (fun m => f.eval (m : K)) =
        PowerSeries.mk (fun m => (f - f.comp (X - 1)).eval (m : K)) +
          PowerSeries.C (f.eval (-1)) := by
      ext k
      rcases k with _ | k
      · simp [sub_mul]
      · simp [sub_mul, PowerSeries.coeff_succ_X_mul]
    have hrefl : ∀ k : ℕ, reflect k ((1 - X : K[X]) ^ k) = (X - 1) ^ k := by
      have h1 : (1 - X : K[X]).natDegree ≤ 1 := by compute_degree
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, reflect_mul _ _ ((natDegree_pow_le_of_le k h1).trans (by simp)) h1, ih,
          pow_succ]
        simp [reflect_sub]
    obtain ⟨P', hP'd, hH, hG⟩ := ih _ (degree_sub_comp_X_sub_one_lt hf)
    set c := f.eval (-1)
    have hP'n : P'.natDegree ≤ n := natDegree_le_of_degree_le hP'd.le
    have h1 : (1 - X : K[X]).natDegree ≤ 1 := by compute_degree
    have hpow : ((1 - X : K[X]) ^ n).natDegree ≤ n :=
      (natDegree_pow_le_of_le n h1).trans (by simp)
    refine ⟨P' + C c * (1 - X) ^ n, ?_, ?_, ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt (hP'd.trans (by exact_mod_cast n.lt_succ_self))
        ?_)
      exact lt_of_le_of_lt (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hpow))
        (by exact_mod_cast n.lt_succ_self)
    · rw [pow_succ', ← mul_assoc, mul_comm _ (1 - PowerSeries.X), hmk, add_mul,
        hH]
      push_cast
      rfl
    · rw [pow_succ', ← mul_assoc, mul_comm _ (1 - PowerSeries.X), one_sub_X_mul_mk_eval_neg,
        add_mul, mul_assoc, hG]
      have hpoly : (-1) ^ (n + 1 + 1) * reflect (n + 1) (P' + C c * (1 - X) ^ n) =
          -X * ((-1) ^ (n + 1) * reflect n P') + C c * X * (1 - X) ^ n := by
        rw [reflect_add, reflect_C_mul, reflect_succ_of_natDegree_le hP'n,
          reflect_succ_of_natDegree_le hpow, hrefl]
        have h2 : ((-1 : K[X]) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
        have h3 : (X - 1 : K[X]) ^ n = (-1) ^ n * (1 - X) ^ n := by rw [← neg_sub, neg_pow]
        linear_combination (C c * X * (1 - X) ^ n) * h2 + (C c * X * (-1) ^ n) * h3
      rw [hpoly]
      push_cast
      rfl

end GFPolySeq

/-- Lemma 3.15.11, (3.68): if `f` is a polynomial over a field `K` of characteristic `0` with
`deg f ≤ p`, then `H(x) = ∑_{m ≥ 0} f(m) x^m = P(x) / (1 - x)^{p+1}` for a polynomial `P` with
`deg P ≤ p` (the denominator cleared). -/
@[enumerative_combinatorics "lem_3_15_11a"]
theorem exists_mk_eval_mul_one_sub_X_pow {K : Type*} [Field K] [CharZero K] (f : K[X])
    (hf : f.natDegree ≤ p) :
    ∃ P : K[X], P.natDegree ≤ p ∧
      PowerSeries.mk (fun m => f.eval (m : K)) * (1 - PowerSeries.X) ^ (p + 1) =
        (P : PowerSeries K) := by
  obtain ⟨P, hPd, hH, -⟩ := exists_mk_eval_mul_one_sub_X_pow_and_neg (p + 1) f
    (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf))
  refine ⟨P, ?_, hH⟩
  rwa [natDegree_le_iff_degree_le, ← mem_degreeLE, ← degreeLT_succ_eq_degreeLE, mem_degreeLT]

/-- Lemma 3.15.11, (3.69): as rational functions `∑_{m ≥ 1} f(-m) x^m = -H(1/x)`; with
`H = P / (1 - x)^{p+1}` as in (3.68), `-H(1/x) = (-1)^p x · x^p P(1/x) / (1 - x)^{p+1}`, and the
statement is given with the denominator cleared. -/
@[enumerative_combinatorics "lem_3_15_11b"]
theorem mk_eval_neg_mul_one_sub_X_pow {K : Type*} [Field K] [CharZero K] (f : K[X])
    (hf : f.natDegree ≤ p) (P : K[X])
    (hP : PowerSeries.mk (fun m => f.eval (m : K)) * (1 - PowerSeries.X) ^ (p + 1) =
      (P : PowerSeries K)) :
    PowerSeries.mk (fun m => if m = 0 then 0 else f.eval (-(m : K))) *
        (1 - PowerSeries.X) ^ (p + 1) =
      (((-1) ^ p * X * reflect p P : K[X]) : PowerSeries K) := by
  obtain ⟨P₀, hPd, hH, hG⟩ := exists_mk_eval_mul_one_sub_X_pow_and_neg (p + 1) f
    (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf))
  obtain rfl : P = P₀ := Polynomial.coe_inj.mp (hP.symm.trans hH)
  have hPn : P.natDegree ≤ p := by
    rwa [natDegree_le_iff_degree_le, ← mem_degreeLE, ← degreeLT_succ_eq_degreeLE, mem_degreeLT]
  rw [hG, reflect_succ_of_natDegree_le hPn]
  push_cast
  ring

variable [Fintype α] [DecidableEq α] [DecidableLE α]

omit [DecidableLE α] in
private theorem natDegree_pOmegaOrderPoly_le (ω : α ≃ Fin p) :
    (pOmegaOrderPoly ω).natDegree ≤ p := by
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  simpa [Nat.lt_succ_iff] using hs

omit [DecidableLE α] in
private theorem pOmegaOrderCount_of_isEmpty [IsEmpty α] (ω : α ≃ Fin p) (m : ℕ) :
    pOmegaOrderCount ω m = 1 := by
  rw [pOmegaOrderCount, card_eq_one]
  refine ⟨isEmptyElim, ?_⟩
  ext σ
  simp only [mem_filter, Fintype.mem_piFinset, mem_singleton]
  constructor
  · exact fun _ => funext isEmptyElim
  · rintro rfl
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- Two rational polynomials agreeing at every natural number are equal. -/
private theorem eq_of_eval_natCast_eq_rat {f g : ℚ[X]}
    (h : ∀ m : ℕ, f.eval (m : ℚ) = g.eval (m : ℚ)) : f = g := by
  refine eq_of_infinite_eval_eq f g (Set.Infinite.mono ?_ (Set.infinite_range_of_injective
    Nat.cast_injective))
  rintro _ ⟨m, rfl⟩
  exact h m

omit [DecidableEq α] in
/-- For nonempty `α` (so `1 ≤ p`), `x · x^p A_{P,ω}(1/x) = x^{p+1} A_{P,ω}(1/x)`. -/
private theorem X_mul_reflect_pOmegaEulerianPoly [Nonempty α] (ω : α ≃ Fin p) :
    X * reflect p (pOmegaEulerianPoly ω) = reflect (p + 1) (pOmegaEulerianPoly ω) := by
  have hp : 0 < p := (ω (Classical.arbitrary α)).pos
  rw [pOmegaEulerianPoly,
    reflect_sum_X_pow_of_le _ _ _ fun w _ => by have := des_le_sub_one ⇑w; omega,
    reflect_sum_X_pow_of_le _ _ _ fun w _ => by have := des_le_sub_one ⇑w; omega, mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← pow_succ']
  have := des_le_sub_one ⇑w
  congr 1
  omega

/-- Theorem 3.15.8 over `ℚ`, with `Ω_{P,ω}(m)` the values of the polynomial `Ω_{P,ω}`. -/
private theorem mk_eval_pOmegaOrderPoly_mul_one_sub_X_pow [Nonempty α] (ω : α ≃ Fin p) :
    PowerSeries.mk (fun m => (pOmegaOrderPoly ω).eval (m : ℚ)) * (1 - PowerSeries.X) ^ (p + 1) =
      (((pOmegaEulerianPoly ω).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) := by
  have hmap : PowerSeries.map (Int.castRingHom ℚ) (pOmegaOrderSeries ω) =
      PowerSeries.mk fun m => (pOmegaOrderPoly ω).eval (m : ℚ) := by
    ext m
    simp [pOmegaOrderSeries, pOmegaOrderPoly_eval]
  rw [← hmap, Polynomial.polynomial_map_coe,
    ← pOmegaOrderSeries_mul_one_sub_X_pow]
  simp

omit [DecidableLE α] in
/-- Corollary 3.15.12 for the empty poset: `p = 0` and both sides are the constant `1`. -/
private theorem pOmegaOrderPoly_complLabeling_of_isEmpty [IsEmpty α] (ω : α ≃ Fin p) :
    pOmegaOrderPoly (complLabeling ω) = (-1) ^ p * (pOmegaOrderPoly ω).comp (-X) := by
  classical
  set f := pOmegaOrderPoly ω
  have hf := natDegree_pOmegaOrderPoly_le ω
  obtain rfl : p = 0 := by
    have := Fintype.card_congr ω
    simp only [Fintype.card_fin, Fintype.card_eq_zero] at this
    exact this.symm
  refine eq_of_eval_natCast_eq_rat fun m => ?_
  have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_le_zero hf
  have h0 := pOmegaOrderPoly_eval ω 0
  rw [pOmegaOrderCount_of_isEmpty, Nat.cast_zero] at h0
  change f.eval 0 = _ at h0
  rw [hfC, eval_C] at h0
  rw [pOmegaOrderPoly_eval, pOmegaOrderCount_of_isEmpty, hfC]
  simp [h0]

omit [DecidableLE α] in
/-- Corollary 3.15.12 (the reciprocity theorem for order polynomials):
`Ω_{P,ω̄}(m) = (-1)^p Ω_{P,ω}(-m)`, as polynomials. -/
@[enumerative_combinatorics "cor_3_15_12"]
theorem pOmegaOrderPoly_complLabeling (ω : α ≃ Fin p) :
    pOmegaOrderPoly (complLabeling ω) = (-1) ^ p * (pOmegaOrderPoly ω).comp (-X) := by
  classical
  set f := pOmegaOrderPoly ω
  have hf := natDegree_pOmegaOrderPoly_le ω
  rcases isEmpty_or_nonempty α with hα | hα
  · exact pOmegaOrderPoly_complLabeling_of_isEmpty ω
  have h1 := mk_eval_neg_mul_one_sub_X_pow f hf _ (mk_eval_pOmegaOrderPoly_mul_one_sub_X_pow ω)
  have h2 := mk_eval_pOmegaOrderPoly_mul_one_sub_X_pow (complLabeling ω)
  rw [pOmegaEulerianPoly_complLabeling, ← X_mul_reflect_pOmegaEulerianPoly,
    Polynomial.map_mul, map_X] at h2
  rw [reflect_map, mul_assoc ((-1 : ℚ[X]) ^ p), Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_neg, Polynomial.coe_one] at h1
  have hU : (1 - PowerSeries.X : PowerSeries ℚ) ^ (p + 1) ≠ 0 := by
    refine pow_ne_zero _ fun h => ?_
    simpa using congrArg PowerSeries.constantCoeff h
  -- Cancelling `(1 - x)^{p+1}`: `H_{P,ω̄}(x) = (-1)^p ∑_{m ≥ 1} Ω_{P,ω}(-m) x^m`.
  have key : PowerSeries.mk (fun m => (pOmegaOrderPoly (complLabeling ω)).eval (m : ℚ)) =
      PowerSeries.C ((-1) ^ p) *
        PowerSeries.mk (fun m => if m = 0 then 0 else f.eval (-(m : ℚ))) := by
    refine mul_right_cancel₀ hU ?_
    rw [h2, mul_assoc, h1, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  refine eq_of_eval_natCast_eq_rat fun m => ?_
  have := congrArg (PowerSeries.coeff m) key
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
  rw [this]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := pOmegaOrderPoly_eval ω 0
    have hc0 : pOmegaOrderCount ω 0 = 0 := by
      classical
      rw [pOmegaOrderCount, card_eq_zero, filter_eq_empty_iff]
      intro σ hσ
      obtain ⟨t⟩ := ‹Nonempty α›
      have := Fintype.mem_piFinset.1 hσ t
      simp at this
    rw [hc0, Nat.cast_zero] at h0
    simp [eval_comp, f, h0]
  · simp [hm.ne', eval_comp]

end EnumerativeCombinatorics
