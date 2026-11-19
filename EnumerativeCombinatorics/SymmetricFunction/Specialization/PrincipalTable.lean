/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalFinHom
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalHom
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSumCoeff
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalComplete
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalElementary

/-!
# Principal specializations of the classical bases (Section 7.8)

The `ps_n` and `ps` columns of the table of Proposition 7.8.3 of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999), p. 303: the values of the principal specialization
`ps_n(f) = f(1, q, …, q^{n-1})` (`principalSpecializationFin`, a polynomial in `q`) and of the
stable principal specialization `ps(f) = f(1, q, q², …)` (`principalSpecialization`, a power
series in `q`) on the power sums `p_λ`, the elementary symmetric functions `e_λ` and the complete
homogeneous symmetric functions `h_λ`:

* `ps_n(p_λ) = ∏ᵢ (1 - q^{nλᵢ}) / (1 - q^{λᵢ})` and `ps(p_λ) = ∏ᵢ 1 / (1 - q^{λᵢ})`;
* `ps_n(e_λ) = ∏ᵢ q^{(λᵢ choose 2)} (n choose λᵢ)_q` and
  `ps(e_λ) = ∏ᵢ q^{(λᵢ choose 2)} / ((1 - q)(1 - q²) ⋯ (1 - q^{λᵢ}))`;
* `ps_n(h_λ) = ∏ᵢ (n + λᵢ - 1 choose λᵢ)_q` and `ps(h_λ) = ∏ᵢ 1 / ((1 - q) ⋯ (1 - q^{λᵢ}))`.

The products run over the parts `λ_1, …, λ_ℓ` of `λ` (the multiset `λ.parts`), and the
`q`-binomial coefficients are Chapter 1's `qBinom`. The printed fractions are read in `ℚ[[q]]`,
where each denominator has constant term `1`; there a polynomial value of `ps_n` is compared
through the coercion `ℚ[q] → ℚ[[q]]`. The identities without fractions hold over any commutative
ring.

For `k ≥ 1`, `ps_n(p_k) = 1 + q^k + ⋯ + q^{(n-1)k}`, and `ps(p_k) = ∑_{i ≥ 0} q^{ik}`, whose
product with `1 - q^k` is `1`. Since `ps_n` and `ps` are multiplicative on the series of bounded
degree, the values on `p_λ = ∏ᵢ p_{λᵢ}` are the products of these values over the parts of `λ`.

## Main results

* `principalSpecializationFin_psumFun`: `ps_n(p_k) = ∑_{i < n} q^{ik}` for `k ≠ 0`.
* `principalSpecialization_psumFun_mul_one_sub_X_pow`: `ps(p_k) (1 - q^k) = 1` for `k ≠ 0`.
* `principalSpecializationFin_psumPartFun`: `ps_n(p_λ) = ∏ᵢ ∑_{j < n} q^{jλᵢ}`.
* `principalSpecialization_psumPartFun`: `ps(p_λ) = ∏ᵢ ps(p_{λᵢ})`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable (R : Type*) [CommRing R]

open Classical in
/-- For `k ≥ 1`, the coefficient of the monomial `x^d` in `p_k` is `1` if `x^d = x_i^k` for some
`i`, and `0` otherwise. -/
theorem coeff_psumFun {k : ℕ} (hk : k ≠ 0) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (psumFun R k) = if ∃ i, d = Finsupp.single i k then 1 else 0 := by
  change psumFun R k d = _
  unfold psumFun
  rw [if_neg hk]

/-- For `k ≥ 1`, the coefficient of `x^d` in `p_k` vanishes when `x^d` is not of the form
`x_i^k`. -/
theorem coeff_psumFun_eq_zero_of_forall_ne {k : ℕ} (hk : k ≠ 0) {d : ℕ →₀ ℕ}
    (hd : ∀ i, d ≠ Finsupp.single i k) : MvPowerSeries.coeff d (psumFun R k) = 0 := by
  classical
  rw [coeff_psumFun R hk, if_neg (by simpa using hd)]

/-- `ps_n(p_k) = 1 + q^k + ⋯ + q^{(n-1)k}` for `k ≥ 1`. -/
theorem principalSpecializationFin_psumFun (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    principalSpecializationFin R n (psumFun R k) = ∑ i ∈ range n, Polynomial.X ^ (i * k) := by
  classical
  unfold principalSpecializationFin
  rw [finsum_eq_sum_of_support_subset (s := (range n).map
    ⟨fun i => Finsupp.single i k, Finsupp.single_left_injective hk⟩)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [coeff_single_psumFun R hk, hk, mem_range.1 hi, Polynomial.X_pow_eq_monomial]
  · intro d hd
    rw [Function.mem_support] at hd
    split_ifs at hd with h
    · by_cases h' : ∃ i, d = Finsupp.single i k
      · obtain ⟨i, rfl⟩ := h'
        simp only [coe_map, Function.Embedding.coeFn_mk, coe_range, Set.mem_image, Set.mem_Iio]
        exact ⟨i, h i (by simp [hk]), rfl⟩
      · rw [coeff_psumFun_eq_zero_of_forall_ne R hk (by simpa using h')] at hd
        simp at hd
    · exact absurd rfl hd

/-- For `k ≥ 1`, the coefficient of `q^m` in `ps(p_k)` is `1` if `k ∣ m`, and `0` otherwise. -/
theorem coeff_principalSpecialization_psumFun {k : ℕ} (hk : k ≠ 0) (m : ℕ) :
    PowerSeries.coeff m (principalSpecialization R (psumFun R k)) = if k ∣ m then 1 else 0 := by
  classical
  rw [principalSpecialization, PowerSeries.coeff_mk]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [finsum_eq_single _ (Finsupp.single j k)]
    · simp [coeff_single_psumFun R hk, mul_comm]
    · intro d hd
      split_ifs with h1
      · by_cases h2 : ∃ i, d = Finsupp.single i k
        · obtain ⟨i, rfl⟩ := h2
          rw [Finsupp.sum_single_index (mul_zero i)] at h1
          rw [mul_comm, Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hk)] at h1
          exact absurd (by rw [h1]) hd
        · exact coeff_psumFun_eq_zero_of_forall_ne R hk (by simpa using h2)
      · rfl
  · refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    split_ifs with h1
    · by_cases h2 : ∃ i, d = Finsupp.single i k
      · obtain ⟨i, rfl⟩ := h2
        rw [Finsupp.sum_single_index (mul_zero i)] at h1
        exact absurd ⟨i, by rw [← h1, mul_comm]⟩ h
      · exact coeff_psumFun_eq_zero_of_forall_ne R hk (by simpa using h2)
    · rfl

/-- `ps(p_k) (1 - q^k) = 1` for `k ≥ 1`: `ps(p_k) = 1 / (1 - q^k)`. -/
theorem principalSpecialization_psumFun_mul_one_sub_X_pow {k : ℕ} (hk : k ≠ 0) :
    principalSpecialization R (psumFun R k) * (1 - PowerSeries.X ^ k) = 1 := by
  ext m
  simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one,
    coeff_principalSpecialization_psumFun R hk]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hk]
  · rw [if_neg hm.ne']
    by_cases hkm : k ≤ m
    · have hdvd : k ∣ m - k ↔ k ∣ m := by
        rw [Nat.dvd_sub_self_right]
        refine ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
        rw [le_antisymm h' hkm]
      rw [if_pos hkm]
      simp only [hdvd, sub_self]
    · rw [if_neg hkm, if_neg (fun h => hkm (Nat.le_of_dvd hm h)), sub_zero]

/-- `p_λ` as a product of power sums in the algebra of bounded-degree series. -/
theorem coe_prod_psumFun {k : ℕ} (lam : k.Partition) :
    (((lam.parts.map fun i =>
        (⟨psumFun R i, psumFun_mem_boundedDegree R i⟩ : boundedDegree R)).prod :
          boundedDegree R) : MvPowerSeries ℕ R) = psumPartFun R lam := by
  rw [psumPartFun, ← Subalgebra.val_apply, map_multiset_prod, Multiset.map_map]
  rfl

/-- `ps_n(p_λ) = ∏ᵢ (1 + q^{λᵢ} + ⋯ + q^{(n-1)λᵢ})`. -/
theorem principalSpecializationFin_psumPartFun (n : ℕ) {k : ℕ} (lam : k.Partition) :
    principalSpecializationFin R n (psumPartFun R lam) =
      (lam.parts.map fun i => ∑ j ∈ range n, Polynomial.X ^ (j * i)).prod := by
  rw [← coe_prod_psumFun, ← principalSpecializationFinHom_apply, map_multiset_prod,
    Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun i hi => ?_)
  simp [principalSpecializationFin_psumFun R n (lam.parts_pos hi).ne']

/-- `ps(p_λ) = ∏ᵢ ps(p_{λᵢ})`. -/
theorem principalSpecialization_psumPartFun {k : ℕ} (lam : k.Partition) :
    principalSpecialization R (psumPartFun R lam) =
      (lam.parts.map fun i => principalSpecialization R (psumFun R i)).prod := by
  rw [← coe_prod_psumFun, ← principalSpecializationHom_apply, map_multiset_prod,
    Multiset.map_map]
  rfl

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open Finset

variable (R : Type*) [CommRing R]

/-- Proposition 7.8.3, row `p_λ`, column `ps_n` (p. 303):
`ps_n(p_λ) = ∏_{i=1}^{ℓ} (1 - q^{nλᵢ}) / (1 - q^{λᵢ})`, the fractions read in `ℚ[[q]]`. -/
@[enumerative_combinatorics "prop_7_8_3b"]
theorem principalSpecializationFin_psumPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    (principalSpecializationFin ℚ n (psumPartFun ℚ lam) : PowerSeries ℚ) =
      (lam.parts.map fun i =>
        (1 - PowerSeries.X ^ (n * i)) * (1 - PowerSeries.X ^ i : PowerSeries ℚ)⁻¹).prod := by
  rw [principalSpecializationFin_psumPartFun, ← Polynomial.coeToPowerSeries.ringHom_apply,
    map_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun i hi => ?_)
  have hi0 : i ≠ 0 := (lam.parts_pos hi).ne'
  rw [Function.comp_apply, PowerSeries.eq_mul_inv_iff_mul_eq (by simp [hi0]), map_sum]
  simp only [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  simp only [pow_mul']
  rw [mul_comm, mul_neg_geom_sum]

/-- Proposition 7.8.3, row `p_λ`, column `ps` (p. 303):
`ps(p_λ) = ∏_{i=1}^{ℓ} 1 / (1 - q^{λᵢ})` in `ℚ[[q]]`. -/
@[enumerative_combinatorics "prop_7_8_3c"]
theorem principalSpecialization_psumPart {k : ℕ} (lam : k.Partition) :
    principalSpecialization ℚ (psumPartFun ℚ lam) =
      (lam.parts.map fun i => (1 - PowerSeries.X ^ i : PowerSeries ℚ)⁻¹).prod := by
  rw [principalSpecialization_psumPartFun]
  refine congrArg _ (Multiset.map_congr rfl fun i hi => ?_)
  have hi0 : i ≠ 0 := (lam.parts_pos hi).ne'
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [hi0]),
    principalSpecialization_psumFun_mul_one_sub_X_pow ℚ hi0]

/-- Proposition 7.8.3, row `e_λ`, column `ps_n` (p. 303):
`ps_n(e_λ) = ∏ᵢ q^{(λᵢ choose 2)} (n choose λᵢ)_q`, with the `q`-binomial coefficients
`qBinom`. -/
@[enumerative_combinatorics "prop_7_8_3e"]
theorem principalSpecializationFin_esymmPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    principalSpecializationFin R n (esymmPartFun R lam) =
      (lam.parts.map fun i => Polynomial.X ^ i.choose 2 * qBinom R n i).prod := by
  rw [esymmPartFun_eq_coe_prod, ← principalSpecializationFinHom_apply, map_multiset_prod,
    Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun i _ => ?_)
  simp [principalSpecializationFin_esymmFun]

/-- Proposition 7.8.3, row `e_λ`, column `ps` (p. 303):
`ps(e_λ) = ∏ᵢ q^{(λᵢ choose 2)} / ((1 - q)(1 - q²) ⋯ (1 - q^{λᵢ}))` in `ℚ[[q]]`. -/
@[enumerative_combinatorics "prop_7_8_3f"]
theorem principalSpecialization_esymmPart {k : ℕ} (lam : k.Partition) :
    principalSpecialization ℚ (esymmPartFun ℚ lam) =
      (lam.parts.map fun i => PowerSeries.X ^ i.choose 2 *
        (∏ j ∈ Icc 1 i, (1 - PowerSeries.X ^ j : PowerSeries ℚ))⁻¹).prod := by
  rw [esymmPartFun_eq_coe_prod, ← principalSpecializationHom_apply, map_multiset_prod,
    Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun i _ => ?_)
  simp [principalSpecialization_esymmFun]

/-- Proposition 7.8.3, row `h_λ`, column `ps_n` (p. 303):
`ps_n(h_λ) = ∏ᵢ (n + λᵢ - 1 choose λᵢ)_q`, with the `q`-binomial coefficients `qBinom`. Every
part satisfies `λᵢ ≥ 1`, so `n + λᵢ - 1` is the integer of the book also for `n = 0`, where both
sides vanish unless `λ = ∅`. -/
@[enumerative_combinatorics "prop_7_8_3h"]
theorem principalSpecializationFin_hsymmPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    principalSpecializationFin R n (hsymmPartFun R lam) =
      (lam.parts.map fun i => qBinom R (n + i - 1) i).prod := by
  rw [hsymmPartFun_eq_coe_prod, ← principalSpecializationFinHom_apply, map_multiset_prod,
    Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun i _ =>
    principalSpecializationFin_hsymmFun R n i)

/-- Proposition 7.8.3, row `h_λ`, column `ps` (p. 303):
`ps(h_λ) = ∏ᵢ 1 / ((1 - q)(1 - q²) ⋯ (1 - q^{λᵢ}))` in `ℚ[[q]]`. -/
@[enumerative_combinatorics "prop_7_8_3i"]
theorem principalSpecialization_hsymmPart {k : ℕ} (lam : k.Partition) :
    principalSpecialization ℚ (hsymmPartFun ℚ lam) =
      (lam.parts.map fun i => (∏ j ∈ Icc 1 i, (1 - PowerSeries.X ^ j : PowerSeries ℚ))⁻¹).prod := by
  rw [hsymmPartFun_eq_coe_prod, ← principalSpecializationHom_apply, map_multiset_prod,
    Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun i _ =>
    principalSpecialization_hsymmFun i)

end EnumerativeCombinatorics
