/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.RestrictVars
public import EnumerativeCombinatorics.Partition.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# `ω_n` on the power sums

For a finite type of variables `σ`, the complete homogeneous symmetric polynomials `h_k` and the
power sums `p_k` satisfy Newton's identity
`k h_k = ∑_{i + j = k, j ≥ 1} h_i p_j`,
the analogue of Mathlib's `MvPolynomial.mul_esymm_eq_sum` for the elementary symmetric
polynomials. Comparing the two recursions, the involution `ω_n` of `Λ_n`
(`EnumerativeCombinatorics.omegaFin`), which sends `e_i` to `h_i` for `i ≤ n`, sends `p_k` to
`(-1)^{k-1} p_k` for `1 ≤ k ≤ n`, and hence `p_λ` to `ε_λ p_λ` whenever every part of `λ` is at
most `n` (Proposition 7.8.2(b) of Stanley, *Enumerative Combinatorics* Vol. 2, p. 302). The
argument uses no division and holds over every commutative ring.

## Main results

* `MvPolynomial.mul_hsymm_eq_sum`, `MvPolynomial.psum_eq_mul_hsymm_sub_sum`: Newton's identity
  for `h_k` and `p_k`.
* `EnumerativeCombinatorics.restrictVars_psumFun_of_pos`: `r_n(p_k) = p_k(x_1, …, x_n)` for
  `k ≥ 1`.
* `EnumerativeCombinatorics.omegaFin_psumSymm`: `ω_n(p_k) = (-1)^{k-1} p_k` for `1 ≤ k ≤ n`.
* `EnumerativeCombinatorics.omegaFin_prod_psumSymm`: `ω_n(p_λ) = ε_λ p_λ` for `p_λ` written as
  the product of the `p_{λ_i}` in `Λ_n`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Proposition 7.8.2(b)
-/

@[expose] public section

open Finset

namespace MvPolynomial

variable {σ R : Type*} [Fintype σ] [DecidableEq σ]

section CommSemiring

variable [CommSemiring R]

omit [Fintype σ] [DecidableEq σ] in
/-- For `m ≤ k`, exactly `m` pairs `(i, j)` with `i + j = k`, `i < k` have `j ≤ m`. -/
theorem sum_filter_antidiagonal_ite_snd_le {k m : ℕ} (hm : m ≤ k) :
    ∑ a ∈ antidiagonal k with a.1 < k, (if a.2 ≤ m then (1 : R) else 0) = m := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    if i < k then (if j ≤ m then (1 : R) else 0) else 0), ← Finset.sum_range_reflect]
  simp only [← ite_and]
  rw [Finset.sum_boole]
  have : {x ∈ range k.succ | k.succ - 1 - x < k ∧ k - (k.succ - 1 - x) ≤ m} = Ioc 0 m := by
    ext x
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [this, Nat.card_Ioc, Nat.sub_zero]

/-- Newton's identity for the complete homogeneous symmetric polynomials:
`k h_k = ∑_{i + j = k, i < k} h_i p_j`. -/
theorem mul_hsymm_eq_sum (k : ℕ) :
    (k : MvPolynomial σ R) * hsymm σ R k =
      ∑ a ∈ antidiagonal k with a.1 < k, hsymm σ R a.1 * psum σ R a.2 := by
  ext d
  rw [← map_natCast C, coeff_C_mul, EnumerativeCombinatorics.coeff_hsymm, coeff_sum]
  simp only [psum, X_pow_eq_monomial, mul_sum, coeff_sum, coeff_mul_monomial',
    EnumerativeCombinatorics.coeff_hsymm, mul_one, Finsupp.single_le_iff]
  have key : ∀ a ∈ antidiagonal k, ∀ i : σ,
      (if a.2 ≤ d i then (if (d - Finsupp.single i a.2).degree = a.1 then (1 : R) else 0) else 0)
        = if d.degree = k then (if a.2 ≤ d i then 1 else 0) else 0 := by
    intro a ha i
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    by_cases h2 : a.2 ≤ d i
    · have hdeg : d.degree = (d - Finsupp.single i a.2).degree + a.2 := by
        conv_lhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h2)]
        rw [map_add, Finsupp.degree_single]
      simp only [h2, if_true]
      congr 1
      exact propext (by omega)
    · simp [h2]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun i _ => key a (mem_filter.1 ha).1 i]
  split_ifs with h
  · rw [Finset.sum_comm, mul_one,
      Finset.sum_congr rfl fun i _ => sum_filter_antidiagonal_ite_snd_le (R := R) (m := d i) ?_]
    · rw [← Nat.cast_sum, ← Finsupp.degree_eq_sum, h]
    · rw [← h, Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  · simp

end CommSemiring

/-- Newton's identity for `h_k` and `p_k`, solved for `p_k` (`k ≥ 1`):
`p_k = k h_k - ∑_{i + j = k, 0 < i < k} h_i p_j`. -/
theorem psum_eq_mul_hsymm_sub_sum [CommRing R] {k : ℕ} (hk : 0 < k) :
    psum σ R k = k * hsymm σ R k -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k, hsymm σ R a.1 * psum σ R a.2 := by
  have hsplit : {a ∈ antidiagonal k | a.1 < k} =
      insert (0, k) {a ∈ antidiagonal k | a.1 ∈ Set.Ioo 0 k} := by
    ext a
    simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, mem_insert, Set.mem_Ioo,
      Prod.ext_iff]
    omega
  rw [mul_hsymm_eq_sum, hsplit, sum_insert (by simp), hsymm_zero, one_mul, add_sub_cancel_right]

end MvPolynomial

namespace EnumerativeCombinatorics

open MvPolynomial

variable (R : Type*) [CommRing R]

/-- `r_n(p_k) = p_k(x_1, …, x_n)` for `k ≥ 1`. -/
theorem restrictVars_psumFun_of_pos (n : ℕ) {k : ℕ} (hk : 0 < k) :
    restrictVars R n (psumFun R k) = (psum (Fin n) R k : MvPowerSeries (Fin n) R) := by
  classical
  ext d
  rw [coeff_coe, restrictVars, MvPowerSeries.coeff_killCompl]
  change (if k = 0 then (if _ = 0 then (1 : R) else 0)
    else if ∃ i, Finsupp.embDomain Fin.valEmbedding d = Finsupp.single i k then 1 else 0) = _
  rw [if_neg hk.ne', psum, coeff_sum]
  simp only [coeff_X_pow]
  by_cases h : ∃ i : Fin n, d = Finsupp.single i k
  · obtain ⟨i, rfl⟩ := h
    rw [if_pos ⟨i, Finsupp.embDomain_single _ _ _⟩, Finset.sum_eq_single_of_mem i (mem_univ _),
      if_pos rfl]
    exact fun j _ hj => if_neg fun h' => hj ((Finsupp.single_left_inj hk.ne').1 h')
  · rw [Finset.sum_eq_zero fun i _ => if_neg fun h' => h ⟨i, h'.symm⟩, if_neg]
    rintro ⟨j, hj⟩
    have hjmem : j ∈ (Finsupp.embDomain Fin.valEmbedding d).support := by
      rw [hj, Finsupp.support_single _ hk.ne']
      exact Finset.mem_singleton_self j
    rw [Finsupp.support_embDomain, Finset.mem_map] at hjmem
    obtain ⟨a, -, rfl⟩ := hjmem
    rw [← Finsupp.embDomain_single] at hj
    exact h ⟨a, Finsupp.embDomain_injective _ hj⟩

variable {R}

noncomputable section

/-- The elementary symmetric polynomial `e_i` as an element of `Λ_n`. -/
abbrev esymmSymm (n i : ℕ) : symmetricSubalgebra (Fin n) R :=
  ⟨esymm (Fin n) R i, (mem_symmetricSubalgebra _).2 (esymm_isSymmetric _ _ _)⟩

/-- The complete homogeneous symmetric polynomial `h_i` as an element of `Λ_n`. -/
abbrev hsymmSymm (n i : ℕ) : symmetricSubalgebra (Fin n) R :=
  ⟨hsymm (Fin n) R i, (mem_symmetricSubalgebra _).2 (hsymm_isSymmetric _ _ _)⟩

/-- The power sum `p_i` as an element of `Λ_n`. -/
abbrev psumSymm (n i : ℕ) : symmetricSubalgebra (Fin n) R :=
  ⟨psum (Fin n) R i, (mem_symmetricSubalgebra _).2 (psum_isSymmetric _ _ _)⟩

variable (R) in
/-- `ω_n(e_i) = h_i` for `i ≤ n`. -/
theorem omegaFin_esymmSymm (n : ℕ) {i : ℕ} (hi : i ≤ n) :
    omegaFin R n (esymmSymm n i) = hsymmSymm n i := by
  rcases i with _ | i
  · have h0 : (esymmSymm n 0 : symmetricSubalgebra (Fin n) R) = 1 :=
      Subtype.ext (by simp)
    have h1 : (hsymmSymm n 0 : symmetricSubalgebra (Fin n) R) = 1 :=
      Subtype.ext (by simp)
    rw [h0, h1, map_one]
  · have h : (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm (esymmSymm n (i + 1)) =
        X ⟨i, hi⟩ := esymmAlgEquiv_symm_apply R (Fintype.card_fin n) ⟨i, hi⟩
    simp only [omegaFin, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [h, aeval_X]

variable (R) in
/-- Newton's identity for `e_k` and `p_k` in `Λ_n` (`k ≥ 1`). -/
theorem psumSymm_eq_mul_esymmSymm_sub_sum (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (psumSymm n k : symmetricSubalgebra (Fin n) R) =
      (-1) ^ (k + 1) * (k : symmetricSubalgebra (Fin n) R) * esymmSymm n k -
        ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1) ^ a.1 * esymmSymm n a.1 * psumSymm n a.2 := by
  apply Subtype.val_injective
  push_cast
  exact psum_eq_mul_esymm_sub_sum (Fin n) R k hk

variable (R) in
/-- Newton's identity for `h_k` and `p_k` in `Λ_n` (`k ≥ 1`). -/
theorem psumSymm_eq_mul_hsymmSymm_sub_sum (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (psumSymm n k : symmetricSubalgebra (Fin n) R) =
      (k : symmetricSubalgebra (Fin n) R) * hsymmSymm n k -
        ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k, hsymmSymm n a.1 * psumSymm n a.2 := by
  apply Subtype.val_injective
  push_cast
  exact psum_eq_mul_hsymm_sub_sum hk

variable (R) in
/-- `ω_n(p_k) = (-1)^{k-1} p_k` for `1 ≤ k ≤ n`. -/
theorem omegaFin_psumSymm (n : ℕ) {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    omegaFin R n (psumSymm n k) = (-1) ^ (k + 1) * psumSymm n k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hsum : ∀ a ∈ {a ∈ antidiagonal k | a.1 ∈ Set.Ioo 0 k},
        omegaFin R n ((-1) ^ a.1 * esymmSymm n a.1 * psumSymm n a.2) =
          (-1) ^ (k + 1) * (hsymmSymm n a.1 * psumSymm n a.2) := by
      intro a ha
      simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha
      obtain ⟨hak, ha0, ha1⟩ := ha
      rw [map_mul, map_mul, map_pow, map_neg, map_one, omegaFin_esymmSymm R n (by omega),
        ih a.2 (by omega) (by omega) (by omega), ← hak]
      ring
    conv_lhs => rw [psumSymm_eq_mul_esymmSymm_sub_sum R n hk]
    conv_rhs => rw [psumSymm_eq_mul_hsymmSymm_sub_sum R n hk]
    rw [map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
      omegaFin_esymmSymm R n hkn, map_sum, Finset.sum_congr rfl hsum, ← Finset.mul_sum]
    ring

variable (R) in
/-- The product of `(-1) ^ (p + 1)` over a multiset `s` of naturals is `(-1) ^ m`, where `m` is
the number of even elements of `s`. -/
theorem multiset_prod_map_neg_one_pow_succ (s : Multiset ℕ) :
    (s.map fun p => (-1 : R) ^ (p + 1)).prod = (-1) ^ (s.filter Even).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.filter_cons]
    by_cases ha : Even a
    · rw [if_pos ha, Multiset.singleton_add, Multiset.card_cons, pow_succ, ha.neg_one_pow,
        one_mul, pow_succ', neg_one_mul]
    · rw [if_neg ha, zero_add, (Nat.not_even_iff_odd.1 ha).add_one.neg_one_pow, one_mul]

variable (R) in
/-- `ω_n(p_λ) = ε_λ p_λ` in `Λ_n` when every part of `λ` is at most `n`, for `p_λ` the product of
the `p_{λ_i}`. -/
theorem omegaFin_prod_psumSymm (n : ℕ) {k : ℕ} (lam : k.Partition)
    (hlam : ∀ i ∈ lam.parts, i ≤ n) :
    omegaFin R n (lam.parts.map (psumSymm n)).prod =
      (partitionSign lam : R) • (lam.parts.map (psumSymm n)).prod := by
  rw [map_multiset_prod, Multiset.map_map,
    Multiset.map_congr rfl fun p hp => (show (omegaFin R n ∘ psumSymm n) p = _ from
      omegaFin_psumSymm R n (lam.parts_pos hp) (hlam p hp)),
    Multiset.prod_map_mul, Algebra.smul_def, partitionSign]
  congr 1
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one, ← multiset_prod_map_neg_one_pow_succ R,
    map_multiset_prod, Multiset.map_map]
  simp

variable (R) in
/-- The image of `∏ p_{λ_i} ∈ Λ_n` in `MvPowerSeries (Fin n) R` is `r_n(p_λ)`. -/
theorem coe_prod_psumSymm (n : ℕ) {k : ℕ} (lam : k.Partition) :
    (((lam.parts.map (psumSymm n)).prod : symmetricSubalgebra (Fin n) R) :
        MvPowerSeries (Fin n) R) = restrictVars R n (psumPartFun R lam) := by
  change coeToMvPowerSeries.ringHom ((symmetricSubalgebra (Fin n) R).val _) = _
  rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map, psumPartFun,
    map_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun p hp =>
    (restrictVars_psumFun_of_pos R n (lam.parts_pos hp)).symm)

end

end EnumerativeCombinatorics
