/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.Basic

/-!
# Polynomial functions and rational generating functions

Section 4.3 of Stanley, *Enumerative Combinatorics* Vol. 1 (p. 543): the vanishing of the
`(d + 1)`-st forward difference of `f : ℕ → K` is the alternating sum
`∑_{i=0}^{d+1} (-1)^{d+1-i} C(d+1, i) f(n + i) = 0`; Corollary 4.3.1:
`∑ f(n) xⁿ = P(x)/(1-x)^{d+1}` with `deg P ≤ d`, this alternating-sum recurrence, and `f` being a
polynomial function of degree at most `d` are equivalent; and, in that situation, `f` has degree
exactly `d` if and only if `P(1) ≠ 0`.

A polynomial function of degree at most `d` is written inline as
`∃ p : K[X], p.degree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : K)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {K : Type*}

section CommRing

variable {R : Type*} [CommRing R]

/-- The coefficients of `(1 - X)^m`: the coefficient of `X^i` is `(-1)^i C(m, i)`. -/
theorem coeff_one_sub_X_pow (m i : ℕ) :
    ((1 - X : R[X]) ^ m).coeff i = (-1) ^ i * (m.choose i : R) := by
  have h : (1 - X : R[X]) ^ m =
      ∑ k ∈ range (m + 1), C ((-1) ^ k * (m.choose k : R)) * X ^ k := by
    rw [show (1 : R[X]) - X = C (-1) * X + 1 by simp; ring, add_pow]
    refine sum_congr rfl fun k _ => ?_
    simp only [one_pow, mul_one, mul_pow, ← C_pow, C_mul]
    simp
    ring
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with hi
  · rfl
  · simp only [mem_range, not_lt] at hi
    simp [Nat.choose_eq_zero_of_lt (by omega : m < i)]

/-- If `f(n) = p(n)` on `ℕ`, the forward differences of `f` at `n` are those of the polynomial
function `x ↦ p(x)` at `n`. -/
private theorem fwdDiff_iter_apply_nat_eq_eval (f : ℕ → R) (p : R[X])
    (hp : ∀ n : ℕ, f n = p.eval (n : R)) (m n : ℕ) :
    (fwdDiff 1)^[m] f n = (fwdDiff 1)^[m] p.eval (n : R) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  simp [zsmul_eq_mul, hp]

end CommRing

/-- The two forms of Corollary 4.3.1(ii): `Δ^{d+1} f = 0` for `f : ℕ → R` if and only if
`∑_{i=0}^{d+1} (-1)^{d+1-i} C(d+1, i) f(n + i) = 0` for every `n ∈ ℕ` (p. 543). -/
@[enumerative_combinatorics "lem_4_3_p543_delta_iff_sum"]
theorem fwdDiff_iter_succ_eq_zero_iff_sum_choose_shift {R : Type*} [CommRing R] (f : ℕ → R)
    (d : ℕ) :
    (fwdDiff 1)^[d + 1] f = 0 ↔
      ∀ n : ℕ, ∑ i ∈ range (d + 2), (-1 : R) ^ (d + 1 - i) * ((d + 1).choose i : R) * f (n + i)
        = 0 := by
  simp only [funext_iff, Pi.zero_apply]
  refine forall_congr' fun n => ?_
  rw [fwdDiff_iter_eq_sum_shift]
  simp [zsmul_eq_mul]

variable [Field K] [CharZero K]

/-- The coefficient of `x^{n+d+1}` in `(∑ f(m) xᵐ)(1 - x)^{d+1}` is the alternating sum
`∑_{i=0}^{d+1} (-1)^{d+1-i} C(d+1, i) f(n + i)`. -/
private theorem coeff_add_succ_mk_mul_one_sub_X_pow (f : ℕ → K) (d n : ℕ) :
    PowerSeries.coeff (n + (d + 1)) (PowerSeries.mk f * (1 - PowerSeries.X) ^ (d + 1)) =
      ∑ i ∈ range (d + 2), (-1 : K) ^ (d + 1 - i) * ((d + 1).choose i : K) * f (n + i) := by
  have hcoe : (((1 - X : K[X]) ^ (d + 1) : K[X]) : PowerSeries K) =
      (1 - PowerSeries.X) ^ (d + 1) := by
    simp [Polynomial.coe_pow]
  rw [← hcoe, mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_coe, PowerSeries.coeff_mk, coeff_one_sub_X_pow]
  rw [← sum_subset (range_subset_range.2 (by omega : d + 2 ≤ (n + (d + 1)).succ))]
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show d + 2 - 1 - j = d + 1 - j by omega, show n + (d + 1) - (d + 1 - j) = n + j by omega,
      Nat.choose_symm (by omega)]
  · intro k _ hk
    simp only [mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- (i) ⇔ (ii) of Corollary 4.3.1: the case `Q = (1 - x)^{d+1}` of Theorem 4.1.1. -/
private theorem exists_mk_mul_one_sub_X_pow_iff_sum_choose_shift (f : ℕ → K) (d : ℕ) :
    (∃ P : K[X], P.degree ≤ d ∧
          PowerSeries.mk f * (1 - PowerSeries.X) ^ (d + 1) = (P : PowerSeries K)) ↔
        ∀ n : ℕ, ∑ i ∈ range (d + 2),
          (-1 : K) ^ (d + 1 - i) * ((d + 1).choose i : K) * f (n + i) = 0 := by
  constructor
  · rintro ⟨P, hPd, hP⟩ n
    rw [← coeff_add_succ_mk_mul_one_sub_X_pow, hP, coeff_coe]
    refine coeff_eq_zero_of_degree_lt (hPd.trans_lt ?_)
    exact_mod_cast (by omega : d < n + (d + 1))
  · intro h
    refine ⟨PowerSeries.trunc (d + 1) (PowerSeries.mk f * (1 - PowerSeries.X) ^ (d + 1)),
      degree_le_of_natDegree_le (Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt _ d)), ?_⟩
    ext m
    rw [coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hm
    · rfl
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hm)
      rw [coeff_add_succ_mk_mul_one_sub_X_pow, h]

/-- (ii) ⇒ (iii) of Corollary 4.3.1, via Newton's forward-difference formula: if
`Δ^{d+1} f = 0`, then `f` is a polynomial function of degree at most `d`. -/
private theorem exists_degree_le_eval_of_fwdDiff_iter_eq_zero (f : ℕ → K) (d : ℕ)
    (hf : (fwdDiff 1)^[d + 1] f = 0) :
    ∃ p : K[X], p.degree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : K) := by
  refine ⟨∑ k ∈ range (d + 1), C ((fwdDiff 1)^[k] f 0 / k.factorial) * descPochhammer K k,
    ?_, fun n => ?_⟩
  · refine degree_le_of_natDegree_le (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    simpa [Nat.lt_succ_iff] using hk
  · have h1 := shift_eq_sum_fwdDiff_iter (1 : ℕ) f n 0
    simp only [smul_eq_mul, mul_one, zero_add] at h1
    rw [h1, eval_finsetSum]
    simp only [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, nsmul_eq_mul]
    have hfac : ∀ k : ℕ, ((k.factorial : ℕ) : K) ≠ 0 := fun k => by
      exact_mod_cast k.factorial_ne_zero
    have e : ∀ k ∈ range (d + 1), (fwdDiff 1)^[k] f 0 / (k.factorial : K) *
        ((k.factorial : K) * (n.choose k : K)) = (n.choose k : K) * (fwdDiff 1)^[k] f 0 := by
      intro k _
      field_simp [hfac k]
    rw [sum_congr rfl e, sum_subset (range_subset_range.2 (by omega : n + 1 ≤ n + d + 1)),
      ← sum_subset (range_subset_range.2 (by omega : d + 1 ≤ n + d + 1))]
    · intro k hk hk'
      simp only [mem_range, not_lt] at hk hk'
      have hk0 : (fwdDiff 1)^[k] f = 0 := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
        rw [add_comm, Function.iterate_add_apply, hf]
        exact Function.iterate_fixed (fwdDiff_const (1 : ℕ) (0 : K)) j
      rw [hk0]
      simp
    · intro k hk hk'
      simp only [mem_range, not_lt] at hk hk'
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-- Corollary 4.3.1: for `f : ℕ → K` and `d ∈ ℕ` the following are equivalent:
(i) `∑_{n ≥ 0} f(n) xⁿ = P(x)/(1 - x)^{d+1}` for a polynomial `P` with `deg P ≤ d` (cleared:
`(∑ f(n) xⁿ)(1 - x)^{d+1} = P`);
(ii) `∑_{i=0}^{d+1} (-1)^{d+1-i} C(d+1, i) f(n + i) = 0` for all `n ∈ ℕ`;
(iii) `f` is a polynomial function of degree at most `d`: `f(n) = p(n)` for all `n ∈ ℕ`, for a
polynomial `p` with `deg p ≤ d` (p. 543). -/
@[enumerative_combinatorics "cor_4_3_1a"]
theorem tfae_mk_mul_one_sub_X_pow_sum_choose_shift_polynomial (f : ℕ → K) (d : ℕ) :
    List.TFAE
      [∃ P : K[X], P.degree ≤ d ∧
          PowerSeries.mk f * (1 - PowerSeries.X) ^ (d + 1) = (P : PowerSeries K),
        ∀ n : ℕ, ∑ i ∈ range (d + 2),
          (-1 : K) ^ (d + 1 - i) * ((d + 1).choose i : K) * f (n + i) = 0,
        ∃ p : K[X], p.degree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : K)] := by
  tfae_have 1 ↔ 2 := exists_mk_mul_one_sub_X_pow_iff_sum_choose_shift f d
  tfae_have 2 → 3 := fun h =>
    exists_degree_le_eval_of_fwdDiff_iter_eq_zero f d
      ((fwdDiff_iter_succ_eq_zero_iff_sum_choose_shift f d).2 h)
  tfae_have 3 → 2 := by
    rintro ⟨p, hpd, hp⟩
    refine (fwdDiff_iter_succ_eq_zero_iff_sum_choose_shift f d).1 ?_
    funext n
    rw [fwdDiff_iter_apply_nat_eq_eval f p hp,
      fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le (natDegree_le_of_degree_le hpd))]
    rfl
  tfae_finish

/-- Corollary 4.3.1 (Moreover): if `(∑ f(n) xⁿ)(1 - x)^{d+1} = P` with `deg P ≤ d`, and
`f(n) = p(n)` for all `n ∈ ℕ` with `deg p ≤ d`, then `f` has degree exactly `d` (`deg p = d`) if
and only if `P(1) ≠ 0` (p. 543). -/
@[enumerative_combinatorics "cor_4_3_1b"]
theorem degree_eq_iff_eval_one_ne_zero_of_mk_mul_one_sub_X_pow {f : ℕ → K} {d : ℕ} {P p : K[X]}
    (hPd : P.degree ≤ d)
    (hP : PowerSeries.mk f * (1 - PowerSeries.X) ^ (d + 1) = (P : PowerSeries K))
    (hpd : p.degree ≤ d) (hp : ∀ n : ℕ, f n = p.eval (n : K)) :
    p.degree = d ↔ P.eval 1 ≠ 0 := by
  -- `Δ^d f(0) = d! · [x^d] p`
  have hd : (fwdDiff 1)^[d] f 0 = p.coeff d * d.factorial := by
    rw [fwdDiff_iter_apply_nat_eq_eval f p hp, Nat.cast_zero]
    rcases (natDegree_le_of_degree_le hpd).lt_or_eq with h | h
    · rw [fwdDiff_iter_eq_zero_of_degree_lt h, coeff_eq_zero_of_natDegree_lt h]
      simp
    · have := fwdDiff_iter_degree_eq_factorial p
      rw [h] at this
      rw [this]
      simp [leadingCoeff, h]
  -- `P(1) = Δ^d f(0)`
  have hP1 : P.eval 1 = (fwdDiff 1)^[d] f 0 := by
    have hS : (P : PowerSeries K) * PowerSeries.mk 1 =
        PowerSeries.mk f * (((1 - X) ^ d : K[X]) : PowerSeries K) := by
      rw [← hP, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
      linear_combination (PowerSeries.mk f * (1 - PowerSeries.X) ^ d) *
        PowerSeries.mk_one_mul_one_sub_eq_one K
    have h2 := congrArg (PowerSeries.coeff d) hS
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
    simp only [coeff_coe, PowerSeries.coeff_mk, Pi.one_apply, mul_one,
      coeff_one_sub_X_pow] at h2
    rw [eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le (natDegree_le_of_degree_le hPd)),
      fwdDiff_iter_eq_sum_shift]
    simp only [one_pow, mul_one, zero_add, smul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [h2]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [Nat.choose_symm (by omega)]
    ring
  rw [hP1, hd]
  exact ⟨fun h => mul_ne_zero (coeff_ne_zero_of_eq_degree h)
    (by exact_mod_cast d.factorial_ne_zero),
    fun h => le_antisymm hpd (le_degree_of_ne_zero (left_ne_zero_of_mul h))⟩

end EnumerativeCombinatorics
