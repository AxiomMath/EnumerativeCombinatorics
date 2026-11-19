/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# The relation between `e_n` and `h_n`

Section 7.6 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 296-297.
The elementary and complete homogeneous symmetric functions satisfy
`∑_{i=0}^n (-1)^i e_i h_{n-i} = 0` for `n ≥ 1` ((7.13)), the coefficient of `tⁿ` in
`H(t) E(-t) = 1`; conversely, these equations together with `u_0 = 1` determine the sequence
`u_i = e_i`. Both are stated in the ambient ring `MvPowerSeries ℕ R`, `R` any commutative ring.

## Main results

* `EnumerativeCombinatorics.sum_neg_one_pow_mul_esymmFun_mul_hsymmFun`: (7.13).
* `EnumerativeCombinatorics.eq_esymmFun_of_sum_eq_zero`: the converse, `u_i = e_i`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable {R : Type*} [CommRing R]

open scoped Classical in
/-- The coefficient of `x^d` in `e_n` is `1` if `d` is squarefree of degree `n`, and `0`
otherwise. -/
theorem coeff_esymmFun_eq_ite (n : ℕ) (d : ℕ →₀ ℕ) :
    coeff d (esymmFun R n) = if d.degree = n ∧ ∀ i, d i ≤ 1 then 1 else 0 := by
  unfold esymmFun; rfl

open scoped Classical in
/-- The coefficient of `x^d` in `h_n` is `1` if `d` has degree `n`, and `0` otherwise. -/
theorem coeff_hsymmFun (n : ℕ) (d : ℕ →₀ ℕ) :
    coeff d (hsymmFun R n) = if d.degree = n then 1 else 0 := by
  unfold hsymmFun; rfl

/-- `e_0 = 1`. -/
@[simp]
theorem esymmFun_zero : esymmFun R 0 = 1 := by
  classical
  ext d
  rw [coeff_esymmFun_eq_ite, coeff_one]
  simp only [Finsupp.degree_eq_zero_iff]
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd]

/-- `h_0 = 1`. -/
@[simp]
theorem hsymmFun_zero : hsymmFun R 0 = 1 := by
  classical
  ext d
  rw [coeff_hsymmFun, coeff_one]
  simp only [Finsupp.degree_eq_zero_iff]

/-- A squarefree exponent vector has degree the size of its support. -/
theorem degree_eq_card_support_of_le_one {a : ℕ →₀ ℕ} (ha : ∀ i, a i ≤ 1) :
    a.degree = #a.support := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finsupp.mem_support_iff] at hj
  have := ha j
  omega

/-- For `d ≠ 0`, the signed count `∑ (-1)^{|a|}` of the squarefree `a ≤ d` vanishes. -/
theorem sum_antidiagonal_neg_one_pow_degree_eq_zero {d : ℕ →₀ ℕ} (hd : d ≠ 0)
    [DecidablePred fun a : ℕ →₀ ℕ => ∀ i, a i ≤ 1] :
    ∑ p ∈ antidiagonal d, (if ∀ i, p.1 i ≤ 1 then (-1 : R) ^ p.1.degree else 0) = 0 := by
  classical
  have key : ∑ t ∈ d.support.powerset, (-1 : R) ^ #t = 0 := by
    have := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card (x := d.support))
    push_cast at this
    rw [this]
    simp [Finsupp.support_eq_empty, hd]
  refine (Finset.sum_bij_ne_zero (fun p _ _ => p.1.support) ?_ ?_ ?_ ?_).trans key
  · intro p hp _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [mem_powerset]
    intro j hj
    rw [Finsupp.mem_support_iff] at hj ⊢
    rw [← hp]
    simp only [Finsupp.add_apply]
    omega
  · intro p hp hp0 q hq hq0 hpq
    have hp1 : ∀ i, p.1 i ≤ 1 := by
      by_contra h
      simp [h] at hp0
    have hq1 : ∀ i, q.1 i ≤ 1 := by
      by_contra h
      simp [h] at hq0
    have h1 : p.1 = q.1 := by
      ext j
      have := congrArg (j ∈ ·) hpq
      simp only [Finsupp.mem_support_iff, eq_iff_iff] at this
      have := hp1 j
      have := hq1 j
      omega
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
    have h2 : p.2 = q.2 := by
      ext j
      have a := congrArg (· j) hp
      have b := congrArg (· j) hq
      have c := congrArg (· j) h1
      simp only [Finsupp.add_apply] at a b c
      omega
    exact Prod.ext h1 h2
  · intro t ht ht0
    rw [mem_powerset] at ht
    set a : ℕ →₀ ℕ := Multiset.toFinsupp t.val with ha
    have hat : ∀ j, a j = if j ∈ t then 1 else 0 := by
      intro j
      rw [ha, Multiset.toFinsupp_apply]
      exact Multiset.count_eq_of_nodup t.nodup
    have hle : a ≤ d := by
      intro j
      rw [hat]
      split_ifs with hj
      · have := ht hj
        rw [Finsupp.mem_support_iff] at this
        omega
      · omega
    have hsq : ∀ i, a i ≤ 1 := by
      intro i
      rw [hat]
      split_ifs <;> omega
    have hsupp : a.support = t := by
      ext j
      simp [Finsupp.mem_support_iff, hat]
    refine ⟨(a, d - a), ?_, ?_, hsupp⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact add_tsub_cancel_of_le hle
    · simpa [hsq, degree_eq_card_support_of_le_one hsq, hsupp] using ht0
  · intro p _ hp0
    have hp1 : ∀ i, p.1 i ≤ 1 := by
      by_contra h
      simp [h] at hp0
    simp only [hp1, implies_true, if_true, degree_eq_card_support_of_le_one hp1]

/-- (7.13), p. 296: for `n ≥ 1`, `∑_{i=0}^n (-1)^i e_i h_{n-i} = 0`. -/
@[enumerative_combinatorics "lem_7_6_p296_eq7_13"]
theorem sum_neg_one_pow_mul_esymmFun_mul_hsymmFun {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (-1) ^ i * esymmFun R i * hsymmFun R (n - i) = 0 := by
  classical
  ext d
  have hC : ∀ i : ℕ, ((-1 : MvPowerSeries ℕ R) ^ i) = C ((-1 : R) ^ i) := by simp
  simp_rw [map_sum, map_zero, hC, mul_assoc, coeff_C_mul, coeff_mul, coeff_esymmFun_eq_ite,
    coeff_hsymmFun, Finset.mul_sum]
  rw [Finset.sum_comm]
  by_cases hdn : d.degree = n
  · have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hdn
      omega
    refine (Finset.sum_congr rfl fun p hp => ?_).trans
      (sum_antidiagonal_neg_one_pow_degree_eq_zero (R := R) hd0)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hdeg : p.1.degree + p.2.degree = n := by rw [← map_add, hp, hdn]
    by_cases hs : ∀ i, p.1 i ≤ 1
    · rw [if_pos hs, Finset.sum_eq_single p.1.degree]
      · rw [if_pos ⟨rfl, hs⟩, if_pos (by omega)]
        simp
      · intro b _ hb
        rw [if_neg (fun h => hb h.1.symm)]
        simp
      · intro hb
        rw [Finset.mem_range] at hb
        omega
    · rw [if_neg hs]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg (fun h => hs h.2)]
      simp
  · refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [Finset.mem_range] at hi
    have hdeg : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
    by_cases h1 : p.1.degree = i ∧ ∀ j, p.1 j ≤ 1
    · have h1' := h1.1
      rw [if_neg (show ¬p.2.degree = n - i by omega)]
      simp
    · rw [if_neg h1]
      simp

/-- The converse of (7.13), pp. 296-297: if `u_0 = 1` and `∑_{i=0}^n (-1)^i u_i h_{n-i} = 0`
for every `n ≥ 1`, then `u_i = e_i` for every `i`. -/
@[enumerative_combinatorics "lem_7_6_p297_converse"]
theorem eq_esymmFun_of_sum_eq_zero (u : ℕ → MvPowerSeries ℕ R) (h0 : u 0 = 1)
    (h : ∀ n, 1 ≤ n → ∑ i ∈ range (n + 1), (-1) ^ i * u i * hsymmFun R (n - i) = 0) (i : ℕ) :
    u i = esymmFun R i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · rw [h0, esymmFun_zero]
    · have hu := h (i + 1) (by omega)
      have he := sum_neg_one_pow_mul_esymmFun_mul_hsymmFun (R := R) (n := i + 1) (by omega)
      rw [Finset.sum_range_succ] at hu he
      have hsum : ∑ j ∈ range (i + 1), (-1) ^ j * u j * hsymmFun R (i + 1 - j) =
          ∑ j ∈ range (i + 1), (-1) ^ j * esymmFun R j * hsymmFun R (i + 1 - j) :=
        Finset.sum_congr rfl fun j hj => by rw [ih j (by simpa using hj)]
      rw [hsum, ← he, add_right_inj, Nat.sub_self, hsymmFun_zero, mul_one, mul_one] at hu
      have hunit : IsUnit ((-1 : MvPowerSeries ℕ R) ^ (i + 1)) := (isUnit_neg_one).pow _
      exact hunit.mul_left_cancel hu

end EnumerativeCombinatorics
