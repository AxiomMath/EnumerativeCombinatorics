/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.Basic

/-!
# Reciprocity for linear recurrences on `ℤ`

Section 4.2 of Stanley, *Enumerative Combinatorics* Vol. 1 (p. 541): if `f : ℤ → K` satisfies the
recurrence (4.2) of `Q` for all `n ∈ ℤ`, then `F(x) = ∑_{n ≥ 0} f(n) xⁿ` and
`F̄(x) = ∑_{n ≥ 1} f(-n) xⁿ` are rational functions with `F̄(x) = -F(1/x)` (Proposition 4.2.3).

The polynomial core is stated first, with denominators cleared: if `F Q = P` and `d = deg Q`, then
`F̄(x) · x^d Q(1/x) = -x^d P(1/x)` in `K[[x]]`, where `x^d Q(1/x)` is `Polynomial.reflect d Q`.

## Main results

* `negSeries_mul_reflect_natDegree_eq_neg_reflect`: the cleared form of `F̄(x) = -F(1/x)`.
* `exists_isExpansion_mk_and_isExpansion_negSeries_neg_ratFuncInvX`: Proposition 4.2.3.
* `degree_lt_natDegree_of_satisfiesRecurrenceInt_of_mk_mul_eq`: the recurrence on `ℤ` forces
  `deg P < deg Q`.
* `ratFuncInvX_algebraMap_mul_X_pow`: `x^N p(1/x)` is the reflection `reflect N p`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The coefficients of the product of a power series with a finite sum of monomials. -/
private theorem coeff_mul_sum_C_mul_X_pow (F : PowerSeries R) (s : Finset ℕ) (a : ℕ → R) (e : ℕ → ℕ)
    (k : ℕ) :
    PowerSeries.coeff k (F * ∑ i ∈ s, PowerSeries.C (a i) * PowerSeries.X ^ e i) =
      ∑ i ∈ s, if e i ≤ k then a i * PowerSeries.coeff (k - e i) F else 0 := by
  rw [mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_comm F, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  split_ifs <;> simp

/-- The `m`-th coefficient of `(∑_{n ≥ 0} f(n) xⁿ) Q(x)` is `∑_{i ≤ min(m, deg Q)} Qᵢ f(m - i)`. -/
private theorem coeff_mk_mul_eq_sum (Q : R[X]) (f : ℤ → R) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries R)) =
      ∑ i ∈ range (Q.natDegree + 1), if i ≤ m then Q.coeff i * f ((m : ℤ) - i) else 0 := by
  have hQ : (Q : PowerSeries R) = ∑ i ∈ range (Q.natDegree + 1),
      PowerSeries.C (Q.coeff i) * PowerSeries.X ^ i := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp
  rw [hQ, coeff_mul_sum_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simp [PowerSeries.coeff_mk, Nat.cast_sub h]
  · rfl

/-- If `f : ℤ → R` satisfies the recurrence (4.2) of `Q`, the coefficients of
`(∑_{n ≥ 0} f(n) xⁿ) Q(x)` vanish from degree `deg Q` on. -/
private theorem coeff_mk_mul_eq_zero {Q : R[X]} {f : ℤ → R} (hf : SatisfiesRecurrenceInt Q f)
    {m : ℕ} (hm : Q.natDegree ≤ m) :
    PowerSeries.coeff m (PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries R)) = 0 := by
  rw [coeff_mk_mul_eq_sum, ← hf ((m : ℤ) - Q.natDegree)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [if_pos (by simp at hi; omega)]
  ring_nf

/-- If `f : ℤ → R` satisfies the recurrence (4.2) of `Q` and `(∑_{n ≥ 0} f(n) xⁿ) Q(x) = P(x)`,
then `deg P < deg Q`. -/
theorem degree_lt_natDegree_of_satisfiesRecurrenceInt_of_mk_mul_eq {Q P : R[X]} {f : ℤ → R}
    (hf : SatisfiesRecurrenceInt Q f)
    (hP : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries R) = (P : PowerSeries R)) :
    P.degree < Q.natDegree := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [← Polynomial.coeff_coe, ← hP, coeff_mk_mul_eq_zero hf hm]

/-- If `f : ℤ → R` satisfies the recurrence (4.2) of `Q`, then `(∑_{n ≥ 0} f(n) xⁿ) Q(x)` is a
polynomial `P` with `deg P < deg Q`. -/
theorem exists_degree_lt_natDegree_mk_mul_eq_of_satisfiesRecurrenceInt {Q : R[X]} {f : ℤ → R}
    (hf : SatisfiesRecurrenceInt Q f) :
    ∃ P : R[X], P.degree < Q.natDegree ∧
      PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries R) = (P : PowerSeries R) := by
  refine ⟨PowerSeries.trunc Q.natDegree (PowerSeries.mk (fun n : ℕ => f n) * Q),
    PowerSeries.degree_trunc_lt _ _, ?_⟩
  ext m
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · exact coeff_mk_mul_eq_zero hf (by omega)

end CommRing

/-- The cleared form of the reciprocity `F̄(x) = -F(1/x)` (proof of Proposition 4.2.3, p. 541):
if `f : ℤ → R` satisfies the recurrence (4.2) of `Q` for all `n ∈ ℤ`, `d = deg Q`, and
`(∑_{n ≥ 0} f(n) xⁿ) Q(x) = P(x)`, then `F̄(x) · x^d Q(1/x) = -x^d P(1/x)` in `R[[x]]`, where
`F̄(x) = ∑_{n ≥ 1} f(-n) xⁿ` and `x^d Q(1/x)`, `x^d P(1/x)` are the reflections
`reflect d Q`, `reflect d P`. -/
@[enumerative_combinatorics "lem_4_2_p541_neg_series_cleared"]
theorem negSeries_mul_reflect_natDegree_eq_neg_reflect {R : Type*} [CommRing R] {Q P : R[X]}
    {f : ℤ → R} (hf : SatisfiesRecurrenceInt Q f)
    (hP : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries R) = (P : PowerSeries R)) :
    negSeries f * (reflect Q.natDegree Q : PowerSeries R) =
      -(reflect Q.natDegree P : PowerSeries R) := by
  set d := Q.natDegree with hd
  -- the reflection `x^d Q(1/x)` as a power series, written as a sum of monomials
  have hrefl : (reflect d Q : PowerSeries R) = ∑ i ∈ range (d + 1),
      PowerSeries.C (Q.coeff i) * PowerSeries.X ^ (d - i) := by
    have h : reflect d Q = ∑ i ∈ range (d + 1), C (Q.coeff i) * X ^ (d - i) := by
      let φ : R[X] →+ R[X] := ⟨⟨reflect d, reflect_zero⟩, fun p q => reflect_add p q d⟩
      have h := congrArg φ (Q.as_sum_range' (d + 1) (Nat.lt_succ_of_le le_rfl))
      rw [map_sum] at h
      refine h.trans (Finset.sum_congr rfl fun i hi => ?_)
      change reflect d (monomial i (Q.coeff i)) = _
      rw [← C_mul_X_pow_eq_monomial, reflect_C_mul_X_pow,
        revAt_le (by simpa [Nat.lt_succ_iff] using hi)]
    rw [h, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp
  ext k
  set T : ℕ → R := fun i => Q.coeff i * f ((d : ℤ) - i - k) with hT
  -- the recurrence at `n = -k`
  have hsum : ∑ i ∈ range (d + 1), T i = 0 := by
    rw [← hf (-(k : ℤ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hT, ← hd]
    ring_nf
  have hL : PowerSeries.coeff k (negSeries f * (reflect d Q : PowerSeries R)) =
      ∑ i ∈ range (d + 1), if d < i + k then T i else 0 := by
    rw [hrefl, coeff_mul_sum_C_mul_X_pow]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hi
    simp only [negSeries, PowerSeries.coeff_mk, hT]
    by_cases h : d < i + k
    · rw [if_pos (by omega), if_pos h, if_neg (by omega)]
      congr 2
      push_cast [Nat.cast_sub hi, Nat.cast_sub (show d - i ≤ k by omega)]
      ring
    · rw [if_neg h]
      split_ifs <;> first | rfl | simp | omega
  have hR : (reflect d P).coeff k = ∑ i ∈ range (d + 1), if i + k ≤ d then T i else 0 := by
    rw [coeff_reflect, ← Polynomial.coeff_coe, ← hP]
    by_cases hk : k ≤ d
    · rw [revAt_le hk, coeff_mk_mul_eq_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases h : i + k ≤ d
      · rw [if_pos (by omega), if_pos h, hT]
        push_cast [Nat.cast_sub hk]
        ring_nf
      · rw [if_neg (by omega), if_neg h]
    · rw [revAt_eq_self_of_lt (by omega), coeff_mk_mul_eq_zero hf (by omega)]
      symm
      exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  rw [hL, map_neg, Polynomial.coeff_coe, hR, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
  split_ifs <;> first | omega | simp

section Field

variable {K : Type*} [Field K]

/-- The substitution `x ↦ 1/x` on a polynomial is evaluation at `1/x`. -/
theorem ratFuncInvX_algebraMap (p : K[X]) :
    ratFuncInvX (algebraMap K[X] (RatFunc K) p) = aeval (RatFunc.X⁻¹ : RatFunc K) p := by
  have := RatFunc.liftAlgHom_apply_div (aeval (RatFunc.X⁻¹ : RatFunc K)) (fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero (aeval_inv_X_ne_zero (nonZeroDivisors.ne_zero hp))) p 1
  unfold ratFuncInvX
  simpa using this

/-- For `deg p ≤ N`, `x^N p(1/x)` is the reflection `reflect N p`. -/
theorem ratFuncInvX_algebraMap_mul_X_pow {p : K[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    ratFuncInvX (algebraMap K[X] (RatFunc K) p) * RatFunc.X ^ N =
      algebraMap K[X] (RatFunc K) (reflect N p) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  let _ : Invertible (RatFunc.X⁻¹ : RatFunc K) := invertibleOfNonzero (inv_ne_zero hX)
  have h := eval₂_reflect_mul_pow (algebraMap K (RatFunc K)) (RatFunc.X⁻¹ : RatFunc K) N p hp
  rw [invOf_eq_inv, inv_inv] at h
  rw [ratFuncInvX_algebraMap, aeval_def, ← h, ← aeval_def, RatFunc.aeval_X_left_eq_algebraMap,
    mul_assoc, ← mul_pow, inv_mul_cancel₀ hX, one_pow, mul_one]

/-- For `deg p ≤ N`, `p(1/x) = x^{-N} · reflect N p`. -/
theorem ratFuncInvX_algebraMap_eq_div {p : K[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    ratFuncInvX (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (reflect N p) / RatFunc.X ^ N :=
  eq_div_of_mul_eq (pow_ne_zero _ RatFunc.X_ne_zero) (ratFuncInvX_algebraMap_mul_X_pow hp)

end Field

/-- Proposition 4.2.3: let `Q ∈ K[x]` with `Q(0) ≠ 0` and let `f : ℤ → K` satisfy the
recurrence (4.2) of `Q` for all `n ∈ ℤ`. Then `F(x) = ∑_{n ≥ 0} f(n) xⁿ` is the expansion of a
rational function `r ∈ K(x)`, and `F̄(x) = ∑_{n ≥ 1} f(-n) xⁿ` is the expansion of the rational
function `-r(1/x)`; that is, `F̄(x) = -F(1/x)` as rational functions. -/
@[enumerative_combinatorics "prop_4_2_3"]
theorem exists_isExpansion_mk_and_isExpansion_negSeries_neg_ratFuncInvX {K : Type*} [Field K]
    {Q : K[X]} (hQ0 : Q.coeff 0 ≠ 0) {f : ℤ → K} (hf : SatisfiesRecurrenceInt Q f) :
    ∃ r : RatFunc K, IsExpansion (PowerSeries.mk fun n : ℕ => f n) r ∧
      IsExpansion (negSeries f) (-ratFuncInvX r) := by
  have hQ : Q ≠ 0 := fun h => hQ0 (by simp [h])
  obtain ⟨P, hPdeg, hP⟩ := exists_degree_lt_natDegree_mk_mul_eq_of_satisfiesRecurrenceInt hf
  have hPd : P.natDegree ≤ Q.natDegree := natDegree_le_of_degree_le hPdeg.le
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  have hc (p : K[X]) : ((algebraMap K[X] (RatFunc K) p : RatFunc K) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K) := (RatFunc.coe_coe p).symm
  have hQL : HahnSeries.ofPowerSeries ℤ K (Q : PowerSeries K) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj, Polynomial.coe_eq_zero_iff]
    exact hQ
  have hrQL : HahnSeries.ofPowerSeries ℤ K (reflect Q.natDegree Q : PowerSeries K) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj, Polynomial.coe_eq_zero_iff, reflect_eq_zero_iff]
    exact hQ
  refine ⟨algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q, ?_, ?_⟩
  · unfold IsExpansion
    rw [map_div₀, hc, hc, eq_div_iff hQL, ← map_mul, hP]
  · rw [map_div₀, ratFuncInvX_algebraMap_eq_div hPd, ratFuncInvX_algebraMap_eq_div le_rfl,
      div_div_div_cancel_right₀ (pow_ne_zero _ RatFunc.X_ne_zero)]
    unfold IsExpansion
    rw [map_neg, map_div₀, hc, hc, neg_div', eq_div_iff hrQL,
      ← map_mul, negSeries_mul_reflect_natDegree_eq_neg_reflect hf hP, map_neg]

end EnumerativeCombinatorics
