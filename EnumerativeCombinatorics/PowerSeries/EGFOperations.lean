/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.Basic
public import EnumerativeCombinatorics.PowerSeries.CoeffEGF
public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse
public import EnumerativeCombinatorics.Poset.Basic

/-!
# Operations on exponential generating functions (Section 5.1)

## Proposition 5.1.15 and the derivative (5.9)

The coefficientwise identities behind Proposition 5.1.15 of Stanley, *Enumerative Combinatorics*
Vol. 2: sums, multiplication by `x`, differentiation and `x d/dx` of exponential generating
functions, and the derivative (5.9) of `exp E_f`.

## The recurrences of the exponential formula (Proposition 5.1.7)

If `E_h = exp E_f`, the recurrences (5.7) and (5.8) of Stanley, *Enumerative Combinatorics*
Vol. 2, read off from `E_h' = E_f' E_h`.

### Main results

* `apply_succ_eq_sum_of_egf_eq_exp_subst`: the recurrence (5.7),
  `h (n + 1) = ∑ k ≤ n, (n choose k) h k f (n + 1 - k)`.
* `apply_succ_eq_sub_sum_of_egf_eq_exp_subst`: the recurrence (5.8), solving (5.7) for
  `f (n + 1)`.

### Implementation notes

The derivative of `egf a` is `egf` of the shifted sequence `n ↦ a (n + 1)`, and an
exponential generating function determines its sequence; comparing coefficients in
`E_h' = E_h E_f'` with the product formula for exponential generating functions gives (5.7).
Since `f 0 = 0`, the constant term of `exp (E_f)` is `1`, so `h 0 = 1`, which isolates the
`k = 0` term of (5.7) and gives (5.8).

### References

* [Sta99] R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Proposition 5.1.7.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- `(n + 1) / (n + 1)! = 1 / n!`, as elements of a `ℚ`-algebra. -/
theorem algebraMap_inv_factorial_succ_mul_cast (n : ℕ) :
    algebraMap ℚ K (1 / (n + 1).factorial) * ((n + 1 : ℕ) : K) =
      algebraMap ℚ K (1 / n.factorial) := by
  rw [← map_natCast (algebraMap ℚ K), ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- Proposition 5.1.15, (5.14) and (5.18): if `h₁(n) = f(n) + g(n)` then `E_{h₁} = E_f + E_g`. -/
@[enumerative_combinatorics "prop_5_1_15a"]
theorem egf_eq_egf_add_egf (f g h₁ : ℕ → K)
    (hh : ∀ n, h₁ n = f n + g n) :
    egf h₁ = egf f + egf g := by
  ext n
  simp only [coeff_egf, map_add, hh, mul_add]

/-- Proposition 5.1.15, (5.15) and (5.19): if `h₂(n + 1) = (n + 1) f(n)` (and `h₂(0) = 0`, the
only reading of (5.15) at `#S = 0`) then `E_{h₂} = x E_f`. -/
@[enumerative_combinatorics "prop_5_1_15b"]
theorem egf_eq_X_mul_egf (f h₂ : ℕ → K) (h0 : h₂ 0 = 0)
    (hh : ∀ n, h₂ (n + 1) = ((n + 1 : ℕ) : K) * f n) :
    egf h₂ = X * egf f := by
  ext n
  rcases n with _ | n
  · simp [coeff_egf, h0]
  · rw [coeff_succ_X_mul, coeff_egf, coeff_egf, hh, ← mul_assoc,
      algebraMap_inv_factorial_succ_mul_cast]

/-- Proposition 5.1.15, (5.16) and (5.20): if `h₃(n) = f(n + 1)` then `E_{h₃} = E_f'`. -/
@[enumerative_combinatorics "prop_5_1_15c"]
theorem egf_eq_derivative_egf (f h₃ : ℕ → K)
    (hh : ∀ n, h₃ n = f (n + 1)) :
    egf h₃ = d⁄dX K (egf f) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf, hh, mul_assoc, mul_comm (f (n + 1)), ← mul_assoc,
    ← Nat.cast_succ, algebraMap_inv_factorial_succ_mul_cast]

/-- Proposition 5.1.15, (5.17) and (5.21): if `h₄(n) = n f(n)` then `E_{h₄} = x E_f'`. -/
@[enumerative_combinatorics "prop_5_1_15d"]
theorem egf_eq_X_mul_derivative_egf (f h₄ : ℕ → K)
    (hh : ∀ n, h₄ n = (n : K) * f n) :
    egf h₄ = X * d⁄dX K (egf f) := by
  ext n
  rcases n with _ | n
  · simp [coeff_egf, hh]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_egf, coeff_egf, hh]
    push_cast
    ring

/-- (5.9): if `E_h = exp E_f` with `f 0 = 0`, then `E_h' = E_f' E_h`. -/
@[enumerative_combinatorics "lem_5_1_p6_derivative"]
theorem derivative_egf_of_egf_eq_exp_subst (f h : ℕ → K)
    (hf : f 0 = 0) (hfh : egf h = (exp K).subst (egf f)) :
    d⁄dX K (egf h) = d⁄dX K (egf f) * egf h := by
  have hc : constantCoeff (egf f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf, hf, mul_zero]
  rw [hfh, derivative_exp_subst _ hc, mul_comm]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset PowerSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The derivative of an exponential generating function is the exponential generating
function of the shifted sequence. -/
theorem derivative_egf (a : ℕ → K) : d⁄dX K (egf a) = egf fun n => a (n + 1) := by
  ext n
  simp only [egf, coeff_derivative, coeff_mk]
  rw [mul_comm _ (a (n + 1)), mul_comm _ (a (n + 1)), mul_assoc]
  congr 1
  rw [show ((n : K) + 1) = algebraMap ℚ K ((n : ℚ) + 1) by simp, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- An exponential generating function determines its sequence. -/
theorem egf_injective {a b : ℕ → K} (hab : egf a = egf b) : a = b := by
  funext n
  have := congrArg (fun p => algebraMap ℚ K (n.factorial : ℚ) * coeff n p) hab
  simp only [egf, coeff_mk, ← mul_assoc, ← map_mul] at this
  rwa [mul_one_div_cancel (by positivity), map_one, one_mul, one_mul] at this

/-- If `E_h = exp E_f` with `f 0 = 0`, then `h 0 = 1`. -/
theorem apply_zero_eq_one_of_egf_eq_exp_subst (f h : ℕ → K) (hf : f 0 = 0)
    (hfh : egf h = (exp K).subst (egf f)) : h 0 = 1 := by
  have h0 : MvPowerSeries.constantCoeff (egf f) = 0 := by
    change constantCoeff (egf f) = 0
    simp [egf, ← coeff_zero_eq_constantCoeff_apply, hf]
  have := congrArg (MvPowerSeries.constantCoeff) hfh
  rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero h0),
    finsum_eq_single _ 0 (fun d hd ↦ by rw [map_pow, h0, zero_pow hd, smul_zero])] at this
  change constantCoeff (egf h) = _ at this
  simpa [egf, ← coeff_zero_eq_constantCoeff_apply] using this

/-- Proposition 5.1.7, (5.7): if `E_h = exp E_f` with `f 0 = 0`, then for `n ≥ 0`,
`h(n + 1) = ∑_{k=0}^n (n choose k) h(k) f(n + 1 - k)`. -/
@[enumerative_combinatorics "prop_5_1_7a"]
theorem apply_succ_eq_sum_of_egf_eq_exp_subst (f h : ℕ → K)
    (hf : f 0 = 0) (hfh : egf h = (exp K).subst (egf f)) (n : ℕ) :
    h (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : K) * h k * f (n + 1 - k) := by
  have H := derivative_egf_of_egf_eq_exp_subst f h hf hfh
  rw [derivative_egf, derivative_egf, mul_comm, egf_mul] at H
  rw [congrFun (egf_injective H) n]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (mem_range.mp hk))]

/-- Proposition 5.1.7, (5.8): if `E_h = exp E_f` with `f 0 = 0`, then for `n ≥ 0`,
`f(n + 1) = h(n + 1) - ∑_{k=1}^n (n choose k) h(k) f(n + 1 - k)`. -/
@[enumerative_combinatorics "prop_5_1_7b"]
theorem apply_succ_eq_sub_sum_of_egf_eq_exp_subst (f h : ℕ → K)
    (hf : f 0 = 0) (hfh : egf h = (exp K).subst (egf f)) (n : ℕ) :
    f (n + 1) = h (n + 1) - ∑ k ∈ Icc 1 n, (n.choose k : K) * h k * f (n + 1 - k) := by
  have hI : Icc 1 n = Ico 1 (n + 1) := by ext; simp
  rw [apply_succ_eq_sum_of_egf_eq_exp_subst f h hf hfh, sum_range_succ', hI,
    sum_Ico_eq_sum_range]
  simp [apply_zero_eq_one_of_egf_eq_exp_subst f h hf hfh, add_comm 1]

end EnumerativeCombinatorics
