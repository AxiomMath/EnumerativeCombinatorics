/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.RationalMvSeries
public import EnumerativeCombinatorics.AlgebraicSeries.Basic
public import EnumerativeCombinatorics.NoncommutativeSeries.Diagonal
public import EnumerativeCombinatorics.NoncommutativeSeries.LaurentPolynomialPowers

/-!
# Diagonals of rational series in two variables (Theorem 6.3.3)

Section 6.3 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 179:

* Example 6.3.2: `diag 1/(1 - s - t) = ∑ₙ C(2n, n) xⁿ`;
* Theorem 6.3.3: if `F(s, t) ∈ K[[s, t]] ∩ K(s, t)`, then `diag F` is algebraic.

The variables of `K[[s, t]]` are `0 = s` and `1 = t`.
-/

@[expose] public section

/-!
## The coefficients of `1/(1 - s - t)`

Section 6.3 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 179.
The coefficient of `s^a t^b` in `1/(1 - s - t)` is the binomial coefficient `C(a + b, a)`,
by Pascal's rule; this gives Example 6.3.2, `diag 1/(1 - s - t) = ∑ₙ C(2n, n) xⁿ`.

The variables of `K[[s, t]]` are `0 = s` and `1 = t`.

## Main definitions

* `EnumerativeCombinatorics.binomialMvSeries`: the series `∑ C(a + b, a) s^a t^b`.

## Main results

* `EnumerativeCombinatorics.inv_one_sub_X_sub_X`: `1/(1 - s - t) = ∑ C(a + b, a) s^a t^b`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

namespace EnumerativeCombinatorics

open PowerSeries

variable {K : Type*} [Field K]

/-- The two-variable series `∑ C(a + b, a) s^a t^b`. -/
noncomputable def binomialMvSeries (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  fun e => ((e 0 + e 1).choose (e 0) : R)

/-- The coefficient of `s^a t^b` in `binomialMvSeries R` is `C(a + b, a)`. -/
@[simp]
theorem coeff_binomialMvSeries (R : Type*) [Semiring R] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (binomialMvSeries R) = ((e 0 + e 1).choose (e 0) : R) :=
  rfl

/-- Pascal's rule: `(∑ C(a + b, a) s^a t^b) * (1 - s - t) = 1`. -/
theorem binomialMvSeries_mul_one_sub_X_sub_X (R : Type*) [Ring R] :
    binomialMvSeries R * (1 - MvPowerSeries.X 0 - MvPowerSeries.X 1) = 1 := by
  ext e
  simp only [mul_sub, mul_one, map_sub, MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial,
    coeff_binomialMvSeries, MvPowerSeries.coeff_one, Finsupp.single_le_iff]
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
  have he : e = Finsupp.equivFunOnFinite.symm ![e 0, e 1] := by
    ext i; fin_cases i <;> rfl
  rcases h0 : e 0 with _ | a <;> rcases h1 : e 1 with _ | b
  · have : e = 0 := by rw [he, h0, h1]; ext i; fin_cases i <;> rfl
    simp [this]
  · have : e ≠ 0 := fun h => by simp [h] at h1
    simp [this]
  · have : e ≠ 0 := fun h => by simp [h] at h0
    simp [this]
  · have : e ≠ 0 := fun h => by simp [h] at h0
    simp only [this, if_false, Fin.isValue, zero_ne_one, one_ne_zero, if_true,
      le_add_iff_nonneg_left, zero_le, add_tsub_cancel_right, tsub_zero]
    rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, Nat.choose_succ_succ,
      show a + (b + 1) = a + b + 1 by omega, show a + 1 + b = a + b + 1 by omega]
    push_cast
    abel

/-- `1/(1 - s - t) = ∑ C(a + b, a) s^a t^b`. -/
theorem inv_one_sub_X_sub_X :
    (1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)⁻¹ =
      binomialMvSeries K := by
  rw [MvPowerSeries.inv_eq_iff_mul_eq_one]
  · exact binomialMvSeries_mul_one_sub_X_sub_X K
  · simp

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries

open scoped RatFunc

variable {K : Type*} [Field K]

/-- **Example 6.3.2.** For `F(s, t) = 1/(1 - s - t)`, `diag F = ∑ₙ C(2n, n) xⁿ`. -/
@[enumerative_combinatorics "ex_6_3_2"]
theorem diag_inv_one_sub_X_sub_X :
    diag ((1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)⁻¹) =
      PowerSeries.mk fun n => (n.centralBinom : K) := by
  ext n
  rw [inv_one_sub_X_sub_X, coeff_diag, coeff_binomialMvSeries, PowerSeries.coeff_mk,
    Nat.centralBinom_eq_two_mul_choose]
  simp [two_mul]

/-- **Theorem 6.3.3.** Let `K` be a field and `F(s, t) ∈ K[[s, t]] ∩ K(s, t)`, i.e. `F` is a
power series in `s` and `t` that represents a rational function. Then `diag F` is algebraic. -/
@[enumerative_combinatorics "thm_6_3_3"]
theorem isAlgebraicSeries_diag {F : MvPowerSeries (Fin 2) K} (hF : IsRationalMvSeries F) :
    IsAlgebraicSeries (diag F) := by
  obtain ⟨S, hS, -, G, hG, hsum⟩ := exists_isRational_hsum_wordsOver_one_eq_diag F hF
  have h := isAlgebraic_hsum_wordsOver hS 1 G hG
  rw [hsum] at h
  exact (mem_algebraicSeries_iff _).1 (mem_algebraicClosure_iff.2 h)

end EnumerativeCombinatorics
