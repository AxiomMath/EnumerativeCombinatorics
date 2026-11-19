/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Rational power series in one variable: definitions and first bridges

## Definitions

The objects of Sections 4.1-4.4 of Stanley, *Enumerative Combinatorics* Vol. 1, that are not
shared with later sections: the translation of the linear recurrence (4.2) attached to a
polynomial `Q` into Mathlib's `LinearRecurrence`, and the degree of a quasipolynomial.

The expansion of a rational function as a power series, the substitution `x ↦ 1/x` on rational
functions, the linear recurrence (4.2) (on `ℕ` and on `ℤ`), the sums `∑ Pᵢ(n) γᵢⁿ` of (4.3), the
exceptional correction of Proposition 4.2.2, the series `F̄(x) = ∑_{n ≥ 1} f(-n) xⁿ` of
Proposition 4.2.3, quasipolynomials of bounded degree, rational power series
(`IsRationalSeries`), the Hadamard product (`hadamardProd`) and quasipolynomials
(`IsQuasipolynomial`, `IsQuasipolynomialInt`) are in `EnumerativeCombinatorics.Definitions`.
The degree of a rational function is Mathlib's `RatFunc.intDegree`.

## Rational power series and linear recurrences

Section 4.1 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 535-536): the two readings of
"rational power series" (a cleared quotient `F Q = P` with `Q(0) ≠ 0`, and a power series that
is the expansion of a rational function in `K(x)`) agree, and the denominator may be normalised
to `Q(0) = 1`; the recurrence (4.2) agrees with Mathlib's `LinearRecurrence` normalisation;
`∑ f(n) xⁿ = P/Q` with `deg P < deg Q` is equivalent to the recurrence (4.2) over any commutative
ring; and the expansion of `1/(1 - γx)^j` in its cleared form.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {K : Type*}

/-- The recurrence (4.2) of `Q` in Mathlib's normalisation `u (n + d) = ∑_{i < d} cᵢ u (n + i)`:
order `d = deg Q` and `cᵢ = -Q.coeff (d - i)`. -/
@[enumerative_combinatorics "def_4_1_p535_mathlib_recurrence"]
def recurrenceOf [CommRing K] (Q : K[X]) : LinearRecurrence K :=
  ⟨Q.natDegree, fun i => -Q.coeff (Q.natDegree - i)⟩

section Quasipolynomials

variable [Semiring K]

/-- `f : ℕ → K` is a quasipolynomial of quasiperiod `N` and degree `d`: its constituents
`f₀, …, f_{N-1}` have degree at most `d` and one of them has degree exactly `d`, i.e.
`max deg fᵢ = d` (p. 546). -/
@[enumerative_combinatorics "def_4_4_p546_degree"]
def IsQuasipolynomialDeg (N d : ℕ) (f : ℕ → K) : Prop :=
  0 < N ∧ ∃ p : ℕ → K[X], (∀ i < N, (p i).degree ≤ d) ∧ (∃ i < N, (p i).degree = d) ∧
    ∀ n : ℕ, f n = (p (n % N)).eval (n : K)

end Quasipolynomials

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial

section Field

variable {K : Type*} [Field K]

open RatFunc in
/-- A polynomial has the same image in `K((x))` through `K[[x]]` as through `K(x)`. -/
theorem ofPowerSeries_coe_eq_algebraMap (P : K[X]) :
    HahnSeries.ofPowerSeries ℤ K (P : PowerSeries K) =
      algebraMap (RatFunc K) (LaurentSeries K) (algebraMap K[X] (RatFunc K) P) :=
  RatFunc.coe_coe P

open RatFunc in
/-- A rational power series is the expansion of a rational function. -/
theorem IsRationalSeries.exists_isExpansion {F : PowerSeries K} (hF : IsRationalSeries F) :
    ∃ r : RatFunc K, IsExpansion F r := by
  obtain ⟨P, Q, hQ, h⟩ := hF
  have hQL : algebraMap (RatFunc K) (LaurentSeries K) (algebraMap K[X] (RatFunc K) Q) ≠ 0 := by
    rw [_root_.map_ne_zero, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
    exact fun h0 => hQ (by simp [h0])
  refine ⟨algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q, ?_⟩
  have h2 := congrArg (HahnSeries.ofPowerSeries ℤ K) h
  rw [map_mul, ofPowerSeries_coe_eq_algebraMap, ofPowerSeries_coe_eq_algebraMap] at h2
  change _ = algebraMap (RatFunc K) (LaurentSeries K) _
  rw [map_div₀]
  exact eq_div_of_mul_eq hQL h2

open RatFunc in
/-- The expansion of a rational function is a rational power series. -/
theorem IsExpansion.isRationalSeries {F : PowerSeries K} {r : RatFunc K} (hr : IsExpansion F r) :
    IsRationalSeries F := by
  change _ = algebraMap (RatFunc K) (LaurentSeries K) r at hr
  have hrd : r * algebraMap K[X] (RatFunc K) r.denom = algebraMap K[X] (RatFunc K) r.num :=
    ((div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
      r.denom_ne_zero)).mp (RatFunc.num_div_denom r)).symm
  have h1 : HahnSeries.ofPowerSeries ℤ K (F * (r.denom : PowerSeries K)) =
      HahnSeries.ofPowerSeries ℤ K (r.num : PowerSeries K) := by
    rw [map_mul, hr, ofPowerSeries_coe_eq_algebraMap, ofPowerSeries_coe_eq_algebraMap,
      ← map_mul, hrd]
  have h2 := HahnSeries.ofPowerSeries_injective h1
  refine ⟨r.num, r.denom, fun h0 => ?_, h2⟩
  have hn : r.num.coeff 0 = 0 := by
    rw [← Polynomial.coeff_coe, ← h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (r.denom : PowerSeries K), coeff_coe, h0,
      mul_zero]
  exact not_isUnit_X ((RatFunc.isCoprime_num_denom r).isUnit_of_dvd' (X_dvd_iff.mpr hn)
    (X_dvd_iff.mpr h0))

/-- A power series is rational (`F Q = P` with `Q(0) ≠ 0`) if and only if it is the expansion of
a rational function `r ∈ K(x)`: the ring of rational power series is `K[[x]] ∩ K(x)` (p. 535). -/
@[enumerative_combinatorics "lem_4_1_p535_rational_iff_expansion"]
theorem isRationalSeries_iff_exists_isExpansion (F : PowerSeries K) :
    IsRationalSeries F ↔ ∃ r : RatFunc K, IsExpansion F r :=
  ⟨IsRationalSeries.exists_isExpansion, fun ⟨_, hr⟩ => hr.isRationalSeries⟩

/-- A power series is rational if and only if `F Q = P` for polynomials `P, Q` with `Q(0) = 1`
(p. 535: the denominator may be normalised as in Theorem 4.1.1). -/
@[enumerative_combinatorics "lem_4_1_p535_rational_normalized"]
theorem isRationalSeries_iff_exists_coeff_zero_eq_one (F : PowerSeries K) :
    IsRationalSeries F ↔ ∃ P Q : K[X], Q.coeff 0 = 1 ∧ F * (Q : PowerSeries K) = P := by
  constructor
  · rintro ⟨P, Q, hQ, h⟩
    refine ⟨C (Q.coeff 0)⁻¹ * P, C (Q.coeff 0)⁻¹ * Q, by simp [hQ], ?_⟩
    rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_left_comm, h]
  · rintro ⟨P, Q, hQ, h⟩
    exact ⟨P, Q, by simp [hQ], h⟩

end Field

section CommRing

variable {R : Type*} [CommRing R]

/-- For `Q(0) = 1`, the left side of the recurrence (4.2) at `n` is
`f(n + d) + ∑_{i < d} Q.coeff (d - i) f(n + i)`, with `d = deg Q`. -/
theorem sum_range_coeff_mul_eq_add_sum {Q : R[X]} (hQ0 : Q.coeff 0 = 1) (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) =
      f (n + Q.natDegree) + ∑ i ∈ range Q.natDegree, Q.coeff (Q.natDegree - i) * f (n + i) := by
  rw [← Finset.sum_range_reflect, Finset.sum_range_succ, add_comm]
  congr 1
  · simp [hQ0]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 2
    omega

/-- For `Q(0) = 1`, a sequence solves Mathlib's linear recurrence `recurrenceOf Q` if and only if
it satisfies the recurrence (4.2) of `Q` (p. 535). -/
@[enumerative_combinatorics "lem_4_1_p535_recurrence_bridge"]
theorem isSolution_recurrenceOf_iff {Q : R[X]} (hQ0 : Q.coeff 0 = 1) (f : ℕ → R) :
    (recurrenceOf Q).IsSolution f ↔ SatisfiesRecurrence Q f := by
  refine forall_congr' fun n => ?_
  rw [sum_range_coeff_mul_eq_add_sum hQ0]
  change f (n + Q.natDegree) = ∑ i : Fin Q.natDegree, -Q.coeff (Q.natDegree - i) * f (n + i) ↔ _
  rw [Fin.sum_univ_eq_sum_range (fun i => -Q.coeff (Q.natDegree - i) * f (n + i)) Q.natDegree]
  simp only [neg_mul, Finset.sum_neg_distrib]
  rw [eq_neg_iff_add_eq_zero]

/-- For `Q(0) = 1`, the characteristic polynomial of the recurrence `recurrenceOf Q` is the
reversal `x^{deg Q} Q(1/x)` of `Q` (p. 535). -/
@[enumerative_combinatorics "lem_4_1_p535_recurrence_charpoly"]
theorem charPoly_recurrenceOf {Q : R[X]} (hQ0 : Q.coeff 0 = 1) :
    (recurrenceOf Q).charPoly = Q.reverse := by
  ext m
  change (monomial Q.natDegree 1 -
    ∑ i : Fin Q.natDegree, monomial (i : ℕ) (-Q.coeff (Q.natDegree - i))).coeff m = _
  rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (-Q.coeff (Q.natDegree - i))) Q.natDegree,
    coeff_sub, finsetSum_coeff, coeff_reverse]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  rcases lt_trichotomy m Q.natDegree with h | h | h
  · simp [h, h.ne', revAt_le h.le]
  · subst h
    simp [hQ0]
  · have : revAt Q.natDegree m = m := if_neg (not_le.mpr h)
    simp [h.ne, not_lt.mpr h.le, this, coeff_eq_zero_of_natDegree_lt h]

/-- The `m`-th coefficient of `(∑ f(n) xⁿ) Q` is `∑_{i ≤ m} Q.coeff i f(m - i)`. -/
theorem coeff_mk_mul_coe (Q : R[X]) (f : ℕ → R) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.mk f * (Q : PowerSeries R)) =
      ∑ i ∈ range (m + 1), Q.coeff i * f (m - i) := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (Q : PowerSeries R) * PowerSeries.coeff b (PowerSeries.mk f))]
  simp

/-- The coefficient of `x^{n + deg Q}` in `(∑ f(n) xⁿ) Q` is the left side of the
recurrence (4.2) at `n`. -/
theorem coeff_add_natDegree_mk_mul_coe (Q : R[X]) (f : ℕ → R) (n : ℕ) :
    PowerSeries.coeff (n + Q.natDegree) (PowerSeries.mk f * (Q : PowerSeries R)) =
      ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) := by
  rw [coeff_mk_mul_coe]
  symm
  refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
  · simp only [Finset.mem_range] at hi ⊢
    omega
  · simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- For `deg Q ≤ c ≤ N`, the coefficient of `x^N` in `(∑ f(n) xⁿ) Q` is
`∑_{i ≤ c} Q.coeff i f(N - i)`. -/
theorem coeff_mk_mul_coe_of_natDegree_le {Q : R[X]} {c : ℕ} (hQ : Q.natDegree ≤ c) (f : ℕ → R)
    {N : ℕ} (hN : c ≤ N) :
    PowerSeries.coeff N (PowerSeries.mk f * (Q : PowerSeries R)) =
      ∑ i ∈ range (c + 1), Q.coeff i * f (N - i) := by
  rw [coeff_mk_mul_coe]
  symm
  refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
  · simp only [Finset.mem_range] at hi ⊢
    omega
  · simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- `∑ f(n) xⁿ = P(x)/Q(x)` for a polynomial `P` with `deg P < deg Q` (cleared:
`(∑ f(n) xⁿ) Q = P`) if and only if `f` satisfies the recurrence (4.2) of `Q`; the equivalence
(i) ⇔ (ii) of Theorem 4.1.1, for any polynomial `Q` over any commutative ring (p. 536). -/
@[enumerative_combinatorics "lem_4_1_p536_series_iff_recurrence"]
theorem exists_degree_lt_mk_mul_eq_iff_satisfiesRecurrence (Q : R[X]) (f : ℕ → R) :
    (∃ P : R[X], P.degree < Q.natDegree ∧ PowerSeries.mk f * (Q : PowerSeries R) = P) ↔
      SatisfiesRecurrence Q f := by
  refine ⟨fun ⟨P, hP, hPQ⟩ n => ?_, fun h => ?_⟩
  · rw [← coeff_add_natDegree_mk_mul_coe, hPQ, coeff_coe]
    exact coeff_eq_zero_of_degree_lt (hP.trans_le (by exact_mod_cast le_add_self))
  · refine ⟨PowerSeries.trunc Q.natDegree (PowerSeries.mk f * (Q : PowerSeries R)),
      PowerSeries.degree_trunc_lt _ _, ?_⟩
    ext m
    rw [coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hm
    · rfl
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + Q.natDegree := ⟨m - Q.natDegree, by omega⟩
      exact (coeff_add_natDegree_mk_mul_coe Q f n).trans (h n)

/-- For `j ≥ 1` and `γ ∈ R`, `1/(1 - γx)^j = ∑_{n ≥ 0} γⁿ C(j + n - 1, j - 1) xⁿ`, in the
cleared form `(∑_{n ≥ 0} γⁿ C(j + n - 1, j - 1) xⁿ) (1 - γx)^j = 1` (p. 536). -/
@[enumerative_combinatorics "lem_4_1_p536_inv_one_sub_pow"]
theorem mk_pow_mul_choose_mul_one_sub_C_mul_X_pow (γ : R) {j : ℕ} (hj : 1 ≤ j) :
    PowerSeries.mk (fun n => γ ^ n * ((j + n - 1).choose (j - 1) : R)) *
      (((1 - C γ * X) ^ j : R[X]) : PowerSeries R) = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  have h1 : PowerSeries.mk 1 ^ (d + 1) * (1 - PowerSeries.X) ^ (d + 1) = (1 : PowerSeries R) := by
    rw [← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add] at h1
  have h2 := congrArg (PowerSeries.rescale γ) h1
  rw [map_mul, map_pow, PowerSeries.rescale_mk, map_sub, map_one, PowerSeries.rescale_X] at h2
  convert h2 using 2
  · ext n
    simp
  · simp

end CommRing

end EnumerativeCombinatorics
