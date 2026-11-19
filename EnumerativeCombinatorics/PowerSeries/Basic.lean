/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Data.Rat.Star
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Formal power series (Section 1.1)

## Overview

Results of Section 1.1 of Stanley, *Enumerative Combinatorics* Vol. 1, on formal power series:
the product of exponential generating functions, the geometric series, convergence of infinite
sums and products, the binomial power `(1 + F) ^ λ`, and the formal solution of `G' = F' / F`.

Convergence is Mathlib's coefficientwise topology `PowerSeries.WithPiTopology` with the discrete
topology on the coefficients, which is the book's convergence (`tendsto_iff_eventually_coeff_eq`);
the book's degree of a power series is `PowerSeries.order`.

## Coefficientwise convergence of power series

Auxiliary results on the coefficientwise convergence of formal power series, with the topology
`PowerSeries.WithPiTopology` and the discrete topology on the coefficients, used for the
convergence of partial products `∏ j ∈ range (i + 1), (1 + G j)`.

### Main results

* `EnumerativeCombinatorics.tendsto_iff_eventually_coeff_eq'`: with discrete coefficients,
  convergence is eventual equality of every coefficient.
* `EnumerativeCombinatorics.exists_tendsto_of_eventually_coeff_succ_eq`: a sequence each of whose
  coefficients is eventually constant converges.
* `EnumerativeCombinatorics.eventually_coeff_eq_zero_of_mul`: if `A i * B i → 0` coefficientwise
  and every `A i` has constant coefficient `1`, then for each `n`, eventually all coefficients of
  `B i` of degree `≤ n` vanish.

## Substitution into the binomial and exponential series

Two facts about substituting a power series `F` with `F(0) = 0` into a power series, used in
Section 1.1 of Stanley, *Enumerative Combinatorics* Vol. 1.

* The binomial series turns addition of exponents into multiplication after substitution:
  `(1 + F) ^ (r + s) = (1 + F) ^ r * (1 + F) ^ s`.
* Over a `ℚ`-algebra, a power series `Y` is determined by its constant term and the linear
  differential equation `Y' = P * Y`; in particular `exp (G)` is the unique solution of
  `Y' = G' * Y` with `Y(0) = 1`.

### Main results

* `EnumerativeCombinatorics.binomialSeries_add_subst`: `((1 + X) ^ (r + s)).subst F` is the product
  of `((1 + X) ^ r).subst F` and `((1 + X) ^ s).subst F`.
* `EnumerativeCombinatorics.eq_of_derivative_eq_mul`: uniqueness of solutions of `Y' = P * Y`
  with given constant term.
* `EnumerativeCombinatorics.eq_zero_of_derivative_eq_mul`: a solution of `D' = P * D` with
  `D(0) = 0` is zero.
* `EnumerativeCombinatorics.derivative_exp_subst`: `(exp (G))' = exp (G) * G'`.
* `EnumerativeCombinatorics.constantCoeff_exp_subst`: `exp (G)` has constant term `1`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries Finset Filter Topology PowerSeries.WithPiTopology

/-- With the discrete topology on the coefficients, `F i → G` iff every coefficient of `F i` is
eventually the corresponding coefficient of `G`. -/
theorem tendsto_iff_eventually_coeff_eq' {R ι : Type*} [Semiring R] [TopologicalSpace R]
    [DiscreteTopology R] {l : Filter ι} (F : ι → PowerSeries R) (G : PowerSeries R) :
    Tendsto F l (𝓝 G) ↔ ∀ n, ∀ᶠ i in l, coeff n (F i) = coeff n G := by
  simp only [tendsto_iff_coeff_tendsto, nhds_discrete, tendsto_pure]

/-- A sequence of power series each of whose coefficients is eventually constant converges. -/
theorem exists_tendsto_of_eventually_coeff_succ_eq {R : Type*} [Semiring R] [TopologicalSpace R]
    [DiscreteTopology R] (F : ℕ → PowerSeries R)
    (h : ∀ n, ∀ᶠ i in atTop, coeff n (F (i + 1)) = coeff n (F i)) :
    ∃ P, Tendsto F atTop (𝓝 P) := by
  choose J hJ using fun n => eventually_atTop.1 (h n)
  refine ⟨PowerSeries.mk fun n => coeff n (F (J n)), ?_⟩
  rw [tendsto_iff_eventually_coeff_eq']
  intro n
  filter_upwards [eventually_ge_atTop (J n)] with i hi
  rw [coeff_mk]
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [hJ n i hi, ih]

/-- If `A i * B i → 0` coefficientwise and every `A i` has constant coefficient `1`, then every
coefficient of `B i` is eventually `0`. -/
theorem eventually_coeff_eq_zero_of_mul {R : Type*} [Semiring R] (A B : ℕ → PowerSeries R)
    (hA : ∀ i, constantCoeff (A i) = 1)
    (h : ∀ n, ∀ᶠ i in atTop, coeff n (A i * B i) = 0) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ m ≤ n, coeff m (B i) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hlt : ∀ᶠ i in atTop, ∀ m < n, coeff m (B i) = 0 := by
      rcases n with _ | n
      · exact Eventually.of_forall fun _ m hm => absurd hm (Nat.not_lt_zero m)
      · filter_upwards [ih n (Nat.lt_succ_self n)] with i hi m hm
        exact hi m (Nat.lt_succ_iff.1 hm)
    filter_upwards [hlt, h n] with i hi hn m hm
    rcases hm.lt_or_eq with hm | rfl
    · exact hi m hm
    · rw [coeff_mul, sum_eq_single (0, m)] at hn
      · simpa [hA i] using hn
      · rintro ⟨a, b⟩ hab hne
        rw [HasAntidiagonal.mem_antidiagonal] at hab
        have ha : a ≠ 0 := by
          rintro rfl
          exact hne (by rw [← hab, zero_add])
        have hb : b < m := by omega
        simp [hi b hb]
      · simp

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries

/-- Substituting `F` with `F(0) = 0` into `(1 + X) ^ (r + s) = (1 + X) ^ r * (1 + X) ^ s`. -/
theorem binomialSeries_add_subst {R A : Type*} [CommRing R] [BinomialRing R] [CommRing A]
    [Algebra R A] (F : PowerSeries A) (hF : constantCoeff F = 0) (r s : R) :
    (binomialSeries A (r + s)).subst F =
      (binomialSeries A r).subst F * (binomialSeries A s).subst F := by
  rw [binomialSeries_add, subst_mul (HasSubst.of_constantCoeff_zero' hF)]

/-- Over a `ℚ`-algebra, a solution `D` of `D' = P * D` with `D(0) = 0` vanishes. -/
theorem eq_zero_of_derivative_eq_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    (P D : PowerSeries A) (hD : constantCoeff D = 0) (h : d⁄dX A D = P * D) : D = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa using hD
    · have key : coeff (n + 1) D * ((n : A) + 1) = 0 := by
        rw [← coeff_derivative, h, coeff_mul]
        refine Finset.sum_eq_zero fun ij hij => ?_
        have hj : ij.2 < n + 1 := by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          omega
        rw [ih ij.2 hj, map_zero, mul_zero]
      have hunit : IsUnit ((n : A) + 1) := by
        have : ((n : A) + 1) = algebraMap ℚ A ((n : ℚ) + 1) := by simp
        rw [this]
        exact (IsUnit.mk0 _ (by positivity)).map _
      simpa using hunit.mul_left_eq_zero.mp key

/-- Over a `ℚ`-algebra, two solutions of `Y' = P * Y` with the same constant term agree. -/
theorem eq_of_derivative_eq_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    (P Y Z : PowerSeries A) (h0 : constantCoeff Y = constantCoeff Z)
    (hY : d⁄dX A Y = P * Y) (hZ : d⁄dX A Z = P * Z) : Y = Z := by
  rw [← sub_eq_zero]
  refine eq_zero_of_derivative_eq_mul P (Y - Z) (by simp [h0]) ?_
  rw [map_sub, hY, hZ, mul_sub]

/-- The chain rule for the exponential: `(exp (G))' = exp (G) * G'` when `G(0) = 0`. -/
theorem derivative_exp_subst {A : Type*} [CommRing A] [Algebra ℚ A] (G : PowerSeries A)
    (hG : constantCoeff G = 0) :
    d⁄dX A ((exp A).subst G) = (exp A).subst G * d⁄dX A G := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hG), derivative_exp]

/-- The constant term of `exp (G)` is `1` when `G(0) = 0`. -/
theorem constantCoeff_exp_subst {A : Type*} [CommRing A] [Algebra ℚ A] (G : PowerSeries A)
    (hG : constantCoeff G = 0) : constantCoeff ((exp A).subst G) = 1 := by
  have h := constantCoeff_subst (R := A) (HasSubst.of_constantCoeff_zero' hG) (exp A)
  change constantCoeff ((exp A).subst G) = _ at h
  rw [h, finsum_eq_single _ 0]
  · simp
  · intro d hd
    change coeff d (exp A) • constantCoeff (G ^ d) = 0
    simp [map_pow, hG, zero_pow hd]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries Finset Filter Topology PowerSeries.WithPiTopology

/-- The product of two exponential generating functions: `egf a * egf b = egf d` with
`d n = ∑ i, (n choose i) * a i * b (n - i)`. -/
@[enumerative_combinatorics "lem_1_1_p12_egf_mul"]
theorem egf_mul {R : Type*} [Ring R] [Algebra ℚ R] (a b : ℕ → R) :
    egf a * egf b = egf fun n => ∑ i ∈ range (n + 1), (n.choose i : R) * a i * b (n - i) := by
  ext n
  simp only [egf, coeff_mul, coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have key : (1 / (i.factorial : ℚ)) * (1 / ((n - i).factorial : ℚ)) =
      1 / (n.factorial : ℚ) * (n.choose i : ℚ) := by
    rw [← Nat.choose_mul_factorial_mul_factorial hin]
    push_cast
    have := Nat.choose_pos hin
    field_simp
  rw [mul_assoc (algebraMap ℚ R _) (a i), ← mul_assoc (a i), ← Algebra.commutes,
    ← map_natCast (algebraMap ℚ R)]
  simp only [← mul_assoc, ← map_mul, key]

/-- Example 1.1.5, the geometric series: `(∑ α ^ n x ^ n) * (1 - α x) = 1`. -/
@[enumerative_combinatorics "ex_1_1_5"]
theorem mk_pow_mul_one_sub_C_mul_X {R : Type*} [CommRing R] (α : R) :
    PowerSeries.mk (fun n => α ^ n) * (1 - C α * X) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · simp [mul_sub, ← mul_assoc, coeff_succ_mul_X, pow_succ, coeff_one]

/-- The book's convergence: with the discrete topology on the coefficients, `F i → G` iff every
coefficient of `F i` is eventually the corresponding coefficient of `G`. -/
@[enumerative_combinatorics "lem_1_1_p14_tendsto_iff_coeff"]
theorem tendsto_iff_eventually_coeff_eq {R : Type*} [Semiring R] [TopologicalSpace R]
    [DiscreteTopology R] (F : ℕ → PowerSeries R) (G : PowerSeries R) :
    Tendsto F atTop (𝓝 G) ↔ ∀ n, ∀ᶠ i in atTop, coeff n (F i) = coeff n G :=
  tendsto_iff_eventually_coeff_eq' F G

/-- Proposition 1.1.8: the series `∑ F j` converges (its partial sums converge) iff
`deg F j → ∞`. -/
@[enumerative_combinatorics "prop_1_1_8"]
theorem exists_tendsto_partialSum_iff {R : Type*} [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (F : ℕ → PowerSeries R) :
    (∃ G, Tendsto (fun i => ∑ j ∈ range (i + 1), F j) atTop (𝓝 G)) ↔
      Tendsto (fun j => (F j).order) atTop (𝓝 ⊤) := by
  constructor
  · rintro ⟨G, hG⟩
    rw [tendsto_iff_eventually_coeff_eq] at hG
    have hz : ∀ n, ∀ᶠ j in atTop, coeff n (F j) = 0 := by
      intro n
      obtain ⟨N, hN⟩ := eventually_atTop.mp <|
        (hG n).and ((tendsto_add_atTop_nat 1).eventually (hG n))
      refine eventually_atTop.mpr ⟨N + 1, fun j hj => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain ⟨h1, h2⟩ := hN k (by omega)
      rw [Finset.sum_range_succ _ (k + 1), map_add, ← h1] at h2
      simpa using h2
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    intro N
    have hall : ∀ᶠ j in atTop, ∀ n ∈ range (N + 1), coeff n (F j) = 0 :=
      (eventually_all_finset _).mpr fun n _ => hz n
    filter_upwards [hall] with j hj
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self N)
      (nat_le_order _ _ fun i hi => hj i (Finset.mem_range.mpr hi))
  · intro h
    obtain ⟨G, hG⟩ := summable_of_tendsto_order_atTop_nhds_top R h
    exact ⟨G, hG.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)⟩

/-- Proposition 1.1.9: for `G j` with zero constant term, the product `∏ (1 + G j)` converges
(its partial products converge) iff `deg G j → ∞`. -/
@[enumerative_combinatorics "prop_1_1_9"]
theorem exists_tendsto_partialProd_one_add_iff {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] (G : ℕ → PowerSeries R) (hG : ∀ j, constantCoeff (G j) = 0) :
    (∃ P, Tendsto (fun i => ∏ j ∈ range (i + 1), (1 + G j)) atTop (𝓝 P)) ↔
      Tendsto (fun j => (G j).order) atTop (𝓝 ⊤) := by
  set P : ℕ → PowerSeries R := fun i => ∏ j ∈ range (i + 1), (1 + G j) with hPdef
  have hP : ∀ i, P (i + 1) = P i + P i * G (i + 1) := fun i => by
    simp only [hPdef]
    rw [prod_range_succ _ (i + 1), mul_add, mul_one]
  have hc : ∀ i, constantCoeff (P i) = 1 := fun i => by simp [hPdef, map_prod, hG]
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  constructor
  · rintro ⟨Q, hQ⟩ n
    rw [tendsto_iff_eventually_coeff_eq'] at hQ
    have hPG : ∀ n, ∀ᶠ i in atTop, coeff n (P i * G (i + 1)) = 0 := fun n => by
      filter_upwards [hQ n, (tendsto_add_atTop_nat 1).eventually (hQ n)] with i h₀ h₁
      have := congrArg (coeff n) (hP i)
      rw [map_add, h₁, h₀] at this
      simpa using this
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (eventually_coeff_eq_zero_of_mul P (fun i => G (i + 1)) hc hPG n)
    refine eventually_atTop.2 ⟨N + 1, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine (ENat.add_one_le_iff (ENat.natCast_ne_top n)).1 (le_order _ _ fun m hm => ?_)
    exact hN i (by omega) m (Nat.lt_succ_iff.1 (by exact_mod_cast hm))
  · intro h
    apply exists_tendsto_of_eventually_coeff_succ_eq
    intro n
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (h n)] with i hi
    rw [hP, map_add, coeff_of_lt_order n ((hi.trans_le le_add_self).trans_le
      (le_order_mul _ _)), add_zero]

/-- Example 1.1.10: `(1 + F) ^ (λ + μ) = (1 + F) ^ λ * (1 + F) ^ μ` when `F(0) = 0`. -/
@[enumerative_combinatorics "lem_1_1_10_pow_add"]
theorem binomialPow_add {R A : Type*} [CommRing R] [BinomialRing R] [CommRing A] [Algebra R A]
    (F : PowerSeries A) (hF : constantCoeff F = 0) (r s : R) :
    binomialPow (r + s) F = binomialPow r F * binomialPow s F :=
  binomialSeries_add_subst F hF r s

/-- Example 1.1.11: if `F(0) = 1`, `G(0) = 0` and `G' = F' / F` (written `G' * F = F'`), then
`F = exp G`. -/
@[enumerative_combinatorics "ex_1_1_11"]
theorem exp_subst_eq_of_derivative_mul_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    (F G : PowerSeries A) (hF : constantCoeff F = 1) (hG : constantCoeff G = 0)
    (h : d⁄dX A G * F = d⁄dX A F) : (exp A).subst G = F :=
  eq_of_derivative_eq_mul (d⁄dX A G) _ _ (by rw [constantCoeff_exp_subst G hG, hF])
    (by rw [derivative_exp_subst G hG, mul_comm]) (by rw [h])

end EnumerativeCombinatorics
