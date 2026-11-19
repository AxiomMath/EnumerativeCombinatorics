/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.Basic
public import EnumerativeCombinatorics.RationalSeries.ExpPolySum

/-!
# The exceptional set of a rational power series

Proposition 4.2.2 of Stanley, *Enumerative Combinatorics* Vol. 1, and the coefficient
recurrence (4.8) (pp. 539-540). For `∑ f(n) xⁿ = P(x)/Q(x)` (written with the denominator
cleared), the exceptional correction `f₁ = exceptionalCorrection P Q` is the unique finitely
supported function such that `∑ (f + f₁)(n) xⁿ = R(x)/Q(x)` with `deg R < deg Q`; its support is
the exceptional set `E_f`, which is nonempty exactly when `deg P ≥ deg Q`, and then
`m(f) = max E_f` is `deg P - deg Q`, the largest `n` at which the recurrence (4.2) fails, and the
largest `n` at which the formula (4.3) fails.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {K : Type*} [Field K]

/-- The values of the exceptional correction are the negated coefficients of `P / Q`. -/
theorem exceptionalCorrection_apply (P Q : K[X]) (n : ℕ) :
    exceptionalCorrection P Q n = -(P / Q).coeff n := rfl

/-- The generating function of the exceptional correction is `-(P / Q)`. -/
theorem mk_exceptionalCorrection (P Q : K[X]) :
    PowerSeries.mk ⇑(exceptionalCorrection P Q) = -((P / Q : K[X]) : PowerSeries K) := by
  ext n
  simp [exceptionalCorrection_apply, Polynomial.coeff_coe]

/-- The polynomial whose coefficients are a finitely supported `f₁ : ℕ →₀ K` has `mk f₁` as its
power series. -/
theorem coe_ofFinsupp_eq_mk (f₁ : ℕ →₀ K) :
    ((Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff f₁) : K[X]) : PowerSeries K) =
      PowerSeries.mk ⇑f₁ := by
  ext n
  simp [Polynomial.coeff_coe, Polynomial.coeff_ofFinsupp]

/-- `PowerSeries.mk` is additive. -/
theorem mk_add_eq (f g : ℕ → K) :
    PowerSeries.mk (f + g) = PowerSeries.mk f + PowerSeries.mk g :=
  PowerSeries.ext fun _ => by simp

/-- The support of the exceptional correction is nonempty if and only if `P / Q ≠ 0`. -/
theorem exceptionalCorrection_support_nonempty_iff_div_ne_zero (P Q : K[X]) :
    (exceptionalCorrection P Q).support.Nonempty ↔ P / Q ≠ 0 := by
  rw [Finsupp.support_nonempty_iff, Ne, Ne, Finsupp.ext_iff, Polynomial.ext_iff]
  simp [exceptionalCorrection_apply]

/-- If `∑ (f + f₁)(n) xⁿ = R(x)/Q(x)` with `deg R < deg Q`, where `∑ f(n) xⁿ = P(x)/Q(x)`, then
`f₁` is the exceptional correction of `P/Q`. -/
theorem eq_exceptionalCorrection_of_degree_lt {P Q R : K[X]} {f : ℕ → K} {f₁ : ℕ →₀ K}
    (hQ : Q ≠ 0) (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K))
    (hR : R.degree < Q.degree)
    (hRF : PowerSeries.mk (f + ⇑f₁) * (Q : PowerSeries K) = (R : PowerSeries K)) :
    f₁ = exceptionalCorrection P Q := by
  set g : K[X] := Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff f₁)
  have hg : g * Q = R - P := by
    rw [← Polynomial.coe_inj, Polynomial.coe_mul, Polynomial.coe_sub, ← hF, ← hRF,
      coe_ofFinsupp_eq_mk, mk_add_eq]
    ring
  have hdiff : Q * (-g - P / Q) = P % Q - R := by
    linear_combination (-1 : K[X]) * hg - EuclideanDomain.div_add_mod P Q
  have hzero : -g - P / Q = 0 := by
    by_contra hne
    have h1 := Polynomial.degree_le_mul_left Q hne
    rw [hdiff] at h1
    have h2 := lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt (Polynomial.degree_mod_lt P hQ) hR)
    exact lt_irrefl _ (h1.trans_lt h2)
  ext n
  have := congrArg (fun p => p.coeff n) hzero
  simp only [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_zero] at this
  rw [exceptionalCorrection_apply]
  have hgn : g.coeff n = f₁ n := by simp [g, Polynomial.coeff_ofFinsupp]
  rw [← hgn]
  linear_combination -this

/-- **Proposition 4.2.2** (main claim). Let `∑ f(n) xⁿ = P(x)/Q(x)` with `Q(0) ≠ 0`. A finitely
supported `f₁ : ℕ →₀ K` (the pair of the finite set `E_f` and the nonzero values of `f₁` on it)
has `∑ (f + f₁)(n) xⁿ = R(x)/Q(x)` for some polynomial `R` with `deg R < deg Q` if and only if
`f₁` is the exceptional correction of `P/Q`; so such an `f₁` exists and is unique. -/
@[enumerative_combinatorics "prop_4_2_2"]
theorem exists_degree_lt_mk_add_mul_iff_eq_exceptionalCorrection {P Q : K[X]} {f : ℕ → K}
    (hQ : Q.coeff 0 ≠ 0) (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K))
    (f₁ : ℕ →₀ K) :
    (∃ R : K[X], R.degree < Q.degree ∧
        PowerSeries.mk (f + ⇑f₁) * (Q : PowerSeries K) = (R : PowerSeries K)) ↔
      f₁ = exceptionalCorrection P Q := by
  have hQ0 : Q ≠ 0 := fun h => hQ (by simp [h])
  refine ⟨fun ⟨R, hR, hRF⟩ => eq_exceptionalCorrection_of_degree_lt hQ0 hF hR hRF, ?_⟩
  rintro rfl
  refine ⟨P % Q, Polynomial.degree_mod_lt P hQ0, ?_⟩
  rw [mk_add_eq, add_mul, hF, mk_exceptionalCorrection]
  have hP : (P : PowerSeries K) = (Q : PowerSeries K) * ((P / Q : K[X]) : PowerSeries K) +
      ((P % Q : K[X]) : PowerSeries K) := by
    rw [← Polynomial.coe_mul, ← Polynomial.coe_add, EuclideanDomain.div_add_mod]
  rw [hP]
  ring

/-- The exceptional set `E_f` of `P/Q` (the support of the exceptional correction) is nonempty if
and only if `deg P ≥ deg Q` (Proposition 4.2.2, "i.e."). -/
@[enumerative_combinatorics "lem_4_2_p539_exceptional_nonempty_iff"]
theorem exceptionalCorrection_support_nonempty_iff {P Q : K[X]} (hQ : Q ≠ 0) :
    (exceptionalCorrection P Q).support.Nonempty ↔ Q.degree ≤ P.degree := by
  rw [exceptionalCorrection_support_nonempty_iff_div_ne_zero, Ne,
    Polynomial.div_eq_zero_iff hQ, not_lt]

/-- The exceptional set is the support of the quotient `P / Q`. -/
theorem support_exceptionalCorrection (P Q : K[X]) :
    (exceptionalCorrection P Q).support = (P / Q).support := by
  ext n
  simp [exceptionalCorrection_apply]

/-- The degree of the quotient `P / Q`, when it is nonzero. -/
theorem natDegree_div_eq_sub {P Q : K[X]} (hQ : Q ≠ 0) (hL : P / Q ≠ 0) :
    (P / Q).natDegree = P.natDegree - Q.natDegree := by
  have hdm := EuclideanDomain.div_add_mod P Q
  have hlt : (P % Q).degree < (Q * (P / Q)).degree :=
    lt_of_lt_of_le (Polynomial.degree_mod_lt P hQ) (Polynomial.degree_le_mul_left Q hL)
  have h1 : P.natDegree = Q.natDegree + (P / Q).natDegree := by
    conv_lhs => rw [← hdm]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_mul hQ hL]
  omega

/-- **Proposition 4.2.2(i)**. If the exceptional set `E_f` of `P/Q` is nonempty, then
`m(f) = max E_f = deg P - deg Q`. -/
@[enumerative_combinatorics "prop_4_2_2a"]
theorem max'_support_exceptionalCorrection {P Q : K[X]} (hQ : Q ≠ 0)
    (hE : (exceptionalCorrection P Q).support.Nonempty) :
    (exceptionalCorrection P Q).support.max' hE = P.natDegree - Q.natDegree := by
  have hL : P / Q ≠ 0 := (exceptionalCorrection_support_nonempty_iff_div_ne_zero P Q).1 hE
  rw [← natDegree_div_eq_sub hQ hL, Polynomial.natDegree_eq_support_max' hL]
  simp only [support_exceptionalCorrection]

/-- The left-hand side of the recurrence (4.2) at `n` is the coefficient of `x^{n + deg Q}` of
`P`, when `∑ f(n) xⁿ = P(x)/Q(x)`. -/
theorem sum_coeff_mul_eq_coeff_of_mk_mul_eq {P Q : K[X]} {f : ℕ → K}
    (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K)) (n : ℕ) :
    ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) =
      P.coeff (n + Q.natDegree) := by
  rw [← Polynomial.coeff_coe, ← hF, coeff_mk_mul_coe]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- **Proposition 4.2.2(ii)**. Let `∑ f(n) xⁿ = P(x)/Q(x)` with `Q(0) ≠ 0` and `d = deg Q`. If
the exceptional set `E_f` is nonempty, then `m(f) = max E_f` is the largest `n ∈ ℕ` at which the
recurrence (4.2), `Q₀ f(n + d) + Q₁ f(n + d - 1) + ⋯ + Q_d f(n) = 0`, fails. -/
@[enumerative_combinatorics "prop_4_2_2b"]
theorem isGreatest_not_recurrence_max'_support_exceptionalCorrection {P Q : K[X]} {f : ℕ → K}
    (hQ : Q.coeff 0 ≠ 0) (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K))
    (hE : (exceptionalCorrection P Q).support.Nonempty) :
    IsGreatest
      {n : ℕ | ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) ≠ 0}
      ((exceptionalCorrection P Q).support.max' hE) := by
  have hQ0 : Q ≠ 0 := fun h => hQ (by simp [h])
  have hdeg := (exceptionalCorrection_support_nonempty_iff hQ0).1 hE
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp [Polynomial.degree_eq_bot.not.2 hQ0] at hdeg
  have hnd : Q.natDegree ≤ P.natDegree := Polynomial.natDegree_le_natDegree hdeg
  simp only [sum_coeff_mul_eq_coeff_of_mk_mul_eq hF, max'_support_exceptionalCorrection hQ0]
  refine ⟨?_, fun n hn => ?_⟩
  · change P.coeff (P.natDegree - Q.natDegree + Q.natDegree) ≠ 0
    rw [Nat.sub_add_cancel hnd]
    exact Polynomial.leadingCoeff_ne_zero.2 hP0
  · have := Polynomial.le_natDegree_of_ne_zero hn
    omega

/-- **Proposition 4.2.2(iii)**. Let `K` have characteristic `0`, let
`Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}` with the `γᵢ` distinct and nonzero and `mᵢ ≥ 1`, and let
`∑ f(n) xⁿ = P(x)/Q(x)` with nonempty exceptional set `E_f`. Then there is a family of
polynomials `P₁, …, P_k` which is the only one for which (4.3), `f(n) = ∑ᵢ Pᵢ(n) γᵢⁿ`, holds for
all `n` sufficiently large, and `m(f) = max E_f` is the largest `n ∈ ℕ` at which (4.3) fails for
this family. -/
@[enumerative_combinatorics "prop_4_2_2c"]
theorem existsUnique_expPolySum_isGreatest_ne_max'_support_exceptionalCorrection [CharZero K]
    {P Q : K[X]} {k : ℕ} (γ : Fin k → K) (m : Fin k → ℕ) (hγ : Function.Injective γ)
    (hγ0 : ∀ i, γ i ≠ 0) (hm : ∀ i, 1 ≤ m i) (hQ : Q = ∏ i, (1 - C (γ i) * X) ^ m i)
    {f : ℕ → K} (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K))
    (hE : (exceptionalCorrection P Q).support.Nonempty) :
    ∃ Pi : Fin k → K[X],
      (∀ Pi' : Fin k → K[X],
          (∃ N : ℕ, ∀ n ≥ N, f n = expPolySum Pi' γ n) ↔ Pi' = Pi) ∧
        IsGreatest {n : ℕ | f n ≠ expPolySum Pi γ n}
          ((exceptionalCorrection P Q).support.max' hE) := by
  have hQ1 : Q.coeff 0 = 1 := by
    rw [hQ, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp
  have hQ0 : Q ≠ 0 := fun h => by simp [h] at hQ1
  set f₁ := exceptionalCorrection P Q with hf₁
  set M := f₁.support.max' hE with hM
  obtain ⟨R, hR, hRF⟩ :=
    (exists_degree_lt_mk_add_mul_iff_eq_exceptionalCorrection (by simp [hQ1])
      hF f₁).2 rfl
  obtain ⟨Ps, hPs⟩ : ∃ Ps : Fin k → K[X], ∀ n : ℕ, (f + ⇑f₁) n = expPolySum Ps γ n := by
    by_cases hd : 1 ≤ Q.natDegree
    · have h0 : ∃ P : K[X], P.degree < Q.natDegree ∧
          PowerSeries.mk (f + ⇑f₁) * (Q : PowerSeries K) = P :=
        ⟨R, by rwa [← Polynomial.degree_eq_natDegree hQ0], hRF⟩
      obtain ⟨Ps, -, hPs⟩ := ((tfae_mk_mul_eq_satisfiesRecurrence_expPolySum Q hQ1 hd γ m hγ hγ0
        hm hQ (f + ⇑f₁)).out 0 2).1 h0
      exact ⟨Ps, hPs⟩
    · have hQd : Q.degree = 0 := by
        rw [Polynomial.degree_eq_natDegree hQ0]
        exact_mod_cast (show Q.natDegree = 0 by omega)
      have hR0 : R = 0 := by
        rw [hQd] at hR
        exact Polynomial.degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hR)
      rw [hR0, Polynomial.coe_zero, mul_eq_zero,
        or_iff_left (by rwa [Polynomial.coe_eq_zero_iff])] at hRF
      refine ⟨0, fun n => ?_⟩
      have := congrArg (PowerSeries.coeff n) hRF
      simp only [PowerSeries.coeff_mk, map_zero] at this
      simp [this, expPolySum]
  have hout : ∀ n, M < n → f₁ n = 0 := fun n hn => by
    by_contra h
    exact absurd (f₁.support.le_max' n (Finsupp.mem_support_iff.2 h)) (not_le.2 hn)
  have hfe : ∀ n : ℕ, M < n → f n = expPolySum Ps γ n := fun n hn => by
    rw [← hPs n, _root_.Pi.add_apply, hout n hn, add_zero]
  refine ⟨Ps, fun Pi' => ⟨fun ⟨N, hN⟩ => ?_, ?_⟩, ⟨?_, fun n hn => ?_⟩⟩
  · refine eq_of_eventually_expPolySum_eq hγ hγ0 ⟨max N (M + 1), fun n hn => ?_⟩
    rw [← hN n (le_of_max_le_left hn), hfe n (by omega)]
  · rintro rfl
    exact ⟨M + 1, fun n hn => hfe n (by omega)⟩
  · have hM0 : f₁ M ≠ 0 := Finsupp.mem_support_iff.1 (f₁.support.max'_mem hE)
    intro h
    have := hPs M
    rw [_root_.Pi.add_apply, ← h] at this
    exact hM0 (by simpa using this)
  · by_contra h
    exact hn (hfe n (not_le.1 h))

/-- **(4.8)**. Let `Q = 1 + α₁ x + ⋯ + α_d x^d`, let `P = β₀ + β₁ x + ⋯ + β_e x^e` be any
polynomial, and let `∑ f(n) xⁿ = P(x)/Q(x)`. Then for every `n ∈ ℕ`,
`f(n) = -α₁ f(n - 1) - ⋯ - α_d f(n - d) + βₙ`, where the terms with `n - i < 0` are omitted. -/
@[enumerative_combinatorics "lem_4_2_p540_coeff_recurrence"]
theorem apply_eq_neg_sum_add_coeff_of_mk_mul_eq {P Q : K[X]} {f : ℕ → K} (hQ : Q.coeff 0 = 1)
    (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K)) (n : ℕ) :
    f n = -∑ i ∈ Icc 1 (min n Q.natDegree), Q.coeff i * f (n - i) + P.coeff n := by
  have h := coeff_mk_mul_coe Q f n
  rw [hF, Polynomial.coeff_coe] at h
  have hsub : insert 0 (Icc 1 (min n Q.natDegree)) ⊆ range (n + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub fun i hi hni => ?_,
    Finset.sum_insert (by simp), hQ, one_mul, Nat.sub_zero] at h
  · rw [h]
    ring
  · simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range, not_or, not_and,
      not_le] at hi hni
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

end EnumerativeCombinatorics
