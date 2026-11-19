/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic

/-!
# Symmetric polynomials vanishing on `x_1 ⋯ x_n = 1`

Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 445:
a symmetric polynomial `h ∈ Λ_n` vanishing at every `t ∈ ℂⁿ` with `t_1 ⋯ t_n = 1` is a multiple
`(e_n - 1) q` with `q ∈ Λ_n`, so its class in `Ξ_n = Λ_n / (e_n - 1)` is zero.

For `n ≥ 1` the polynomial `x_1 ⋯ x_n - 1` has degree one in `x_1`, with coefficients
`x_2 ⋯ x_n` and `-1`, so it is irreducible, hence prime in the factorial ring `ℂ[x_1, …, x_n]`.
By the Nullstellensatz, the ideal it generates is then the ideal of all polynomials vanishing on
its zero locus. The cofactor `q` is symmetric because `e_n - 1` is symmetric and nonzero.

## Main results

* `EnumerativeCombinatorics.prod_X_sub_one_dvd`: a polynomial vanishing on
  `x_1 ⋯ x_n = 1` is divisible by `x_1 ⋯ x_n - 1`.
* `EnumerativeCombinatorics.mk_eq_zero_of_eval_eq_zero_of_prod_eq_one`: the statement
  for symmetric polynomials and `Ξ_n`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open MvPolynomial

variable {n : ℕ}

/-- `e_n(x_1, …, x_n) = x_1 ⋯ x_n`. -/
theorem esymm_self_eq_prod (n : ℕ) :
    esymm (Fin n) ℂ n = ∏ i, (X i : MvPolynomial (Fin n) ℂ) := by
  have : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  simp [esymm, this]

/-- For `n ≥ 1`, the polynomial `x_1 ⋯ x_n - 1` is prime in `ℂ[x_1, …, x_n]`. -/
theorem prime_prod_X_sub_one (n : ℕ) :
    Prime (∏ i, (X i : MvPolynomial (Fin (n + 1)) ℂ) - 1) := by
  refine UniqueFactorizationMonoid.irreducible_iff_prime.1 ?_
  rw [← MulEquiv.irreducible_iff (finSuccEquiv ℂ n)]
  have h : finSuccEquiv ℂ n (∏ i, (X i : MvPolynomial (Fin (n + 1)) ℂ) - 1) =
      Polynomial.C (∏ i, X i) * Polynomial.X + Polynomial.C (-1) := by
    simp [Fin.prod_univ_succ, finSuccEquiv_X_zero, finSuccEquiv_X_succ, map_prod, mul_comm,
      sub_eq_add_neg]
  rw [h]
  refine Polynomial.irreducible_C_mul_X_add_C ?_ (isRelPrime_one_right.neg_right)
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ X_ne_zero i

/-- A polynomial vanishing at every `t ∈ ℂⁿ` with `t_1 ⋯ t_n = 1` is divisible by
`x_1 ⋯ x_n - 1`. -/
theorem prod_X_sub_one_dvd (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ t : Fin n → ℂ, ∏ i, t i = 1 → eval t p = 0) :
    (∏ i, (X i : MvPolynomial (Fin n) ℂ) - 1) ∣ p := by
  cases n with
  | zero =>
    have : p = 0 := MvPolynomial.funext fun t ↦ by simpa using hp t (by simp)
    simp [this]
  | succ n =>
    have hprime := prime_prod_X_sub_one n
    have : (Ideal.span {∏ i, (X i : MvPolynomial (Fin (n + 1)) ℂ) - 1}).IsPrime :=
      (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
    rw [← Ideal.mem_span_singleton, ← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ)
      (Ideal.span {∏ i, (X i : MvPolynomial (Fin (n + 1)) ℂ) - 1})]
    intro t ht
    refine hp t ?_
    have := ht _ (Ideal.mem_span_singleton_self _)
    simpa [sub_eq_zero] using this

/-- A symmetric polynomial `h ∈ Λ_n` vanishing at every `t ∈ ℂⁿ` with `t_1 ⋯ t_n = 1` is zero in
`Ξ_n = Λ_n / (e_n - 1)` (used on p. 445 for Theorem A2.5 and the `Ξ_n`-characters): its class is
`0`, that is, `h = (e_n - 1) q` for some `q ∈ Λ_n` (both forms are stated). -/
@[enumerative_combinatorics "lem_7A2_p445_vanish_hypersurface"]
theorem mk_eq_zero_of_eval_eq_zero_of_prod_eq_one
    (h : MvPolynomial.symmetricSubalgebra (Fin n) ℂ)
    (hvan : ∀ t : Fin n → ℂ, ∏ i, t i = 1 →
      MvPolynomial.eval t (h : MvPolynomial (Fin n) ℂ) = 0) :
    (Ideal.Quotient.mk (Ideal.span {esymmSubOne n}) h : XiRing n) = 0 ∧
      ∃ q : MvPolynomial.symmetricSubalgebra (Fin n) ℂ, h = esymmSubOne n * q := by
  have hf : (esymmSubOne n : MvPolynomial (Fin n) ℂ) = ∏ i, X i - 1 := by
    simp [esymmSubOne, esymm_self_eq_prod]
  obtain ⟨q, hq⟩ := prod_X_sub_one_dvd (h : MvPolynomial (Fin n) ℂ) hvan
  rw [← hf] at hq
  have hex : ∃ q : MvPolynomial.symmetricSubalgebra (Fin n) ℂ, h = esymmSubOne n * q := by
    by_cases h0 : (esymmSubOne n : MvPolynomial (Fin n) ℂ) = 0
    · refine ⟨0, Subtype.ext ?_⟩
      simp [hq, h0]
    · have hsym : q ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℂ := by
        rw [MvPolynomial.mem_symmetricSubalgebra]
        intro σ
        have hh := (MvPolynomial.mem_symmetricSubalgebra _).1 h.2 σ
        have hs := (MvPolynomial.mem_symmetricSubalgebra _).1 (esymmSubOne n).2 σ
        rw [hq, map_mul, hs] at hh
        exact mul_left_cancel₀ h0 hh
      exact ⟨⟨q, hsym⟩, Subtype.ext hq⟩
  refine ⟨?_, hex⟩
  obtain ⟨q, hq⟩ := hex
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨q, hq⟩

end

end EnumerativeCombinatorics
