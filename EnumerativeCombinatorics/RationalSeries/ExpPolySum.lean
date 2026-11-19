/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.Basic
public import EnumerativeCombinatorics.RationalSeries.RecurrenceIntExtension

/-!
# Rational power series in one variable: Theorem 4.1.1

Section 4.1 of Stanley, *Enumerative Combinatorics* Vol. 1: the uniqueness of the polynomials
`Pᵢ` in a representation `f(n) = ∑ᵢ Pᵢ(n) γᵢⁿ` (4.3), also when it is only required for all
sufficiently large `n`, and Theorem 4.1.1: for `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}` with `Q(0) = 1`, a
function `f : ℕ → K` has generating function `P(x)/Q(x)` with `deg P < deg Q` if and only if it
satisfies the linear recurrence (4.2) of `Q`, if and only if it is of the form (4.3) with
`deg Pᵢ < mᵢ`.

The book works over `ℂ`; here `K` is any field of characteristic zero and the factorisation of
`Q` is given as data.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The forward difference `p(x + 1) - p(x)` of a polynomial of degree at most `d` has degree
less than `d`. -/
theorem degree_comp_X_add_one_sub_lt {p : K[X]} {d : ℕ} (hp : p.degree < (d + 1 : ℕ)) :
    (p.comp (X + 1) - p).degree < d := by
  by_cases hq : p.comp (X + 1) - p = 0
  · rw [hq, degree_zero]; exact WithBot.bot_lt_coe _
  have hp0 : p ≠ 0 := by rintro rfl; simp at hq
  have h1 : (X + 1 : K[X]).natDegree = 1 := by compute_degree!
  have hc0 : p.comp (X + 1) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_comp, h1, natDegree_zero, mul_one] at this
    rw [eq_C_of_natDegree_eq_zero this] at h
    rw [C_comp, C_eq_zero] at h
    exact hp0 (by rw [eq_C_of_natDegree_eq_zero this, h, C_0])
  have hdeg : (p.comp (X + 1)).degree = p.degree := by
    rw [degree_eq_natDegree hc0, degree_eq_natDegree hp0, natDegree_comp, h1, mul_one]
  have hlt := degree_sub_lt_left hdeg hc0 (by
    rw [leadingCoeff_comp (by rw [h1]; exact one_ne_zero)]
    have : (X + 1 : K[X]).leadingCoeff = 1 := by
      simpa using leadingCoeff_X_add_C (1 : K)
    rw [this, one_pow, mul_one])
  rw [hdeg] at hlt
  have h2 := natDegree_lt_natDegree hq hlt
  have h3 : p.natDegree < d + 1 := (natDegree_lt_iff_degree_lt hp0).2 hp
  exact (natDegree_lt_iff_degree_lt hq).1 (by omega)

omit [CharZero K] in
/-- If `a ≠ b` and `a p(x + 1) = b p(x)`, then `p = 0`. -/
theorem eq_zero_of_C_mul_comp_sub_C_mul_eq_zero {p : K[X]} {a b : K} (hab : a ≠ b)
    (h : C a * p.comp (X + 1) - C b * p = 0) : p = 0 := by
  by_contra hp0
  have h1 : (X + 1 : K[X]).natDegree = 1 := by compute_degree!
  have hl := congrArg leadingCoeff (sub_eq_zero.1 h)
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
    leadingCoeff_comp (by rw [h1]; exact one_ne_zero)] at hl
  have : (X + 1 : K[X]).leadingCoeff = 1 := by
    simpa using leadingCoeff_X_add_C (1 : K)
  rw [this, one_pow, mul_one] at hl
  exact hab (mul_right_cancel₀ (leadingCoeff_ne_zero.2 hp0) hl)

/-- In characteristic zero, a polynomial with `p(x + 1) = p(x)` is constant. -/
theorem eq_C_of_comp_X_add_one_eq {p : K[X]} (h : p.comp (X + 1) = p) :
    p = C (p.eval 0) := by
  have hn : ∀ n : ℕ, p.eval (n : K) = p.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := congrArg (eval (n : K)) h
      rw [eval_comp] at this
      simp only [eval_add, eval_X, eval_one] at this
      push_cast
      rw [this, ih]
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
  rintro _ ⟨n, rfl⟩
  simp [hn n]

omit [CharZero K] in
/-- Applying the operator `g(n) ↦ g(n + 1) - c g(n)` to `n ↦ ∑ᵢ Rᵢ(n) γᵢⁿ` gives
`n ↦ ∑ᵢ (γᵢ Rᵢ(n + 1) - c Rᵢ(n)) γᵢⁿ`. -/
theorem sum_eval_C_mul_comp_sub_mul_pow {ι : Type*} (s : Finset ι) (R : ι → K[X])
    (γ : ι → K) (c : K) (n : ℕ) :
    ∑ i ∈ s, (C (γ i) * (R i).comp (X + 1) - C c * R i).eval (n : K) * γ i ^ n =
      ∑ i ∈ s, (R i).eval ((n + 1 : ℕ) : K) * γ i ^ (n + 1) -
        c * ∑ i ∈ s, (R i).eval (n : K) * γ i ^ n := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one]
  push_cast
  ring

/-- If `γᵢ` (`i ∈ s`) are distinct and nonzero and `∑_{i ∈ s} Rᵢ(n) γᵢⁿ = 0` for all `n ≥ N`,
then every `Rᵢ` vanishes. -/
theorem eq_zero_of_eventually_sum_eval_mul_pow_eq_zero {ι : Type*} {γ : ι → K}
    (hγ : Function.Injective γ) (hγ0 : ∀ i, γ i ≠ 0) (s : Finset ι) :
    ∀ (R : ι → K[X]) (N : ℕ), (∀ n ≥ N, ∑ i ∈ s, (R i).eval (n : K) * γ i ^ n = 0) →
      ∀ i ∈ s, R i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    suffices H : ∀ d : ℕ, ∀ (R : ι → K[X]) (N : ℕ), (R j).degree < d →
        (∀ n ≥ N, ∑ i ∈ insert j s, (R i).eval (n : K) * γ i ^ n = 0) →
          ∀ i ∈ insert j s, R i = 0 from
      fun R N hR =>
        H _ R N (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self _))) hR
    intro d
    induction d with
    | zero =>
      intro R N hd hR
      have hRj : R j = 0 := degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hd)
      have hs : ∀ i ∈ s, R i = 0 := ih R N fun n hn => by
        simpa [sum_insert hj, hRj] using hR n hn
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact hRj
      · exact hs i hi
    | succ d ihd =>
      intro R N hd hR
      set R' : ι → K[X] := fun i => C (γ i) * (R i).comp (X + 1) - C (γ j) * R i with hR'
      have hR'0 : ∀ i ∈ insert j s, R' i = 0 := by
        refine ihd R' N ?_ fun n hn => ?_
        · have : R' j = C (γ j) * ((R j).comp (X + 1) - R j) := by
            simp only [hR', mul_sub]
          rw [this, degree_C_mul (hγ0 j)]
          exact degree_comp_X_add_one_sub_lt hd
        · rw [sum_eval_C_mul_comp_sub_mul_pow, hR n hn, hR (n + 1) (by omega), mul_zero,
            sub_zero]
      have hs : ∀ i ∈ s, R i = 0 := fun i hi =>
        eq_zero_of_C_mul_comp_sub_C_mul_eq_zero
          (fun h => hj (by rwa [← hγ h])) (hR'0 i (mem_insert_of_mem hi))
      have hcomp : (R j).comp (X + 1) = R j := by
        have h := hR'0 j (mem_insert_self j s)
        simp only [hR', ← mul_sub] at h
        exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by simpa using hγ0 j))
      have hc := eq_C_of_comp_X_add_one_eq hcomp
      have hN := hR N le_rfl
      rw [sum_insert hj, sum_eq_zero fun i hi => by rw [hs i hi, eval_zero, zero_mul],
        add_zero, hc, eval_C] at hN
      have h0 : (R j).eval 0 = 0 := (mul_eq_zero.1 hN).resolve_right (pow_ne_zero _ (hγ0 j))
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · rw [hc, h0, C_0]
      · exact hs i hi

/-- Uniqueness of the polynomials in (4.3) (p. 536): if `γ₁, …, γ_k` are distinct and nonzero
and `∑ᵢ Pᵢ(n) γᵢⁿ = ∑ᵢ P'ᵢ(n) γᵢⁿ` for all sufficiently large `n ∈ ℕ`, then `Pᵢ = P'ᵢ` for every
`i`. -/
@[enumerative_combinatorics "lem_4_1_p536_exp_poly_unique"]
theorem eq_of_eventually_expPolySum_eq {k : ℕ} {γ : Fin k → K} (hγ : Function.Injective γ)
    (hγ0 : ∀ i, γ i ≠ 0) {P P' : Fin k → K[X]}
    (h : ∃ N : ℕ, ∀ n ≥ N, expPolySum P γ n = expPolySum P' γ n) : P = P' := by
  obtain ⟨N, hN⟩ := h
  have key := eq_zero_of_eventually_sum_eval_mul_pow_eq_zero hγ hγ0 univ
    (fun i => P i - P' i) N fun n hn => by
      have := hN n hn
      simp only [expPolySum, Int.cast_natCast, zpow_natCast] at this
      simp only [eval_sub, sub_mul, sum_sub_distrib, this, sub_self]
  funext i
  exact sub_eq_zero.1 (key i (mem_univ i))

/-- Theorem 4.1.1: let `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}` with `γ₁, …, γ_k` distinct and nonzero,
`mᵢ ≥ 1`, `Q(0) = 1` and `d = deg Q ≥ 1`. For `f : ℕ → K` the following are equivalent:
(i) `∑ f(n) xⁿ = P(x)/Q(x)` for a polynomial `P` with `deg P < d`;
(ii) `f` satisfies the linear recurrence (4.2) of `Q`;
(iii) `f(n) = ∑ᵢ Pᵢ(n) γᵢⁿ` for all `n ≥ 0`, for polynomials `Pᵢ` with `deg Pᵢ < mᵢ`. -/
@[enumerative_combinatorics "thm_4_1_1"]
theorem tfae_mk_mul_eq_satisfiesRecurrence_expPolySum (Q : K[X]) (hQ0 : Q.coeff 0 = 1)
    (hd : 1 ≤ Q.natDegree) {k : ℕ} (γ : Fin k → K) (m : Fin k → ℕ)
    (hγ : Function.Injective γ) (hγ0 : ∀ i, γ i ≠ 0) (hm : ∀ i, 1 ≤ m i)
    (hQ : Q = ∏ i, (1 - C (γ i) * X) ^ m i) (f : ℕ → K) :
    List.TFAE
      [∃ P : K[X], P.degree < Q.natDegree ∧ PowerSeries.mk f * (Q : PowerSeries K) = P,
        SatisfiesRecurrence Q f,
        ∃ P : Fin k → K[X], (∀ i, (P i).degree < m i) ∧ ∀ n : ℕ, f n = expPolySum P γ n] := by
  -- `d ≥ 1` and `mᵢ ≥ 1` are not needed: the proof works for any exponents `mᵢ`.
  have _ : 1 ≤ Q.natDegree ∧ ∀ i, 1 ≤ m i := ⟨hd, hm⟩
  have hlin : ∀ i, (1 - C (γ i) * X : K[X]).natDegree = 1 := fun i => by
    have := hγ0 i
    compute_degree!
  have hQd : Q.natDegree = ∑ i, m i := by
    rw [hQ, natDegree_prod _ _ fun i _ =>
      pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [hlin i]; exact one_pos))]
    simp [natDegree_pow, hlin]
  -- (iii) ⇒ (ii), for every admissible family `P`.
  have h32 : ∀ P : Fin k → K[X], (∀ i, (P i).degree < m i) →
      SatisfiesRecurrence Q (fun n : ℕ => expPolySum P γ n) := by
    intro P hP n
    rw [← satisfiesRecurrenceInt_expPolySum hγ0 hQ hP (n : ℤ)]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n + Q.natDegree := by have := mem_range.1 hi; omega
    simp only [Nat.cast_sub hi', Nat.cast_add]
  tfae_have 1 ↔ 2 := exists_degree_lt_mk_mul_eq_iff_satisfiesRecurrence Q f
  tfae_have 3 → 2 := by
    rintro ⟨P, hP, hf⟩
    rw [funext hf]
    exact h32 P hP
  tfae_have 2 → 3 := by
    intro hf
    -- the linear map `(Pᵢ)_{deg Pᵢ < mᵢ} ↦ (n ↦ ∑ᵢ Pᵢ(n) γᵢⁿ)`
    let Φ : (Π i, degreeLT K (m i)) →ₗ[K] (ℕ → K) :=
      { toFun := fun P n => expPolySum (fun i => (P i : K[X])) γ n
        map_add' := fun P P' => by
          funext n
          simp [expPolySum, add_mul, sum_add_distrib]
        map_smul' := fun c P => by
          funext n
          simp [expPolySum, mul_sum, mul_assoc] }
    have hmem : ∀ P, Φ P ∈ (recurrenceOf Q).solSpace := fun P =>
      (isSolution_recurrenceOf_iff hQ0 _).2 (h32 _ fun i => mem_degreeLT.1 (P i).2)
    let Φ' := Φ.codRestrict (recurrenceOf Q).solSpace hmem
    have hinj : Function.Injective Φ' := by
      intro P P' hPP'
      have h := congrArg (fun v : (recurrenceOf Q).solSpace => (v : ℕ → K)) hPP'
      have hP := eq_of_eventually_expPolySum_eq hγ hγ0
        ⟨0, fun n _ => congrFun h n⟩
      funext i
      exact Subtype.ext (congrFun hP i)
    have : ∀ i, Module.Finite K (degreeLT K (m i)) := fun i =>
      Module.Finite.equiv (degreeLTEquiv K (m i)).symm
    have : Module.Finite K (recurrenceOf Q).solSpace :=
      Module.Finite.equiv (recurrenceOf Q).toInit.symm
    have hrank : Module.finrank K (Π i, degreeLT K (m i)) =
        Module.finrank K (recurrenceOf Q).solSpace := by
      rw [Module.finrank_pi_fintype, (recurrenceOf Q).toInit.finrank_eq,
        Module.finrank_fin_fun]
      simp only [(degreeLTEquiv K _).finrank_eq, Module.finrank_fin_fun]
      exact hQd.symm
    obtain ⟨P, hP⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj
      ⟨f, (isSolution_recurrenceOf_iff hQ0 f).2 hf⟩
    refine ⟨fun i => P i, fun i => mem_degreeLT.1 (P i).2, fun n => ?_⟩
    exact (congrArg (fun v : (recurrenceOf Q).solSpace => (v : ℕ → K) n) hP).symm
  tfae_finish

end EnumerativeCombinatorics
