/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.Basic

/-!
# Extending a recurrence sequence to `ℤ`

The two ways of extending to all of `ℤ` a function `f : ℕ → K` whose generating function is
`P(x)/Q(x)` with `deg P < deg Q` (Stanley, *Enumerative Combinatorics* Vol. 1, p. 540):

* running the recurrence (4.2) backwards gives a unique extension satisfying (4.2) on all of `ℤ`;
* the formula (4.3) `f(n) = ∑ Pᵢ(n) γᵢⁿ` makes sense for negative `n`, and the function it
  defines on `ℤ` satisfies (4.2) on all of `ℤ`; by uniqueness the two extensions agree.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {K : Type*} [Field K]

/-- The recurrence sum at `n` with its last term, `q_d g(n)`, split off. -/
theorem sum_recurrenceInt_eq (Q : K[X]) (g : ℤ → K) (n : ℤ) :
    ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * g (n + Q.natDegree - i) =
      ∑ i ∈ range Q.natDegree, Q.coeff i * g (n + Q.natDegree - i) + Q.leadingCoeff * g n := by
  rw [sum_range_succ, leadingCoeff, add_sub_cancel_right]

/-- Two functions on `ℤ` satisfying the recurrence (4.2) of a nonzero polynomial for all
`n ∈ ℤ` and agreeing on `ℕ` are equal. -/
theorem eq_of_satisfiesRecurrenceInt {Q : K[X]} (hQ : Q ≠ 0) {g₁ g₂ : ℤ → K}
    (h₁ : SatisfiesRecurrenceInt Q g₁) (h₂ : SatisfiesRecurrenceInt Q g₂)
    (h : ∀ n : ℕ, g₁ n = g₂ n) : g₁ = g₂ := by
  have key : ∀ k : ℕ, ∀ n : ℤ, -(k : ℤ) ≤ n → g₁ n = g₂ n := by
    intro k
    induction k with
    | zero =>
      intro n hn
      lift n to ℕ using (by simpa using hn)
      exact h n
    | succ k ih =>
      intro n hn
      rcases (show -(k : ℤ) ≤ n ∨ n = -(k : ℤ) - 1 by omega) with hn' | rfl
      · exact ih n hn'
      · have e₁ := h₁ (-(k : ℤ) - 1)
        have e₂ := h₂ (-(k : ℤ) - 1)
        rw [sum_recurrenceInt_eq] at e₁ e₂
        have hs : ∑ i ∈ range Q.natDegree, Q.coeff i * g₁ (-(k : ℤ) - 1 + Q.natDegree - i) =
            ∑ i ∈ range Q.natDegree, Q.coeff i * g₂ (-(k : ℤ) - 1 + Q.natDegree - i) :=
          sum_congr rfl fun i hi => by
            have := mem_range.1 hi
            rw [ih _ (by omega)]
        exact mul_left_cancel₀ (leadingCoeff_ne_zero.2 hQ) (by linear_combination e₁ - e₂ - hs)
  funext n
  exact key n.natAbs n (by omega)

/-- A function `f : ℕ → K` satisfying the recurrence (4.2) of a nonzero polynomial `Q` for all
`n ≥ 0` has a unique extension `g : ℤ → K` satisfying (4.2) for all `n ∈ ℤ`: run the recurrence
backwards, using that the leading coefficient of `Q` is nonzero (p. 540). -/
@[enumerative_combinatorics "lem_4_2_p540_int_extension"]
theorem existsUnique_int_extension_of_satisfiesRecurrence {Q : K[X]} (hQ : Q ≠ 0)
    {f : ℕ → K} (hf : SatisfiesRecurrence Q f) :
    ∃! g : ℤ → K, (∀ n : ℕ, g n = f n) ∧ SatisfiesRecurrenceInt Q g := by
  classical
  set d := Q.natDegree
  have hc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQ
  -- `b j = g (d - 1 - j)` runs the recurrence backwards, as a forward recurrence of order `d`.
  let E : LinearRecurrence K := ⟨d, fun i => -Q.coeff i / Q.leadingCoeff⟩
  let b : ℕ → K := E.mkSol fun j => f (d - 1 - j)
  let g : ℤ → K := fun n => if n < 0 then b ((d : ℤ) - 1 - n).toNat else f n.toNat
  have hb : ∀ t : ℤ, t ≤ (d : ℤ) - 1 → g t = b ((d : ℤ) - 1 - t).toNat := by
    intro t ht
    by_cases ht0 : t < 0
    · simp only [g, if_pos ht0]
    · simp only [g, if_neg ht0]
      lift t to ℕ using (by omega)
      have hj : d - 1 - t < d := by omega
      have : ((d : ℤ) - 1 - t).toNat = ((⟨d - 1 - t, hj⟩ : Fin E.order) : ℕ) := by
        simp only
        omega
      rw [this]
      change _ = E.mkSol (fun j => f (d - 1 - j)) _
      rw [LinearRecurrence.mkSol_eq_init]
      simp only [Int.toNat_natCast]
      congr 1
      omega
  have hg : SatisfiesRecurrenceInt Q g := by
    intro n
    by_cases hn : n < 0
    · set J := (-1 - n).toNat with hJ
      have hsum : ∑ i ∈ range (d + 1), Q.coeff i * g (n + d - i) =
          ∑ i ∈ range (d + 1), Q.coeff i * b (J + i) :=
        sum_congr rfl fun i hi => by
          have := mem_range.1 hi
          rw [hb _ (by omega)]
          congr 2
          omega
      rw [hsum, sum_range_succ]
      have hsol := E.is_sol_mkSol (fun j => f (d - 1 - j)) J
      change b (J + d) = ∑ i : Fin d, -Q.coeff i / Q.leadingCoeff * b (J + i) at hsol
      rw [hsol, Fin.sum_univ_eq_sum_range (fun i => -Q.coeff i / Q.leadingCoeff * b (J + i)) d,
        Finset.mul_sum, ← sum_add_distrib]
      refine sum_eq_zero fun i _ => ?_
      change Q.coeff i * b (J + i) + Q.leadingCoeff * (-Q.coeff i / Q.leadingCoeff * b (J + i)) = 0
      field_simp
      ring
    · lift n to ℕ using (by omega)
      have hsum : ∑ i ∈ range (d + 1), Q.coeff i * g (n + d - i) =
          ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) :=
        sum_congr rfl fun i hi => by
          have := mem_range.1 hi
          simp only [g, if_neg (show ¬ ((n : ℤ) + d - i < 0) by omega)]
          congr 2
          omega
      rw [hsum]
      exact hf n
  exact ⟨g, ⟨fun n => by simp [g], hg⟩, fun g' hg' =>
    eq_of_satisfiesRecurrenceInt hQ hg'.2 hg fun n => by simp [g, hg'.1 n]⟩

/-- The shift operator `(E u)(n) = u(n + 1)` on functions `ℤ → K`. -/
noncomputable def intShift : Module.End K (ℤ → K) :=
  LinearMap.funLeft K K (fun n : ℤ => n + 1)

/-- The shift operator sends `u` to `n ↦ u (n + 1)`. -/
theorem intShift_apply (u : ℤ → K) (n : ℤ) : intShift u n = u (n + 1) := rfl

/-- The `j`-th power of the shift operator sends `u` to `n ↦ u (n + j)`. -/
theorem intShift_pow_apply (j : ℕ) (u : ℤ → K) (n : ℤ) :
    ((intShift (K := K)) ^ j) u n = u (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, intShift_apply, ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial `A` at the shift: `(A(E) u)(n) = ∑ⱼ aⱼ u(n + j)`. -/
theorem aeval_intShift_apply (A : K[X]) (u : ℤ → K) (n : ℤ) :
    aeval (intShift (K := K)) A u n =
      ∑ j ∈ range (A.natDegree + 1), A.coeff j * u (n + j) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, intShift_pow_apply, smul_eq_mul]

/-- `(E - γ)^m` kills `n ↦ P(n) γⁿ` when `deg P < m` and `γ ≠ 0`. -/
theorem aeval_intShift_X_sub_C_pow_eq_zero {γ : K} (hγ : γ ≠ 0) (m : ℕ) (P : K[X])
    (hP : P.degree < m) :
    aeval (intShift (K := K)) ((X - C γ) ^ m) (fun n : ℤ => P.eval (n : K) * γ ^ n) = 0 := by
  induction m generalizing P with
  | zero =>
    obtain rfl : P = 0 := by
      rw [← degree_eq_bot]
      simpa using hP
    simp only [eval_zero, zero_mul]
    exact map_zero _
  | succ m ih =>
    set P' : K[X] := C γ * (P.comp (X + C 1) - P) with hP'
    have hshift : aeval (intShift (K := K)) (X - C γ) (fun n : ℤ => P.eval (n : K) * γ ^ n) =
        fun n : ℤ => P'.eval (n : K) * γ ^ n := by
      funext n
      simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply, intShift_apply,
        Module.algebraMap_end_apply, Pi.smul_apply,
        smul_eq_mul, hP', eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X,
        zpow_add_one₀ hγ]
      push_cast
      ring
    have hdeg : P'.degree < m := by
      by_cases h0 : P = 0
      · simp [hP', h0]
      have hlc : (P.comp (X + C 1)).leadingCoeff = P.leadingCoeff := by
        rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; norm_num), leadingCoeff_X_add_C,
          one_pow, mul_one]
      have hc0 : P.comp (X + C 1) ≠ 0 := by
        intro h
        rw [h, leadingCoeff_zero, eq_comm, leadingCoeff_eq_zero] at hlc
        exact h0 hlc
      have hdeg_eq : (P.comp (X + C 1)).degree = P.degree := by
        rw [degree_eq_natDegree hc0, degree_eq_natDegree h0, natDegree_comp,
          natDegree_X_add_C, mul_one]
      calc P'.degree ≤ (P.comp (X + C 1) - P).degree := by
            rw [hP']
            exact (degree_mul_le _ _).trans (by rw [degree_C hγ, zero_add])
        _ < (P.comp (X + C 1)).degree := degree_sub_lt_left hdeg_eq hc0 hlc
        _ = P.natDegree := by rw [hdeg_eq, degree_eq_natDegree h0]
        _ ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h0).2 hP)
    rw [pow_succ, map_mul, Module.End.mul_apply, hshift]
    exact ih P' hdeg

/-- `reverse` is multiplicative on finite products over a field. -/
theorem reverse_prod_of_field {ι : Type*} (s : Finset ι) (A : ι → K[X]) :
    (∏ i ∈ s, A i).reverse = ∏ i ∈ s, (A i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reverse_C (1 : K)
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, reverse_mul_of_domain, ih]

/-- Over a field, `reverse` commutes with powers: `(A ^ m).reverse = A.reverse ^ m`. -/
theorem reverse_pow_of_field (A : K[X]) (m : ℕ) : (A ^ m).reverse = A.reverse ^ m := by
  induction m with
  | zero => simpa using reverse_C (1 : K)
  | succ m ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

/-- The reverse of `X - C γ` is `1 - C γ * X`. -/
theorem reverse_X_sub_C_eq (γ : K) : (X - C γ).reverse = 1 - C γ * X := by
  ext j
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases j with _ | _ | j
  · simp [revAt_le]
  · simp [revAt_le, coeff_one]
  · rw [revAt_eq_self_of_lt (by omega)]
    simp [coeff_X, coeff_one]

/-- If `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}` with every `γᵢ ≠ 0` and `deg Pᵢ < mᵢ`, then the function
`n ↦ ∑ᵢ Pᵢ(n) γᵢⁿ` on `ℤ` of (4.3) satisfies the recurrence (4.2) of `Q` for all `n ∈ ℤ`.
Hence it is the extension of its restriction to `ℕ` given by running (4.2) backwards: the two
extensions to `ℤ` agree (p. 540). -/
@[enumerative_combinatorics "lem_4_2_p540_int_extension_agree"]
theorem satisfiesRecurrenceInt_expPolySum {k : ℕ} {γ : Fin k → K} (hγ0 : ∀ i, γ i ≠ 0)
    {m : Fin k → ℕ} {Q : K[X]} (hQ : Q = ∏ i, (1 - C (γ i) * X) ^ m i)
    {P : Fin k → K[X]} (hP : ∀ i, (P i).degree < m i) :
    SatisfiesRecurrenceInt Q (expPolySum P γ) := by
  classical
  set T : K[X] := ∏ i, (X - C (γ i)) ^ m i with hT
  have hrev : Q = T.reverse := by
    rw [hQ, hT, reverse_prod_of_field]
    simp only [reverse_pow_of_field, reverse_X_sub_C_eq]
  have hT0 : T.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, hT, eval_prod]
    refine prod_ne_zero_iff.2 fun i _ => ?_
    simp [hγ0 i]
  have htr : T.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr hT0)
  have hdeg : Q.natDegree = T.natDegree := by rw [hrev, reverse_natDegree, htr, Nat.sub_zero]
  have hcoeff : ∀ i ≤ T.natDegree, Q.coeff i = T.coeff (T.natDegree - i) := by
    intro i hi
    rw [hrev, coeff_reverse, revAt_le hi]
  have hkill : aeval (intShift (K := K)) T (expPolySum P γ) = 0 := by
    have hF : expPolySum P γ = ∑ i, fun n : ℤ => (P i).eval (n : K) * γ i ^ n := by
      funext n
      simp [expPolySum, Finset.sum_apply]
    rw [hF, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hT, ← prod_erase_mul _ _ hi, map_mul, Module.End.mul_apply,
      aeval_intShift_X_sub_C_pow_eq_zero (hγ0 i) _ _ (hP i), map_zero]
  intro n
  have h := congrFun hkill n
  rw [aeval_intShift_apply, Pi.zero_apply] at h
  rw [← h, hdeg, ← sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < T.natDegree + 1 := mem_range.1 hj
  rw [hcoeff _ (by omega)]
  congr 2
  · omega
  · push_cast [show T.natDegree + 1 - 1 - j ≤ T.natDegree by omega]
    rw [Nat.cast_sub (by omega)]
    ring

end EnumerativeCombinatorics
