/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.ExpPolySum

/-!
# The recurrence of least degree

Corollary 4.2.1 of Stanley, *Enumerative Combinatorics* Vol. 1: for `f : ℕ → K` with
`∑ f(n) xⁿ = P(x)/Q(x)`, `deg P < deg Q`, `Q = ∏ (1 - γᵢ x)^{mᵢ}` and
`f(n) = ∑ Pᵢ(n) γᵢⁿ`, the polynomials `P` and `Q` are coprime if and only if `f` satisfies no
linear recurrence with constant coefficients of degree less than `deg Q`, if and only if every
`Pᵢ` has degree exactly `mᵢ - 1`.

The recurrence of degree `c` ranges over `0 ≤ c < deg Q` (for `c = 0` it says `f = 0`); with the
printed range `1 ≤ c < deg Q` the statement fails for `f = 0`, `Q = 1 + x`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

section Helpers

variable {K : Type*} [Field K]

/-- For `deg Q ≤ c`, `(∑ f(n) xⁿ) Q` is a polynomial of degree `< c` if and only if
`∑_{i ≤ c} [xⁱ]Q · f(n + c - i) = 0` for all `n`. -/
private lemma exists_degree_lt_mk_mul_eq_iff {Q : K[X]} {c : ℕ} (hQ : Q.natDegree ≤ c)
    (f : ℕ → K) :
    (∃ R : K[X], R.degree < c ∧ PowerSeries.mk f * (Q : PowerSeries K) = R) ↔
      ∀ n, ∑ i ∈ range (c + 1), Q.coeff i * f (n + c - i) = 0 := by
  constructor
  · rintro ⟨R, hR, hFR⟩ n
    rw [← coeff_mk_mul_coe_of_natDegree_le hQ f (Nat.le_add_left c n), hFR, Polynomial.coeff_coe]
    exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hR (by exact_mod_cast Nat.le_add_left c n))
  · intro h
    refine ⟨PowerSeries.trunc c (PowerSeries.mk f * (Q : PowerSeries K)),
      PowerSeries.degree_trunc_lt _ _, ?_⟩
    ext N
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hN
    · rfl
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + c := ⟨N - c, by omega⟩
      rw [coeff_mk_mul_coe_of_natDegree_le hQ f (by omega)]
      exact h n

/-- Splitting off the term `i = 0` of a sum over `0 ≤ i ≤ c`. -/
private lemma sum_range_succ_eq_add_sum_Icc {M : Type*} [AddCommMonoid M] (g : ℕ → M) (c : ℕ) :
    ∑ i ∈ range (c + 1), g i = g 0 + ∑ i ∈ Icc 1 c, g i := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rfl

/-- For `γ ≠ 0`, the polynomial `1 - γ x` has degree `1`. -/
lemma natDegree_one_sub_C_mul_X {γ : K} (hγ : γ ≠ 0) :
    (1 - C γ * X).natDegree = 1 := by
  rw [sub_eq_neg_add, natDegree_add_eq_left_of_natDegree_lt] <;> simp [hγ]

/-- For `γ ≠ 0`, the polynomial `1 - γ x` is nonzero. -/
lemma one_sub_C_mul_X_ne_zero {γ : K} (hγ : γ ≠ 0) : (1 - C γ * X) ≠ 0 :=
  fun h => by simpa [h] using natDegree_one_sub_C_mul_X hγ

private lemma prod_one_sub_ne_zero {k : ℕ} {γ : Fin k → K} (hγ0 : ∀ i, γ i ≠ 0) (m : Fin k → ℕ) :
    ∏ i, (1 - C (γ i) * X) ^ m i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (one_sub_C_mul_X_ne_zero (hγ0 i))

private lemma coeff_zero_prod_one_sub {k : ℕ} (γ : Fin k → K) (m : Fin k → ℕ) :
    (∏ i, (1 - C (γ i) * X) ^ m i).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero, eval_prod]

/-- Splitting one factor `1 - γⱼ x` off `∏ᵢ (1 - γᵢ x)^{mᵢ}` when `mⱼ ≥ 1`. -/
private lemma prod_one_sub_eq_mul_prod_update {k : ℕ} (γ : Fin k → K) (m : Fin k → ℕ) (j : Fin k)
    (hj : 1 ≤ m j) :
    ∏ i, (1 - C (γ i) * X) ^ m i = (1 - C (γ j) * X) *
      ∏ i, (1 - C (γ i) * X) ^ Function.update m j (m j - 1) i := by
  rw [Fintype.prod_eq_mul_prod_compl j,
    Fintype.prod_eq_mul_prod_compl j (fun i => (1 - C (γ i) * X) ^ Function.update m j (m j - 1) i)]
  simp only [Function.update_self]
  rw [Finset.prod_congr rfl (fun i hi =>
    (by rw [Function.update_of_ne (by simpa using hi)] :
      (1 - C (γ i) * X) ^ Function.update m j (m j - 1) i = (1 - C (γ i) * X) ^ m i)),
    ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj]

/-- A product over `Fin k` whose factors outside `p` are trivial is a product over any
`Fin k'` equivalent to `{i // p i}`. -/
@[to_additive /-- A sum over `Fin k` whose terms outside `p` vanish is a sum over any
`Fin k'` equivalent to `{i // p i}`. -/]
private lemma prod_eq_prod_of_equiv_subtype {M : Type*} [CommMonoid M] {k k' : ℕ}
    (p : Fin k → Prop) (e : {i // p i} ≃ Fin k') (g : Fin k → M)
    (hg : ∀ i, ¬ p i → g i = 1) :
    ∏ i, g i = ∏ t, g (e.symm t) := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype p g,
    Fintype.prod_eq_one (fun i : {i // ¬ p i} => g i) (fun i => hg i.1 i.2), mul_one]
  exact (Equiv.prod_comp e.symm (fun s => g s)).symm

/-- If `P` is not coprime to `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}`, then some `1 - γⱼ x` divides `P`. -/
private lemma exists_dvd_of_not_isCoprime {k : ℕ} {γ : Fin k → K} (hγ0 : ∀ i, γ i ≠ 0)
    (m : Fin k → ℕ) {P : K[X]} (hnc : ¬ IsCoprime P (∏ i, (1 - C (γ i) * X) ^ m i)) :
    ∃ j, (1 - C (γ j) * X) ∣ P := by
  by_contra h
  push Not at h
  apply hnc
  refine IsCoprime.prod_right fun i _ => IsCoprime.pow_right ?_
  have hirr : Irreducible (1 - C (γ i) * X) := irreducible_of_degree_eq_one (by
    rw [degree_eq_natDegree (one_sub_C_mul_X_ne_zero (hγ0 i)),
      natDegree_one_sub_C_mul_X (hγ0 i)]
    rfl)
  exact ((hirr.coprime_iff_not_dvd).mpr (h i)).symm

end Helpers

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma exists_mk_mul_eq_iff_exists_expPoly_of_forall_eq_zero {k : ℕ} (γ : Fin k → K)
    {m : Fin k → ℕ} (hm0 : ∀ i, m i = 0) (f : ℕ → K) :
    (∃ R : K[X], R.degree < (∏ i, (1 - C (γ i) * X) ^ m i).natDegree ∧
        PowerSeries.mk f * ((∏ i, (1 - C (γ i) * X) ^ m i : K[X]) : PowerSeries K) = R) ↔
      ∃ P : Fin k → K[X], (∀ i, (P i).degree < m i) ∧
        ∀ n : ℕ, f n = ∑ i, (P i).eval (n : K) * γ i ^ n := by
  have hQ1 : ∏ i, (1 - C (γ i) * X) ^ m i = 1 := by simp [hm0]
  rw [hQ1]
  simp only [natDegree_one, Nat.cast_zero, Polynomial.coe_one, mul_one]
  constructor
  · rintro ⟨R, hR, hFR⟩
    have hR0 : R = 0 := by simpa using hR
    exact ⟨0, fun i => by simp [hm0], fun n => by
      simpa [hR0] using congrArg (PowerSeries.coeff n) hFR⟩
  · rintro ⟨P, hP, hf⟩
    have hP0 : ∀ i, P i = 0 := fun i => by simpa [hm0] using hP i
    refine ⟨0, by simp, ?_⟩
    ext n
    simp [hf, hP0]

/-- Theorem 4.1.1 (i) ⇔ (iii), with multiplicities `mᵢ ≥ 0` and `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}`
possibly constant. -/
private lemma exists_mk_mul_eq_iff_exists_expPoly {k : ℕ} (γ : Fin k → K) (m : Fin k → ℕ)
    (hγ : Function.Injective γ) (hγ0 : ∀ i, γ i ≠ 0) (f : ℕ → K) :
    (∃ R : K[X], R.degree < (∏ i, (1 - C (γ i) * X) ^ m i).natDegree ∧
        PowerSeries.mk f * ((∏ i, (1 - C (γ i) * X) ^ m i : K[X]) : PowerSeries K) = R) ↔
      ∃ P : Fin k → K[X], (∀ i, (P i).degree < m i) ∧
        ∀ n : ℕ, f n = ∑ i, (P i).eval (n : K) * γ i ^ n := by
  obtain ⟨k', ⟨e⟩⟩ : ∃ k', Nonempty ({i // 1 ≤ m i} ≃ Fin k') :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  let γ' : Fin k' → K := fun t => γ (e.symm t)
  let m' : Fin k' → ℕ := fun t => m (e.symm t)
  have hQ : ∏ i, (1 - C (γ i) * X) ^ m i = ∏ t, (1 - C (γ' t) * X) ^ m' t :=
    prod_eq_prod_of_equiv_subtype (fun i => 1 ≤ m i) e (fun i => (1 - C (γ i) * X) ^ m i)
      (fun i hi => by rw [show m i = 0 by omega, pow_zero])
  by_cases hk : k' = 0
  · subst hk
    exact exists_mk_mul_eq_iff_exists_expPoly_of_forall_eq_zero γ
      (fun i => by_contra fun h => (e ⟨i, by omega⟩).elim0) f
  · have hk1 : 0 < k' := Nat.pos_of_ne_zero hk
    have hd' : 1 ≤ (∏ t, (1 - C (γ' t) * X) ^ m' t).natDegree := by
      rw [natDegree_prod _ _ (fun t _ => pow_ne_zero _ (one_sub_C_mul_X_ne_zero (hγ0 _)))]
      simp only [natDegree_pow, natDegree_one_sub_C_mul_X (hγ0 _), mul_one]
      exact le_trans (e.symm ⟨0, hk1⟩).2
        (Finset.single_le_sum (f := m') (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    have h := (tfae_mk_mul_eq_satisfiesRecurrence_expPolySum _ (coeff_zero_prod_one_sub _ _) hd'
      γ' m' (hγ.comp (Subtype.val_injective.comp e.symm.injective)) (fun t => hγ0 _)
      (fun t => (e.symm t).2) rfl f).out 0 2
    rw [hQ, h]
    constructor
    · rintro ⟨P', hP', hf⟩
      refine ⟨fun i => if h : 1 ≤ m i then P' (e ⟨i, h⟩) else 0, fun i => ?_, fun n => ?_⟩
      · dsimp only
        split_ifs with h
        · simpa [m'] using hP' (e ⟨i, h⟩)
        · simp
      · rw [hf n, sum_eq_sum_of_equiv_subtype (fun i => 1 ≤ m i) e _
          (fun i hi => by simp [hi])]
        simp only [expPolySum, γ', Int.cast_natCast, zpow_natCast, Subtype.coe_eta,
          Equiv.apply_symm_apply]
        exact Finset.sum_congr rfl fun x _ => by rw [dif_pos (e.symm x).2]
    · rintro ⟨P, hP, hf⟩
      refine ⟨fun t => P (e.symm t), fun t => hP _, fun n => ?_⟩
      rw [hf n, sum_eq_sum_of_equiv_subtype (fun i => 1 ≤ m i) e _ (fun i hi => ?_)]
      · simp [expPolySum, γ']
      · have hPi : P i = 0 := by simpa [show m i = 0 by omega] using hP i
        simp [hPi]

omit [CharZero K] in
/-- If `P` and `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}` are not coprime and `(∑ f(n) xⁿ) Q = P` with
`deg P < deg Q`, then for some `j` the same holds with `mⱼ` replaced by `mⱼ - 1`. -/
private lemma exists_mk_mul_update_of_not_isCoprime {k : ℕ} {γ : Fin k → K}
    (hγ0 : ∀ i, γ i ≠ 0) {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i) {f : ℕ → K} {P : K[X]}
    (hP : P.degree < (∏ i, (1 - C (γ i) * X) ^ m i).natDegree)
    (hF : PowerSeries.mk f * ((∏ i, (1 - C (γ i) * X) ^ m i : K[X]) : PowerSeries K) = P)
    (hnc : ¬ IsCoprime P (∏ i, (1 - C (γ i) * X) ^ m i)) :
    ∃ j, ∃ R : K[X],
      R.degree < (∏ i, (1 - C (γ i) * X) ^ Function.update m j (m j - 1) i).natDegree ∧
      PowerSeries.mk f *
        ((∏ i, (1 - C (γ i) * X) ^ Function.update m j (m j - 1) i : K[X]) : PowerSeries K) =
        R := by
  obtain ⟨j, R, rfl⟩ := exists_dvd_of_not_isCoprime hγ0 m hnc
  have hL := one_sub_C_mul_X_ne_zero (hγ0 j)
  have hQj := prod_one_sub_ne_zero hγ0 (Function.update m j (m j - 1))
  rw [prod_one_sub_eq_mul_prod_update γ m j (hm j)] at hP hF
  refine ⟨j, R, ?_, ?_⟩
  · by_cases hR : R = 0
    · rw [hR, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [natDegree_mul hL hQj, natDegree_one_sub_C_mul_X (hγ0 j), degree_mul,
        degree_eq_natDegree hL, degree_eq_natDegree hR, natDegree_one_sub_C_mul_X (hγ0 j)] at hP
      rw [degree_eq_natDegree hR]
      norm_cast at hP ⊢
      omega
  · have hL' : ((1 - C (γ j) * X : K[X]) : PowerSeries K) ≠ 0 :=
      fun h => hL (Polynomial.coe_eq_zero_iff.mp h)
    rw [Polynomial.coe_mul, Polynomial.coe_mul] at hF
    apply mul_left_cancel₀ hL'
    rw [← hF]
    ring

omit [CharZero K] in
/-- If `(∑ f(n) xⁿ) Q = P` with `P` coprime to `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}`, then `f` satisfies no
linear recurrence with constant coefficients of degree less than `deg Q`. -/
private lemma not_exists_shorter_recurrence_of_isCoprime {k : ℕ} {γ : Fin k → K}
    {m : Fin k → ℕ} {f : ℕ → K} {P : K[X]}
    (hF : PowerSeries.mk f * ((∏ i, (1 - C (γ i) * X) ^ m i : K[X]) : PowerSeries K) = P)
    (hcop : IsCoprime P (∏ i, (1 - C (γ i) * X) ^ m i)) :
    ¬ ∃ c < (∏ i, (1 - C (γ i) * X) ^ m i).natDegree, ∃ β : ℕ → K,
        ∀ n : ℕ, f (n + c) + ∑ i ∈ Icc 1 c, β i * f (n + c - i) = 0 := by
  rintro ⟨c, hc, β, hβ⟩
  let Qβ : K[X] := ∑ i ∈ range (c + 1), C (if i = 0 then 1 else β i) * X ^ i
  have hcoeff : ∀ i, Qβ.coeff i = if i < c + 1 then (if i = 0 then 1 else β i) else 0 := by
    intro i
    simp only [Qβ, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [mem_range]
  have hdeg : Qβ.natDegree ≤ c := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [hcoeff, if_neg (by omega)]
  have hne : Qβ ≠ 0 := fun h => by simpa [h] using hcoeff 0
  obtain ⟨R, -, hR⟩ := (exists_degree_lt_mk_mul_eq_iff hdeg f).mpr (fun n => by
    rw [sum_range_succ_eq_add_sum_Icc, hcoeff 0, Finset.sum_congr rfl (fun i hi => by
      rw [hcoeff i, if_pos (by simp at hi; omega), if_neg (by simp at hi; omega)])]
    simpa using hβ n)
  have hPQ : P * Qβ = R * ∏ i, (1 - C (γ i) * X) ^ m i := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hF, ← hR]
    ring
  have hdvd : (∏ i, (1 - C (γ i) * X) ^ m i) ∣ Qβ :=
    hcop.symm.dvd_of_dvd_mul_left ⟨R, by rw [hPQ, mul_comm]⟩
  have := natDegree_le_of_dvd hdvd hne
  omega

/-- If `(∑ f(n) xⁿ) Q = P` with `P` coprime to `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}` and
`f(n) = ∑ᵢ Pᵢ(n) γᵢⁿ` with `deg Pᵢ < mᵢ`, then `deg Pᵢ = mᵢ - 1` for every `i`. -/
private lemma degree_eq_of_isCoprime {k : ℕ} {γ : Fin k → K} {m : Fin k → ℕ}
    (hγ : Function.Injective γ) (hγ0 : ∀ i, γ i ≠ 0) (hm : ∀ i, 1 ≤ m i) {f : ℕ → K} {P : K[X]}
    (hF : PowerSeries.mk f * ((∏ i, (1 - C (γ i) * X) ^ m i : K[X]) : PowerSeries K) = P)
    {Pi : Fin k → K[X]} (hPi : ∀ i, (Pi i).degree < m i)
    (hf : ∀ n : ℕ, f n = ∑ i, (Pi i).eval (n : K) * γ i ^ n)
    (hcop : IsCoprime P (∏ i, (1 - C (γ i) * X) ^ m i)) :
    ∀ i, (Pi i).degree = ((m i - 1 : ℕ) : WithBot ℕ) := by
  intro j
  by_contra hj
  have hlt : (Pi j).degree < ((m j - 1 : ℕ) : WithBot ℕ) := by
    have h := hPi j
    by_cases h0 : Pi j = 0
    · rw [h0, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree h0] at h hj ⊢
      norm_cast at h hj ⊢
      omega
  obtain ⟨R, -, hR⟩ := (exists_mk_mul_eq_iff_exists_expPoly γ
    (Function.update m j (m j - 1)) hγ hγ0 f).mpr ⟨Pi, fun i => by
      rcases eq_or_ne i j with rfl | h
      · simpa using hlt
      · simpa [h] using hPi i, hf⟩
  have hPR : P = (1 - C (γ j) * X) * R := by
    apply Polynomial.coe_injective
    rw [← hF, prod_one_sub_eq_mul_prod_update γ m j (hm j), Polynomial.coe_mul,
      Polynomial.coe_mul, ← hR]
    ring
  have hu := hcop.isUnit_of_dvd' ⟨R, hPR⟩ ⟨_, prod_one_sub_eq_mul_prod_update γ m j (hm j)⟩
  simpa [natDegree_one_sub_C_mul_X (hγ0 j)] using natDegree_eq_zero_of_isUnit hu

/-- Corollary 4.2.1. Let `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}` with the `γᵢ` distinct and nonzero, `mᵢ ≥ 1`,
`Q(0) = 1` and `d = deg Q ≥ 1`, and let `f : ℕ → K` satisfy `(∑ f(n) xⁿ) Q(x) = P(x)` with
`deg P < d` and `f(n) = ∑ᵢ Pᵢ(n) γᵢⁿ` with `deg Pᵢ < mᵢ` for all `n`. The following are
equivalent: (i) `P` and `Q` are coprime; (ii) there are no `0 ≤ c < d` and `β₁, …, β_c` with
`f(n + c) + β₁ f(n + c - 1) + ⋯ + β_c f(n) = 0` for all `n ≥ 0`; (iii) `deg Pᵢ = mᵢ - 1` for
every `i`. -/
@[enumerative_combinatorics "cor_4_2_1"]
theorem tfae_isCoprime_not_exists_shorter_recurrence_degree_eq (Q : K[X]) (hQ0 : Q.coeff 0 = 1)
    (hd : 1 ≤ Q.natDegree) {k : ℕ} (γ : Fin k → K) (m : Fin k → ℕ) (hγ : Function.Injective γ)
    (hγ0 : ∀ i, γ i ≠ 0) (hm : ∀ i, 1 ≤ m i) (hQ : Q = ∏ i, (1 - C (γ i) * X) ^ m i)
    (f : ℕ → K) (P : K[X]) (hP : P.degree < Q.natDegree)
    (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K)) (Pi : Fin k → K[X])
    (hPi : ∀ i, (Pi i).degree < m i) (hf : ∀ n : ℕ, f n = ∑ i, (Pi i).eval (n : K) * γ i ^ n) :
    List.TFAE [IsCoprime P Q,
      ¬ ∃ c < Q.natDegree, ∃ β : ℕ → K,
        ∀ n : ℕ, f (n + c) + ∑ i ∈ Icc 1 c, β i * f (n + c - i) = 0,
      ∀ i, (Pi i).degree = ((m i - 1 : ℕ) : WithBot ℕ)] := by
  subst hQ
  tfae_have 1 → 2 := not_exists_shorter_recurrence_of_isCoprime hF
  tfae_have 2 → 1 := by
    intro h2
    by_contra hnc
    obtain ⟨j, R, hR, hFR⟩ := exists_mk_mul_update_of_not_isCoprime hγ0 hm hP hF hnc
    apply h2
    refine ⟨(∏ i, (1 - C (γ i) * X) ^ Function.update m j (m j - 1) i).natDegree, ?_,
      fun i => (∏ i, (1 - C (γ i) * X) ^ Function.update m j (m j - 1) i).coeff i, fun n => ?_⟩
    · rw [prod_one_sub_eq_mul_prod_update γ m j (hm j),
        natDegree_mul (one_sub_C_mul_X_ne_zero (hγ0 j)) (prod_one_sub_ne_zero hγ0 _),
        natDegree_one_sub_C_mul_X (hγ0 j)]
      omega
    · have := (exists_degree_lt_mk_mul_eq_iff le_rfl f).mp ⟨R, hR, hFR⟩ n
      rw [sum_range_succ_eq_add_sum_Icc, coeff_zero_prod_one_sub] at this
      simpa using this
  tfae_have 1 → 3 := degree_eq_of_isCoprime hγ hγ0 hm hF hPi hf
  tfae_have 3 → 1 := by
    intro h3
    by_contra hnc
    obtain ⟨j, R, hR, hFR⟩ := exists_mk_mul_update_of_not_isCoprime hγ0 hm hP hF hnc
    obtain ⟨P', hP', hf'⟩ :=
      (exists_mk_mul_eq_iff_exists_expPoly γ _ hγ hγ0 f).mp ⟨R, hR, hFR⟩
    have heq : Pi = P' := eq_of_eventually_expPolySum_eq hγ hγ0 ⟨0, fun n _ => by
      simp only [expPolySum, Int.cast_natCast, zpow_natCast]
      rw [← hf n, ← hf' n]⟩
    have := hP' j
    rw [← heq, h3 j, Function.update_self] at this
    exact lt_irrefl _ this
  tfae_finish

/-- The hypotheses of Corollary 4.2.1 can all hold at once: `Q = 1 - x` (`k = 1`, `γ₁ = 1`,
`m₁ = 1`), `f = 1`, `P = 1` and `P₁ = 1`. -/
@[enumerative_combinatorics "lem_4_2_p539_minimal_recurrence_witness"]
theorem exists_hypotheses_tfae_isCoprime_not_exists_shorter_recurrence :
    ∃ (Q : K[X]) (γ : Fin 1 → K) (m : Fin 1 → ℕ) (f : ℕ → K) (P : K[X]) (Pi : Fin 1 → K[X]),
      Q.coeff 0 = 1 ∧ 1 ≤ Q.natDegree ∧ Function.Injective γ ∧ (∀ i, γ i ≠ 0) ∧
      (∀ i, 1 ≤ m i) ∧ Q = ∏ i, (1 - C (γ i) * X) ^ m i ∧ P.degree < Q.natDegree ∧
      PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K) ∧
      (∀ i, (Pi i).degree < m i) ∧ ∀ n : ℕ, f n = ∑ i, (Pi i).eval (n : K) * γ i ^ n := by
  have hdeg : (1 - X : K[X]).natDegree = 1 := by
    rw [sub_eq_neg_add, natDegree_add_eq_left_of_natDegree_lt] <;> simp
  refine ⟨1 - X, fun _ => 1, fun _ => 1, fun _ => 1, 1, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp
  · exact hdeg.ge
  · exact fun a b _ => Subsingleton.elim a b
  · simp
  · simp
  · simp
  · simp [hdeg]
  · push_cast
    exact PowerSeries.mk_one_mul_one_sub_eq_one K
  · simp
  · simp

end EnumerativeCombinatorics
