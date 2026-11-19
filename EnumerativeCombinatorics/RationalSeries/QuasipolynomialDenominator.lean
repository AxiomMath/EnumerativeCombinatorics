/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.RationalSeries.MinimalRecurrence

/-!
# Root multiplicities of the denominator of a quasipolynomial

Proposition 4.4.1, "Moreover", of Stanley, *Enumerative Combinatorics* Vol. 1: if
`∑ f(n) xⁿ = P(x)/Q(x)` with `P` and `Q` coprime, `deg P < deg Q` and every zero of `Q` an
`N`-th root of unity, and `f(n) = ∑_γ R_γ(n) γⁿ` (the sum over the distinct `N`-th roots of
unity), then the multiplicity of `γ⁻¹` as a root of `Q` is `deg R_γ + 1` if `R_γ ≠ 0` and `0`
otherwise.

The proof factors `Q` over `ℂ` as `Q(0) ∏_α (1 - α⁻¹ x)^{mult_α Q}`, applies Theorem 4.1.1 and
Corollary 4.2.1 to the normalised denominator, and identifies the resulting polynomials with the
`R_γ` by the uniqueness of the representation (4.3).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

/-- Over an algebraically closed field, a polynomial with nonzero constant term, divided by its
constant term, is `∏_α (1 - α⁻¹ x)^{mult_α Q}`, the product over its distinct roots. -/
theorem C_inv_coeff_zero_mul_eq_prod {L : Type*} [Field L] [IsAlgClosed L] [DecidableEq L]
    {Q : L[X]} (hc : Q.coeff 0 ≠ 0) :
    C (Q.coeff 0)⁻¹ * Q =
      ∏ a ∈ Q.roots.toFinset, (1 - C a⁻¹ * X) ^ Q.rootMultiplicity a := by
  classical
  have hQ : Q ≠ 0 := fun h => hc (by simp [h])
  have h0 : ∀ a ∈ Q.roots.toFinset, a ≠ 0 := by
    rintro a ha rfl
    rw [Multiset.mem_toFinset, mem_roots hQ, IsRoot, ← coeff_zero_eq_eval_zero] at ha
    exact hc ha
  have hfac :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := Q))
  rw [Finset.prod_multiset_map_count] at hfac
  simp_rw [count_roots] at hfac
  have hlin : ∀ a ∈ Q.roots.toFinset, (X - C a) ^ Q.rootMultiplicity a =
      C ((-a) ^ Q.rootMultiplicity a) * (1 - C a⁻¹ * X) ^ Q.rootMultiplicity a := by
    intro a ha
    rw [C_pow, ← mul_pow]
    congr 1
    have : -a * a⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ (h0 a ha)]
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, this]
    simp only [C_neg, C_1]
    ring
  rw [prod_congr rfl hlin, prod_mul_distrib, ← map_prod, ← mul_assoc, ← C_mul] at hfac
  set pr := ∏ a ∈ Q.roots.toFinset, (1 - C a⁻¹ * X) ^ Q.rootMultiplicity a
  set d := Q.leadingCoeff * ∏ a ∈ Q.roots.toFinset, (-a) ^ Q.rootMultiplicity a
  have hpr : pr.coeff 0 = 1 := by
    simp [pr, coeff_zero_eq_eval_zero, eval_prod]
  have hd : Q.coeff 0 = d := by
    conv_lhs => rw [← hfac]
    rw [coeff_C_mul, hpr, mul_one]
  rw [hd]
  conv_lhs => rw [← hfac]
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hd ▸ hc), C_1, one_mul]

/-- Uniqueness of the representation (4.9): two families `R`, `R'` with
`∑_γ R_γ(n) γⁿ = ∑_γ R'_γ(n) γⁿ` for all `n`, the sums over the `N`-th roots of unity, agree
at every `N`-th root of unity. -/
private lemma eq_of_forall_sum_nthRootsFinset_eq {N : ℕ} {R R' : ℂ → ℂ[X]}
    (h : ∀ n : ℕ, ∑ γ ∈ nthRootsFinset N (1 : ℂ), (R γ).eval (n : ℂ) * γ ^ n =
      ∑ γ ∈ nthRootsFinset N (1 : ℂ), (R' γ).eval (n : ℂ) * γ ^ n)
    {γ : ℂ} (hγ : γ ∈ nthRootsFinset N (1 : ℂ)) : R γ = R' γ := by
  have h0 : ∀ x : nthRootsFinset N (1 : ℂ), (x : ℂ) ≠ 0 := fun x =>
    ne_zero_of_mem_nthRootsFinset one_ne_zero x.2
  have key := eq_zero_of_eventually_sum_eval_mul_pow_eq_zero (K := ℂ)
    (ι := nthRootsFinset N (1 : ℂ)) (γ := Subtype.val) Subtype.val_injective h0 univ
    (fun x => R x - R' x) 0 (fun n _ => by
      simp only [eval_sub, sub_mul, sum_sub_distrib]
      rw [Finset.sum_coe_sort (nthRootsFinset N (1 : ℂ)) (fun x => (R x).eval (n : ℂ) * x ^ n),
        Finset.sum_coe_sort (nthRootsFinset N (1 : ℂ)) (fun x => (R' x).eval (n : ℂ) * x ^ n),
        h n, sub_self])
  exact sub_eq_zero.1 (key ⟨γ, hγ⟩ (mem_univ _))

/-- A polynomial all of whose roots are `N`-th roots of unity, `0 < N`, has nonzero constant
term. -/
theorem coeff_zero_ne_zero_of_forall_isRoot_pow_eq_one {R : Type*} [Semiring R] [Nontrivial R]
    {N : ℕ} (hN : 0 < N) {Q : R[X]} (hroots : ∀ α : R, Q.IsRoot α → α ^ N = 1) :
    Q.coeff 0 ≠ 0 := fun h0 => by
  simpa [zero_pow hN.ne'] using hroots 0 (by rwa [IsRoot, ← coeff_zero_eq_eval_zero])

/-- Extending a family `Pᵢ` indexed by `γᵢ ∈ S` by zero to a family indexed by `S` preserves
the exponential polynomial sum `∑ Pᵢ(n) γᵢⁿ`. -/
theorem sum_sum_ite_eval_mul_pow {K ι : Type*} [CommSemiring K] [DecidableEq K] [Fintype ι]
    {S : Finset K} {γ : ι → K} (hγ : ∀ i, γ i ∈ S) (P : ι → K[X]) (n : ℕ) :
    ∑ x ∈ S, (∑ i, if γ i = x then P i else 0).eval (n : K) * x ^ n =
      ∑ i, (P i).eval (n : K) * γ i ^ n := by
  simp only [eval_finsetSum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (γ i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · exact fun h => (h (hγ i)).elim

/-- If `∑ f(n) xⁿ = P/Q` with `P`, `Q` coprime, `deg P < deg Q` and `Q / Q(0) = ∏ (1 - γᵢ x)^{mᵢ}`,
then `f(n) = ∑ Pᵢ(n) γᵢⁿ` with `deg Pᵢ = mᵢ - 1`. -/
theorem exists_degree_eq_and_eq_sum_of_isCoprime {f : ℕ → ℂ} {P Q : ℂ[X]} (hPQ : IsCoprime P Q)
    (hdeg : P.degree < Q.degree) (hF : PowerSeries.mk f * (Q : PowerSeries ℂ) = P)
    (hc : Q.coeff 0 ≠ 0) {k : ℕ} (γ : Fin k → ℂ) (m : Fin k → ℕ) (hγ : Function.Injective γ)
    (hγ0 : ∀ i, γ i ≠ 0) (hm : ∀ i, 1 ≤ m i) (hroot : ∀ i, Q.IsRoot (γ i)⁻¹)
    (hQ : C (Q.coeff 0)⁻¹ * Q = ∏ i, (1 - C (γ i) * X) ^ m i) :
    ∃ Pi : Fin k → ℂ[X], (∀ i, (Pi i).degree = ((m i - 1 : ℕ) : WithBot ℕ)) ∧
      ∀ n : ℕ, f n = ∑ i, (Pi i).eval (n : ℂ) * γ i ^ n := by
  have hQ0 : Q ≠ 0 := ne_zero_of_degree_gt hdeg
  set c := Q.coeff 0
  set Q' := C c⁻¹ * Q with hQ'def
  set P' := C c⁻¹ * P with hP'def
  have hQ'0 : Q'.coeff 0 = 1 := by rw [hQ'def, coeff_C_mul, inv_mul_cancel₀ hc]
  have hQ'deg : Q'.natDegree = Q.natDegree := natDegree_C_mul (inv_ne_zero hc)
  have hP'deg : P'.degree < Q'.natDegree := by
    rwa [hP'def, degree_C_mul (inv_ne_zero hc), hQ'deg, ← degree_eq_natDegree hQ0]
  have hF' : PowerSeries.mk f * (Q' : PowerSeries ℂ) = P' := by
    rw [hQ'def, hP'def, Polynomial.coe_mul, Polynomial.coe_mul, ← hF]
    ring
  have hcop' : IsCoprime P' Q' :=
    (isCoprime_mul_unit_left (isUnit_C.2 (inv_ne_zero hc).isUnit) P Q).2 hPQ
  by_cases hd : 1 ≤ Q'.natDegree
  · have h1 : ∃ P : ℂ[X], P.degree < Q'.natDegree ∧
        PowerSeries.mk f * (Q' : PowerSeries ℂ) = P := ⟨P', hP'deg, hF'⟩
    obtain ⟨Pi, hPi, hf⟩ := ((tfae_mk_mul_eq_satisfiesRecurrence_expPolySum Q' hQ'0 hd γ m
      hγ hγ0 hm hQ f).out 0 2).1 h1
    have hf' : ∀ n : ℕ, f n = ∑ i, (Pi i).eval (n : ℂ) * γ i ^ n := fun n => by
      rw [hf n]
      simp [expPolySum]
    exact ⟨Pi, ((tfae_isCoprime_not_exists_shorter_recurrence_degree_eq Q' hQ'0 hd γ m
      hγ hγ0 hm hQ f P' hP'deg hF' Pi hPi hf').out 0 2).1 hcop', hf'⟩
  · have hQd : Q.natDegree = 0 := by omega
    have hQC : Q = C c := eq_C_of_natDegree_eq_zero hQd
    have hP0 : P = 0 := by
      rw [hQC, degree_C hc] at hdeg
      exact degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hdeg)
    refine ⟨fun _ => 0, fun i => absurd (hroot i) ?_, fun n => ?_⟩
    · rwa [hQC, IsRoot, eval_C]
    · have h := congrArg (PowerSeries.coeff n) hF
      rw [hP0, hQC] at h
      simp only [Polynomial.coe_C, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
        Polynomial.coe_zero, map_zero, mul_eq_zero] at h
      simp [h.resolve_right hc]

/-- Proposition 4.4.1, "Moreover". Let `N > 0` and `f : ℕ → ℂ` with `∑ f(n) xⁿ = P(x)/Q(x)`,
where `P` and `Q` are coprime, `deg P < deg Q` and every zero of `Q` is an `N`-th root of unity,
and let `f(n) = ∑_γ R_γ(n) γⁿ` for all `n ≥ 0`, the sum over the distinct `N`-th roots of unity.
Then for every `N`-th root of unity `γ`, the multiplicity of `γ⁻¹` as a root of `Q` is
`deg R_γ + 1` if `R_γ ≠ 0`, and `0` if `R_γ = 0`. -/
@[enumerative_combinatorics "prop_4_4_1b"]
theorem rootMultiplicity_inv_eq_ite_of_isCoprime_of_quasipolynomial {N : ℕ} (hN : 0 < N)
    {f : ℕ → ℂ} {P Q : ℂ[X]} (hPQ : IsCoprime P Q) (hdeg : P.degree < Q.degree)
    (hroots : ∀ α : ℂ, Q.IsRoot α → α ^ N = 1) (hF : PowerSeries.mk f * (Q : PowerSeries ℂ) = P)
    {R : ℂ → ℂ[X]}
    (hR : ∀ n : ℕ, f n = ∑ γ ∈ nthRootsFinset N (1 : ℂ), (R γ).eval (n : ℂ) * γ ^ n)
    {γ : ℂ} (hγ : γ ∈ nthRootsFinset N (1 : ℂ)) :
    Q.rootMultiplicity γ⁻¹ = if R γ = 0 then 0 else (R γ).natDegree + 1 := by
  classical
  have hQ0 : Q ≠ 0 := ne_zero_of_degree_gt hdeg
  have hc := coeff_zero_ne_zero_of_forall_isRoot_pow_eq_one hN hroots
  set A := Q.roots.toFinset with hA
  let e := A.equivFin
  let α : Fin A.card → ℂ := fun i => (e.symm i : ℂ)
  let γ' : Fin A.card → ℂ := fun i => (α i)⁻¹
  let m : Fin A.card → ℕ := fun i => Q.rootMultiplicity (α i)
  have hαroot : ∀ i, Q.IsRoot (α i) := fun i =>
    (mem_roots hQ0).1 (Multiset.mem_toFinset.1 (e.symm i).2)
  have hα0 : ∀ i, α i ≠ 0 := fun i h => hc <| by
    simpa [h, coeff_zero_eq_eval_zero] using hαroot i
  have hγ'inj : Function.Injective γ' := fun i j hij =>
    e.symm.injective (Subtype.ext (inv_injective hij))
  have hm : ∀ i, 1 ≤ m i := fun i => (rootMultiplicity_pos hQ0).2 (hαroot i)
  have hQ' : C (Q.coeff 0)⁻¹ * Q = ∏ i, (1 - C (γ' i) * X) ^ m i := by
    rw [C_inv_coeff_zero_mul_eq_prod hc, ← hA, ← Finset.prod_coe_sort A]
    exact (e.symm.prod_comp (fun a : A => (1 - C (a : ℂ)⁻¹ * X) ^ Q.rootMultiplicity (a : ℂ))).symm
  obtain ⟨Pi, hdegPi, hf⟩ := exists_degree_eq_and_eq_sum_of_isCoprime hPQ hdeg hF hc γ' m hγ'inj
    (fun i => inv_ne_zero (hα0 i)) hm (fun i => by simpa [γ'] using hαroot i) hQ'
  have hγ'μ : ∀ i, γ' i ∈ nthRootsFinset N (1 : ℂ) := fun i => by
    rw [mem_nthRootsFinset hN, inv_pow, hroots _ (hαroot i), inv_one]
  have hRR : ∀ x ∈ nthRootsFinset N (1 : ℂ), R x = ∑ i, if γ' i = x then Pi i else 0 :=
    fun x hx => eq_of_forall_sum_nthRootsFinset_eq
      (R' := fun x => ∑ i, if γ' i = x then Pi i else 0)
      (fun n => (hR n).symm.trans ((hf n).trans (sum_sum_ite_eval_mul_pow hγ'μ Pi n).symm)) hx
  by_cases hj : ∃ j, γ' j = γ
  · obtain ⟨j, rfl⟩ := hj
    have hRj : R (γ' j) = Pi j := by
      rw [hRR _ hγ]
      simp [hγ'inj.eq_iff]
    have hne : Pi j ≠ 0 := fun h => by simpa [h] using hdegPi j
    have hnat : (Pi j).natDegree = m j - 1 := natDegree_eq_of_degree_eq_some (hdegPi j)
    rw [hRj, if_neg hne, hnat, Nat.sub_add_cancel (hm j)]
    simp [γ', m]
  · have hR0 : R γ = 0 := by
      rw [hRR _ hγ]
      exact sum_eq_zero fun i _ => if_neg fun h => hj ⟨i, h⟩
    rw [if_pos hR0]
    exact rootMultiplicity_eq_zero fun hroot =>
      hj ⟨e ⟨γ⁻¹, Multiset.mem_toFinset.2 ((mem_roots hQ0).2 hroot)⟩, by simp [γ', α]⟩

end EnumerativeCombinatorics
