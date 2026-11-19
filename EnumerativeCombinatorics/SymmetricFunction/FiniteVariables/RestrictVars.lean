/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Restriction to finitely many variables (Section 7.8)

The restriction `r_n(f) = f(x_1, …, x_n, 0, 0, …)` (`restrictVars`) of the elementary, complete
homogeneous and power-sum symmetric functions is the corresponding symmetric polynomial in
`n` variables (Stanley, *Enumerative Combinatorics* Vol. 2, p. 302), viewed as a power series:
`r_n(e_k) = e_k(x_1, …, x_n)`, `r_n(h_k) = h_k(x_1, …, x_n)` and, for `k ≥ 1`,
`r_n(p_k) = p_k(x_1, …, x_n)`. We also prove the relation (7.13)
`∑_{i=0}^k (-1)^i e_i h_{k-i} = 0` (`k ≥ 1`) for symmetric polynomials in finitely many variables.

A series in the variables `x_1, x_2, …` is determined by its restrictions
`r_n(f) = f(x_1, …, x_n, 0, 0, …)` to its first `n` variables for all large `n` (Stanley,
*Enumerative Combinatorics* Vol. 2, p. 302), as used in Section 7.15 to pass from identities of
polynomials in `n` variables to identities of symmetric functions.

## Main results

* `EnumerativeCombinatorics.coeff_esymm`, `EnumerativeCombinatorics.coeff_hsymm`: the
  coefficients of `MvPolynomial.esymm` and `MvPolynomial.hsymm`.
* `EnumerativeCombinatorics.restrictVars_esymmFun`, `restrictVars_hsymmFun`,
  `restrictVars_psumFun`, `restrictVars_esymmPartFun`, `restrictVars_hsymmPartFun`: `r_n` of
  `e_k`, `h_k`, `p_k`, `e_λ`, `h_λ`.
* `EnumerativeCombinatorics.sum_range_neg_one_pow_mul_esymm_mul_hsymm`: the relation (7.13) in
  finitely many variables.
* `EnumerativeCombinatorics.eq_of_restrictVars_eq`: two series whose restrictions to
  `n` variables agree for every `n ≥ N` are equal.

## Implementation notes

The relation (7.13) is proved coefficientwise: the coefficient of `x^d` (`|d| = k`) in
`∑_i (-1)^i e_i h_{k-i}` is `∑_{S ⊆ supp d} (-1)^{|S|} = 0`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Finset

section Coefficients

variable {σ : Type*} (R : Type*) [CommSemiring R]

/-- The sum `∑_{i ∈ S} x_i` of indicator monomials takes the value `1` on `S` and `0` elsewhere. -/
theorem sum_single_one_apply [DecidableEq σ] (S : Finset σ) (j : σ) :
    (∑ i ∈ S, Finsupp.single i 1 : σ →₀ ℕ) j = if j ∈ S then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- `∑_{i ∈ S} x_i = d` if and only if `d` is squarefree with support `S`. -/
theorem sum_single_one_eq_iff (S : Finset σ) (d : σ →₀ ℕ) :
    (∑ i ∈ S, Finsupp.single i 1 : σ →₀ ℕ) = d ↔ (∀ i, d i ≤ 1) ∧ S = d.support := by
  classical
  constructor
  · rintro rfl
    refine ⟨fun i => ?_, ?_⟩
    · rw [sum_single_one_apply]
      split_ifs <;> omega
    · ext j
      rw [Finsupp.mem_support_iff, sum_single_one_apply]
      split_ifs with h <;> simp [h]
  · rintro ⟨hd, rfl⟩
    ext j
    rw [sum_single_one_apply]
    have := hd j
    split_ifs with h <;> rw [Finsupp.mem_support_iff] at h <;> omega

/-- The degree of a squarefree exponent vector is the cardinality of its support. -/
theorem degree_eq_card_support {d : σ →₀ ℕ} (hd : ∀ i, d i ≤ 1) : d.degree = #d.support := by
  rw [Finsupp.degree_apply, card_eq_sum_ones]
  refine sum_congr rfl fun i hi => ?_
  have := hd i
  rw [Finsupp.mem_support_iff] at hi
  omega

open Classical in
/-- The coefficients of the elementary symmetric polynomial `e_k`: `1` on the squarefree
monomials of degree `k`, `0` elsewhere. -/
theorem coeff_esymm [Fintype σ] (k : ℕ) (d : σ →₀ ℕ) :
    coeff d (esymm σ R k) = if d.degree = k ∧ ∀ i, d i ≤ 1 then 1 else 0 := by
  rw [esymm_eq_sum_monomial, coeff_sum]
  simp_rw [coeff_monomial, sum_single_one_eq_iff]
  by_cases hd : ∀ i, d i ≤ 1
  · rw [degree_eq_card_support hd]
    simp only [hd, implies_true, true_and, and_true]
    rw [sum_ite_eq']
    simp [mem_powersetCard]
  · simp [hd]

/-- The product of the variables indexed by a multiset is the monomial of its multiplicities. -/
theorem prod_map_X [DecidableEq σ] (s : Multiset σ) :
    (s.map (X : σ → MvPolynomial σ R)).prod = monomial (Multiset.toFinsupp s) 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_comm, monomial_add_single,
      pow_one, mul_comm]

open Classical in
/-- The coefficients of the complete homogeneous symmetric polynomial `h_k`: `1` on the monomials
of degree `k`, `0` elsewhere. -/
theorem coeff_hsymm [Fintype σ] [DecidableEq σ] (k : ℕ) (d : σ →₀ ℕ) :
    coeff d (hsymm σ R k) = if d.degree = k then 1 else 0 := by
  rw [hsymm, coeff_sum]
  simp_rw [prod_map_X, coeff_monomial, Multiset.toFinsupp_eq_iff]
  by_cases hd : d.degree = k
  · rw [if_pos hd]
    let s0 : Sym σ k := ⟨Finsupp.toMultiset d, by rw [Finsupp.card_toMultiset, ← hd]; rfl⟩
    rw [Fintype.sum_eq_single s0]
    · simp [s0]
    · intro s hs
      rw [if_neg]
      intro h
      exact hs (Sym.coe_inj.1 h)
  · rw [if_neg hd]
    refine sum_eq_zero fun s _ => if_neg fun h => hd ?_
    have := s.2
    rw [h, Finsupp.card_toMultiset] at this
    rw [← this]
    rfl

end Coefficients

section Restrict

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^d` in `r_n(f)` is the coefficient in `f` of the extension of `d` by
zero. -/
theorem coeff_restrictVars (n : ℕ) (f : MvPowerSeries ℕ R) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (restrictVars R n f) =
      MvPowerSeries.coeff (d.embDomain Fin.valEmbedding) f :=
  MvPowerSeries.coeff_killCompl _ _

/-- An exponent vector extended by zero along an embedding is squarefree if and only if the
original vector is. -/
theorem forall_embDomain_le_one_iff {α β : Type*} (e : α ↪ β) (d : α →₀ ℕ) :
    (∀ i, d.embDomain e i ≤ 1) ↔ ∀ j, d j ≤ 1 := by
  refine ⟨fun h j => ?_, fun h i => ?_⟩
  · simpa [Finsupp.embDomain_apply_self] using h (e j)
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [Finsupp.embDomain_apply_self]
      exact h j
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hi]
      exact zero_le_one

/-- `r_n(e_k) = e_k(x_1, …, x_n)`. -/
theorem restrictVars_esymmFun (n k : ℕ) :
    restrictVars R n (esymmFun R k) = (esymm (Fin n) R k : MvPowerSeries (Fin n) R) := by
  classical
  ext d
  rw [coeff_restrictVars, coeff_coe, coeff_esymm]
  change (if _ then _ else _) = _
  simp only [degree_embDomain, forall_embDomain_le_one_iff]
  congr 1

/-- `r_n(h_k) = h_k(x_1, …, x_n)`. -/
theorem restrictVars_hsymmFun (n k : ℕ) :
    restrictVars R n (hsymmFun R k) = (hsymm (Fin n) R k : MvPowerSeries (Fin n) R) := by
  classical
  ext d
  rw [coeff_restrictVars, coeff_coe, coeff_hsymm]
  change (if _ then _ else _) = _
  simp only [degree_embDomain]

/-- `r_n(p_k) = p_k(x_1, …, x_n)` for `k ≥ 1`. -/
theorem restrictVars_psumFun (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    restrictVars R n (psumFun R k) = (psum (Fin n) R k : MvPowerSeries (Fin n) R) := by
  classical
  ext d
  rw [coeff_restrictVars, coeff_coe, psum, coeff_sum]
  simp_rw [coeff_X_pow]
  change (if k = 0 then _ else _) = _
  rw [if_neg hk]
  by_cases hd : ∃ i, d = Finsupp.single i k
  · obtain ⟨i, rfl⟩ := hd
    rw [if_pos ⟨_, Finsupp.embDomain_single _ _ _⟩, Fintype.sum_eq_single i, if_pos rfl]
    intro j hj
    exact if_neg fun h => hj (Finsupp.single_left_injective hk h)
  · rw [Fintype.sum_eq_zero _ fun i => if_neg fun h => hd ⟨i, h.symm⟩, if_neg]
    rintro ⟨m, hm⟩
    have hmr : m ∈ Set.range (Fin.valEmbedding : Fin n ↪ ℕ) := by
      by_contra hmr
      have := Finsupp.embDomain_of_notMem_range _ d m hmr
      rw [hm, Finsupp.single_eq_same] at this
      exact hk this
    obtain ⟨j, rfl⟩ := hmr
    rw [← Finsupp.embDomain_single] at hm
    exact hd ⟨j, Finsupp.embDomain_injective _ hm⟩

/-- `r_n(e_λ) = e_λ(x_1, …, x_n)`. -/
theorem restrictVars_esymmPartFun (n : ℕ) {k : ℕ} (lam : k.Partition) :
    restrictVars R n (esymmPartFun R lam) =
      (esymmPart (Fin n) R lam : MvPowerSeries (Fin n) R) := by
  rw [esymmPartFun, esymmPart, map_multiset_prod, Multiset.map_map]
  change _ = coeToMvPowerSeries.ringHom _
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  exact restrictVars_esymmFun R n i

/-- `r_n(h_λ) = h_λ(x_1, …, x_n)`. -/
theorem restrictVars_hsymmPartFun (n : ℕ) {k : ℕ} (lam : k.Partition) :
    restrictVars R n (hsymmPartFun R lam) =
      (hsymmPart (Fin n) R lam : MvPowerSeries (Fin n) R) := by
  rw [hsymmPartFun, hsymmPart, map_multiset_prod, Multiset.map_map]
  change _ = coeToMvPowerSeries.ringHom _
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  exact restrictVars_hsymmFun R n i

end Restrict

section Relation

variable {σ : Type*} (R : Type*) [CommRing R] [Fintype σ] [DecidableEq σ]

/-- `∑_{a ≤ d, a squarefree} (-1)^{|a|} = 0` for `d ≠ 0`, written over the antidiagonal of `d`. -/
theorem sum_antidiagonal_ite_neg_one_pow_degree_eq_zero {d : σ →₀ ℕ} (hd : d ≠ 0) :
    ∑ p ∈ antidiagonal d, (if ∀ j, p.1 j ≤ 1 then (-1 : R) ^ p.1.degree else 0) = 0 := by
  rw [← sum_filter]
  have : ∑ p ∈ (antidiagonal d).filter (fun p => ∀ j, p.1 j ≤ 1), (-1 : R) ^ p.1.degree =
      ∑ S ∈ d.support.powerset, (-1 : R) ^ #S := by
    refine sum_nbij' (fun p => p.1.support)
      (fun S => (∑ i ∈ S, Finsupp.single i 1, d - ∑ i ∈ S, Finsupp.single i 1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
      simp only [mem_powerset]
      intro j hj
      rw [Finsupp.mem_support_iff] at hj ⊢
      rw [← hp.1, Finsupp.add_apply]
      omega
    · intro S hS
      simp only [mem_powerset] at hS
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal]
      have hle : (∑ i ∈ S, Finsupp.single i 1 : σ →₀ ℕ) ≤ d := by
        intro j
        rw [sum_single_one_apply]
        split_ifs with h
        · have := hS h
          rw [Finsupp.mem_support_iff] at this
          omega
        · exact Nat.zero_le _
      refine ⟨add_tsub_cancel_of_le hle, fun j => ?_⟩
      rw [sum_single_one_apply]
      split_ifs <;> omega
    · intro p hp
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : (∑ i ∈ p.1.support, Finsupp.single i 1 : σ →₀ ℕ) = p.1 :=
        (sum_single_one_eq_iff _ _).2 ⟨hp.2, rfl⟩
      simp only [h1]
      rw [← hp.1, add_tsub_cancel_left]
    · intro S _
      exact ((sum_single_one_eq_iff S _).1 rfl).2.symm
    · intro p hp
      simp only [mem_filter] at hp
      rw [degree_eq_card_support hp.2]
  rw [this]
  simpa using congrArg (Int.cast : ℤ → R)
    (sum_powerset_neg_one_pow_card_of_nonempty (Finsupp.support_nonempty_iff.2 hd))

/-- (7.13) in finitely many variables: `∑_{i=0}^k (-1)^i e_i h_{k-i} = 0` for `k ≥ 1`. -/
theorem sum_range_neg_one_pow_mul_esymm_mul_hsymm {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ range (k + 1), (-1) ^ i * esymm σ R i * hsymm σ R (k - i) = 0 := by
  classical
  ext d
  rw [coeff_sum, coeff_zero]
  have hterm : ∀ i, coeff d ((-1) ^ i * esymm σ R i * hsymm σ R (k - i)) =
      ∑ p ∈ antidiagonal d, (-1 : R) ^ i *
        ((if p.1.degree = i ∧ ∀ j, p.1 j ≤ 1 then 1 else 0) *
          (if p.2.degree = k - i then 1 else 0)) := by
    intro i
    rw [mul_assoc, show ((-1 : MvPolynomial σ R) ^ i) = C ((-1) ^ i) by simp, coeff_C_mul,
      coeff_mul, mul_sum]
    simp only [coeff_esymm, coeff_hsymm]
  simp_rw [hterm]
  rw [sum_comm]
  by_cases hdk : d.degree = k
  · have hd : d ≠ 0 := by
      rintro rfl
      simp at hdk
      omega
    refine (sum_congr rfl fun p hp => ?_).trans
      (sum_antidiagonal_ite_neg_one_pow_degree_eq_zero R hd)
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have hdeg : p.1.degree + p.2.degree = k := by rw [← map_add, hp, hdk]
    rw [sum_eq_single_of_mem p.1.degree (by rw [mem_range]; omega)]
    · by_cases h1 : ∀ j, p.1 j ≤ 1
      · rw [if_pos ⟨rfl, h1⟩, if_pos (by omega), if_pos h1, mul_one, mul_one]
      · rw [if_neg (fun h => h1 h.2), if_neg h1, zero_mul, mul_zero]
    · intro i _ hi
      rw [if_neg (fun h => hi h.1.symm), zero_mul, mul_zero]
  · refine sum_eq_zero fun p hp => sum_eq_zero fun i hi => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [mem_range] at hi
    have hdeg : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
    by_cases h : p.1.degree = i ∧ p.2.degree = k - i
    · exact absurd (by omega) hdk
    · rcases not_and_or.1 h with h | h
      · rw [if_neg (fun h' => h h'.1), zero_mul, mul_zero]
      · rw [if_neg h, mul_zero, mul_zero]

/-- (7.13) with the roles of `e` and `h` exchanged, in finitely many variables:
`∑_{i=0}^k (-1)^i h_i e_{k-i} = 0` for `k ≥ 1`. -/
theorem sum_range_neg_one_pow_mul_hsymm_mul_esymm {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ range (k + 1), (-1) ^ i * hsymm σ R i * esymm σ R (k - i) = 0 := by
  have h := sum_range_neg_one_pow_mul_esymm_mul_hsymm (σ := σ) R hk
  rw [← sum_range_reflect] at h
  have h' := congrArg (fun x => (-1 : MvPolynomial σ R) ^ k * x) h
  simp only [mul_zero, mul_sum] at h'
  rw [← h']
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  obtain ⟨m, rfl⟩ : ∃ m, k = j + m := ⟨k - j, by omega⟩
  rw [show j + m + 1 - 1 - j = m by omega, show j + m - m = j by omega,
    show j + m - j = m by omega]
  have hsq : ((-1 : MvPolynomial σ R) ^ m) * (-1) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (-((-1) ^ j * hsymm σ R j * esymm σ R m)) * hsq

end Relation

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries

variable {R : Type*} [CommRing R]

/-- A series in the variables `x_1, x_2, …` is determined by its restrictions to the first `n`
variables for all `n ≥ N`. -/
theorem eq_of_restrictVars_eq {f g : MvPowerSeries ℕ R} (N : ℕ)
    (h : ∀ n, N ≤ n → restrictVars R n f = restrictVars R n g) : f = g := by
  ext d
  obtain ⟨n, hNn, hd⟩ : ∃ n, N ≤ n ∧ ∀ i ∈ d.support, i < n :=
    ⟨N + (d.support.sup id + 1), by omega, fun i hi => by
      have := Finset.le_sup (f := id) hi
      simp only [id_eq] at this
      omega⟩
  obtain ⟨x, rfl⟩ : d ∈ Set.range (Finsupp.embDomain (Fin.valEmbedding (n := n))) := by
    rw [Finsupp.mem_range_embDomain_iff]
    intro i hi
    exact ⟨⟨i, hd i hi⟩, rfl⟩
  rw [← coeff_restrictVars, ← coeff_restrictVars, h n hNn]

end EnumerativeCombinatorics
