/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Alternants (Section 7.15)

Lemmas used in the proofs of the basic properties of the alternants `a_α` of Section 7.15 of
Stanley, *Enumerative Combinatorics* Vol. 2: divisibility of polynomials by `x_i - x_j`, a product
of pairwise coprime primes dividing a common multiple, and a permutation sorting a strictly
decreasing sequence into a strictly decreasing one being the identity.

The basic properties of the alternants `a_α = ∑_{w ∈ 𝔖_n} ε_w w(x^α)` of Section 7.15 of
Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 334, in the variables
`x_1, …, x_n` (the book's `x_i` is `X (i - 1)`): `a_α` is the determinant `det(x_i^{α_j})`, it is
skew-symmetric, it vanishes unless the `α_i` are distinct, `a_δ` is the Vandermonde product
`∏_{i<j} (x_i - x_j)` ((7.55)), and `a_δ` divides every `a_α`. Also the coefficient of `x^β` in
`a_α` for strictly decreasing `α, β`, the step `c_λ = [x^{λ+δ}] a_δ f` of the proof of Corollary
7.15.2 (p. 336).

The alternant `alternant` and the staircase `δ = staircase n` are in
`EnumerativeCombinatorics.Definitions`.

## Main results

* `EnumerativeCombinatorics.X_sub_X_dvd_iff`
* `EnumerativeCombinatorics.prime_X_sub_X`
* `EnumerativeCombinatorics.prod_dvd_of_prime`
* `EnumerativeCombinatorics.eq_one_of_strictAnti_comp`

## Implementation notes

Over an integral domain `S`, `x_i - x_j` (`i ≠ j`) divides `p` exactly when the substitution
`x_j ↦ x_i` kills `p`; this shows that the `x_i - x_j` are primes.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Section 7.15.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial

variable {n : ℕ}

/-! ### Divisibility by `x_i - x_j` -/

section Divisibility

variable {ι S : Type*} [DecidableEq ι] [CommRing S]

/-- `x_i - x_j` divides `p - p(x_j ↦ x_i)`. -/
lemma X_sub_X_dvd_sub_rename_update (i j : ι) (p : MvPolynomial ι S) :
    X i - X j ∣ p - rename (Function.update id j i) p := by
  set I := Ideal.span {(X i - X j : MvPolynomial ι S)}
  have hext : (Ideal.Quotient.mkₐ S I).comp (rename (Function.update id j i)) =
      Ideal.Quotient.mkₐ S I := by
    refine algHom_ext fun k => ?_
    by_cases hk : k = j
    · subst hk
      simp only [AlgHom.comp_apply, rename_X, Function.update_self, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
    · simp [Function.update_of_ne hk]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk S]
  exact (DFunLike.congr_fun hext p).symm

/-- For `i ≠ j`, `x_i - x_j` divides `p` exactly when the substitution `x_j ↦ x_i` kills `p`. -/
lemma X_sub_X_dvd_iff {i j : ι} (hij : i ≠ j) (p : MvPolynomial ι S) :
    X i - X j ∣ p ↔ rename (Function.update id j i) p = 0 := by
  refine ⟨fun ⟨q, hq⟩ => ?_, fun h => by simpa [h] using X_sub_X_dvd_sub_rename_update i j p⟩
  rw [hq, map_mul, map_sub, rename_X, rename_X, Function.update_self,
    Function.update_of_ne hij, id, sub_self, zero_mul]

omit [DecidableEq ι] in
/-- Over an integral domain, `x_i - x_j` is prime for `i ≠ j`. -/
lemma prime_X_sub_X [IsDomain S] {i j : ι} (hij : i ≠ j) :
    Prime (X i - X j : MvPolynomial ι S) := by
  classical
  refine ⟨sub_ne_zero.mpr fun h => hij (X_injective h), fun hu => ?_, fun a b hab => ?_⟩
  · have := (X_sub_X_dvd_iff hij 1).mp hu.dvd
    simp at this
  · rw [X_sub_X_dvd_iff hij, map_mul, mul_eq_zero] at hab
    rwa [X_sub_X_dvd_iff hij, X_sub_X_dvd_iff hij]

end Divisibility

/-- A product of primes, none dividing another, divides every common multiple of them. -/
lemma prod_dvd_of_prime {M ι : Type*} [CommMonoidWithZero M] (s : Finset ι) (d : ι → M)
    {p : M} (hprime : ∀ x ∈ s, Prime (d x)) (hnd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ d x ∣ d y)
    (hdvd : ∀ x ∈ s, d x ∣ p) : ∏ x ∈ s, d x ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨q, rfl⟩ := ih (fun x hx => hprime x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy => hnd x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have hpa := hprime a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, mul_comm]
    rcases hpa.dvd_or_dvd (hdvd a (Finset.mem_insert_self a s)) with h | h
    · obtain ⟨y, hy, hay⟩ := (hpa.dvd_finsetProd_iff d).mp h
      exact absurd hay (hnd a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy)
        fun hay => ha (hay ▸ hy))
    · exact mul_dvd_mul_left _ h

/-- A permutation `w` with `α ∘ w` strictly decreasing, for `α` strictly decreasing, is the
identity. -/
lemma eq_one_of_strictAnti_comp {α : Fin n → ℕ} (hα : StrictAnti α) {w : Equiv.Perm (Fin n)}
    (hw : StrictAnti (α ∘ w)) : w = 1 := by
  have hmono : StrictMono w := fun i j hij => hα.lt_iff_gt.mp (hw hij)
  have := (hmono.range_inj strictMono_id).mp (by simp)
  ext i
  simp [congr_fun this i]

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPolynomial

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The alternant is a determinant: `a_α = det(x_i^{α_j})_{i,j=1}^n` (p. 334; the Lean indices
`i, j` are the book's shifted by one). At `α = λ + δ` this is (7.54). -/
@[enumerative_combinatorics "lem_7_15_p334_alternant_eq_det"]
theorem alternant_eq_det (α : Fin n → ℕ) :
    alternant R α = (Matrix.of fun i j : Fin n => (X i : MvPolynomial (Fin n) R) ^ α j).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply', alternant]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  simp

/-- The alternant is skew-symmetric (p. 334): for every permutation `σ` of the variables,
(a) renaming `x_i ↦ x_{σ(i)}` multiplies `a_α` by `ε_σ`, and (b) permuting the exponent vector
does the same, `a_{α ∘ σ} = ε_σ a_α`. -/
@[enumerative_combinatorics "lem_7_15_p334_alternant_rename"]
theorem rename_alternant_and_alternant_comp (α : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    rename σ (alternant R α) = ((Equiv.Perm.sign σ : ℤ) : R) • alternant R α ∧
      alternant R (α ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : R) • alternant R α := by
  rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul, alternant_eq_det, alternant_eq_det, AlgHom.map_det]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.det_permute]
    congr 1
    ext i j
    simp
  · rw [← Matrix.det_permute']
    rfl

/-- The alternant `a_α` vanishes unless all the `α_i` are distinct (p. 334). -/
@[enumerative_combinatorics "lem_7_15_p334_alternant_eq_zero"]
theorem alternant_eq_zero_of_not_injective {α : Fin n → ℕ} (hα : ¬ Function.Injective α) :
    alternant R α = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, α i = α j ∧ i ≠ j := by
    simpa [Function.Injective] using hα
  rw [alternant_eq_det]
  exact Matrix.det_zero_of_column_eq hne fun k => by simp [hij]

/-- **(7.55)**, the Vandermonde determinant: `a_δ = ∏_{1 ≤ i < j ≤ n} (x_i - x_j)` for
`δ = (n - 1, n - 2, …, 1, 0)` (p. 334; the Lean indices are the book's shifted by one). -/
@[enumerative_combinatorics "lem_7_15_p334_eq7_55"]
theorem alternant_staircase_eq_prod :
    alternant R (staircase n) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin n) R) - X j) := by
  have h := Matrix.det_projVandermonde (fun _ => (1 : MvPolynomial (Fin n) R)) X
  simp only [one_mul] at h
  rw [← h, alternant_eq_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, Matrix.projVandermonde_apply, one_pow, one_mul, staircase,
    Fin.val_rev]
  congr 1
  omega

/-- The Vandermonde determinant `a_δ` divides every alternant `a_α` (p. 334; the book's ring is
`ℤ[x_1, …, x_n]`, here any commutative coefficient ring). -/
@[enumerative_combinatorics "lem_7_15_p334_alternant_dvd"]
theorem alternant_staircase_dvd (α : Fin n → ℕ) :
    alternant R (staircase n) ∣ alternant R α := by
  have hint : alternant ℤ (staircase n) ∣ alternant ℤ α := by
    rw [alternant_staircase_eq_prod, Finset.prod_sigma']
    refine prod_dvd_of_prime _ _ (fun x hx => ?_) (fun x hx y hy hxy => ?_)
      (fun x hx => ?_)
    · exact prime_X_sub_X (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hx).2).ne
    · obtain ⟨a, b⟩ := x
      obtain ⟨c, e⟩ := y
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx hy
      rw [X_sub_X_dvd_iff hx.ne]
      simp only [map_sub, rename_X, Function.update_apply, id, sub_eq_zero]
      intro h
      have h' := X_injective h
      refine hxy ?_
      split_ifs at h' with h1 h2 h2
      · omega
      · subst h1 h'; omega
      · subst h2 h'; rfl
      · exact absurd h' hy.ne
    · obtain ⟨a, b⟩ := x
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      rw [X_sub_X_dvd_iff hx.ne, alternant_eq_det, AlgHom.map_det]
      refine Matrix.det_zero_of_row_eq hx.ne (funext fun k => ?_)
      simp [hx.ne]
  have hmap : ∀ β : Fin n → ℕ, map (Int.castRingHom R) (alternant ℤ β) = alternant R β := by
    intro β
    rw [alternant_eq_det, alternant_eq_det, RingHom.map_det]
    congr 1
    ext i j
    simp
  rw [← hmap, ← hmap]
  exact map_dvd _ hint

/-- For strictly decreasing exponent vectors `α` and `β`, the coefficient of `x^β` in the
alternant `a_α` is `1` if `α = β` and `0` otherwise (the step `c_λ = [x^{λ+δ}] a_δ f` of the
proof of Corollary 7.15.2, p. 336). -/
@[enumerative_combinatorics "lem_7_15_p336_coeff_alternant"]
theorem coeff_alternant_of_strictAnti {α β : Fin n → ℕ} (hα : StrictAnti α) (hβ : StrictAnti β) :
    (alternant R α).coeff (Finsupp.equivFunOnFinite.symm β) = if α = β then 1 else 0 := by
  rw [alternant, coeff_sum, Finset.sum_eq_single 1]
  · simp [coeff_monomial]
  · intro w _ hw
    rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
    intro h
    exact hw
      (eq_one_of_strictAnti_comp hα (Finsupp.equivFunOnFinite.symm.injective h ▸ hβ))
  · simp

end EnumerativeCombinatorics
