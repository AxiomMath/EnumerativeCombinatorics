/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Bialternant.Alternant
public import EnumerativeCombinatorics.SymmetricFunction.Bialternant
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct.Schur
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity

/-!
# The Schur basis of `Λ_n` and the scalar product `⟨ , ⟩_n`: auxiliary lemmas

Lemmas for Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
p. 336, whose results are in
`EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.SchurPolyBasis`.

The key fact is that multiplication by the Vandermonde determinant `a_δ` followed by reading off
the coefficients at strictly decreasing exponents is injective on `Λ_n`: for the lexicographic
monomial order, the leading monomial of `a_δ` is `x^δ` with coefficient `1`, and the leading
exponent `β` of a nonzero symmetric polynomial `f` is weakly decreasing, so `x^{β+δ}` has
coefficient `lc(f) ≠ 0` in `a_δ f` and `β + δ` is strictly decreasing. With the bialternant
formula `a_δ s_λ = a_{λ+δ}` this shows that the Schur polynomials `s_λ(x_1, …, x_n)`,
`ℓ(λ) ≤ n`, are symmetric and form a basis of `Λ_n` over any commutative ring.

Over `ℚ`, a scalar product `⟨ , ⟩_n` is obtained from the coordinates in this basis, composed
with a linear projection of `ℚ[x_1, …, x_n]` onto `Λ_n`; any two agree on `Λ_n`, since they agree
on the basis. Corollary 7.15.2, `⟨f, s_λ⟩_n = [x^{λ+δ}] a_δ f`, holds because both sides are
linear in `f ∈ Λ_n` and agree at `f = s_μ`. Finally `⟨f, g⟩ = ⟨f, g⟩_n` when `deg f ≤ n`: the
coordinate of `f` at `s_λ` is `⟨f, s_λ⟩`, which vanishes when `|λ| > n` for degree reasons, while
`s_λ(x_1, …, x_n) = 0` when `ℓ(λ) > n`.

## Main results

* `EnumerativeCombinatorics.eq_zero_of_coeff_alternant_staircase_mul`: a symmetric
  polynomial `f` with `[x^γ] a_δ f = 0` for every strictly decreasing `γ` is `0`.
* `EnumerativeCombinatorics.schurPoly_mem_symmetricSubalgebra`: `s_λ(x_1, …, x_n)` is
  symmetric.
* `EnumerativeCombinatorics.coeff_shiftedRows_alternant_staircase_mul_schurPoly`:
  `[x^{λ+δ}] a_δ s_μ = δ_{λμ}`.
* `EnumerativeCombinatorics.hallInner_eq_zero_of_degreeLE`: `⟨f, g⟩ = 0` when `f` and `g`
  live in different degrees.

## Implementation notes

The book deduces the basis property from a dimension count; the argument here, through the
leading term of `a_δ f` for the lexicographic order, works degree-free and over any commutative
ring. The scalar product is not defined by the book's formula
`∑_α [x^α](a_δ f) [x^α](a_δ g)` but by coordinates in the Schur basis; only its values on
`Λ_n × Λ_n` matter.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial

section Lex

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The staircase `δ = (n - 1, …, 1, 0)` is strictly decreasing. -/
theorem strictAnti_staircase : StrictAnti (staircase n) := by
  intro i j hij
  simp only [staircase]
  omega

/-- The coefficient of `x^{δ + β}` in `a_δ g`, `β` the lexicographic leading exponent of `g`, is
the leading coefficient of `g`. -/
lemma coeff_alternant_staircase_mul (g : MvPolynomial (Fin n) R) :
    coeff (Finsupp.equivFunOnFinite.symm (staircase n) + MonomialOrder.lex.degree g)
      (alternant R (staircase n) * g) = MonomialOrder.lex.leadingCoeff g := by
  have hdeg : MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (alternant R (staircase n))) ≤
      MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm (staircase n)) := by
    rw [MonomialOrder.degree_le_iff]
    intro c hc
    -- the support of an alternant consists of the permutations of its exponent vector
    obtain ⟨w, rfl⟩ : ∃ w : Equiv.Perm (Fin n),
        c = Finsupp.equivFunOnFinite.symm (staircase n ∘ w) := by
      classical
      by_contra h
      push Not at h
      refine (mem_support_iff.mp hc) ?_
      simp only [alternant, coeff_sum, coeff_smul, coeff_monomial]
      exact Finset.sum_eq_zero fun w _ => by rw [if_neg (h w).symm, smul_zero]
    rw [MonomialOrder.lex_le_iff]
    -- a permutation of a strictly decreasing vector is lexicographically at most it
    by_contra h
    obtain ⟨i, hlt, hi⟩ := Finsupp.Lex.lt_iff.mp (not_le.mp h)
    simp only [ofLex_toLex, Finsupp.coe_equivFunOnFinite_symm, Function.comp_apply] at hlt hi
    have hwi : w i < i := lt_of_not_ge fun h' => (strictAnti_staircase.antitone h').not_gt hi
    exact hwi.ne (w.injective (strictAnti_staircase.injective (hlt _ hwi)).symm)
  rw [MonomialOrder.coeff_mul_of_add_of_degree_le hdeg le_rfl,
    coeff_alternant_of_strictAnti R strictAnti_staircase strictAnti_staircase, if_pos rfl,
    one_mul, MonomialOrder.leadingCoeff]

/-- The lexicographic leading exponent of a symmetric polynomial is weakly decreasing. -/
private lemma antitone_lex_degree {f : MvPolynomial (Fin n) R} (hf : f.IsSymmetric) :
    Antitone (MonomialOrder.lex.degree f : Fin n → ℕ) := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp only [MonomialOrder.degree_zero, Finsupp.coe_zero]
    exact fun _ _ _ => le_rfl
  intro i j hij
  by_contra hlt
  rw [not_le] at hlt
  have hij' : i < j := lt_of_le_of_ne hij (by rintro rfl; exact lt_irrefl _ hlt)
  set β := MonomialOrder.lex.degree f
  set σ := Equiv.swap i j
  have hmem : Finsupp.mapDomain σ β ∈ f.support := by
    rw [mem_support_iff, ← hf σ, coeff_rename_mapDomain _ σ.injective]
    exact MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hf0
  have hle := MonomialOrder.le_degree (m := MonomialOrder.lex) hmem
  rw [MonomialOrder.lex_le_iff] at hle
  refine hle.not_gt (Finsupp.Lex.lt_iff.mpr ⟨i, fun k hk => ?_, ?_⟩)
  · simp only [ofLex_toLex, Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, σ]
    rw [Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans hij').ne]
  · simpa only [ofLex_toLex, Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, σ,
      Equiv.swap_apply_left] using hlt

/-- A symmetric polynomial `f` such that `a_δ f` has coefficient `0` at every strictly decreasing
exponent vanishes. -/
lemma eq_zero_of_coeff_alternant_staircase_mul {f : MvPolynomial (Fin n) R} (hf : f.IsSymmetric)
    (h : ∀ γ : Fin n → ℕ, StrictAnti γ →
      coeff (Finsupp.equivFunOnFinite.symm γ) (alternant R (staircase n) * f) = 0) :
    f = 0 := by
  by_contra hf0
  apply MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hf0
  rw [← coeff_alternant_staircase_mul]
  convert h (staircase n + MonomialOrder.lex.degree f)
    (strictAnti_staircase.add_antitone (antitone_lex_degree hf)) using 2
  ext i
  simp

end Lex

section Basis

variable (R : Type*) [CommRing R] {n : ℕ}

private lemma add_le_of_strictAnti {γ : Fin n → ℕ} (hγ : StrictAnti γ) :
    ∀ (k : ℕ) (i j : Fin n), (j : ℕ) = i + k → γ j + k ≤ γ i := by
  intro k
  induction k with
  | zero =>
    intro i j h
    rw [Fin.ext (h.trans (add_zero _))]
    exact le_rfl
  | succ k ih =>
    intro i j h
    have hk : (i : ℕ) + k < n := by omega
    have h1 := ih i ⟨i + k, hk⟩ rfl
    have h2 := hγ (show (⟨i + k, hk⟩ : Fin n) < j from Fin.lt_def.mpr (by simp only; omega))
    omega

/-- Every strictly decreasing exponent vector is `λ + δ` for a shape `λ` with at most `n`
rows. -/
lemma exists_shiftedRows_eq {γ : Fin n → ℕ} (hγ : StrictAnti γ) :
    ∃ lam : YoungDiagram, lam.colLen 0 ≤ n ∧ shiftedRows n lam = γ := by
  have hle : ∀ i : Fin n, staircase n i ≤ γ i := fun i =>
    le_add_self.trans (add_le_of_strictAnti hγ (n - 1 - i) i ⟨n - 1, by have := i.isLt; omega⟩
      (by have := i.isLt; simp only; omega))
  have hanti : Antitone fun i : Fin n => γ i - staircase n i := by
    intro i j hij
    have := add_le_of_strictAnti hγ (j - i) i j (by simp only [Fin.le_def] at hij; omega)
    simp only [staircase]
    omega
  refine ⟨ofRowFun _ hanti, colLen_ofRowFun_le, funext fun i => ?_⟩
  have := hle i
  simp only [shiftedRows, rowLen_ofRowFun]
  omega

/-- The Schur polynomial `s_λ(x_1, …, x_n)` is symmetric when `ℓ(λ) ≤ n`. -/
lemma schurPoly_mem_symmetricSubalgebra {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n) :
    schurPoly R n lam ∈ symmetricSubalgebra (Fin n) R := by
  rw [mem_symmetricSubalgebra]
  intro e
  have h1 := (rename_alternant_and_alternant_comp R (shiftedRows n lam) e).1
  rw [alternant_shiftedRows_eq_mul_schurPoly R hlam, map_mul,
    (rename_alternant_and_alternant_comp R (staircase n) e).1, smul_mul_assoc] at h1
  have hu : ((Equiv.Perm.sign e : ℤ) : R) * ((Equiv.Perm.sign e : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have h2 := congrArg (((Equiv.Perm.sign e : ℤ) : R) • ·) h1
  simp only [smul_smul, hu, one_smul] at h2
  rw [← sub_eq_zero]
  by_contra h
  apply MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr h
  rw [← coeff_alternant_staircase_mul, mul_sub, h2, sub_self, coeff_zero]

/-- `[x^{λ+δ}] a_δ s_μ = δ_{λμ}` for shapes `λ, μ` with at most `n` rows. -/
lemma coeff_shiftedRows_alternant_staircase_mul_schurPoly {lam mu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) :
    coeff (Finsupp.equivFunOnFinite.symm (shiftedRows n lam))
        (alternant R (staircase n) * schurPoly R n mu) =
      by classical exact if mu = lam then 1 else 0 := by
  classical
  rw [← alternant_shiftedRows_eq_mul_schurPoly R hmu,
    coeff_alternant_of_strictAnti R (strictAnti_shiftedRows mu)
      (strictAnti_shiftedRows lam)]
  by_cases h : mu = lam
  · subst h
    simp
  · rw [if_neg h, if_neg fun h' => h (shiftedRows_injective hmu hlam h')]

/-- The coefficient of `x^{λ+δ}` in `a_δ ∑_μ c_μ s_μ` is `c_λ`. -/
lemma coeff_shiftedRows_alternant_staircase_mul_sum
    (s : Finset {lam : YoungDiagram // lam.colLen 0 ≤ n})
    (g : {lam : YoungDiagram // lam.colLen 0 ≤ n} → R)
    (lam : {lam : YoungDiagram // lam.colLen 0 ≤ n}) :
    coeff (Finsupp.equivFunOnFinite.symm (shiftedRows n lam))
        (alternant R (staircase n) * ∑ mu ∈ s, g mu • schurPoly R n mu) =
      by classical exact if lam ∈ s then g lam else 0 := by
  classical
  rw [Finset.mul_sum, coeff_sum, ← Finset.sum_ite_eq' s lam g]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [mul_smul_comm, coeff_smul,
    coeff_shiftedRows_alternant_staircase_mul_schurPoly R lam.2 mu.2, smul_eq_mul]
  by_cases h : mu = lam
  · subst h
    simp
  · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'), mul_zero]

end Basis

section HallInner

/-- Every monomial of the Schur function `s_λ` has degree `|λ|`. -/
lemma degree_eq_of_coeff_schurFun_ne_zero {R : Type*} [CommRing R] {lam : YoungDiagram}
    {d : ℕ →₀ ℕ} (h : MvPowerSeries.coeff d (schurFun R lam) ≠ 0) :
    d.degree = lam.cells.card := by
  have hk : kostka lam d ≠ 0 := fun hk => h (by rw [coeff_schurFun, hk, Nat.cast_zero])
  obtain ⟨T, hT⟩ := (Nat.card_ne_zero.mp hk).1
  exact degree_eq_card_of_tabContent_eq T d hT

/-- `⟨f, g⟩ = 0` when every monomial of `f` has degree at most `n` and every monomial of `g` has
degree `m > n`. -/
lemma hallInner_eq_zero_of_degreeLE {R : Type*} [CommRing R] {f g : MvPowerSeries ℕ R}
    {n m : ℕ} (hf : DegreeLE R n f)
    (hg : ∀ d : ℕ →₀ ℕ, MvPowerSeries.coeff d g ≠ 0 → d.degree = m) (hnm : n < m) :
    hallInner R f g = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  simp only [hallInnerDeg, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  refine Finset.sum_eq_zero fun lam _ => Finset.sum_eq_zero fun mu _ => ?_
  by_cases hk : k ≤ n
  · have : MvPowerSeries.coeff (partitionExp mu) g = 0 := by
      by_contra h
      have := hg _ h
      rw [degree_partitionExp] at this
      omega
    rw [this, mul_zero, smul_zero]
  · rw [hf _ (by rw [degree_partitionExp]; omega), zero_mul, smul_zero]

end HallInner

end EnumerativeCombinatorics
