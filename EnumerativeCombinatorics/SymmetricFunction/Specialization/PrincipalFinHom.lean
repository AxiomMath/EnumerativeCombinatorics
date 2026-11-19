/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic

/-!
# `ps_n` is an algebra homomorphism on bounded-degree series

The principal specialization `ps_n(f) = f(1, q, …, q^{n-1})` (`principalSpecializationFin`) is
additive, unital and multiplicative on the series of bounded degree, so it is an algebra
homomorphism `boundedDegree R →ₐ[R] R[q]` (`principalSpecializationFinHom`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

variable (R : Type*) [CommRing R]

/-- The exponent vectors of the monomials of degree at most `N` in the variables
`x_0, …, x_{n-1}`. -/
noncomputable def boundedExponents (n N : ℕ) : Finset (ℕ →₀ ℕ) :=
  (Finset.range (N + 1)).biUnion fun k => (Finset.range n).finsuppAntidiag k

/-- An exponent vector lies in `boundedExponents n N` if and only if it is supported in
`{0, …, n-1}` and has degree at most `N`. -/
theorem mem_boundedExponents {n N : ℕ} {d : ℕ →₀ ℕ} :
    d ∈ boundedExponents n N ↔ (∀ i ∈ d.support, i < n) ∧ d.degree ≤ N := by
  classical
  simp only [boundedExponents, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
  constructor
  · rintro ⟨k, hk, hsum, hsupp⟩
    refine ⟨fun i hi => Finset.mem_range.1 (hsupp hi), ?_⟩
    have h : ∑ i ∈ Finset.range n, d i = k := hsum
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp (fun i _ hi => by simpa using hi)]
    omega
  · rintro ⟨hs, hN⟩
    refine ⟨d.degree, by omega, ?_, fun i hi => Finset.mem_range.2 (hs i hi)⟩
    rw [Finsupp.degree_apply, Finset.sum_subset (fun i hi => Finset.mem_range.2 (hs i hi))]
    intro i _ hi
    simpa using hi

/-- The polynomial truncation of `f` to the monomials of degree at most `N` in the variables
`x_0, …, x_{n-1}`. -/
noncomputable def truncBoundedExponents (n N : ℕ) (f : MvPowerSeries ℕ R) : MvPolynomial ℕ R :=
  ∑ d ∈ boundedExponents n N, MvPolynomial.monomial d (coeff d f)

/-- The coefficient of `x^d` in `truncBoundedExponents R n N f` is `[x^d] f` when
`d ∈ boundedExponents n N`, and `0` otherwise. -/
theorem coeff_truncBoundedExponents (n N : ℕ) (f : MvPowerSeries ℕ R) (d : ℕ →₀ ℕ) :
    (truncBoundedExponents R n N f).coeff d =
      if d ∈ boundedExponents n N then coeff d f else 0 := by
  classical
  simp only [truncBoundedExponents, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

/-- For `f` of degree at most `N`, the coefficient of `x^d` in `truncBoundedExponents R n N f` is
`[x^d] f` when `d` is supported in `{0, …, n-1}`, and `0` otherwise. -/
theorem coeff_truncBoundedExponents_of_degreeLE (n : ℕ) {N : ℕ} {f : MvPowerSeries ℕ R}
    (hf : DegreeLE R N f) (d : ℕ →₀ ℕ) :
    (truncBoundedExponents R n N f).coeff d =
      if ∀ i ∈ d.support, i < n then coeff d f else 0 := by
  rw [coeff_truncBoundedExponents]
  by_cases hs : ∀ i ∈ d.support, i < n
  · rw [if_pos hs]
    by_cases hN : d.degree ≤ N
    · rw [if_pos (mem_boundedExponents.2 ⟨hs, hN⟩)]
    · rw [if_neg (fun h => hN (mem_boundedExponents.1 h).2), hf d (by omega)]
  · rw [if_neg (fun h => hs (mem_boundedExponents.1 h).1), if_neg hs]

/-- On a series of degree at most `N`, `ps_n` is the finite sum of `[x^d] f · q^{∑ᵢ i dᵢ}` over
the monomials `x^d` of degree at most `N` in `x_0, …, x_{n-1}`. -/
theorem principalSpecializationFin_eq_sum_boundedExponents (n : ℕ) {N : ℕ}
    {f : MvPowerSeries ℕ R} (hf : DegreeLE R N f) :
    principalSpecializationFin R n f =
      ∑ d ∈ boundedExponents n N, Polynomial.monomial (d.sum fun i e => i * e) (coeff d f) := by
  rw [principalSpecializationFin, finsum_eq_sum_of_support_subset (s := boundedExponents n N)]
  · exact Finset.sum_congr rfl fun d hd => if_pos (mem_boundedExponents.1 hd).1
  · intro d hd
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hd
    obtain ⟨hs, hc⟩ := hd
    refine mem_boundedExponents.2 ⟨hs, ?_⟩
    by_contra h
    exact hc (by rw [hf d (by omega), map_zero])

/-- On a series of degree at most `N`, `ps_n` is the evaluation `x_i ↦ q^i` of its polynomial
truncation. -/
theorem principalSpecializationFin_eq_aeval (n : ℕ) {N : ℕ} {f : MvPowerSeries ℕ R}
    (hf : DegreeLE R N f) :
    principalSpecializationFin R n f =
      MvPolynomial.aeval (fun i : ℕ => (Polynomial.X : Polynomial R) ^ i)
        (truncBoundedExponents R n N f) := by
  rw [principalSpecializationFin_eq_sum_boundedExponents R n hf, truncBoundedExponents, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial,
    Finsupp.sum]

/-- `ps_n` sends the constant series `r` to the constant polynomial `r`. -/
theorem principalSpecializationFin_algebraMap (n : ℕ) (r : R) :
    principalSpecializationFin R n (algebraMap R (MvPowerSeries ℕ R) r) = Polynomial.C r := by
  obtain ⟨N, hN⟩ := (boundedDegree R).algebraMap_mem r
  have h : truncBoundedExponents R n N (algebraMap R (MvPowerSeries ℕ R) r) =
      MvPolynomial.C r := by
    ext d
    rw [coeff_truncBoundedExponents_of_degreeLE R n hN, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, coeff_C, MvPolynomial.coeff_C]
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · simp [hd, Ne.symm hd]
  rw [principalSpecializationFin_eq_aeval R n hN, h, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]

/-- `ps_n(1) = 1`. -/
theorem principalSpecializationFin_one (n : ℕ) : principalSpecializationFin R n 1 = 1 := by
  simpa using principalSpecializationFin_algebraMap R n 1

/-- The truncation `truncBoundedExponents R n N` is additive. -/
theorem truncBoundedExponents_add (n N : ℕ) (f g : MvPowerSeries ℕ R) :
    truncBoundedExponents R n N (f + g) =
      truncBoundedExponents R n N f + truncBoundedExponents R n N g := by
  simp only [truncBoundedExponents, map_add, Finset.sum_add_distrib]

/-- `ps_n(f + g) = ps_n(f) + ps_n(g)` for series `f` and `g` of bounded degree. -/
theorem principalSpecializationFin_add (n : ℕ) {f g : MvPowerSeries ℕ R}
    (hf : f ∈ boundedDegree R) (hg : g ∈ boundedDegree R) :
    principalSpecializationFin R n (f + g) =
      principalSpecializationFin R n f + principalSpecializationFin R n g := by
  obtain ⟨L, hL⟩ := (boundedDegree R).add_mem hf hg
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  set K := max L (max N M)
  rw [principalSpecializationFin_eq_aeval R n (hL.mono (le_max_left _ _)),
    principalSpecializationFin_eq_aeval R n (hN.mono (le_max_of_le_right (le_max_left _ _))),
    principalSpecializationFin_eq_aeval R n (hM.mono (le_max_of_le_right (le_max_right _ _))),
    truncBoundedExponents_add, map_add]

/-- The truncation `truncBoundedExponents R n N` is multiplicative on series of degree at most
`N` whose product also has degree at most `N`. -/
theorem truncBoundedExponents_mul (n : ℕ) {N : ℕ} {f g : MvPowerSeries ℕ R}
    (hf : DegreeLE R N f) (hg : DegreeLE R N g) (hfg : DegreeLE R N (f * g)) :
    truncBoundedExponents R n N (f * g) =
      truncBoundedExponents R n N f * truncBoundedExponents R n N g := by
  classical
  ext d
  rw [coeff_truncBoundedExponents_of_degreeLE R n hfg, MvPolynomial.coeff_mul]
  split_ifs with hs
  · rw [coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h₁ : ∀ i ∈ p.1.support, i < n := fun i hi => hs i (by
      rw [← hp]
      simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at hi ⊢
      omega)
    have h₂ : ∀ i ∈ p.2.support, i < n := fun i hi => hs i (by
      rw [← hp]
      simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at hi ⊢
      omega)
    rw [coeff_truncBoundedExponents_of_degreeLE R n hf,
      coeff_truncBoundedExponents_of_degreeLE R n hg, if_pos h₁, if_pos h₂]
  · push Not at hs
    obtain ⟨i, hi, hin⟩ := hs
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_truncBoundedExponents_of_degreeLE R n hf,
      coeff_truncBoundedExponents_of_degreeLE R n hg]
    rw [← hp, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at hi
    by_cases ha : p.1 i = 0
    · have h₂ : ¬∀ j ∈ p.2.support, j < n := fun h => by
        have := h i (Finsupp.mem_support_iff.2 (by omega))
        omega
      rw [if_neg h₂, mul_zero]
    · have h₁ : ¬∀ j ∈ p.1.support, j < n := fun h => by
        have := h i (Finsupp.mem_support_iff.2 ha)
        omega
      rw [if_neg h₁, zero_mul]

/-- `ps_n(f g) = ps_n(f) ps_n(g)` for series `f` and `g` of bounded degree. -/
theorem principalSpecializationFin_mul (n : ℕ) {f g : MvPowerSeries ℕ R}
    (hf : f ∈ boundedDegree R) (hg : g ∈ boundedDegree R) :
    principalSpecializationFin R n (f * g) =
      principalSpecializationFin R n f * principalSpecializationFin R n g := by
  obtain ⟨L, hL⟩ := (boundedDegree R).mul_mem hf hg
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  set K := max L (max N M)
  have hfK : DegreeLE R K f := hN.mono (le_max_of_le_right (le_max_left _ _))
  have hgK : DegreeLE R K g := hM.mono (le_max_of_le_right (le_max_right _ _))
  have hfgK : DegreeLE R K (f * g) := hL.mono (le_max_left _ _)
  rw [principalSpecializationFin_eq_aeval R n hfgK, principalSpecializationFin_eq_aeval R n hfK,
    principalSpecializationFin_eq_aeval R n hgK, truncBoundedExponents_mul R n hfK hgK hfgK,
    map_mul]

/-- `ps_n(0) = 0`. -/
theorem principalSpecializationFin_zero (n : ℕ) : principalSpecializationFin R n 0 = 0 := by
  simpa using principalSpecializationFin_algebraMap R n 0

/-- `ps_n` as an algebra homomorphism on the series of bounded degree. -/
noncomputable def principalSpecializationFinHom (n : ℕ) : boundedDegree R →ₐ[R] Polynomial R where
  toFun f := principalSpecializationFin R n f
  map_one' := principalSpecializationFin_one R n
  map_mul' f g := principalSpecializationFin_mul R n f.2 g.2
  map_zero' := principalSpecializationFin_zero R n
  map_add' f g := principalSpecializationFin_add R n f.2 g.2
  commutes' r := principalSpecializationFin_algebraMap R n r

/-- The algebra homomorphism `principalSpecializationFinHom R n` evaluates as `ps_n`. -/
@[simp]
theorem principalSpecializationFinHom_apply (n : ℕ) (f : boundedDegree R) :
    principalSpecializationFinHom R n f = principalSpecializationFin R n f :=
  rfl

end EnumerativeCombinatorics
