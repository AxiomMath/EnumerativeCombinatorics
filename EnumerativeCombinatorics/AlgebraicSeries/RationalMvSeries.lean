/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Rational power series in several variables

A power series `F ∈ K[[x₁, …, x_k]]` that represents a rational function `P/Q` can be written
with a denominator whose constant term is nonzero (EC1, Exercise 4.2(b) of the second edition,
cited as Exercise 4.1(b) on p. 211 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge,
1999)), and `1/(1 - s - t)` is such a series (Example 6.3.2, p. 179).
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {σ K : Type*} [Field K]

open MvPolynomial in
/-- If `F * Q = P` in `K[[x₁, …, x_k]]` with `P`, `Q` polynomials, then for every `n` there is a
polynomial `T` (a truncation of `F`) with `P - Q T` in the `n`-th power of the ideal
`(x₁, …, x_k)`. -/
theorem exists_sub_mul_mem_pow_idealOfVars_of_mul_coe_eq [Finite σ] (n : ℕ)
    {F : MvPowerSeries σ K} {P Q : MvPolynomial σ K} (h : F * (Q : MvPowerSeries σ K) = P) :
    ∃ T : MvPolynomial σ K, P - Q * T ∈ idealOfVars σ K ^ n := by
  classical
  have := Fintype.ofFinite σ
  let N : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n
  refine ⟨MvPowerSeries.trunc' K N F, ?_⟩
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [← MvPolynomial.coeff_coe, ← coeToMvPowerSeries.ringHom_apply, map_sub, map_mul,
    coeToMvPowerSeries.ringHom_apply, coeToMvPowerSeries.ringHom_apply,
    coeToMvPowerSeries.ringHom_apply, ← h, mul_comm (Q : MvPowerSeries σ K), map_sub,
    MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hle : p.1 ≤ N := by
    intro i
    have h1 : p.1 i ≤ x i := by rw [← hp]; simp
    have h2 : x i ≤ Finsupp.degree x := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp [N]; omega
  rw [MvPolynomial.coeff_coe (MvPowerSeries.trunc' K N F), MvPowerSeries.coeff_trunc',
    if_pos hle, sub_self]

open MvPolynomial in
/-- If `F * Q = P` with `Q ≠ 0`, then `F = P'/Q'` for polynomials with `Q'(0, …, 0) ≠ 0`. -/
theorem exists_constantCoeff_ne_zero_of_mul_coe_eq [Finite σ] {F : MvPowerSeries σ K}
    {P Q : MvPolynomial σ K} (hQ : Q ≠ 0) (h : F * (Q : MvPowerSeries σ K) = P) :
    ∃ P' Q' : MvPolynomial σ K, constantCoeff Q' ≠ 0 ∧ F * (Q' : MvPowerSeries σ K) = P' := by
  let I : Ideal (MvPolynomial σ K) := Ideal.span {Q}
  -- The class of `P` modulo `Q` lies in every power of the ideal of the variables.
  have hmem : Ideal.Quotient.mk I P ∈
      (⨅ i : ℕ, idealOfVars σ K ^ i • ⊤ :
        Submodule (MvPolynomial σ K) (MvPolynomial σ K ⧸ I)) := by
    refine Submodule.mem_iInf _ |>.mpr fun n => ?_
    obtain ⟨T, hT⟩ := exists_sub_mul_mem_pow_idealOfVars_of_mul_coe_eq n h
    have : Ideal.Quotient.mk I P = (P - Q * T) • Ideal.Quotient.mk I 1 := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one,
        Ideal.Quotient.eq]
      simpa [I] using Ideal.mul_mem_right T _ (Ideal.mem_span_singleton_self Q)
    rw [this]
    exact Submodule.smul_mem_smul hT Submodule.mem_top
  -- Krull's intersection theorem gives `r ∈ (x₁, …, x_k)` with `r P ≡ P (mod Q)`.
  obtain ⟨⟨r, hr⟩, hrP⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ _).mp hmem
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq,
    Ideal.mem_span_singleton'] at hrP
  obtain ⟨c, hc⟩ := hrP
  have hr0 : constantCoeff r = 0 := by
    rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff'] at hr
    rw [constantCoeff_eq]
    exact hr 0 (by simp)
  refine ⟨-c, 1 - r, by simp [hr0], ?_⟩
  apply mul_right_cancel₀ (by rwa [Ne, coe_eq_zero_iff] : (Q : MvPowerSeries σ K) ≠ 0)
  have := congrArg (coeToMvPowerSeries.ringHom (σ := σ) (R := K)) hc
  rw [← coeToMvPowerSeries.ringHom_apply (1 - r), ← coeToMvPowerSeries.ringHom_apply (-c)]
  simp only [map_mul, map_sub, map_one, map_neg, coeToMvPowerSeries.ringHom_apply] at this ⊢
  rw [← h] at this
  linear_combination this

/-- A power series `F ∈ K[[x₁, …, x_k]]` lies in `K(x₁, …, x_k)` if and only if `F = P/Q` for
polynomials `P`, `Q` with `Q(0, …, 0) ≠ 0` (EC1, Exercise 4.2(b); used on pp. 179 and 211). -/
@[enumerative_combinatorics "lem_6_3_p179_rational_constantCoeff"]
theorem isRationalMvSeries_iff_exists_constantCoeff_ne_zero [Finite σ]
    (F : MvPowerSeries σ K) :
    IsRationalMvSeries F ↔ ∃ P Q : MvPolynomial σ K,
      MvPolynomial.constantCoeff Q ≠ 0 ∧ F * (Q : MvPowerSeries σ K) = P :=
  ⟨fun ⟨_, _, hQ, h⟩ => exists_constantCoeff_ne_zero_of_mul_coe_eq hQ h,
    fun ⟨P, Q, hQ, h⟩ => ⟨P, Q, fun h0 => hQ (by simp [h0]), h⟩⟩

/-- The series `F(s, t) = 1/(1 - s - t)` of Example 6.3.2 is rational: the hypothesis of
Theorem 6.3.3 is satisfiable. -/
@[enumerative_combinatorics "lem_6_3_p179_rational_witness"]
theorem isRationalMvSeries_inv_one_sub_X_sub_X :
    IsRationalMvSeries
      ((1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)⁻¹) := by
  refine ⟨1, 1 - MvPolynomial.X 0 - MvPolynomial.X 1, fun h => ?_, ?_⟩
  · simpa using congrArg MvPolynomial.constantCoeff h
  · have h : ((1 - MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) K) :
        MvPowerSeries (Fin 2) K) = 1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 := by
      simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one]
      simp
    rw [h, MvPowerSeries.inv_mul_cancel] <;> simp

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-! ### Rational series in several variables and the diagonal (Section 6.3) -/

section Diagonal

/-- The `n`-th coefficient of the diagonal of `F` is the coefficient of `x₁ⁿ ⋯ x_mⁿ` in `F`. -/
@[simp]
theorem coeff_diag {σ R : Type*} [CommSemiring R] [Finite σ] (F : MvPowerSeries σ R) (n : ℕ) :
    PowerSeries.coeff n (diag F) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => n) F := by
  simp [diag]

end Diagonal

end EnumerativeCombinatorics
