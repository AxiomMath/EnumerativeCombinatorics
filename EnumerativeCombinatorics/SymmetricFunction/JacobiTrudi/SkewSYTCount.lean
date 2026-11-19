/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.JacobiTrudi
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Exponential
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic

/-!
# Counting standard skew tableaux (Section 7.16)

The number `f^{λ/μ}` of standard Young tableaux of a skew shape (Stanley, *Enumerative
Combinatorics* Vol. 2, Section 7.16, p. 344), read off the exponential specialization.

Lemmas for the end of Section 7.16 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge,
1999), p. 344, whose results are in this file.
On `Λ` the exponential specialization `ex(f)` is a polynomial in `t`, and `ex_1(f)` is its value at
`t = 1`, the sum of its coefficients. Hence `ex_1` is a ring homomorphism `Λ → ℚ`. For `f`
homogeneous of degree `N`, Proposition 7.8.4 gives `ex_1(f) = [x_1 ⋯ x_N] f / N!`; for
`f = s_{λ/μ}` the coefficient is `K_{λ/μ, 1^N} = f^{λ/μ}`, and for `f = h_k` it is `1`. Applying
`ex_1` to the Jacobi-Trudi determinant (7.68) gives (7.71).

The end of Section 7.16 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 344:
the value `ex_1(s_{λ/μ}) = f^{λ/μ}/N!` of the exponential specialization at `t = 1` on a skew
Schur function, `N = |λ/μ|`, and Corollary 7.16.3, the determinant formula (7.71)
`f^{λ/μ} = N! det(1/(λ_i - μ_j - i + j)!)_{i,j=1}^n` for `ℓ(λ) ≤ n`, with `1/k! = 0` for `k < 0`.

`ex_1` (`ex1`) and `1/k!` for an integer `k` (`invFactInt`) are in
`EnumerativeCombinatorics.Definitions`; `f^{λ/μ}` (`numSkewSYT`) and `s_{λ/μ}`
(`skewSchurFun`) are in `EnumerativeCombinatorics.Definitions`.

## Main definitions

* `ex1`: `ex_1(f) = ex(f)|_{t = 1}`, the exponential specialization at `t = 1` (p. 344).

* `ex1RingHom`: `ex_1` as a ring homomorphism on `Λ_ℚ`.

## Main results

* `ex1_eq_coeff_onesExp_div_factorial`: `ex_1(f) = [x_1 ⋯ x_n] f / n!` for `f ∈ Λⁿ_ℚ`.
* `ex1_hsymmInt`: `ex_1(h_k) = 1/k!`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

noncomputable section

/-- `ex_1(f) = ex(f)|_{t = 1}` (p. 344), the value at `t = 1` of the exponential specialization
`ex(f)` (p. 304); it is the book's number when `ex(f)` is a polynomial in `t`, and `0` by the
convention of `∑ᶠ` otherwise. -/
@[enumerative_combinatorics "def_7_16_p344_ex1"]
def ex1 (f : MvPowerSeries ℕ ℚ) : ℚ :=
  ∑ᶠ N : ℕ, PowerSeries.coeff N (expSpecialization f)

end

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries

noncomputable section

/-- The sum of the coefficients of a polynomial, read as a power series, is its value at `1`. -/
theorem finsum_coeff_coe_eq_eval_one (P : Polynomial ℚ) :
    ∑ᶠ N : ℕ, PowerSeries.coeff N (P : PowerSeries ℚ) = P.eval 1 := by
  simp only [Polynomial.coeff_coe]
  rw [finsum_eq_sum_of_support_subset _ (s := P.support) fun n hn => by simpa using hn,
    Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp

/-- If `ex(f)` is the polynomial `P`, then `ex_1(f) = P(1)`. -/
theorem ex1_eq_eval_one {f : MvPowerSeries ℕ ℚ} {P : Polynomial ℚ}
    (h : expSpecialization f = P) : ex1 f = P.eval 1 := by
  rw [ex1, h, finsum_coeff_coe_eq_eval_one]

/-- On `Λ_ℚ`, `ex(f)` is a polynomial `P_f` in `t`. -/
theorem exists_expSpecialization_eq_coe (f : symmetricFunctions ℚ) :
    ∃ P : Polynomial ℚ, expSpecialization (f : MvPowerSeries ℕ ℚ) = P :=
  expSpecialization_spec.2.2.2.2 f f.2

/-- A symmetric function is invariant under every permutation of the variables. -/
theorem mem_permInvariant_of_mem_symmetricFunctions (f : symmetricFunctions ℚ) :
    (f : MvPowerSeries ℕ ℚ) ∈ permInvariant ℚ :=
  (Algebra.mem_inf.mp f.2).1

/-- `ex_1 : Λ_ℚ → ℚ` is a ring homomorphism (p. 344): `ex` is one on `Λ`, with polynomial values,
and evaluation at `t = 1` is one on polynomials. -/
def ex1RingHom : symmetricFunctions ℚ →+* ℚ where
  toFun f := ex1 f
  map_one' := by
    rw [ex1_eq_eval_one (P := 1) (by
      rw [OneMemClass.coe_one, expSpecialization_spec.2.1, Polynomial.coe_one])]
    simp
  map_mul' f g := by
    obtain ⟨P, hP⟩ := exists_expSpecialization_eq_coe f
    obtain ⟨Q, hQ⟩ := exists_expSpecialization_eq_coe g
    have hfg := (expSpecialization_spec.1 f (mem_permInvariant_of_mem_symmetricFunctions f) g
      (mem_permInvariant_of_mem_symmetricFunctions g)).2
    rw [ex1_eq_eval_one hP, ex1_eq_eval_one hQ, Subalgebra.coe_mul,
      ex1_eq_eval_one (P := P * Q) (by rw [hfg, hP, hQ, Polynomial.coe_mul]), Polynomial.eval_mul]
  map_zero' := by
    rw [ex1_eq_eval_one (P := 0) (by
      rw [Polynomial.coe_zero]
      ext m
      simp [expSpecialization, basisCoord])]
    simp
  map_add' f g := by
    obtain ⟨P, hP⟩ := exists_expSpecialization_eq_coe f
    obtain ⟨Q, hQ⟩ := exists_expSpecialization_eq_coe g
    have hfg := (expSpecialization_spec.1 f (mem_permInvariant_of_mem_symmetricFunctions f) g
      (mem_permInvariant_of_mem_symmetricFunctions g)).1
    rw [ex1_eq_eval_one hP, ex1_eq_eval_one hQ, Subalgebra.coe_add,
      ex1_eq_eval_one (P := P + Q) (by rw [hfg, hP, hQ, Polynomial.coe_add]), Polynomial.eval_add]

/-- The ring homomorphism `ex1RingHom` sends `f` to `ex_1(f)`. -/
@[simp]
theorem ex1RingHom_apply (f : symmetricFunctions ℚ) : ex1RingHom f = ex1 f :=
  rfl

/-- For `f ∈ Λⁿ_ℚ`, `ex_1(f) = [x_1 x_2 ⋯ x_n] f / n!` (Proposition 7.8.4, (7.25), at `t = 1`). -/
theorem ex1_eq_coeff_onesExp_div_factorial {n : ℕ} {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctionsDeg ℚ n) :
    ex1 f = coeff (onesExp n) f / (n.factorial : ℚ) := by
  obtain ⟨hΛ, hhom⟩ := Submodule.mem_inf.mp hf
  have hhom' : homogeneousComponent n f = f := (LinearMap.mem_eqLocus.mp hhom).symm
  have hinv : f ∈ permInvariant ℚ := (Algebra.mem_inf.mp hΛ).1
  rw [ex1, expSpecialization_eq hinv]
  simp only [PowerSeries.coeff_mk]
  refine finsum_eq_single _ n fun m hm => ?_
  rw [← hhom', coeff_homogeneousComponent, degree_onesExp, if_neg hm, zero_div]

/-- `ex_1(h_k) = 1/k!`, with `1/k! = 0` for `k < 0` ((7.27) at `t = 1`). -/
theorem ex1_hsymmInt (k : ℤ) : ex1 (hsymmInt ℚ k) = invFactInt k := by
  unfold hsymmInt invFactInt
  split_ifs with hk
  · exact ex1RingHom.map_zero
  · rw [ex1_eq_coeff_onesExp_div_factorial (hsymmFun_mem_symmetricFunctionsDeg ℚ k.toNat)]
    change ((if (onesExp k.toNat).degree = k.toNat then 1 else 0 : ℚ)) / _ = _
    rw [degree_onesExp, if_pos rfl, one_div]

end

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

/-- `ex_1(s_{λ/μ}) = f^{λ/μ}/N!` for `μ ⊆ λ` and `N = |λ/μ|` (p. 344): the exponential
specialization at `t = 1` of a skew Schur function counts the standard tableaux of shape `λ/μ`. -/
@[enumerative_combinatorics "lem_7_16_p344_ex1_skewSchur"]
theorem ex1_skewSchurFun {lam mu : YoungDiagram} (hmu : mu ≤ lam) :
    ex1 (skewSchurFun ℚ lam mu) =
      (numSkewSYT lam mu : ℚ) / ((lam.cells \ mu.cells).card.factorial : ℚ) := by
  rw [ex1_eq_coeff_onesExp_div_factorial (skewSchurFun_mem_symmetricFunctionsDeg ℚ hmu)]
  rfl

/-- **Corollary 7.16.3**, (7.71): for `μ ⊆ λ`, `N = |λ/μ|` and `ℓ(λ) ≤ n`,
`f^{λ/μ} = N! det(1/(λ_i - μ_j - i + j)!)_{i,j=1}^n`, where `1/k! = 0` for `k < 0` (p. 344; the
Lean indices `i, j` are the book's shifted by one, and `λ_{i+1} = lam.rowLen i`). -/
@[enumerative_combinatorics "cor_7_16_3"]
theorem numSkewSYT_eq_factorial_mul_det {n : ℕ} {lam mu : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    (hmu : mu ≤ lam) :
    (numSkewSYT lam mu : ℚ) = ((lam.cells \ mu.cells).card.factorial : ℚ) *
      (Matrix.of fun i j : Fin n =>
        invFactInt ((lam.rowLen i : ℤ) - mu.rowLen j - i + j)).det := by
  -- apply the ring homomorphism `ex_1` to the Jacobi-Trudi determinant (7.68)
  let M : Matrix (Fin n) (Fin n) (symmetricFunctions ℚ) := Matrix.of fun i j =>
    ⟨hsymmInt ℚ ((lam.rowLen i : ℤ) - mu.rowLen j - (i : ℕ) + (j : ℕ)),
      hsymmInt_mem_symmetricFunctions ℚ _⟩
  have hdet : skewSchurFun ℚ lam mu = ((M.det : symmetricFunctions ℚ) : MvPowerSeries ℕ ℚ) := by
    rw [skewSchurFun_eq_det_hsymmInt ℚ lam mu hlam hmu,
      show ((M.det : symmetricFunctions ℚ) : MvPowerSeries ℕ ℚ) =
        (symmetricFunctions ℚ).val.toRingHom M.det from rfl, RingHom.map_det]
    rfl
  rw [mul_comm, ← div_eq_iff (by positivity), ← ex1_skewSchurFun hmu, hdet, ← ex1RingHom_apply,
    RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => ex1_hsymmInt _)

end EnumerativeCombinatorics
