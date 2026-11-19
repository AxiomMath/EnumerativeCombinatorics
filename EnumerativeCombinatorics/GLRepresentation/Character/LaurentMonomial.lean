/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic

/-!
# Laurent monomials and polynomials vanishing on `GL(n, ℂ)`

Two independence facts from Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics*
Vol. 2 (Cambridge, 1999), pp. 440-442: the Laurent monomials `θ ↦ θ^a`, `a ∈ ℤ^n`, are linearly
independent functions on `(ℂ*)^n` (Dedekind's independence of characters), so a Laurent
polynomial is determined by its values on `(ℂ*)^n`; and a polynomial in the matrix entries
vanishing on `GL(n, ℂ)` is zero.

## Main definitions

* `monoChar`: The character `θ ↦ θ^a` of the torus `(ℂ*)^n`.

## Main results

* `eq_zero_of_sum_mul_monoEval_eq_zero`: The Laurent monomials are linearly independent
  functions on `(ℂ*)^n`.
* `laurentMv_eq_of_laurentEval_eq`: A Laurent polynomial is determined by its values on
  `(ℂ*)^n`.
* `eq_zero_of_eval_glEntries_eq_zero`: A polynomial in the matrix entries vanishing on
  `GL(n, ℂ)` is zero.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

variable {n : ℕ}

section

/-- The character `θ ↦ θ^a` of the torus `(ℂ*)^n`, as a monoid homomorphism to `ℂ`. -/
def monoChar (a : Fin n →₀ ℤ) : (Fin n → ℂˣ) →* ℂ where
  toFun θ := monoEval θ a
  map_one' := by simp [monoEval]
  map_mul' θ θ' := by simp [monoEval, mul_zpow, Finset.prod_mul_distrib]

/-- The character `monoChar a` sends `θ` to `θ^a`. -/
@[simp]
theorem monoChar_apply (a : Fin n →₀ ℤ) (θ : Fin n → ℂˣ) : monoChar a θ = monoEval θ a :=
  rfl

/-- Distinct exponents give distinct torus characters. -/
theorem monoChar_injective : Function.Injective (monoChar (n := n)) := by
  intro a b hab
  ext i
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hi := DFunLike.congr_fun hab (Pi.mulSingle i (Units.mk0 2 h2))
  have key : ∀ c : Fin n →₀ ℤ,
      monoChar c (Pi.mulSingle i (Units.mk0 2 h2)) = ((2 : ℝ) ^ c i : ℝ) := by
    intro c
    simp only [monoChar_apply, monoEval]
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.mulSingle_eq_of_ne hj])
      (by simp)]
    simp
  rw [key, key] at hi
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
    (Complex.ofReal_injective hi)

end

/-- Distinct Laurent monomials are linearly independent functions on the torus `(ℂ*)^n`: if
`∑_{a ∈ S} c_a θ^a = 0` for every `θ ∈ (ℂ*)^n`, `S ⊆ ℤ^n` finite, then every `c_a = 0`. This
follows from Dedekind's independence of characters, Mathlib's `linearIndependent_monoidHom`,
applied to the pairwise distinct monoid homomorphisms `θ ↦ θ^a` from `(ℂ*)^n` to `ℂ`. -/
@[enumerative_combinatorics "lem_7A2_p442_laurent_monomial_independence"]
theorem eq_zero_of_sum_mul_monoEval_eq_zero {S : Finset (Fin n →₀ ℤ)} {c : (Fin n →₀ ℤ) → ℂ}
    (h : ∀ θ : Fin n → ℂˣ, ∑ a ∈ S, c a * monoEval θ a = 0) : ∀ a ∈ S, c a = 0 := by
  have hli : LinearIndependent ℂ fun a : Fin n →₀ ℤ => (monoChar a : (Fin n → ℂˣ) → ℂ) :=
    (linearIndependent_monoidHom (Fin n → ℂˣ) ℂ).comp _ monoChar_injective
  refine linearIndependent_iff'.1 hli S c ?_
  ext θ
  simpa using h θ

/-- Laurent polynomials `χ`, `χ'` in `x_1, …, x_n` with `χ(θ) = χ'(θ)` for every
`θ ∈ (ℂ*)^n` are equal. -/
@[enumerative_combinatorics "lem_7A2_p442_laurent_eval_injective"]
theorem laurentMv_eq_of_laurentEval_eq {χ χ' : LaurentMv n}
    (h : ∀ θ : Fin n → ℂˣ, laurentEval θ χ = laurentEval θ χ') : χ = χ' := by
  rw [← sub_eq_zero]
  have h' : ∀ θ : Fin n → ℂˣ, laurentEval θ (χ - χ') = 0 := fun θ => by
    rw [map_sub, h θ, sub_self]
  generalize χ - χ' = ψ at h' ⊢
  have hψ : ∀ a ∈ ψ.coeff.support, ψ.coeff a = 0 := by
    refine eq_zero_of_sum_mul_monoEval_eq_zero fun θ => ?_
    have := h' θ
    rw [laurentEval, AddMonoidAlgebra.lift_apply] at this
    simpa [Finsupp.sum, monoEvalHom] using this
  ext a
  by_cases ha : a ∈ ψ.coeff.support
  · simpa using hψ a ha
  · simpa using ha

/-- A polynomial `q` in the matrix entries `x_{ij}` with `q(A) = 0` for every `A ∈ GL(n, ℂ)` is
the zero polynomial. -/
@[enumerative_combinatorics "lem_7A2_p442_poly_vanish_GL"]
theorem eq_zero_of_eval_glEntries_eq_zero {q : MvPolynomial (Fin n × Fin n) ℂ}
    (hq : ∀ g : GL (Fin n) ℂ, MvPolynomial.eval (glEntries g) q = 0) : q = 0 := by
  have hdet : ∀ x : Fin n × Fin n → ℂ,
      MvPolynomial.eval x (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det =
        (Matrix.of fun i j => x (i, j)).det := by
    intro x
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
  have hmul : q * (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, map_zero, hdet]
    by_cases hx : (Matrix.of fun i j => x (i, j)).det = 0
    · rw [hx, mul_zero]
    · have := hq (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hx)
      rw [show glEntries (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hx) = x from rfl] at this
      rw [this, zero_mul]
  exact (mul_eq_zero.1 hmul).resolve_right (Matrix.det_mvPolynomialX_ne_zero _ _)

end

end EnumerativeCombinatorics
