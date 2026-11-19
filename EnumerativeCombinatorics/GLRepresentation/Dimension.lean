/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic
public import EnumerativeCombinatorics.GLRepresentation.RationalRepBasis
public import EnumerativeCombinatorics.GLRepresentation.Character.WeightMultiset
public import EnumerativeCombinatorics.PlanePartition.HookContent

/-!
# Dimensions of rational representations of `GL(n, ℂ)` (Appendix 2, p. 444)

The dimension of a rational representation `φ` of `GL(n, ℂ)` is the trace of `φ(1)`, the identity,
and the eigenvalues of the identity matrix are `1, …, 1`; since the character evaluated at the
eigenvalues of `A` is `tr φ(A)`, `dim φ = (char φ)(1^n)` ((A2.155)). For a polynomial
representation with character `s_λ(x_1, …, x_n)` this gives `dim φ = s_λ(1^n)`.

## Main results

* `EnumerativeCombinatorics.finrank_eq_laurentEval_one_charLaurent`: (A2.155).
* `EnumerativeCombinatorics.finrank_eq_evalOnes_schurFun`: `dim φ^λ = s_λ(1^n)`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Appendix 2 to Chapter 7, p. 444.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

variable {n : ℕ}

/-- The eigenvalues of the identity matrix are `1, …, 1`. -/
theorem areEigenvalues_one : AreEigenvalues (1 : Matrix (Fin n) (Fin n) ℂ) (fun _ => 1) := by
  have h : (1 : Matrix (Fin n) (Fin n) ℂ).charpoly = (Polynomial.X - Polynomial.C 1) ^ n := by
    rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal]
    simp
  rw [AreEigenvalues, h, Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.map_const',
    Finset.card_val, Finset.card_univ, Fintype.card_fin, Multiset.nsmul_singleton]
  simp

/-- (A2.155), p. 444: for a polynomial (or rational) representation `φ` of `GL(n, ℂ)`,
`dim φ = (char φ)(1^n)`, the character evaluated at `x_1 = ⋯ = x_n = 1`. Stated for rational
representations, which include the polynomial ones. -/
@[enumerative_combinatorics "lem_7A2_p444_eqA2_155"]
theorem finrank_eq_laurentEval_one_charLaurent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (GL (Fin n) ℂ) V) (hρ : IsRationalRep ρ) :
    (finrank ℂ V : ℂ) = laurentEval (fun _ => 1) (charLaurent ρ) := by
  have hθ : AreEigenvalues ((1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) (fun _ => 1) := by
    simpa using areEigenvalues_one
  rw [laurentEval_charLaurent_eq_trace hρ hθ, map_one, LinearMap.trace_one]

/-- Evaluating the Laurent polynomial of a polynomial at `1^n` is evaluating the polynomial
at `1^n`. -/
theorem laurentEval_one_toLaurentMv (p : MvPolynomial (Fin n) ℂ) :
    laurentEval (fun _ => 1) (toLaurentMv n p) = MvPolynomial.eval (fun _ => 1) p := by
  have : (laurentEval (fun _ => 1)).comp (toLaurentMv n) = MvPolynomial.aeval (fun _ => 1) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    change laurentEval _ (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1)) = 1
    rw [AddMonoidAlgebra.mapDomain_single]
    simp [laurentEval, monoEvalHom, monoEval]
  exact congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ => φ p) this

/-- The Schur polynomial over `ℂ` is the image of the Schur polynomial over `ℚ`. -/
theorem map_schurPoly_rat_complex (lam : YoungDiagram) :
    MvPolynomial.map (algebraMap ℚ ℂ) (schurPoly ℚ n lam) = schurPoly ℂ n lam := by
  ext e
  rw [MvPolynomial.coeff_map, ← MvPolynomial.coeff_coe, ← MvPolynomial.coeff_coe,
    coe_schurPoly, coe_schurPoly]
  simp only [restrictVars, MvPowerSeries.coeff_killCompl]
  change algebraMap ℚ ℂ ((kostka lam _ : ℕ) : ℚ) = ((kostka lam _ : ℕ) : ℂ)
  simp

/-- `s_λ(1^n)` is the evaluation of the Schur polynomial `s_λ(x_1, …, x_n)` at `1^n`. -/
theorem evalOnes_schurFun_eq_eval_schurPoly (lam : YoungDiagram) :
    evalOnes ℚ n (schurFun ℚ lam) = MvPolynomial.eval (fun _ => 1) (schurPoly ℚ n lam) := by
  rw [evalOnes, principalSpecializationFin_eq_aeval_of_coe_eq (coe_schurPoly ℚ n lam),
    ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
    ← MvPolynomial.coe_aeval_eq_eval]
  simp

-- The hypothesis `hlam` (the book's setting) is not needed by the proof; the statement keeps it.
set_option linter.unusedVariables false in
/-- p. 444, after (A2.155): "Thus in particular `s_λ(1^n) = dim φ^λ`" (printed
"`dim char φ^λ`", a misprint for `dim φ^λ`). Here `φ^λ` is any polynomial representation `X` of
`GL(n, ℂ)` with `char X = s_λ(x_1, …, x_n)`, `ℓ(λ) ≤ n`; irreducibility is not needed. The right
side is Chapter 7's `s_λ(1^n)`, the evaluation of the Schur function at `n` ones. -/
@[enumerative_combinatorics "lem_7A2_p444_dim_schur"]
theorem finrank_eq_evalOnes_schurFun {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (lam : YoungDiagram) (hlam : lam.colLen 0 ≤ n)
    (X : Representation ℂ (GL (Fin n) ℂ) V) (hX : IsPolynomialRep X)
    (hchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam)) :
    (finrank ℂ V : ℚ) = evalOnes ℚ n (schurFun ℚ lam) := by
  -- The bound `ℓ(λ) ≤ n` is not needed: the character hypothesis carries the information.
  apply (algebraMap ℚ ℂ).injective
  rw [map_natCast, finrank_eq_laurentEval_one_charLaurent X (isRationalRep_of_isPolynomialRep hX),
    hchar, laurentEval_one_toLaurentMv, evalOnes_schurFun_eq_eval_schurPoly,
    ← map_schurPoly_rat_complex, MvPolynomial.eval_map]
  change _ = algebraMap ℚ ℂ (MvPolynomial.eval₂ (RingHom.id ℚ) _ _)
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  funext i
  simp

end

end EnumerativeCombinatorics
