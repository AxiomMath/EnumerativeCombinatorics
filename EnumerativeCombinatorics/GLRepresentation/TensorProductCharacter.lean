/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic
public import EnumerativeCombinatorics.GLRepresentation.RationalRepBasis
public import EnumerativeCombinatorics.GLRepresentation.Character.WeightMultiset

/-!
# The character of a tensor product of representations of `GL(n, ℂ)`

For rational representations `φ, φ'` of `GL(n, ℂ)`, the character of the tensor product is the
product of the characters (Stanley, *Enumerative Combinatorics* Vol. 2, p. 446):
`char(φ ⊗ φ') = char φ · char φ'`.

The proof evaluates both sides at an arbitrary point `θ ∈ (ℂ*)^n`. The value of a character at
`θ` is the trace of the image of `diag(θ_1, …, θ_n)`, and the trace of a tensor product of linear
maps is the product of the traces; a Laurent polynomial vanishing on all of `(ℂ*)^n` is zero
(Dedekind's independence of characters).

## Main results

* `EnumerativeCombinatorics.isRationalRep_tprod`: the tensor product of two rational
  representations is rational.
* `EnumerativeCombinatorics.eq_of_laurentEval_eq`: a Laurent polynomial is determined by its
  values on `(ℂ*)^n`.
* `EnumerativeCombinatorics.charLaurent_tprod`: `char(φ ⊗ φ') = char φ · char φ'`.

## References

* [R. Stanley, *Enumerative Combinatorics*, Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module TensorProduct

noncomputable section

variable {n : ℕ}

/-! ## Rational functions on `GL(n, ℂ)` -/

/-- A function on `GL(n, ℂ)` is rational if it is a rational function `p/q` of the matrix entries,
with `q` nonvanishing on `GL(n, ℂ)`. -/
def IsRatFn (F : GL (Fin n) ℂ → ℂ) : Prop :=
  ∃ p q : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ g : GL (Fin n) ℂ, eval (glEntries g) q ≠ 0 ∧ F g * eval (glEntries g) q = eval (glEntries g) p

/-- A constant function on `GL(n, ℂ)` is rational. -/
theorem IsRatFn.const (c : ℂ) : IsRatFn (n := n) fun _ => c :=
  ⟨C c, 1, fun g => by simp⟩

/-- The sum of two rational functions on `GL(n, ℂ)` is rational. -/
theorem IsRatFn.add {F G : GL (Fin n) ℂ → ℂ} (hF : IsRatFn F) (hG : IsRatFn G) :
    IsRatFn fun g => F g + G g := by
  obtain ⟨p, q, hpq⟩ := hF
  obtain ⟨p', q', hpq'⟩ := hG
  refine ⟨p * q' + p' * q, q * q', fun g => ?_⟩
  obtain ⟨hq, h⟩ := hpq g
  obtain ⟨hq', h'⟩ := hpq' g
  refine ⟨by simp [hq, hq'], ?_⟩
  simp only [map_mul, map_add, ← h, ← h']
  ring

/-- The product of two rational functions on `GL(n, ℂ)` is rational. -/
theorem IsRatFn.mul {F G : GL (Fin n) ℂ → ℂ} (hF : IsRatFn F) (hG : IsRatFn G) :
    IsRatFn fun g => F g * G g := by
  obtain ⟨p, q, hpq⟩ := hF
  obtain ⟨p', q', hpq'⟩ := hG
  refine ⟨p * p', q * q', fun g => ?_⟩
  obtain ⟨hq, h⟩ := hpq g
  obtain ⟨hq', h'⟩ := hpq' g
  refine ⟨by simp [hq, hq'], ?_⟩
  simp only [map_mul, ← h, ← h']
  ring

/-- A finite sum of rational functions on `GL(n, ℂ)` is rational. -/
theorem IsRatFn.sum {ι : Type*} (s : Finset ι) {F : ι → GL (Fin n) ℂ → ℂ}
    (hF : ∀ i ∈ s, IsRatFn (F i)) : IsRatFn fun g => ∑ i ∈ s, F i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRatFn.const (n := n) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-! ## Rationality of a tensor product -/

/-- The tensor product of two rational representations of `GL(n, ℂ)` is rational. -/
theorem isRationalRep_tprod {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {σ : Representation ℂ (GL (Fin n) ℂ) W}
    (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ) : IsRationalRep (ρ.tprod σ) := by
  intro x f
  suffices IsRatFn fun g => f (ρ.tprod σ g x) from this
  let b := Module.finBasis ℂ V
  let b' := Module.finBasis ℂ W
  induction x using TensorProduct.induction_on with
  | zero => simpa using IsRatFn.const (n := n) 0
  | add x y hx hy => simpa only [map_add] using hx.add hy
  | tmul v w =>
    have key : ∀ g, f (ρ.tprod σ g (v ⊗ₜ w)) = ∑ i, ∑ j,
        (b.coord i (ρ g v) * b'.coord j (σ g w)) * f (b i ⊗ₜ b' j) := by
      intro g
      rw [Representation.tprod_apply, map_tmul]
      conv_lhs => rw [← b.sum_repr (ρ g v), ← b'.sum_repr (σ g w)]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
        map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
      exact Finset.sum_comm
    simp only [key]
    exact IsRatFn.sum _ fun i _ => IsRatFn.sum _ fun j _ =>
      (IsRatFn.mul (hρ v (b.coord i)) (hσ w (b'.coord j))).mul (IsRatFn.const _)

/-! ## Laurent polynomials are determined by their values on the torus -/

/-- A Laurent polynomial in `x_1, …, x_n` vanishing at every point of `(ℂ*)^n` is zero. -/
theorem eq_zero_of_laurentEval_eq_zero {χ : LaurentMv n}
    (h : ∀ θ : Fin n → ℂˣ, laurentEval θ χ = 0) : χ = 0 := by
  have hli := (linearIndependent_monoidHom (Fin n → ℂˣ) ℂ).comp _ monoChar_injective
  rw [linearIndependent_iff'] at hli
  have hz := hli χ.coeff.support χ.coeff (by
    funext θ
    simpa [Finset.sum_apply, monoChar, laurentEval_eq_sum] using h θ)
  apply AddMonoidAlgebra.ext
  ext a
  by_cases ha : a ∈ χ.coeff.support
  · simpa using hz a ha
  · simpa using ha

/-- A Laurent polynomial in `x_1, …, x_n` is determined by its values on `(ℂ*)^n`. -/
theorem eq_of_laurentEval_eq {χ χ' : LaurentMv n}
    (h : ∀ θ : Fin n → ℂˣ, laurentEval θ χ = laurentEval θ χ') : χ = χ' :=
  sub_eq_zero.mp (eq_zero_of_laurentEval_eq_zero fun θ => by simp [h θ])

/-! ## The character of a tensor product -/

/-- The character of a tensor product is the product of the characters (p. 446):
`char(φ ⊗ φ') = char φ · char φ'`. The book takes `φ, φ'` polynomial; this is stated for
rational ones, which is more general. Some such hypothesis is needed for the torus character
`charLaurent`: for `φ(A) = [[1, log |det A|], [0, 1]]` on `ℂ²` (p. 441's non-rational example) the
only nonzero weight space is `V_0 = ℂ e_1`, so `char φ = 1`, while `φ ⊗ φ` has the
two-dimensional `V_0 = ⟨e_1 ⊗ e_1, e_1 ⊗ e_2 - e_2 ⊗ e_1⟩`, so `char(φ ⊗ φ) = 2 ≠ 1 · 1`. -/
@[enumerative_combinatorics "lem_7A2_p446_char_tensor"]
theorem charLaurent_tprod {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {σ : Representation ℂ (GL (Fin n) ℂ) W}
    (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ) :
    charLaurent (ρ.tprod σ) = charLaurent ρ * charLaurent σ := by
  refine eq_of_laurentEval_eq fun θ => ?_
  have hθ := areEigenvalues_diagGL θ
  rw [map_mul, laurentEval_charLaurent_eq_trace (isRationalRep_tprod hρ hσ) hθ,
    laurentEval_charLaurent_eq_trace hρ hθ, laurentEval_charLaurent_eq_trace hσ hθ,
    Representation.tprod_apply, LinearMap.trace_tensorProduct']

end

end EnumerativeCombinatorics
