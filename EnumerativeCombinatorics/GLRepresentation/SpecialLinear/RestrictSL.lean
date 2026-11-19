/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic

/-!
# Basic facts on representations of `SL(n, ℂ)`

Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 445:

* a polynomial representation of `SL(n, ℂ)` is rational;
* the eigenvalues of a matrix of `SL(n, ℂ)` multiply to `1`;
* Theorem A2.5, first sentence: the restriction to `SL(n, ℂ)` of an irreducible polynomial
  representation of `GL(n, ℂ)` is irreducible.

For the last one, every `A ∈ GL(n, ℂ)` is `(αI) B` with `B ∈ SL(n, ℂ)` and `α` an `n`-th root of
`det A`. The operator `X(αI)` commutes with every `X(g)`, so by Schur's lemma it is a scalar, and
every `SL(n, ℂ)`-stable subspace is `GL(n, ℂ)`-stable.

## Main results

* `EnumerativeCombinatorics.isRationalRepSL_of_isPolynomialRepSL`
* `EnumerativeCombinatorics.prod_eq_one_of_areEigenvalues`
* `EnumerativeCombinatorics.isIrreducible_restrictSL`
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

section

variable {n : ℕ}

/-- A polynomial representation of `SL(n, ℂ)` is rational (p. 445, "polynomial (or rational)
representation"). -/
@[enumerative_combinatorics "lem_7A2_p445_polynomial_rational_sl"]
theorem isRationalRepSL_of_isPolynomialRepSL {V : Type*} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V} (hσ : IsPolynomialRepSL σ) :
    IsRationalRepSL σ := by
  intro v f
  obtain ⟨p, hp⟩ := hσ v f
  exact ⟨p, 1, fun g => by simp [hp g]⟩

/-- If `θ_1, …, θ_n` are the eigenvalues of `A ∈ SL(n, ℂ)`, then `θ_1 ⋯ θ_n = 1` (p. 445). -/
@[enumerative_combinatorics "lem_7A2_p445_eigen_prod_one"]
theorem prod_eq_one_of_areEigenvalues (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    {θ : Fin n → ℂˣ} (hθ : AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ) :
    ∏ i, (θ i : ℂ) = 1 := by
  rw [Finset.prod_eq_multiset_prod, hθ, ← Matrix.det_eq_prod_roots_charpoly]
  exact g.2

/-- Every `A ∈ GL(n, ℂ)` is `(αI) B` for some `α ∈ ℂ*` and `B ∈ SL(n, ℂ)`. -/
theorem exists_eq_scalarGL_mul_toGL (A : GL (Fin n) ℂ) :
    ∃ (α : ℂˣ) (B : Matrix.SpecialLinearGroup (Fin n) ℂ),
      A = scalarGL α * Matrix.SpecialLinearGroup.toGL B := by
  obtain ⟨α, hα⟩ : ∃ α : ℂˣ, (α : ℂ) ^ n = (A : Matrix (Fin n) (Fin n) ℂ).det := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, by simp⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (A : Matrix (Fin n) (Fin n) ℂ).det hn
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hz
      exact (Matrix.isUnit_det_of_invertible (A : Matrix (Fin n) (Fin n) ℂ)).ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, hz⟩
  let B : GL (Fin n) ℂ := scalarGL α⁻¹ * A
  have hB : (B : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    simp only [B, scalarGL, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
      RingHom.toMonoidHom_eq_coe, Matrix.det_mul, Matrix.scalar_apply, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hα]
    simp
  refine ⟨α, ⟨B, hB⟩, ?_⟩
  ext : 1
  change (A : Matrix (Fin n) (Fin n) ℂ) = (scalarGL α * (scalarGL α⁻¹ * A) : GL (Fin n) ℂ)
  rw [← mul_assoc, scalarGL, scalarGL, ← map_mul, mul_inv_cancel, map_one, one_mul]

section Subrep

variable {G W : Type*} [Monoid G] [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G W}

/-- The submodule underlying the bottom subrepresentation is `⊥`. -/
@[simp] theorem Subrepresentation.toSubmodule_bot : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := rfl

/-- The submodule underlying the top subrepresentation is `⊤`. -/
@[simp] theorem Subrepresentation.toSubmodule_top : (⊤ : Subrepresentation ρ).toSubmodule = ⊤ := rfl

end Subrep

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Schur's lemma for a central element: if `X` is an irreducible finite-dimensional
representation of `GL(n, ℂ)`, then `X(αI)` is a scalar. -/
theorem exists_eq_smul_one_of_isIrreducible [FiniteDimensional ℂ V]
    (X : Representation ℂ (GL (Fin n) ℂ) V) (hXirr : X.IsIrreducible) (α : ℂˣ) :
    ∃ c : ℂ, X (scalarGL α) = c • (1 : Module.End ℂ V) := by
  have hV : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply hXirr.bot_ne_top
    ext v
    simp [Subsingleton.elim v 0]
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (X (scalarGL α))
  refine ⟨c, ?_⟩
  let E : Subrepresentation X :=
    ⟨Module.End.eigenspace (X (scalarGL α)) c, fun g v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [← Module.End.mul_apply, ← map_mul, scalarGL_mul_comm, map_mul,
        Module.End.mul_apply, hv, map_smul]⟩
  have hE : E ≠ ⊥ := fun h => hc (congrArg Subrepresentation.toSubmodule h)
  have hEtop := (hXirr.eq_bot_or_eq_top E).resolve_left hE
  ext v
  have hv : v ∈ E.toSubmodule := by rw [hEtop]; trivial
  have := Module.End.mem_eigenspace_iff.1 hv
  simpa using this

set_option linter.unusedVariables false in
/-- Theorem A2.5, first sentence (p. 445): for `ℓ(λ) ≤ n`, the restriction of `φ^λ` to
`SL(n, ℂ)` remains irreducible. Here `φ^λ` is any irreducible polynomial representation `X` of
`GL(n, ℂ)` with character `s_λ(x_1, …, x_n)` (it exists and is irreducible by Theorem A2.4 (IV)).
-/
@[enumerative_combinatorics "thm_7A2_5a"]
theorem isIrreducible_restrictSL [FiniteDimensional ℂ V]
    (lam : YoungDiagram) (hlam : lam.colLen 0 ≤ n) (X : Representation ℂ (GL (Fin n) ℂ) V)
    (hX : IsPolynomialRep X) (hXirr : X.IsIrreducible)
    (hXchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam)) :
    (restrictSL X).IsIrreducible := by
  have key (W : Subrepresentation (restrictSL X)) (A : GL (Fin n) ℂ) {v : V}
      (hv : v ∈ W.toSubmodule) : X A v ∈ W.toSubmodule := by
    obtain ⟨α, B, rfl⟩ := exists_eq_scalarGL_mul_toGL A
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_isIrreducible X hXirr α
    rw [map_mul, Module.End.mul_apply, hc]
    exact W.toSubmodule.smul_mem c (W.apply_mem_toSubmodule B hv)
  let lift (W : Subrepresentation (restrictSL X)) : Subrepresentation X :=
    ⟨W.toSubmodule, fun g _ hv => key W g hv⟩
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => hXirr.bot_ne_top ?_⟩, eq_bot_or_eq_top := ?_ }
  · exact Subrepresentation.ext (by simpa using congrArg Subrepresentation.toSubmodule h)
  · intro W
    refine (hXirr.eq_bot_or_eq_top (lift W)).imp (fun h => ?_) (fun h => ?_) <;>
    · exact Subrepresentation.ext (by simpa [lift] using congrArg Subrepresentation.toSubmodule h)

end

end EnumerativeCombinatorics
