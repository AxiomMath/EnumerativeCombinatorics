/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic

/-!
# Torus weight spaces and the coefficients of the character

Basic facts about the weight spaces `V_a` of the diagonal torus of `GL(n, ℂ)` in a
representation `φ` (Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2,
p. 442):

* the diagonal matrix `diag(θ_1, …, θ_n)` has eigenvalues `θ_1, …, θ_n`;
* the weight spaces `V_a`, `a ∈ ℤ^n`, are independent;
* the coefficient of `x^a` in the character `char φ` is `dim V_a` when `V` is finite-dimensional;
* the character of a finite direct sum is the sum of the characters.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

section

/-- Diagonal matrices commute. -/
theorem diagGL_mul_comm (θ θ' : Fin n → ℂˣ) : diagGL θ * diagGL θ' = diagGL θ' * diagGL θ := by
  ext : 1
  simp only [Units.val_mul, coe_diagGL, Matrix.diagonal_mul_diagonal, mul_comm]

/-- Membership in a torus weight space. -/
theorem mem_torusWeightSpace_iff (ρ : Representation ℂ (GL (Fin n) ℂ) V) (a : Fin n →₀ ℤ)
    (v : V) : v ∈ torusWeightSpace ρ a ↔ ∀ θ, ρ (diagGL θ) v = monoEval θ a • v := by
  simp [torusWeightSpace, Submodule.mem_iInf]

/-- The value of `x^a` at the point with `2` in coordinate `i` and `1` elsewhere is `2^{a_i}`. -/
theorem monoEval_mulSingle_two (i : Fin n) (a : Fin n →₀ ℤ) :
    monoEval (Pi.mulSingle i (Units.mk0 2 two_ne_zero)) a = (2 : ℂ) ^ a i := by
  simp [monoEval, Pi.mulSingle_apply, Finset.prod_ite_eq', Units.val_zpow_eq_zpow_val]

/-- Distinct exponents give distinct Laurent monomial functions on the torus. -/
theorem monoEval_injective :
    Function.Injective fun (a : Fin n →₀ ℤ) (θ : Fin n → ℂˣ) => monoEval θ a := by
  intro a b h
  ext i
  have h2 := congrFun h (Pi.mulSingle i (Units.mk0 2 two_ne_zero))
  simp only [monoEval_mulSingle_two] at h2
  have h3 : (2 : ℝ) ^ a i = (2 : ℝ) ^ b i := by
    simpa [norm_zpow] using congrArg (‖·‖) h2
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h3

end


/-- The matrix `diag(θ_1, …, θ_n)` has eigenvalues `θ_1, …, θ_n`. -/
theorem areEigenvalues_diagGL {n : ℕ} (θ : Fin n → ℂˣ) :
    AreEigenvalues ((diagGL θ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) θ := by
  rw [AreEigenvalues, coe_diagGL, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  simpa [Multiset.map_map, Function.comp_def] using
    (Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => (θ i : ℂ))).symm

/-- The eigenvalues of the diagonal matrix `diag(t)` are the `t_i`. -/
theorem areEigenvalues_diagonal (t : Fin n → ℂˣ) :
    AreEigenvalues (Matrix.diagonal fun i => (t i : ℂ)) t := by
  rw [AreEigenvalues, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp

/-- The torus weight spaces `V_a`, `a ∈ ℤ^n`, of a representation are independent: they are
contained in the joint generalized eigenspaces of the commuting family `ρ(diag θ)` for the
pairwise distinct eigenvalue functions `θ ↦ θ^a`. -/
theorem iSupIndep_torusWeightSpace {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) ℂ) V) : iSupIndep (torusWeightSpace ρ) := by
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun θ : Fin n → ℂˣ => ρ (diagGL θ)) fun θ θ' μ =>
      Module.End.mapsTo_maxGenEigenspace_of_comm
        (by simp only [Commute, SemiconjBy, ← map_mul, diagGL_mul_comm]) μ
  exact (h.comp monoEval_injective).mono fun a => iInf_mono fun θ =>
    Module.End.eigenspace_le_maxGenEigenspace

/-- In finite dimension only finitely many torus weight spaces are nonzero. -/
theorem finite_support_finrank_torusWeightSpace [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (GL (Fin n) ℂ) V) :
    (Function.support fun a => (finrank ℂ (torusWeightSpace ρ a) : ℂ)).Finite := by
  have := (iSupIndep_torusWeightSpace ρ).fintypeNeBotOfFiniteDimensional
  refine (Set.finite_coe_iff.mp (Finite.of_fintype {a // torusWeightSpace ρ a ≠ ⊥})).subset ?_
  intro a ha h
  apply ha
  simp [show torusWeightSpace ρ a = ⊥ from h]

/-- The coefficient of `x^a` in the character `char φ` of a finite-dimensional representation is
the dimension of the torus weight space `V_a`. -/
theorem coeff_charLaurent {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (GL (Fin n) ℂ) V) (a : Fin n →₀ ℤ) :
    AddMonoidAlgebra.coeff (charLaurent ρ) a = (finrank ℂ (torusWeightSpace ρ a) : ℂ) := by
  rw [charLaurent, dif_pos (finite_support_finrank_torusWeightSpace ρ),
    AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]

section

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- A vector of a direct sum lies in a torus weight space iff each component does. -/
theorem mem_torusWeightSpace_directSum_iff (ρ : ∀ i, Representation ℂ (GL (Fin n) ℂ) (W i))
    (a : Fin n →₀ ℤ) (v : DirectSum ι W) :
    v ∈ torusWeightSpace (Representation.directSum ρ) a ↔
      ∀ i, v i ∈ torusWeightSpace (ρ i) a := by
  simp only [mem_torusWeightSpace_iff, Representation.directSum_apply]
  refine ⟨fun h i θ => ?_, fun h θ => ?_⟩
  · have := DFunLike.congr_fun (h θ) i
    rwa [DirectSum.lmap_apply, DirectSum.smul_apply] at this
  · ext i
    rw [DirectSum.lmap_apply, DirectSum.smul_apply]
    exact h i θ

variable [Fintype ι]

/-- The components of the direct sum element with components `f i` are the `f i`. -/
theorem linearEquivFunOnFintype_symm_apply (f : ∀ i, W i) (i : ι) :
    (DirectSum.linearEquivFunOnFintype ℂ ι W).symm f i = f i := by
  rw [← DirectSum.linearEquivFunOnFintype_apply ℂ ι W, LinearEquiv.apply_symm_apply]

/-- The torus weight space of a direct sum is the product of the components' ones. -/
def torusWeightSpaceDirectSumEquiv (ρ : ∀ i, Representation ℂ (GL (Fin n) ℂ) (W i))
    (a : Fin n →₀ ℤ) :
    torusWeightSpace (Representation.directSum ρ) a ≃ₗ[ℂ] ∀ i, torusWeightSpace (ρ i) a where
  toFun v i := ⟨v.1 i, (mem_torusWeightSpace_directSum_iff ρ a v.1).mp v.2 i⟩
  invFun w := ⟨(DirectSum.linearEquivFunOnFintype ℂ ι W).symm fun i => (w i).1,
    (mem_torusWeightSpace_directSum_iff ρ a _).mpr fun i => by
      rw [linearEquivFunOnFintype_symm_apply]
      exact (w i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext <| DFinsupp.ext fun i => linearEquivFunOnFintype_symm_apply _ i
  right_inv w := funext fun i => Subtype.ext <| linearEquivFunOnFintype_symm_apply _ i

end

/-- The character of a direct sum (p. 442, "an immediate consequence of this definition"): if
`φ = φ_1 ⊕ ⋯ ⊕ φ_m`, then `char φ = char φ_1 + ⋯ + char φ_m`. Stated for any finite family of
finite-dimensional representations; the book takes them rational, which the torus-weight
character `charLaurent` does not need. -/
@[enumerative_combinatorics "lem_7A2_p442_char_direct_sum"]
theorem charLaurent_directSum {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ (GL (Fin n) ℂ) (W i)) :
    charLaurent (Representation.directSum ρ) = ∑ i, charLaurent (ρ i) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_charLaurent,
    (torusWeightSpaceDirectSumEquiv ρ a).finrank_eq, Module.finrank_pi_fintype]
  simp [coeff_charLaurent]

end

end EnumerativeCombinatorics
