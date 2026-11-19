/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Character.TorusWeightSpace

/-!
# The character under equivalence, determinant twists and permutations

Three properties of the character `charLaurent φ` of a representation `φ` of `GL(n, ℂ)`, from
Appendix 2 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 442:

* equivalent representations have the same character;
* `char(det^m ⊗ φ) = (x_1 ⋯ x_n)^m char φ`;
* the character is a symmetric Laurent polynomial.

Each is proved by comparing the weight spaces `V_a` of the diagonal torus: an equivalence maps
`V_a` onto `V'_a`; the twist by `det^m` shifts every weight by `(m, …, m)`; and a permutation
matrix `P_σ`, which conjugates `diag(θ)` to `diag(θ ∘ σ)`, maps `V_a` onto `V_{a ∘ σ⁻¹}`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Module

noncomputable section

variable {n : ℕ}

section

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An injective linear map sending a submodule `p` into a submodule `q` of a finite-dimensional
space gives `dim p ≤ dim q`. -/
theorem finrank_le_of_injective_of_mapsTo [FiniteDimensional ℂ W] {p : Submodule ℂ V}
    {q : Submodule ℂ W} (T : V →ₗ[ℂ] W) (hT : Function.Injective T)
    (hpq : ∀ v ∈ p, T v ∈ q) : finrank ℂ p ≤ finrank ℂ q := by
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (T.domRestrict p).codRestrict q fun v => hpq v v.2) ?_
  intro x y hxy
  exact Subtype.ext (hT (congrArg Subtype.val hxy))

/-- The determinant of `diag(θ)` is `θ_1 ⋯ θ_n`. -/
theorem det_diagGL (θ : Fin n → ℂˣ) : Matrix.GeneralLinearGroup.det (diagGL θ) = ∏ i, θ i := by
  ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, diagGL, Matrix.det_diagonal]

/-- An equivalence `ρ ≃ ρ'` maps the weight space `V_a` of `ρ` into that of `ρ'`. -/
theorem mem_torusWeightSpace_of_equiv {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {ρ' : Representation ℂ (GL (Fin n) ℂ) W} (e : ρ.Equiv ρ') {a : Fin n →₀ ℤ} {v : V}
    (hv : v ∈ torusWeightSpace ρ a) : e v ∈ torusWeightSpace ρ' a := by
  rw [mem_torusWeightSpace_iff] at hv ⊢
  intro θ
  have h := e.toIntertwiningMap.isIntertwining ρ ρ' (diagGL θ) v
  simp only [Representation.Equiv.coe_toIntertwiningMap] at h
  rw [← h, hv θ, map_smul]

/-- An equivalence preserves the dimensions of the torus weight spaces. -/
theorem finrank_torusWeightSpace_le_of_equiv [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {ρ' : Representation ℂ (GL (Fin n) ℂ) W}
    (e : ρ.Equiv ρ') (a : Fin n →₀ ℤ) :
    finrank ℂ (torusWeightSpace ρ a) ≤ finrank ℂ (torusWeightSpace ρ' a) :=
  finrank_le_of_injective_of_mapsTo (e.toLinearEquiv : V →ₗ[ℂ] W) e.toLinearEquiv.injective
    fun _ hv => mem_torusWeightSpace_of_equiv e hv

/-- The constant weight `(m, …, m)`. -/
abbrev constWeight (n : ℕ) (m : ℤ) : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm fun _ => m

/-- `θ^{a + (m, …, m)} = θ^a (θ_1 ⋯ θ_n)^m`. -/
theorem monoEval_add_constWeight (θ : Fin n → ℂˣ) (a : Fin n →₀ ℤ) (m : ℤ) :
    monoEval θ (a + constWeight n m) = monoEval θ a * (((∏ i, θ i) ^ m : ℂˣ) : ℂ) := by
  simp [monoEval, zpow_add, Finset.prod_mul_distrib, Finset.prod_zpow]

/-- The weight space of weight `a + (m, …, m)` of `det^m ⊗ φ` is the weight space of weight `a`
of `φ`. -/
theorem torusWeightSpace_detTwist (ρ : Representation ℂ (GL (Fin n) ℂ) V) (m : ℤ)
    (a : Fin n →₀ ℤ) :
    torusWeightSpace (detTwist ρ m) (a + constWeight n m) = torusWeightSpace ρ a := by
  ext v
  simp only [mem_torusWeightSpace_iff, monoEval_add_constWeight]
  refine forall_congr' fun θ => ?_
  have hu : (((∏ i, θ i) ^ m : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  change ((Matrix.GeneralLinearGroup.det (diagGL θ) ^ m : ℂˣ) : ℂ) • ρ (diagGL θ) v = _ ↔ _
  rw [det_diagGL, mul_comm, mul_smul]
  exact (smul_right_injective V hu).eq_iff

/-- The permutation matrix of `τ⁻¹` in `GL(n, ℂ)`, which conjugates `diag(θ ∘ τ)` to
`diag(θ)`. -/
def permGL (τ : Equiv.Perm (Fin n)) : GL (Fin n) ℂ where
  val := τ.symm.toPEquiv.toMatrix
  inv := τ.toPEquiv.toMatrix
  val_inv := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  inv_val := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

/-- `diag(θ) P = P diag(θ ∘ τ)` for the permutation matrix `P = permGL τ`. -/
theorem diagGL_mul_permGL (θ : Fin n → ℂˣ) (τ : Equiv.Perm (Fin n)) :
    diagGL θ * permGL τ = permGL τ * diagGL (θ ∘ τ) := by
  have hd : ∀ θ : Fin n → ℂˣ, ((diagGL θ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal fun i => (θ i : ℂ) := fun _ => rfl
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, hd, hd]
  change Matrix.diagonal _ * (τ.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ) =
    (τ.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.diagonal_apply, Equiv.eq_symm_apply, eq_comm]

/-- `θ^{a ∘ τ⁻¹} = (θ ∘ τ)^a`. -/
theorem monoEval_domCongr (θ : Fin n → ℂˣ) (τ : Equiv.Perm (Fin n)) (a : Fin n →₀ ℤ) :
    monoEval θ (Finsupp.domCongr τ a) = monoEval (θ ∘ τ) a := by
  simp only [monoEval, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Function.comp_apply]
  congr 1
  exact (Equiv.prod_comp τ fun j => θ j ^ a (τ.symm j)).symm.trans (by simp)

/-- The operators of a group representation are injective. -/
theorem representation_apply_injective (ρ : Representation ℂ (GL (Fin n) ℂ) V) (g : GL (Fin n) ℂ) :
    Function.Injective (ρ g) := by
  refine Function.LeftInverse.injective (g := ρ g⁻¹) fun v => ?_
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- A permutation matrix maps the weight space `V_a` into `V_{a ∘ τ⁻¹}`, so
`dim V_a ≤ dim V_{a ∘ τ⁻¹}`. -/
theorem finrank_torusWeightSpace_le_domCongr [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (GL (Fin n) ℂ) V) (τ : Equiv.Perm (Fin n)) (a : Fin n →₀ ℤ) :
    finrank ℂ (torusWeightSpace ρ a) ≤
      finrank ℂ (torusWeightSpace ρ (Finsupp.domCongr τ a)) := by
  refine finrank_le_of_injective_of_mapsTo (ρ (permGL τ)) (representation_apply_injective ρ _)
    fun v hv => ?_
  rw [mem_torusWeightSpace_iff] at hv ⊢
  intro θ
  rw [← Module.End.mul_apply, ← map_mul, diagGL_mul_permGL, map_mul, Module.End.mul_apply,
    hv, map_smul, monoEval_domCongr]

end

-- The hypothesis `hρ` (the book's setting) is not needed by the proof; the statement keeps it.
set_option linter.unusedVariables false in
/-- The character of a rational representation of `GL(n, ℂ)` is a symmetric Laurent polynomial. -/
@[enumerative_combinatorics "lem_7A2_p442_char_symmetric"]
theorem isSymmetricLaurent_charLaurent
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) :
    IsSymmetricLaurent (charLaurent ρ) := by
  intro σ
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  rw [AddMonoidAlgebra.coeff_domCongr, coeff_charLaurent, coeff_charLaurent]
  congr 1
  refine le_antisymm ?_ ?_
  · have h := finrank_torusWeightSpace_le_domCongr ρ σ ((Finsupp.domCongr σ).symm b)
    rwa [AddEquiv.apply_symm_apply] at h
  · rw [Finsupp.domCongr_symm]
    exact finrank_torusWeightSpace_le_domCongr ρ σ.symm b

/-- The character of a determinant twist: `char(det^m ⊗ φ) = (x_1 ⋯ x_n)^m char φ` for every
representation `φ` of `GL(n, ℂ)` and `m ∈ ℤ`. The Laurent monomial `(x_1 ⋯ x_n)^m` is `x^a` with
`a = (m, …, m)`. -/
@[enumerative_combinatorics "lem_7A2_p442_char_det_twist"]
theorem charLaurent_detTwist
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (GL (Fin n) ℂ) V) (m : ℤ) :
    charLaurent (detTwist ρ m) =
      AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm fun _ => m) (1 : ℂ) *
        charLaurent ρ := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  obtain ⟨a, rfl⟩ : ∃ a, b = a + constWeight n m := ⟨b - constWeight n m, by simp⟩
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, add_comm a, neg_add_cancel_left,
    coeff_charLaurent, coeff_charLaurent, add_comm, torusWeightSpace_detTwist]

/-- Equivalent representations `φ`, `φ'` of `GL(n, ℂ)` have the same character. -/
@[enumerative_combinatorics "lem_7A2_p442_char_eq_of_equiv"]
theorem charLaurent_eq_of_nonempty_equiv
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {ρ' : Representation ℂ (GL (Fin n) ℂ) V'}
    (h : Nonempty (ρ.Equiv ρ')) : charLaurent ρ = charLaurent ρ' := by
  obtain ⟨e⟩ := h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  rw [coeff_charLaurent, coeff_charLaurent,
    le_antisymm (finrank_torusWeightSpace_le_of_equiv e a)
      (finrank_torusWeightSpace_le_of_equiv e.symm a)]

end

end EnumerativeCombinatorics
