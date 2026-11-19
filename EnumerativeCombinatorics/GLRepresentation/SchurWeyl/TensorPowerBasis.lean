/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic

/-!
# The standard basis of `V^{⊗k}` and the matrix coefficients of `A^{⊗k}`

For `V = ℂ^n`, the tensor power `V^{⊗k}` has the basis `e_j = e_{j_1} ⊗ ⋯ ⊗ e_{j_k}` indexed by
the maps `j : Fin k → Fin n`. In this basis:

* `A^{⊗k} e_j = ∑_i (∏_r A_{i_r j_r}) e_i` for every `n × n` matrix `A`, so the matrix
  coefficients of `A^{⊗k}` are the monomials `m_{ij} = ∏_r x_{i_r j_r}` in the entries of `A`;
* a permutation `w ∈ 𝔖_k` acts by `P_w e_j = e_{j ∘ w⁻¹}`;
* every homogeneous polynomial of degree `k` in the entries `x_{ij}` is a linear combination of
  the monomials `m_{ij}`, hence of the form `A ↦ ℓ(A^{⊗k})` for a linear form `ℓ` on
  `End(V^{⊗k})`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open MvPolynomial Module

noncomputable section

variable {n k : ℕ}

/-- The basis `e_j = e_{j_1} ⊗ ⋯ ⊗ e_{j_k}`, `j : Fin k → Fin n`, of `V^{⊗k}`, `V = ℂ^n`. -/
def tensorBasis (n k : ℕ) : Basis (Fin k → Fin n) ℂ (TensorPow n k) :=
  Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)

/-- The basis vector `e_j` is the pure tensor `e_{j_1} ⊗ ⋯ ⊗ e_{j_k}`. -/
theorem tensorBasis_apply (j : Fin k → Fin n) :
    tensorBasis n k j = PiTensorProduct.tprod ℂ fun r => (Pi.single (j r) 1 : Fin n → ℂ) := by
  simp [tensorBasis, Basis.piTensorProduct_apply]

/-- The endomorphism `A^{⊗k}` of `V^{⊗k}`, `V = ℂ^n`, for an arbitrary `n × n` matrix `A`. -/
def tensorPowEnd (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Module.End ℂ (TensorPow n k) :=
  PiTensorProduct.map fun _ => Matrix.toLin' A

/-- The diagonal action of `g ∈ GL(n, ℂ)` on `V^{⊗k}` is `g^{⊗k}`. -/
theorem tensorPowRep_eq_tensorPowEnd (g : GL (Fin n) ℂ) :
    tensorPowRep n k g = tensorPowEnd n k (g : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [tensorPowRep, tensorPowEnd, MonoidHom.comp_apply, PiTensorProduct.mapMonoidHom_apply]
  rfl

/-- The monomial `m_{ij} = ∏_r x_{i_r j_r}` in the matrix entries `x_{ab}`. -/
def tensorMonomial (i j : Fin k → Fin n) : MvPolynomial (Fin n × Fin n) ℂ :=
  ∏ r, X (i r, j r)

/-- `A^{⊗k} e_j = ∑_i (∏_r A_{i_r j_r}) e_i`. -/
theorem tensorPowEnd_tensorBasis (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin k → Fin n) :
    tensorPowEnd n k A (tensorBasis n k j) =
      ∑ i : Fin k → Fin n, (∏ r, A (i r) (j r)) • tensorBasis n k i := by
  have hcol : ∀ a : Fin n, Matrix.toLin' A (Pi.single a 1) =
      ∑ b : Fin n, A b a • (Pi.single b 1 : Fin n → ℂ) := by
    intro a
    ext c
    simp [Matrix.toLin'_apply, Finset.sum_apply, Pi.single_apply]
  simp only [tensorPowEnd, tensorBasis_apply, PiTensorProduct.map_tprod, hcol,
    MultilinearMap.map_sum, MultilinearMap.map_smul_univ]

/-- `g^{⊗k} e_j = ∑_i (∏_r g_{i_r j_r}) e_i` for `g ∈ GL(n, ℂ)`. -/
theorem tensorPowRep_tensorBasis (g : GL (Fin n) ℂ) (j : Fin k → Fin n) :
    tensorPowRep n k g (tensorBasis n k j) =
      ∑ i : Fin k → Fin n,
        (∏ r, (g : Matrix (Fin n) (Fin n) ℂ) (i r) (j r)) • tensorBasis n k i := by
  rw [tensorPowRep_eq_tensorPowEnd, tensorPowEnd_tensorBasis]

/-- The `(i, j)` matrix coefficient of `A^{⊗k}` is the monomial `m_{ij}` evaluated at `A`. -/
theorem toMatrix_tensorPowEnd (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin k → Fin n) :
    LinearMap.toMatrix (tensorBasis n k) (tensorBasis n k) (tensorPowEnd n k A) i j =
      eval (fun p => A p.1 p.2) (tensorMonomial i j) := by
  rw [LinearMap.toMatrix_apply, tensorPowEnd_tensorBasis]
  simp [tensorMonomial, map_sum, Finsupp.single_apply]

/-- The `(i, j)` matrix coefficient of `g^{⊗k}`, `g ∈ GL(n, ℂ)`, is the monomial `m_{ij}`
evaluated at the entries of `g`. -/
theorem toMatrix_tensorPowRep (g : GL (Fin n) ℂ) (i j : Fin k → Fin n) :
    LinearMap.toMatrix (tensorBasis n k) (tensorBasis n k) (tensorPowRep n k g) i j =
      eval (glEntries g) (tensorMonomial i j) := by
  rw [tensorPowRep_eq_tensorPowEnd, toMatrix_tensorPowEnd]
  rfl

/-- A permutation `w ∈ 𝔖_k` acts on the basis by `P_w e_j = e_{j ∘ w⁻¹}`. -/
theorem permTensorPowRep_tensorBasis (w : Equiv.Perm (Fin k)) (j : Fin k → Fin n) :
    permTensorPowRep n k w (tensorBasis n k j) = tensorBasis n k (j ∘ ⇑w⁻¹) := by
  simp only [tensorBasis_apply]
  exact PiTensorProduct.reindex_tprod w _

/-- The `i`-th coordinate of `P_w x` is the `(i ∘ w)`-th coordinate of `x`. -/
theorem tensorBasis_repr_permTensorPowRep (w : Equiv.Perm (Fin k)) (x : TensorPow n k)
    (i : Fin k → Fin n) :
    (tensorBasis n k).repr (permTensorPowRep n k w x) i = (tensorBasis n k).repr x (i ∘ ⇑w) := by
  have h : (Finsupp.lapply i ∘ₗ (tensorBasis n k).repr.toLinearMap ∘ₗ permTensorPowRep n k w) =
      Finsupp.lapply (i ∘ ⇑w) ∘ₗ (tensorBasis n k).repr.toLinearMap := by
    refine (tensorBasis n k).ext fun j => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, permTensorPowRep_tensorBasis,
      Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply]
    congr 1
    apply propext
    constructor <;> rintro rfl <;> ext r <;> simp
  exact LinearMap.congr_fun h x

/-- The exponent of `m_{ij}` counts the positions `r` with `(i_r, j_r)` equal to each pair. -/
theorem tensorMonomial_eq_monomial (i j : Fin k → Fin n) :
    tensorMonomial i j = monomial (∑ r, Finsupp.single (i r, j r) 1) 1 := by
  rw [monomial_sum_one]
  rfl

/-- The monomial `m_{ij}` is homogeneous of degree `k`. -/
theorem isHomogeneous_tensorMonomial (i j : Fin k → Fin n) :
    (tensorMonomial i j).IsHomogeneous k := by
  rw [tensorMonomial_eq_monomial]
  apply isHomogeneous_monomial
  simp [map_sum, Finsupp.degree_single]

/-- Every monomial of degree `k` in the matrix entries is some `m_{ij}`. -/
theorem exists_tensorMonomial_eq_monomial (d : Fin n × Fin n →₀ ℕ) (hd : d.degree = k) :
    ∃ i j : Fin k → Fin n, tensorMonomial i j = monomial d 1 := by
  have hcard : Fintype.card (Σ p : Fin n × Fin n, Fin (d p)) = k := by
    simp [Fintype.card_sigma, ← hd, Finsupp.degree_eq_sum]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun r => (e.symm r).1.1, fun r => (e.symm r).1.2, ?_⟩
  rw [tensorMonomial, e.symm.prod_comp (fun s : Σ p : Fin n × Fin n, Fin (d p) => X s.1),
    Fintype.prod_sigma, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp

/-- A homogeneous polynomial `p` of degree `k` in the matrix entries is `A ↦ ℓ(A^{⊗k})` for a
linear form `ℓ` on `End(V^{⊗k})`. -/
theorem exists_dual_tensorPowEnd_eq_eval {p : MvPolynomial (Fin n × Fin n) ℂ}
    (hp : p.IsHomogeneous k) :
    ∃ ℓ : Module.Dual ℂ (Module.End ℂ (TensorPow n k)),
      ∀ A : Matrix (Fin n) (Fin n) ℂ, ℓ (tensorPowEnd n k A) = eval (fun q => A q.1 q.2) p := by
  rw [p.as_sum]
  refine Finset.sum_induction _
    (fun q : MvPolynomial (Fin n × Fin n) ℂ => ∃ ℓ : Module.Dual ℂ (Module.End ℂ (TensorPow n k)),
      ∀ A : Matrix (Fin n) (Fin n) ℂ,
        ℓ (tensorPowEnd n k A) = eval (fun c : Fin n × Fin n => A c.1 c.2) q)
    ?_ ⟨0, by simp⟩ ?_
  · rintro a b ⟨ℓa, ha⟩ ⟨ℓb, hb⟩
    exact ⟨ℓa + ℓb, fun A => by simp [ha, hb]⟩
  · intro d hd
    have hdeg : d.degree = k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hd)
    obtain ⟨i, j, hij⟩ := exists_tensorMonomial_eq_monomial d hdeg
    refine ⟨coeff d p • ((tensorBasis n k).coord i ∘ₗ
      LinearMap.applyₗ (tensorBasis n k j)), fun A => ?_⟩
    have h := toMatrix_tensorPowEnd (k := k) A i j
    rw [hij, LinearMap.toMatrix_apply] at h
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
      Basis.coord_apply, h, smul_eq_mul]
    simp [eval_monomial]

/-- A homogeneous polynomial `p` of degree `k` in the matrix entries is `g ↦ ℓ(g^{⊗k})` on
`GL(n, ℂ)` for a linear form `ℓ` on `End(V^{⊗k})`. -/
theorem exists_dual_tensorPowRep_eq_eval {p : MvPolynomial (Fin n × Fin n) ℂ}
    (hp : p.IsHomogeneous k) :
    ∃ ℓ : Module.Dual ℂ (Module.End ℂ (TensorPow n k)),
      ∀ g : GL (Fin n) ℂ, ℓ (tensorPowRep n k g) = eval (glEntries g) p := by
  obtain ⟨ℓ, hℓ⟩ := exists_dual_tensorPowEnd_eq_eval hp
  exact ⟨ℓ, fun g => by rw [tensorPowRep_eq_tensorPowEnd, hℓ]; rfl⟩

end

end

end EnumerativeCombinatorics
