/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Module.StablyFree.Basic
public import EnumerativeCombinatorics.Attr

/-!
# Eigenvalues of a tensor product of linear maps

If `B : W → W` and `B' : W' → W'` are linear maps of finite-dimensional complex vector spaces
with eigenvalues `θ_1, …, θ_N` and `θ'_1, …, θ'_{N'}` (with multiplicity), then the eigenvalues of
`B ⊗ B'` are the products `θ_i θ'_j` (Stanley, *Enumerative Combinatorics* Vol. 2, p. 446).

The proof triangularizes: over an algebraically closed field every endomorphism of a
finite-dimensional space has a basis in which its matrix is upper triangular. In the tensor
product of two such bases the matrix of `B ⊗ B'` is the Kronecker product of the two matrices,
which is upper triangular for the lexicographic order on the index pairs, with diagonal entries
`θ_i θ'_j`.

## Main results

* `EnumerativeCombinatorics.exists_basis_isUpperTriangular`: triangularization over an
  algebraically closed field.
* `EnumerativeCombinatorics.charpoly_map_roots`: the roots of the characteristic polynomial
  of `TensorProduct.map B B'` are the products of a root for `B` and a root for `B'`.

## Implementation notes

Triangularization is proved by induction on the dimension: an eigenvector `φ` of the dual map
gives an invariant hyperplane `ker φ`, whose triangularizing basis is extended by one vector
outside it.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Appendix 2 to Chapter 7.
-/

@[expose] public section

open Module Polynomial

namespace EnumerativeCombinatorics

section Triangularization

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]

/-- Triangularization: over an algebraically closed field, an endomorphism of a vector space of
dimension `n` has a basis indexed by `Fin n` in which its matrix is upper triangular. -/
theorem exists_basis_isUpperTriangular_of_finrank_eq :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n → ∀ f : Module.End K V,
        ∃ b : Basis (Fin n) K V, (LinearMap.toMatrix b b f).IsUpperTriangular
  | 0, V, _, _, _, hV, f => ⟨finBasisOfFinrankEq K V hV, fun i => i.elim0⟩
  | n + 1, V, _, _, _, hV, f => by
    -- an eigenvector of the dual map gives an invariant hyperplane `H = ker φ`
    have : Nontrivial (Module.Dual K V) :=
      Module.nontrivial_of_finrank_eq_succ (R := K) (by rw [Subspace.dual_finrank_eq, hV])
    obtain ⟨θ, hθ⟩ := Module.End.exists_eigenvalue f.dualMap
    obtain ⟨φ, hφ⟩ := hθ.exists_hasEigenvector
    set H : Submodule K V := LinearMap.ker φ
    have hH : ∀ x ∈ H, f x ∈ H := by
      intro x hx
      have h := congrArg (fun ψ : Module.Dual K V => ψ x) hφ.apply_eq_smul
      simp only [LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul] at h
      simp only [H, LinearMap.mem_ker] at hx ⊢
      rw [h, hx, mul_zero]
    obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
      by_contra! h
      exact hφ.2 (LinearMap.ext h)
    have huH : u ∉ H := hu
    have hrange : finrank K (LinearMap.range φ) = 1 := by
      have : LinearMap.range φ = ⊤ := by
        refine eq_top_iff.2 fun c _ => ⟨(c / φ u) • u, ?_⟩
        simp [div_mul_cancel₀ c hu]
      rw [this, finrank_top, finrank_self]
    have hHn : finrank K H = n := by
      have := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrange, hV] at this
      change finrank K (LinearMap.ker φ) = n
      omega
    obtain ⟨c, hc⟩ := exists_basis_isUpperTriangular_of_finrank_eq n hHn (f.restrict hH)
    -- extend the basis of `H` by `u`
    let v : Fin (n + 1) → V := Fin.snoc (H.subtype ∘ c) u
    have hspan : Submodule.span K (Set.range (H.subtype ∘ c)) = H := by
      rw [Set.range_comp, Submodule.span_image, c.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    have hv : LinearIndependent K v := linearIndependent_finSnoc.2
      ⟨c.linearIndependent.map' _ (Submodule.ker_subtype H), by rwa [hspan]⟩
    let b := basisOfLinearIndependentOfCardEqFinrank hv (by simp [hV])
    have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hv _
    refine ⟨b, fun i j hji => ?_⟩
    rw [LinearMap.toMatrix_apply]
    induction j using Fin.lastCases with
    | last => exact absurd hji (not_lt.2 (Fin.le_last i))
    | cast j =>
      have hfj : f (b j.castSucc) =
          ∑ k, (LinearMap.toMatrix c c (f.restrict hH)) k j • b k.castSucc := by
        have h1 : f (b j.castSucc) = H.subtype (f.restrict hH (c j)) := by
          simp [hb, v, LinearMap.restrict_apply]
        rw [h1, ← c.sum_repr (f.restrict hH (c j)), map_sum]
        simp [hb, v, LinearMap.toMatrix_apply]
      rw [hfj, map_sum]
      simp only [map_smul, b.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      induction i using Fin.lastCases with
      | last => simp [Fin.castSucc_ne_last]
      | cast i =>
        simp only [Fin.castSucc_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact hc (Fin.castSucc_lt_castSucc_iff.1 hji)

/-- Triangularization: over an algebraically closed field, every endomorphism of a
finite-dimensional vector space has a basis in which its matrix is upper triangular. -/
theorem exists_basis_isUpperTriangular [FiniteDimensional K V] (f : Module.End K V) :
    ∃ b : Basis (Fin (finrank K V)) K V, (LinearMap.toMatrix b b f).IsUpperTriangular :=
  exists_basis_isUpperTriangular_of_finrank_eq _ rfl f

end Triangularization

section Kronecker

variable {R : Type*} [CommRing R] {m m' : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]
  [Fintype m'] [DecidableEq m'] [LinearOrder m']

/-- The roots of the characteristic polynomial of an upper triangular matrix are its diagonal
entries. -/
theorem roots_charpoly_of_isUpperTriangular [IsDomain R] {M : Matrix m m R}
    (hM : M.IsUpperTriangular) : M.charpoly.roots = Finset.univ.val.map fun i => M i i := by
  rw [Matrix.charpoly_of_isUpperTriangular _ hM, Finset.prod_eq_multiset_prod,
    ← roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => M i i), Multiset.map_map]
  rfl

omit [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] in
/-- The Kronecker product of two upper triangular matrices is upper triangular for the
lexicographic order on pairs of indices. -/
theorem isUpperTriangular_reindex_toLex_kronecker {M : Matrix m m R} {M' : Matrix m' m' R}
    (hM : M.IsUpperTriangular) (hM' : M'.IsUpperTriangular) :
    (Matrix.reindex toLex toLex (Matrix.kroneckerMap (· * ·) M M')).IsUpperTriangular := by
  intro p q hqp
  change M (ofLex p).1 (ofLex q).1 * M' (ofLex p).2 (ofLex q).2 = 0
  rcases Prod.Lex.lt_iff.1 hqp with h | ⟨-, h⟩
  · exact mul_eq_zero_of_left (hM h) _
  · exact mul_eq_zero_of_right _ (hM' h)

/-- The characteristic polynomial of the Kronecker product of two upper triangular matrices
is `∏ i, ∏ j, (X - M i i * M' j j)`. -/
theorem charpoly_kronecker_of_isUpperTriangular {M : Matrix m m R} {M' : Matrix m' m' R}
    (hM : M.IsUpperTriangular) (hM' : M'.IsUpperTriangular) :
    (Matrix.kroneckerMap (· * ·) M M').charpoly = ∏ i, ∏ j, (X - C (M i i * M' j j)) := by
  rw [← Matrix.charpoly_reindex toLex,
    Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_reindex_toLex_kronecker hM hM')]
  exact (Fintype.prod_equiv toLex (fun q : m × m' => X - C (M q.1 q.1 * M' q.2 q.2)) _
    fun _ => rfl).symm.trans (Fintype.prod_prod_type _)

end Kronecker

/-- If `B : W → W` and `B' : W' → W'` are linear transformations with eigenvalues
`θ_1, …, θ_N` and `θ'_1, …, θ'_{N'}`, then the eigenvalues of `B ⊗ B'` are the numbers
`θ_i θ'_j` (p. 446), with multiplicity: the multiset of roots of the characteristic polynomial
of `B ⊗ B'` is the multiset of products of a root of that of `B` and a root of that of `B'`. -/
@[enumerative_combinatorics "lem_7A2_p446_tensor_eigenvalues"]
theorem charpoly_map_roots {W W' : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W'] (B : W →ₗ[ℂ] W)
    (B' : W' →ₗ[ℂ] W') :
    (LinearMap.charpoly (TensorProduct.map B B')).roots =
      ((LinearMap.charpoly B).roots ×ˢ (LinearMap.charpoly B').roots).map
        fun p => p.1 * p.2 := by
  -- triangularize `B` and `B'`; in the tensor product basis `B ⊗ B'` is the Kronecker product
  obtain ⟨b, hb⟩ := exists_basis_isUpperTriangular B
  obtain ⟨b', hb'⟩ := exists_basis_isUpperTriangular B'
  rw [← LinearMap.charpoly_toMatrix (TensorProduct.map B B') (b.tensorProduct b'),
    TensorProduct.toMatrix_map, charpoly_kronecker_of_isUpperTriangular hb hb',
    ← LinearMap.charpoly_toMatrix B b, ← LinearMap.charpoly_toMatrix B' b',
    roots_charpoly_of_isUpperTriangular hb, roots_charpoly_of_isUpperTriangular hb']
  generalize LinearMap.toMatrix b b B = M
  generalize LinearMap.toMatrix b' b' B' = M'
  refine Eq.trans ?_ (roots_multiset_prod_X_sub_C _)
  congr 1
  simp only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def,
    Multiset.prod_map_product_eq_prod_prod]

end EnumerativeCombinatorics
