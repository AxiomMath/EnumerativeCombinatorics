/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic
public import EnumerativeCombinatorics.GLRepresentation.KroneckerEigenvalues
public import EnumerativeCombinatorics.SymmetricFunction.PolyaEnumeration

/-!
# The actions of `GL(V)` and `𝔖_k` on `V^{⊗k}`, and the trace of `w × A`

Let `V = ℂ^n`. The group `GL(V)` acts on the tensor power `V^{⊗k}` diagonally,
`A · (v_1 ⊗ ⋯ ⊗ v_k) = A v_1 ⊗ ⋯ ⊗ A v_k`, and `𝔖_k` acts by permuting the tensor factors. The
two actions commute. If `A` has eigenvalues `θ_1, …, θ_n` and `w ∈ 𝔖_k` has cycle type `ρ(w)`, the
trace of `w × A` on `V^{⊗k}` is the power sum `p_{ρ(w)}(θ_1, …, θ_n)` (Stanley, *Enumerative
Combinatorics* Vol. 2, Appendix 2 to Chapter 7, pp. 444-445).

## Main results

* `EnumerativeCombinatorics.commute_permTensorPowRep_tensorPowRep`: the two actions commute.
* `EnumerativeCombinatorics.trace_reindex_comp_map_eq_prod`: for any endomorphism `f` of a
  finite-dimensional complex vector space `V` and `w ∈ 𝔖_k`, the trace of `w ∘ f^{⊗k}` on `V^{⊗k}`
  is `∏_{p ∈ ρ(w)} ∑_θ θ^p`, the product running over the cycle lengths of `w` (fixed points
  included) and the sum over the roots of the characteristic polynomial of `f`.
* `EnumerativeCombinatorics.trace_permTensorPowRep_comp_tensorPowRep`: the trace of `w × A`
  is `p_{ρ(w)}(θ)`.

## Implementation notes

Instead of decomposing the trace along the cycles of `w`, we triangularize: in a basis `b` of `V`
in which the matrix `M` of `f` is upper triangular, the trace of `w ∘ f^{⊗k}` in the product basis
is `∑_F ∏_j M_{F(j), F(w⁻¹ j)}`, the sum over all `F : Fin k → Fin (dim V)`. A nonzero term has
`F(j) ≤ F(w⁻¹ j)` for every `j`; since both sides have the same sum over `j`, `F ∘ w⁻¹ = F`. So
only the `F` constant on the cycles of `w` contribute, each with `∏_j M_{F(j), F(j)}`, and summing
over these gives `∏_{cycles c} ∑_i M_{ii}^{|c|}`. The diagonal entries `M_{ii}` are the roots of
the characteristic polynomial.

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Appendix 2 to Chapter 7.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open MvPolynomial Module Finset

noncomputable section

/-! ## Functions constant on the cycles of a permutation -/

/-- Summing `∏_a d(F(a))` over the functions `F` constant on the cycles of `w` gives
`∏_{p ∈ ρ(w)} ∑_i d(i)^p`, the product over the cycle lengths of `w`, fixed points included. -/
theorem sum_fixed_prod_eq_prod_partition {α ι R : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [CommSemiring R] (w : Equiv.Perm α) (d : ι → R) :
    ∑ F : {F : α → ι // ∀ s, F (w s) = F s}, ∏ a, d (F.1 a) =
      (w.partition.parts.map fun p => ∑ i, d i ^ p).prod := by
  rw [← (fixedFunEquivPartsFun w ι).sum_comp]
  simp only [fixedFunEquivPartsFun, Equiv.ofBijective_apply]
  have hprod : ∀ g : (permCyclePartition w).parts → ι,
      ∏ a, d (g ⟨_, mem_part_permCyclePartition_self w a⟩) =
        ∏ B : (permCyclePartition w).parts, d (g B) ^ card B.1 := by
    intro g
    have key := prod_biUnion (f := fun a => d (g ⟨_, mem_part_permCyclePartition_self w a⟩))
      (permCyclePartition w).disjoint
    rw [(permCyclePartition w).biUnion_parts] at key
    rw [key, ← Finset.prod_coe_sort (permCyclePartition w).parts]
    refine Finset.prod_congr rfl fun B _ => ?_
    rw [Finset.prod_congr rfl fun x hx => by
      rw [show (⟨_, mem_part_permCyclePartition_self w x⟩ : (permCyclePartition w).parts) = B
        from Subtype.ext ((permCyclePartition w).part_eq_of_mem B.2 hx)]]
    rw [prod_const, id]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (B : (permCyclePartition w).parts) i => d i ^ card B.1),
    parts_partition_eq_map_card_permCyclePartition, Multiset.map_map,
    Finset.prod_coe_sort (permCyclePartition w).parts (fun B => ∑ i, d i ^ card B)]
  rfl

/-! ## The trace of `w ∘ f^{⊗k}` -/

/-- The trace of `w ∘ f^{⊗k}` on `V^{⊗k}`, `w ∈ 𝔖_k` permuting the factors, is
`∏_{p ∈ ρ(w)} ∑_θ θ^p`: the product over the cycle lengths `p` of `w` (fixed points included) of
the sum of the `p`-th powers of the eigenvalues `θ` of `f`, with multiplicity. -/
theorem trace_reindex_comp_map_eq_prod {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (k : ℕ) (w : Equiv.Perm (Fin k)) (f : Module.End ℂ V) :
    LinearMap.trace ℂ (PiTensorProduct ℂ fun _ : Fin k => V)
        ((PiTensorProduct.reindex ℂ (fun _ : Fin k => V) w).toLinearMap ∘ₗ
          PiTensorProduct.map (fun _ => f)) =
      (w.partition.parts.map fun p => (f.charpoly.roots.map (· ^ p)).sum).prod := by
  obtain ⟨b, htri⟩ := exists_basis_isUpperTriangular f
  set M := LinearMap.toMatrix b b f with hMdef
  have hM : ∀ i j, j < i → M i j = 0 := fun i j hij => htri hij
  -- the roots of the characteristic polynomial are the diagonal entries of `M`
  have hroots : f.charpoly.roots = univ.val.map fun i => M i i := by
    rw [← LinearMap.charpoly_toMatrix f b, ← hMdef,
      Matrix.charpoly_of_isUpperTriangular _ htri, Finset.prod_eq_multiset_prod]
    have := Polynomial.roots_multiset_prod_X_sub_C (univ.val.map fun i => M i i)
    rw [Multiset.map_map] at this
    exact this
  let B := Basis.piTensorProduct (fun _ : Fin k => b)
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
  have hterm : ∀ F : Fin k → Fin (finrank ℂ V),
      LinearMap.toMatrix B B ((PiTensorProduct.reindex ℂ (fun _ : Fin k => V) w).toLinearMap ∘ₗ
        PiTensorProduct.map (fun _ => f)) F F = ∏ j, M (F j) (F (w.symm j)) := by
    intro F
    rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
      Basis.piTensorProduct_repr_tprod_apply]
    simp only [hMdef, LinearMap.toMatrix_apply]
  have hzero : ∀ F : Fin k → Fin (finrank ℂ V), ¬ (∀ s, F (w s) = F s) →
      ∏ j, M (F j) (F (w.symm j)) = 0 := by
    intro F hF
    by_contra hne
    have hle : ∀ j, F j ≤ F (w.symm j) := fun j => not_lt.1 fun hlt =>
      hne (Finset.prod_eq_zero (mem_univ j) (hM _ _ hlt))
    have hsum : ∑ j, ((F j : ℕ)) = ∑ j, ((F (w.symm j) : ℕ)) :=
      (Equiv.sum_comp w.symm (fun j => (F j : ℕ))).symm
    have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ => Fin.le_iff_val_le_val.1 (hle j))).1 hsum
    exact hF fun s => Fin.ext (by simpa using heq (w s) (mem_univ _))
  simp_rw [Matrix.diag_apply, hterm]
  calc ∑ F : Fin k → Fin (finrank ℂ V), ∏ j, M (F j) (F (w.symm j))
      = ∑ F : Fin k → Fin (finrank ℂ V),
          if (∀ s, F (w s) = F s) then ∏ j, M (F j) (F j) else 0 := by
        refine Finset.sum_congr rfl fun F _ => ?_
        split_ifs with h
        · refine Finset.prod_congr rfl fun j _ => ?_
          have := h (w.symm j)
          simp only [Equiv.apply_symm_apply] at this
          rw [← this]
        · exact hzero F h
    _ = ∑ F : {F : Fin k → Fin (finrank ℂ V) // ∀ s, F (w s) = F s}, ∏ j, M (F.1 j) (F.1 j) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (fun F => by simp) _
    _ = _ := by
        refine Eq.trans ?_ ((sum_fixed_prod_eq_prod_partition w fun i => M i i).trans ?_)
        · convert rfl
        rw [hroots]
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun p _ => ?_)
        rw [Multiset.map_map, Finset.sum_map_val]
        rfl

/-! ## The targets -/

/-- p. 444: the actions (A2.156) of `GL(V)` and (A2.157) of `𝔖_k` on `V^{⊗k}`, `V = ℂ^n`,
commute, so that `V^{⊗k}` carries an action of `𝔖_k × GL(V)`. -/
@[enumerative_combinatorics "lem_7A2_p444_actions_commute"]
theorem commute_permTensorPowRep_tensorPowRep {n : ℕ} (k : ℕ) (w : Equiv.Perm (Fin k))
    (g : GL (Fin n) ℂ) : Commute (permTensorPowRep n k w) (tensorPowRep n k g) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp [permTensorPowRep, tensorPowRep, Module.End.mul_apply,
    PiTensorProduct.mapMonoidHom_apply, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]

/-- p. 445 ("a straightforward computation shows"): if `w ∈ 𝔖_k` and `A ∈ GL(V)`, `V = ℂ^n`, has
eigenvalues `θ = (θ_1, …, θ_n)`, then the trace of `w × A` acting on `V^{⊗k}` is `p_{ρ(w)}(θ)`,
`ρ(w)` the cycle type of `w` (`Equiv.Perm.partition`, fixed points counted as `1`-cycles). -/
@[enumerative_combinatorics "lem_7A2_p445_trace_tensor_power"]
theorem trace_permTensorPowRep_comp_tensorPowRep {n : ℕ} (k : ℕ) (w : Equiv.Perm (Fin k))
    (g : GL (Fin n) ℂ) (θ : Fin n → ℂˣ) (hθ : AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ) :
    LinearMap.trace ℂ (TensorPow n k) (permTensorPowRep n k w ∘ₗ tensorPowRep n k g) =
      MvPolynomial.eval (fun i => (θ i : ℂ)) (MvPolynomial.psumPart (Fin n) ℂ w.partition) := by
  have h := trace_reindex_comp_map_eq_prod k w (stdRep n g)
  have hchar : (stdRep n g).charpoly = (g : Matrix (Fin n) (Fin n) ℂ).charpoly :=
    Matrix.charpoly_toLin' _
  rw [hchar, ← hθ] at h
  change LinearMap.trace ℂ _ ((PiTensorProduct.reindex ℂ (fun _ : Fin k => (Fin n → ℂ))
    w).toLinearMap ∘ₗ PiTensorProduct.map (fun _ => stdRep n g)) = _
  rw [h, psumPart, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun p _ => ?_
  rw [Multiset.map_map, Finset.sum_map_val]
  simp [psum]

end

end

end EnumerativeCombinatorics
