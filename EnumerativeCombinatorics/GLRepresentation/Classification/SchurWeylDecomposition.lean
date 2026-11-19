/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Basic
public import EnumerativeCombinatorics.PlanePartition.HookContent
public import EnumerativeCombinatorics.SymmetricGroupCharacter.PowerSumExpansion
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalFinHom
public import EnumerativeCombinatorics.GLRepresentation.Classification.IrreducibleHomogeneous
public import EnumerativeCombinatorics.GLRepresentation.Dimension

/-!
# Eigenvalues of invertible matrices and positivity of `s_λ(1^n)`

Two auxiliary facts used in the classification of polynomial representations of `GL(n, ℂ)`:

* every `A ∈ GL(n, ℂ)` has a list `θ ∈ (ℂ*)^n` of eigenvalues, with multiplicity;
* `s_λ(1^n) > 0` whenever `λ` has at most `n` rows, by the hook-content formula.
-/

@[expose] public section


namespace EnumerativeCombinatorics

section

open Finset

/-- Every `A ∈ GL(n, ℂ)` has a list `θ ∈ (ℂ*)^n` of eigenvalues with multiplicity. -/
theorem exists_areEigenvalues {n : ℕ} (g : GL (Fin n) ℂ) :
    ∃ θ : Fin n → ℂˣ, AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ := by
  set A : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ)
  set s := A.charpoly.roots
  have hcard : s.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 (Units.isUnit g)).ne_zero
  have hne : ∀ x ∈ s, x ≠ 0 := by
    intro x hx h0
    rw [Matrix.det_eq_prod_roots_charpoly] at hdet
    exact hdet (Multiset.prod_eq_zero (h0 ▸ hx))
  let f : Fin n → ℂ := fun i => s.toList.get (Fin.cast hcard.symm i)
  refine ⟨fun i => Units.mk0 (f i) (hne _ (Multiset.mem_toList.1 (List.get_mem _ _))), ?_⟩
  simp only [AreEigenvalues, Units.val_mk0, Fin.univ_val_map]
  rw [show List.ofFn f = s.toList from
    (List.ofFn_congr hcard.symm _).trans (List.ofFn_get _), Multiset.coe_toList]

/-- `s_λ(1^n) > 0` when `ℓ(λ) ≤ n`. -/
theorem evalOnes_schurFun_pos {n : ℕ} {lam : YoungDiagram} (h : lam.colLen 0 ≤ n) :
    0 < evalOnes ℚ n (schurFun ℚ lam) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : lam = ⊥ := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.cells_bot, Finset.notMem_empty,
        iff_false]
      intro hu
      have := lam.colLen_anti 0 j (Nat.zero_le _)
      have := YoungDiagram.mem_iff_lt_colLen.1 hu
      omega
    simp [schurFun_bot, evalOnes, principalSpecializationFin_one]
  rw [evalOnes_schurFun_eq_prod_content_div_hookLength lam n hn]
  refine Finset.prod_pos fun ⟨i, j⟩ hu => ?_
  have hu' : (i, j) ∈ lam := (YoungDiagram.mem_cells _).1 hu
  have hi := YoungDiagram.mem_iff_lt_colLen.1 hu'
  have hj := YoungDiagram.mem_iff_lt_rowLen.1 hu'
  have hcol := lam.colLen_anti 0 j (Nat.zero_le _)
  have hh : 0 < hookLength lam (i, j) := by
    simp only [hookLength]
    omega
  refine div_pos ?_ (by exact_mod_cast hh)
  simp only [cellContent]
  have : (i : ℚ) < n := by exact_mod_cast (by omega : i < n)
  push_cast
  linarith [(Nat.cast_nonneg j : (0 : ℚ) ≤ j)]

end

end EnumerativeCombinatorics

/-!
## Schur-Weyl duality and the irreducible homogeneous polynomial representations of `GL(n, ℂ)`

Let `V = ℂ^n`, `k ∈ ℕ`, and for `λ ⊢ k` let `M^λ` be an irreducible representation of `𝔖_k` with
character `χ^λ` and `F^λ = Hom_{𝔖_k}(M^λ, V^{⊗k})`, with `GL(n, ℂ)` acting by post-composition
with `A^{⊗k}` (Stanley, *Enumerative Combinatorics* Vol. 2, Appendix 2 to Chapter 7,
pp. 444-445). We prove:

* `F^λ ≠ 0` if and only if `ℓ(λ) ≤ n`, since `dim F^λ = s_λ(1^n)`;
* the decomposition (A2.158) `V^{⊗k} ≅ ⊕_λ M^λ ⊗ F^λ`, compatible with both actions, with the
  nonzero `F^λ` irreducible, pairwise inequivalent, with characters `s_λ(x_1, …, x_n)`
  (`EnumerativeCombinatorics.exists_schurWeyl_decomposition`);
* the trace formula `tr(w × A) = ∑_λ χ^λ(w) tr φ^λ(A)` of p. 445
  (`EnumerativeCombinatorics.trace_permTensorPowRep_comp_tensorPowRep_eq_sum_chi`);
* the classification of the irreducible polynomial representations of `GL(n, ℂ)` homogeneous of
  degree `k`: they are, up to equivalence, the `F^λ` with `ℓ(λ) ≤ n`
  (`EnumerativeCombinatorics.exists_homogeneous_polynomialRep_classification`).
-/


namespace EnumerativeCombinatorics

section

open CategoryTheory Module
open scoped TensorProduct

noncomputable section

variable {n : ℕ}

section

variable {k : ℕ}

/-! ## Dimensions -/

/-- `s_λ(x_1, …, x_n) = 0` when `ℓ(λ) > n`. -/
theorem schurPoly_eq_zero_of_lt_colLen {lam : YoungDiagram} (h : n < lam.colLen 0) :
    schurPoly ℂ n lam = 0 := by
  simp [schurPoly, restrictVars_schurFun_eq_zero (R := ℂ) h]

/-- The character of `Hom_{𝔖_k}(M, V^{⊗k})`, for `M` with character `χ^μ`. -/
theorem charLaurent_schurWeylRho (mu : k.Partition) (M : FDRep ℂ (Equiv.Perm (Fin k)))
    (hM : ∀ w, M.character w = ((chi mu w : ℤ) : ℂ)) :
    charLaurent (schurWeylRho n M) = toLaurentMv n (schurPoly ℂ n (youngDiagramOf mu)) :=
  charLaurent_schurWeylRep mu M hM

/-- The representation `A ↦ Hom_{𝔖_k}(M, A^{⊗k})` of `GL(n, ℂ)` on `Hom_{𝔖_k}(M, V^{⊗k})` is
polynomial. -/
theorem isPolynomialRep_schurWeylRho (M : FDRep ℂ (Equiv.Perm (Fin k))) :
    IsPolynomialRep (schurWeylRho n M) :=
  isPolynomialRep_schurWeylRep M

/-- `Hom_{𝔖_k}(M, V^{⊗k})`, for `M` with character `χ^μ`, is nonzero if and only if
`ℓ(μ) ≤ n`. -/
theorem nontrivial_homRep_iff (mu : k.Partition) (M : FDRep ℂ (Equiv.Perm (Fin k)))
    (hM : ∀ w, M.character w = ((chi mu w : ℤ) : ℂ)) :
    Nontrivial (HomRep (permTensorPowRep n k) M) ↔ (youngDiagramOf mu).colLen 0 ≤ n := by
  refine ⟨fun hnt => ?_, fun hle => ?_⟩
  · by_contra! hlt
    have h := finrank_eq_laurentEval_one_charLaurent (schurWeylRho n M)
      (fun v f => by
        obtain ⟨p, hp⟩ := isPolynomialRep_schurWeylRho M v f
        exact ⟨p, 1, fun g => by simp [hp g]⟩)
    rw [charLaurent_schurWeylRho mu M hM, schurPoly_eq_zero_of_lt_colLen hlt, map_zero, map_zero,
      Nat.cast_eq_zero] at h
    exact (Module.finrank_pos_iff.2 hnt).ne' h
  · have h := finrank_eq_evalOnes_schurFun (youngDiagramOf mu) hle (schurWeylRho n M)
      (isPolynomialRep_schurWeylRho M) (charLaurent_schurWeylRho mu M hM)
    have hpos := evalOnes_schurFun_pos hle
    rw [← h] at hpos
    exact Module.finrank_pos_iff.1 (by exact_mod_cast hpos)

/-! ## Traces -/

/-- The trace of a block-diagonal endomorphism of a finite product is the sum of the traces of
the blocks. -/
theorem trace_pi_comp_proj {K : Type*} [Field K] {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)]
    (f : Π i, Module.End K (E i)) :
    LinearMap.trace K (Π i, E i) (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) =
      ∑ i, LinearMap.trace K (E i) (f i) := by
  classical
  have h : (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) =
      ∑ i, (LinearMap.single K E i ∘ₗ f i) ∘ₗ LinearMap.proj i := by
    refine LinearMap.ext fun x => funext fun j => ?_
    simp [LinearMap.sum_apply, Finset.sum_apply]
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  congr 1
  refine LinearMap.ext fun x => ?_
  simp

variable {U : k.Partition → FDRep ℂ (Equiv.Perm (Fin k))}

/-- `tr(w × A) = ∑_λ χ^λ(w) tr(A | Hom_{𝔖_k}(U_λ, V^{⊗k}))` on `V^{⊗k}`. -/
theorem trace_eq_sum_chi_mul_trace (hU : IsChiFamily U) (w : Equiv.Perm (Fin k))
    (g : GL (Fin n) ℂ) :
    LinearMap.trace ℂ (TensorPow n k) (permTensorPowRep n k w ∘ₗ tensorPowRep n k g) =
      ∑ lam, ((chi lam w : ℤ) : ℂ) * LinearMap.trace ℂ _ (schurWeylRho n (U lam) g) := by
  classical
  have : ∀ i, Simple (U i) := isChiFamily_simple hU
  set ev :=
    isotypicEvalEquiv (permTensorPowRep n k) U (isChiFamily_dist hU) (isChiFamily_complete hU)
  set D : Module.End ℂ (Π lam, U lam ⊗[ℂ] HomRep (permTensorPowRep n k) (U lam)) :=
    LinearMap.pi fun lam =>
      TensorProduct.map ((U lam).ρ w) (schurWeylRho n (U lam) g) ∘ₗ LinearMap.proj lam
  have hD : permTensorPowRep n k w ∘ₗ tensorPowRep n k g = ev.conj D := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := ev.surjective y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    have h1 := isotypicEvalEquiv_postComp (permTensorPowRep n k) U (isChiFamily_dist hU)
      (isChiFamily_complete hU) (tensorPowCentralizer n k g) x
    have h2 := isotypicEvalEquiv_rTensor (permTensorPowRep n k) U (isChiFamily_dist hU)
      (isChiFamily_complete hU) w (fun i => LinearMap.lTensor _ (postComp (permTensorPowRep n k)
        (tensorPowCentralizer n k g) (U i)) (x i))
    rw [coe_tensorPowCentralizer] at h1
    rw [← h1, ← h2]
    congr 1
    funext i
    simp only [D, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [← LinearMap.comp_apply (LinearMap.rTensor _ _), LinearMap.rTensor_comp_lTensor]
    rfl
  rw [hD, LinearMap.trace_conj', trace_pi_comp_proj]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [LinearMap.trace_tensorProduct', ← (hU lam).2 w]
  rfl

/-- The chosen irreducible representations `symIrrep λ` of `𝔖_k` form a family with
characters `χ^λ`. -/
theorem isChiFamily_symIrrep (k : ℕ) : IsChiFamily fun lam : k.Partition => symIrrep lam :=
  fun lam => ⟨isIrreducible_symIrrep lam, character_symIrrep lam⟩

end


/-- p. 445, the display after (A2.158): `tr(w × A) = ∑_λ χ^λ(w) · tr(φ^λ(A))` on `V^{⊗k}`,
`V = ℂ^n`. Here `φ^λ` is any family `X λ` (`λ ⊢ k`, `ℓ(λ) ≤ n`) of polynomial representations of
`GL(n, ℂ)` with `char (X λ) = s_λ(x_1, …, x_n)`; the `λ` with `ℓ(λ) > n` contribute nothing
(`F^λ = 0`), so the sum runs over `ℓ(λ) ≤ n`. The book's conclusion "hence `char φ^λ = s_λ`" is
the character clause of (A2.158), `exists_schurWeyl_decomposition`. -/
@[enumerative_combinatorics "lem_7A2_p445_trace_decomposition"]
theorem trace_permTensorPowRep_comp_tensorPowRep_eq_sum_chi (k : ℕ)
    (X : k.Partition → FDRep ℂ (GL (Fin n) ℂ))
    (hX : ∀ lam, (youngDiagramOf lam).colLen 0 ≤ n → IsPolynomialRep (X lam).ρ ∧
      charLaurent (X lam).ρ = toLaurentMv n (schurPoly ℂ n (youngDiagramOf lam)))
    (w : Equiv.Perm (Fin k)) (g : GL (Fin n) ℂ) :
    LinearMap.trace ℂ (TensorPow n k) (permTensorPowRep n k w ∘ₗ tensorPowRep n k g) =
      ∑ lam ∈ Finset.univ.filter (fun lam : k.Partition => (youngDiagramOf lam).colLen 0 ≤ n),
        ((chi lam w : ℤ) : ℂ) * LinearMap.trace ℂ (X lam) ((X lam).ρ g) := by
  classical
  rw [trace_eq_sum_chi_mul_trace (isChiFamily_symIrrep k) w g, Finset.sum_filter]
  refine Finset.sum_congr rfl fun lam _ => ?_
  split_ifs with h
  · congr 1
    obtain ⟨θ, hθ⟩ := exists_areEigenvalues g
    rw [← EnumerativeCombinatorics.laurentEval_charLaurent_eq_trace
        (isRationalRep_of_isPolynomialRep (isPolynomialRep_schurWeylRho _)) hθ,
      ← EnumerativeCombinatorics.laurentEval_charLaurent_eq_trace
        (isRationalRep_of_isPolynomialRep (hX lam h).1) hθ, (hX lam h).2,
      charLaurent_schurWeylRho lam _ (character_symIrrep lam)]
  · have : Subsingleton (HomRep (permTensorPowRep n k) (symIrrep lam)) :=
      not_nontrivial_iff_subsingleton.1
        (mt (nontrivial_homRep_iff lam _ (character_symIrrep lam)).1 h)
    rw [show schurWeylRho n (symIrrep lam) g = 0 from
        LinearMap.ext fun _ => Subsingleton.elim _ _,
      map_zero, mul_zero]

/-- (A2.158), pp. 444-445, with the first sentences of p. 445: `V^{⊗k}`, `V = ℂ^n`, decomposes as
`⊕_{λ ⊢ k} M^λ ⊗ F^λ` compatibly with both actions (`𝔖_k` acting on the `M^λ`, `GL(V)` on the
`F^λ`), where

* `M^λ` is the irreducible `𝔖_k`-module of Theorem 7.18.5, the one with character `χ^λ`; the
  `M^λ` are pairwise nonisomorphic;
* `F^λ` is a polynomial representation of `GL(V)`, nonzero if and only if `ℓ(λ) ≤ n` ("irreducible
  (or possibly 0)"; the book's "nonisomorphic irreducible" refers to the nonzero ones);
* for `ℓ(λ) ≤ n`, `F^λ` is irreducible with character `s_λ(x_1, …, x_n)` (it affords `φ^λ`; the
  character clause is what p. 445's trace argument concludes, "hence `char φ^λ = s_λ`"), and the
  nonzero `F^λ` are pairwise inequivalent.

`M^λ` and `F^λ` are finite-dimensional representations (`FDRep`); "nonzero" is `Nontrivial`. -/
@[enumerative_combinatorics "lem_7A2_p444_eqA2_158"]
theorem exists_schurWeyl_decomposition (k : ℕ) :
    ∃ (M : k.Partition → FDRep ℂ (Equiv.Perm (Fin k))) (F : k.Partition → FDRep ℂ (GL (Fin n) ℂ))
      (e : TensorPow n k ≃ₗ[ℂ] DirectSum k.Partition fun lam => (M lam) ⊗[ℂ] (F lam)),
      (∀ lam, Representation.IsIrreducible (M lam).ρ ∧
        ∀ w, (M lam).character w = ((chi lam w : ℤ) : ℂ)) ∧
      (∀ lam mu, lam ≠ mu → IsEmpty (Representation.Equiv (M lam).ρ (M mu).ρ)) ∧
      (∀ lam, IsPolynomialRep (F lam).ρ ∧
        (Nontrivial (F lam) ↔ (youngDiagramOf lam).colLen 0 ≤ n) ∧
        ((youngDiagramOf lam).colLen 0 ≤ n → Representation.IsIrreducible (F lam).ρ ∧
          charLaurent (F lam).ρ = toLaurentMv n (schurPoly ℂ n (youngDiagramOf lam)))) ∧
      (∀ lam mu, lam ≠ mu → (youngDiagramOf lam).colLen 0 ≤ n →
        (youngDiagramOf mu).colLen 0 ≤ n → IsEmpty (Representation.Equiv (F lam).ρ (F mu).ρ)) ∧
      (∀ (w : Equiv.Perm (Fin k)) (x : TensorPow n k),
        e (permTensorPowRep n k w x) =
          Representation.directSum (fun lam =>
            Representation.tprod (M lam).ρ (Representation.trivial ℂ _ (F lam))) w (e x)) ∧
      (∀ (g : GL (Fin n) ℂ) (x : TensorPow n k),
        e (tensorPowRep n k g x) =
          Representation.directSum (fun lam =>
            Representation.tprod (Representation.trivial ℂ _ (M lam)) (F lam).ρ) g (e x)) := by
  classical
  have hU := isChiFamily_symIrrep k
  have : ∀ i : k.Partition, Simple (symIrrep i) := isChiFamily_simple hU
  obtain ⟨ev, hev⟩ : ∃ ev, ev = isotypicEvalEquiv (permTensorPowRep n k)
      (fun lam : k.Partition => symIrrep lam) (isChiFamily_dist hU)
      (isChiFamily_complete hU) :=
    ⟨_, rfl⟩
  let ds := (DirectSum.linearEquivFunOnFintype ℂ k.Partition fun lam =>
    (symIrrep lam : FDRep ℂ (Equiv.Perm (Fin k))) ⊗[ℂ]
      HomRep (permTensorPowRep n k) (symIrrep lam)).symm
  refine ⟨fun lam => symIrrep lam, fun lam => schurWeylRep n (symIrrep lam),
    ev.symm.trans ds,
    hU, fun _ _ => isEmpty_equiv_symIrrep_of_ne, fun lam => ⟨isPolynomialRep_schurWeylRep _,
      nontrivial_homRep_iff lam _ (character_symIrrep lam), fun h => ?_⟩, ?_, ?_, ?_⟩
  · have := (nontrivial_homRep_iff (n := n) lam _ (character_symIrrep lam)).2 h
    exact ⟨isIrreducible_schurWeylRho hU lam, charLaurent_schurWeylRep lam _
      (character_symIrrep lam)⟩
  · intro lam mu hne hl _
    have := (nontrivial_homRep_iff (n := n) lam _ (character_symIrrep lam)).2 hl
    exact isEmpty_equiv_schurWeylRho hU hne
  · intro w x
    obtain ⟨y, rfl⟩ := ev.surjective x
    have h := isotypicEvalEquiv_rTensor (permTensorPowRep n k)
      (fun lam : k.Partition => symIrrep lam) (isChiFamily_dist hU)
      (isChiFamily_complete hU) w y
    rw [← hev] at h
    ext i
    change ds (ev.symm (permTensorPowRep n k w (ev y))) i =
      TensorProduct.map ((symIrrep i).ρ w) LinearMap.id (ds (ev.symm (ev y)) i)
    rw [← h, ev.symm_apply_apply, ev.symm_apply_apply]
    rfl
  · intro g x
    obtain ⟨y, rfl⟩ := ev.surjective x
    have h := isotypicEvalEquiv_postComp (permTensorPowRep n k)
      (fun lam : k.Partition => symIrrep lam) (isChiFamily_dist hU)
      (isChiFamily_complete hU) (tensorPowCentralizer n k g) y
    rw [coe_tensorPowCentralizer, ← hev] at h
    ext i
    change ds (ev.symm (tensorPowRep n k g (ev y))) i =
      TensorProduct.map LinearMap.id (schurWeylRho n (symIrrep i) g) (ds (ev.symm (ev y)) i)
    rw [← h, ev.symm_apply_apply, ev.symm_apply_apply]
    rfl

/-- Classification of the irreducible homogeneous polynomial representations of a given degree
`k ∈ ℕ` (pp. 444-445): there is a family `(ρ_λ)` of representations of `GL(n, ℂ)`, indexed by
the partitions `λ ⊢ k` with `ℓ(λ) ≤ n`, such that (a) each `ρ_λ` is polynomial and irreducible
with `char ρ_λ = s_λ(x_1, …, x_n)`, and (b) every irreducible polynomial representation of
`GL(n, ℂ)` homogeneous of degree `k` is equivalent to some `ρ_λ`. -/
@[enumerative_combinatorics "lem_7A2_p442_homog_polyrep_classification"]
theorem exists_homogeneous_polynomialRep_classification (k : ℕ) :
    ∃ F : {lam : k.Partition // (youngDiagramOf lam).colLen 0 ≤ n} → FDRep ℂ (GL (Fin n) ℂ),
      (∀ lam, IsPolynomialRep (F lam).ρ ∧ Representation.IsIrreducible (F lam).ρ ∧
        charLaurent (F lam).ρ = toLaurentMv n (schurPoly ℂ n (youngDiagramOf lam.1))) ∧
      (∀ (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (ψ : Representation ℂ (GL (Fin n) ℂ) W), IsPolynomialRep ψ → ψ.IsIrreducible →
          IsHomogeneousRep ψ k → ∃ lam, Nonempty (ψ.Equiv (F lam).ρ)) := by
  refine ⟨fun lam => schurWeylRep n (symIrrep lam.1), fun lam =>
    ⟨isPolynomialRep_schurWeylRep _, ?_, charLaurent_schurWeylRep lam.1 _
      (character_symIrrep lam.1)⟩, ?_⟩
  · have := (nontrivial_homRep_iff (n := n) lam.1 _ (character_symIrrep lam.1)).2 lam.2
    exact isIrreducible_schurWeylRho (isChiFamily_symIrrep k) lam.1
  · intro W _ _ _ ψ hψ hirr hk
    obtain ⟨lam, hnt, he⟩ := exists_equiv_schurWeylRho (isChiFamily_symIrrep k) hψ hirr hk
    exact ⟨⟨lam, (nontrivial_homRep_iff lam _ (character_symIrrep lam)).1 hnt⟩, he⟩

end

end

end EnumerativeCombinatorics
