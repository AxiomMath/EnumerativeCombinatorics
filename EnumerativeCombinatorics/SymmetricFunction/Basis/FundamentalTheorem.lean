/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block
public import EnumerativeCombinatorics.Partition.Dominance
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Elementary
public import EnumerativeCombinatorics.FiniteFieldMatrix.CycleIndicator
public import EnumerativeCombinatorics.Partition.DurfeeSquare
public import EnumerativeCombinatorics.SymmetricFunction.MatrixCount

/-!
# The fundamental theorem of symmetric functions (Section 7.4)

Theorem 7.4.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 292-293, for
the ring `Λ_R` of symmetric functions (`symmetricFunctions R`), its homogeneous pieces `Λⁿ_R`
(`symmetricFunctionsDeg R n`) and the numbers `M_{λμ}` of `(0,1)`-matrices with row sums `λ` and
column sums `μ` (`zeroOneMatrixCount`):

* `M_{λμ} = 0` unless `μ ≤ λ'` in dominance order, while `M_{λλ'} = 1`;
* `{e_λ : λ ⊢ n}` is a basis of `Λⁿ_R`, and `{e_λ : λ ∈ Par}` is a basis of `Λ_R`;
* `e_1, e_2, …` are algebraically independent and generate `Λ_R`: `Λ_R = R[e_1, e_2, …]`, as an
  isomorphism `MvPolynomial ℕ+ R ≃ₐ[R] Λ_R` sending the variable `X n` to `e_n`.

The book works over `ℚ`; every statement holds over any commutative ring `R` (for `R = ℤ` the basis
statement is the proof's remark that `{e_λ : λ ⊢ n}` is a basis of `Λⁿ_ℤ`). The basis statements
rest on a linear-algebra lemma, also stated here: a finite family whose coordinate matrix in a
basis is triangular with invertible diagonal is a basis. Two pieces of the proof come first: the
reverse lexicographic order on `Par(n)`, along which the transition matrix from `e_λ` to `m_μ` is
triangular, and the indexing of the monomials of `R[e_1, e_2, …]` by partitions.

## Main definitions

* `revLexLinearOrder`: reverse lexicographic order on `Par(n)`, as a `LinearOrder`;
* `parEquivMultisetPNat`: a partition is its multiset of parts, `Par ≃ Multiset ℕ+`.

## Main results

* `esymmPartFun_parEquivMultisetPNat_symm_toMultiset`: for `d : ℕ+ →₀ ℕ`, the partition with
  `d i` parts equal to `i` has `e_λ = ∏ᵢ e_i ^ (d i)`.

## Implementation notes

The proof of the basis statement writes `e_λ = ∑_μ M_{λμ} m_μ`; ordering `Par(n)` by reverse
lexicographic order (`revLexLinearOrder`) and matching `λ` with `λ'`, the first two clauses make
this transition matrix triangular with unit diagonal. The triangular change of basis is proved
through the determinant of the coordinate matrix, a product of units.
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable (R : Type*) [CommRing R]

/-- The linear order on `Par(n)` given by reverse lexicographic order. -/
@[instance_reducible]
noncomputable def revLexLinearOrder (n : ℕ) : LinearOrder n.Partition where
  le := RevLexLE
  le_refl := (isLinearOrder_revLexLE n).refl
  le_trans _ _ _ := (isLinearOrder_revLexLE n).trans _ _ _
  le_antisymm _ _ := (isLinearOrder_revLexLE n).antisymm _ _
  le_total := (isLinearOrder_revLexLE n).total
  toDecidableLE := Classical.decRel _

/-- Reading a multiset of positive naturals in `ℕ+` and back gives the same multiset. -/
theorem map_val_pmap_mk (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    (s.pmap (fun i h => (⟨i, h⟩ : ℕ+)) hs).map PNat.val = s :=
  (Multiset.map_pmap (g := PNat.val) _ _ _).trans
    ((Multiset.pmap_eq_map _ id _ _).trans (Multiset.map_id _))

/-- `Par` is in bijection with the finite multisets of positive integers: a partition is its
multiset of parts. -/
def parEquivMultisetPNat : Par ≃ Multiset ℕ+ where
  toFun l := l.2.parts.pmap (fun i h => ⟨i, h⟩) fun _ hi => l.2.parts_pos hi
  invFun s := ⟨(s.map (↑)).sum, ⟨s.map (↑), by simp, rfl⟩⟩
  left_inv l := par_ext (map_val_pmap_mk _ _)
  right_inv s := Multiset.map_injective PNat.coe_injective (map_val_pmap_mk _ _)

/-- The parts of the partition corresponding to a multiset `s` of positive integers are the
elements of `s`, viewed in `ℕ`. -/
@[simp]
theorem parts_parEquivMultisetPNat_symm (s : Multiset ℕ+) :
    (parEquivMultisetPNat.symm s).2.parts = s.map (↑) :=
  rfl

/-- Chapter 1's `partitionOfParts s hs`, the partition with a multiset `s` of positive parts in
`ℕ`, is `parEquivMultisetPNat.symm` of `s` read in `ℕ+`. -/
theorem partitionOfParts_eq_parEquivMultisetPNat_symm (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    partitionOfParts s hs = parEquivMultisetPNat.symm (s.pmap (fun i h => ⟨i, h⟩) hs) :=
  par_ext (map_val_pmap_mk s hs).symm

/-- `e_λ` as a product over the multiplicities: for `d : ℕ+ →₀ ℕ`, the partition with `d i`
parts equal to `i` has `e_λ = ∏ᵢ e_i ^ (d i)`. -/
theorem esymmPartFun_parEquivMultisetPNat_symm_toMultiset (d : ℕ+ →₀ ℕ) :
    esymmPartFun R (parEquivMultisetPNat.symm (Finsupp.toMultiset d)).2 =
      d.prod fun i k => esymmFun R i ^ k := by
  rw [esymmPartFun, parts_parEquivMultisetPNat_symm, Multiset.map_map,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
  rfl

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

/-- **Theorem 7.4.4**, first clause (p. 292): for `λ, μ ⊢ n`, `M_{λμ} = 0` unless `μ ≤ λ'` in
dominance order. -/
@[enumerative_combinatorics "thm_7_4_4a"]
theorem dominanceLE_partitionConjugate_of_zeroOneMatrixCount_ne_zero {n : ℕ}
    (l μ : n.Partition) (h : zeroOneMatrixCount (partitionExp l) (partitionExp μ) ≠ 0) :
    DominanceLE μ (partitionConjugate l) := by
  intro k
  obtain ⟨⟨A, h01, hrow, hcol⟩⟩ : Nonempty
      {A : ℕ × ℕ →₀ ℕ // IsZeroOneMatrix A ∧ rowSums A = partitionExp l ∧
        colSums A = partitionExp μ} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h (Nat.card_of_isEmpty)
  obtain ⟨N, hN, hA⟩ := exists_support_subset_range_product A (max k n)
  rw [sum_range_partitionPart_partitionConjugate_of_le l (le_of_max_le_right hN)]
  calc ∑ j ∈ Finset.range k, partitionPart μ j
      = ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range N, A (i, j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← partitionExp_apply, ← hcol, colSums_apply_of_support_subset hA]
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range k, A (i, j) := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range N, min (partitionPart l i) k := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← partitionExp_apply, ← hrow]
        exact sum_range_le_min_of_isZeroOneMatrix hA h01 (le_of_max_le_left hN) i

/-- **Theorem 7.4.4**, second clause (p. 292): for `λ ⊢ n`, `M_{λλ'} = 1`. -/
@[enumerative_combinatorics "thm_7_4_4b"]
theorem zeroOneMatrixCount_partitionConjugate {n : ℕ} (l : n.Partition) :
    zeroOneMatrixCount (partitionExp l) (partitionExp (partitionConjugate l)) = 1 := by
  rw [zeroOneMatrixCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun A B => Subtype.ext ?_⟩, ⟨⟨_, leftJustifiedMatrix_spec l⟩⟩⟩
  rw [eq_leftJustifiedMatrix l A.2.1 A.2.2.1 A.2.2.2,
    eq_leftJustifiedMatrix l B.2.1 B.2.2.1 B.2.2.2]

/-- A unitriangular change of basis (p. 293, proof of Theorem 7.4.4): if `ι` is finite and
linearly ordered, `b` is a basis of `M` indexed by `κ`, `σ : ι ≃ κ`, and the coordinates of a
family `v` satisfy `[b (σ j)] (v i) = 0` for `j < i` and `[b (σ i)] (v i)` is a unit, then `v` is
a basis of `M`. -/
@[enumerative_combinatorics "lem_7_4_p293_triangular_basis"]
theorem exists_basis_of_repr_triangular {ι κ R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Finite ι] [LinearOrder ι] (b : Module.Basis κ R M) (σ : ι ≃ κ) (v : ι → M)
    (hlt : ∀ i j, j < i → b.repr (v i) (σ j) = 0) (hdiag : ∀ i, IsUnit (b.repr (v i) (σ i))) :
    ∃ b' : Module.Basis ι R M, ∀ i, b' i = v i := by
  classical
  have := Fintype.ofFinite ι
  set e : Module.Basis ι R M := b.reindex σ.symm
  have he : ∀ x j, e.repr x j = b.repr x (σ j) := fun x j => by
    simp [e]
  have hdet : IsUnit (e.det v) := by
    rw [Module.Basis.det_apply, Matrix.det_of_isLowerTriangular]
    · refine IsUnit.prod_univ_iff.mpr fun i => ?_
      rw [Module.Basis.toMatrix_apply, he]
      exact hdiag i
    · intro j i hij
      rw [Module.Basis.toMatrix_apply, he]
      exact hlt i j hij
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det e).mpr hdet
  exact ⟨Module.Basis.mk hli hsp.ge, fun i => Module.Basis.mk_apply _ _ _⟩

variable (R : Type*) [CommRing R]

/-- **Theorem 7.4.4**, "Hence" (p. 292): `{e_λ : λ ⊢ n}` is a basis of `Λⁿ_R`. -/
@[enumerative_combinatorics "thm_7_4_4c"]
theorem exists_basis_symmetricFunctionsDeg_esymmPartFun (n : ℕ) :
    ∃ b : Module.Basis (Nat.Partition n) R (symmetricFunctionsDeg R n),
      ∀ μ, (b μ : MvPowerSeries ℕ R) = esymmPartFun R μ := by
  let := revLexLinearOrder n
  obtain ⟨b, hb⟩ := exists_basis_symmetricFunctionsDeg_monomialSymm R n
  let v : n.Partition → symmetricFunctionsDeg R n := fun l =>
    ⟨esymmPartFun R l, esymmPartFun_mem_symmetricFunctionsDeg R l⟩
  have hv : ∀ l μ, b.repr (v l) μ = (zeroOneMatrixCount (partitionExp l) (partitionExp μ) : R) := by
    intro l μ
    have : v l = ∑ μ : n.Partition,
        (zeroOneMatrixCount (partitionExp l) (partitionExp μ) : R) • b μ := by
      apply Subtype.ext
      simp only [v, Submodule.coe_sum, Submodule.coe_smul, hb]
      exact esymmPartFun_eq_sum_smul_monomialSymm R l
    rw [this, Module.Basis.repr_sum_self]
  let σ : n.Partition ≃ n.Partition :=
    Function.Involutive.toPerm _ partitionConjugate_partitionConjugate
  obtain ⟨b', hb'⟩ := exists_basis_of_repr_triangular b σ v (fun l ν hνl => by
    rw [hv]
    by_contra hne
    have h1 : DominanceLE (partitionConjugate ν) (partitionConjugate l) :=
      dominanceLE_partitionConjugate_of_zeroOneMatrixCount_ne_zero l _ fun h =>
        hne (by rw [show σ ν = partitionConjugate ν from rfl, h, Nat.cast_zero])
    rw [dominanceLE_iff_partitionConjugate, partitionConjugate_partitionConjugate,
      partitionConjugate_partitionConjugate] at h1
    exact not_le.mpr hνl (revLexLE_of_dominanceLE h1)) (fun l => by
    rw [hv, show σ l = partitionConjugate l from rfl, zeroOneMatrixCount_partitionConjugate,
      Nat.cast_one]
    exact isUnit_one)
  exact ⟨b', fun μ => congrArg Subtype.val (hb' μ)⟩

/-- **Theorem 7.4.4**, parenthesis (p. 292): `{e_λ : λ ∈ Par}` is a basis of `Λ_R`. -/
@[enumerative_combinatorics "thm_7_4_4d"]
theorem exists_basis_symmetricFunctions_esymmPartFun :
    ∃ b : Module.Basis Par R (symmetricFunctions R),
      ∀ l : Par, (b l : MvPowerSeries ℕ R) = esymmPartFun R l.2 := by
  choose B hB using exists_basis_symmetricFunctionsDeg_esymmPartFun R
  obtain ⟨hind, hsup⟩ := iSupIndep_symmetricFunctionsDeg_and_iSup_eq R
  let w : Par → symmetricFunctions R := fun l =>
    ⟨esymmPartFun R l.2, (esymmPartFun_mem_symmetricFunctionsDeg R l.2).1⟩
  let S := Subalgebra.toSubmodule (symmetricFunctions R)
  have hw : S.subtype ∘ w = fun l : Par => esymmPartFun R l.2 := rfl
  have hli : LinearIndependent R (fun l : Par => esymmPartFun R l.2) := by
    have hspan : ∀ n, Submodule.span R (Set.range fun μ : n.Partition => esymmPartFun R μ) ≤
        symmetricFunctionsDeg R n := fun n =>
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun μ =>
        esymmPartFun_mem_symmetricFunctionsDeg R μ)
    refine linearIndependent_iUnion_finite (f := fun (n : ℕ) (μ : n.Partition) => esymmPartFun R μ)
      (fun n => ?_) fun n t _ hnt => ?_
    · convert ((B n).linearIndependent).map' (symmetricFunctionsDeg R n).subtype
        (Submodule.ker_subtype _) using 1
      funext μ
      simp [hB]
    · refine (iSupIndep_def.mp hind n).mono (hspan n) (iSup₂_le fun m hm => (hspan m).trans ?_)
      exact le_iSup₂_of_le (f := fun j (_ : j ≠ n) => symmetricFunctionsDeg R j) m
        (fun h => hnt (h ▸ hm)) le_rfl
  have hli' : LinearIndependent R w := LinearIndependent.of_comp S.subtype (by rwa [hw])
  have hsp : ⊤ ≤ Submodule.span R (Set.range w) := by
    rintro x -
    have hx : (x : MvPowerSeries ℕ R) ∈
        Submodule.map S.subtype (Submodule.span R (Set.range w)) := by
      rw [Submodule.map_span, ← Set.range_comp, hw]
      have : (x : MvPowerSeries ℕ R) ∈ ⨆ n, symmetricFunctionsDeg R n := by
        rw [hsup]
        exact x.2
      refine (iSup_le fun n => ?_ : ⨆ n, symmetricFunctionsDeg R n ≤ _) this
      intro y hy
      change ((⟨y, hy⟩ : symmetricFunctionsDeg R n) : MvPowerSeries ℕ R) ∈ _
      rw [← (B n).sum_repr ⟨y, hy⟩, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun μ _ => ?_
      rw [Submodule.coe_smul, hB]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, μ⟩, rfl⟩)
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    rwa [show y = x from Subtype.ext hyx] at hy
  exact ⟨Module.Basis.mk hli' hsp, fun l => by rw [Module.Basis.mk_apply]⟩

/-- **Theorem 7.4.4**, "Equivalently" (pp. 292-293), the fundamental theorem of symmetric
functions: `e_1, e_2, …` are algebraically independent and generate `Λ_R`, i.e.
`Λ_R = R[e_1, e_2, …]`: there is an `R`-algebra isomorphism from the polynomial ring in variables
indexed by `ℕ+` onto `Λ_R` sending `X n` to `e_n`. -/
@[enumerative_combinatorics "thm_7_4_4e"]
theorem exists_algEquiv_mvPolynomial_symmetricFunctions :
    ∃ φ : MvPolynomial ℕ+ R ≃ₐ[R] symmetricFunctions R,
      ∀ n : ℕ+, (φ (MvPolynomial.X n) : MvPowerSeries ℕ R) = esymmFun R n := by
  obtain ⟨b, hb⟩ := exists_basis_symmetricFunctions_esymmPartFun R
  let w : ℕ+ → symmetricFunctions R := fun n =>
    ⟨esymmFun R n, (esymmFun_mem_symmetricFunctionsDeg R n).1⟩
  let ψ : MvPolynomial ℕ+ R →ₐ[R] symmetricFunctions R := MvPolynomial.aeval w
  let τ : (ℕ+ →₀ ℕ) ≃ Par := Multiset.toFinsupp.toEquiv.symm.trans parEquivMultisetPNat.symm
  let E := (MvPolynomial.basisMonomials ℕ+ R).equiv b τ
  have hE : ψ.toLinearMap = E.toLinearMap := by
    refine (MvPolynomial.basisMonomials ℕ+ R).ext fun d => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    apply Subtype.ext
    rw [hb, MvPolynomial.coe_basisMonomials, AlgHom.toLinearMap_apply, MvPolynomial.aeval_monomial,
      map_one, one_mul, show τ d = parEquivMultisetPNat.symm (Finsupp.toMultiset d) from rfl,
      esymmPartFun_parEquivMultisetPNat_symm_toMultiset, Finsupp.prod, Finsupp.prod]
    simp [w]
  have hbij : Function.Bijective ψ := by
    rw [show (ψ : MvPolynomial ℕ+ R → symmetricFunctions R) = E from
      funext (LinearMap.congr_fun hE)]
    exact E.bijective
  exact ⟨AlgEquiv.ofBijective ψ hbij, fun n => by simp [ψ, w]⟩

end EnumerativeCombinatorics
