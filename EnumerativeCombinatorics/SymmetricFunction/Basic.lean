/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Counting.Composition

/-!
# Symmetric functions: shared lemmas and the grading of `Λ` (Sections 7.1-7.2)

The objects of Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
"Symmetric Functions", that several sections state results about are in
`EnumerativeCombinatorics.Definitions`: the ring `Λ` of symmetric functions and its graded
pieces (Section 7.1), dominance and reverse lexicographic order (Section 7.2), the bases `m_λ`,
`e_λ`, `h_λ`, `p_λ` (Sections 7.3-7.7), the matrix counts `M_{αβ}`, `N_{αβ}` and the two Cauchy
kernels (Sections 7.4-7.5), `ω` (Section 7.6), `z_λ` and `ε_λ` (Section 7.7), the
specializations (Section 7.8), the scalar product (Section 7.9), Schur functions, tableaux and
Kostka numbers (Section 7.10), the RSK algorithm and its dual (Sections 7.11-7.14), alternants,
the scalar products `⟨ , ⟩_n`, horizontal strips and Littlewood-Richardson coefficients
(Sections 7.15-7.16), border strips (Section 7.17), quasisymmetric functions (Section 7.19),
plane partitions (Section 7.20) and hook lengths (Section 7.21).

This file adds the basic lemmas about them that the other symmetric-function files use, positivity
and integrality with respect to a basis (p. 291), the series `f(x, y)` in the two alphabets `x` and
`y` at once (p. 341), and the two facts of Section 7.1 (pp. 286-287) about the ring `Λ_R`
(`symmetricFunctions R`) and its homogeneous pieces `Λⁿ_R` (`symmetricFunctionsDeg R n`):

* `Λ_R` is a graded algebra: `1 ∈ Λ⁰_R` and `Λᵐ_R · Λⁿ_R ⊆ Λᵐ⁺ⁿ_R` (p. 287);
* (7.1): `Λ_R` is the internal direct sum of the `Λⁿ_R` (p. 286).

The book works over `ℚ`; both facts hold over every commutative ring `R`.

## Main definitions

* `IsPositiveIn`, `IsIntegralIn`: positivity and integrality with respect to a basis (p. 291).
* `jointVars`: `f ↦ f(x, y)`, a series in one alphabet rewritten in the two alphabets `x, y`.

## Main results

* `mem_homogeneousSeries_iff`: a series is homogeneous of degree `n` iff its coefficients off
  degree `n` vanish.
* `homogeneousComponent_mem_symmetricFunctionsDeg`: the degree-`n` component of a symmetric
  function lies in `Λⁿ_R`.
* `sum_homogeneousComponent_eq_of_degreeLE`: a series of degree at most `N` is the sum of its
  homogeneous components of degree `≤ N`.

## Conventions

* The ambient ring is `MvPowerSeries ℕ R`, `R` a commutative ring (`ℚ` where division is
  needed). Variables are `0`-indexed: the book's `x_i` is `X (i - 1)`, and a tableau entry `k`
  is the variable `X k` (the book's entry `k + 1`).
* Two alphabets `x, y` live in `MvPowerSeries (ℕ ⊕ ℕ) R`, with `x_i = X (Sum.inl (i - 1))` and
  `y_j = X (Sum.inr (j - 1))`; `xVars R` and `yVars R` rename a series into either alphabet.
* Bases of `Λⁿ` are indexed by `Nat.Partition n`; the exponent vector of `x^λ` is
  `partitionExp λ` (`i ↦ λ_{i+1}`, Chapter 1's `partitionPart`).
* Shapes are Mathlib's `YoungDiagram` (row `i`, column `j`, both `0`-indexed, English notation),
  with `youngDiagramOf λ` the diagram of a partition; straight tableaux are Mathlib's
  `SemistandardYoungTableau`.
* An `ℕ`-matrix of finite support is `A : ℕ × ℕ →₀ ℕ`, `A (i, j)` the book's `a_{i+1, j+1}`.
* Descent sets and partial sums are `1`-based, as Chapter 1's `descentSet` and `partialSumSet`.
* RSK runs on tableaux given by their rows (`List (List ℕ)`, top row first), so that it is
  computable; `ssytRows` reads a Mathlib tableau this way.

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp Finset

noncomputable section

/-! ### Partitions (Section 7.2) -/

section Partitions

/-- The exponent of `x_i` in `x^λ` is `λ_i`. -/
@[simp]
theorem partitionExp_apply {n : ℕ} (μ : n.Partition) (i : ℕ) :
    partitionExp μ i = partitionPart μ i :=
  rfl

end Partitions

/-! ### Specializations (Sections 7.5, 7.8) -/

section Specializations

variable (R : Type*) [CommRing R]

/-- The exponent of `x_1 ⋯ x_n` is `1` at the indices `j < n` and `0` elsewhere. -/
theorem onesExp_apply (n j : ℕ) : onesExp n j = if j < n then 1 else 0 := by
  simp [onesExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

end Specializations

end

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open Finset

/-- `f` is `u`-positive (p. 291): every coordinate of `f` in the basis `u` is nonnegative. -/
@[enumerative_combinatorics "def_7_4_p291_u_positive"]
def IsPositiveIn {ι R M : Type*} [CommRing R] [PartialOrder R] [AddCommGroup M] [Module R M]
    (u : Module.Basis ι R M) (f : M) : Prop :=
  ∀ i, 0 ≤ u.repr f i

/-- `f` is `u`-integral (p. 291): every coordinate of `f` in the basis `u` is an integer. -/
@[enumerative_combinatorics "def_7_4_p291_u_integral"]
def IsIntegralIn {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis ι R M) (f : M) : Prop :=
  ∀ i, u.repr f i ∈ Set.range (Int.cast : ℤ → R)

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable (R : Type*) [CommRing R]

variable {R} in
/-- A series is homogeneous of degree `n` iff all of its coefficients outside degree `n`
vanish. -/
theorem mem_homogeneousSeries_iff {n : ℕ} {f : MvPowerSeries ℕ R} :
    f ∈ homogeneousSeries R n ↔ ∀ d : ℕ →₀ ℕ, d.degree ≠ n → coeff d f = 0 := by
  simp only [homogeneousSeries, LinearMap.mem_eqLocus, LinearMap.id_apply]
  refine ⟨fun h d hd => by rw [h, coeff_homogeneousComponent, if_neg hd], fun h => ?_⟩
  ext d
  rw [coeff_homogeneousComponent]
  split_ifs with hd
  · rfl
  · exact h d hd

variable {R} in
/-- The degree-`n` homogeneous component is homogeneous of degree `n`. -/
theorem homogeneousComponent_mem_homogeneousSeries (n : ℕ) (f : MvPowerSeries ℕ R) :
    homogeneousComponent n f ∈ homogeneousSeries R n :=
  mem_homogeneousSeries_iff.2 fun d hd => by rw [coeff_homogeneousComponent, if_neg hd]

/-- Renaming the variables along an embedding preserves the degree of a monomial. -/
theorem degree_embDomain {α β : Type*} (e : α ↪ β) (x : α →₀ ℕ) :
    (x.embDomain e).degree = x.degree := by
  rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]
  simp

variable {R} in
/-- The coefficient of `x^{σ(d)}` in `f(x_{σ(1)}, x_{σ(2)}, …)` is the coefficient of `x^d` in
`f`. -/
theorem coeff_embDomain_renameEquiv (σ : Equiv.Perm ℕ) (f : MvPowerSeries ℕ R) (d : ℕ →₀ ℕ) :
    coeff (d.embDomain σ.toEmbedding) (renameEquiv R σ f) = coeff d f := by
  rw [renameEquiv_apply]
  exact coeff_embDomain_rename (R := R) σ.toEmbedding f d

variable {R} in
/-- Renaming the variables by a permutation commutes with taking homogeneous components. -/
theorem renameEquiv_homogeneousComponent (σ : Equiv.Perm ℕ) (n : ℕ) (f : MvPowerSeries ℕ R) :
    renameEquiv R σ (homogeneousComponent n f) =
      homogeneousComponent n (renameEquiv R σ f) := by
  ext d
  obtain ⟨x, rfl⟩ : ∃ x : ℕ →₀ ℕ, x.embDomain σ.toEmbedding = d :=
    ⟨d.embDomain σ.symm.toEmbedding, by
      ext i
      obtain ⟨j, rfl⟩ := σ.surjective i
      have h1 := Finsupp.embDomain_apply_self σ.toEmbedding (d.embDomain σ.symm.toEmbedding) j
      have h2 := Finsupp.embDomain_apply_self σ.symm.toEmbedding d (σ j)
      simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at h1 h2
      rw [h1, h2]⟩
  rw [coeff_embDomain_renameEquiv, coeff_homogeneousComponent, coeff_homogeneousComponent,
    degree_embDomain, coeff_embDomain_renameEquiv]

variable {R} in
/-- A series is invariant under every permutation of the variables iff it is fixed by every
`renameEquiv`. -/
theorem mem_permInvariant_iff {f : MvPowerSeries ℕ R} :
    f ∈ permInvariant R ↔ ∀ σ : Equiv.Perm ℕ, renameEquiv R σ f = f := by
  simp [permInvariant, Algebra.mem_iInf, AlgHom.mem_equalizer]

variable {R} in
/-- The homogeneous components of a permutation-invariant series are permutation-invariant. -/
theorem homogeneousComponent_mem_permInvariant {f : MvPowerSeries ℕ R}
    (hf : f ∈ permInvariant R) (n : ℕ) : homogeneousComponent n f ∈ permInvariant R := by
  rw [mem_permInvariant_iff] at hf ⊢
  intro σ
  rw [renameEquiv_homogeneousComponent, hf σ]

variable {R} in
/-- The degree-`n` homogeneous component of any series has degree at most `n`. -/
theorem degreeLE_homogeneousComponent (n : ℕ) (f : MvPowerSeries ℕ R) :
    DegreeLE R n (homogeneousComponent n f) := fun d hd => by
  rw [coeff_homogeneousComponent, if_neg hd.ne']

variable {R} in
/-- The degree-`n` homogeneous component of a symmetric function lies in `Λⁿ_R`. -/
theorem homogeneousComponent_mem_symmetricFunctionsDeg {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctions R) (n : ℕ) :
    homogeneousComponent n f ∈ symmetricFunctionsDeg R n :=
  ⟨⟨homogeneousComponent_mem_permInvariant hf.1 n, n, degreeLE_homogeneousComponent n f⟩,
    homogeneousComponent_mem_homogeneousSeries n f⟩

variable {R} in
/-- A series of degree at most `N` is the sum of its homogeneous components of degree `≤ N`. -/
theorem sum_homogeneousComponent_eq_of_degreeLE {N : ℕ} {f : MvPowerSeries ℕ R}
    (hf : DegreeLE R N f) : ∑ n ∈ range (N + 1), homogeneousComponent n f = f := by
  ext d
  simp only [map_sum, coeff_homogeneousComponent]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · exact (hf d (by rw [mem_range] at hd; omega)).symm

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

variable (R : Type*) [CommRing R]

/-- `Λ_R` is a graded algebra (p. 287): `1 ∈ Λ⁰_R`, and if `f ∈ Λᵐ_R` and `g ∈ Λⁿ_R` then
`fg ∈ Λᵐ⁺ⁿ_R`. -/
@[enumerative_combinatorics "lem_7_1_p287_mul_mem"]
theorem symmetricFunctionsDeg_gradedMonoid :
    SetLike.GradedMonoid (symmetricFunctionsDeg R) :=
  { one_mem := by
      refine ⟨(symmetricFunctions R).one_mem, mem_homogeneousSeries_iff.2 fun d hd => ?_⟩
      rw [MvPowerSeries.coeff_one, if_neg]
      rintro rfl
      simp at hd
    mul_mem := by
      classical
      intro m n f g hf hg
      refine ⟨(symmetricFunctions R).mul_mem hf.1 hg.1,
        mem_homogeneousSeries_iff.2 fun d hd => ?_⟩
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hdeg : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
      by_cases h1 : p.1.degree = m
      · rw [mem_homogeneousSeries_iff.1 hg.2 p.2 (by omega), mul_zero]
      · rw [mem_homogeneousSeries_iff.1 hf.2 p.1 h1, zero_mul] }

/-- (7.1), p. 286: `Λ_R = Λ⁰_R ⊕ Λ¹_R ⊕ ⋯` as an internal direct sum: the `Λⁿ_R` are independent
and together span `Λ_R`. -/
@[enumerative_combinatorics "lem_7_1_p286_eq7_1"]
theorem iSupIndep_symmetricFunctionsDeg_and_iSup_eq :
    iSupIndep (symmetricFunctionsDeg R) ∧
      ⨆ n, symmetricFunctionsDeg R n = Subalgebra.toSubmodule (symmetricFunctions R) := by
  refine ⟨iSupIndep_def.2 fun i => ?_, le_antisymm (iSup_le fun n => inf_le_left) ?_⟩
  · have hle : ⨆ j, ⨆ (_ : j ≠ i), symmetricFunctionsDeg R j ≤
        LinearMap.ker (MvPowerSeries.homogeneousComponent (σ := ℕ) (R := R) i) := by
      refine iSup₂_le fun j hj x hx => ?_
      rw [LinearMap.mem_ker]
      ext d
      rw [MvPowerSeries.coeff_homogeneousComponent, map_zero]
      split_ifs with hd
      · exact mem_homogeneousSeries_iff.1 hx.2 d (by omega)
      · rfl
    exact Submodule.disjoint_def.2 fun x hx hx' =>
      (hx.2 : x = MvPowerSeries.homogeneousComponent i x).trans (LinearMap.mem_ker.1 (hle hx'))
  · intro f hf
    obtain ⟨N, hN⟩ := hf.2
    rw [← sum_homogeneousComponent_eq_of_degreeLE hN]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.mem_iSup_of_mem n (homogeneousComponent_mem_symmetricFunctionsDeg hf n)

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries

noncomputable section

variable (R : Type*) [CommRing R]

/-- `f ↦ f(x, y)` (p. 341): a series in the single alphabet `x_1, x_2, …` rewritten in the
alphabet `x_1, y_1, x_2, y_2, …` of `MvPowerSeries (ℕ ⊕ ℕ) R` (variable `2i` becomes `x_{i+1}`,
variable `2i + 1` becomes `y_{i+1}`). For a symmetric `f` every enumeration of the alphabet
`x ∪ y` gives the same series. -/
def jointVars : MvPowerSeries ℕ R ≃ₐ[R] MvPowerSeries (ℕ ⊕ ℕ) R :=
  renameEquiv R Equiv.natSumNatEquivNat.symm

end

end EnumerativeCombinatorics
