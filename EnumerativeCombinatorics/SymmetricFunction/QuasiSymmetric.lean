/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.MonomialBasis
public import EnumerativeCombinatorics.Counting.CompositionSubset
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Fundamental
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Symmetric
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Mul
public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Quasisymmetric functions: the bases `M_α` and `L_α`

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 356-358.
Symmetric functions are quasisymmetric; `co` and `S_α` are inverse bijections between `Comp(n)`
and the subsets of `[n-1]`; the monomial quasisymmetric functions `M_α` and the fundamental
quasisymmetric functions `L_α` are bases of `𝒬ⁿ`, related by (7.90) and (7.91); the product of
homogeneous quasisymmetric functions is quasisymmetric; and a quasisymmetric function is symmetric
iff its `M`-coefficients agree on rearrangements (Proposition 7.19.2).

The coefficient ring is any commutative ring `R` (the book: `ℚ`); the dimension statement is over
a field `K`. The book's `x_i` is `X (i - 1)`, and the subsets `S ⊆ [n-1]` are subsets of
`Finset.Icc 1 (n - 1)`.

## Main results

  `co(S_α) = α` and `S_{co(S)} = S`.
* `EnumerativeCombinatorics.eq_sum_coeff_compExponent_smul_monomialQSym`: (7.88).
* `EnumerativeCombinatorics.exists_basis_monomialQSym`, `finrank_qsymDeg`: `{M_α}` is a basis of
  `𝒬ⁿ`, and `dim 𝒬ⁿ = 2^{n-1}`.
* `EnumerativeCombinatorics.mul_mem_qsymDeg`: `𝒬^m 𝒬ⁿ ⊆ 𝒬^{m+n}`.
* `EnumerativeCombinatorics.fundamentalQSym_eq_sum_monomialQSym`,
  `monomialQSym_eq_sum_fundamentalQSym`, `exists_basis_fundamentalQSym`: Proposition 7.19.1.
* `EnumerativeCombinatorics.monomialSymm_eq_sum_monomialQSym`: `m_λ = ∑ M_α`.
* `EnumerativeCombinatorics.mem_symmetricFunctionsDeg_iff_monomialQSym_coeff`: Proposition 7.19.2.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable (R : Type*) [CommRing R]

/-- "Clearly every symmetric function is quasisymmetric" (p. 356): `Λⁿ ⊆ 𝒬ⁿ`. -/
@[enumerative_combinatorics "lem_7_19_p356_symm_le_qsym"]
theorem symmetricFunctionsDeg_le_qsymDeg (n : ℕ) :
    symmetricFunctionsDeg R n ≤ qsymDeg R n := by
  rintro f ⟨hsym, hhom⟩
  refine ⟨fun d e h => ?_, hhom⟩
  obtain ⟨σ, -, he⟩ := exists_perm_of_expSeq_eq h
  exact coeff_eq_of_mem_permInvariant R hsym.1 σ he

/-- The monomial quasisymmetric function `M_α` of (7.87) lies in `𝒬ⁿ` (p. 357). -/
@[enumerative_combinatorics "lem_7_19_p357_monomialQSym_mem"]
theorem monomialQSym_mem_qsymDeg {n : ℕ} (α : Composition n) :
    monomialQSym R α ∈ qsymDeg R n := by
  refine ⟨fun d e h => by rw [coeff_monomialQSym, coeff_monomialQSym, h], ?_⟩
  exact mem_homogeneousSeries_iff.2 fun d hd => coeff_monomialQSym_of_degree_ne R α hd

/-- Equation (7.88) (p. 357): if `f ∈ 𝒬ⁿ`, then
`f = ∑_{α ∈ Comp(n)} ([x_1^{α_1} ⋯ x_k^{α_k}] f) M_α`. -/
@[enumerative_combinatorics "lem_7_19_p357_eq7_88"]
theorem eq_sum_coeff_compExponent_smul_monomialQSym {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ qsymDeg R n) :
    f = ∑ α : Composition n, coeff (compExponent α) f • monomialQSym R α := by
  classical
  obtain ⟨hq, hh⟩ := hf
  ext d
  simp only [map_sum, map_smul, smul_eq_mul]
  by_cases hd : d.degree = n
  · rw [Finset.sum_eq_single (compOfExpSeq d hd)]
    · rw [coeff_monomialQSym, if_pos (blocks_compOfExpSeq d hd).symm, mul_one]
      exact hq _ _ (by rw [expSeq_compExponent, blocks_compOfExpSeq])
    · intro α _ hα
      rw [coeff_monomialQSym, if_neg, mul_zero]
      intro h
      exact hα (Composition.ext (by rw [← h, blocks_compOfExpSeq]))
    · simp
  · rw [mem_homogeneousSeries_iff.1 hh d hd]
    exact (Finset.sum_eq_zero fun α _ => by
      rw [coeff_monomialQSym_of_degree_ne R α hd, mul_zero]).symm

/-- "From (7.88) it follows that the set `{M_α : α ∈ Comp(n)}` is a basis for `𝒬ⁿ`" (p. 357). -/
@[enumerative_combinatorics "lem_7_19_p357_monomialQSym_basis"]
theorem exists_basis_monomialQSym (n : ℕ) :
    ∃ b : Module.Basis (Composition n) R (qsymDeg R n),
      ∀ α, (b α : MvPowerSeries ℕ R) = monomialQSym R α := by
  classical
  let v : Composition n → qsymDeg R n := fun α =>
    ⟨monomialQSym R α, monomialQSym_mem_qsymDeg R α⟩
  have hli : LinearIndependent R v := by
    rw [linearIndependent_iff']
    intro s g hg β hβ
    simpa [v, Submodule.coe_sum, map_sum, coeff_compExponent_monomialQSym, hβ] using
      congrArg (fun x : qsymDeg R n => coeff (compExponent β) (x : MvPowerSeries ℕ R)) hg
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro ⟨f, hf⟩ -
    have : (⟨f, hf⟩ : qsymDeg R n) = ∑ α, coeff (compExponent α) f • v α :=
      Subtype.ext (by simpa [v] using eq_sum_coeff_compExponent_smul_monomialQSym R hf)
    rw [this]
    exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun α => by simp [v]⟩

/-- "In particular, `dim 𝒬ⁿ = 2^{n-1}`" (p. 357), over a field `K`. With `ℕ`'s truncated
subtraction this also holds for `n = 0`: `dim 𝒬⁰ = 1 = 2^0`. -/
@[enumerative_combinatorics "lem_7_19_p357_finrank_qsymDeg"]
theorem finrank_qsymDeg (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (qsymDeg K n) = 2 ^ (n - 1) := by
  obtain ⟨b, -⟩ := exists_basis_monomialQSym K n
  rw [Module.finrank_eq_card_basis b, composition_card]

/-- "It is an easy exercise to see that if `f ∈ 𝒬^m` and `g ∈ 𝒬ⁿ`, then `fg ∈ 𝒬^{m+n}`"
(p. 357; Exercise 7.93). -/
@[enumerative_combinatorics "lem_7_19_p357_mul_mem"]
theorem mul_mem_qsymDeg {m n : ℕ} {f g : MvPowerSeries ℕ R} (hf : f ∈ qsymDeg R m)
    (hg : g ∈ qsymDeg R n) : f * g ∈ qsymDeg R (m + n) := by
  classical
  obtain ⟨hfq, hfh⟩ := hf
  obtain ⟨hgq, hgh⟩ := hg
  refine ⟨IsQuasisymmetric.mul hfq hgq, ?_⟩
  rw [mem_homogeneousSeries_iff] at hfh hgh ⊢
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
  by_cases h1 : p.1.degree = m
  · rw [hgh _ (by omega), mul_zero]
  · rw [hfh _ h1, zero_mul]

/-- Proposition 7.19.1, (7.91) (p. 357): for `α ∈ Comp(n)`,
`M_α = ∑_{S_α ⊆ T ⊆ [n-1]} (-1)^{#(T - S_α)} L_{co(T)}`. -/
@[enumerative_combinatorics "prop_7_19_1b"]
theorem monomialQSym_eq_sum_fundamentalQSym {n : ℕ} (α : Composition n) :
    monomialQSym R α =
      ∑ T ∈ (Icc 1 (n - 1)).powerset with partialSumSet α ⊆ T,
        (-1 : R) ^ (T \ partialSumSet α).card • fundamentalQSym R (compOfSet n T) := by
  classical
  set P := (Icc 1 (n - 1)).powerset
  set S := partialSumSet α
  calc monomialQSym R α
      = ∑ U ∈ P, (if U = S then (1 : R) else 0) • monomialQSym R (compOfSet n U) := by
        simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', P,
          mem_powerset.2 (partialSumSet_subset_Icc α), if_true,
          S, compOfSet_partialSumSet]
    _ = ∑ U ∈ P, (∑ T ∈ P, if S ⊆ T ∧ T ⊆ U then (-1 : R) ^ (T \ S).card else 0) •
          monomialQSym R (compOfSet n U) := by
        refine sum_congr rfl fun U hU => ?_
        rw [sum_neg_one_pow_card_sdiff R (mem_powerset.1 hU)]
    _ = ∑ T ∈ P, ∑ U ∈ P, (if S ⊆ T ∧ T ⊆ U then (-1 : R) ^ (T \ S).card else 0) •
          monomialQSym R (compOfSet n U) := by
        simp_rw [sum_smul]
        rw [sum_comm]
    _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun T hT => ?_
        split_ifs with hST
        · rw [fundamentalQSym_eq_sum_monomialQSym, partialSumSet_compOfSet (mem_powerset.1 hT),
            smul_sum, sum_filter]
          refine sum_congr rfl fun U _ => ?_
          by_cases hTU : T ⊆ U <;> simp [hST, hTU]
        · exact sum_eq_zero fun U _ => by simp [hST]

/-- Proposition 7.19.1, last sentence (p. 357): "Hence the set `{L_α : α ∈ Comp(n)}` is a basis
for `𝒬ⁿ`." -/
@[enumerative_combinatorics "prop_7_19_1c"]
theorem exists_basis_fundamentalQSym (n : ℕ) :
    ∃ b : Module.Basis (Composition n) R (qsymDeg R n),
      ∀ α, (b α : MvPowerSeries ℕ R) = fundamentalQSym R α := by
  classical
  obtain ⟨bM, hbM⟩ := exists_basis_monomialQSym R n
  let L : Composition n → qsymDeg R n := fun α =>
    ⟨fundamentalQSym R α, fundamentalQSym_mem_qsymDeg R α⟩
  let g : qsymDeg R n →ₗ[R] qsymDeg R n := bM.constr R L
  have hsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← bM.span_eq, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    have key : bM α = ∑ T ∈ (Icc 1 (n - 1)).powerset with partialSumSet α ⊆ T,
        (-1 : R) ^ (T \ partialSumSet α).card • L (compOfSet n T) :=
      Subtype.ext <| by simpa [hbM, L] using monomialQSym_eq_sum_fundamentalQSym R α
    rw [SetLike.mem_coe, key]
    exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ ⟨bM _, bM.constr_basis R L _⟩
  have : Module.Finite R (qsymDeg R n) := .of_basis bM
  have hinj : Function.Injective g :=
    OrzechProperty.injective_of_surjective_endomorphism g hsurj
  exact ⟨bM.map (.ofBijective g ⟨hinj, hsurj⟩), fun α =>
    congrArg Subtype.val (bM.constr_basis R L α)⟩

/-- The proof of Proposition 7.19.2 (p. 358; restated p. 362): for `λ ⊢ n`, `m_λ = ∑_α M_α`,
summed over all distinct permutations `α` of the parts of `λ`, i.e. over the compositions of `n`
whose multiset of parts is that of `λ`. -/
@[enumerative_combinatorics "lem_7_19_p358_monomialSymm_eq_sum"]
theorem monomialSymm_eq_sum_monomialQSym {n : ℕ} (ν : n.Partition) :
    monomialSymm R ν =
      ∑ α : Composition n with (α.blocks : Multiset ℕ) = ν.parts, monomialQSym R α := by
  classical
  ext d
  rw [map_sum]
  change (if expMultiset d = ν.parts then 1 else 0) =
    ∑ α : Composition n with (α.blocks : Multiset ℕ) = ν.parts,
      (if expSeq d = α.blocks then (1 : R) else 0)
  by_cases h : expMultiset d = ν.parts
  · rw [if_pos h]
    have hpos : ∀ i ∈ expSeq d, 0 < i := fun i hi =>
      ν.parts_pos (by rwa [← h, ← coe_expSeq, Multiset.mem_coe])
    have hsum : (expSeq d).sum = n := by
      rw [← Multiset.sum_coe, coe_expSeq, h, ν.parts_sum]
    obtain ⟨α₀, hα₀⟩ := exists_composition_blocks_eq hpos hsum
    have hmem : α₀ ∈ (univ : Finset (Composition n)).filter
        (fun α => (α.blocks : Multiset ℕ) = ν.parts) := by
      simp [hα₀, coe_expSeq, h]
    have key : ∀ α : Composition n, (expSeq d = α.blocks) ↔ α₀ = α := fun α =>
      ⟨fun he => Composition.ext (hα₀.trans he), fun e => e ▸ hα₀.symm⟩
    simp_rw [key]
    rw [Finset.sum_ite_eq, if_pos hmem]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun α hα => if_neg fun he => h ?_).symm
    rw [← coe_expSeq, he, (Finset.mem_filter.1 hα).2]

/-- Proposition 7.19.2 (p. 357): let `f ∈ 𝒬ⁿ`, say `f = ∑_{α ∈ Comp(n)} c_α M_α`. Then
`f ∈ Λⁿ` if and only if for any two compositions `α` and `β` of `n` that have the same multiset
of parts, we have `c_α = c_β`. -/
@[enumerative_combinatorics "prop_7_19_2"]
theorem mem_symmetricFunctionsDeg_iff_monomialQSym_coeff {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ qsymDeg R n) (c : Composition n → R) (hc : f = ∑ α, c α • monomialQSym R α) :
    f ∈ symmetricFunctionsDeg R n ↔
      ∀ α β : Composition n, (α.blocks : Multiset ℕ) = β.blocks → c α = c β := by
  classical
  have hcoeff : ∀ α, coeff (compExponent α) f = c α := fun α => by
    simp [hc, coeff_compExponent_monomialQSym]
  refine ⟨fun ⟨hsym, _⟩ α β h => ?_, fun h => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_perm_compExponent_eq h
    rw [← hcoeff, ← hcoeff]
    exact coeff_eq_of_mem_permInvariant R hsym.1 σ hσ
  refine ⟨⟨?_, n, fun d hd => mem_homogeneousSeries_iff.1 hf.2 d hd.ne'⟩, hf.2⟩
  refine Algebra.mem_iInf.2 fun σ => (AlgHom.mem_equalizer _ _ _).2 ?_
  change rename σ f = f
  ext e
  rw [← embDomain_embDomain_symm σ e]
  subst hc
  exact (coeff_embDomain_rename σ.toEmbedding _ _).trans
    (coeff_embDomain_sum_smul_monomialQSym R h σ _).symm

end EnumerativeCombinatorics
