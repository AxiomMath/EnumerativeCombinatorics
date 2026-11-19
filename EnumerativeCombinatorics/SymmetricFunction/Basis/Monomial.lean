/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.Partition.Basic
public import EnumerativeCombinatorics.FiniteFieldMatrix.CycleIndicator

/-!
# Monomial symmetric functions (Section 7.3)

Section 7.3 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 289-290. The
monomial symmetric function `m_λ` (`monomialSymm`, in `EnumerativeCombinatorics.Definitions`)
lies in `Λⁿ_R`; every `f ∈ Λⁿ_R` is `∑_{λ ⊢ n} c_λ m_λ` with `c_λ` the coefficient of `x^λ`; the
`m_λ` with `λ ⊢ n` form a basis of `Λⁿ_R`, so `dim Λⁿ_K = p(n)` over a field `K`; and the `m_λ`
with `λ ∈ Par` form a basis of `Λ_R`. The coefficient ring is any commutative ring, except for the
dimension count.

The key combinatorial input is that two exponent vectors `d, e : ℕ →₀ ℕ` with the same multiset
of nonzero exponents (`expMultiset`) differ by a permutation of the variables, so that a series
invariant under every permutation of the variables has equal coefficients at `x^d` and `x^e`.
Hence the coefficients of `f ∈ Λⁿ_R` are determined by those at the monomials `x^λ`, `λ ⊢ n`,
which gives `f = ∑_{λ ⊢ n} c_λ m_λ`; the coefficient of `x^μ` in `m_λ` is `δ_{λμ}`, which gives
linear independence.

## Main results

* `EnumerativeCombinatorics.coeff_eq_of_expMultiset_eq`: a permutation-invariant series has
  equal coefficients at two monomials with the same multiset of nonzero exponents.
* `EnumerativeCombinatorics.coeff_partitionExp_monomialSymm`: the coefficient of `x^ν` in `m_λ`
  is `δ_{λν}`.
* `EnumerativeCombinatorics.linearIndependent_monomialSymm_par`: the `m_λ`, `λ ∈ Par`, are
  linearly independent.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Section 7.3.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp Finset

/-! ### Permutations of exponent vectors -/

/-- If `s.map d = t.map e` as multisets, there is a permutation `σ` sending each `x ∈ s` into
`t` with `e (σ x) = d x`. -/
theorem exists_perm_forall_mem_of_map_val_eq {α β : Type*} (d e : α → β)
    (s : Finset α) :
    ∀ t : Finset α, s.val.map d = t.val.map e →
      ∃ σ : Equiv.Perm α, ∀ x ∈ s, σ x ∈ t ∧ e (σ x) = d x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ => ⟨1, by simp⟩
  | insert a s ha ih =>
    intro t h
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at h
    obtain ⟨b, hb, hba⟩ := Multiset.mem_map.1 (h ▸ Multiset.mem_cons_self _ _)
    have ht : t.val = b ::ₘ (t.erase b).val := by
      rw [Finset.erase_val, Multiset.cons_erase hb]
    rw [ht, Multiset.map_cons, hba, Multiset.cons_inj_right] at h
    obtain ⟨σ, hσ⟩ := ih (t.erase b) h
    refine ⟨Equiv.swap (σ a) b * σ, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨by simpa using hb, by simp [hba]⟩
    · have hxa : x ≠ a := fun h => ha (h ▸ hx)
      have h1 : σ x ≠ σ a := fun h => hxa (σ.injective h)
      obtain ⟨h2, h3⟩ := hσ x hx
      have h4 : σ x ≠ b := (Finset.mem_erase.1 h2).1
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h4]
      exact ⟨Finset.mem_of_mem_erase h2, h3⟩

/-- Two exponent vectors with the same multiset of nonzero exponents differ by a permutation of
the variables. -/
theorem exists_perm_mapDomain_eq_of_expMultiset_eq {d e : ℕ →₀ ℕ}
    (h : expMultiset d = expMultiset e) :
    ∃ σ : Equiv.Perm ℕ, mapDomain σ d = e := by
  obtain ⟨σ, hσ⟩ := exists_perm_forall_mem_of_map_val_eq d e d.support e.support h
  have hcard : e.support.card ≤ (d.support.image σ).card := by
    rw [Finset.card_image_of_injective _ σ.injective]
    have := congrArg Multiset.card h
    simp only [expMultiset, Multiset.card_map] at this
    exact this.ge
  have himage : d.support.image σ = e.support :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (hσ x hx).1) hcard
  have hall : ∀ x, e (σ x) = d x := by
    intro x
    by_cases hx : x ∈ d.support
    · exact (hσ x hx).2
    · rw [Finsupp.notMem_support_iff.1 hx]
      by_contra hne
      have : σ x ∈ d.support.image σ := himage ▸ Finsupp.mem_support_iff.2 hne
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
      exact hx (σ.injective hyx ▸ hy)
  refine ⟨σ, Finsupp.ext fun y => ?_⟩
  rw [Finsupp.mapDomain_equiv_apply, ← hall, Equiv.apply_symm_apply]

/-- Renaming the variables by a permutation preserves the multiset of nonzero exponents. -/
theorem expMultiset_mapDomain_perm (σ : Equiv.Perm ℕ) (d : ℕ →₀ ℕ) :
    expMultiset (mapDomain σ d) = expMultiset d := by
  classical
  rw [expMultiset, expMultiset, Finsupp.mapDomain_support_of_injective σ.injective,
    Finset.image_val_of_injOn σ.injective.injOn, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => Finsupp.mapDomain_apply σ.injective d x

/-- The total degree of `x^d` is the sum of its nonzero exponents. -/
theorem degree_eq_sum_expMultiset (d : ℕ →₀ ℕ) : d.degree = (expMultiset d).sum := by
  rw [Finsupp.degree_apply, expMultiset, Finset.sum_eq_multiset_sum]

/-- The nonzero exponents of `x^λ` are the parts of `λ`. -/
theorem expMultiset_partitionExp {n : ℕ} (μ : n.Partition) :
    expMultiset (partitionExp μ) = μ.parts := by
  classical
  set L := μ.parts.sort (· ≥ ·) with hL
  have hpos : ∀ i < L.length, partitionPart μ i ≠ 0 := by
    intro i hi
    have hmem : L[i] ∈ μ.parts := (Multiset.mem_sort _).1 (List.getElem_mem hi)
    have : partitionPart μ i = L[i] := List.getD_eq_getElem _ _ hi
    rw [this]
    exact (μ.parts_pos hmem).ne'
  have hsupp : (partitionExp μ).support = range L.length := by
    ext i
    rw [Finsupp.mem_support_iff, partitionExp_apply, Finset.mem_range]
    refine ⟨fun h => ?_, hpos i⟩
    by_contra h'
    exact h (List.getD_eq_default _ _ (Nat.le_of_not_lt h'))
  rw [expMultiset, hsupp, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe]
  have hlist : (List.range L.length).map (partitionExp μ) = L := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, partitionExp_apply]
    exact List.getD_eq_getElem _ _ h2
  rw [hlist, hL, Multiset.sort_eq]

/-- The monomial `x^λ` has degree `n` for `λ ⊢ n`. -/
theorem degree_partitionExp {n : ℕ} (μ : n.Partition) : (partitionExp μ).degree = n := by
  rw [degree_eq_sum_expMultiset, expMultiset_partitionExp, μ.parts_sum]

/-! ### Coefficients of symmetric series -/

variable {R : Type*} [CommRing R]

/-- Membership in `permInvariant R`: invariance under every renaming by a permutation. -/
theorem mem_permInvariant_iff_rename {f : MvPowerSeries ℕ R} :
    f ∈ permInvariant R ↔ ∀ σ : Equiv.Perm ℕ, rename σ f = f := by
  simp [permInvariant, Algebra.mem_iInf, AlgHom.mem_equalizer]

/-- Renaming by a permutation `σ` moves the coefficient of `x^d` to `x^{σ d}`. -/
theorem coeff_mapDomain_rename_perm (σ : Equiv.Perm ℕ) (f : MvPowerSeries ℕ R)
    (d : ℕ →₀ ℕ) : coeff (mapDomain σ d) (rename σ f) = coeff d f := by
  classical
  rw [coeff_rename]
  refine (Finset.sum_eq_single d (fun b hb hbd => ?_) (fun hd => ?_))
  · simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hb
    exact absurd ((Finsupp.mapDomain_injective σ.injective) hb) hbd
  · exact absurd (by simp) hd

/-- A permutation-invariant series has equal coefficients at two monomials with the same
multiset of nonzero exponents. -/
theorem coeff_eq_of_expMultiset_eq {f : MvPowerSeries ℕ R} (hf : f ∈ permInvariant R)
    {d e : ℕ →₀ ℕ} (h : expMultiset d = expMultiset e) : coeff d f = coeff e f := by
  obtain ⟨σ, rfl⟩ := exists_perm_mapDomain_eq_of_expMultiset_eq h
  conv_rhs => rw [← mem_permInvariant_iff_rename.1 hf σ]
  rw [coeff_mapDomain_rename_perm]

variable (R) in
/-- The coefficient of `x^d` in `m_λ` is `1` if the nonzero exponents of `d` are the parts of
`λ`, and `0` otherwise. -/
theorem coeff_monomialSymm {n : ℕ} (μ : n.Partition) (d : ℕ →₀ ℕ) :
    coeff d (monomialSymm R μ) = if expMultiset d = μ.parts then 1 else 0 :=
  rfl

variable (R) in
/-- The coefficient of `x^ν` in `m_λ` is `δ_{λν}`. -/
theorem coeff_partitionExp_monomialSymm {m n : ℕ} (μ : m.Partition) (ν : n.Partition) :
    coeff (partitionExp ν) (monomialSymm R μ) = if ν.parts = μ.parts then 1 else 0 := by
  rw [coeff_monomialSymm, expMultiset_partitionExp]

/-! ### Linear independence -/

variable (R) in
/-- The monomial symmetric functions `m_λ`, `λ ∈ Par`, are linearly independent. -/
theorem linearIndependent_monomialSymm_par :
    LinearIndependent R (fun l : Par => monomialSymm R l.2) := by
  classical
  refine linearIndependent_iff'.2 fun s g hg i hi => ?_
  have := congrArg (coeff (partitionExp i.2)) hg
  simp only [map_sum, map_zero, coeff_smul, coeff_partitionExp_monomialSymm, mul_ite, mul_one,
    mul_zero] at this
  rwa [Finset.sum_eq_single_of_mem i hi (fun j _ hj => if_neg fun h => hj
    (par_ext h.symm)), if_pos rfl] at this

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries

variable (R : Type*) [CommRing R]

/-- `m_λ ∈ Λⁿ_R` for `λ ⊢ n` (p. 289). -/
@[enumerative_combinatorics "lem_7_3_p289_monomialSymm_mem"]
theorem monomialSymm_mem_symmetricFunctionsDeg {n : ℕ} (μ : n.Partition) :
    monomialSymm R μ ∈ symmetricFunctionsDeg R n := by
  refine Submodule.mem_inf.2 ⟨(Subalgebra.mem_toSubmodule _).2 (Algebra.mem_inf.2 ⟨?_, ?_⟩), ?_⟩
  · refine mem_permInvariant_iff_rename.2 fun σ => MvPowerSeries.ext fun d => ?_
    have hd : Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm d) = d := by
      ext i
      simp [Finsupp.mapDomain_equiv_apply]
    conv_lhs => rw [← hd]
    rw [coeff_mapDomain_rename_perm, coeff_monomialSymm, coeff_monomialSymm,
      expMultiset_mapDomain_perm]
  · refine ⟨n, fun d hd => ?_⟩
    rw [coeff_monomialSymm, if_neg]
    intro h
    rw [degree_eq_sum_expMultiset, h, μ.parts_sum] at hd
    exact lt_irrefl _ hd
  · refine LinearMap.mem_eqLocus.2 (MvPowerSeries.ext fun d => ?_)
    rw [LinearMap.id_apply, coeff_homogeneousComponent]
    split_ifs with h
    · rfl
    · rw [coeff_monomialSymm, if_neg]
      intro h'
      rw [degree_eq_sum_expMultiset, h', μ.parts_sum] at h
      exact h rfl

/-- If `f ∈ Λⁿ_R` then `f = ∑_{λ ⊢ n} c_λ m_λ`, where `c_λ` is the coefficient of `x^λ` in `f`
(p. 289). -/
@[enumerative_combinatorics "lem_7_3_p289_eq_sum_monomialSymm"]
theorem eq_sum_coeff_partitionExp_smul_monomialSymm {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R n) :
    f = ∑ μ : n.Partition, coeff (partitionExp μ) f • monomialSymm R μ := by
  classical
  obtain ⟨hΛ, hhom⟩ := Submodule.mem_inf.1 hf
  have hperm : f ∈ permInvariant R :=
    (Algebra.mem_inf.1 ((Subalgebra.mem_toSubmodule _).1 hΛ)).1
  have hzero : ∀ d : ℕ →₀ ℕ, d.degree ≠ n → coeff d f = 0 := by
    intro d hd
    have := congrArg (coeff d) (LinearMap.mem_eqLocus.1 hhom)
    rwa [LinearMap.id_apply, coeff_homogeneousComponent, if_neg hd] at this
  ext d
  simp only [map_sum, coeff_smul, coeff_monomialSymm, mul_ite, mul_one, mul_zero]
  by_cases h : ∃ μ : n.Partition, expMultiset d = μ.parts
  · obtain ⟨μ, hμ⟩ := h
    rw [Finset.sum_eq_single μ (fun ν _ hν => if_neg fun h' => hν
      (Nat.Partition.ext (h'.symm.trans hμ))) (by simp), if_pos hμ]
    exact coeff_eq_of_expMultiset_eq hperm (hμ.trans (expMultiset_partitionExp μ).symm)
  · push Not at h
    rw [Finset.sum_eq_zero fun μ _ => if_neg (h μ)]
    refine hzero d fun hd => h ⟨expMultiset d, fun hi => ?_, ?_⟩ rfl
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ha)
    · rw [← degree_eq_sum_expMultiset, hd]

/-- The monomial symmetric functions `m_λ`, `λ ⊢ n`, form a basis of `Λⁿ_R` (pp. 289-290). -/
@[enumerative_combinatorics "lem_7_3_p289_monomialSymm_basis"]
theorem exists_basis_symmetricFunctionsDeg_monomialSymm (n : ℕ) :
    ∃ b : Module.Basis (Nat.Partition n) R (symmetricFunctionsDeg R n),
      ∀ μ, (b μ : MvPowerSeries ℕ R) = monomialSymm R μ := by
  let v : n.Partition → symmetricFunctionsDeg R n :=
    fun μ => ⟨monomialSymm R μ, monomialSymm_mem_symmetricFunctionsDeg R μ⟩
  have hli : LinearIndependent R v :=
    LinearIndependent.of_comp (symmetricFunctionsDeg R n).subtype
      ((linearIndependent_monomialSymm_par R).comp (Sigma.mk n) sigma_mk_injective)
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro ⟨f, hf⟩ -
    have : (⟨f, hf⟩ : symmetricFunctionsDeg R n) = ∑ μ, coeff (partitionExp μ) f • v μ := by
      ext1
      simp only [Submodule.coe_sum, Submodule.coe_smul, v]
      exact eq_sum_coeff_partitionExp_smul_monomialSymm R hf
    rw [this]
    exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun μ => by rw [Module.Basis.mk_apply]⟩

/-- Over a field `K`, `dim Λⁿ_K = p(n)`, the number of partitions of `n` (p. 290). -/
@[enumerative_combinatorics "lem_7_3_p290_finrank"]
theorem finrank_symmetricFunctionsDeg (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (symmetricFunctionsDeg K n) = numPartitions n := by
  obtain ⟨b, -⟩ := exists_basis_symmetricFunctionsDeg_monomialSymm K n
  rw [Module.finrank_eq_card_basis b]
  rfl

/-- The monomial symmetric functions `m_λ`, `λ ∈ Par`, form a basis of `Λ_R` (p. 290). -/
@[enumerative_combinatorics "lem_7_3_p290_monomialSymm_basis_Lambda"]
theorem exists_basis_symmetricFunctions_monomialSymm :
    ∃ b : Module.Basis Par R (symmetricFunctions R),
      ∀ l : Par, (b l : MvPowerSeries ℕ R) = monomialSymm R l.2 := by
  let v : Par → symmetricFunctions R := fun l => ⟨monomialSymm R l.2,
    (Subalgebra.mem_toSubmodule _).1
      (Submodule.mem_inf.1 (monomialSymm_mem_symmetricFunctionsDeg R l.2)).1⟩
  have hli : LinearIndependent R v :=
    LinearIndependent.of_comp (symmetricFunctions R).val.toLinearMap
      (linearIndependent_monomialSymm_par R)
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro x -
    have hx : (x : MvPowerSeries ℕ R) ∈ ⨆ n, symmetricFunctionsDeg R n := by
      rw [(iSupIndep_symmetricFunctionsDeg_and_iSup_eq R).2]
      exact x.2
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ Submodule.span R (Set.range v),
        (z : MvPowerSeries ℕ R) = x := by
      refine Submodule.iSup_induction _ (motive := fun y =>
        ∃ z ∈ Submodule.span R (Set.range v), (z : MvPowerSeries ℕ R) = y) hx ?_ ?_ ?_
      · intro n f hf
        refine ⟨∑ μ : n.Partition, coeff (partitionExp μ) f • v ⟨n, μ⟩,
          Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
          ?_⟩
        conv_rhs => rw [eq_sum_coeff_partitionExp_smul_monomialSymm R hf]
        simp only [v, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      · exact ⟨0, zero_mem _, rfl⟩
      · rintro _ _ ⟨z₁, h₁, rfl⟩ ⟨z₂, h₂, rfl⟩
        exact ⟨z₁ + z₂, add_mem h₁ h₂, rfl⟩
    rwa [← Subtype.ext hzx]
  exact ⟨Module.Basis.mk hli hsp, fun l => by rw [Module.Basis.mk_apply]⟩

end EnumerativeCombinatorics
