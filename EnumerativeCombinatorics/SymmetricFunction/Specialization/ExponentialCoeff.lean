/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.RestrictVars
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Elementary
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSum

/-!
# Squarefree coefficients and the exponential specialization

For a series `f` in the variables `x_1, x_2, …`, write `[x_1 ⋯ x_n] f` for the coefficient of the
squarefree monomial `x_1 ⋯ x_n` and `E(f) = ∑_n [x_1 ⋯ x_n] f · tⁿ/n!`. This file proves that the
exponential specialization `ex` of Stanley, *Enumerative Combinatorics* Vol. 2, p. 304, is `E`, and
that `E` is multiplicative on the series invariant under every permutation of the variables.

If `f` is invariant under permutations, the coefficient of a squarefree monomial `∏_{i ∈ S} x_i`
depends only on `#S`, so for two such series `f`, `g`
`[x_1 ⋯ x_n](fg) = ∑_k (n choose k) [x_1 ⋯ x_k] f · [x_1 ⋯ x_{n-k}] g`, which says
`E(fg) = E(f) E(g)`. Since `E(p_1) = t` and `E(p_k) = 0` for `k ≥ 2`, this gives
`[x_1 ⋯ x_n] p_λ = n!` if `λ = ⟨1ⁿ⟩` and `0` otherwise, i.e. the column at `⟨1ⁿ⟩` of the transition
matrix from the `p_λ` to the `m_μ` is `n!` times a unit vector. As that matrix is invertible over
`ℚ` (the `p_λ` are a basis of `Λⁿ_ℚ`), the `p`-coordinate at `⟨1ⁿ⟩` of every `f` is
`[x_1 ⋯ x_n] f / n!`, which is (7.25).

## Main results

* `EnumerativeCombinatorics.coeff_sum_single_one_of_mem_permInvariant`: for a permutation-invariant
  `f`, `[∏_{i ∈ S} x_i] f = [x_1 ⋯ x_{#S}] f`.
* `EnumerativeCombinatorics.coeff_onesExp_mul`: the coefficient of `x_1 ⋯ x_n` in a product of
  permutation-invariant series.
* `EnumerativeCombinatorics.mk_coeff_onesExp_mul`: `E(fg) = E(f) E(g)`.
* `EnumerativeCombinatorics.coeff_onesExp_psumPartFun`: `[x_1 ⋯ x_n] p_λ = n! δ_{λ, ⟨1ⁿ⟩}`.
* `EnumerativeCombinatorics.isUnit_det_monomialTransition_psumPartFun`: the transition matrix from
  the `p_λ` to the `m_μ` is invertible over `ℚ`.
* `EnumerativeCombinatorics.expSpecialization_eq_mk`: `ex(f) = E(f)` for every series `f`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp Finset

section Squarefree

/-- The monomial `x_1 ⋯ x_n` has degree `n`. -/
theorem degree_onesExp (n : ℕ) : (onesExp n).degree = n := by
  simp [onesExp]

/-- The exponent of `x_1 ⋯ x_n` is zero if and only if `n = 0`. -/
theorem onesExp_eq_zero_iff {n : ℕ} : onesExp n = 0 ↔ n = 0 := by
  constructor
  · intro h
    simpa [h] using (degree_onesExp n).symm
  · rintro rfl
    simp [onesExp]

/-- The exponent of `x_1` is `single 0 1`. -/
theorem onesExp_one : onesExp 1 = single 0 1 := by
  simp [onesExp]

/-- The exponent attached to the partition `⟨1ⁿ⟩` is that of `x_1 ⋯ x_n`. -/
theorem partitionExp_onesPartition (n : ℕ) : partitionExp (onesPartition n) = onesExp n := by
  ext i
  have hsort : (onesPartition n).parts.sort (· ≥ ·) = List.replicate n 1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [onesPartition], fun b hb => ?_⟩
    rw [Multiset.mem_sort] at hb
    exact Multiset.eq_of_mem_replicate hb
  rw [partitionExp_apply, partitionPart, hsort, onesExp_apply]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt h]

/-- The coefficient of a squarefree monomial `∏_{i ∈ S} x_i` in a series invariant under every
permutation of the variables is the coefficient of `x_1 ⋯ x_{#S}`. -/
theorem coeff_sum_single_one_of_mem_permInvariant {R : Type*} [CommRing R]
    {f : MvPowerSeries ℕ R} (hf : f ∈ permInvariant R) (S : Finset ℕ) :
    coeff (∑ i ∈ S, single i 1) f = coeff (onesExp S.card) f := by
  classical
  obtain ⟨e⟩ : Nonempty ({x // x ∈ range S.card} ≃ {x // x ∈ S}) :=
    ⟨Fintype.equivOfCardEq (by simp)⟩
  let σ : Equiv.Perm ℕ := e.extendSubtype
  have hσ : ∀ i ∈ range S.card, σ i ∈ S := fun i hi => by
    simpa only [σ, Equiv.extendSubtype_apply_of_mem e i hi] using (e ⟨i, hi⟩).2
  have hmap : (range S.card).map σ.toEmbedding = S :=
    Finset.eq_of_subset_of_card_le (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact hσ i hi) (by simp)
  have hfix : rename σ f = f := (AlgHom.mem_equalizer ..).mp ((Algebra.mem_iInf.mp hf) σ)
  have hd : embDomain σ.toEmbedding (onesExp S.card) = ∑ i ∈ S, single i 1 := by
    rw [embDomain_eq_mapDomain, onesExp, mapDomain_finsetSum]
    simp only [mapDomain_single]
    conv_rhs => rw [← hmap]
    rw [Finset.sum_map]
  rw [← hd]
  conv_rhs => rw [← coeff_embDomain_rename σ.toEmbedding f]
  exact (congrArg (coeff _) hfix).symm

/-- The coefficient of `x_1 ⋯ x_n` in a product of two series invariant under every permutation
of the variables: `[x_1 ⋯ x_n](fg) = ∑_k (n choose k) [x_1 ⋯ x_k] f · [x_1 ⋯ x_{n-k}] g`. -/
theorem coeff_onesExp_mul {R : Type*} [CommRing R] {f g : MvPowerSeries ℕ R}
    (hf : f ∈ permInvariant R) (hg : g ∈ permInvariant R) (n : ℕ) :
    coeff (onesExp n) (f * g) = ∑ m ∈ range (n + 1),
      n.choose m • (coeff (onesExp m) f * coeff (onesExp (n - m)) g) := by
  classical
  rw [coeff_mul]
  have key : ∑ p ∈ antidiagonal (onesExp n), coeff p.1 f * coeff p.2 g =
      ∑ S ∈ (range n).powerset,
        coeff (onesExp S.card) f * coeff (onesExp (n - S.card)) g := by
    symm
    refine Finset.sum_bij' (fun S _ => (∑ i ∈ S, single i 1, ∑ i ∈ range n \ S, single i 1))
      (fun p _ => p.1.support) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_powerset] at hS
      rw [HasAntidiagonal.mem_antidiagonal, add_comm, Finset.sum_sdiff hS]
      rfl
    · intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [mem_powerset]
      intro i hi
      have := congrArg (· i) hp
      simp only [Finsupp.add_apply, onesExp_apply] at this
      rw [Finsupp.mem_support_iff] at hi
      rw [mem_range]
      by_contra h
      rw [if_neg h] at this
      omega
    · intro S hS
      ext j
      simp [Finsupp.mem_support_iff, sum_single_one_apply]
    · intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have hj := fun j => congrArg (· j) hp
      simp only [Finsupp.add_apply, onesExp_apply] at hj
      ext j
      · simp only [sum_single_one_apply, Finsupp.mem_support_iff]
        have := hj j
        split_ifs at this ⊢ <;> omega
      · simp only [sum_single_one_apply, Finset.mem_sdiff, mem_range, Finsupp.mem_support_iff]
        have := hj j
        split_ifs at this ⊢ <;> omega
    · intro S hS
      rw [mem_powerset] at hS
      dsimp only
      rw [coeff_sum_single_one_of_mem_permInvariant hf,
        coeff_sum_single_one_of_mem_permInvariant hg, card_sdiff_of_subset hS, card_range]
  rw [key]
  simpa only [card_range] using Finset.sum_powerset_apply_card
    (fun m => coeff (onesExp m) f * coeff (onesExp (n - m)) g) (x := range n)

/-- `E(fg) = E(f) E(g)` for series `f`, `g` invariant under every permutation of the variables,
where `E(f) = ∑_n [x_1 ⋯ x_n] f · tⁿ/n!`. -/
theorem mk_coeff_onesExp_mul {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ permInvariant ℚ)
    (hg : g ∈ permInvariant ℚ) :
    (PowerSeries.mk fun n => coeff (onesExp n) (f * g) / (n.factorial : ℚ)) =
      (PowerSeries.mk fun n => coeff (onesExp n) f / (n.factorial : ℚ)) *
        PowerSeries.mk fun n => coeff (onesExp n) g / (n.factorial : ℚ) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, coeff_onesExp_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [PowerSeries.coeff_mk, nsmul_eq_mul]
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have h1 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (n.choose m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmn).ne'
  rw [← Nat.choose_mul_factorial_mul_factorial hmn]
  push_cast
  field_simp

/-- `E(1) = 1`, where `E(f) = ∑_n [x_1 ⋯ x_n] f · tⁿ/n!`. -/
theorem mk_coeff_onesExp_one :
    (PowerSeries.mk fun n => coeff (onesExp n) (1 : MvPowerSeries ℕ ℚ) / (n.factorial : ℚ)) =
      1 := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_one, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | h <;> simp [onesExp_eq_zero_iff, *]

/-- `E` of a product over a multiset of permutation-invariant series is the product of the
`E`'s. -/
theorem mk_coeff_onesExp_multiset_prod (s : Multiset ℕ) (F : ℕ → MvPowerSeries ℕ ℚ)
    (hF : ∀ a ∈ s, F a ∈ permInvariant ℚ) :
    (PowerSeries.mk fun n => coeff (onesExp n) (s.map F).prod / (n.factorial : ℚ)) =
      (s.map fun a =>
        PowerSeries.mk fun n => coeff (onesExp n) (F a) / (n.factorial : ℚ)).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using mk_coeff_onesExp_one
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mk_coeff_onesExp_mul (hF a (Multiset.mem_cons_self a s))
      (Subalgebra.multiset_prod_mem _ fun x hx => ?_),
      ih fun b hb => hF b (Multiset.mem_cons_of_mem hb)]
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
    exact hF b (Multiset.mem_cons_of_mem hb)

end Squarefree

section PowerSums

/-- A homogeneous symmetric function of degree `n` is invariant under every permutation of the
variables. -/
theorem mem_permInvariant_of_mem_symmetricFunctionsDeg {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPowerSeries ℕ R} (hf : f ∈ symmetricFunctionsDeg R n) : f ∈ permInvariant R :=
  (Algebra.mem_inf.mp (Submodule.mem_inf.mp hf).1).1

/-- The power sum `p_a` is invariant under every permutation of the variables. -/
theorem psumFun_mem_permInvariant (a : ℕ) : psumFun ℚ a ∈ permInvariant ℚ := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : psumFun ℚ 0 = 1 := by
      ext d
      rw [coeff_apply, coeff_one]
      simp [psumFun]
    exact this ▸ Subalgebra.one_mem _
  · obtain ⟨b, hb⟩ := exists_basis_psumPartFun a
    have h := (b (Nat.Partition.indiscrete a)).2
    rw [hb, psumPartFun, Nat.Partition.indiscrete_parts ha.ne'] at h
    simpa using mem_permInvariant_of_mem_symmetricFunctionsDeg h

/-- For `a ≠ 0`, the monomial `x_1 ⋯ x_k` is a power `x_i^a` of a single variable if and only if
`a = 1` and `k = 1`. -/
theorem exists_onesExp_eq_single_iff {k a : ℕ} (ha : a ≠ 0) :
    (∃ i, onesExp k = single i a) ↔ a = 1 ∧ k = 1 := by
  constructor
  · rintro ⟨i, h⟩
    have hi := congrArg (· i) h
    have hdeg := congrArg Finsupp.degree h
    simp only [onesExp_apply, single_eq_same] at hi
    rw [degree_onesExp, degree_single] at hdeg
    split_ifs at hi <;> omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, onesExp_one⟩

/-- For `a ≠ 0`, `[x_1 ⋯ x_k] p_a = 1` if `a = 1` and `k = 1`, and `0` otherwise. -/
theorem coeff_onesExp_psumFun {R : Type*} [CommRing R] {a : ℕ} (ha : a ≠ 0) (k : ℕ) :
    coeff (onesExp k) (psumFun R a) = if a = 1 ∧ k = 1 then 1 else 0 := by
  classical
  rw [coeff_apply]
  simp only [psumFun, if_neg ha]
  exact if_congr (exists_onesExp_eq_single_iff ha) rfl rfl

/-- `E(p_a) = t` if `a = 1` and `0` if `a ≥ 2`. -/
theorem mk_coeff_onesExp_psumFun {a : ℕ} (ha : a ≠ 0) :
    (PowerSeries.mk fun n => coeff (onesExp n) (psumFun ℚ a) / (n.factorial : ℚ)) =
      if a = 1 then PowerSeries.X else 0 := by
  ext k
  rw [PowerSeries.coeff_mk, coeff_onesExp_psumFun ha]
  by_cases h : a = 1
  · subst h
    by_cases hk : k = 1
    · subst hk
      simp
    · simp [hk, PowerSeries.coeff_X]
  · simp [h]

/-- The product over the parts `a` of `λ ⊢ n` of `t` if `a = 1` and `0` otherwise is `tⁿ` if
`λ = ⟨1ⁿ⟩` and `0` otherwise. -/
theorem multiset_prod_map_ite_X {n : ℕ} (lam : n.Partition) :
    (lam.parts.map fun a => if a = 1 then (PowerSeries.X : PowerSeries ℚ) else 0).prod =
      if lam = onesPartition n then PowerSeries.X ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [onesPartition, Multiset.map_replicate]
  · have : ∃ a ∈ lam.parts, a ≠ 1 := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      apply h
      apply Nat.Partition.ext
      have hrep : lam.parts = Multiset.replicate lam.parts.card 1 :=
        Multiset.eq_replicate.mpr ⟨rfl, hall⟩
      have hsum := lam.parts_sum
      rw [hrep] at hsum
      simp only [Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      rw [hrep, hsum]
      rfl
    obtain ⟨a, ha, ha1⟩ := this
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, ha, if_neg ha1⟩)

/-- `E(p_λ) = tⁿ` if `λ = ⟨1ⁿ⟩` and `0` otherwise. -/
theorem mk_coeff_onesExp_psumPartFun {n : ℕ} (lam : n.Partition) :
    (PowerSeries.mk fun k => coeff (onesExp k) (psumPartFun ℚ lam) / (k.factorial : ℚ)) =
      if lam = onesPartition n then PowerSeries.X ^ n else 0 := by
  rw [psumPartFun, mk_coeff_onesExp_multiset_prod _ _ fun a _ => psumFun_mem_permInvariant a,
    ← multiset_prod_map_ite_X]
  congr 1
  exact Multiset.map_congr rfl fun a ha => mk_coeff_onesExp_psumFun (lam.parts_pos ha).ne'

/-- `[x_1 ⋯ x_n] p_λ = n!` if `λ = ⟨1ⁿ⟩` and `0` otherwise. -/
theorem coeff_onesExp_psumPartFun {n : ℕ} (lam : n.Partition) :
    coeff (onesExp n) (psumPartFun ℚ lam) =
      if lam = onesPartition n then (n.factorial : ℚ) else 0 := by
  have h := congrArg (PowerSeries.coeff n) (mk_coeff_onesExp_psumPartFun lam)
  rw [PowerSeries.coeff_mk] at h
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  split_ifs at h ⊢ with hl
  · rw [PowerSeries.coeff_X_pow_self] at h
    field_simp at h
    exact h
  · simpa [hn] using h

/-- The transition matrix from the `p_λ` to the `m_μ` is invertible over `ℚ`. -/
theorem isUnit_det_monomialTransition_psumPartFun (n : ℕ) :
    IsUnit (monomialTransition ℚ (psumPartFun ℚ : n.Partition → MvPowerSeries ℕ ℚ)).det := by
  classical
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  obtain ⟨b, hb⟩ := exists_basis_psumPartFun n
  let c : symmetricFunctionsDeg ℚ n →ₗ[ℚ] (n.Partition → ℚ) :=
    LinearMap.pi fun μ => (coeff (partitionExp μ)).comp (Submodule.subtype _)
  have hc : LinearMap.ker c = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    rw [eq_sum_coeff_partitionExp_smul_monomialSymm ℚ x.2]
    refine Finset.sum_eq_zero fun μ _ => ?_
    have := congrFun hx μ
    simp only [c, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Pi.zero_apply] at this
    simp [this]
  have hrow : (monomialTransition ℚ (psumPartFun ℚ : n.Partition → MvPowerSeries ℕ ℚ)).row =
      c ∘ b := by
    funext lam μ
    simp [c, monomialTransition, Matrix.row, hb]
  rw [hrow]
  exact b.linearIndependent.map' c hc

/-- The exponential specialization of any series is `∑_n [x_1 ⋯ x_n] f · tⁿ/n!`. -/
theorem expSpecialization_eq_mk (f : MvPowerSeries ℕ ℚ) :
    expSpecialization f = PowerSeries.mk fun n => coeff (onesExp n) f / (n.factorial : ℚ) := by
  classical
  ext n
  rw [expSpecialization, PowerSeries.coeff_mk, PowerSeries.coeff_mk, basisCoord]
  set M := monomialTransition ℚ (psumPartFun ℚ : n.Partition → MvPowerSeries ℕ ℚ)
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hMw : M.mulVec (Pi.single (onesPartition n) ((n.factorial : ℚ)⁻¹)) =
      Pi.single (onesPartition n) 1 := by
    funext lam
    rw [Matrix.mulVec_single]
    simp only [M, monomialTransition, Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, partitionExp_onesPartition, coeff_onesExp_psumPartFun]
    by_cases h : lam = onesPartition n
    · subst h
      simp [hn]
    · simp [h]
  have hcol : ∀ μ, M⁻¹ μ (onesPartition n) =
      (Pi.single (onesPartition n) ((n.factorial : ℚ)⁻¹) : n.Partition → ℚ) μ := by
    intro μ
    have := congrArg (M⁻¹).mulVec hMw
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_det_monomialTransition_psumPartFun n), Matrix.one_mulVec,
      Matrix.mulVec_single_one] at this
    exact (congrFun this μ).symm
  simp only [hcol, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, partitionExp_onesPartition, div_eq_mul_inv]

end PowerSums

section OtherBases

/-- The multiset of nonzero exponents of `x_1 ⋯ x_k` is `k` copies of `1`. -/
theorem expMultiset_onesExp (k : ℕ) : expMultiset (onesExp k) = Multiset.replicate k 1 := by
  have hsupp : (onesExp k).support = range k := by
    ext i
    simp [Finsupp.mem_support_iff, onesExp_apply]
  rw [expMultiset, hsupp, Multiset.eq_replicate]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hb
  rw [Finset.mem_val, mem_range] at hi
  simp [onesExp_apply, hi]

/-- `[x_1 ⋯ x_k] m_λ = 1` if `λ = ⟨1ⁿ⟩` and `k = n`, and `0` otherwise. -/
theorem coeff_onesExp_monomialSymm {R : Type*} [CommRing R] {n : ℕ} (lam : n.Partition)
    (k : ℕ) :
    coeff (onesExp k) (monomialSymm R lam) = if lam = onesPartition n ∧ k = n then 1 else 0 := by
  classical
  rw [coeff_apply]
  simp only [monomialSymm, expMultiset_onesExp]
  have key : Multiset.replicate k 1 = lam.parts ↔ lam = onesPartition n ∧ k = n := by
    constructor
    · intro h
      have hk : k = n := by
        have := lam.parts_sum
        rw [← h] at this
        simpa using this
      refine ⟨Nat.Partition.ext ?_, hk⟩
      rw [← h, hk]
      rfl
    · rintro ⟨rfl, rfl⟩
      rfl
  exact if_congr key rfl rfl

/-- `[x_1 ⋯ x_k] h_a = 1` if `k = a` and `0` otherwise. -/
theorem coeff_onesExp_hsymmFun {R : Type*} [CommRing R] (a k : ℕ) :
    coeff (onesExp k) (hsymmFun R a) = if k = a then 1 else 0 := by
  classical
  rw [coeff_apply]
  simp only [hsymmFun, degree_onesExp]

/-- `[x_1 ⋯ x_k] e_a = 1` if `k = a` and `0` otherwise. -/
theorem coeff_onesExp_esymmFun {R : Type*} [CommRing R] (a k : ℕ) :
    coeff (onesExp k) (esymmFun R a) = if k = a then 1 else 0 := by
  classical
  rw [coeff_apply]
  simp only [esymmFun, degree_onesExp]
  have hle : ∀ i, onesExp k i ≤ 1 := fun i => by
    rw [onesExp_apply]
    split_ifs <;> omega
  exact if_congr (and_iff_left hle) rfl rfl

/-- `E(h_a) = tᵃ/a!`. -/
theorem mk_coeff_onesExp_hsymmFun (a : ℕ) :
    (PowerSeries.mk fun k => coeff (onesExp k) (hsymmFun ℚ a) / (k.factorial : ℚ)) =
      PowerSeries.C ((a.factorial : ℚ)⁻¹) * PowerSeries.X ^ a := by
  ext k
  rw [PowerSeries.coeff_mk, coeff_onesExp_hsymmFun, PowerSeries.coeff_C_mul_X_pow]
  split_ifs with h <;> simp [h]

/-- `E(e_a) = tᵃ/a!`. -/
theorem mk_coeff_onesExp_esymmFun (a : ℕ) :
    (PowerSeries.mk fun k => coeff (onesExp k) (esymmFun ℚ a) / (k.factorial : ℚ)) =
      PowerSeries.C ((a.factorial : ℚ)⁻¹) * PowerSeries.X ^ a := by
  ext k
  rw [PowerSeries.coeff_mk, coeff_onesExp_esymmFun, PowerSeries.coeff_C_mul_X_pow]
  split_ifs with h <;> simp [h]

/-- `∏_{a ∈ s} tᵃ/a! = t^{∑ s} / ∏_{a ∈ s} a!` for a multiset `s` of natural numbers. -/
theorem multiset_prod_map_C_mul_X_pow (s : Multiset ℕ) :
    (s.map fun a => PowerSeries.C ((a.factorial : ℚ)⁻¹) * PowerSeries.X ^ a).prod =
      PowerSeries.C ((s.map fun i => (i.factorial : ℚ)).prod⁻¹) * PowerSeries.X ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons,
      Multiset.sum_cons, mul_inv, map_mul, pow_add]
    ring

end OtherBases

end EnumerativeCombinatorics
