/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basis.Elementary

/-!
# The dual Cauchy kernel

Proposition 7.4.3 ((7.4), (7.5), p. 292) of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999): the product `∏_{i,j} (1 + x_i y_j)`, the sum
`∑_{λ, μ} M_{λμ} m_λ(x) m_μ(y)` and the sum `∑_λ m_λ(x) e_λ(y)` all converge, coefficientwise, to
the dual Cauchy kernel `dualCauchyKernel R`, whose coefficient of `x^a y^b` is `M_{ab}`.

Expanding `∏_{(i,j) ∈ s} (1 + x_i y_j) = ∑_{t ⊆ s} ∏_{(i,j) ∈ t} x_i y_j`, the coefficient of
`x^a y^b` counts the sets `t ⊆ s` of positions whose row and column counts are `a` and `b`, that
is the `(0,1)`-matrices with support in `s`, row sums `a` and column sums `b`; once `s` contains
`supp a × supp b` this is `M_{ab}`.

## Main results

* `hasProd_of_forall_coeff_prod_eq`, `hasSum_of_forall_coeff_sum_eq`: in
  `MvPowerSeries.WithPiTopology`, for any topology on the coefficients, a product (a sum)
  converges to `a` as soon as each coefficient of the partial products (sums) is eventually
  that of `a`.
* `hasSum_of_coeff_eq_sum`: a sum whose terms have, in each coefficient, only finitely many
  nonzero values converges to the coefficientwise finite sum.
* `hasProd_one_add_of_coeff_prod_eq_zero`: the convergence of `∏ (1 + g i)`.
* `hasProd_one_add_X_inl_mul_X_inr_dualCauchyKernel`: the product in (7.4).

The two statements of Proposition 7.4.3 themselves are in
`EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset
open scoped MvPowerSeries.WithPiTopology

/-! ### Convergence of products and sums of power series -/

section Convergence

variable {σ ι R : Type*} [CommSemiring R] [TopologicalSpace R]

/-- A product of power series converges to `a` in the pi topology, for any topology on the
coefficients, if every coefficient of the partial products is eventually that of `a`. -/
theorem hasProd_of_forall_coeff_prod_eq {f : ι → MvPowerSeries σ R} {a : MvPowerSeries σ R}
    (h : ∀ d, ∃ T : Finset ι, ∀ s, T ⊆ s → coeff d (∏ i ∈ s, f i) = coeff d a) :
    HasProd f a := by
  unfold HasProd
  rw [SummationFilter.unconditional_filter, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  obtain ⟨T, hT⟩ := h d
  exact tendsto_atTop_of_eventually_const (i₀ := T) hT

/-- A sum of power series converges to `a` in the pi topology, for any topology on the
coefficients, if every coefficient of the partial sums is eventually that of `a`. -/
theorem hasSum_of_forall_coeff_sum_eq {f : ι → MvPowerSeries σ R} {a : MvPowerSeries σ R}
    (h : ∀ d, ∃ T : Finset ι, ∀ s, T ⊆ s → coeff d (∑ i ∈ s, f i) = coeff d a) :
    HasSum f a := by
  unfold HasSum
  rw [SummationFilter.unconditional_filter, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  obtain ⟨T, hT⟩ := h d
  exact tendsto_atTop_of_eventually_const (i₀ := T) hT

/-- If the coefficient of `x^d` in `f i` vanishes outside the finite set `T d`, then `∑ i, f i`
converges to the series whose coefficient of `x^d` is `∑_{i ∈ T d} [x^d] f i`. -/
theorem hasSum_of_coeff_eq_sum {f : ι → MvPowerSeries σ R} {a : MvPowerSeries σ R}
    (T : (σ →₀ ℕ) → Finset ι) (hT : ∀ d, ∀ i ∉ T d, coeff d (f i) = 0)
    (ha : ∀ d, coeff d a = ∑ i ∈ T d, coeff d (f i)) : HasSum f a :=
  hasSum_of_forall_coeff_sum_eq fun d => ⟨T d, fun s hs => by
    rw [map_sum, ha]
    exact (Finset.sum_subset hs fun i _ hi => hT d i hi).symm⟩

/-- If the coefficient of `x^d` in `∏_{i ∈ t} g i` vanishes unless `t ⊆ T d`, then
`∏ i, (1 + g i)` converges to the series whose coefficient of `x^d` is
`∑_{t ⊆ T d} [x^d] ∏_{i ∈ t} g i`. -/
theorem hasProd_one_add_of_coeff_prod_eq_zero {g : ι → MvPowerSeries σ R}
    {a : MvPowerSeries σ R} (T : (σ →₀ ℕ) → Finset ι)
    (hT : ∀ d (t : Finset ι), ¬ t ⊆ T d → coeff d (∏ i ∈ t, g i) = 0)
    (ha : ∀ d, coeff d a = ∑ t ∈ (T d).powerset, coeff d (∏ i ∈ t, g i)) :
    HasProd (fun i => 1 + g i) a :=
  hasProd_of_forall_coeff_prod_eq fun d => ⟨T d, fun s hs => by
    rw [Finset.prod_one_add, map_sum, ha]
    exact (Finset.sum_subset (Finset.powerset_mono.mpr hs) fun t _ ht =>
      hT d t fun h => ht (Finset.mem_powerset.mpr h)).symm⟩

end Convergence

/-! ### `(0,1)`-matrices as finite sets of positions -/

section ZeroOne

open Finsupp

/-- The `(0,1)`-matrix with support `t`. -/
noncomputable def zeroOneMatrixOfFinset (t : Finset (ℕ × ℕ)) : ℕ × ℕ →₀ ℕ := ∑ p ∈ t, single p 1

/-- The `(i,j)` entry of the `(0,1)`-matrix with support `t` is `1` if `(i,j) ∈ t` and `0`
otherwise. -/
theorem zeroOneMatrixOfFinset_apply (t : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    zeroOneMatrixOfFinset t p = if p ∈ t then 1 else 0 := by
  simp [zeroOneMatrixOfFinset, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The matrix `zeroOneMatrixOfFinset t` is a `(0,1)`-matrix. -/
theorem isZeroOneMatrix_zeroOneMatrixOfFinset (t : Finset (ℕ × ℕ)) :
    IsZeroOneMatrix (zeroOneMatrixOfFinset t) := fun p => by
  rw [zeroOneMatrixOfFinset_apply]
  split_ifs <;> simp

/-- The support of `zeroOneMatrixOfFinset t` is `t`. -/
@[simp]
theorem support_zeroOneMatrixOfFinset (t : Finset (ℕ × ℕ)) :
    (zeroOneMatrixOfFinset t).support = t := by
  ext p
  simp [zeroOneMatrixOfFinset_apply]

/-- A `(0,1)`-matrix is the `(0,1)`-matrix with its own support. -/
theorem zeroOneMatrixOfFinset_support {A : ℕ × ℕ →₀ ℕ} (hA : IsZeroOneMatrix A) :
    zeroOneMatrixOfFinset A.support = A := by
  ext p
  rw [zeroOneMatrixOfFinset_apply]
  have := hA p
  by_cases hp : A p = 0
  · simp [hp]
  · simp only [Finsupp.mem_support_iff, ne_eq, hp, not_false_eq_true, if_true]
    omega

/-- The `i`-th row sum of `zeroOneMatrixOfFinset t` is the number of elements of `t` in row `i`. -/
theorem rowSums_zeroOneMatrixOfFinset_apply (t : Finset (ℕ × ℕ)) (i : ℕ) :
    rowSums (zeroOneMatrixOfFinset t) i = #{p ∈ t | p.1 = i} := by
  simp [rowSums, zeroOneMatrixOfFinset, Finsupp.mapDomain_finsetSum, Finsupp.finsetSum_apply,
    Finsupp.single_apply]

/-- The `j`-th column sum of `zeroOneMatrixOfFinset t` is the number of elements of `t` in column
`j`. -/
theorem colSums_zeroOneMatrixOfFinset_apply (t : Finset (ℕ × ℕ)) (j : ℕ) :
    colSums (zeroOneMatrixOfFinset t) j = #{p ∈ t | p.2 = j} := by
  simp [colSums, zeroOneMatrixOfFinset, Finsupp.mapDomain_finsetSum, Finsupp.finsetSum_apply,
    Finsupp.single_apply]

/-- The exponent of `∏_{(i,j) ∈ t} x_i y_j` in `MvPowerSeries (ℕ ⊕ ℕ) R`. -/
noncomputable def finsetExp (t : Finset (ℕ × ℕ)) : ℕ ⊕ ℕ →₀ ℕ :=
  ∑ p ∈ t, (single (Sum.inl p.1) 1 + single (Sum.inr p.2) 1)

/-- The exponent of `x_i` in `∏_{(i,j) ∈ t} x_i y_j` counts the elements of `t` in row `i`. -/
theorem finsetExp_inl (t : Finset (ℕ × ℕ)) (i : ℕ) :
    finsetExp t (Sum.inl i) = #{p ∈ t | p.1 = i} := by
  simp [finsetExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The exponent of `y_j` in `∏_{(i,j) ∈ t} x_i y_j` counts the elements of `t` in column `j`. -/
theorem finsetExp_inr (t : Finset (ℕ × ℕ)) (j : ℕ) :
    finsetExp t (Sum.inr j) = #{p ∈ t | p.2 = j} := by
  simp [finsetExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The product `∏_{(i,j) ∈ t} x_i y_j` is the monomial with exponent `finsetExp t`. -/
theorem prod_X_inl_mul_X_inr (R : Type*) [CommSemiring R] (t : Finset (ℕ × ℕ)) :
    ∏ p ∈ t, (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPowerSeries (ℕ ⊕ ℕ) R) =
      monomial (finsetExp t) 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [finsetExp]
  | insert p t hp ih =>
    simp only [finsetExp] at ih ⊢
    rw [prod_insert hp, ih, sum_insert hp, X_def, X_def, monomial_mul_monomial,
      monomial_mul_monomial, mul_one, mul_one]

/-- `∏_{(i,j) ∈ t} x_i y_j = x^a y^b` iff the `(0,1)`-matrix with support `t` has row sums `a`
and column sums `b`. -/
theorem finsetExp_eq_iff (t : Finset (ℕ × ℕ)) (d : ℕ ⊕ ℕ →₀ ℕ) :
    finsetExp t = d ↔ rowSums (zeroOneMatrixOfFinset t) = (sumFinsuppEquivProdFinsupp d).1 ∧
      colSums (zeroOneMatrixOfFinset t) = (sumFinsuppEquivProdFinsupp d).2 := by
  constructor
  · rintro rfl
    constructor <;> ext i <;>
      simp [rowSums_zeroOneMatrixOfFinset_apply, colSums_zeroOneMatrixOfFinset_apply,
        finsetExp_inl, finsetExp_inr]
  · rintro ⟨h1, h2⟩
    ext (i | j)
    · have := DFunLike.congr_fun h1 i
      rw [rowSums_zeroOneMatrixOfFinset_apply, fst_sumFinsuppEquivProdFinsupp] at this
      rw [finsetExp_inl, this]
    · have := DFunLike.congr_fun h2 j
      rw [colSums_zeroOneMatrixOfFinset_apply, snd_sumFinsuppEquivProdFinsupp] at this
      rw [finsetExp_inr, this]

/-- If `∏_{(i,j) ∈ t} x_i y_j = x^a y^b`, then `t ⊆ supp a × supp b`. -/
theorem subset_of_finsetExp_eq {t : Finset (ℕ × ℕ)} {d : ℕ ⊕ ℕ →₀ ℕ} (h : finsetExp t = d) :
    t ⊆ (sumFinsuppEquivProdFinsupp d).1.support ×ˢ (sumFinsuppEquivProdFinsupp d).2.support := by
  intro p hp
  simp only [mem_product, Finsupp.mem_support_iff, fst_sumFinsuppEquivProdFinsupp,
    snd_sumFinsuppEquivProdFinsupp, ← h, finsetExp_inl, finsetExp_inr, ne_eq,
    Finset.card_eq_zero, ← Finset.nonempty_iff_ne_empty]
  exact ⟨⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩, ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩⟩

/-- `M_{ab}` counts the sets `t ⊆ s` of positions with `∏_{(i,j) ∈ t} x_i y_j = x^a y^b`, once
`s ⊇ supp a × supp b`. -/
theorem zeroOneMatrixCount_eq_card_filter_finsetExp (d : ℕ ⊕ ℕ →₀ ℕ) {s : Finset (ℕ × ℕ)}
    (hs : (sumFinsuppEquivProdFinsupp d).1.support ×ˢ (sumFinsuppEquivProdFinsupp d).2.support ⊆
      s) :
    zeroOneMatrixCount (sumFinsuppEquivProdFinsupp d).1 (sumFinsuppEquivProdFinsupp d).2 =
      #{t ∈ s.powerset | finsetExp t = d} := by
  rw [zeroOneMatrixCount, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  have key : ∀ A : {A : ℕ × ℕ →₀ ℕ // IsZeroOneMatrix A ∧
      rowSums A = (sumFinsuppEquivProdFinsupp d).1 ∧ colSums A = (sumFinsuppEquivProdFinsupp d).2},
      finsetExp A.1.support = d := fun A =>
    (finsetExp_eq_iff _ _).mpr (by rw [zeroOneMatrixOfFinset_support A.2.1]; exact A.2.2)
  exact
    { toFun := fun A => ⟨A.1.support, mem_filter.mpr
        ⟨mem_powerset.mpr ((subset_of_finsetExp_eq (key A)).trans hs), key A⟩⟩
      invFun := fun t => ⟨zeroOneMatrixOfFinset t, isZeroOneMatrix_zeroOneMatrixOfFinset t,
        (finsetExp_eq_iff _ _).mp (mem_filter.mp t.2).2⟩
      left_inv := fun A => Subtype.ext (zeroOneMatrixOfFinset_support A.2.1)
      right_inv := fun t => Subtype.ext (support_zeroOneMatrixOfFinset t) }

/-- `M_{ab} = 0` unless `|a| = |b|`. -/
theorem zeroOneMatrixCount_eq_zero_of_degree_ne {a b : ℕ →₀ ℕ} (h : a.degree ≠ b.degree) :
    zeroOneMatrixCount a b = 0 := by
  rw [zeroOneMatrixCount, Nat.card_eq_zero]
  left
  constructor
  rintro ⟨A, -, ha, hb⟩
  apply h
  rw [← ha, ← hb, rowSums, colSums, degree_mapDomain, degree_mapDomain]

end ZeroOne

/-! ### Partitions from exponent vectors -/

section ExpPartition

/-- If the nonzero entries of `a` are the parts of `λ ⊢ n`, then `|a| = n`. -/
theorem degree_eq_of_expMultiset_eq_parts {a : ℕ →₀ ℕ} {n : ℕ} {l : n.Partition}
    (h : expMultiset a = l.parts) : a.degree = n := by
  rw [← l.parts_sum, ← h, expMultiset, ← Finset.sum_eq_multiset_sum]
  rfl

/-- The partition of `n = |a|` whose parts are the nonzero entries of `a`. -/
def partitionOfExp (a : ℕ →₀ ℕ) {n : ℕ} (h : a.degree = n) : n.Partition where
  parts := expMultiset a
  parts_pos := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  parts_sum := by
    rw [← h, expMultiset, ← Finset.sum_eq_multiset_sum]
    rfl

/-- The parts of `partitionOfExp a h` are the nonzero entries of `a`. -/
@[simp]
theorem parts_partitionOfExp (a : ℕ →₀ ℕ) {n : ℕ} (h : a.degree = n) :
    (partitionOfExp a h).parts = expMultiset a :=
  rfl

/-- At most one `λ ∈ Par` has the nonzero entries of `a` as its parts. -/
theorem par_eq_of_expMultiset_eq_parts {a : ℕ →₀ ℕ} {l l' : Par} (h : expMultiset a = l.2.parts)
    (h' : expMultiset a = l'.2.parts) : l = l' := by
  obtain ⟨n, l⟩ := l
  obtain ⟨n', l'⟩ := l'
  obtain rfl : n = n' :=
    (degree_eq_of_expMultiset_eq_parts h).symm.trans (degree_eq_of_expMultiset_eq_parts h')
  exact congrArg (Sigma.mk n) (Nat.Partition.ext (h.symm.trans h'))

/-- The coefficient of `x^a` in `m_λ` is `1` if the nonzero entries of `a` are the parts of `λ`,
and `0` otherwise. -/
theorem coeff_monomialSymm_eq_ite (R : Type*) [CommRing R] (a : ℕ →₀ ℕ) {n : ℕ}
    (l : n.Partition) :
    coeff a (monomialSymm R l) = if expMultiset a = l.parts then 1 else 0 := by
  rw [coeff_apply, monomialSymm]

end ExpPartition

/-! ### Proposition 7.4.3 -/

section DualCauchy

variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- The product `∏_{i,j ≥ 1} (1 + x_i y_j)` converges to the dual Cauchy kernel. -/
theorem hasProd_one_add_X_inl_mul_X_inr_dualCauchyKernel :
    HasProd (fun p : ℕ × ℕ =>
        (1 + X (Sum.inl p.1) * X (Sum.inr p.2) : MvPowerSeries (ℕ ⊕ ℕ) R))
      (dualCauchyKernel R) := by
  classical
  refine hasProd_one_add_of_coeff_prod_eq_zero (g := fun p : ℕ × ℕ =>
    (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPowerSeries (ℕ ⊕ ℕ) R))
    (fun d => (Finsupp.sumFinsuppEquivProdFinsupp d).1.support ×ˢ
      (Finsupp.sumFinsuppEquivProdFinsupp d).2.support) ?_ ?_
  · intro d t ht
    rw [prod_X_inl_mul_X_inr, coeff_monomial, if_neg]
    rintro rfl
    exact ht (subset_of_finsetExp_eq rfl)
  · intro d
    simp only [prod_X_inl_mul_X_inr, coeff_monomial, @eq_comm _ d]
    rw [Finset.sum_boole, ← zeroOneMatrixCount_eq_card_filter_finsetExp d subset_rfl]
    rfl

end DualCauchy

end EnumerativeCombinatorics
