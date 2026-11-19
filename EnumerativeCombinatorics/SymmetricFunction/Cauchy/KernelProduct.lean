/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.MatrixCount
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.DualKernelProduct

/-!
# Section 7.5: the Cauchy kernel

Proposition 7.5.3 ((7.9), (7.10), p. 296) of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999): the product `∏_{i,j} (1 - x_i y_j)⁻¹` and the sums
`∑_{λ, μ} N_{λμ} m_λ(x) m_μ(y)` and `∑_λ m_λ(x) h_λ(y)` all converge to the Cauchy kernel.

Convergence is coefficientwise (`MvPowerSeries.WithPiTopology`) for any topology on the
coefficients: every coefficient of the partial products and partial sums is eventually constant.

For a finite set `S` of positions, the finite product `∏_{(i,j) ∈ S} (1 - x_i y_j)⁻¹` is the
generating function of the `ℕ`-matrices supported on `S`, counted by their row and column sums.
This follows by induction on `S` from the recurrence obtained by splitting the matrices according
to whether their entry at the new position `p` vanishes: those whose entry at `p` is positive are
in bijection, by subtracting `1` at `p`, with the matrices whose row and column sums are lowered by
`1` at the row and the column of `p`. Once `S` contains the product of the supports of the row and
column sums `a` and `b`, every matrix with these sums is supported on `S`, and the coefficient of
`x^a y^b` is `N_{ab}`.

## Main results

* `prod_inv_one_sub_coeff`: the coefficient of `x^a y^b` in the finite product
  `∏_{(i,j) ∈ S} (1 - x_i y_j)⁻¹` counts the `ℕ`-matrices supported on `S` with row sums `a`
  and column sums `b`.

The two statements of Proposition 7.5.3 themselves are in
`EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

open MvPowerSeries Finsupp Finset

namespace EnumerativeCombinatorics

open scoped MvPowerSeries.WithPiTopology

/-! ### Row and column sums -/

section RowCol

/-- The row sums of a sum of matrices are the sums of their row sums. -/
theorem rowSums_add (A B : ℕ × ℕ →₀ ℕ) : rowSums (A + B) = rowSums A + rowSums B :=
  mapDomain_add

/-- The column sums of a sum of matrices are the sums of their column sums. -/
theorem colSums_add (A B : ℕ × ℕ →₀ ℕ) : colSums (A + B) = colSums A + colSums B :=
  mapDomain_add

/-- The matrix with the single entry `n` at `p` has row sum `n` in row `p.1` and `0` elsewhere. -/
@[simp]
theorem rowSums_single (p : ℕ × ℕ) (n : ℕ) : rowSums (single p n) = single p.1 n :=
  mapDomain_single

/-- The matrix with the single entry `n` at `p` has column sum `n` in column `p.2` and `0`
elsewhere. -/
@[simp]
theorem colSums_single (p : ℕ × ℕ) (n : ℕ) : colSums (single p n) = single p.2 n :=
  mapDomain_single

/-- The zero matrix has all row sums zero. -/
@[simp]
theorem rowSums_zero : rowSums 0 = 0 := mapDomain_zero

/-- The zero matrix has all column sums zero. -/
@[simp]
theorem colSums_zero : colSums 0 = 0 := mapDomain_zero

/-- An entry of a matrix is at most the sum of its row. -/
theorem apply_le_rowSums_apply (A : ℕ × ℕ →₀ ℕ) (p : ℕ × ℕ) : A p ≤ rowSums A p.1 := by
  conv_rhs => rw [← erase_add_single p A]
  rw [rowSums_add, rowSums_single, Finsupp.add_apply, single_eq_same]
  exact Nat.le_add_left _ _

/-- An entry of a matrix is at most the sum of its column. -/
theorem apply_le_colSums_apply (A : ℕ × ℕ →₀ ℕ) (p : ℕ × ℕ) : A p ≤ colSums A p.2 := by
  conv_rhs => rw [← erase_add_single p A]
  rw [colSums_add, colSums_single, Finsupp.add_apply, single_eq_same]
  exact Nat.le_add_left _ _

/-- The row sums and the column sums of a matrix have the same total. -/
theorem degree_rowSums (A : ℕ × ℕ →₀ ℕ) : (rowSums A).degree = (colSums A).degree := by
  rw [rowSums, colSums, degree_mapDomain, degree_mapDomain]

/-- `N_{ab} = 0` unless `a` and `b` have the same total. -/
theorem natMatrixCount_eq_zero_of_degree_ne {a b : ℕ →₀ ℕ} (h : a.degree ≠ b.degree) :
    natMatrixCount a b = 0 := by
  rw [natMatrixCount, Nat.card_eq_zero]
  left
  exact ⟨fun ⟨A, ha, hb⟩ => h (by rw [← ha, ← hb, degree_rowSums])⟩

/-- A matrix with row sums `a` and column sums `b` is supported on `supp a × supp b`. -/
theorem support_subset_of_rowSums_colSums {A : ℕ × ℕ →₀ ℕ} {a b : ℕ →₀ ℕ} (ha : rowSums A = a)
    (hb : colSums A = b) : A.support ⊆ a.support ×ˢ b.support := by
  intro p hp
  have h1 := ha ▸ apply_le_rowSums_apply A p
  have h2 := hb ▸ apply_le_colSums_apply A p
  simp only [mem_product, Finsupp.mem_support_iff] at hp ⊢
  omega

/-- There are finitely many matrices with given row and column sums. -/
theorem finite_setOf_rowSums_colSums (a b : ℕ →₀ ℕ) :
    {A : ℕ × ℕ →₀ ℕ | rowSums A = a ∧ colSums A = b}.Finite := by
  classical
  let B : ℕ × ℕ →₀ ℕ :=
    onFinset (a.support ×ˢ b.support)
      (fun p => if p ∈ a.support ×ˢ b.support then a p.1 else 0)
      (fun p hp => by by_contra h; exact hp (if_neg h))
  refine (Set.finite_Iic B).subset ?_
  rintro A ⟨ha, hb⟩ p
  change A p ≤ B p
  simp only [B, onFinset_apply]
  split_ifs with hp
  · exact ha ▸ apply_le_rowSums_apply A p
  · by_contra hlt
    exact hp (support_subset_of_rowSums_colSums ha hb
      (Finsupp.mem_support_iff.2 (by omega)))

end RowCol

/-! ### Matrices supported on a finite set of positions -/

section Supported

/-- The `ℕ`-matrices supported on `S` with row sums `a` and column sums `b`. -/
def supportedNatMatrices (S : Finset (ℕ × ℕ)) (a b : ℕ →₀ ℕ) : Set (ℕ × ℕ →₀ ℕ) :=
  {A | A.support ⊆ S ∧ rowSums A = a ∧ colSums A = b}

/-- There are finitely many `ℕ`-matrices supported on `S` with given row and column sums. -/
theorem finite_supportedNatMatrices (S : Finset (ℕ × ℕ)) (a b : ℕ →₀ ℕ) :
    (supportedNatMatrices S a b).Finite :=
  (finite_setOf_rowSums_colSums a b).subset fun _ hA => hA.2

/-- Once `S` contains `supp a × supp b`, every matrix with row sums `a` and column sums `b` is
supported on `S`. -/
theorem ncard_supportedNatMatrices_of_subset {S : Finset (ℕ × ℕ)} {a b : ℕ →₀ ℕ}
    (hS : a.support ×ˢ b.support ⊆ S) :
    (supportedNatMatrices S a b).ncard = natMatrixCount a b := by
  rw [natMatrixCount, ← Nat.card_coe_set_eq]
  congr 2
  ext A
  exact ⟨fun h => h.2, fun h => ⟨(support_subset_of_rowSums_colSums h.1 h.2).trans hS, h⟩⟩

/-- The only matrix supported on `∅` is the zero matrix, whose row and column sums vanish. -/
theorem ncard_supportedNatMatrices_empty (a b : ℕ →₀ ℕ) :
    (supportedNatMatrices ∅ a b).ncard = if a = 0 ∧ b = 0 then 1 else 0 := by
  have : supportedNatMatrices ∅ a b = {A | A = 0 ∧ 0 = a ∧ 0 = b} := by
    ext A
    simp only [supportedNatMatrices, Finset.subset_empty, support_eq_empty, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨rfl, ha, hb⟩ <;> simp_all
  rw [this]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [show {A : ℕ × ℕ →₀ ℕ | A = 0 ∧ (0 : ℕ →₀ ℕ) = 0 ∧ (0 : ℕ →₀ ℕ) = 0} = {0} by simp,
      Set.ncard_singleton]
  · rw [show {A : ℕ × ℕ →₀ ℕ | A = 0 ∧ 0 = a ∧ 0 = b} = ∅ from ?_, Set.ncard_empty]
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, ha, hb⟩
    exact h ⟨ha.symm, hb.symm⟩

/-- Matrices supported on `insert p S` with vanishing entry at `p` are those supported on `S`. -/
theorem supportedNatMatrices_insert_inter {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∉ S)
    (a b : ℕ →₀ ℕ) :
    supportedNatMatrices (insert p S) a b ∩ {A | A p = 0} = supportedNatMatrices S a b := by
  ext A
  simp only [supportedNatMatrices, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hA, ha, hb⟩, h0⟩
    refine ⟨fun q hq => ?_, ha, hb⟩
    rcases Finset.mem_insert.1 (hA hq) with rfl | hq'
    · exact absurd h0 (Finsupp.mem_support_iff.1 hq)
    · exact hq'
  · rintro ⟨hA, ha, hb⟩
    exact ⟨⟨hA.trans (Finset.subset_insert _ _), ha, hb⟩,
      by_contra fun h0 => hp (hA (Finsupp.mem_support_iff.2 h0))⟩

/-- Adding `1` at `p` identifies the matrices with row sums `a - e_{p.1}` and column sums
`b - e_{p.2}` with those with sums `a`, `b` and nonzero entry at `p`. -/
theorem image_add_single_supportedNatMatrices (S : Finset (ℕ × ℕ)) {p : ℕ × ℕ} {a b : ℕ →₀ ℕ}
    (h : 1 ≤ a p.1 ∧ 1 ≤ b p.2) :
    (· + single p 1) '' supportedNatMatrices (insert p S) (a - single p.1 1) (b - single p.2 1) =
      supportedNatMatrices (insert p S) a b \ {A | A p = 0} := by
  ext A
  simp only [supportedNatMatrices, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨A', ⟨hA', ha', hb'⟩, rfl⟩
    refine ⟨⟨(support_add).trans (Finset.union_subset hA' ?_), ?_, ?_⟩, by simp⟩
    · exact (support_single_subset).trans (by simp)
    · rw [rowSums_add, ha', rowSums_single, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h.1)]
    · rw [colSums_add, hb', colSums_single, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h.2)]
  · rintro ⟨⟨hA, ha, hb⟩, h0⟩
    have hle : single p 1 ≤ A := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
    refine ⟨A - single p 1, ⟨(support_mono tsub_le_self).trans hA, ?_, ?_⟩,
      tsub_add_cancel_of_le hle⟩
    · rw [← ha, ← rowSums_single]
      conv_rhs => rw [← tsub_add_cancel_of_le hle]
      rw [rowSums_add, add_tsub_cancel_right]
    · rw [← hb, ← colSums_single]
      conv_rhs => rw [← tsub_add_cancel_of_le hle]
      rw [colSums_add, add_tsub_cancel_right]

/-- If `a p.1 = 0` or `b p.2 = 0`, every matrix with sums `a`, `b` vanishes at `p`. -/
theorem supportedNatMatrices_sdiff_eq_empty {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {a b : ℕ →₀ ℕ}
    (h : ¬(1 ≤ a p.1 ∧ 1 ≤ b p.2)) :
    supportedNatMatrices S a b \ {A | A p = 0} = ∅ := by
  ext A
  simp only [supportedNatMatrices, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and, not_not]
  rintro ⟨_, ha, hb⟩
  have h1 := ha ▸ apply_le_rowSums_apply A p
  have h2 := hb ▸ apply_le_colSums_apply A p
  omega

/-- The recurrence for matrices supported on `insert p S`: split them by whether their entry at
`p` vanishes. -/
theorem ncard_supportedNatMatrices_insert {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∉ S)
    (a b : ℕ →₀ ℕ) :
    (supportedNatMatrices (insert p S) a b).ncard = (supportedNatMatrices S a b).ncard +
      if 1 ≤ a p.1 ∧ 1 ≤ b p.2 then
        (supportedNatMatrices (insert p S) (a - single p.1 1) (b - single p.2 1)).ncard
      else 0 := by
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard _ {A | A p = 0}
    (finite_supportedNatMatrices _ a b), supportedNatMatrices_insert_inter hp]
  split_ifs with h
  · rw [← image_add_single_supportedNatMatrices S h,
      Set.ncard_image_of_injective _ (add_left_injective (single p 1))]
  · rw [supportedNatMatrices_sdiff_eq_empty h, Set.ncard_empty]

end Supported

/-! ### Finite products of the factors `(1 - x_i y_j)⁻¹` -/

section FiniteProduct

variable (K : Type*) [Field K]

/-- The generating function of the `ℕ`-matrices supported on `S`: the coefficient of `x^a y^b`
is the number of those with row sums `a` and column sums `b`. -/
noncomputable def supportedCauchyKernel (S : Finset (ℕ × ℕ)) : MvPowerSeries (ℕ ⊕ ℕ) K :=
  fun d => ((supportedNatMatrices S (sumFinsuppEquivProdFinsupp d).1
    (sumFinsuppEquivProdFinsupp d).2).ncard : K)

/-- The coefficient of `x^a y^b` in `supportedCauchyKernel K S` is the number of `ℕ`-matrices
supported on `S` with row sums `a` and column sums `b`. -/
theorem coeff_supportedCauchyKernel (S : Finset (ℕ × ℕ)) (d : ℕ ⊕ ℕ →₀ ℕ) :
    coeff d (supportedCauchyKernel K S) = ((supportedNatMatrices S
      (sumFinsuppEquivProdFinsupp d).1 (sumFinsuppEquivProdFinsupp d).2).ncard : K) :=
  rfl

/-- The product `x_i y_j` is the monomial with exponent `1` at `x_i` and at `y_j`. -/
theorem X_inl_mul_X_inr (i j : ℕ) :
    (X (Sum.inl i) * X (Sum.inr j) : MvPowerSeries (ℕ ⊕ ℕ) K) =
      monomial (single (Sum.inl i) 1 + single (Sum.inr j) 1) 1 := by
  rw [X_def, X_def, monomial_mul_monomial, one_mul]

/-- The exponent of `x_i y_j` is at most `d` if and only if the `x`-part of `d` is positive at `i`
and the `y`-part of `d` is positive at `j`. -/
theorem single_inl_add_single_inr_le_iff (i j : ℕ) (d : ℕ ⊕ ℕ →₀ ℕ) :
    single (Sum.inl i) 1 + single (Sum.inr j) 1 ≤ d ↔
      1 ≤ (sumFinsuppEquivProdFinsupp d).1 i ∧ 1 ≤ (sumFinsuppEquivProdFinsupp d).2 j := by
  rw [fst_sumFinsuppEquivProdFinsupp, snd_sumFinsuppEquivProdFinsupp]
  constructor
  · intro h
    exact ⟨by simpa using h (Sum.inl i), by simpa using h (Sum.inr j)⟩
  · rintro ⟨h1, h2⟩ x
    rcases x with x | x <;> by_cases hx : i = x <;> by_cases hy : j = x <;>
      simp_all

/-- Subtracting the exponent of `x_i y_j` from `d` lowers its `x`-part by `1` at `i` and its
`y`-part by `1` at `j`. -/
theorem sumFinsuppEquivProdFinsupp_sub (i j : ℕ) (d : ℕ ⊕ ℕ →₀ ℕ) :
    sumFinsuppEquivProdFinsupp (d - (single (Sum.inl i) 1 + single (Sum.inr j) 1)) =
      ((sumFinsuppEquivProdFinsupp d).1 - single i 1,
        (sumFinsuppEquivProdFinsupp d).2 - single j 1) := by
  ext x
  · rw [fst_sumFinsuppEquivProdFinsupp, tsub_apply, tsub_apply, fst_sumFinsuppEquivProdFinsupp]
    by_cases hx : i = x <;> simp [hx]
  · rw [snd_sumFinsuppEquivProdFinsupp, tsub_apply, tsub_apply, snd_sumFinsuppEquivProdFinsupp]
    by_cases hx : j = x <;> simp [hx]

/-- The generating function of the matrices supported on `∅` is `1`. -/
theorem supportedCauchyKernel_empty : supportedCauchyKernel K ∅ = 1 := by
  classical
  ext d
  rw [coeff_supportedCauchyKernel, ncard_supportedNatMatrices_empty, coeff_one]
  have : (sumFinsuppEquivProdFinsupp d).1 = 0 ∧ (sumFinsuppEquivProdFinsupp d).2 = 0 ↔ d = 0 := by
    constructor
    · rintro ⟨h1, h2⟩
      ext (x | x)
      · simpa [fst_sumFinsuppEquivProdFinsupp] using DFunLike.congr_fun h1 x
      · simpa [snd_sumFinsuppEquivProdFinsupp] using DFunLike.congr_fun h2 x
    · rintro rfl
      constructor <;> ext x <;> simp
  by_cases hd : d = 0
  · rw [if_pos hd, if_pos (this.2 hd), Nat.cast_one]
  · rw [if_neg hd, if_neg (fun h => hd (this.1 h)), Nat.cast_zero]

/-- Adding the position `p` to `S` multiplies the generating function by `(1 - x_i y_j)⁻¹`. -/
theorem supportedCauchyKernel_eq_mul_insert {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∉ S) :
    supportedCauchyKernel K S =
      (1 - X (Sum.inl p.1) * X (Sum.inr p.2)) * supportedCauchyKernel K (insert p S) := by
  ext d
  rw [sub_mul, one_mul, map_sub, X_inl_mul_X_inr, coeff_monomial_mul,
    coeff_supportedCauchyKernel, coeff_supportedCauchyKernel,
    ncard_supportedNatMatrices_insert hp]
  by_cases h : 1 ≤ (sumFinsuppEquivProdFinsupp d).1 p.1 ∧ 1 ≤ (sumFinsuppEquivProdFinsupp d).2 p.2
  · rw [if_pos h, if_pos ((single_inl_add_single_inr_le_iff _ _ _).2 h), one_mul,
      coeff_supportedCauchyKernel, sumFinsuppEquivProdFinsupp_sub, Nat.cast_add]
    ring
  · rw [if_neg h, if_neg (mt (single_inl_add_single_inr_le_iff _ _ _).1 h)]
    simp

/-- The finite product `∏_{(i,j) ∈ S} (1 - x_i y_j)⁻¹` is the generating function of the
`ℕ`-matrices supported on `S`. -/
theorem prod_inv_one_sub_eq_supportedCauchyKernel (S : Finset (ℕ × ℕ)) :
    ∏ p ∈ S, (1 - X (Sum.inl p.1) * X (Sum.inr p.2) : MvPowerSeries (ℕ ⊕ ℕ) K)⁻¹ =
      supportedCauchyKernel K S := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty, supportedCauchyKernel_empty]
  | insert p S hp ih =>
    rw [prod_insert hp, ih, supportedCauchyKernel_eq_mul_insert K hp, ← mul_assoc,
      MvPowerSeries.inv_mul_cancel _ (by simp), one_mul]

/-- The coefficient of `x^a y^b` in `∏_{(i,j) ∈ S} (1 - x_i y_j)⁻¹` is the number of
`ℕ`-matrices supported on `S` with row sums `a` and column sums `b`. -/
theorem prod_inv_one_sub_coeff (S : Finset (ℕ × ℕ)) (d : ℕ ⊕ ℕ →₀ ℕ) :
    coeff d (∏ p ∈ S, (1 - X (Sum.inl p.1) * X (Sum.inr p.2) : MvPowerSeries (ℕ ⊕ ℕ) K)⁻¹) =
      ((supportedNatMatrices S (sumFinsuppEquivProdFinsupp d).1
        (sumFinsuppEquivProdFinsupp d).2).ncard : K) := by
  rw [prod_inv_one_sub_eq_supportedCauchyKernel, coeff_supportedCauchyKernel]

end FiniteProduct

/-! ### Coefficients of `m_λ` -/

section MonomialSymm

/-- The coefficient of `x^a` in `m_μ` is `1` when the multiset of nonzero exponents of `a` is
`μ`. -/
theorem coeff_monomialSymm_of_eq {R : Type*} [CommRing R] {n : ℕ} {μ : n.Partition}
    {a : ℕ →₀ ℕ} (h : expMultiset a = μ.parts) : coeff a (monomialSymm R μ) = 1 := by
  rw [coeff_monomialSymm_eq_ite, if_pos h]

/-- The coefficient of `x^a` in `m_μ` is `0` when the multiset of nonzero exponents of `a` is not
`μ`. -/
theorem coeff_monomialSymm_of_ne {R : Type*} [CommRing R] {n : ℕ} {μ : n.Partition}
    {a : ℕ →₀ ℕ} (h : expMultiset a ≠ μ.parts) : coeff a (monomialSymm R μ) = 0 := by
  rw [coeff_monomialSymm_eq_ite, if_neg h]

end MonomialSymm

end EnumerativeCombinatorics
