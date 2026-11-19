/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basis.Elementary
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.Basis.ElementaryComplete
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.RestrictVars

/-!
# Complete homogeneous symmetric functions

Section 7.5 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 294-295, up to
Proposition 7.5.3:

* (7.6): `h_n = ∑_{λ ⊢ n} m_λ`, and `h_n`, `h_λ` lie in `Λⁿ_R`;
* Proposition 7.5.1: the coefficient of `x^α` in `h_λ` is the number `N_{λα}` of `ℕ`-matrices
  with `row(A) = λ` and `col(A) = α`, so that `h_λ = ∑_{μ ⊢ n} N_{λμ} m_μ` ((7.7));
* Corollary 7.5.2: `N_{λμ} = N_{μλ}`;
* (7.8) and the display after it: `e_k(1ⁿ) = (n choose k)` and `h_k(1ⁿ) = ((n multichoose k))`.

The objects `h_n` (`hsymmFun`), `h_λ` (`hsymmPartFun`), `N_{αβ}` (`natMatrixCount`) and `f(1ⁿ)`
(`evalOnes`) are in `EnumerativeCombinatorics.Definitions`. The book works over `ℚ`; every
statement here holds over any commutative ring `R`. Variables are `0`-indexed: the book's `x_i` is
`X (i - 1)` and its `λ_i` is `partitionPart λ (i - 1)`.

## Proofs

The coefficient of `x^α` in a product `∏_{i} h_{a_i}` is a sum over the ways of writing
`α = ∑_i β_i` with `β_i` of degree `a_i`; currying an `ℕ`-matrix `A` into its rows identifies
these decompositions with the matrices with `row(A) = a` and `col(A) = α`
(`coeff_prod_hsymmFun_eq_natMatrixCount`). Transposing a matrix swaps its row and column sums,
which gives `N_{ab} = N_{ba}` (`natMatrixCount_comm`). Finally `f(1ⁿ)` of a homogeneous series of
degree `k` is the sum of its coefficients over the weak compositions of `k` supported on the first
`n` variables (`evalOnes_eq_sum_finsuppAntidiag`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

variable (R : Type*) [CommRing R]

/-- (7.6), p. 294: `h_n = ∑_{λ ⊢ n} m_λ`. -/
@[enumerative_combinatorics "lem_7_5_p294_hsymm_eq_sum_monomialSymm"]
theorem hsymmFun_eq_sum_monomialSymm (n : ℕ) :
    hsymmFun R n = ∑ μ : n.Partition, monomialSymm R μ := by
  classical
  ext d
  rw [coeff_hsymmFun, map_sum]
  simp only [coeff_monomialSymm]
  rw [Finset.sum_boole]
  split_ifs with h
  · let μ0 : n.Partition :=
      ⟨expMultiset d, fun hx => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi),
        by rw [← degree_eq_sum_expMultiset, h]⟩
    have hμ : (Finset.univ.filter fun μ : n.Partition => expMultiset d = μ.parts) = {μ0} := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hμ => Nat.Partition.ext hμ.symm, fun h => congrArg Nat.Partition.parts h.symm⟩
    rw [hμ, Finset.card_singleton, Nat.cast_one]
  · have hμ : (Finset.univ.filter fun μ : n.Partition => expMultiset d = μ.parts) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun μ _ hμ => h ?_
      rw [degree_eq_sum_expMultiset, hμ, μ.parts_sum]
    rw [hμ, Finset.card_empty, Nat.cast_zero]

/-- `h_n ∈ Λⁿ_R` (p. 294). -/
@[enumerative_combinatorics "lem_7_5_p294_hsymm_mem"]
theorem hsymmFun_mem_symmetricFunctionsDeg (n : ℕ) :
    hsymmFun R n ∈ symmetricFunctionsDeg R n := by
  rw [hsymmFun_eq_sum_monomialSymm]
  exact Submodule.sum_mem _ fun μ _ => monomialSymm_mem_symmetricFunctionsDeg R μ

/-- `h_λ ∈ Λⁿ_R` for `λ ⊢ n` (p. 294). -/
@[enumerative_combinatorics "lem_7_5_p294_hsymm_mem"]
theorem hsymmPartFun_mem_symmetricFunctionsDeg {n : ℕ} (l : n.Partition) :
    hsymmPartFun R l ∈ symmetricFunctionsDeg R n := by
  have := symmetricFunctionsDeg_gradedMonoid R
  have key : ∀ s : Multiset ℕ, (s.map (hsymmFun R)).prod ∈ symmetricFunctionsDeg R s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using SetLike.one_mem_graded (symmetricFunctionsDeg R)
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      exact SetLike.mul_mem_graded (hsymmFun_mem_symmetricFunctionsDeg R a) ih
  have := key l.parts
  rwa [l.parts_sum] at this

section

open Finset

/-! ### Rows and columns of an `ℕ`-matrix -/

/-- The `i`-th row sum of an `ℕ`-matrix is the degree of its `i`-th row. -/
theorem rowSums_apply (A : ℕ × ℕ →₀ ℕ) (i : ℕ) : rowSums A i = (A.curry i).degree := by
  classical
  have hrow : rowSums A = A.curry.sum fun i r => Finsupp.single i r.degree := by
    rw [rowSums, Finsupp.mapDomain,
      ← Finsupp.sum_curry_index A (fun i _ c => Finsupp.single i c)]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.degree_apply, Finsupp.single_finsetSum]
    rfl
  rw [hrow, Finsupp.sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finsupp.sum, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

/-- `N_{aα}` counts the families of rows `(β_i)_{i ∈ supp a}` with `|β_i| = a_i` and
`∑ β_i = α`. -/
private theorem natMatrixCount_eq_card (a α : ℕ →₀ ℕ) :
    natMatrixCount a α = #{l ∈ a.support.finsuppAntidiag α |
      ∀ i ∈ a.support, (l i).degree = a i} := by
  classical
  rw [natMatrixCount, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Finsupp.curryEquiv.subtypeEquiv fun A => ?_)
  change _ ↔ A.curry ∈ _
  have hcol : ∀ s : Finset ℕ, A.curry.support ⊆ s →
      colSums A = ∑ i ∈ s, A.curry i := fun s hs => by
    rw [colSums_eq_sum_curry, Finsupp.sum_of_support_subset _ hs _ (fun _ _ => rfl)]
  rw [mem_filter, mem_finsuppAntidiag]
  constructor
  · rintro ⟨hrow, hc⟩
    have hdeg : ∀ i, (A.curry i).degree = a i := fun i => by rw [← rowSums_apply, hrow]
    have hs : A.curry.support ⊆ a.support := fun i hi => by
      rw [Finsupp.mem_support_iff] at hi ⊢
      rw [← hdeg]
      exact fun h0 => hi ((Finsupp.degree_eq_zero_iff _).mp h0)
    exact ⟨⟨by rw [← hcol _ hs, hc], hs⟩, fun i _ => hdeg i⟩
  · rintro ⟨⟨hsum, hs⟩, hdeg⟩
    refine ⟨Finsupp.ext fun i => ?_, by rw [hcol _ hs, hsum]⟩
    rw [rowSums_apply]
    by_cases hi : i ∈ a.support
    · exact hdeg i hi
    · have h0 : A.curry i = 0 := Finsupp.notMem_support_iff.mp fun h => hi (hs h)
      rw [h0, map_zero, Finsupp.notMem_support_iff.mp hi]

/-! ### Proposition 7.5.1 -/

/-- The coefficient of `x^α` in `∏_{i} h_{a_i}` is `N_{aα}`. -/
theorem coeff_prod_hsymmFun_eq_natMatrixCount (a α : ℕ →₀ ℕ) :
    coeff α (∏ i ∈ a.support, hsymmFun R (a i)) = (natMatrixCount a α : R) := by
  classical
  rw [coeff_prod]
  simp only [coeff_hsymmFun]
  rw [natMatrixCount_eq_card, ← Finset.sum_boole]
  refine sum_congr rfl fun l _ => ?_
  rw [Finset.prod_ite_zero, prod_const_one]

/-- Proposition 7.5.1: the coefficient of `x^α` in `h_λ` is `N_{λα}`; the degree hypothesis of the
book's statement is not needed. -/
theorem coeff_hsymmPartFun_aux {n : ℕ} (l : n.Partition) (α : ℕ →₀ ℕ) (_hα : α.degree = n) :
    coeff α (hsymmPartFun R l) = (natMatrixCount (partitionExp l) α : R) := by
  have hprod : hsymmPartFun R l =
      ∏ i ∈ (partitionExp l).support, hsymmFun R (partitionExp l i) := by
    rw [Finset.prod_eq_multiset_prod, hsymmPartFun]
    conv_lhs => rw [← expMultiset_partitionExp l]
    rw [expMultiset, Multiset.map_map]
    rfl
  rw [hprod, coeff_prod_hsymmFun_eq_natMatrixCount]

end

/-- Proposition 7.5.1, p. 294: for `λ ⊢ n` and a weak composition `α` of `n`, the coefficient of
`x^α` in `h_λ` is the number of `ℕ`-matrices `A` with `row(A) = λ` and `col(A) = α`. -/
@[enumerative_combinatorics "prop_7_5_1a"]
theorem coeff_hsymmPartFun {n : ℕ} (l : n.Partition) (α : ℕ →₀ ℕ) (hα : α.degree = n) :
    coeff α (hsymmPartFun R l) = (natMatrixCount (partitionExp l) α : R) :=
  coeff_hsymmPartFun_aux R l α hα

/-- (7.7), Proposition 7.5.1, p. 294: `h_λ = ∑_{μ ⊢ n} N_{λμ} m_μ`. -/
@[enumerative_combinatorics "prop_7_5_1b"]
theorem hsymmPartFun_eq_sum_natMatrixCount_smul_monomialSymm {n : ℕ} (l : n.Partition) :
    hsymmPartFun R l =
      ∑ μ : n.Partition, (natMatrixCount (partitionExp l) (partitionExp μ) : R) •
        monomialSymm R μ := by
  refine (eq_sum_coeff_partitionExp_smul_monomialSymm R
    (hsymmPartFun_mem_symmetricFunctionsDeg R l)).trans (Finset.sum_congr rfl fun μ _ => ?_)
  rw [coeff_hsymmPartFun R l _ (degree_partitionExp μ)]

/-! ### Corollary 7.5.2 -/

/-- Transposition: `N_{ab} = N_{ba}`. -/
theorem natMatrixCount_comm (a b : ℕ →₀ ℕ) : natMatrixCount a b = natMatrixCount b a := by
  refine Nat.card_congr
    ((Finsupp.equivCongrLeft (Equiv.prodComm ℕ ℕ)).subtypeEquiv fun A => ?_)
  rw [Finsupp.equivCongrLeft_apply, rowSums_equivMapDomain_prodComm,
    colSums_equivMapDomain_prodComm, and_comm]

/-- Corollary 7.5.2, p. 294: `N_{λμ} = N_{μλ}` for `λ, μ ⊢ n`. -/
@[enumerative_combinatorics "cor_7_5_2"]
theorem natMatrixCount_partitionExp_comm {n : ℕ} (l μ : n.Partition) :
    natMatrixCount (partitionExp l) (partitionExp μ) =
      natMatrixCount (partitionExp μ) (partitionExp l) :=
  natMatrixCount_comm _ _

section

open Finset

/-! ### Specialization at `1ⁿ` -/

/-- A weak composition of `k` supported on `range n` lies in `(range n).finsuppAntidiag k`. -/
theorem mem_finsuppAntidiag_of_support_subset {n k : ℕ} {d : ℕ →₀ ℕ} (hs : d.support ⊆ range n)
    (hd : d.degree = k) : d ∈ (range n).finsuppAntidiag k := by
  rw [mem_finsuppAntidiag]
  refine ⟨?_, hs⟩
  rw [← hd, Finsupp.degree_apply]
  exact (Finset.sum_subset hs fun i _ hi => Finsupp.notMem_support_iff.mp hi).symm

/-- `f(1ⁿ)` of a series homogeneous of degree `k` is the sum of its coefficients of `x^d` over the
weak compositions `d` of `k` supported on the first `n` variables. -/
theorem evalOnes_eq_sum_finsuppAntidiag (n k : ℕ) (f : MvPowerSeries ℕ R)
    (hf : ∀ d, coeff d f ≠ 0 → d.degree = k) :
    evalOnes R n f = ∑ d ∈ (range n).finsuppAntidiag k, coeff d f := by
  classical
  unfold evalOnes principalSpecializationFin
  rw [finsum_eq_sum_of_support_subset _ (s := (range n).finsuppAntidiag k) ?_,
    Polynomial.eval_finsetSum]
  · refine sum_congr rfl fun d hd => ?_
    rw [mem_finsuppAntidiag] at hd
    rw [if_pos (fun i hi => mem_range.mp (hd.2 hi)), Polynomial.eval_monomial, one_pow, mul_one]
  · intro d hd
    rw [Function.mem_support] at hd
    split_ifs at hd with h
    · have hc : coeff d f ≠ 0 := fun h0 => hd (by rw [h0, map_zero])
      exact mem_finsuppAntidiag_of_support_subset (fun i hi => mem_range.mpr (h i hi)) (hf d hc)
    · exact absurd rfl hd

/-- The support of the exponent vector `∑_{i ∈ s} e_i` of `∏_{i ∈ s} x_i` is `s`. -/
theorem support_sum_single_one (s : Finset ℕ) :
    (∑ i ∈ s, Finsupp.single i 1 : ℕ →₀ ℕ).support = s := by
  ext j
  rw [Finsupp.mem_support_iff, sum_single_one_apply]
  split_ifs with h <;> simp [h]

end

/-- p. 295: `e_k(1ⁿ) = ∑_{1 ≤ i_1 < ⋯ < i_k ≤ n} 1 = (n choose k)`. -/
@[enumerative_combinatorics "lem_7_5_p295_esymm_ones"]
theorem evalOnes_esymmFun (n k : ℕ) :
    evalOnes R n (esymmFun R k) = (n.choose k : R) := by
  classical
  rw [evalOnes_eq_sum_finsuppAntidiag R n k _ fun d hd => by
    rw [coeff_esymmFun] at hd
    by_contra h
    exact hd (if_neg fun h' => h h'.1)]
  simp only [coeff_esymmFun]
  rw [Finset.sum_boole]
  congr 1
  rw [← Finset.card_range n, ← Finset.card_powersetCard, Finset.card_range]
  refine Finset.card_nbij' (fun d => d.support) (fun s => ∑ i ∈ s, Finsupp.single i 1) ?_ ?_ ?_
    fun s _ => support_sum_single_one s
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_finsuppAntidiag] at hd
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨hd.1.2, ?_⟩
    rw [← hd.2.1, Finsupp.degree_apply, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hd.2.2 i
    have := Finsupp.mem_support_iff.mp hi
    omega
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
    rw [Finset.mem_coe, Finset.mem_filter]
    have hdeg : (∑ i ∈ s, Finsupp.single i 1 : ℕ →₀ ℕ).degree = k := by
      rw [Finsupp.degree_apply, support_sum_single_one, ← hs.2, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [sum_single_one_apply, if_pos hi]
    refine ⟨mem_finsuppAntidiag_of_support_subset ((support_sum_single_one s).trans_subset hs.1)
      hdeg, hdeg, fun j => ?_⟩
    rw [sum_single_one_apply]
    split_ifs <;> omega
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter] at hd
    refine Finsupp.ext fun j => ?_
    dsimp only
    rw [sum_single_one_apply]
    split_ifs with h
    · have := hd.2.2 j
      have := Finsupp.mem_support_iff.mp h
      omega
    · exact (Finsupp.notMem_support_iff.mp h).symm

/-- p. 295: `h_k(1ⁿ) = ∑_{1 ≤ i_1 ≤ ⋯ ≤ i_k ≤ n} 1 = ((n multichoose k))`. -/
@[enumerative_combinatorics "lem_7_5_p295_hsymm_ones"]
theorem evalOnes_hsymmFun (n k : ℕ) :
    evalOnes R n (hsymmFun R k) = (Nat.multichoose n k : R) := by
  rw [evalOnes_eq_sum_finsuppAntidiag R n k _ fun d hd => by
    rw [coeff_hsymmFun] at hd
    by_contra h
    exact hd (if_neg h)]
  rw [Finset.sum_congr rfl fun d hd => by
      have hdeg : d.degree = k := by
        rw [Finset.mem_finsuppAntidiag] at hd
        rw [← hd.1, Finsupp.degree_apply]
        exact Finset.sum_subset hd.2 fun i _ hi => Finsupp.notMem_support_iff.mp hi
      rw [coeff_hsymmFun, if_pos hdeg],
    Finset.sum_const, Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_range,
    nsmul_one]

end EnumerativeCombinatorics
