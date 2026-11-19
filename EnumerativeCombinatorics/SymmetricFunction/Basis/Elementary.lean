/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial

/-!
# Elementary symmetric functions (Section 7.4)

The first part of Section 7.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
pp. 290-291, about the elementary symmetric functions `e_n = esymmFun R n` and
`e_λ = esymmPartFun R λ`:

* (7.2): `e_n = m_{1ⁿ}`, and `e_n`, `e_λ` are homogeneous symmetric of degree `n` (p. 290);
* Proposition 7.4.1: the coefficient of `x^α` in `e_λ` is the number `M_{λα}` of
  `(0,1)`-matrices `A` with `row(A) = λ` and `col(A) = α`, i.e. (7.3)
  `e_λ = ∑_{μ ⊢ n} M_{λμ} m_μ` (p. 290);
* Corollary 7.4.2: `M_{λμ} = M_{μλ}` (p. 291).

Variables are `0`-indexed: the book's `x_i` is `X (i - 1)` and the book's `λ_i` is
`partitionPart λ (i - 1)`. The book works over `ℚ`; these facts hold over every commutative
ring `R`.

## Main results

* `coeff_esymmFun`: the coefficient of `x^d` in `e_n`;
* `coeff_prod_esymmFun`: for `r : ℕ →₀ ℕ`, the coefficient of `x^α` in `∏ᵢ e_{rᵢ}` is the
  number `M_{rα}` of `(0,1)`-matrices with row sums `r` and column sums `α`;
* `esymmPartFun_eq_prod_range`: `e_λ = ∏ᵢ e_{λᵢ}`;
* `zeroOneMatrixCount_comm`: `M_{αβ} = M_{βα}`.

## Implementation notes

A matrix `A : ℕ × ℕ →₀ ℕ` is identified with the family of its rows `A.curry : ℕ →₀ ℕ →₀ ℕ`;
a family of rows whose `i`-th row is the exponent of a squarefree monomial of `e_{rᵢ}` is exactly
a term of the expansion of the coefficient of a product (`MvPowerSeries.coeff_prod`).

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^d` in `e_n`. -/
theorem coeff_esymmFun (n : ℕ) (d : ℕ →₀ ℕ) [Decidable (d.degree = n ∧ ∀ i, d i ≤ 1)] :
    coeff d (esymmFun R n) = if d.degree = n ∧ ∀ i, d i ≤ 1 then 1 else 0 := by
  simp only [esymmFun, coeff_apply]
  congr 1

/-- The row sums of a matrix are the degrees of its rows. -/
theorem rowSums_eq_mapRange_degree_curry (A : ℕ × ℕ →₀ ℕ) :
    rowSums A = A.curry.mapRange Finsupp.degree (map_zero _) := by
  induction A using Finsupp.induction_linear with
  | zero =>
    have h0 : (0 : ℕ × ℕ →₀ ℕ).curry = 0 := map_zero Finsupp.curryAddEquiv
    simp [rowSums, h0]
  | add f g hf hg =>
    rw [rowSums, Finsupp.mapDomain_add, ← rowSums, ← rowSums, hf, hg]
    have hc : (f + g).curry = f.curry + g.curry := map_add Finsupp.curryAddEquiv f g
    rw [hc, Finsupp.mapRange_add (map_add _)]
  | single a b => simp [rowSums, Finsupp.curry_single]

/-- The column sums of a matrix are the sum of its rows. -/
theorem colSums_eq_sum_curry (A : ℕ × ℕ →₀ ℕ) :
    colSums A = A.curry.sum fun _ x => x := by
  induction A using Finsupp.induction_linear with
  | zero =>
    have h0 : (0 : ℕ × ℕ →₀ ℕ).curry = 0 := map_zero Finsupp.curryAddEquiv
    simp [colSums, h0]
  | add f g hf hg =>
    rw [colSums, Finsupp.mapDomain_add, ← colSums, ← colSums, hf, hg]
    have hc : (f + g).curry = f.curry + g.curry := map_add Finsupp.curryAddEquiv f g
    rw [hc, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  | single a b => simp [colSums, Finsupp.curry_single]

/-- Proposition 7.4.1 for an arbitrary row vector: if `r` is supported in `s`, the coefficient
of `x^α` in `∏_{i ∈ s} e_{r i}` is the number of `(0,1)`-matrices with row sums `r` and column
sums `α`. -/
theorem coeff_prod_esymmFun (r : ℕ →₀ ℕ) (s : Finset ℕ) (hs : r.support ⊆ s) (α : ℕ →₀ ℕ) :
    coeff α (∏ i ∈ s, esymmFun R (r i)) = (zeroOneMatrixCount r α : R) := by
  classical
  rw [coeff_prod]
  simp_rw [coeff_esymmFun, Finset.prod_boole, Finset.sum_boole]
  congr 1
  rw [zeroOneMatrixCount, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Finsupp.curryEquiv.subtypeEquiv fun A => ?_).symm
  change _ ↔ A.curry ∈ _
  rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
  have hrow := rowSums_eq_mapRange_degree_curry A
  have hcol := colSums_eq_sum_curry A
  constructor
  · rintro ⟨h01, hr, hc⟩
    have hsupp : A.curry.support ⊆ s := fun i hi => hs <| by
      rw [Finsupp.mem_support_iff] at hi ⊢
      rw [← hr, hrow, Finsupp.mapRange_apply]
      exact mt (Finsupp.degree_eq_zero_iff _).mp hi
    refine ⟨⟨?_, hsupp⟩, fun i _ => ⟨?_, fun j => ?_⟩⟩
    · rw [← hc, hcol, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl)]
    · rw [← hr, hrow, Finsupp.mapRange_apply]
    · rw [Finsupp.curry_apply]
      exact h01 _
  · rintro ⟨⟨hc, hsupp⟩, hi⟩
    have hzero : ∀ i ∉ s, A.curry i = 0 := fun i hi =>
      Finsupp.notMem_support_iff.mp fun h => hi (hsupp h)
    refine ⟨fun ⟨i, j⟩ => ?_, ?_, ?_⟩
    · by_cases hp : i ∈ s
      · simpa [Finsupp.curry_apply] using (hi i hp).2 j
      · simp [← Finsupp.curry_apply, hzero i hp]
    · rw [hrow]
      ext i
      rw [Finsupp.mapRange_apply]
      by_cases his : i ∈ s
      · exact (hi i his).1
      · rw [hzero i his, map_zero, Finsupp.notMem_support_iff.mp fun h => his (hs h)]
    · rw [hcol, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl), hc]

/-- A product over a list is a product over its positions. -/
theorem list_prod_map_eq_prod_range_getD {M : Type*} [CommMonoid M] (f : ℕ → M) (L : List ℕ) :
    (L.map f).prod = ∏ i ∈ range L.length, f (L.getD i 0) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Finset.prod_range_succ', ih, mul_comm]
    simp

/-- `e_λ = ∏ᵢ e_{λᵢ}`, the product over the positions of the parts. -/
theorem esymmPartFun_eq_prod_range {n : ℕ} (l : n.Partition) :
    esymmPartFun R l =
      ∏ i ∈ range (l.parts.sort (· ≥ ·)).length, esymmFun R (partitionExp l i) := by
  rw [esymmPartFun]
  conv_lhs => rw [← Multiset.sort_eq l.parts (· ≥ ·)]
  rw [Multiset.map_coe, Multiset.prod_coe, list_prod_map_eq_prod_range_getD]
  rfl

/-- Proposition 7.4.1, p. 290: the coefficient of `x^α` in `e_λ` is `M_{λα}`; the degree
hypothesis is not needed. -/
theorem coeff_esymmPartFun_aux {n : ℕ} (l : n.Partition) (α : ℕ →₀ ℕ) (_hα : α.degree = n) :
    coeff α (esymmPartFun R l) = (zeroOneMatrixCount (partitionExp l) α : R) := by
  rw [esymmPartFun_eq_prod_range]
  exact coeff_prod_esymmFun R _ _ Finsupp.support_onFinset_subset α

/-- The row sums of the transpose are the column sums. -/
theorem rowSums_equivMapDomain_prodComm (A : ℕ × ℕ →₀ ℕ) :
    rowSums (A.equivMapDomain (Equiv.prodComm ℕ ℕ)) = colSums A := by
  rw [rowSums, colSums, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  rfl

/-- The column sums of the transpose are the row sums. -/
theorem colSums_equivMapDomain_prodComm (A : ℕ × ℕ →₀ ℕ) :
    colSums (A.equivMapDomain (Equiv.prodComm ℕ ℕ)) = rowSums A := by
  rw [rowSums, colSums, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  rfl

/-- Transposition exchanges the row and column sums: `M_{αβ} = M_{βα}`. -/
theorem zeroOneMatrixCount_comm (a b : ℕ →₀ ℕ) :
    zeroOneMatrixCount a b = zeroOneMatrixCount b a := by
  refine Nat.card_congr
    ((Finsupp.domCongr (Equiv.prodComm ℕ ℕ)).toEquiv.subtypeEquiv fun A => ?_)
  change _ ↔ IsZeroOneMatrix (A.equivMapDomain _) ∧ rowSums (A.equivMapDomain _) = b ∧
    colSums (A.equivMapDomain _) = a
  rw [rowSums_equivMapDomain_prodComm, colSums_equivMapDomain_prodComm]
  refine and_congr ⟨fun h p => ?_, fun h p => ?_⟩ and_comm
  · simpa [Finsupp.equivMapDomain_apply] using h _
  · simpa [Finsupp.equivMapDomain_apply] using h p.swap

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries

variable (R : Type*) [CommRing R]

/-- (7.2), first equality, p. 290: `e_n = m_{1ⁿ}`. -/
@[enumerative_combinatorics "lem_7_4_p290_esymm_eq_monomialSymm"]
theorem esymmFun_eq_monomialSymm_onesPartition (n : ℕ) :
    esymmFun R n = monomialSymm R (onesPartition n) := by
  classical
  ext d
  have key : (d.degree = n ∧ ∀ i, d i ≤ 1) ↔ expMultiset d = (onesPartition n).parts := by
    simp only [expMultiset, onesPartition, Multiset.eq_replicate, Multiset.card_map,
      Multiset.mem_map, Finset.mem_val, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨hdeg, h1⟩
      have hone : ∀ i, d i ≠ 0 → d i = 1 := fun i hi =>
        (h1 i).antisymm (Nat.one_le_iff_ne_zero.mpr hi)
      refine ⟨?_, ?_⟩
      · change d.support.card = n
        rw [← hdeg, Finsupp.degree_apply, Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun i hi => (hone i (Finsupp.mem_support_iff.mp hi)).symm
      · rintro b ⟨i, hi, rfl⟩
        exact hone i hi
    · rintro ⟨hcard, hb⟩
      have hone : ∀ i, d i ≠ 0 → d i = 1 := fun i hi => hb _ ⟨i, hi, rfl⟩
      refine ⟨?_, fun i => ?_⟩
      · change d.support.card = n at hcard
        rw [← hcard, Finsupp.degree_apply, Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun i hi => hone i (Finsupp.mem_support_iff.mp hi)
      · by_cases hi : d i = 0
        · omega
        · exact (hone i hi).le
  rw [coeff_esymmFun]
  simp only [monomialSymm, coeff_apply]
  exact if_congr key rfl rfl

/-- `e_n ∈ Λⁿ_R` (p. 290). -/
@[enumerative_combinatorics "lem_7_4_p290_esymm_mem"]
theorem esymmFun_mem_symmetricFunctionsDeg (n : ℕ) :
    esymmFun R n ∈ symmetricFunctionsDeg R n := by
  rw [esymmFun_eq_monomialSymm_onesPartition]
  exact monomialSymm_mem_symmetricFunctionsDeg R (onesPartition n)

/-- A product `e_{a_1} ⋯ e_{a_k}` lies in `Λ^{a_1 + ⋯ + a_k}_R`. -/
theorem multiset_prod_map_esymmFun_mem (s : Multiset ℕ) :
    (s.map (esymmFun R)).prod ∈ symmetricFunctionsDeg R s.sum := by
  have := symmetricFunctionsDeg_gradedMonoid R
  induction s using Multiset.induction_on with
  | empty => exact SetLike.GradedOne.one_mem
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact SetLike.mul_mem_graded (esymmFun_mem_symmetricFunctionsDeg R a) ih

/-- `e_λ ∈ Λⁿ_R` for `λ ⊢ n` (p. 290). -/
@[enumerative_combinatorics "lem_7_4_p290_esymm_mem"]
theorem esymmPartFun_mem_symmetricFunctionsDeg {n : ℕ} (l : n.Partition) :
    esymmPartFun R l ∈ symmetricFunctionsDeg R n := by
  have h := multiset_prod_map_esymmFun_mem R l.parts
  rwa [l.parts_sum] at h

/-- Proposition 7.4.1, p. 290: for `λ ⊢ n` and a weak composition `α` of `n`, the coefficient of
`x^α` in `e_λ` is the number of `(0,1)`-matrices `A` with `row(A) = λ` and `col(A) = α`. -/
@[enumerative_combinatorics "prop_7_4_1a"]
theorem coeff_esymmPartFun {n : ℕ} (l : n.Partition) (α : ℕ →₀ ℕ) (hα : α.degree = n) :
    coeff α (esymmPartFun R l) = (zeroOneMatrixCount (partitionExp l) α : R) :=
  coeff_esymmPartFun_aux R l α hα

/-- (7.3), Proposition 7.4.1, p. 290: `e_λ = ∑_{μ ⊢ n} M_{λμ} m_μ`. -/
@[enumerative_combinatorics "prop_7_4_1b"]
theorem esymmPartFun_eq_sum_smul_monomialSymm {n : ℕ} (l : n.Partition) :
    esymmPartFun R l = ∑ μ : n.Partition,
      (zeroOneMatrixCount (partitionExp l) (partitionExp μ) : R) • monomialSymm R μ := by
  refine (eq_sum_coeff_partitionExp_smul_monomialSymm R
    (esymmPartFun_mem_symmetricFunctionsDeg R l)).trans
    (Finset.sum_congr rfl fun μ _ => ?_)
  congr 1
  rw [esymmPartFun_eq_prod_range]
  exact coeff_prod_esymmFun R _ _ Finsupp.support_onFinset_subset _

/-- Corollary 7.4.2, p. 291: `M_{λμ} = M_{μλ}` for `λ, μ ⊢ n`. -/
@[enumerative_combinatorics "cor_7_4_2"]
theorem zeroOneMatrixCount_partitionExp_comm {n : ℕ} (l μ : n.Partition) :
    zeroOneMatrixCount (partitionExp l) (partitionExp μ) =
      zeroOneMatrixCount (partitionExp μ) (partitionExp l) :=
  zeroOneMatrixCount_comm _ _

end EnumerativeCombinatorics
