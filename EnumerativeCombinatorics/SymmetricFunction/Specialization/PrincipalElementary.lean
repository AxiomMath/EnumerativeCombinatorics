/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalFinHom
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalHom
public import EnumerativeCombinatorics.Partition.QExponential
public import EnumerativeCombinatorics.Partition.RealQSeries
public import EnumerativeCombinatorics.SymmetricFunction.Basis.ElementaryComplete

/-!
# The principal specializations of the elementary symmetric functions

The row `e_λ` of the table of Proposition 7.8.3 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 303, columns `ps_n` and `ps`.

The monomials of `e_k` in `x_1, …, x_n` are the products `∏_{i ∈ S} x_{i+1}` over the
`k`-subsets `S` of `{0, …, n - 1}`, so `ps_n(e_k) = ∑_S q^{∑ S}`, and this sum is
`q^{(k choose 2)} (n choose k)_q` by the `q`-Pascal recurrence (splitting on whether
`n - 1 ∈ S`). The coefficient of `q^m` in `ps(e_k)` counts the `k`-subsets of `ℕ` with sum `m`,
which is the coefficient of `q^m` in `ps_n(e_k)` for every `n > m`; letting `n → ∞` in
`(n choose k)_q` gives `ps(e_k) = q^{(k choose 2)} / ((1 - q) ⋯ (1 - q^k))`. Both
specializations are multiplicative on series of bounded degree, which gives the values on
`e_λ = e_{λ_1} e_{λ_2} ⋯`.

## Main results

* `sum_powersetCard_range_X_pow_sum`:
  `∑_{S ⊆ {0, …, n-1}, |S| = k} q^{∑ S} = q^{(k choose 2)} (n choose k)_q`.
* `principalSpecializationFin_esymmFun`: `ps_n(e_k) = q^{(k choose 2)} (n choose k)_q`.
* `principalSpecialization_esymmFun`: `ps(e_k) = q^{(k choose 2)} / ((1 - q) ⋯ (1 - q^k))`.
* `esymmPartFun_eq_coe_prod`: `e_λ` as a product in the subalgebra of bounded-degree series.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset MvPowerSeries Filter Topology

noncomputable section

variable (R : Type*) [CommRing R]

/-- The exponent vector `∑_{i ∈ S} x_i` of the squarefree monomial `∏_{i ∈ S} x_i`. -/
def finsetOnesExp (S : Finset ℕ) : ℕ →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

/-- The `i`-th entry of `finsetOnesExp S` is `1` if `i ∈ S` and `0` otherwise. -/
theorem finsetExp_apply (S : Finset ℕ) (i : ℕ) : finsetOnesExp S i = if i ∈ S then 1 else 0 := by
  classical
  simp [finsetOnesExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The support of `finsetOnesExp S` is `S`. -/
theorem support_finsetExp (S : Finset ℕ) : (finsetOnesExp S).support = S := by
  ext i
  simp [finsetExp_apply]

/-- The degree of `finsetOnesExp S` is the cardinality of `S`. -/
theorem degree_finsetExp (S : Finset ℕ) : (finsetOnesExp S).degree = #S := by
  simp [finsetOnesExp, map_sum]

/-- The weighted sum `∑ i * d i` of `d = finsetOnesExp S` is the sum of the elements of `S`. -/
theorem sum_finsetExp (S : Finset ℕ) : ((finsetOnesExp S).sum fun i e => i * e) = ∑ i ∈ S, i := by
  rw [Finsupp.sum, support_finsetExp]
  refine sum_congr rfl fun i hi => ?_
  simp [finsetExp_apply, hi]

/-- Distinct finite sets have distinct exponent vectors: `finsetOnesExp` is injective. -/
theorem finsetExp_injective : Function.Injective finsetOnesExp := by
  intro S T h
  rw [← support_finsetExp S, h, support_finsetExp]

/-- A squarefree exponent vector is `finsetOnesExp` of its support. -/
theorem finsetExp_support {d : ℕ →₀ ℕ} (hd : ∀ i, d i ≤ 1) : finsetOnesExp d.support = d := by
  ext i
  rw [finsetExp_apply]
  by_cases h : d i = 0
  · simp [h]
  · have := hd i
    simp only [Finsupp.mem_support_iff, ne_eq, h, not_false_eq_true, if_true]
    omega

/-- The coefficient of `∏_{i ∈ S} x_i` in `e_k` is `1` if `#S = k` and `0` otherwise. -/
theorem coeff_finsetExp_esymmFun (S : Finset ℕ) (k : ℕ) :
    coeff (finsetOnesExp S) (esymmFun R k) = if #S = k then 1 else 0 := by
  classical
  rw [coeff_esymmFun_eq_ite]
  congr 1
  simp only [degree_finsetExp, finsetExp_apply]
  exact propext ⟨fun h => h.1, fun h => ⟨h, fun i => by split_ifs <;> omega⟩⟩

/-- The `q`-binomial theorem in the form counting `k`-subsets of `{0, …, n - 1}` by their sum:
`∑_{S ⊆ {0, …, n-1}, |S| = k} q^{∑ S} = q^{(k choose 2)} (n choose k)_q`. -/
theorem sum_powersetCard_range_X_pow_sum (n k : ℕ) :
    ∑ S ∈ powersetCard k (range n), (Polynomial.X : Polynomial R) ^ (∑ i ∈ S, i) =
      Polynomial.X ^ k.choose 2 * qBinom R n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · rw [range_zero, powersetCard_eq_empty.2 (by simp), sum_empty,
        qBinom_eq_zero_of_lt R (Nat.succ_pos k), mul_zero]
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [range_add_one, powersetCard_succ_insert (notMem_range_self), sum_union, sum_image,
        ih, qBinom_succ_succ]
      · have h2 : ∀ T ∈ powersetCard k (range n),
            (Polynomial.X : Polynomial R) ^ (∑ i ∈ insert n T, i) =
              Polynomial.X ^ n * Polynomial.X ^ (∑ i ∈ T, i) := by
          intro T hT
          have : n ∉ T := fun h => by
            have := (mem_powersetCard.1 hT).1 h
            simp at this
          rw [sum_insert this, pow_add]
        rw [sum_congr rfl h2, ← mul_sum, ih]
        rcases le_or_gt k n with hk | hk
        · have hc : (k + 1).choose 2 = k.choose 2 + k := by
            rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
          rw [hc, show (Polynomial.X : Polynomial R) ^ n = Polynomial.X ^ k * Polynomial.X ^ (n - k)
            by rw [← pow_add, Nat.add_sub_cancel' hk]]
          ring
        · rw [qBinom_eq_zero_of_lt R hk]
          simp
      · intro S hS T hT hST
        have hS' : n ∉ S := fun h => by
          have := (mem_powersetCard.1 hS).1 h
          simp at this
        have hT' : n ∉ T := fun h => by
          have := (mem_powersetCard.1 hT).1 h
          simp at this
        rw [← erase_insert hS', ← erase_insert hT']
        exact congrArg (fun U => U.erase n) hST
      · rw [disjoint_left]
        intro S hS hS'
        obtain ⟨T, -, rfl⟩ := mem_image.1 hS'
        have := (mem_powersetCard.1 hS).1 (mem_insert_self n T)
        simp at this

/-- Proposition 7.8.3, row `e_k`, column `ps_n`: `ps_n(e_k) = q^{(k choose 2)} (n choose k)_q`. -/
theorem principalSpecializationFin_esymmFun (n k : ℕ) :
    principalSpecializationFin R n (esymmFun R k) =
      Polynomial.X ^ k.choose 2 * qBinom R n k := by
  classical
  rw [← sum_powersetCard_range_X_pow_sum, principalSpecializationFin,
    finsum_eq_sum_of_support_subset (s := (powersetCard k (range n)).image finsetOnesExp),
    sum_image (fun S _ T _ h => finsetExp_injective h)]
  · refine sum_congr rfl fun S hS => ?_
    obtain ⟨hS, hcard⟩ := mem_powersetCard.1 hS
    rw [if_pos, coeff_finsetExp_esymmFun, if_pos hcard, sum_finsetExp, Polynomial.X_pow_eq_monomial]
    intro i hi
    rw [support_finsetExp] at hi
    simpa using hS hi
  · intro d hd
    rw [Function.mem_support] at hd
    split_ifs at hd with hsupp
    · have hc : coeff d (esymmFun R k) ≠ 0 := fun h => hd (by rw [h, map_zero])
      rw [coeff_esymmFun_eq_ite] at hc
      split_ifs at hc with h
      · obtain ⟨hdeg, hle⟩ := h
        rw [coe_image]
        refine ⟨d.support, ?_, finsetExp_support hle⟩
        rw [mem_coe, mem_powersetCard]
        refine ⟨fun i hi => mem_range.2 (hsupp i hi), ?_⟩
        rw [← degree_finsetExp, finsetExp_support hle, hdeg]
      · exact absurd rfl hc
    · exact absurd rfl hd

/-- A subset of `ℕ` with sum `m` lies in `{0, …, m}`. -/
theorem subset_range_of_sum_eq {S : Finset ℕ} {m : ℕ} (h : ∑ i ∈ S, i = m) :
    S ⊆ range (m + 1) := by
  intro i hi
  rw [mem_range, Nat.lt_succ_iff, ← h]
  exact single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi

/-- The coefficient of `q^m` in `ps(e_k)` counts the `k`-subsets of `ℕ` with sum `m`. -/
theorem coeff_principalSpecialization_esymmFun (k m : ℕ) :
    PowerSeries.coeff m (principalSpecialization R (esymmFun R k)) =
      ∑ S ∈ powersetCard k (range (m + 1)), if ∑ i ∈ S, i = m then 1 else 0 := by
  classical
  rw [principalSpecialization, PowerSeries.coeff_mk,
    finsum_eq_sum_of_support_subset (s := (powersetCard k (range (m + 1))).image finsetOnesExp),
    sum_image (fun S _ T _ h => finsetExp_injective h)]
  · refine sum_congr rfl fun S hS => ?_
    rw [sum_finsetExp, coeff_finsetExp_esymmFun, if_pos (mem_powersetCard.1 hS).2]
  · intro d hd
    rw [Function.mem_support] at hd
    split_ifs at hd with hsum
    · rw [coeff_esymmFun_eq_ite] at hd
      split_ifs at hd with h
      · obtain ⟨hdeg, hle⟩ := h
        rw [coe_image]
        refine ⟨d.support, ?_, finsetExp_support hle⟩
        rw [mem_coe, mem_powersetCard]
        refine ⟨subset_range_of_sum_eq ?_, ?_⟩
        · rw [← sum_finsetExp, finsetExp_support hle, hsum]
        · rw [← degree_finsetExp, finsetExp_support hle, hdeg]
      · exact absurd rfl hd
    · exact absurd rfl hd

/-- For `m < n`, the coefficient of `q^m` in `∑_{S ⊆ {0, …, n-1}, |S| = k} q^{∑ S}` counts the
`k`-subsets of `ℕ` with sum `m`. -/
theorem coeff_sum_powersetCard_range_X_pow_sum {n m : ℕ} (k : ℕ) (hmn : m < n) :
    (∑ S ∈ powersetCard k (range n), (Polynomial.X : Polynomial R) ^ (∑ i ∈ S, i)).coeff m =
      ∑ S ∈ powersetCard k (range (m + 1)), if ∑ i ∈ S, i = m then 1 else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow, eq_comm (a := m)]
  refine (sum_subset (powersetCard_mono (range_subset_range.2 hmn)) fun S _ hS => ?_).symm
  rw [if_neg]
  intro h
  exact hS (mem_powersetCard.2 ⟨subset_range_of_sum_eq h, (mem_powersetCard.1 ‹_›).2⟩)

open PowerSeries.WithPiTopology in
/-- Proposition 7.8.3, row `e_k`, column `ps`:
`ps(e_k) = q^{(k choose 2)} / ((1 - q)(1 - q²) ⋯ (1 - q^k))` in `ℚ[[q]]`. -/
theorem principalSpecialization_esymmFun (k : ℕ) :
    principalSpecialization ℚ (esymmFun ℚ k) =
      PowerSeries.X ^ k.choose 2 *
        (∏ j ∈ Icc 1 k, (1 - PowerSeries.X ^ j : PowerSeries ℚ))⁻¹ := by
  have hlim : Tendsto (fun n => ((Polynomial.X ^ k.choose 2 * qBinom ℚ n k : Polynomial ℚ) :
      PowerSeries ℚ)) atTop (𝓝 (PowerSeries.X ^ k.choose 2 *
        (∏ j ∈ Icc 1 k, (1 - PowerSeries.X ^ j : PowerSeries ℚ))⁻¹)) := by
    simp_rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      prod_Icc_one_eq_prod_range (fun j => (1 - PowerSeries.X ^ j : PowerSeries ℚ))]
    exact (tendsto_qBinom_left k).const_mul _
  rw [tendsto_iff_coeff_tendsto] at hlim
  ext m
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hlim m)
  filter_upwards [eventually_gt_atTop m] with n hn
  rw [Polynomial.coeff_coe, ← sum_powersetCard_range_X_pow_sum,
    coeff_sum_powersetCard_range_X_pow_sum ℚ k hn, coeff_principalSpecialization_esymmFun]

/-- `e_λ`, as an element of the subalgebra of series of bounded degree, is the product of the
`e_{λᵢ}`. -/
theorem esymmPartFun_eq_coe_prod {k : ℕ} (lam : k.Partition) :
    esymmPartFun R lam = ((lam.parts.map fun i =>
      (⟨esymmFun R i, esymmFun_mem_boundedDegree R i⟩ : boundedDegree R)).prod :
        boundedDegree R) := by
  rw [SubmonoidClass.coe_multiset_prod, Multiset.map_map, esymmPartFun]
  rfl

end

end EnumerativeCombinatorics
