/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalFinHom
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalHom
public import EnumerativeCombinatorics.Partition.QExponential
public import EnumerativeCombinatorics.SymmetricFunction.Basis.ElementaryComplete

/-!
# The principal specializations of `h_λ`

The `h_λ` row of Proposition 7.8.3 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge,
1999), p. 303. The principal specialization `ps_n(h_k)` is the sum of `q^{∑ᵢ i dᵢ}` over the
exponent vectors `d` of degree `k` supported in `{0, …, n - 1}` (`0`-indexed variables). Splitting
off the exponent of the last variable gives the recurrence
`ps_{n+1}(h_{k+1}) = ps_n(h_{k+1}) + qⁿ ps_{n+1}(h_k)`, which is the `q`-Pascal recurrence of
`(n + k - 1 choose k)_q`. The stable specialization `ps(h_k)` agrees with `ps_n(h_k)` in each
coefficient `q^m` once `n > m`, so it is the coefficientwise limit of `(n + k - 1 choose k)_q`,
which is `1 / ((1 - q) ⋯ (1 - q^k))` by Chapter 1. Both columns extend to `h_λ` by
multiplicativity, since `h_λ` is a product in the subalgebra of bounded-degree series
(`hsymmPartFun_eq_coe_prod`).

## Main results

* `principalSpecializationFin_hsymmFun`: `ps_n(h_k) = (n + k - 1 choose k)_q`;
* `principalSpecialization_hsymmFun`: `ps(h_k) = 1 / ((1 - q) ⋯ (1 - q^k))` in `ℚ[[q]]`;
* `hsymmPartFun_eq_coe_prod`: `h_λ` as a product of bounded-degree series.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Proposition 7.8.3
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable (R : Type*) [CommRing R]

/-- `ps_n(h_k)` as a finite sum over the exponent vectors of degree `k` supported in
`{0, …, n - 1}`. -/
theorem principalSpecializationFin_hsymmFun_eq_sum (n k : ℕ) :
    principalSpecializationFin R n (hsymmFun R k) =
      ∑ d ∈ (range n).finsuppAntidiag k, Polynomial.X ^ (d.sum fun i e => i * e) := by
  classical
  unfold principalSpecializationFin
  rw [finsum_eq_sum_of_support_subset _ (s := (range n).finsuppAntidiag k)]
  · refine sum_congr rfl fun d hd => ?_
    rw [mem_finsuppAntidiag'] at hd
    have hs : ∀ i ∈ d.support, i < n := fun i hi => mem_range.1 (hd.2 hi)
    rw [if_pos hs, coeff_hsymmFun, if_pos (show d.degree = k from hd.1),
      Polynomial.X_pow_eq_monomial]
  · intro d hd
    rw [Function.mem_support] at hd
    split_ifs at hd with hs
    · rw [coeff_hsymmFun] at hd
      split_ifs at hd with hdeg
      · rw [mem_coe, mem_finsuppAntidiag']
        exact ⟨hdeg, fun i hi => mem_range.2 (hs i hi)⟩
      · simp at hd
    · exact absurd rfl hd

/-- Raising the exponent of an unused variable `x_{n+1}` (`0`-indexed `n`) to `a` adds `n a` to
the weight `∑ᵢ i dᵢ`. -/
theorem sum_update_mul_of_eq_zero {g : ℕ →₀ ℕ} {n : ℕ} (hg : g n = 0) (a : ℕ) :
    ((g.update n a).sum fun i e => i * e) = n * a + g.sum fun i e => i * e := by
  classical
  rw [Finsupp.update_eq_single_add_erase,
    Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.2 hg),
    Finsupp.sum_add_index' mul_zero mul_add,
    Finsupp.sum_single_index (mul_zero n)]

/-- Splitting off the exponent `a` of the variable `x_{n+1}` (`0`-indexed `n`) in the weight
generating function of the exponent vectors of degree `k` supported in `{0, …, n}`. -/
theorem sum_finsuppAntidiag_range_succ (n k : ℕ) :
    ∑ d ∈ (range (n + 1)).finsuppAntidiag k,
        (Polynomial.X : Polynomial R) ^ (d.sum fun i e => i * e) =
      ∑ p ∈ antidiagonal k, Polynomial.X ^ (n * p.1) *
        ∑ d ∈ (range n).finsuppAntidiag p.2, Polynomial.X ^ (d.sum fun i e => i * e) := by
  classical
  rw [range_add_one, finsuppAntidiag_insert notMem_range_self, sum_biUnion]
  · refine sum_congr rfl fun p _ => ?_
    rw [sum_map, mul_sum]
    refine (sum_attach ((range n).finsuppAntidiag p.2)
      (fun g => (Polynomial.X : Polynomial R) ^ ((g.update n p.1).sum fun i e => i * e))).trans
      (sum_congr rfl fun g hg => ?_)
    have hgn : g n = 0 :=
      Finsupp.notMem_support_iff.1 fun h => notMem_range_self ((mem_finsuppAntidiag.1 hg).2 h)
    rw [sum_update_mul_of_eq_zero hgn, pow_add]
  · intro p hp p' hp' hne
    rw [Function.onFun, disjoint_left]
    intro f hf hf'
    simp only [mem_map, mem_attach, true_and, Subtype.exists] at hf hf'
    obtain ⟨g, hg, hgf⟩ := hf
    obtain ⟨g', hg', hgf'⟩ := hf'
    have h1 : p'.1 = p.1 := by
      have := DFunLike.congr_fun (hgf'.trans hgf.symm) n
      change (g'.update n p'.1) n = (g.update n p.1) n at this
      simpa using this
    rw [mem_coe, HasAntidiagonal.mem_antidiagonal] at hp hp'
    exact hne (Prod.ext h1.symm (by omega))

/-- **Proposition 7.8.3**, `ps_n(h_k) = (n + k - 1 choose k)_q`. -/
theorem principalSpecializationFin_hsymmFun (n k : ℕ) :
    principalSpecializationFin R n (hsymmFun R k) = qBinom R (n + k - 1) k := by
  classical
  rw [principalSpecializationFin_hsymmFun_eq_sum]
  induction n generalizing k with
  | zero =>
    rw [range_zero, finsuppAntidiag_empty]
    rcases k with _ | k
    · simp
    · rw [if_neg (Nat.succ_ne_zero k), sum_empty, zero_add, Nat.add_sub_cancel,
        qBinom_eq_zero_of_lt R (Nat.lt_succ_self k)]
  | succ n ih =>
    rw [sum_finsuppAntidiag_range_succ]
    simp only [ih]
    rw [show n + 1 + k - 1 = n + k by omega]
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Nat.sum_antidiagonal_succ, show n + (k + 1) = n + k + 1 by rfl, qBinom_succ_succ, ← ihk,
        Nat.add_sub_cancel, mul_sum]
      congr 1
      · simp
      · refine sum_congr rfl fun p _ => ?_
        rw [Nat.add_sub_cancel]
        ring

/-- The coefficient of `q^m` in `ps(h_k)` is the coefficient of `q^m` in `ps_N(h_k)` once
`m < N`: an exponent vector of weight `m` uses no variable of index `≥ m + 1`. -/
theorem coeff_principalSpecialization_hsymmFun {N m : ℕ} (hmN : m < N) (k : ℕ) :
    PowerSeries.coeff m (principalSpecialization R (hsymmFun R k)) =
      (principalSpecializationFin R N (hsymmFun R k)).coeff m := by
  classical
  rw [principalSpecializationFin_hsymmFun_eq_sum, Polynomial.finsetSum_coeff,
    principalSpecialization, PowerSeries.coeff_mk,
    finsum_eq_sum_of_support_subset _ (s := (range N).finsuppAntidiag k)]
  · refine sum_congr rfl fun d hd => ?_
    rw [mem_finsuppAntidiag'] at hd
    rw [Polynomial.coeff_X_pow, coeff_hsymmFun, if_pos (show d.degree = k from hd.1)]
    simp only [eq_comm]
  · intro d hd
    rw [Function.mem_support] at hd
    split_ifs at hd with hw
    · rw [coeff_hsymmFun] at hd
      split_ifs at hd with hdeg
      · have hsub : d.support ⊆ range N := by
          intro i hi
          have hle : i * d i ≤ d.sum fun i e => i * e :=
            single_le_sum (f := fun i => i * d i) (fun _ _ => Nat.zero_le _) hi
          have hdi : 1 ≤ d i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
          have : i ≤ i * d i := Nat.le_mul_of_pos_right i hdi
          exact mem_range.2 (by omega)
        rw [mem_coe, mem_finsuppAntidiag']
        exact ⟨hdeg, hsub⟩
      · simp at hd
    · exact absurd rfl hd

open PowerSeries.WithPiTopology in
/-- **Proposition 7.8.3**, `ps(h_k) = 1 / ((1 - q)(1 - q²) ⋯ (1 - q^k))` in `ℚ[[q]]`. -/
theorem principalSpecialization_hsymmFun (k : ℕ) :
    principalSpecialization ℚ (hsymmFun ℚ k) =
      (∏ j ∈ Icc 1 k, (1 - PowerSeries.X ^ j : PowerSeries ℚ))⁻¹ := by
  have hlim : Filter.Tendsto (fun N => (qBinom ℚ (N + k - 1) k : PowerSeries ℚ)) Filter.atTop
      (nhds (principalSpecialization ℚ (hsymmFun ℚ k))) := by
    rw [tendsto_iff_coeff_tendsto]
    intro m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop m] with N hN
    rw [Polynomial.coeff_coe, ← principalSpecializationFin_hsymmFun,
      coeff_principalSpecialization_hsymmFun ℚ hN]
  have hsub : Filter.Tendsto (fun N => N + k - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b + 1, fun a ha => by omega⟩
  rw [tendsto_nhds_unique hlim ((tendsto_qBinom_left k).comp hsub),
    ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp only [add_comm 1]

/-- `h_λ` as a product in the subalgebra of bounded-degree series. -/
theorem hsymmPartFun_eq_coe_prod {k : ℕ} (lam : k.Partition) :
    hsymmPartFun R lam =
      ((lam.parts.map fun i => (⟨hsymmFun R i, hsymmFun_mem_boundedDegree R i⟩ :
        boundedDegree R)).prod : MvPowerSeries ℕ R) := by
  have := map_multiset_prod (boundedDegree R).val
    (lam.parts.map fun i => (⟨hsymmFun R i, hsymmFun_mem_boundedDegree R i⟩ : boundedDegree R))
  rw [Subalgebra.coe_val] at this
  rw [this, Multiset.map_map, hsymmPartFun]
  rfl

end EnumerativeCombinatorics
