/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Omega
public import EnumerativeCombinatorics.SymmetricFunction.Omega.Involution
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSumExpansion

/-!
# The involution `ω` on power sums (Section 7.7)

Section 7.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 300-301.
The power sums `p_λ` are eigenvectors of the involution `ω`, with eigenvalue `ε_λ`; and the
complete and elementary symmetric functions `h_n`, `e_n` expand in the `p_λ` with coefficients
`z_λ⁻¹` and `ε_λ z_λ⁻¹`.

Newton's identities `n h_n = ∑_{i=1}^n p_i h_{n-i}` and
`n e_n = ∑_{i=1}^n (-1)^{i-1} p_i e_{n-i}` hold in `MvPowerSeries ℕ R` over any commutative
ring `R`. Applying `ω` to the first and comparing with the second gives, by induction on `n`,
`ω p_n = (-1)^{n-1} p_n`, hence `ω p_λ = ε_λ p_λ` (Proposition 7.7.5).

## Main results

* `EnumerativeCombinatorics.nsmul_hsymmFun_eq_sum_psumFun_mul`: `n h_n = ∑_{i=1}^n p_i h_{n-i}`.
* `EnumerativeCombinatorics.nsmul_esymmFun_eq_sum_psumFun_mul`:
  `n e_n = ∑_{i=1}^n (-1)^{i-1} p_i e_{n-i}`.
* `EnumerativeCombinatorics.psumFun_mem_symmetricFunctions`: `p_n ∈ Λ_R`.
* `EnumerativeCombinatorics.omegaInvolution_psumFun_succ`: `ω p_{m+1} = (-1)^m p_{m+1}`.
* `EnumerativeCombinatorics.omegaInvolution_multiset_prod_psumFun`: `ω` multiplies a product
  `∏_{a ∈ s} p_a` of power sums of positive degrees by `(-1)` to the number of even `a ∈ s`.
* `EnumerativeCombinatorics.omegaInvolution_psumPartFun`: `ω p_λ = ε_λ p_λ` (Proposition 7.7.5),
  over any commutative ring.
* `EnumerativeCombinatorics.hsymmFun_eq_sum_psumPartFun`: `h_n = ∑_{λ ⊢ n} z_λ⁻¹ p_λ` ((7.22)).
* `EnumerativeCombinatorics.esymmFun_eq_sum_psumPartFun`: `e_n = ∑_{λ ⊢ n} ε_λ z_λ⁻¹ p_λ` ((7.23)).

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp Finset

variable (R : Type*) [CommRing R]

/-- Each exponent of `x^d` is at most its degree. -/
theorem apply_le_degree (d : ℕ →₀ ℕ) (j : ℕ) : d j ≤ d.degree := by
  simpa using Finsupp.degree_mono (Finsupp.single_le_iff.2 le_rfl : single j (d j) ≤ d)

/-- Removing `i + 1` from the `j`-th exponent of `x^d` with `|d| ≠ n` does not give degree
`n - (i + 1)` when `i < n`. -/
theorem degree_sub_single_ne {d : ℕ →₀ ℕ} {n i j : ℕ} (hd : d.degree ≠ n) (hi : i < n)
    (h : i + 1 ≤ d j) : (d - single j (i + 1)).degree ≠ n - (i + 1) := by
  rw [Nat.eq_sub_of_add_eq (degree_sub_single h)]
  have := apply_le_degree d j
  omega

/-- `∑_{i=1}^n #{j : d_j ≥ i} = |d|` when every exponent is at most `n`. -/
theorem sum_range_card_filter_le (d : ℕ →₀ ℕ) {n : ℕ} (h : ∀ j, d j ≤ n) :
    ∑ i ∈ range n, #{j ∈ d.support | i + 1 ≤ d j} = d.degree := by
  classical
  simp_rw [card_filter]
  rw [Finset.sum_comm, degree_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← card_filter]
  have : {i ∈ range n | i + 1 ≤ d j} = range (d j) := by
    ext i
    simp only [mem_filter, mem_range]
    have := h j
    omega
  rw [this, card_range]

/-- **Newton's identity** for the complete symmetric functions: `n h_n = ∑_{i=1}^n p_i h_{n-i}`. -/
theorem nsmul_hsymmFun_eq_sum_psumFun_mul (n : ℕ) :
    n • hsymmFun R n = ∑ i ∈ range n, psumFun R (i + 1) * hsymmFun R (n - (i + 1)) := by
  classical
  ext d
  rw [map_nsmul, map_sum]
  simp_rw [coeff_psumFun_mul (Nat.succ_ne_zero _), coeff_hsymmFun]
  by_cases hd : d.degree = n
  · have key : ∀ i ∈ range n, ∀ j ∈ {j ∈ d.support | i + 1 ≤ d j},
        (if (d - single j (i + 1)).degree = n - (i + 1) then (1 : R) else 0) = 1 := by
      intro i _ j hj
      rw [if_pos (by rw [Nat.eq_sub_of_add_eq (degree_sub_single (mem_filter.1 hj).2), hd])]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (key i hi), if_pos hd]
    simp only [sum_const]
    rw [← Finset.sum_smul, sum_range_card_filter_le d (fun j => hd ▸ apply_le_degree d j), hd]
  · rw [if_neg hd, smul_zero]
    exact (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      if_neg (degree_sub_single_ne hd (mem_range.1 hi) (mem_filter.1 hj).2)).symm

/-- For `1 ≤ m ≤ n`, `∑_{i = m-2}^{m-1} (-1)^i` (the indices in `[0, n)`) is `1` if `m = 1` and
`0` otherwise. -/
theorem sum_range_ite_neg_one_pow {m n : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ n) :
    ∑ i ∈ range n, (if i + 1 ≤ m ∧ m ≤ i + 2 then (-1 : R) ^ i else 0) =
      if m = 1 then 1 else 0 := by
  classical
  rw [← sum_filter]
  obtain rfl | ⟨k, rfl⟩ : m = 1 ∨ ∃ k, m = k + 2 := by
    rcases m with _ | _ | k
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl⟩
  · have : {i ∈ range n | i + 1 ≤ 1 ∧ 1 ≤ i + 2} = {0} := by
      ext i
      simp only [mem_filter, mem_range, mem_singleton]
      omega
    rw [this, sum_singleton, if_pos rfl, pow_zero]
  · have : {i ∈ range n | i + 1 ≤ k + 2 ∧ k + 2 ≤ i + 2} = {k, k + 1} := by
      ext i
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      omega
    rw [this, sum_pair (by omega), if_neg (by omega), pow_succ]
    ring

/-- Subtracting `i + 1` from the `j`-th exponent leaves every exponent at most `1` iff all
other exponents are at most `1` and `d j ≤ i + 2`. -/
theorem tsub_single_apply_le_one_iff {d : ℕ →₀ ℕ} {i j : ℕ} (h : i + 1 ≤ d j) :
    (∀ k, (d - single j (i + 1)) k ≤ 1) ↔ (∀ k, k ≠ j → d k ≤ 1) ∧ d j ≤ i + 2 := by
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
  refine ⟨fun H => ⟨fun k hk => ?_, ?_⟩, fun ⟨H1, H2⟩ k => ?_⟩
  · simpa [Ne.symm hk] using H k
  · have := H j
    rw [if_pos rfl] at this
    omega
  · by_cases hk : j = k
    · subst hk
      rw [if_pos rfl]
      omega
    · simpa [hk] using H1 k (Ne.symm hk)

/-- For `j` in the support of `d` with `|d| = n`, the alternating sum of `(-1)^i` over the `i < n`
with `i + 1 ≤ d j ≤ i + 2` (and all other exponents at most `1`) is `1` if `d` is squarefree and
`0` otherwise. -/
theorem sum_range_ite_neg_one_pow_of_mem_support {d : ℕ →₀ ℕ} {n j : ℕ} (hn : d j ≤ n)
    (hj : j ∈ d.support) [Decidable (∀ k, d k ≤ 1)] [∀ i, Decidable (i + 1 ≤ d j ∧
      ((∀ k, k ≠ j → d k ≤ 1) ∧ d j ≤ i + 2))] :
    ∑ i ∈ range n,
      (if i + 1 ≤ d j ∧ ((∀ k, k ≠ j → d k ≤ 1) ∧ d j ≤ i + 2) then (-1 : R) ^ i else 0) =
        if ∀ k, d k ≤ 1 then 1 else 0 := by
  classical
  have hj0 : 1 ≤ d j := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
  by_cases hQ : ∀ k, k ≠ j → d k ≤ 1
  · rw [sum_congr rfl fun i _ => if_congr (show (i + 1 ≤ d j ∧ (∀ k, k ≠ j → d k ≤ 1) ∧
        d j ≤ i + 2) ↔ (i + 1 ≤ d j ∧ d j ≤ i + 2) from
        ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hQ, h.2⟩⟩) rfl rfl,
      sum_range_ite_neg_one_pow R hj0 hn]
    refine if_congr ⟨fun h k => ?_, fun h => ?_⟩ rfl rfl
    · by_cases hk : k = j
      · rw [hk, h]
      · exact hQ k hk
    · have := h j
      omega
  · rw [if_neg (fun h => hQ fun k _ => h k)]
    exact sum_eq_zero fun i _ => if_neg fun H => hQ H.2.1

/-- **Newton's identity** for the elementary symmetric functions:
`n e_n = ∑_{i=1}^n (-1)^{i-1} p_i e_{n-i}`. -/
theorem nsmul_esymmFun_eq_sum_psumFun_mul (n : ℕ) :
    n • esymmFun R n =
      ∑ i ∈ range n, (-1 : R) ^ i • (psumFun R (i + 1) * esymmFun R (n - (i + 1))) := by
  classical
  ext d
  rw [map_nsmul, map_sum]
  simp_rw [coeff_smul, coeff_psumFun_mul (Nat.succ_ne_zero _), coeff_esymmFun_eq_ite]
  by_cases hd : d.degree = n
  · have hcond : ∀ i j, i + 1 ≤ d j →
        (((d - single j (i + 1)).degree = n - (i + 1) ∧ ∀ k, (d - single j (i + 1)) k ≤ 1) ↔
          ((∀ k, k ≠ j → d k ≤ 1) ∧ d j ≤ i + 2)) := fun i j h => by
      rw [Nat.eq_sub_of_add_eq (degree_sub_single h), hd, ← tsub_single_apply_le_one_iff h]
      exact and_iff_right rfl
    have step : ∀ i ∈ range n,
        (-1 : R) ^ i * ∑ j ∈ d.support with i + 1 ≤ d j,
          (if (d - single j (i + 1)).degree = n - (i + 1) ∧
            ∀ k, (d - single j (i + 1)) k ≤ 1 then (1 : R) else 0) =
        ∑ j ∈ d.support,
          (if i + 1 ≤ d j ∧ ((∀ k, k ≠ j → d k ≤ 1) ∧ d j ≤ i + 2) then (-1 : R) ^ i
            else 0) := by
      intro i _
      rw [Finset.mul_sum, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i + 1 ≤ d j
      · rw [if_pos h, if_congr (hcond i j h) rfl rfl]
        by_cases h' : (∀ k, k ≠ j → d k ≤ 1) ∧ d j ≤ i + 2
        · rw [if_pos h', if_pos ⟨h, h'⟩, mul_one]
        · rw [if_neg h', if_neg (fun H => h' H.2), mul_zero]
      · rw [if_neg h, if_neg (fun H => h H.1)]
    rw [sum_congr rfl step, Finset.sum_comm, sum_congr rfl fun j hj =>
        sum_range_ite_neg_one_pow_of_mem_support R (hd ▸ apply_le_degree d j) hj,
      sum_const, if_congr (and_iff_right hd) rfl rfl]
    by_cases hsq : ∀ k, d k ≤ 1
    · rw [if_pos hsq]
      congr 1
      rw [← hd, card_eq_sum_ones, degree_apply]
      refine sum_congr rfl fun j hj => ?_
      have := hsq j
      have := Finsupp.mem_support_iff.1 hj
      omega
    · rw [if_neg hsq, smul_zero, smul_zero]
  · rw [if_neg (fun h => hd h.1), smul_zero]
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    rw [Finset.sum_eq_zero fun j hj =>
      if_neg fun H => degree_sub_single_ne hd (mem_range.1 hi) (mem_filter.1 hj).2 H.1, mul_zero]

/-- `p_0 = 1`. -/
theorem psumFun_zero : psumFun R 0 = 1 := by
  ext d
  rw [coeff_one]
  unfold psumFun
  simp only [if_true]
  exact if_congr Iff.rfl rfl rfl

/-- The power sum `p_k` lies in `Λ_R`: by Newton's identity `p_k = k h_k - ∑_{i<k} p_i h_{k-i}`. -/
theorem psumFun_mem_symmetricFunctions (k : ℕ) : psumFun R k ∈ symmetricFunctions R := by
  have hh : ∀ j, hsymmFun R j ∈ symmetricFunctions R := fun j =>
    (Submodule.mem_inf.1 (hsymmFun_mem_symmetricFunctionsDeg R j)).1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | m
    · rw [psumFun_zero]
      exact one_mem _
    · have hN := nsmul_hsymmFun_eq_sum_psumFun_mul R (m + 1)
      rw [sum_range_succ, Nat.sub_self, hsymmFun_zero, mul_one] at hN
      rw [eq_sub_of_add_eq' hN.symm]
      refine sub_mem (nsmul_mem (hh _) _) (sum_mem fun i hi => mul_mem (ih _ ?_) (hh _))
      have := mem_range.1 hi
      omega

/-- `ω p_{m+1} = (-1)^m p_{m+1}`: apply `ω` to Newton's identity for the `h_n` and compare with
Newton's identity for the `e_n`, by strong induction on `m`. -/
theorem omegaInvolution_psumFun_succ (m : ℕ) :
    omegaInvolution R (psumFun R (m + 1)) = (-1 : R) ^ m • psumFun R (m + 1) := by
  obtain ⟨_, hmul, _, _⟩ := omega_spec R
  have hh : ∀ j, hsymmFun R j ∈ symmetricFunctions R := fun j =>
    (Submodule.mem_inf.1 (hsymmFun_mem_symmetricFunctionsDeg R j)).1
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hN := congrArg (omegaInvolution R) (nsmul_hsymmFun_eq_sum_psumFun_mul R (m + 1))
    rw [map_nsmul, omegaInvolution_hsymmFun, nsmul_esymmFun_eq_sum_psumFun_mul, map_sum] at hN
    have key : ∀ i ∈ range (m + 1),
        omegaInvolution R (psumFun R (i + 1) * hsymmFun R (m + 1 - (i + 1))) =
          omegaInvolution R (psumFun R (i + 1)) * esymmFun R (m + 1 - (i + 1)) := fun i _ => by
      rw [hmul _ (psumFun_mem_symmetricFunctions R _) _ (hh _), omegaInvolution_hsymmFun]
    rw [sum_congr rfl key, sum_range_succ, sum_range_succ] at hN
    have hlow : ∑ i ∈ range m, (-1 : R) ^ i • (psumFun R (i + 1) * esymmFun R (m + 1 - (i + 1))) =
        ∑ i ∈ range m, omegaInvolution R (psumFun R (i + 1)) * esymmFun R (m + 1 - (i + 1)) :=
      sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi), smul_mul_assoc]
    rw [hlow, add_right_inj, Nat.sub_self, esymmFun_zero, mul_one, mul_one] at hN
    exact hN.symm

/-- For a multiset `s` of positive integers, `p_s = ∏_{a ∈ s} p_a` lies in `Λ_R` and
`ω p_s = (-1)^{#\{a ∈ s even\}} p_s`. -/
theorem omegaInvolution_multiset_prod_psumFun (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    (s.map (psumFun R)).prod ∈ symmetricFunctions R ∧
      omegaInvolution R (s.map (psumFun R)).prod =
        (-1 : R) ^ (s.filter Even).card • (s.map (psumFun R)).prod := by
  obtain ⟨_, hmul, hone, _⟩ := omega_spec R
  induction s using Multiset.induction_on with
  | empty => simp [hone, one_mem]
  | cons a s ih =>
    obtain ⟨ih1, ih2⟩ := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 (hs a (Multiset.mem_cons_self a s))
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨mul_mem (psumFun_mem_symmetricFunctions R _) ih1, ?_⟩
    rw [hmul _ (psumFun_mem_symmetricFunctions R _) _ ih1, omegaInvolution_psumFun_succ, ih2,
      smul_mul_smul_comm, Multiset.filter_cons, Multiset.card_add]
    congr 1
    by_cases hb : Even (b + 1)
    · have hodd : Odd b := by simpa [Nat.even_add_one] using hb
      rw [if_pos hb, Multiset.card_singleton, pow_add, hodd.neg_one_pow, pow_one]
    · have heven : Even b := by simpa [Nat.even_add_one] using hb
      rw [if_neg hb, Multiset.card_zero, zero_add, heven.neg_one_pow, one_mul]

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

variable (R : Type*) [CommRing R]

/-- **Proposition 7.7.5** (p. 300). For a partition `λ ⊢ n`, `ω p_λ = ε_λ p_λ`: the power sum
`p_λ` is an eigenvector of `ω` with eigenvalue `ε_λ`. -/
@[enumerative_combinatorics "prop_7_7_5"]
theorem omegaInvolution_psumPartFun {n : ℕ} (lam : n.Partition) :
    omegaInvolution R (psumPartFun R lam) = (partitionSign lam : R) • psumPartFun R lam := by
  rw [psumPartFun, (omegaInvolution_multiset_prod_psumFun R lam.parts
    fun a ha => lam.parts_pos ha).2, partitionSign]
  push_cast
  rfl

/-- **Proposition 7.7.6**, (7.22) (p. 301): `h_n = ∑_{λ ⊢ n} z_λ⁻¹ p_λ`. -/
@[enumerative_combinatorics "prop_7_7_6a"]
theorem hsymmFun_eq_sum_psumPartFun (n : ℕ) :
    hsymmFun ℚ n = ∑ lam : n.Partition, ((zee lam : ℚ)⁻¹) • psumPartFun ℚ lam := by
  have := eq_of_natCast_smul_eq_sum (fun _ => 1) (f := hsymmFun ℚ)
    (g := fun n => ∑ lam : n.Partition,
      ((lam.parts.map fun _ => (1 : ℚ)).prod * (zee lam : ℚ)⁻¹) • psumPartFun ℚ lam)
    (by rw [hsymmFun_zero, sum_psumPartFun_zero]) natCast_smul_hsymmFun
    (natCast_smul_sum_psumPartFun _) n
  simpa using this

/-- **Proposition 7.7.6**, (7.23) (p. 301): `e_n = ∑_{λ ⊢ n} ε_λ z_λ⁻¹ p_λ`. -/
@[enumerative_combinatorics "prop_7_7_6b"]
theorem esymmFun_eq_sum_psumPartFun (n : ℕ) :
    esymmFun ℚ n =
      ∑ lam : n.Partition, ((partitionSign lam : ℚ) * (zee lam : ℚ)⁻¹) • psumPartFun ℚ lam := by
  have := eq_of_natCast_smul_eq_sum (fun i => if Even i then (-1 : ℚ) else 1)
    (f := esymmFun ℚ)
    (g := fun n => ∑ lam : n.Partition,
      ((lam.parts.map fun i => if Even i then (-1 : ℚ) else 1).prod * (zee lam : ℚ)⁻¹) •
        psumPartFun ℚ lam)
    (by rw [esymmFun_zero, sum_psumPartFun_zero]) natCast_smul_esymmFun
    (natCast_smul_sum_psumPartFun _) n
  rw [this]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [prod_map_sign, partitionSign]
  push_cast
  rfl

end EnumerativeCombinatorics
