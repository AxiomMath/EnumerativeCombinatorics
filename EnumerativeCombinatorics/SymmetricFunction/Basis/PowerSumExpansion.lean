/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.ElementaryComplete

/-!
# `h_n` and `e_n` in the power-sum basis

Section 7.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 301,
Proposition 7.7.6: `h_n = ∑_{λ ⊢ n} z_λ⁻¹ p_λ` and `e_n = ∑_{λ ⊢ n} ε_λ z_λ⁻¹ p_λ`.

Both sides of each identity satisfy Newton's recurrence
`n f_n = ∑_{i=1}^n c_i p_i f_{n-i}` with `f_0 = 1`, where `c_i = 1` for `h` and
`c_i = (-1)^{i-1}` for `e`; such a recurrence has at most one solution over `ℚ`.

## Main results

* `EnumerativeCombinatorics.natCast_smul_hsymmFun`,
  `EnumerativeCombinatorics.natCast_smul_esymmFun`: Newton's recurrences for `h_n` and `e_n`.
* `EnumerativeCombinatorics.natCast_smul_sum_psumPartFun`: the recurrence for
  `∑_{λ ⊢ n} c_λ z_λ⁻¹ p_λ`.
* `EnumerativeCombinatorics.eq_of_natCast_smul_eq_sum`: uniqueness of solutions.

(7.22) and (7.23) themselves are `EnumerativeCombinatorics.hsymmFun_eq_sum_psumPartFun` and
`EnumerativeCombinatorics.esymmFun_eq_sum_psumPartFun`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section Coefficients

variable {R : Type*} [CommRing R]

/-- The coefficient of `x^d` in `p_i f`, for `i ≥ 1`. -/
theorem coeff_psumFun_mul {i : ℕ} (hi : i ≠ 0) (f : MvPowerSeries ℕ R) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (psumFun R i * f) =
      ∑ j ∈ d.support with i ≤ d j, MvPowerSeries.coeff (d - Finsupp.single j i) f := by
  classical
  rw [MvPowerSeries.coeff_mul]
  have hp : ∀ a : ℕ →₀ ℕ, MvPowerSeries.coeff a (psumFun R i) =
      if ∃ j, a = Finsupp.single j i then 1 else 0 :=
    fun _ => (if_neg hi).trans (if_congr Iff.rfl rfl rfl)
  simp only [hp, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => (Finsupp.single j i, d - Finsupp.single j i)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, Finsupp.mem_support_iff] at hj
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal]
    exact ⟨add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hj.2), j, rfl⟩
  · intro j₁ _ j₂ _ h
    exact (Finsupp.single_left_inj hi).1 (Prod.ext_iff.1 h).1
  · rintro ⟨a, b⟩ hab
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hab
    obtain ⟨hab, j, rfl⟩ := hab
    have hle : i ≤ d j := by
      rw [← hab, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    refine ⟨j, mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by omega), hle⟩, ?_⟩
    · simp only [Prod.mk.injEq, true_and]
      rw [← hab, add_tsub_cancel_left]
  · exact fun _ _ => rfl

/-- The coefficient of `x^d` in `∑_{i=1}^n c_i p_i f_{n-i}`, regrouped by the variable `x_j`
carrying `p_i`, when every exponent of `d` is at most `n`. -/
theorem coeff_sum_smul_psumFun_mul {n : ℕ} (c : ℕ → R) (f : ℕ → MvPowerSeries ℕ R)
    (d : ℕ →₀ ℕ) (hdn : ∀ j, d j ≤ n) :
    MvPowerSeries.coeff d (∑ i ∈ Icc 1 n, c i • (psumFun R i * f (n - i))) =
      ∑ j ∈ d.support, ∑ i ∈ Icc 1 (d j),
        c i * MvPowerSeries.coeff (d - Finsupp.single j i) (f (n - i)) := by
  classical
  rw [map_sum, sum_congr rfl fun i hi => by
    rw [MvPowerSeries.coeff_smul, coeff_psumFun_mul (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hi).1),
      mul_sum, sum_filter], sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_Icc]
  have := hdn j
  omega

/-- Removing `x_j^i` from `x^d` lowers the degree by `i`, when `i ≤ d_j`. -/
theorem degree_sub_single {d : ℕ →₀ ℕ} {j i : ℕ} (h : i ≤ d j) :
    (d - Finsupp.single j i).degree + i = d.degree := by
  conv_rhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h)]
  rw [map_add, Finsupp.degree_single]

/-- The coefficient of `x^d` in `∑_{i=1}^n c_i p_i f_{n-i}` vanishes off degree `n`, when each
`f_m` is homogeneous of degree `m`. -/
theorem coeff_sum_smul_psumFun_mul_eq_zero {n : ℕ} (c : ℕ → R) (f : ℕ → MvPowerSeries ℕ R)
    (hf : ∀ m (e : ℕ →₀ ℕ), e.degree ≠ m → MvPowerSeries.coeff e (f m) = 0)
    {d : ℕ →₀ ℕ} (hd : d.degree ≠ n) :
    MvPowerSeries.coeff d (∑ i ∈ Icc 1 n, c i • (psumFun R i * f (n - i))) = 0 := by
  classical
  rw [map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [MvPowerSeries.coeff_smul, coeff_psumFun_mul (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hi).1),
    sum_eq_zero fun j hj => hf _ _ ?_, mul_zero]
  have := degree_sub_single (mem_filter.1 hj).2
  have := (mem_Icc.1 hi).2
  omega

/-- When every exponent of `x^d` other than `d_j` is at most `1`, removing `x_j^i` leaves a
squarefree monomial of degree `n - i` iff `d_j - i ≤ 1`. -/
theorem degree_sub_single_eq_and_le_one_iff {d : ℕ →₀ ℕ} {n j i : ℕ} (hd : d.degree = n)
    (hk : ∀ k, k ≠ j → d k ≤ 1) (hi : i ≤ d j) :
    ((d - Finsupp.single j i).degree = n - i ∧ ∀ k, (d - Finsupp.single j i) k ≤ 1) ↔
      d j - i ≤ 1 := by
  refine ⟨fun h => by simpa using h.2 j, fun h => ⟨?_, fun k => ?_⟩⟩
  · have := degree_sub_single hi
    omega
  · rw [Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hkj
    · subst hkj
      exact h
    · exact (Nat.sub_le _ _).trans (hk k (Ne.symm hkj))

end Coefficients

/-! ### Newton's identities for `h_n` and `e_n` -/

/-- Newton's identity for the complete symmetric functions:
`n h_n = ∑_{i=1}^n p_i h_{n-i}`. -/
theorem natCast_smul_hsymmFun (n : ℕ) :
    (n : ℚ) • hsymmFun ℚ n = ∑ i ∈ Icc 1 n, (1 : ℚ) • (psumFun ℚ i * hsymmFun ℚ (n - i)) := by
  classical
  ext d
  rw [MvPowerSeries.coeff_smul, coeff_hsymmFun]
  by_cases hd : d.degree = n
  · rw [coeff_sum_smul_psumFun_mul _ _ _ fun j => hd ▸ Finsupp.le_degree j d]
    have : ∀ j ∈ d.support, ∑ i ∈ Icc 1 (d j),
        (1 : ℚ) * MvPowerSeries.coeff (d - Finsupp.single j i) (hsymmFun ℚ (n - i)) =
          (d j : ℚ) := by
      intro j _
      rw [sum_congr rfl fun i hi => by
        rw [coeff_hsymmFun, if_pos (by
          have := degree_sub_single (mem_Icc.1 hi).2
          have := Finsupp.le_degree j d
          omega), mul_one]]
      simp
    rw [sum_congr rfl this, if_pos hd, mul_one, ← hd, Finsupp.degree_apply, Nat.cast_sum]
  · rw [if_neg hd, mul_zero, coeff_sum_smul_psumFun_mul_eq_zero _ _
      (fun _ _ he => by rw [coeff_hsymmFun, if_neg he]) hd]

/-- For `m ≥ 1`, `∑_{i=1}^m (-1)^{i-1} [m - i ≤ 1] = [m = 1]`; the sign `(-1)^{i-1}` is
written `if Even i then -1 else 1`. -/
theorem sum_Icc_sign_mul_ite {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Icc 1 m, (if Even i then (-1 : ℚ) else 1) * (if m - i ≤ 1 then 1 else 0) =
      if m = 1 then 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rcases k with _ | k
  · simp
  · rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
      sum_eq_zero fun i hi => by
        rw [mem_Icc] at hi
        rw [if_neg (show ¬k + 1 + 1 - i ≤ 1 by omega), mul_zero]]
    simp only [show ¬k + 1 + 1 = 1 by omega, show k + 1 + 1 - (k + 1) ≤ 1 by omega,
      show k + 1 + 1 - (k + 1 + 1) ≤ 1 by omega, if_true, if_false, mul_one, zero_add]
    by_cases hk : Even k <;> simp [Nat.even_add_one, hk]

/-- Newton's identity for the elementary symmetric functions:
`n e_n = ∑_{i=1}^n (-1)^{i-1} p_i e_{n-i}`. -/
theorem natCast_smul_esymmFun (n : ℕ) :
    (n : ℚ) • esymmFun ℚ n = ∑ i ∈ Icc 1 n,
      (if Even i then (-1 : ℚ) else 1) • (psumFun ℚ i * esymmFun ℚ (n - i)) := by
  classical
  ext d
  rw [MvPowerSeries.coeff_smul, coeff_esymmFun_eq_ite]
  by_cases hd : d.degree = n
  · rw [coeff_sum_smul_psumFun_mul _ _ _ fun j => hd ▸ Finsupp.le_degree j d]
    have : ∀ j ∈ d.support, ∑ i ∈ Icc 1 (d j),
        (if Even i then (-1 : ℚ) else 1) *
          MvPowerSeries.coeff (d - Finsupp.single j i) (esymmFun ℚ (n - i)) =
          if (∀ k, k ≠ j → d k ≤ 1) ∧ d j = 1 then 1 else 0 := by
      intro j hj
      have hj1 : 1 ≤ d j := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
      by_cases hk : ∀ k, k ≠ j → d k ≤ 1
      · rw [sum_congr rfl fun i hi => by
          rw [coeff_esymmFun_eq_ite, if_congr
            (degree_sub_single_eq_and_le_one_iff hd hk (mem_Icc.1 hi).2) rfl rfl],
          sum_Icc_sign_mul_ite hj1]
        exact if_congr (and_iff_right hk).symm rfl rfl
      · rw [sum_eq_zero fun i hi => by
          refine mul_eq_zero_of_right _ ?_
          rw [coeff_esymmFun_eq_ite, if_neg]
          rintro ⟨-, h⟩
          push Not at hk
          obtain ⟨k, hkj, hk⟩ := hk
          have := h k
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hkj] at this
          omega]
        rw [if_neg (fun h => hk h.1)]
    rw [sum_congr rfl this]
    by_cases hs : ∀ i, d i ≤ 1
    · rw [if_pos ⟨hd, hs⟩, mul_one, ← hd, Finsupp.degree_apply, Nat.cast_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj1 : d j = 1 := le_antisymm (hs j)
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj))
      rw [if_pos ⟨fun k _ => hs k, hj1⟩, hj1, Nat.cast_one]
    · rw [if_neg (fun h => hs h.2), mul_zero]
      symm
      refine sum_eq_zero fun j _ => if_neg ?_
      rintro ⟨hk, hj⟩
      exact hs fun k => if hkj : k = j then hkj ▸ hj.le else hk k hkj
  · rw [if_neg (fun h => hd h.1), mul_zero, coeff_sum_smul_psumFun_mul_eq_zero _ _
      (fun _ _ he => by rw [coeff_esymmFun_eq_ite, if_neg fun h => he h.1]) hd]

/-! ### Newton's recurrence for the power-sum side -/

/-- `z` of a multiset `t`: the product over its distinct elements `k` of `k^{m_k} m_k!`, `m_k`
the multiplicity of `k` in `t`; `zee λ` is `multisetZee λ.parts`. -/
def multisetZee (t : Multiset ℕ) : ℕ :=
  ∏ k ∈ t.toFinset, k ^ t.count k * (t.count k).factorial

/-- `z_λ` is `z` of the multiset of parts of `λ`. -/
theorem zee_eq_multisetZee {n : ℕ} (lam : n.Partition) : zee lam = multisetZee lam.parts :=
  rfl

/-- Adding an element `i` to `t` multiplies `z` by `i m_i`, `m_i` the new multiplicity of `i`. -/
theorem multisetZee_cons (i : ℕ) (t : Multiset ℕ) :
    multisetZee (i ::ₘ t) = i * (t.count i + 1) * multisetZee t := by
  classical
  unfold multisetZee
  by_cases h : i ∈ t
  · have hm := Multiset.mem_toFinset.2 h
    rw [Multiset.toFinset_cons, insert_eq_of_mem hm, ← mul_prod_erase _ _ hm,
      ← mul_prod_erase _ _ hm,
      prod_congr rfl fun k hk => by rw [Multiset.count_cons_of_ne (ne_of_mem_erase hk)],
      Multiset.count_cons_self, pow_succ, Nat.factorial_succ]
    ring
  · rw [Multiset.toFinset_cons, prod_insert (by simpa using h), Multiset.count_cons_self,
      Multiset.count_eq_zero.2 h,
      prod_congr rfl fun k hk => by
        rw [Multiset.count_cons_of_ne (by rintro rfl; exact h (Multiset.mem_toFinset.1 hk))]]
    simp

/-- `z` of a multiset of positive integers is nonzero. -/
theorem multisetZee_ne_zero {t : Multiset ℕ} (ht : ∀ k ∈ t, 0 < k) : multisetZee t ≠ 0 := by
  unfold multisetZee
  refine prod_ne_zero_iff.2 fun k hk => ?_
  have := ht k (Multiset.mem_toFinset.1 hk)
  positivity

/-- For `λ ⊢ n`: `n ε z_λ⁻¹ = ∑_{i} c_i ε z_{λ ∖ i}⁻¹`, the sum over the distinct parts `i` of
`λ`, where `ε` is the product of the weights `c` over the parts. -/
theorem natCast_mul_prod_mul_inv_zee (c : ℕ → ℚ) {n : ℕ} (lam : n.Partition) :
    (n : ℚ) * ((lam.parts.map c).prod * (zee lam : ℚ)⁻¹) =
      ∑ i ∈ lam.parts.toFinset, c i *
        (((lam.parts.erase i).map c).prod * (multisetZee (lam.parts.erase i) : ℚ)⁻¹) := by
  classical
  have hterm : ∀ i ∈ lam.parts.toFinset, c i *
      (((lam.parts.erase i).map c).prod * (multisetZee (lam.parts.erase i) : ℚ)⁻¹) =
        ((lam.parts.map c).prod * (zee lam : ℚ)⁻¹) * ((lam.parts.count i : ℚ) * i) := by
    intro i hi
    have hi' := Multiset.mem_toFinset.1 hi
    have hZ : (zee lam : ℚ) = i * (lam.parts.count i) * multisetZee (lam.parts.erase i) := by
      rw [zee_eq_multisetZee]
      conv_lhs => rw [← Multiset.cons_erase hi']
      conv_rhs => rw [← Multiset.cons_erase hi']
      rw [multisetZee_cons, Multiset.erase_cons_head, Multiset.count_cons_self]
      push_cast
      ring
    have hw := Multiset.prod_map_erase (f := c) hi'
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (lam.parts_pos hi').ne'
    have hc0 : (lam.parts.count i : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Multiset.count_ne_zero.2 hi')
    have hz0 : (multisetZee (lam.parts.erase i) : ℚ) ≠ 0 := Nat.cast_ne_zero.2
      (multisetZee_ne_zero fun k hk => lam.parts_pos (Multiset.mem_of_mem_erase hk))
    rw [hZ, ← hw]
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum, mul_comm]
  congr 1
  have h : ((lam.parts.sum : ℕ) : ℚ) =
      ∑ i ∈ lam.parts.toFinset, (lam.parts.count i : ℚ) * i := by
    rw [sum_multiset_count, Nat.cast_sum]
    simp
  rwa [lam.parts_sum] at h

/-- Reindexing: a pair `(λ, i)` with `λ ⊢ n` and `i` a part of `λ` is the same as a pair
`(i, μ)` with `1 ≤ i ≤ n` and `μ ⊢ n - i`, via `μ = λ ∖ i`, `λ = μ ∪ i`. -/
theorem sum_sum_toFinset_erase_eq {M : Type*} [AddCommMonoid M] (n : ℕ)
    (G : ℕ → Multiset ℕ → M) :
    ∑ lam : n.Partition, ∑ i ∈ lam.parts.toFinset, G i (lam.parts.erase i) =
      ∑ i ∈ Icc 1 n, ∑ mu : (n - i).Partition, G i mu.parts := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun x hx => ⟨x.2, ⟨x.1.parts.erase x.2,
      fun h => x.1.parts_pos (Multiset.mem_of_mem_erase h), by
        have h := Multiset.sum_erase (Multiset.mem_toFinset.1 (mem_sigma.1 hx).2)
        rw [x.1.parts_sum] at h
        omega⟩⟩)
    (fun y hy => ⟨⟨y.1 ::ₘ y.2.parts, fun h => by
        rcases Multiset.mem_cons.1 h with h | h
        · exact h ▸ (mem_Icc.1 (mem_sigma.1 hy).1).1
        · exact y.2.parts_pos h, by
        rw [Multiset.sum_cons, y.2.parts_sum]
        have := (mem_Icc.1 (mem_sigma.1 hy).1).2
        omega⟩, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := Multiset.mem_toFinset.1 (mem_sigma.1 hx).2
    refine mem_sigma.2 ⟨mem_Icc.2 ⟨x.1.parts_pos hx', ?_⟩, mem_univ _⟩
    have h := Multiset.le_sum_of_mem hx'
    rwa [x.1.parts_sum] at h
  · intro y _
    exact mem_sigma.2 ⟨mem_univ _, Multiset.mem_toFinset.2 (Multiset.mem_cons_self _ _)⟩
  · intro x hx
    exact Sigma.ext (Nat.Partition.ext
      (Multiset.cons_erase (Multiset.mem_toFinset.1 (mem_sigma.1 hx).2))) HEq.rfl
  · intro y _
    exact Sigma.ext rfl (heq_of_eq (Nat.Partition.ext (Multiset.erase_cons_head _ _)))
  · exact fun _ _ => rfl

/-- Newton's recurrence for `S_n = ∑_{λ ⊢ n} ε_λ z_λ⁻¹ p_λ`, `ε_λ` the product of the weights
`c` over the parts of `λ`: `n S_n = ∑_{i=1}^n c_i p_i S_{n-i}`. -/
theorem natCast_smul_sum_psumPartFun (c : ℕ → ℚ) (n : ℕ) :
    (n : ℚ) • ∑ lam : n.Partition, ((lam.parts.map c).prod * (zee lam : ℚ)⁻¹) •
        psumPartFun ℚ lam =
      ∑ i ∈ Icc 1 n, c i • (psumFun ℚ i * ∑ mu : (n - i).Partition,
        ((mu.parts.map c).prod * (zee mu : ℚ)⁻¹) • psumPartFun ℚ mu) := by
  classical
  let G : ℕ → Multiset ℕ → MvPowerSeries ℕ ℚ := fun i t =>
    (c i * ((t.map c).prod * (multisetZee t : ℚ)⁻¹)) • (psumFun ℚ i * (t.map (psumFun ℚ)).prod)
  have hR : ∀ i, c i • (psumFun ℚ i * ∑ mu : (n - i).Partition,
      ((mu.parts.map c).prod * (zee mu : ℚ)⁻¹) • psumPartFun ℚ mu) =
        ∑ mu : (n - i).Partition, G i mu.parts := by
    intro i
    rw [mul_sum, smul_sum]
    refine sum_congr rfl fun mu _ => ?_
    simp only [G, mul_smul_comm, smul_smul, zee_eq_multisetZee, psumPartFun]
  have hL : ∀ lam : n.Partition, (n : ℚ) • (((lam.parts.map c).prod * (zee lam : ℚ)⁻¹) •
      psumPartFun ℚ lam) = ∑ i ∈ lam.parts.toFinset, G i (lam.parts.erase i) := by
    intro lam
    rw [smul_smul, natCast_mul_prod_mul_inv_zee, sum_smul]
    refine sum_congr rfl fun i hi => ?_
    simp only [G, psumPartFun]
    rw [Multiset.prod_map_erase (Multiset.mem_toFinset.1 hi)]
  rw [smul_sum, sum_congr rfl fun lam _ => hL lam, sum_sum_toFinset_erase_eq,
    sum_congr rfl fun i _ => (hR i).symm]

/-- A sequence `f` with `f_0 = g_0` and `n f_n = ∑_{i=1}^n c_i p_i f_{n-i}` for every `n`,
like `g`, is `g`. -/
theorem eq_of_natCast_smul_eq_sum (c : ℕ → ℚ) {f g : ℕ → MvPowerSeries ℕ ℚ} (h0 : f 0 = g 0)
    (hf : ∀ n : ℕ, (n : ℚ) • f n = ∑ i ∈ Icc 1 n, c i • (psumFun ℚ i * f (n - i)))
    (hg : ∀ n : ℕ, (n : ℚ) • g n = ∑ i ∈ Icc 1 n, c i • (psumFun ℚ i * g (n - i))) (n : ℕ) :
    f n = g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    · refine smul_right_injective _ (Nat.cast_ne_zero.2 hn.ne' : (n : ℚ) ≠ 0) ?_
      change (n : ℚ) • f n = (n : ℚ) • g n
      rw [hf, hg]
      exact sum_congr rfl fun i hi => by rw [ih (n - i) (Nat.sub_lt hn (mem_Icc.1 hi).1)]

/-- `∑_{λ ⊢ 0} ε_λ z_λ⁻¹ p_λ = 1`: the only partition of `0` is the empty one. -/
theorem sum_psumPartFun_zero (c : ℕ → ℚ) :
    ∑ lam : (0 : ℕ).Partition, ((lam.parts.map c).prod * (zee lam : ℚ)⁻¹) •
      psumPartFun ℚ lam = 1 := by
  rw [Fintype.sum_unique]
  simp [zee, psumPartFun]

/-- The product of the signs `(-1)^{i-1}` over a multiset is `(-1)` to the number of its even
elements. -/
theorem prod_map_sign (s : Multiset ℕ) :
    (s.map fun i => if Even i then (-1 : ℚ) else 1).prod = (-1) ^ (s.filter Even).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.filter_cons]
    split_ifs with ha
    · rw [Multiset.singleton_add, Multiset.card_cons, pow_succ]
      ring
    · simp

end EnumerativeCombinatorics
