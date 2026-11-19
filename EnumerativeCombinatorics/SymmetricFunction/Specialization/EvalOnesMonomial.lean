/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Basic

/-!
# The monomial symmetric functions at `1ⁿ`

`m_λ(1ⁿ)` is the number of monomials `x^d` in `x_1, …, x_n` whose nonzero exponents are the parts
of `λ`. Choosing the `ℓ(λ)` variables that occur and then an arrangement of the parts on them gives
`m_λ(1ⁿ) = (n choose ℓ(λ)) · ℓ(λ)! / (m_1(λ)! m_2(λ)! ⋯)` (Stanley, *Enumerative Combinatorics*
Vol. 2, Proposition 7.8.3, p. 303).

## Main definitions

* `expMultisetFiber n ν`: the exponent vectors `d` supported in `{0, …, n - 1}` whose multiset of
  nonzero entries is `ν`.

## Main results

* `card_expMultisetFiber_mul_prod_factorial`: if `0 ∉ ν`, then
  `#(expMultisetFiber n ν) · ∏ᵢ (mult_ν i)! = (n choose #ν) · #ν!`;
* `card_expMultisetFiber`: if `0 ∉ ν`, then
  `#(expMultisetFiber n ν) = (n choose #ν) · (#ν; mult_ν)`.
* `evalOnes_monomialSymm_eq_card`: `m_λ(1ⁿ) = #(expMultisetFiber n λ)`.

## Implementation notes

The count is proved by induction on `n`, splitting an exponent vector supported in
`{0, …, n}` according to its last entry `d n`: either `d n = 0`, or `d n = a` is a part of `ν`
and the remaining entries have nonzero values `ν - {a}`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset MvPowerSeries

/-- On a vector supported in `s`, the nonzero entries are the nonzero values on `s`. -/
theorem expMultiset_eq_filter_map {d : ℕ →₀ ℕ} {s : Finset ℕ} (hd : d.support ⊆ s) :
    expMultiset d = (s.val.map d).filter (· ≠ 0) := by
  classical
  rw [Multiset.filter_map, expMultiset]
  congr 1
  have : d.support = s.filter (fun i => d i ≠ 0) := by
    ext i
    simp only [Finsupp.mem_support_iff, mem_filter, iff_and_self]
    exact fun h => hd (Finsupp.mem_support_iff.mpr h)
  rw [this]
  rfl

/-- The multiset of nonzero entries of a vector does not contain `0`. -/
@[simp]
theorem zero_notMem_expMultiset (d : ℕ →₀ ℕ) : 0 ∉ expMultiset d := by
  simp [expMultiset]

/-- On a vector supported in `s`, the nonzero entries sum to `∑ i ∈ s, d i`. -/
theorem sum_expMultiset {d : ℕ →₀ ℕ} {s : Finset ℕ} (hd : d.support ⊆ s) :
    (expMultiset d).sum = ∑ i ∈ s, d i := by
  change ∑ i ∈ d.support, d i = _
  exact sum_subset hd fun i _ hi => by simpa using hi

/-- Adding a new nonzero entry `a` at an index outside the support adds `a` to the nonzero
entries. -/
theorem expMultiset_add_single {g : ℕ →₀ ℕ} {n a : ℕ} (hg : g n = 0) (ha : a ≠ 0) :
    expMultiset (g + Finsupp.single n a) = a ::ₘ expMultiset g := by
  classical
  have hn : n ∉ g.support := by simpa using hg
  have hsupp : (g + Finsupp.single n a).support = insert n g.support := by
    rw [Finsupp.support_add_eq (by simpa [Finsupp.support_single _ ha] using hn),
      Finsupp.support_single _ ha, union_comm, insert_eq]
  rw [expMultiset, hsupp, insert_val_of_notMem hn, Multiset.map_cons, expMultiset]
  congr 1
  · simp [hg]
  · refine Multiset.map_congr rfl fun i hi => ?_
    have : i ≠ n := fun h => hn (h ▸ hi)
    simp [this.symm]

/-- The exponent vectors `d` supported in `{0, …, n - 1}` whose multiset of nonzero entries is
`ν`. -/
noncomputable def expMultisetFiber (n : ℕ) (ν : Multiset ℕ) : Finset (ℕ →₀ ℕ) := by
  classical
  exact ((range n).finsuppAntidiag ν.sum).filter fun d => expMultiset d = ν

/-- `d ∈ expMultisetFiber n ν` if and only if `d` is supported in `{0, …, n - 1}` and its multiset
of nonzero entries is `ν`. -/
@[simp]
theorem mem_expMultisetFiber {n : ℕ} {ν : Multiset ℕ} {d : ℕ →₀ ℕ} :
    d ∈ expMultisetFiber n ν ↔ d.support ⊆ range n ∧ expMultiset d = ν := by
  classical
  unfold expMultisetFiber
  rw [mem_filter, mem_finsuppAntidiag]
  exact ⟨fun ⟨⟨_, h⟩, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨⟨by rw [← h', sum_expMultiset h], h⟩, h'⟩⟩

/-- The vectors in `expMultisetFiber (n + 1) ν` with `d n = 0` are exactly those in
`expMultisetFiber n ν`. -/
theorem filter_apply_eq_zero_expMultisetFiber (n : ℕ) (ν : Multiset ℕ) :
    (expMultisetFiber (n + 1) ν).filter (fun d => d n = 0) = expMultisetFiber n ν := by
  ext d
  simp only [mem_filter, mem_expMultisetFiber]
  constructor
  · rintro ⟨⟨hs, he⟩, hn⟩
    refine ⟨fun i hi => ?_, he⟩
    have h1 := mem_range.mp (hs hi)
    have h2 : i ≠ n := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hi hn
    exact mem_range.mpr (by omega)
  · rintro ⟨hs, he⟩
    exact ⟨⟨hs.trans (range_subset_range.mpr n.le_succ), he⟩,
      Finsupp.notMem_support_iff.mp fun h => notMem_range_self (hs h)⟩

/-- For a nonzero part `a ∈ ν`, the vectors in `expMultisetFiber (n + 1) ν` with `d n = a` are
equinumerous with `expMultisetFiber n (ν.erase a)`. -/
theorem card_filter_apply_eq_expMultisetFiber {n a : ℕ} {ν : Multiset ℕ} (ha : a ≠ 0)
    (haν : a ∈ ν) :
    #((expMultisetFiber (n + 1) ν).filter (fun d => d n = a)) =
      #(expMultisetFiber n (ν.erase a)) := by
  classical
  refine card_nbij' (fun d => d.erase n) (fun g => g + Finsupp.single n a) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [coe_filter, mem_expMultisetFiber, Set.mem_ofPred_eq] at hd
    obtain ⟨⟨hs, he⟩, hn⟩ := hd
    simp only [mem_coe, mem_expMultisetFiber]
    refine ⟨?_, ?_⟩
    · rw [Finsupp.support_erase]
      intro i hi
      rw [mem_erase] at hi
      have h1 := hs hi.2
      rw [mem_range] at h1 ⊢
      omega
    · have key := expMultiset_add_single (g := d.erase n) (Finsupp.erase_same) ha
      rw [← hn, Finsupp.erase_add_single, hn, he] at key
      rw [key, Multiset.erase_cons_head]
  · intro g hg
    simp only [mem_coe, mem_expMultisetFiber] at hg
    obtain ⟨hs, he⟩ := hg
    have hgn : g n = 0 := Finsupp.notMem_support_iff.mp fun h => notMem_range_self (hs h)
    simp only [coe_filter, mem_expMultisetFiber, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine Finsupp.support_add.trans (union_subset ?_ ?_)
      · exact hs.trans (range_subset_range.mpr n.le_succ)
      · exact Finsupp.support_single_subset.trans (by simp)
    · rw [expMultiset_add_single hgn ha, he, Multiset.cons_erase haν]
    · simp [hgn]
  · intro d hd
    simp only [coe_filter, mem_expMultisetFiber, Set.mem_ofPred_eq] at hd
    simp only
    rw [← hd.2, Finsupp.erase_add_single]
  · intro g hg
    simp only [mem_coe, mem_expMultisetFiber] at hg
    have hgn : n ∉ g.support := fun h => notMem_range_self (hg.1 h)
    simp only
    rw [Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.erase_of_notMem_support hgn]

/-- If `0 ∉ ν`, then `#(expMultisetFiber (n + 1) ν)` equals `#(expMultisetFiber n ν)` plus the
sum over the distinct parts `a` of `ν` of `#(expMultisetFiber n (ν.erase a))`. -/
theorem card_expMultisetFiber_succ (n : ℕ) {ν : Multiset ℕ} (hν : 0 ∉ ν) :
    #(expMultisetFiber (n + 1) ν) =
      #(expMultisetFiber n ν) + ∑ a ∈ ν.toFinset, #(expMultisetFiber n (ν.erase a)) := by
  classical
  rw [← card_filter_add_card_filter_not (fun d : ℕ →₀ ℕ => d n = 0),
    filter_apply_eq_zero_expMultisetFiber]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun d : ℕ →₀ ℕ => d n) (t := ν.toFinset)]
  · refine sum_congr rfl fun a ha => ?_
    rw [Multiset.mem_toFinset] at ha
    have ha0 : a ≠ 0 := fun h => hν (h ▸ ha)
    rw [← card_filter_apply_eq_expMultisetFiber ha0 ha, filter_filter]
    congr 1
    exact filter_congr fun d _ => ⟨And.right, fun h => ⟨h ▸ ha0, h⟩⟩
  · intro d hd
    simp only [coe_filter, mem_expMultisetFiber, Set.mem_ofPred_eq] at hd
    obtain ⟨⟨-, he⟩, hn⟩ := hd
    have key := expMultiset_add_single (g := d.erase n) (Finsupp.erase_same) hn
    rw [Finsupp.erase_add_single, he] at key
    rw [mem_coe, Multiset.mem_toFinset, key]
    exact Multiset.mem_cons_self _ _

/-- `expMultisetFiber 0 ν` is `{0}` if `ν = 0` and empty otherwise. -/
theorem expMultisetFiber_zero (ν : Multiset ℕ) :
    expMultisetFiber 0 ν = if ν = 0 then {0} else ∅ := by
  ext d
  rw [mem_expMultisetFiber, range_zero, subset_empty, Finsupp.support_eq_empty]
  split_ifs with h
  · subst h
    simp only [mem_singleton]
    refine ⟨And.left, ?_⟩
    rintro rfl
    exact ⟨rfl, by simp [expMultiset]⟩
  · simp only [notMem_empty, iff_false, not_and]
    rintro rfl
    simpa [expMultiset, eq_comm] using h

/-- Removing one copy of `a ∈ ν` divides `∏ᵢ (mult_ν i)!` by `mult_ν a`. -/
theorem prod_factorial_count_erase_mul_count {ν : Multiset ℕ} {a : ℕ} (ha : a ∈ ν) :
    (∏ b ∈ (ν.erase a).toFinset, ((ν.erase a).count b).factorial) * ν.count a =
      ∏ b ∈ ν.toFinset, (ν.count b).factorial := by
  classical
  have ha' : a ∈ ν.toFinset := Multiset.mem_toFinset.mpr ha
  rw [prod_subset (Multiset.toFinset_subset.mpr (Multiset.erase_subset a ν)) fun b _ hb => by
    rw [Multiset.count_eq_zero_of_notMem (by simpa using hb), Nat.factorial_zero]]
  rw [← mul_prod_erase _ _ ha', ← mul_prod_erase _ _ ha', Multiset.count_erase_self,
    prod_congr rfl fun b hb => by rw [Multiset.count_erase_of_ne (ne_of_mem_erase hb)]]
  have hc : ν.count a ≠ 0 := (Multiset.count_pos.mpr ha).ne'
  rw [mul_comm, ← mul_assoc, Nat.mul_factorial_pred hc]

/-- The number of exponent vectors supported in `{0, …, n - 1}` with nonzero entries `ν`:
`#(expMultisetFiber n ν) · ∏ᵢ (mult_ν i)! = (n choose #ν) · #ν!`. -/
theorem card_expMultisetFiber_mul_prod_factorial (n : ℕ) {ν : Multiset ℕ} (hν : 0 ∉ ν) :
    #(expMultisetFiber n ν) * ∏ b ∈ ν.toFinset, (ν.count b).factorial =
      n.choose (Multiset.card ν) * (Multiset.card ν).factorial := by
  induction n generalizing ν with
  | zero =>
    rw [expMultisetFiber_zero]
    split_ifs with h
    · subst h
      simp
    · have : Multiset.card ν ≠ 0 := by simpa using h
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero this)]
  | succ n ih =>
    rw [card_expMultisetFiber_succ n hν, add_mul, sum_mul, ih hν]
    have hterm : ∀ a ∈ ν.toFinset, #(expMultisetFiber n (ν.erase a)) *
        ∏ b ∈ ν.toFinset, (ν.count b).factorial =
          n.choose (Multiset.card ν - 1) * (Multiset.card ν - 1).factorial * ν.count a := by
      intro a ha
      rw [Multiset.mem_toFinset] at ha
      rw [← prod_factorial_count_erase_mul_count ha, ← mul_assoc,
        ih fun h => hν (Multiset.mem_of_mem_erase h), Multiset.card_erase_of_mem ha]
      rfl
    rw [sum_congr rfl hterm, ← mul_sum, Multiset.toFinset_sum_count_eq]
    rcases hc : Multiset.card ν with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.factorial_succ]
      ring

/-- The number of exponent vectors supported in `{0, …, n - 1}` with nonzero entries `ν` is
`(n choose #ν) · (#ν; mult_ν)`. -/
theorem card_expMultisetFiber (n : ℕ) {ν : Multiset ℕ} (hν : 0 ∉ ν) :
    #(expMultisetFiber n ν) =
      n.choose (Multiset.card ν) * Nat.multinomial ν.toFinset ν.count := by
  have hpos : 0 < ∏ b ∈ ν.toFinset, (ν.count b).factorial :=
    prod_pos fun _ _ => Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [card_expMultisetFiber_mul_prod_factorial n hν, mul_assoc, mul_comm (Nat.multinomial _ _),
    Nat.multinomial_spec, Multiset.toFinset_sum_count_eq]

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^d` in `m_λ` is `1` if the nonzero entries of `d` are the parts of `λ`,
and `0` otherwise. -/
theorem coeff_monomialSymm_apply {k : ℕ} (lam : k.Partition) (d : ℕ →₀ ℕ)
    [Decidable (expMultiset d = lam.parts)] :
    coeff d (monomialSymm R lam) = if expMultiset d = lam.parts then 1 else 0 := by
  rw [coeff_apply]
  unfold monomialSymm
  congr

/-- `m_λ(1ⁿ)` is the number of monomials in `x_1, …, x_n` whose nonzero exponents are the parts
of `λ`. -/
theorem evalOnes_monomialSymm_eq_card (n : ℕ) {k : ℕ} (lam : k.Partition) :
    evalOnes R n (monomialSymm R lam) = #(expMultisetFiber n lam.parts) := by
  classical
  unfold evalOnes principalSpecializationFin
  rw [finsum_eq_sum_of_support_subset (s := expMultisetFiber n lam.parts)]
  · rw [Polynomial.eval_finsetSum, card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [mem_expMultisetFiber] at hd
    rw [if_pos fun i hi => mem_range.mp (hd.1 hi)]
    simp [coeff_monomialSymm_apply, hd.2]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [mem_coe, mem_expMultisetFiber]
    split_ifs at hd with h
    · refine ⟨fun i hi => mem_range.mpr (h i hi), ?_⟩
      by_contra he
      apply hd
      simp [coeff_monomialSymm_apply, he]
    · exact absurd rfl hd

end EnumerativeCombinatorics
