/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.Basic

/-!
# Partitions with restricted multiplicities, conjugation and self-conjugate partitions

Section 1.8 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 68-73): generating functions for
partitions with restricted multiplicities (Proposition 1.8.1, Corollary 1.8.2), the identity
`∑ (i-1) λ_i = ∑ (λ'_i choose 2)` (Proposition 1.8.3), self-conjugate partitions
(Proposition 1.8.4), and partitions with a given number of parts or of distinct parts.
Proposition 1.8.5, Euler's theorem that the number of partitions of `n` into distinct parts
equals the number of partitions of `n` into odd parts, is
`EnumerativeCombinatorics.card_distinct_parts_eq_card_odd_parts`: Mathlib's
`Nat.Partition.card_odds_eq_card_distincts`, restated with the two sets of partitions written out
as filters. The two-variable identities of Proposition 1.8.6 are in
`EnumerativeCombinatorics.Partition.DurfeeSquare` and
`EnumerativeCombinatorics.Partition.QExponential`.

Infinite sums and products of power series converge coefficientwise
(`PowerSeries.WithPiTopology`, `MvPowerSeries.WithPiTopology`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section OneVariable

open PowerSeries PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

open scoped Classical in
/-- A family of pairwise distinct monomials with coefficient `1` sums to the series whose
coefficients are the indicator of the set of their exponents. -/
theorem hasSum_monomial_one_of_injective {σ α : Type*} {g : α → σ →₀ ℕ}
    (hg : Function.Injective g) {Q : MvPowerSeries σ ℤ}
    (hQ : ∀ e, MvPowerSeries.coeff e Q = if e ∈ Set.range g then 1 else 0) :
    HasSum (fun a => MvPowerSeries.monomial (g a) (1 : ℤ)) Q := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  simp only [MvPowerSeries.coeff_monomial, hQ]
  split_ifs with hd
  · obtain ⟨a0, rfl⟩ := hd
    have : (fun a => if g a0 = g a then (1 : ℤ) else 0) = fun a => if a = a0 then 1 else 0 := by
      funext a; simp [hg.eq_iff, eq_comm]
    rw [this]
    exact hasSum_ite_eq a0 1
  · have : (fun a => if d = g a then (1 : ℤ) else 0) = fun _ => 0 := by
      funext a; rw [if_neg]; rintro rfl; exact hd ⟨a, rfl⟩
    rw [this]
    exact hasSum_zero

open scoped Classical in
/-- A family of pairwise distinct monomials with coefficient `1` is summable, to the indicator
series of the set of their exponents. -/
theorem exists_hasSum_monomial_one_of_injective {σ α : Type*} {g : α → σ →₀ ℕ}
    (hg : Function.Injective g) : ∃ Q : MvPowerSeries σ ℤ,
    HasSum (fun a => MvPowerSeries.monomial (g a) (1 : ℤ)) Q ∧
      ∀ e, MvPowerSeries.coeff e Q = if e ∈ Set.range g then 1 else 0 :=
  ⟨fun e => if e ∈ Set.range g then 1 else 0, hasSum_monomial_one_of_injective hg fun _ => rfl,
    fun _ => rfl⟩

/-- The powers `X k ^ j`, `j ∈ T`, of one variable form a summable family. -/
theorem summable_X_pow_subtype (T : Set ℕ) (k : ℕ) :
    Summable fun j : T => (MvPowerSeries.X k : MvPowerSeries ℕ ℤ) ^ (j : ℕ) := by
  have hinj : Function.Injective fun j : T => Finsupp.single k (j : ℕ) :=
    fun a b h => Subtype.ext (Finsupp.single_injective _ h)
  obtain ⟨Q, h, -⟩ := exists_hasSum_monomial_one_of_injective hinj
  simp only [← MvPowerSeries.X_pow_eq] at h
  exact h.summable

open scoped Classical in
/-- An indicator of `n` on a subtype `T` of `ℕ`, guarded by `p`, sums to `1` exactly when
`n ∈ T` and `p` hold. -/
theorem hasSum_ite_val_eq_and (T : Set ℕ) (n : ℕ) (p : Prop) :
    HasSum (fun j : T => if (j : ℕ) = n ∧ p then (1 : ℤ) else 0)
      (if n ∈ T ∧ p then 1 else 0) := by
  by_cases hn : n ∈ T
  · convert hasSum_ite_eq (⟨n, hn⟩ : T) (if p then (1 : ℤ) else 0) using 1
    · funext j
      simp [Subtype.ext_iff, ite_and]
    · simp [hn]
  · have : (fun j : T => if (j : ℕ) = n ∧ p then (1 : ℤ) else 0) = fun _ => 0 :=
      funext fun j => if_neg fun (h : (j : ℕ) = n ∧ p) => hn (h.1 ▸ j.2)
    rw [this, if_neg fun h => hn h.1]
    exact hasSum_zero

/-- Removing `j ≤ e (a + 1)` copies of `a + 1` from `e` gives an exponent supported on `s + 1`
with `S`-constrained entries iff `j = e (a + 1)` and `e` is supported on `insert a s + 1` with
`S`-constrained entries on `s + 1`. -/
theorem sub_single_mem_iff (S : ℕ → Set ℕ) {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) (e : ℕ →₀ ℕ)
    {j : ℕ} (hj : j ≤ e (a + 1)) :
    ((e - Finsupp.single (a + 1) j) 0 = 0 ∧
        (∀ k ∉ s, (e - Finsupp.single (a + 1) j) (k + 1) = 0) ∧
        ∀ i ∈ s, (e - Finsupp.single (a + 1) j) (i + 1) ∈ S (i + 1)) ↔
      j = e (a + 1) ∧ e 0 = 0 ∧ (∀ k ∉ insert a s, e (k + 1) = 0) ∧
        ∀ i ∈ s, e (i + 1) ∈ S (i + 1) := by
  have hne : ∀ k, k ≠ a → (e - Finsupp.single (a + 1) j) (k + 1) = e (k + 1) := by
    intro k hk
    simp [Ne.symm hk]
  have h0 : (e - Finsupp.single (a + 1) j) 0 = e 0 := by simp
  have ha' : (e - Finsupp.single (a + 1) j) (a + 1) = e (a + 1) - j := by simp
  have hs : ∀ i ∈ s, i ≠ a := fun i hi h => ha (h ▸ hi)
  rw [h0]
  constructor
  · rintro ⟨he0, hk, hi⟩
    have hja : j = e (a + 1) := by
      have := hk a ha
      rw [ha'] at this
      omega
    refine ⟨hja, he0, fun k hk' => ?_, fun i hi' => ?_⟩
    · rw [Finset.mem_insert, not_or] at hk'
      rw [← hne k hk'.1]
      exact hk k hk'.2
    · rw [← hne i (hs i hi')]
      exact hi i hi'
  · rintro ⟨hja, he0, hk, hi⟩
    refine ⟨he0, fun k hk' => ?_, fun i hi' => ?_⟩
    · obtain rfl | hka := eq_or_ne k a
      · rw [ha']
        omega
      · rw [hne k hka]
        exact hk k (by simp [hka, hk'])
    · rw [hne i (hs i hi')]
      exact hi i hi'

open scoped Classical in
/-- The coefficient of `e` in the finite product `∏_{i ∈ s} ∑_{j ∈ S (i+1)} X (i+1) ^ j` is `1`
if `e` vanishes at `0` and outside `s + 1` and `e (i+1) ∈ S (i+1)` for `i ∈ s`, and `0`
otherwise. -/
theorem coeff_prod_tsum_X_pow (S : ℕ → Set ℕ) (s : Finset ℕ) (e : ℕ →₀ ℕ) :
    MvPowerSeries.coeff e (∏ i ∈ s,
        ∑' j : S (i + 1), (MvPowerSeries.X (i + 1) : MvPowerSeries ℕ ℤ) ^ (j : ℕ)) =
      if e 0 = 0 ∧ (∀ k, k ∉ s → e (k + 1) = 0) ∧ ∀ i ∈ s, e (i + 1) ∈ S (i + 1) then 1
      else 0 := by
  induction s using Finset.induction_on generalizing e with
  | empty =>
    rw [Finset.prod_empty, MvPowerSeries.coeff_one]
    congr 1
    apply propext
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, h1, -⟩
      ext k
      cases k with
      | zero => simpa using h0
      | succ k => simpa using h1 k (Finset.notMem_empty k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have key : ∀ j : ℕ, (if j ≤ e (a + 1) then (if (e - Finsupp.single (a + 1) j) 0 = 0 ∧
        (∀ k ∉ s, (e - Finsupp.single (a + 1) j) (k + 1) = 0) ∧
        ∀ i ∈ s, (e - Finsupp.single (a + 1) j) (i + 1) ∈ S (i + 1) then (1 : ℤ) else 0)
        else 0) =
        if j = e (a + 1) ∧ e 0 = 0 ∧ (∀ k ∉ insert a s, e (k + 1) = 0) ∧
          ∀ i ∈ s, e (i + 1) ∈ S (i + 1) then 1 else 0 := by
      intro j
      by_cases hj : j ≤ e (a + 1)
      · rw [if_pos hj]
        exact if_congr (sub_single_mem_iff S ha e hj) rfl rfl
      · rw [if_neg hj, if_neg]
        rintro ⟨rfl, -⟩
        exact hj le_rfl
    have h := MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp
      ((summable_X_pow_subtype (S (a + 1)) (a + 1)).hasSum.mul_right
        (∏ i ∈ s, ∑' j : S (i + 1), (MvPowerSeries.X (i + 1) : MvPowerSeries ℕ ℤ) ^ (j : ℕ))) e
    refine h.unique ?_
    have hc : ∀ j : S (a + 1), MvPowerSeries.coeff e ((MvPowerSeries.X (a + 1)) ^ (j : ℕ) *
        ∏ i ∈ s, ∑' j : S (i + 1), (MvPowerSeries.X (i + 1) : MvPowerSeries ℕ ℤ) ^ (j : ℕ)) =
        if (j : ℕ) = e (a + 1) ∧ e 0 = 0 ∧ (∀ k ∉ insert a s, e (k + 1) = 0) ∧
          ∀ i ∈ s, e (i + 1) ∈ S (i + 1) then 1 else 0 := by
      intro j
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul, ih, ← key j]
      exact if_congr Finsupp.single_le_iff rfl rfl
    simp only [hc]
    convert hasSum_ite_val_eq_and (S (a + 1)) (e (a + 1))
      (e 0 = 0 ∧ (∀ k ∉ insert a s, e (k + 1) = 0) ∧ ∀ i ∈ s, e (i + 1) ∈ S (i + 1)) using 2
    · rfl
    · congr
    · rw [Finset.forall_mem_insert]
      tauto

/-- A partition, of any size, is determined by its multiplicity function. -/
theorem injective_parts_toFinsupp :
    Function.Injective fun l : Σ n, Nat.Partition n => l.2.parts.toFinsupp := by
  rintro ⟨n, l⟩ ⟨m, l'⟩ h
  have hp : l.parts = l'.parts := Multiset.toFinsupp.injective h
  obtain rfl : n = m := by rw [← l.parts_sum, ← l'.parts_sum, hp]
  obtain rfl : l = l' := Nat.Partition.ext hp
  rfl

/-- A finitely supported `e : ℕ →₀ ℕ` is the multiplicity function of a partition whose
multiplicities satisfy `m_i ∈ S i` iff `e 0 = 0` and `e (i + 1) ∈ S (i + 1)` for all `i`. -/
theorem mem_range_parts_toFinsupp_iff (S : ℕ → Set ℕ) (e : ℕ →₀ ℕ) :
    e ∈ Set.range (fun l : {l : Σ n, Nat.Partition n // ∀ i, 0 < i → l.2.parts.count i ∈ S i} =>
      l.1.2.parts.toFinsupp) ↔ e 0 = 0 ∧ ∀ i, e (i + 1) ∈ S (i + 1) := by
  constructor
  · rintro ⟨⟨⟨n, l⟩, hl⟩, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · simp only [Multiset.toFinsupp_apply, Multiset.count_eq_zero]
      exact fun h => (l.parts_pos h).ne' rfl
    · simp only [Multiset.toFinsupp_apply]
      exact hl (i + 1) i.succ_pos
  · rintro ⟨h0, hS⟩
    refine ⟨⟨⟨_, ⟨Finsupp.toMultiset e, fun {i} hi => ?_, rfl⟩⟩, fun i hi => ?_⟩, ?_⟩
    · rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hi
      exact Nat.pos_of_ne_zero (fun h => hi (h ▸ h0))
    · rw [Finsupp.count_toMultiset]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      exact hS k
    · exact Finsupp.toMultiset_toFinsupp e

/-- **Proposition 1.8.1.** For sets `S_i ⊆ ℕ` (`i ≥ 1`), the generating function
`∑_λ q_1 ^ m_1(λ) q_2 ^ m_2(λ) ⋯` over all partitions `λ` (of all `n`) whose multiplicities satisfy
`m_i(λ) ∈ S_i` equals `∏_{i ≥ 1} ∑_{j ∈ S_i} q_i ^ j`. The variable `q_i` is `X i`; the monomial of
`λ` is `l.parts.toFinsupp`, the map `i ↦ m_i(λ)`. Each inner series and the product converge,
and the sum over partitions converges to the product. -/
@[enumerative_combinatorics "prop_1_8_1"]
theorem tsum_monomial_count_mem_eq_tprod (S : ℕ → Set ℕ) :
    (∀ i : ℕ, Summable fun j : S (i + 1) =>
        (MvPowerSeries.X (i + 1) : MvPowerSeries ℕ ℤ) ^ (j : ℕ)) ∧
      Multipliable (fun i : ℕ =>
        ∑' j : S (i + 1), (MvPowerSeries.X (i + 1) : MvPowerSeries ℕ ℤ) ^ (j : ℕ)) ∧
      HasSum (fun l : {l : Σ n, Nat.Partition n // ∀ i, 0 < i → l.2.parts.count i ∈ S i} =>
          MvPowerSeries.monomial l.1.2.parts.toFinsupp (1 : ℤ))
        (∏' i : ℕ, ∑' j : S (i + 1), (MvPowerSeries.X (i + 1) : MvPowerSeries ℕ ℤ) ^ (j : ℕ)) := by
  classical
  let g : {l : Σ n, Nat.Partition n // ∀ i, 0 < i → l.2.parts.count i ∈ S i} → ℕ →₀ ℕ :=
    fun l => l.1.2.parts.toFinsupp
  have hinj : Function.Injective g := injective_parts_toFinsupp.comp Subtype.val_injective
  have hrange : ∀ e, e ∈ Set.range g ↔ e 0 = 0 ∧ ∀ i, e (i + 1) ∈ S (i + 1) :=
    mem_range_parts_toFinsupp_iff S
  obtain ⟨Q, hQsum, hQ⟩ := exists_hasSum_monomial_one_of_injective hinj
  have hprod : HasProd (fun i : ℕ =>
      ∑' j : S (i + 1), (MvPowerSeries.X (i + 1) : MvPowerSeries ℕ ℤ) ^ (j : ℕ)) Q := by
    unfold HasProd
    rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro e
    rw [hQ, nhds_discrete, Filter.tendsto_pure]
    simp only [coeff_prod_tsum_X_pow]
    change ∀ᶠ s in Filter.atTop, _
    by_cases hR : e ∈ Set.range g
    · rw [if_pos hR]
      rw [hrange] at hR
      filter_upwards [Filter.eventually_ge_atTop (Finset.range (e.support.sup id))] with s hs
      rw [if_pos]
      refine ⟨hR.1, fun k hk => ?_, fun i _ => hR.2 i⟩
      rw [← Finsupp.notMem_support_iff]
      intro hk'
      have := Finset.le_sup (f := id) hk'
      exact hk (hs (Finset.mem_range.2 (by simp only [id] at this; omega)))
    · rw [if_neg hR]
      rw [hrange, not_and_or, not_forall] at hR
      rcases hR with h0 | ⟨i, hi⟩
      · exact Filter.Eventually.of_forall fun s => if_neg fun h => h0 h.1
      · filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
        exact if_neg fun h => hi (h.2.2 i (hs (Finset.mem_singleton_self i)))
  refine ⟨fun i => summable_X_pow_subtype _ _, hprod.multipliable, ?_⟩
  rwa [hprod.tprod_eq]

open Classical in
/-- For `i ≠ 0`, the series `∑_{j ∈ T} X ^ (i j)` sums to the power series whose `k`-th coefficient
is `1` if `i ∣ k` and `k / i ∈ T`, and `0` otherwise. -/
theorem hasSum_X_pow_mul_subtype {i : ℕ} (hi : i ≠ 0) (T : Set ℕ) :
    HasSum (fun j : T => (X : ℤ⟦X⟧) ^ (i * (j : ℕ)))
      (PowerSeries.mk fun k => if i ∣ k ∧ k / i ∈ T then 1 else 0) := by
  rw [HasSum, tendsto_iff_coeff_tendsto]
  intro d
  simp_rw [map_sum, coeff_X_pow, coeff_mk]
  change HasSum (fun j : T => if d = i * (j : ℕ) then (1 : ℤ) else 0) _
  by_cases h : i ∣ d ∧ d / i ∈ T
  · rw [if_pos h]
    have := hasSum_single (f := fun j : T => if d = i * (j : ℕ) then (1 : ℤ) else 0)
      ⟨d / i, h.2⟩ ?_
    · simpa [Nat.mul_div_cancel' h.1] using this
    · rintro ⟨b, hb⟩ hne
      rw [if_neg]
      rintro rfl
      apply hne
      ext
      simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hi)]
  · rw [if_neg h]
    convert hasSum_zero with j
    rw [if_neg]
    rintro rfl
    exact h ⟨dvd_mul_right _ _, by
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hi)]; exact j.2⟩

open Classical in
/-- For a finite set `t` of positive integers containing `1, …, d`, the `d`-th coefficient of
`∏_{i ∈ t} ∑_{j ∈ S_i} X ^ (i j)` counts the partitions of `d` with `m_i ∈ S_i` for all `i ∈ t`. -/
theorem coeff_prod_mk_eq_card {S : ℕ → Set ℕ} {t : Finset ℕ} (ht0 : 0 ∉ t) {d : ℕ}
    (hdt : Icc 1 d ⊆ t) :
    coeff d (∏ i ∈ t, PowerSeries.mk fun k => if i ∣ k ∧ k / i ∈ S i then (1 : ℤ) else 0) =
      Nat.card {p : d.Partition // ∀ i ∈ t, p.parts.count i ∈ S i} := by
  rw [coeff_prod, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [coeff_mk, Finset.prod_boole, Finset.sum_boole]
  norm_cast
  symm
  have hne : ∀ i ∈ t, i ≠ 0 := fun i hi h => ht0 (h ▸ hi)
  refine Finset.card_bij (fun p _ => p.toFinsuppAntidiag) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_filter.mpr
      ⟨finsuppAntidiag_mono hdt _ p.toFinsuppAntidiag_mem_finsuppAntidiag, fun i hi => ?_⟩
    change i ∣ p.parts.count i * i ∧ p.parts.count i * i / i ∈ S i
    rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (hne i hi))]
    exact ⟨dvd_mul_left _ _, hp i hi⟩
  · intro p _ q _ h
    exact Nat.Partition.toFinsuppAntidiag_injective d h
  · intro g hg
    rw [Finset.mem_filter, mem_finsuppAntidiag] at hg
    obtain ⟨⟨hsum, hsupp⟩, hg⟩ := hg
    have hcount : ∀ x, (∑ i ∈ t, Multiset.replicate (g i / i) i).count x * x = g x := by
      intro x
      rw [Multiset.count_sum']
      simp_rw [Multiset.count_replicate]
      rw [Finset.sum_ite_eq']
      split_ifs with hx
      · exact Nat.div_mul_cancel (hg x hx).1
      · rw [zero_mul, eq_comm, ← Finsupp.notMem_support_iff]
        exact fun h => hx (hsupp h)
    refine ⟨⟨∑ i ∈ t, Multiset.replicate (g i / i) i, ?_, ?_⟩, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, hi, ha⟩ := Multiset.mem_sum.mp ha
      rw [(Multiset.mem_replicate.mp ha).2]
      exact Nat.pos_of_ne_zero (hne i hi)
    · rw [Multiset.sum_sum]
      simp_rw [Multiset.sum_replicate, smul_eq_mul]
      rw [← hsum]
      exact Finset.sum_congr rfl fun i hi => Nat.div_mul_cancel (hg i hi).1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      rw [Nat.eq_div_of_mul_eq_left (hne i hi) (hcount i)]
      exact (hg i hi).2
    · ext x
      exact hcount x

/-- **Corollary 1.8.2.** With `p(S, n)` the number of partitions of `n` whose multiplicities
satisfy `m_i(λ) ∈ S_i` for all `i ≥ 1`: `∑_n p(S, n) q ^ n = ∏_{i ≥ 1} ∑_{j ∈ S_i} q ^ (i j)`, each
inner series and the product converging. -/
@[enumerative_combinatorics "cor_1_8_2"]
theorem powerSeries_card_count_mem_eq_tprod (S : ℕ → Set ℕ) :
    (∀ i : ℕ, Summable fun j : S (i + 1) => (X : ℤ⟦X⟧) ^ ((i + 1) * (j : ℕ))) ∧
      HasProd (fun i : ℕ => ∑' j : S (i + 1), (X : ℤ⟦X⟧) ^ ((i + 1) * (j : ℕ)))
        (PowerSeries.mk fun n =>
          (Nat.card {l : Nat.Partition n // ∀ i, 0 < i → l.parts.count i ∈ S i} : ℤ)) := by
  classical
  have hE (i : ℕ) := hasSum_X_pow_mul_subtype i.succ_ne_zero (S (i + 1))
  refine ⟨fun i => (hE i).summable, ?_⟩
  simp_rw [(hE _).tsum_eq]
  rw [HasProd, tendsto_iff_coeff_tendsto]
  intro d
  rw [coeff_mk]
  have hcount0 (p : d.Partition) (i : ℕ) (hi : d < i) : p.parts.count i = 0 :=
    Multiset.count_eq_zero.mpr fun h => (p.le_of_mem_parts h).not_gt hi
  have key (s : Finset ℕ) (hs : range d ⊆ s) :
      coeff d (∏ i ∈ s, PowerSeries.mk fun k =>
          if (i + 1) ∣ k ∧ k / (i + 1) ∈ S (i + 1) then (1 : ℤ) else 0) =
        Nat.card {p : d.Partition // ∀ i ∈ s, p.parts.count (i + 1) ∈ S (i + 1)} := by
    have := coeff_prod_mk_eq_card (S := S) (t := s.map (addRightEmbedding 1)) (d := d) (by simp) ?_
    · simpa only [Finset.prod_map, addRightEmbedding_apply, Finset.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using this
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      simp only [Finset.mem_map, addRightEmbedding_apply]
      exact ⟨i - 1, hs (Finset.mem_range.mpr (by omega)), by omega⟩
  by_cases h : ∀ i, d ≤ i → 0 ∈ S (i + 1)
  · refine tendsto_atTop_of_eventually_const (i₀ := range d) fun s hs => ?_
    rw [key s hs]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
    refine ⟨fun hp i hi => ?_, fun hp i _ => hp (i + 1) i.succ_pos⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [zero_add] at *
    by_cases hkd : k < d
    · exact hp k (hs (Finset.mem_range.mpr hkd))
    · rw [hcount0 p _ (by omega)]
      exact h k (by omega)
  · push Not at h
    obtain ⟨i₀, hi₀, h0⟩ := h
    have hempty (P : d.Partition → Prop) (hP : ∀ p, P p → 0 ∈ S (i₀ + 1)) :
        Nat.card {p : d.Partition // P p} = 0 := by
      have : IsEmpty {p : d.Partition // P p} := ⟨fun p => h0 (hP p.1 p.2)⟩
      exact Nat.card_of_isEmpty
    rw [hempty _ fun p hp => by
      have := hp (i₀ + 1) i₀.succ_pos
      rwa [hcount0 p (i₀ + 1) (by omega)] at this]
    refine tendsto_atTop_of_eventually_const (i₀ := range (i₀ + 1)) fun s hs => ?_
    rw [key s ((Finset.range_subset_range.mpr (by omega)).trans hs), hempty _ fun p hp => by
      have := hp i₀ (hs (Finset.self_mem_range_succ i₀))
      rwa [hcount0 p (i₀ + 1) (by omega)] at this]

/-- Every part `λ_{t+1}` of a partition of `n` is at most `n`. -/
theorem partitionPart_le {n : ℕ} (l : Nat.Partition n) (t : ℕ) : partitionPart l t ≤ n := by
  unfold partitionPart
  rw [List.getD_eq_getElem?_getD]
  cases h : (l.parts.sort (· ≥ ·))[t]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    exact Nat.Partition.le_of_mem_parts ((Multiset.mem_sort _).mp (List.mem_of_getElem? h))

/-- The Ferrers diagram of `λ` against that of `λ'`: `t < λ_{j+1} ↔ j < λ'_{t+1}`. -/
theorem lt_partitionPart_iff_lt_partitionPart_partitionConjugate {n : ℕ} (l : Nat.Partition n)
    (t j : ℕ) : t < partitionPart l j ↔ j < partitionPart (partitionConjugate l) t := by
  rw [← card_filter_parts_partitionConjugate, lt_card_filter_parts_iff]

/-- **Proposition 1.8.3.** `∑_{i ≥ 1} (i - 1) λ_i = ∑_{i ≥ 1} (λ'_i choose 2)`. Both sums are
finite: `λ_i = λ'_i = 0` for `i > n`. -/
@[enumerative_combinatorics "prop_1_8_3"]
theorem sum_mul_partitionPart_eq_sum_choose {n : ℕ} (l : Nat.Partition n) :
    ∑ i ∈ range n, i * partitionPart l i =
      ∑ i ∈ range n, (partitionPart (partitionConjugate l) i).choose 2 := by
  -- Both sides equal `∑_{c<n} ∑_{r<n, r<λ'_{c+1}} r`.
  have hL : ∀ i, partitionPart l i =
      ((range n).filter fun c => i < partitionPart (partitionConjugate l) c).card := by
    intro i
    rw [Finset.filter_congr fun c _ =>
        (lt_partitionPart_iff_lt_partitionPart_partitionConjugate l c i).symm,
      show (range n).filter (· < partitionPart l i) = range (partitionPart l i) by
        ext c; simp only [mem_filter, mem_range]; have := partitionPart_le l i; omega]
    simp
  have hR : ∀ c, (partitionPart (partitionConjugate l) c).choose 2 =
      ∑ r ∈ range n, if r < partitionPart (partitionConjugate l) c then r else 0 := by
    intro c
    rw [← Finset.sum_filter, show (range n).filter (· < partitionPart (partitionConjugate l) c) =
        range (partitionPart (partitionConjugate l) c) by
          ext r; simp only [mem_filter, mem_range]
          have := partitionPart_le (partitionConjugate l) c; omega,
      Finset.sum_range_id, Nat.choose_two_right]
  simp_rw [hR, hL, Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  exact Finset.sum_comm

/-- `λ' = λ` if and only if the Ferrers diagram of `λ` is symmetric:
`t < #{i : λ_i > j} ↔ j < #{i : λ_i > t}` for all `t, j`. -/
theorem partitionConjugate_eq_self_iff {n : ℕ} (l : Nat.Partition n) :
    partitionConjugate l = l ↔
      ∀ t j, t < (l.parts.filter (j < ·)).card ↔ j < (l.parts.filter (t < ·)).card := by
  constructor
  · intro h t j
    rw [lt_card_filter_parts_iff, ← card_filter_parts_partitionConjugate, h]
  · intro h
    apply Nat.Partition.ext
    refine multiset_eq_of_card_filter_lt (fun x hx => (partitionConjugate _).parts_pos hx)
      (fun x hx => l.parts_pos hx) fun t => ?_
    rw [card_filter_parts_partitionConjugate]
    refine eq_of_forall_lt_iff fun j => ?_
    rw [← lt_card_filter_parts_iff]
    exact h t j

/-- All elements of `s` are at most `a` iff none exceeds `a`. -/
theorem forall_mem_le_iff_card_filter_eq_zero (s : Multiset ℕ) (a : ℕ) :
    (∀ i ∈ s, i ≤ a) ↔ (s.filter (a < ·)).card = 0 := by
  simp [Multiset.filter_eq_nil]

/-- The number of parts of a partition exceeding `0` is its number of parts. -/
theorem card_filter_zero_lt_parts {n : ℕ} (l : Nat.Partition n) :
    (l.parts.filter (0 < ·)).card = l.parts.card :=
  congrArg Multiset.card (Multiset.filter_eq_self.mpr fun _ hx => l.parts_pos hx)

/-- A self-conjugate partition with all parts at most `a` has at most `a` parts. -/
theorem card_parts_le_of_partitionConjugate_eq_self {n : ℕ} {l : Nat.Partition n} {a : ℕ}
    (hl : partitionConjugate l = l) (ha : ∀ i ∈ l.parts, i ≤ a) : l.parts.card ≤ a := by
  rw [partitionConjugate_eq_self_iff] at hl
  rw [forall_mem_le_iff_card_filter_eq_zero] at ha
  have := hl a 0
  rw [card_filter_zero_lt_parts, ha] at this
  omega

/-- A self-conjugate partition with largest part `a + 1` has `a + 1` parts. -/
theorem card_parts_eq_of_partitionConjugate_eq_self {n : ℕ} {l : Nat.Partition n} {a : ℕ}
    (hl : partitionConjugate l = l) (ha : ∀ i ∈ l.parts, i ≤ a + 1) (hmem : a + 1 ∈ l.parts) :
    l.parts.card = a + 1 := by
  refine le_antisymm (card_parts_le_of_partitionConjugate_eq_self hl ha) ?_
  rw [partitionConjugate_eq_self_iff] at hl
  have h2 := hl a 0
  rw [card_filter_zero_lt_parts] at h2
  have h3 : 0 < (l.parts.filter (a < ·)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨a + 1, by simp [hmem]⟩
  omega

/-- Adding an outer hook with arm and leg `a` to a partition `μ` with at most `a` parts: the
partition `(a + 1, μ_1 + 1, …, μ_a + 1)` of `|μ| + 2a + 1`. -/
def partitionAddHook {m : ℕ} (a : ℕ) (μ : Nat.Partition m) (h : μ.parts.card ≤ a) :
    Nat.Partition (m + (2 * a + 1)) where
  parts := (a + 1) ::ₘ (μ.parts.map (· + 1) + Multiset.replicate (a - μ.parts.card) 1)
  parts_pos := by
    intro i hi
    simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_map,
      Multiset.mem_replicate] at hi
    rcases hi with hi | ⟨x, -, rfl⟩ | ⟨-, rfl⟩ <;> omega
  parts_sum := by
    simp [Multiset.sum_map_add, μ.parts_sum]
    omega

/-- The parts of `partitionAddHook a μ h`. -/
@[simp] theorem parts_partitionAddHook {m : ℕ} (a : ℕ) (μ : Nat.Partition m)
    (h : μ.parts.card ≤ a) : (partitionAddHook a μ h).parts =
      (a + 1) ::ₘ (μ.parts.map (· + 1) + Multiset.replicate (a - μ.parts.card) 1) := rfl

/-- Adding an outer hook with arm and leg `a` gives a partition with `a + 1` parts. -/
theorem card_parts_partitionAddHook {m : ℕ} (a : ℕ) (μ : Nat.Partition m)
    (h : μ.parts.card ≤ a) : (partitionAddHook a μ h).parts.card = a + 1 := by
  simp
  omega

/-- `#{i : (μ + hook)_i > j + 1} = [j < a] + #{i : μ_i > j}`. -/
theorem card_filter_parts_partitionAddHook_succ {m : ℕ} (a : ℕ) (μ : Nat.Partition m)
    (h : μ.parts.card ≤ a) (j : ℕ) :
    ((partitionAddHook a μ h).parts.filter (j + 1 < ·)).card =
      (if j < a then 1 else 0) + (μ.parts.filter (j < ·)).card := by
  have h1 : (Multiset.replicate (a - μ.parts.card) 1).filter (j + 1 < ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx => by rw [Multiset.mem_replicate] at hx; omega
  have h2 : ((μ.parts.map (· + 1)).filter (j + 1 < ·)).card = (μ.parts.filter (j < ·)).card := by
    rw [Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr fun x _ => by simp)
  simp only [parts_partitionAddHook, Multiset.filter_cons, Multiset.filter_add,
    Multiset.card_add, h1, h2]
  split_ifs <;> simp <;> omega

/-- A self-conjugate partition of `m + 2a + 1` with largest part `a + 1` is obtained by adding
the outer hook to a self-conjugate partition of `m` with parts at most `a`. -/
theorem exists_partitionAddHook_eq {a m : ℕ} {l : Nat.Partition (m + (2 * a + 1))}
    (hsc : partitionConjugate l = l) (hle : ∀ i ∈ l.parts, i ≤ a + 1) (hmem : a + 1 ∈ l.parts) :
    ∃ μ : Nat.Partition m, ∃ hμ : partitionConjugate μ = μ ∧ ∀ i ∈ μ.parts, i ≤ a,
      partitionAddHook a μ (card_parts_le_of_partitionConjugate_eq_self hμ.1 hμ.2) = l := by
  have hcard := card_parts_eq_of_partitionConjugate_eq_self hsc hle hmem
  rw [partitionConjugate_eq_self_iff] at hsc
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hmem
  have hr0 : ∀ x ∈ r, 0 < x := fun x hx => l.parts_pos (hr ▸ Multiset.mem_cons_of_mem hx)
  -- `#{parts of l > t + 1} = [t < a] + #{x ∈ r : x > t + 1}`
  have hF : ∀ t, (l.parts.filter (t + 1 < ·)).card =
      (if t < a then 1 else 0) + (r.filter (t + 1 < ·)).card := fun t => by
    rw [hr, Multiset.filter_cons]
    split_ifs <;> simp <;> omega
  have hla : (l.parts.filter (a + 1 < ·)).card = 0 :=
    (forall_mem_le_iff_card_filter_eq_zero _ _).mp hle
  have hl0 : ∀ j, a ≤ j → (l.parts.filter (j + 1 < ·)).card = 0 := fun j hj =>
    (forall_mem_le_iff_card_filter_eq_zero _ _).mp fun i hi => (hle i hi).trans (by omega)
  set s := (r.map (· - 1)).filter (0 < ·) with hs
  have hsF : ∀ t, (s.filter (t < ·)).card = (r.filter (t + 1 < ·)).card := fun t => by
    rw [hs, Multiset.filter_filter, Multiset.filter_map, Multiset.card_map]
    congr 1
    exact Multiset.filter_congr fun x _ => by simp; omega
  have hssum : s.sum = m := by
    have h1 := sum_filter_map_sub_one_add_card r hr0
    have h2 := l.parts_sum
    rw [hr, Multiset.sum_cons] at h2
    rw [hr, Multiset.card_cons] at hcard
    rw [hs]; omega
  let μ : Nat.Partition m := ⟨s, fun hx => (Multiset.mem_filter.mp hx).2, hssum⟩
  have hμF : ∀ t, (μ.parts.filter (t < ·)).card + (if t < a then 1 else 0) =
      (l.parts.filter (t + 1 < ·)).card := fun t => by
    rw [hF]
    change (s.filter (t < ·)).card + _ = _
    rw [hsF]; omega
  refine ⟨μ, ⟨?_, ?_⟩, ?_⟩
  · rw [partitionConjugate_eq_self_iff]
    intro t j
    have := hsc (t + 1) (j + 1)
    have := hl0 t
    have := hl0 j
    have := hμF t
    have := hμF j
    split_ifs at * <;> omega
  · rw [forall_mem_le_iff_card_filter_eq_zero]
    have := hμF a
    simp only [lt_irrefl, if_false, add_zero] at this
    omega
  · apply Nat.Partition.ext
    refine multiset_eq_of_card_filter_lt (fun x hx => (partitionAddHook a μ _).parts_pos hx)
      (fun x hx => l.parts_pos hx) fun t => ?_
    rcases t with _ | t
    · rw [card_filter_zero_lt_parts, card_filter_zero_lt_parts, card_parts_partitionAddHook, hcard]
    · rw [card_filter_parts_partitionAddHook_succ, ← hμF t]
      omega

/-- Self-conjugate partitions of `m + 2a + 1` with largest part `a + 1` correspond, by removing
the outer hook, to self-conjugate partitions of `m` with parts at most `a`. -/
theorem card_selfConjugate_hook (a m : ℕ) :
    ((univ : Finset (Nat.Partition (m + (2 * a + 1)))).filter fun l =>
        (partitionConjugate l = l ∧ ∀ i ∈ l.parts, i ≤ a + 1) ∧ a + 1 ∈ l.parts).card =
      ((univ : Finset (Nat.Partition m)).filter fun l =>
        partitionConjugate l = l ∧ ∀ i ∈ l.parts, i ≤ a).card := by
  symm
  refine Finset.card_bij (fun μ hμ => partitionAddHook a μ
    (card_parts_le_of_partitionConjugate_eq_self (mem_filter.mp hμ).2.1
      (mem_filter.mp hμ).2.2)) ?_ ?_ ?_
  · intro μ hμ
    simp only [mem_filter, mem_univ, true_and] at hμ ⊢
    obtain ⟨hsc, hle⟩ := hμ
    rw [partitionConjugate_eq_self_iff] at hsc ⊢
    have h0 : ∀ j, a ≤ j → (μ.parts.filter (j < ·)).card = 0 := fun j hj =>
      (forall_mem_le_iff_card_filter_eq_zero _ _).mp fun i hi => (hle i hi).trans hj
    refine ⟨⟨fun t j => ?_, ?_⟩, Multiset.mem_cons_self _ _⟩
    · rcases t with _ | t <;> rcases j with _ | j <;>
        simp only [card_filter_zero_lt_parts, card_parts_partitionAddHook,
          card_filter_parts_partitionAddHook_succ]
      · have := h0 j
        split_ifs <;> omega
      · have := h0 t
        split_ifs <;> omega
      · have := hsc t j
        have := h0 t
        have := h0 j
        split_ifs <;> omega
    · intro i hi
      simp only [parts_partitionAddHook, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_map,
        Multiset.mem_replicate] at hi
      rcases hi with hi | ⟨x, hx, rfl⟩ | ⟨-, rfl⟩
      · omega
      · have := hle x hx; omega
      · omega
  · intro μ₁ hμ₁ μ₂ hμ₂ h
    apply Nat.Partition.ext
    refine multiset_eq_of_card_filter_lt (fun x hx => μ₁.parts_pos hx)
      (fun x hx => μ₂.parts_pos hx) fun t => ?_
    have := congrArg (fun l : Nat.Partition _ => (l.parts.filter (t + 1 < ·)).card) h
    simp only [card_filter_parts_partitionAddHook_succ] at this
    omega
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    obtain ⟨μ, hμ, h⟩ := exists_partitionAddHook_eq hl.1.1 hl.1.2 hl.2
    exact ⟨μ, by simpa using hμ, h⟩

/-- A self-conjugate partition of `n` with largest part `a + 1` has `2a + 1 ≤ n`. -/
theorem le_of_partitionConjugate_eq_self {n : ℕ} {l : Nat.Partition n} {a : ℕ}
    (hl : partitionConjugate l = l) (ha : ∀ i ∈ l.parts, i ≤ a + 1) (hmem : a + 1 ∈ l.parts) :
    2 * a + 1 ≤ n := by
  have hcard := card_parts_eq_of_partitionConjugate_eq_self hl ha hmem
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hmem
  have hr0 : ∀ x ∈ r, 0 < x := fun x hx => l.parts_pos (hr ▸ Multiset.mem_cons_of_mem hx)
  have h1 := sum_filter_map_sub_one_add_card r hr0
  have h2 := l.parts_sum
  rw [hr, Multiset.sum_cons] at h2
  rw [hr, Multiset.card_cons] at hcard
  omega

/-- Partitions of `m + 2a + 1` into distinct odd parts less than `2a + 2` containing `2a + 1`
correspond, by removing that part, to partitions of `m` into distinct odd parts less than `2a`. -/
theorem card_distinct_odd_hook (a m : ℕ) :
    ((univ : Finset (Nat.Partition (m + (2 * a + 1)))).filter fun l =>
        ((l.parts.Nodup ∧ ∀ i ∈ l.parts, Odd i) ∧ ∀ i ∈ l.parts, i < 2 * (a + 1)) ∧
          2 * a + 1 ∈ l.parts).card =
      ((univ : Finset (Nat.Partition m)).filter fun l =>
        (l.parts.Nodup ∧ ∀ i ∈ l.parts, Odd i) ∧ ∀ i ∈ l.parts, i < 2 * a).card := by
  symm
  refine Finset.card_bij (fun μ _ => (⟨(2 * a + 1) ::ₘ μ.parts, fun hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · exact μ.parts_pos hx, by simp [μ.parts_sum]; omega⟩ : Nat.Partition (m + (2 * a + 1))))
    ?_ ?_ ?_
  · intro μ hμ
    simp only [mem_filter, mem_univ, true_and] at hμ ⊢
    obtain ⟨⟨hnd, hodd⟩, hlt⟩ := hμ
    refine ⟨⟨⟨Multiset.nodup_cons.mpr ⟨fun h => by have := hlt _ h; omega, hnd⟩, ?_⟩, ?_⟩,
      Multiset.mem_cons_self _ _⟩
    · intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · exact odd_two_mul_add_one a
      · exact hodd i hi
    · intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · omega
      · have := hlt i hi; omega
  · exact fun μ₁ _ μ₂ _ h =>
      Nat.Partition.ext <| (Multiset.cons_inj_right _).mp (congrArg Nat.Partition.parts h)
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    obtain ⟨⟨⟨hnd, hodd⟩, hlt⟩, hmem⟩ := hl
    obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hmem
    have hrsum : r.sum = m := by
      have := l.parts_sum
      rw [hr, Multiset.sum_cons] at this
      omega
    rw [hr, Multiset.nodup_cons] at hnd
    obtain ⟨hrnot, hrnd⟩ := hnd
    refine ⟨⟨r, fun hx => l.parts_pos (hr ▸ Multiset.mem_cons_of_mem hx), hrsum⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨⟨hrnd, fun i hi => hodd i (hr ▸ Multiset.mem_cons_of_mem hi)⟩, fun i hi => ?_⟩
      have h1 := hlt i (hr ▸ Multiset.mem_cons_of_mem hi)
      have h3 : i ≠ 2 * a + 1 := fun h => hrnot (h ▸ hi)
      obtain ⟨k, rfl⟩ := hodd i (hr ▸ Multiset.mem_cons_of_mem hi)
      omega
    · exact Nat.Partition.ext hr.symm

/-- A self-conjugate partition with parts at most `a + 1` and no part `a + 1` has parts at most
`a`. -/
theorem filter_selfConjugate_le_succ_and_notMem (a n : ℕ) :
    ((univ : Finset (Nat.Partition n)).filter fun l =>
        (partitionConjugate l = l ∧ ∀ i ∈ l.parts, i ≤ a + 1) ∧ a + 1 ∉ l.parts) =
      (univ : Finset (Nat.Partition n)).filter fun l =>
        partitionConjugate l = l ∧ ∀ i ∈ l.parts, i ≤ a := by
  refine Finset.filter_congr fun l _ => ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun i hi => Nat.le_of_lt_succ ((h2 i hi).lt_of_ne fun h => h3 (h ▸ hi))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun i hi => (h2 i hi).trans (Nat.le_succ a)⟩,
      fun h => by have := h2 _ h; omega⟩

/-- A partition into distinct odd parts less than `2a + 2` with no part `2a + 1` has parts less
than `2a`. -/
theorem filter_distinct_odd_lt_succ_and_notMem (a n : ℕ) :
    ((univ : Finset (Nat.Partition n)).filter fun l =>
        ((l.parts.Nodup ∧ ∀ i ∈ l.parts, Odd i) ∧ ∀ i ∈ l.parts, i < 2 * (a + 1)) ∧
          2 * a + 1 ∉ l.parts) =
      (univ : Finset (Nat.Partition n)).filter fun l =>
        (l.parts.Nodup ∧ ∀ i ∈ l.parts, Odd i) ∧ ∀ i ∈ l.parts, i < 2 * a := by
  refine Finset.filter_congr fun l _ => ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun i hi => ?_⟩
    have := h2 i hi
    have : i ≠ 2 * a + 1 := fun h => h3 (h ▸ hi)
    obtain ⟨k, rfl⟩ := h1.2 i hi
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun i hi => by have := h2 i hi; omega⟩,
      fun h => by have := h2 _ h; omega⟩

/-- Self-conjugate partitions of `n` with parts at most `a` are
equinumerous with partitions of `n` into distinct odd parts less than `2a`. -/
theorem card_selfConjugate_le_eq_card_distinct_odd_lt (a n : ℕ) :
    ((univ : Finset (Nat.Partition n)).filter fun l =>
        partitionConjugate l = l ∧ ∀ i ∈ l.parts, i ≤ a).card =
      ((univ : Finset (Nat.Partition n)).filter fun l =>
        (l.parts.Nodup ∧ ∀ i ∈ l.parts, Odd i) ∧ ∀ i ∈ l.parts, i < 2 * a).card := by
  induction a generalizing n with
  | zero =>
    congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩
      have h0 : l.parts = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
        have := h x hx
        have := l.parts_pos hx
        omega
      simp [h0]
    · rintro ⟨-, h⟩
      have h0 : l.parts = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
        have := h x hx; omega
      refine ⟨?_, by simp [h0]⟩
      rw [partitionConjugate_eq_self_iff]
      simp [h0]
  | succ a ih =>
    rw [← Finset.card_filter_add_card_filter_not (s := (univ : Finset (Nat.Partition n)).filter _)
        (fun l : Nat.Partition n => a + 1 ∈ l.parts),
      ← Finset.card_filter_add_card_filter_not (s := (univ : Finset (Nat.Partition n)).filter _)
        (fun l : Nat.Partition n => 2 * a + 1 ∈ l.parts),
      Finset.filter_filter, Finset.filter_filter, Finset.filter_filter, Finset.filter_filter]
    rw [filter_selfConjugate_le_succ_and_notMem, filter_distinct_odd_lt_succ_and_notMem, ih]
    congr 1
    by_cases hn : 2 * a + 1 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [card_selfConjugate_hook, card_distinct_odd_hook, ih]
    · rw [Finset.card_eq_zero.mpr, Finset.card_eq_zero.mpr]
      · exact Finset.filter_eq_empty_iff.mpr fun l _ h =>
          hn (Nat.Partition.le_of_mem_parts h.2)
      · exact Finset.filter_eq_empty_iff.mpr fun l _ h =>
          hn (le_of_partitionConjugate_eq_self h.1.1 h.1.2 h.2)

/-- The diagonal-hook bijection: self-conjugate partitions of `n` are equinumerous with partitions
of `n` into distinct odd parts. -/
@[enumerative_combinatorics "lem_1_8_p70_selfconj_distinct_odd"]
theorem card_selfConjugate_eq_card_distinct_odd (n : ℕ) :
    ((univ : Finset (Nat.Partition n)).filter fun l => partitionConjugate l = l).card =
      ((univ : Finset (Nat.Partition n)).filter fun l =>
        l.parts.Nodup ∧ ∀ i ∈ l.parts, Odd i).card := by
  have h := card_selfConjugate_le_eq_card_distinct_odd_lt n n
  rwa [Finset.filter_congr (p := fun l : Nat.Partition n =>
      partitionConjugate l = l ∧ ∀ i ∈ l.parts, i ≤ n)
      (fun l _ => and_iff_left fun i hi => Nat.Partition.le_of_mem_parts hi),
    Finset.filter_congr (p := fun l : Nat.Partition n =>
      (l.parts.Nodup ∧ ∀ i ∈ l.parts, Odd i) ∧ ∀ i ∈ l.parts, i < 2 * n)
      (fun l _ => and_iff_left fun i hi => by
        have := Nat.Partition.le_of_mem_parts hi
        have := l.parts_pos hi
        omega)] at h

/-- Partitions into distinct odd parts: `∑_n #{λ ⊢ n : distinct odd parts} q ^ n =
(1 + q)(1 + q ^ 3)(1 + q ^ 5) ⋯`. -/
theorem hasProd_one_add_X_pow_odd_card_distinct_odd :
    HasProd (fun i : ℕ => 1 + (X : ℤ⟦X⟧) ^ (2 * i + 1))
      (PowerSeries.mk fun n =>
        (((univ : Finset (Nat.Partition n)).filter fun l =>
          l.parts.Nodup ∧ ∀ i ∈ l.parts, Odd i).card : ℤ)) := by
  have h := Nat.Partition.hasProd_genFun (R := ℤ) (fun i c => if c ≤ 1 ∧ Odd i then 1 else 0)
  have hfac : ∀ i : ℕ, (1 + ∑' j : ℕ, (if j + 1 ≤ 1 ∧ Odd (i + 1) then (1 : ℤ) else 0) •
      (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) = if Odd (i + 1) then 1 + X ^ (i + 1) else 1 := by
    intro i
    rw [tsum_eq_single 0 (fun j hj => by simp [hj])]
    split_ifs <;> simp_all
  replace h : HasProd (fun i : ℕ => if Odd (i + 1) then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1)
      (Nat.Partition.genFun fun i c => if c ≤ 1 ∧ Odd i then (1 : ℤ) else 0) := by
    convert h using 1
    · rfl
    · funext i
      exact (hfac i).symm
  have hgen : Nat.Partition.genFun (fun i c => if c ≤ 1 ∧ Odd i then (1 : ℤ) else 0) =
      PowerSeries.mk fun n => (((univ : Finset (Nat.Partition n)).filter fun l =>
          l.parts.Nodup ∧ ∀ i ∈ l.parts, Odd i).card : ℤ) := by
    ext n
    simp only [Nat.Partition.genFun, coeff_mk, card_filter, Finsupp.prod]
    push_cast
    refine sum_congr rfl fun p _ => ?_
    rw [prod_boole]
    congr 1
    simp only [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.toFinsupp_apply,
      Multiset.nodup_iff_count_le_one]
    refine propext ⟨?_, ?_⟩
    · intro hp
      refine ⟨fun a => ?_, fun i hi => (hp i hi).2⟩
      by_cases ha : a ∈ p.parts
      · exact (hp a ha).1
      · simp [Multiset.count_eq_zero_of_notMem ha]
    · rintro ⟨h1, h2⟩ i hi
      exact ⟨h1 i, h2 i hi⟩
  rw [hgen] at h
  have hinj : Function.Injective (fun i : ℕ => 2 * i) := fun a b hab => by simpa using hab
  rw [← hinj.hasProd_iff] at h
  · convert h using 1
    ext1 i
    simp [Function.comp]
  · intro x hx
    have : ¬ Odd (x + 1) := by
      rintro ⟨k, hk⟩
      exact hx ⟨k, by simp; omega⟩
    simp [this]

/-- **Proposition 1.8.4.** With `c(n)` the number of self-conjugate partitions of `n`:
`∑_n c(n) q ^ n = (1 + q)(1 + q ^ 3)(1 + q ^ 5) ⋯`, the product converging. -/
@[enumerative_combinatorics "prop_1_8_4"]
theorem powerSeries_card_selfConjugate_eq_tprod :
    HasProd (fun i : ℕ => 1 + (X : ℤ⟦X⟧) ^ (2 * i + 1))
      (PowerSeries.mk fun n =>
        (((univ : Finset (Nat.Partition n)).filter fun l =>
          partitionConjugate l = l).card : ℤ)) := by
  simp_rw [card_selfConjugate_eq_card_distinct_odd]
  exact hasProd_one_add_X_pow_odd_card_distinct_odd

/-- Removing the first column: `p_k(m + k)` is the number of partitions of `m` into at most `k`
parts. -/
theorem numPartitionsParts_add_self_eq_card_length_le (m k : ℕ) :
    numPartitionsParts (m + k) k =
      ((univ : Finset (Nat.Partition m)).filter fun l => l.parts.card ≤ k).card := by
  rw [numPartitionsParts_eq_card_filter_le (m + k) k (m + k + 1) (Nat.le_succ _),
    card_filter_card_parts_eq m k (m + k)]
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
  exact fun _ i hi => (Nat.Partition.le_of_mem_parts hi).trans (Nat.le_add_right _ _)

/-- The partitions of `n` with exactly `k` parts:
`∑_n p_k(n) q ^ n = q ^ k / ((1 - q)(1 - q ^ 2) ⋯ (1 - q ^ k))`. -/
@[enumerative_combinatorics "lem_1_8_p72_gf_exact_length"]
theorem powerSeries_numPartitionsParts_eq (k : ℕ) :
    PowerSeries.mk (fun n => (numPartitionsParts n k : ℚ)) =
      (X : ℚ⟦X⟧) ^ k * (∏ i ∈ range k, (1 - (X : ℚ⟦X⟧) ^ (i + 1)))⁻¹ := by
  rw [← powerSeries_card_length_le_eq k]
  ext n
  rw [coeff_mk, coeff_X_pow_mul', coeff_mk]
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
    rw [Nat.add_sub_cancel, numPartitionsParts_add_self_eq_card_length_le]
  · rw [numPartitionsParts_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Removing the first column of a partition into `k + 1` distinct parts: partitions of
`N + (k + 1)` into `k + 1` distinct parts correspond to partitions of `N` into `k` or `k + 1`
distinct parts. -/
theorem card_distinct_parts_add_succ (N k : ℕ) :
    ((univ : Finset (Nat.Partition (N + (k + 1)))).filter fun l =>
        l.parts.card = k + 1 ∧ l.parts.Nodup).card =
      ((univ : Finset (Nat.Partition N)).filter fun l =>
          l.parts.card = k + 1 ∧ l.parts.Nodup).card +
        ((univ : Finset (Nat.Partition N)).filter fun l =>
          l.parts.card = k ∧ l.parts.Nodup).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun l _ h1 h2 => by omega),
    ← Finset.filter_or]
  simp_rw [← or_and_right]
  refine Finset.card_bij'
    (fun l hl => ⟨(l.parts.map (· - 1)).filter (0 < ·), fun hi => (Multiset.mem_filter.1 hi).2,
      by
        have := sum_filter_map_sub_one_add_card l.parts fun x hx => l.parts_pos hx
        simp only [mem_filter, mem_univ, true_and] at hl
        rw [l.parts_sum, hl.1] at this
        omega⟩)
    (fun l hl => ⟨l.parts.map (· + 1) + Multiset.replicate (k + 1 - l.parts.card) 1,
      fun hi => by
        rcases Multiset.mem_add.1 hi with h | h
        · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h; omega
        · rw [Multiset.eq_of_mem_replicate h]; omega,
      by
        simp only [mem_filter, mem_univ, true_and] at hl
        have h := l.parts_sum
        simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_map_add,
          Multiset.map_const', Multiset.map_id', smul_eq_mul, mul_one] at h ⊢
        omega⟩) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    have hs := filter_map_sub_one_map_add_one (k + 1) l.parts (fun x hx => l.parts_pos hx) hl.1
    have hnd := hl.2
    rw [← hs, Multiset.nodup_add] at hnd
    obtain ⟨h1, h2, -⟩ := hnd
    rw [← Multiset.coe_replicate, Multiset.coe_nodup, List.nodup_replicate] at h2
    have hle : ((l.parts.map (· - 1)).filter (0 < ·)).card ≤ k + 1 :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [hl.1])
    refine ⟨by omega, Multiset.Nodup.of_map _ h1⟩
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    refine ⟨by simp; omega, ?_⟩
    rw [Multiset.nodup_add]
    refine ⟨hl.2.map fun a b h => by simpa using h, ?_, ?_⟩
    · rw [← Multiset.coe_replicate, Multiset.coe_nodup, List.nodup_replicate]; omega
    rw [Multiset.disjoint_left]
    intro a ha hb
    obtain ⟨b, hb', rfl⟩ := Multiset.mem_map.1 ha
    have := l.parts_pos hb'
    have := Multiset.eq_of_mem_replicate hb
    omega
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    ext1
    exact filter_map_sub_one_map_add_one (k + 1) l.parts (fun x hx => l.parts_pos hx) hl.1
  · intro l hl
    ext1
    exact map_sub_one_filter_add_replicate _ l.parts (fun x hx => l.parts_pos hx)

/-- The number of partitions of `m` into at most `k + 1` parts is the number into at most `k`
parts plus `p_{k+1}(m)`. -/
theorem card_length_le_succ (m k : ℕ) :
    ((univ : Finset (Nat.Partition m)).filter fun l => l.parts.card ≤ k + 1).card =
      ((univ : Finset (Nat.Partition m)).filter fun l => l.parts.card ≤ k).card +
        numPartitionsParts m (k + 1) := by
  simpa [numPartitionsParts] using card_filter_card_parts_le_succ m k (fun _ => True)

/-- For every `m`, partitions of `m + (k+1 choose 2)` into `k` distinct parts are counted by
partitions of `m` into at most `k` parts, and there are no partitions of `N < (k+1 choose 2)` into
`k` distinct parts. -/
theorem card_distinct_parts_eq_card_length_le_and_eq_zero (k : ℕ) :
    (∀ m, ((univ : Finset (Nat.Partition (m + (k + 1).choose 2))).filter fun l =>
        l.parts.card = k ∧ l.parts.Nodup).card =
      ((univ : Finset (Nat.Partition m)).filter fun l => l.parts.card ≤ k).card) ∧
    (∀ N, N < (k + 1).choose 2 → ((univ : Finset (Nat.Partition N)).filter fun l =>
        l.parts.card = k ∧ l.parts.Nodup).card = 0) := by
  induction k with
  | zero =>
    refine ⟨fun m => ?_, fun N hN => by simp at hN⟩
    change ((univ : Finset (Nat.Partition m)).filter fun l =>
      l.parts.card = 0 ∧ l.parts.Nodup).card = _
    congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and, nonpos_iff_eq_zero, and_iff_left_iff_imp]
    intro h
    rw [Multiset.card_eq_zero.1 h]
    exact Multiset.nodup_zero
  | succ k ih =>
    have hc : (k + 1 + 1).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have hzero : ∀ N, N < (k + 1 + 1).choose 2 →
        ((univ : Finset (Nat.Partition N)).filter fun l =>
          l.parts.card = k + 1 ∧ l.parts.Nodup).card = 0 := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ihN =>
        intro hN
        rcases lt_or_ge N (k + 1) with h | h
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro l _ hl
          have := card_parts_le l
          omega
        · obtain ⟨N', rfl⟩ : ∃ N', N = N' + (k + 1) := ⟨N - (k + 1), by omega⟩
          rw [card_distinct_parts_add_succ, ihN N' (by omega) (by omega),
            ih.2 N' (by omega)]
    refine ⟨fun m => ?_, hzero⟩
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      rw [hc, ← add_assoc, card_distinct_parts_add_succ, ih.1 m, card_length_le_succ, add_comm]
      congr 1
      rcases lt_or_ge m (k + 1) with h | h
      · rw [hzero _ (by omega), numPartitionsParts_eq_zero_of_lt h]
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + (k + 1) := ⟨m - (k + 1), by omega⟩
        rw [numPartitionsParts_add_self_eq_card_length_le, ← ihm m' (by omega), hc,
          show m' + (k + 1) + (k + 1).choose 2 = m' + ((k + 1).choose 2 + (k + 1)) by ring]

/-- Subtracting `k, k-1, ..., 1` from the parts: partitions of `m + (k+1 choose 2)` into `k`
distinct parts are equinumerous with partitions of `m` into at most `k` parts. -/
@[enumerative_combinatorics "lem_1_8_p73_distinct_parts_shift"]
theorem card_distinct_parts_eq_card_length_le (k m : ℕ) :
    ((univ : Finset (Nat.Partition (m + (k + 1).choose 2))).filter fun l =>
        l.parts.card = k ∧ l.parts.Nodup).card =
      ((univ : Finset (Nat.Partition m)).filter fun l => l.parts.card ≤ k).card :=
  (card_distinct_parts_eq_card_length_le_and_eq_zero k).1 m

end OneVariable

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- **Proposition 1.8.5.** The number of partitions of `n` into distinct parts equals the number of
partitions of `n` into odd parts. -/
@[enumerative_combinatorics "prop_1_8_5"]
theorem card_distinct_parts_eq_card_odd_parts (n : ℕ) :
    ((univ : Finset (Nat.Partition n)).filter fun l => l.parts.Nodup).card =
      ((univ : Finset (Nat.Partition n)).filter fun l => ∀ i ∈ l.parts, Odd i).card := by
  have h := Nat.Partition.card_odds_eq_card_distincts n
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Nat.not_even_iff_odd,
    Nat.Partition.distincts] at h
  exact h.symm

end EnumerativeCombinatorics
