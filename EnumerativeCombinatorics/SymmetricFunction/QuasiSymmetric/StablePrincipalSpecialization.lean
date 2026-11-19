/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Basic
public import EnumerativeCombinatorics.YoungTableau.SkewTableau
public import EnumerativeCombinatorics.Permutation.CompatibleFunction

/-!
# The stable principal specialization of `L_α`

Lemma 7.19.10 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 363: for
`α ∈ Comp(n)`,
`L_α(1, q, q², …) = q^{e(α)} / ((1 - q)(1 - q²) ⋯ (1 - qⁿ))`, `e(α) = ∑_{i ∈ S_α} (n - i)`.

The coefficient of `q^k` in `L_α(1, q, q², …)` is the number of sequences
`i_1 ≤ ⋯ ≤ i_n` of nonnegative integers, strict at the positions of `S_α`, with sum `k`.
Subtracting from `i_j` the number `g(j)` of elements of `S_α` that are `≤ j` turns them into the
weakly increasing sequences with sum `k - e(α)`, since `∑_j g(j) = e(α)`; reversed, these are the
partitions of `k - e(α)` into at most `n` parts, whose generating function is
`1 / ((1 - q) ⋯ (1 - qⁿ))` (`powerSeries_antitoneTuplesSum_mul_prod`).

## Main results

* `EnumerativeCombinatorics.coeff_principalSpecialization_fundamentalQSym`: the
  coefficient of `q^k` in `L_α(1, q, q², …)` counts the sequences above.
* `EnumerativeCombinatorics.principalSpecialization_fundamentalQSym`:
  `L_α(1, q, q², …) = q^{e(α)} ∑_t p_{≤ n}(t) q^t`, from which Lemma 7.19.10 follows.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable (R : Type*) [CommRing R] {lam mu : YoungDiagram}

/-- The weight `∑_j j d_j` of the exponent `x^i = ∏_t x_{i(t)}` is `∑_t i(t)`. -/
theorem sum_funContent_mul {X : Type*} [Fintype X] (i : X → ℕ) :
    ((funContent i).sum fun j e => j * e) = ∑ t, i t := by
  rw [funContent, ← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
  refine sum_congr rfl fun t _ => ?_
  rw [Finsupp.sum_single_index (by simp), mul_one]

/-- The variable `x_k` occurs in `x^i` iff `k` is a value of `i`. -/
theorem mem_support_funContent_iff {X : Type*} [Fintype X] (i : X → ℕ) {k : ℕ} :
    k ∈ (funContent i).support ↔ ∃ t, i t = k := by
  classical
  simp [funContent, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

/-- The sequences `i : Fin n → ℕ` counted by `L_α`: weakly increasing, and strict at the
(`1`-based) positions of `S_α`. -/
def IsFundamentalSeq {n : ℕ} (α : Composition n) (i : Fin n → ℕ) : Prop :=
  Monotone i ∧ ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b

/-- The sequences counted by `L_α` with sum `k`, as a finset. -/
noncomputable def fundamentalSeqs {n : ℕ} (α : Composition n) (k : ℕ) : Finset (Fin n → ℕ) :=
  open Classical in
  (Fintype.piFinset fun _ => range (k + 1)).filter fun i => IsFundamentalSeq α i ∧ ∑ a, i a = k

/-- A sequence lies in `fundamentalSeqs α k` exactly when it is counted by `L_α` and has sum
`k`. -/
theorem mem_fundamentalSeqs {n : ℕ} {α : Composition n} {k : ℕ} {i : Fin n → ℕ} :
    i ∈ fundamentalSeqs α k ↔ IsFundamentalSeq α i ∧ ∑ a, i a = k := by
  classical
  simp only [fundamentalSeqs, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  rintro ⟨-, hk⟩ a
  have := single_le_sum (f := i) (fun _ _ => Nat.zero_le _) (mem_univ a)
  omega

/-- The sequences counted by `L_α` with sum `k` are the elements of `fundamentalSeqs α k`. -/
theorem natCard_fundamentalSeq {n : ℕ} (α : Composition n) (k : ℕ) :
    Nat.card {i : Fin n → ℕ // (Monotone i ∧
      ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b) ∧
        ∑ a, i a = k} = #(fundamentalSeqs α k) := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i => mem_fundamentalSeqs.symm)

/-- The coefficient of `q^k` in `L_α(1, q, q², …)` is the number of weakly increasing
`i : Fin n → ℕ`, strict at the positions of `S_α`, with `∑ i = k`. -/
theorem coeff_principalSpecialization_fundamentalQSym {n : ℕ} (α : Composition n) (k : ℕ) :
    PowerSeries.coeff k (principalSpecialization R (fundamentalQSym R α)) =
      (Nat.card {i : Fin n → ℕ // (Monotone i ∧
        ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b) ∧
          ∑ a, i a = k} : R) := by
  classical
  rw [natCard_fundamentalSeq, principalSpecialization, PowerSeries.coeff_mk,
    finsum_eq_sum_of_support_subset (s := (fundamentalSeqs α k).image funContent)]
  · rw [card_eq_sum_card_image funContent (fundamentalSeqs α k), Nat.cast_sum]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨i₀, hi₀, rfl⟩ := mem_image.1 hd
    rw [sum_funContent_mul, (mem_fundamentalSeqs.1 hi₀).2, if_pos rfl]
    change ((Nat.card _ : ℕ) : R) = _
    congr 1
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rw [mem_filter, mem_fundamentalSeqs]
    exact ⟨fun ⟨hi, hc⟩ => ⟨⟨hi, by
      rw [← sum_funContent_mul, hc, sum_funContent_mul, (mem_fundamentalSeqs.1 hi₀).2]⟩, hc⟩,
      fun ⟨⟨hi, _⟩, hc⟩ => ⟨hi, hc⟩⟩
  · intro d hd
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hd
    obtain ⟨hk, hd⟩ := hd
    have hne : Nat.card {i : Fin n → ℕ // (Monotone i ∧
        ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b) ∧
          funContent i = d} ≠ 0 := by
      intro h0
      apply hd
      change ((Nat.card _ : ℕ) : R) = 0
      rw [h0, Nat.cast_zero]
    obtain ⟨⟨i, hi, hc⟩⟩ := (Nat.card_ne_zero.1 hne).1
    refine mem_coe.2 (mem_image.2 ⟨i, mem_fundamentalSeqs.2 ⟨hi, ?_⟩, hc⟩)
    rw [← sum_funContent_mul, hc, hk]

/-- `g(a)`, the number of elements of `S` that are `≤ a` (`a` read `0`-based). -/
private def countLe {n : ℕ} (S : Finset ℕ) (a : Fin n) : ℕ :=
  ∑ s ∈ S, if s ≤ a.val then 1 else 0

private theorem countLe_succ {n : ℕ} (S : Finset ℕ) {a b : Fin n} (h : b.val = a.val + 1) :
    countLe S b = countLe S a + if b.val ∈ S then 1 else 0 := by
  rw [countLe, countLe, ← sum_ite_eq' S b.val (fun _ => 1), ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> omega

private theorem card_filter_le_val (n s : ℕ) :
    #(univ.filter fun a : Fin n => s ≤ a.val) = n - s := by
  rw [← card_map Fin.valEmbedding, ← Nat.card_Ico s n]
  congr 1
  ext m
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, a.isLt⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨m, h₂⟩, h₁, rfl⟩

private theorem sum_countLe {n : ℕ} (S : Finset ℕ) :
    ∑ a : Fin n, countLe S a = ∑ s ∈ S, (n - s) := by
  simp only [countLe]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_boole, card_filter_le_val, Nat.cast_id]

private theorem monotone_of_le_succ {n : ℕ} {f : Fin n → ℕ}
    (h : ∀ a b : Fin n, b.val = a.val + 1 → f a ≤ f b) : Monotone f := by
  cases n with
  | zero => exact fun a => a.elim0
  | succ m => exact Fin.monotone_iff_le_succ.2 fun a => h _ _ (by simp)

private theorem countLe_le_of_isFundamentalSeq {n : ℕ} {α : Composition n} {i : Fin n → ℕ}
    (hi : IsFundamentalSeq α i) (a : Fin n) : countLe (partialSumSet α) a ≤ i a := by
  have h0 : 0 ∉ partialSumSet α := by
    rw [partialSumSet_eq_sdiff]
    simp
  obtain ⟨j, hj⟩ := a
  induction j with
  | zero =>
    refine (sum_eq_zero fun s hs => if_neg fun hle => h0 ?_).trans_le (Nat.zero_le _)
    rwa [show s = 0 by simpa using hle] at hs
  | succ j ih =>
    have hab : (⟨j + 1, hj⟩ : Fin n).val = (⟨j, by omega⟩ : Fin n).val + 1 := rfl
    have h₁ := hi.1 (show (⟨j, by omega⟩ : Fin n) ≤ ⟨j + 1, hj⟩ by rw [Fin.le_def]; omega)
    have := ih (by omega)
    rw [countLe_succ _ hab]
    split_ifs with hb
    · have := hi.2 ⟨j, by omega⟩ ⟨j + 1, hj⟩ hab (by rw [← hab]; exact hb)
      omega
    · omega

/-- Subtracting `g` and reversing: the sequences counted by `L_α` with sum `k` correspond to the
weakly decreasing sequences of length `n` with sum `k - e(α)`, and there are none if
`k < e(α)`. -/
theorem card_fundamentalSeqs {n : ℕ} (α : Composition n) (k : ℕ) :
    #(fundamentalSeqs α k) = if ∑ s ∈ partialSumSet α, (n - s) ≤ k then
      #(antitoneTuplesSum n (k - ∑ s ∈ partialSumSet α, (n - s))) else 0 := by
  have hle := fun i (hi : IsFundamentalSeq α i) => countLe_le_of_isFundamentalSeq hi
  have hmono : ∀ i, IsFundamentalSeq α i →
      Monotone fun a => i a - countLe (partialSumSet α) a := fun i hi =>
    monotone_of_le_succ fun a b hab => by
      have h₁ := hi.1 (show a ≤ b by rw [Fin.le_def]; omega)
      have h₂ := countLe_le_of_isFundamentalSeq hi a
      rw [countLe_succ _ hab]
      split_ifs with hb
      · have := hi.2 a b hab (by rw [← hab]; exact hb)
        omega
      · omega
  have hsum : ∀ i, IsFundamentalSeq α i →
      ∑ a, (i a - countLe (partialSumSet α) a) + ∑ s ∈ partialSumSet α, (n - s) = ∑ a, i a :=
    fun i hi => by
      rw [← sum_countLe, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => Nat.sub_add_cancel (countLe_le_of_isFundamentalSeq hi a)
  set S := partialSumSet α
  split_ifs with hk
  · refine card_nbij' (fun i a => i (Fin.rev a) - countLe S (Fin.rev a))
      (fun y a => y (Fin.rev a) + countLe S a) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_coe, mem_fundamentalSeqs] at hi
      rw [mem_coe, mem_antitoneTuplesSum]
      refine ⟨fun a b hab => hmono i hi.1 (Fin.rev_le_rev.2 hab), ?_⟩
      have := hsum i hi.1
      rw [hi.2] at this
      have hrev : ∑ a : Fin n, (i (Fin.rev a) - countLe S (Fin.rev a)) =
          ∑ a : Fin n, (i a - countLe S a) :=
        Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
      rw [hrev]
      omega
    · intro y hy
      rw [mem_coe, mem_antitoneTuplesSum] at hy
      rw [mem_coe, mem_fundamentalSeqs]
      have hy' : Monotone fun a => y (Fin.rev a) := fun a b hab => hy.1 (Fin.rev_le_rev.2 hab)
      refine ⟨⟨monotone_of_le_succ fun a b hab => ?_, fun a b hab hb => ?_⟩, ?_⟩
      · have := hy' (show a ≤ b by rw [Fin.le_def]; omega)
        simp only at this ⊢
        rw [countLe_succ S hab]
        omega
      · have := hy' (show a ≤ b by rw [Fin.le_def]; omega)
        simp only at this ⊢
        rw [countLe_succ S hab, if_pos (by rw [hab]; exact hb)]
        omega
      · rw [sum_add_distrib, sum_countLe,
          Fintype.sum_equiv Fin.revPerm (fun a => y (Fin.rev a)) y fun _ => rfl, hy.2]
        omega
    · intro i hi
      rw [mem_coe, mem_fundamentalSeqs] at hi
      funext a
      simp only [Fin.rev_rev]
      exact Nat.sub_add_cancel (hle i hi.1 a)
    · intro y _
      funext a
      simp
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_fundamentalSeqs] at hi
    have := hsum i hi.1
    omega

/-- `L_α(1, q, q², …) = q^{e(α)} ∑_t p_{≤ n}(t) q^t`, where `p_{≤ n}(t)` is the number of
weakly decreasing sequences of length `n` with sum `t`. -/
theorem principalSpecialization_fundamentalQSym {n : ℕ} (α : Composition n) :
    principalSpecialization R (fundamentalQSym R α) =
      PowerSeries.X ^ (∑ i ∈ partialSumSet α, (n - i)) *
        PowerSeries.mk fun t => (#(antitoneTuplesSum n t) : R) := by
  ext k
  rw [coeff_principalSpecialization_fundamentalQSym, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, natCard_fundamentalSeq, card_fundamentalSeqs]
  split_ifs <;> simp

end EnumerativeCombinatorics
