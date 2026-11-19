/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.StablePrincipalSpecialization
public import EnumerativeCombinatorics.Partition.QBinomial

/-!
# The principal specialization `L_α(1, q, …, q^{m-1})`

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 364: for
`α ∈ Comp(n)`, `L_α(1, q, …, q^{m-1}) = q^{e(α)} [m - #S_α + n - 1, n]_q` with
`e(α) = ∑_{i ∈ S_α} (n - i)`.

The coefficient of `x^d` in `L_α` counts the weakly increasing `i : Fin n → ℕ` with a strict
ascent at each position of `S_α`, so `L_α(1, q, …, q^{m-1}) = ∑ q^{i_1 + ⋯ + i_n}` over those `i`
with values `< m`. Subtracting from `i_k` the number of forced ascents up to position `k` is a
bijection onto the weakly increasing `j` with values `< m - #S_α`, and it lowers the weight by
`e(α)`; the generating function of the latter is `[m - #S_α + n - 1, n]_q` by the `q`-Pascal
recurrence.

## Main definitions

* `EnumerativeCombinatorics.monotoneBox`: the weakly increasing `Fin n → ℕ` with values
  `< b`.

## Main results

* `EnumerativeCombinatorics.sum_monotoneBox_X_pow`:
  `∑ q^{j_1 + ⋯ + j_n} = [b + n - 1, n]_q` over `0 ≤ j_1 ≤ ⋯ ≤ j_n < b`.
* `EnumerativeCombinatorics.principalSpecializationFin_eq_sum_of_coeff_eq_natCard`: `ps_m` of a
  series whose coefficients count functions `Fin n → ℕ`.
* `EnumerativeCombinatorics.principalSpecializationFin_fundamentalQSym`:
  `L_α(1, q, …, q^{m-1}) = q^{e(α)} [m + n - 1 - #S_α, n]_q`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable (R : Type*) [CommRing R]

/-- Appending a value `b` at least every value of a monotone function keeps it monotone. -/
theorem monotone_snoc {n : ℕ} {f : Fin n → ℕ} {b : ℕ} (hf : Monotone f) (hb : ∀ k, f k ≤ b) :
    Monotone (Fin.snoc (α := fun _ => ℕ) f b) := by
  intro x y hxy
  induction y using Fin.lastCases with
  | last =>
    induction x using Fin.lastCases with
    | last => exact le_rfl
    | cast x => simpa using hb x
  | cast y =>
    induction x using Fin.lastCases with
    | last => exact absurd hxy (not_le.2 (Fin.castSucc_lt_last y))
    | cast x => simpa using hf (Fin.castSucc_le_castSucc_iff.1 hxy)

/-- The weakly increasing functions `Fin n → ℕ` with values `< b`. -/
noncomputable def monotoneBox (b n : ℕ) : Finset (Fin n → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ => range b).filter Monotone

/-- A function lies in `monotoneBox b n` iff it is monotone with all values `< b`. -/
theorem mem_monotoneBox {b n : ℕ} {j : Fin n → ℕ} :
    j ∈ monotoneBox b n ↔ (∀ k, j k < b) ∧ Monotone j := by
  classical
  simp [monotoneBox]

/-- A weakly increasing function with values `< b + 1` either has all values `< b` or ends
in `b`. -/
theorem monotoneBox_succ_succ (b n : ℕ) : monotoneBox (b + 1) (n + 1) =
    monotoneBox b (n + 1) ∪
      (monotoneBox (b + 1) n).image fun j' => Fin.snoc (α := fun _ => ℕ) j' b := by
  classical
  ext j
  simp only [mem_union, mem_image, mem_monotoneBox]
  constructor
  · rintro ⟨hb, hm⟩
    by_cases hl : j (Fin.last n) < b
    · exact Or.inl ⟨fun k => lt_of_le_of_lt (hm (Fin.le_last k)) hl, hm⟩
    · refine Or.inr ⟨Fin.init j, ⟨fun k => hb _, fun x y hxy => hm (by simpa using hxy)⟩, ?_⟩
      rw [← Nat.le_antisymm (Nat.lt_succ_iff.1 (hb _)) (not_lt.1 hl)]
      exact Fin.snoc_init_self j
  · rintro (⟨hb, hm⟩ | ⟨j', ⟨hb, hm⟩, rfl⟩)
    · exact ⟨fun k => (hb k).trans (Nat.lt_succ_self b), hm⟩
    · refine ⟨fun k => ?_, monotone_snoc hm fun k => Nat.lt_succ_iff.1 (hb k)⟩
      induction k using Fin.lastCases with
      | last => simp
      | cast i => simpa using hb i

/-- `∑ q^{j_1 + ⋯ + j_n}` over `0 ≤ j_1 ≤ ⋯ ≤ j_n < b` is `[b + n - 1, n]_q`. -/
theorem sum_monotoneBox_X_pow (b n : ℕ) :
    ∑ j ∈ monotoneBox b n, (X : R[X]) ^ (∑ k, j k) = qBinom R (b + n - 1) n := by
  classical
  induction n generalizing b with
  | zero =>
    have : monotoneBox b 0 = {Fin.elim0} := by
      ext j
      simp only [mem_monotoneBox, IsEmpty.forall_iff, true_and, mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => fun a => a.elim0⟩
    simp [this]
  | succ n ih =>
    induction b with
    | zero =>
      rw [eq_empty_of_forall_notMem fun j hj => Nat.not_lt_zero _ ((mem_monotoneBox.1 hj).1 0),
        sum_empty, qBinom_eq_zero_of_lt _ (by omega)]
    | succ b ihb =>
      have hdisj : Disjoint (monotoneBox b (n + 1))
          ((monotoneBox (b + 1) n).image fun j' => Fin.snoc (α := fun _ => ℕ) j' b) := by
        rw [disjoint_left]
        intro j hj hj'
        obtain ⟨j', -, rfl⟩ := mem_image.1 hj'
        simpa using (mem_monotoneBox.1 hj).1 (Fin.last n)
      have hinj : Set.InjOn (fun j' : Fin n → ℕ => Fin.snoc (α := fun _ => ℕ) j' b)
          (monotoneBox (b + 1) n) := by
        intro x _ y _ hxy
        simpa using congrArg Fin.init hxy
      rw [monotoneBox_succ_succ, sum_union hdisj, sum_image hinj, ihb]
      have h2 : ∑ j' ∈ monotoneBox (b + 1) n,
          (X : R[X]) ^ (∑ k, Fin.snoc (α := fun _ => ℕ) j' b k) =
            X ^ b * qBinom R (b + n) n := by
        rw [show b + n = b + 1 + n - 1 by omega, ← ih, mul_sum]
        refine sum_congr rfl fun j' _ => ?_
        rw [Fin.sum_univ_castSucc, pow_add, mul_comm]
        simp
      rw [h2, show b + (n + 1) - 1 = b + n by omega, show b + 1 + (n + 1) - 1 = b + n + 1 by omega,
        qBinom_succ_succ, show b + n - n = b by omega]

/-! ### `ps_m` as a sum over functions -/

/-- If the coefficient of `x^d` in `f` counts the `i : Fin n → ℕ` with property `P` and
`x^i = x^d`, then `ps_m(f) = ∑ q^{i_1 + ⋯ + i_n}` over those `i` with values `< m`. -/
theorem principalSpecializationFin_eq_sum_of_coeff_eq_natCard (m n : ℕ) (P : (Fin n → ℕ) → Prop)
    [DecidablePred P] (f : MvPowerSeries ℕ R)
    (hf : ∀ d, MvPowerSeries.coeff d f = Nat.card {i : Fin n → ℕ // P i ∧ funContent i = d}) :
    principalSpecializationFin R m f =
      ∑ i ∈ (Fintype.piFinset fun _ => range m).filter P, X ^ (∑ k, i k) := by
  classical
  set A := (Fintype.piFinset fun _ => range m).filter P with hA
  have hmemA : ∀ i : Fin n → ℕ, i ∈ A ↔ P i ∧ ∀ k, i k < m := fun i => by
    simp [hA, and_comm]
  have hcard : ∀ d : ℕ →₀ ℕ, (∀ x ∈ d.support, x < m) →
      Nat.card {i : Fin n → ℕ // P i ∧ funContent i = d} =
        #(A.filter fun i => funContent i = d) := by
    intro d hd
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    simp only [mem_filter, hmemA]
    refine ⟨?_, fun ⟨⟨hP, _⟩, h⟩ => ⟨hP, h⟩⟩
    rintro ⟨hP, rfl⟩
    exact ⟨⟨hP, fun k => hd _ ((mem_support_funContent_iff i).2 ⟨k, rfl⟩)⟩, rfl⟩
  have hsupp : (Function.support fun d : ℕ →₀ ℕ =>
      if ∀ i ∈ d.support, i < m then
        Polynomial.monomial (d.sum fun i e => i * e) (MvPowerSeries.coeff d f) else 0) ⊆
        ↑(A.image funContent) := by
    intro d hd
    by_contra hdD
    apply hd
    dsimp only
    split_ifs with h
    · rw [hf, hcard d h, filter_false_of_mem (fun i hi h' =>
        hdD (mem_coe.2 (mem_image.2 ⟨i, hi, h'⟩))), card_empty, Nat.cast_zero, monomial_zero_right]
    · rfl
  rw [principalSpecializationFin, finsum_eq_sum_of_support_subset _ hsupp,
    ← sum_fiberwise_of_maps_to (g := funContent) (t := A.image funContent)
      (fun i hi => mem_image_of_mem _ hi)]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨i₀, hi₀, rfl⟩ := mem_image.1 hd
  have hsup : ∀ x ∈ (funContent i₀).support, x < m := by
    intro x hx
    obtain ⟨t, rfl⟩ := (mem_support_funContent_iff i₀).1 hx
    exact ((hmemA i₀).1 hi₀).2 t
  rw [if_pos hsup, hf, hcard _ hsup, sum_congr rfl fun i hi => by
    rw [← sum_funContent_mul, (mem_filter.1 hi).2], sum_const, ← C_mul_X_pow_eq_monomial,
    nsmul_eq_mul, map_natCast, sum_funContent_mul]

/-! ### Removing the forced ascents -/

/-- A function on `Fin n` is monotone iff it is weakly increasing at each step. -/
theorem monotone_iff_forall_succ {n : ℕ} {g : Fin n → ℕ} :
    Monotone g ↔ ∀ a b : Fin n, b.val = a.val + 1 → g a ≤ g b := by
  refine ⟨fun h a b hab => h (Fin.le_def.2 (by omega)), fun h => ?_⟩
  cases n with
  | zero => exact fun a => a.elim0
  | succ n => exact Fin.monotone_iff_le_succ.2 fun i => h _ _ (by simp)

/-- Every element `s` of `S_α` satisfies `1 ≤ s < n`. -/
theorem one_le_and_lt_of_mem_partialSumSet {n : ℕ} {α : Composition n} {s : ℕ}
    (hs : s ∈ partialSumSet α) : 1 ≤ s ∧ s < n := by
  rw [partialSumSet_eq_sdiff] at hs
  simp only [mem_sdiff, mem_map, mem_insert, mem_singleton, not_or] at hs
  obtain ⟨⟨t, -, rfl⟩, h0, hn⟩ := hs
  have := t.isLt
  simp only [Fin.valEmbedding_apply] at h0 hn ⊢
  omega

/-- The number `#{s ∈ S | s ≤ k}` of forced ascents up to position `k`. -/
private def ascentCount (S : Finset ℕ) {n : ℕ} (k : Fin n) : ℕ := #(S.filter (· ≤ k.val))

private theorem ascentCount_succ (S : Finset ℕ) {n : ℕ} {a b : Fin n}
    (hab : b.val = a.val + 1) :
    ascentCount S b = ascentCount S a + if b.val ∈ S then 1 else 0 := by
  classical
  have : S.filter (· ≤ b.val) = S.filter (· ≤ a.val) ∪ S.filter (· = b.val) := by
    ext x
    by_cases hx : x ∈ S
    · simp only [mem_filter, mem_union, hx, true_and]
      omega
    · simp [hx]
  rw [ascentCount, ascentCount, this, card_union_of_disjoint, filter_eq']
  · split_ifs <;> simp
  · exact disjoint_filter.2 fun x _ h h' => by omega

private theorem isFundamentalSeq_add_iff {n : ℕ} (α : Composition n) (j : Fin n → ℕ) :
    IsFundamentalSeq α (fun k => j k + ascentCount (partialSumSet α) k) ↔ Monotone j := by
  rw [IsFundamentalSeq, monotone_iff_forall_succ, monotone_iff_forall_succ]
  constructor
  · rintro ⟨h1, h2⟩ a b hab
    have hc := ascentCount_succ (partialSumSet α) hab
    have := h1 a b hab
    split_ifs at hc with hb
    · have := h2 a b hab (hab ▸ hb)
      omega
    · omega
  · intro h
    refine ⟨fun a b hab => ?_, fun a b hab hS => ?_⟩
    · have hc := ascentCount_succ (partialSumSet α) hab
      have := h a b hab
      split_ifs at hc <;> omega
    · have hc := ascentCount_succ (partialSumSet α) hab
      have := h a b hab
      rw [if_pos (hab ▸ hS)] at hc
      omega

private theorem ascentCount_le_of_isFundamentalSeq {n : ℕ} {α : Composition n}
    {i : Fin n → ℕ} (hi : IsFundamentalSeq α i) (k : Fin n) :
    ascentCount (partialSumSet α) k ≤ i k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    have : ascentCount (partialSumSet α) ⟨0, hk⟩ = 0 := by
      rw [ascentCount, card_eq_zero, filter_eq_empty_iff]
      intro s hs
      have := (one_le_and_lt_of_mem_partialSumSet hs).1
      simp only [not_le]
      omega
    omega
  | succ k ih =>
    have hc := ascentCount_succ (partialSumSet α) (a := ⟨k, by omega⟩) (b := ⟨k + 1, hk⟩) rfl
    have h1 := hi.1 (show (⟨k, by omega⟩ : Fin n) ≤ ⟨k + 1, hk⟩ from Fin.le_def.2 (by simp))
    have := ih (by omega)
    split_ifs at hc with hb
    · have := hi.2 ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl hb
      omega
    · omega

/-- `∑ q^{i_1 + ⋯ + i_n}` over the functions counted by `L_α` with values `< m` is
`q^{e(α)} ∑ q^{j_1 + ⋯ + j_n}` over `0 ≤ j_1 ≤ ⋯ ≤ j_n < m - #S_α`. -/
theorem sum_isFundamentalSeq_X_pow {n : ℕ} (α : Composition n) (m : ℕ) [DecidablePred
    (IsFundamentalSeq α)] :
    ∑ i ∈ (Fintype.piFinset fun _ => range m).filter (IsFundamentalSeq α),
        (X : R[X]) ^ (∑ k, i k) =
      X ^ (∑ s ∈ partialSumSet α, (n - s)) *
        ∑ j ∈ monotoneBox (m - #(partialSumSet α)) n, X ^ (∑ k, j k) := by
  rw [mul_sum]
  symm
  refine sum_nbij' (fun j k => j k + ascentCount (partialSumSet α) k)
    (fun i k => i k - ascentCount (partialSumSet α) k) (fun j hj => ?_) (fun i hi => ?_)
    (fun j _ => ?_) (fun i hi => ?_) (fun j _ => ?_)
  · rw [mem_monotoneBox] at hj
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun k => ?_, (isFundamentalSeq_add_iff α j).2 hj.2⟩
    have := hj.1 k
    have : ascentCount (partialSumSet α) k ≤ #(partialSumSet α) := card_filter_le _ _
    omega
  · simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hi
    have hle := ascentCount_le_of_isFundamentalSeq hi.2
    have hmono : Monotone fun k => i k - ascentCount (partialSumSet α) k := by
      rw [← isFundamentalSeq_add_iff α]
      convert hi.2 using 1
      exact funext fun k => Nat.sub_add_cancel (hle k)
    rw [mem_monotoneBox]
    refine ⟨fun k => ?_, hmono⟩
    have hn : 0 < n := k.pos
    set l : Fin n := ⟨n - 1, by omega⟩
    have hlast : ascentCount (partialSumSet α) l = #(partialSumSet α) := by
      rw [ascentCount, filter_true_of_mem]
      intro s hs
      have := (one_le_and_lt_of_mem_partialSumSet hs).2
      simp only [l]
      omega
    have := hmono (show k ≤ l from Fin.le_def.2 (by simp only [l]; omega))
    have := hi.1 l
    have := hle l
    simp only at *
    omega
  · funext k
    simp
  · funext k
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hi
    exact Nat.sub_add_cancel (ascentCount_le_of_isFundamentalSeq hi.2 k)
  · have hsum : ∑ k : Fin n, ascentCount (partialSumSet α) k =
        ∑ s ∈ partialSumSet α, (n - s) := by
      classical
      simp only [ascentCount, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun k => if s ≤ k then 1 else 0) n, ← sum_filter,
        ← card_eq_sum_ones, show (range n).filter (s ≤ ·) = Ico s n by ext; simp; omega,
        Nat.card_Ico]
    rw [← pow_add, sum_add_distrib, hsum, add_comm]

/-- The principal specialization of `L_α` (the route of Proposition 7.19.12, whose proof the book
omits as analogous to Exercise 4.24(b)): for `α ∈ Comp(n)` and `m ≥ 0`,
`L_α(1, q, …, q^{m-1}) = q^{e(α)} [m - #S_α + n - 1, n]_q`, `e(α) = ∑_{i ∈ S_α} (n - i)`; at
`q = 1` it is `L_α(1^m) = C(m - #S_α + n - 1, n)` (p. 364). In `ℕ` the top `m + n - 1 - #S_α`
is the book's `m - #S_α + n - 1` whenever the latter is `≥ 0` (`#S_α ≤ n - 1` for `n ≥ 1`). -/
@[enumerative_combinatorics "lem_7_19_p364_psFin_fundamentalQSym"]
theorem principalSpecializationFin_fundamentalQSym {n : ℕ} (α : Composition n) (m : ℕ) :
    principalSpecializationFin R m (fundamentalQSym R α) =
      Polynomial.X ^ (∑ i ∈ partialSumSet α, (n - i)) *
        qBinom R (m + n - 1 - (partialSumSet α).card) n := by
  classical
  rw [principalSpecializationFin_eq_sum_of_coeff_eq_natCard R m n (IsFundamentalSeq α)
    (fundamentalQSym R α) (fun d => rfl),
    sum_isFundamentalSeq_X_pow, sum_monotoneBox_X_pow]
  congr 1
  have hS : #(partialSumSet α) ≤ n - 1 := by
    calc #(partialSumSet α) ≤ #(Icc 1 (n - 1)) := card_le_card fun s hs => by
          have := one_le_and_lt_of_mem_partialSumSet hs
          simp only [mem_Icc]; omega
      _ = n - 1 := by simp
  by_cases hm : #(partialSumSet α) ≤ m
  · congr 1
    omega
  · rw [qBinom_eq_zero_of_lt _ (by omega), qBinom_eq_zero_of_lt _ (by omega)]

end EnumerativeCombinatorics
