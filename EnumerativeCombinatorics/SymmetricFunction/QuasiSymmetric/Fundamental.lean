/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.MonomialBasis
public import EnumerativeCombinatorics.Counting.CompositionSubset
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Symmetric
public import EnumerativeCombinatorics.PPartition.SchurLabeling

/-!
# Fundamental and monomial quasisymmetric functions

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 357,
Proposition 7.19.1(a), (b). A weakly increasing function `i : [n] → ℕ` (an index sequence
`i₁ ≤ ⋯ ≤ iₙ`) is determined by its content `x^i`, every monomial `x^d` of degree `n` is the
content of one, and the composition of `n` formed by the nonzero exponents of `x^i` is
`co(T)`, `T` the set of positions of the strict ascents of `i`. Hence the coefficient of `x^d`
in `L_α` is `1` exactly when the ascent set `T` of the sorted index sequence of `d` contains
`S_α`, which is (7.90); Möbius inversion on the Boolean lattice of subsets of `[n-1]` gives
(7.91).

## Main definitions

* `EnumerativeCombinatorics.ascentSet`: the (`1`-based) positions of the strict ascents
  of a function `[n] → ℕ`.

## Main results

* `EnumerativeCombinatorics.eq_of_monotone_of_funContent_eq'`: a monotone `i : [n] → ℕ` is
  determined by its content.
* `EnumerativeCombinatorics.exists_monotone_funContent_eq`: every `d` of total degree `n`
  is the content of a monotone `i : [n] → ℕ`.
* `EnumerativeCombinatorics.expSeq_funContent_eq_blocks`: for monotone `i`, the nonzero
  exponents of `x^i` are the parts of `co(T)`, `T` the ascent set of `i`.
* `EnumerativeCombinatorics.coeff_monomialQSym`,
  `EnumerativeCombinatorics.coeff_fundamentalQSym`: the coefficients of `M_α` and `L_α`.
* `EnumerativeCombinatorics.fundamentalQSym_eq_sum_monomialQSym`: (7.90).
* `EnumerativeCombinatorics.sum_neg_one_pow_card_sdiff`: Möbius inversion on the Boolean
  lattice of subsets of `[n-1]`, the step from (7.90) to (7.91).

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

/-! ### The content of a function `[n] → ℕ` -/

section Content

variable {n : ℕ}

/-- The number of `a` with `i a ∈ S` is the total exponent of the variables of `S` in `x^i`. -/
theorem card_filter_mem_eq_sum_funContent (i : Fin n → ℕ) (S : Finset ℕ) :
    #{a | i a ∈ S} = ∑ k ∈ S, funContent i k := by
  rw [card_eq_sum_card_fiberwise (f := i) (s := {a | i a ∈ S}) (t := S)
    (fun a ha => (mem_filter.1 ha).2)]
  refine sum_congr rfl fun k hk => ?_
  rw [funContent_apply, filter_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact hk

/-- `x^i` has total degree `n`. -/
theorem sum_funContent (i : Fin n → ℕ) : ((funContent i).sum fun _ v => v) = n := by
  rw [Finsupp.sum, ← card_filter_mem_eq_sum_funContent,
    filter_true_of_mem fun a _ => (mem_support_funContent_iff i).2 ⟨a, rfl⟩, card_univ,
    Fintype.card_fin]

/-- For monotone `i`, `i a ≤ v` iff `a` lies among the first `#{b | i b ≤ v}` positions. -/
theorem le_iff_lt_card_of_monotone {i : Fin n → ℕ} (hi : Monotone i) (a : Fin n) (v : ℕ) :
    i a ≤ v ↔ a.val < #{b | i b ≤ v} := by
  constructor
  · intro h
    have hsub : Iic a ⊆ ({b | i b ≤ v} : Finset (Fin n)) := fun b hb => by
      simp only [mem_Iic] at hb
      simpa using (hi hb).trans h
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra h'
    push Not at h'
    have hsub : ({b | i b ≤ v} : Finset (Fin n)) ⊆ Iio a := fun b hb =>
      mem_Iio.2 (lt_of_not_ge fun hab => (hi hab).not_gt ((mem_filter.1 hb).2.trans_lt h'))
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- A monotone `i : [n] → ℕ` is determined by its content `x^i`. -/
private theorem eq_of_monotone_of_funContent_eq' {i j : Fin n → ℕ} (hi : Monotone i)
    (hj : Monotone j) (h : funContent i = funContent j) : i = j := by
  have key : ∀ v, #{b | i b ≤ v} = #{b | j b ≤ v} := by
    intro v
    have e : ∀ f : Fin n → ℕ, #{b | f b ≤ v} = #{b | f b ∈ range (v + 1)} := fun f => by
      simp
    rw [e, e, card_filter_mem_eq_sum_funContent, card_filter_mem_eq_sum_funContent, h]
  funext a
  apply le_antisymm
  · rw [le_iff_lt_card_of_monotone hi, key, ← le_iff_lt_card_of_monotone hj]
  · rw [le_iff_lt_card_of_monotone hj, ← key, ← le_iff_lt_card_of_monotone hi]

/-- Every `d` of total degree `n` is the content of a monotone `i : [n] → ℕ` (the sorted word
of `d`). -/
theorem exists_monotone_funContent_eq (d : ℕ →₀ ℕ) :
    ∀ n, (d.sum fun _ v => v) = n → ∃ i : Fin n → ℕ, Monotone i ∧ funContent i = d := by
  induction d using Finsupp.induction_on_max with
  | zero =>
    rintro n hn
    simp only [Finsupp.sum_zero_index] at hn
    subst hn
    exact ⟨Fin.elim0, fun a => a.elim0, by simp [funContent]⟩
  | single_add a b f hf hb ih =>
    intro n hn
    have hsum : (f.sum fun _ v => v) + b = n := by
      rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index rfl] at hn
      omega
    obtain ⟨m, hm⟩ : ∃ m, (f.sum fun _ v => v) = m := ⟨_, rfl⟩
    obtain ⟨i', hi', hc'⟩ := ih m hm
    rw [hm] at hsum
    subst hsum
    have hlt : ∀ x, i' x < a := fun x =>
      hf _ (by rw [← hc', mem_support_funContent_iff]; exact ⟨x, rfl⟩)
    refine ⟨fun c => if h : c.val < m then i' ⟨c, h⟩ else a, ?_, ?_⟩
    · intro c c' hcc'
      have hcc'' : c.val ≤ c'.val := hcc'
      simp only
      split_ifs with h1 h2 h2
      · exact hi' (Fin.mk_le_mk.2 hcc'')
      · exact (hlt _).le
      · exact absurd (lt_of_le_of_lt hcc'' h2) h1
      · exact le_rfl
    · rw [funContent, Fin.sum_univ_add]
      simp only [Fin.val_castAdd, Fin.is_lt, dite_true, Fin.val_natAdd,
        add_lt_iff_neg_left, not_lt_zero, dite_false, sum_const, card_univ, Fintype.card_fin,
        Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [← hc', add_comm]
      rfl

end Content

/-! ### Ascent sets and the composition of a monomial -/

section Ascent

variable {n : ℕ}

/-- The ascent set of `i : [n] → ℕ`: the (`1`-based) positions `c ∈ [n-1]` with
`i(c - 1) < i(c)` (`0`-based values of `i`). -/
def ascentSet (i : Fin n → ℕ) : Finset ℕ :=
  (Icc 1 (n - 1)).filter fun c => ∀ a b : Fin n, a.val + 1 = c → b.val = c → i a < i b

/-- The ascent set of `i : [n] → ℕ` is contained in `[n-1] = {1, …, n - 1}`. -/
theorem ascentSet_subset_Icc (i : Fin n → ℕ) : ascentSet i ⊆ Icc 1 (n - 1) :=
  filter_subset _ _

/-- For a monotone `i`, `i` is strict at the positions of `S ⊆ [n-1]` iff `S ⊆` the ascent set
of `i`. -/
theorem forall_lt_iff_subset_ascentSet {i : Fin n → ℕ} {S : Finset ℕ}
    (hS : S ⊆ Icc 1 (n - 1)) :
    (∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ S → i a < i b) ↔ S ⊆ ascentSet i :=
  ⟨fun h c hc => mem_filter.2 ⟨hS hc, fun a b ha hb => h a b (by omega) (ha ▸ hc)⟩,
    fun h a b hab ha => (mem_filter.1 (h ha)).2 a b rfl (by omega)⟩

/-- The nonzero exponents of `x^d`, in increasing order of the variables, as a function on
`Fin #supp(d)`. -/
theorem expSeq_eq_ofFn (d : ℕ →₀ ℕ) :
    expSeq d = List.ofFn fun j => d (d.support.orderEmbOfFin rfl j) := by
  rw [expSeq, ← listMap_orderEmbOfFin_finRange d.support rfl, List.map_map, List.ofFn_eq_map]
  rfl

/-- The `(j+1)`-st partial sum of the nonzero exponents of `x^i` is `#{a | i a ≤ v}`, `v` the
`(j+1)`-st variable occurring in `x^i`. -/
theorem sum_take_expSeq_funContent (i : Fin n → ℕ) (j : Fin (funContent i).support.card) :
    ((expSeq (funContent i)).take (j.val + 1)).sum =
      #{a | i a ≤ (funContent i).support.orderEmbOfFin rfl j} := by
  set e := (funContent i).support.orderEmbOfFin rfl
  rw [expSeq_eq_ofFn, List.sum_take_ofFn]
  have hmap : ((univ : Finset (Fin (funContent i).support.card)).filter
      fun j' => j'.val < j.val + 1).map e.toEmbedding =
        (funContent i).support.filter (· ≤ e j) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨j', hj', rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, e.le_iff_le.2 (Fin.mk_le_mk.2 (by omega))⟩
    · rintro ⟨hx, hle⟩
      obtain ⟨j', rfl⟩ : x ∈ Set.range e := by rwa [range_orderEmbOfFin]
      exact ⟨j', by have := Fin.le_def.1 (e.le_iff_le.1 hle); omega, rfl⟩
  rw [show (∑ j' ∈ (univ : Finset (Fin (funContent i).support.card)).filter
      (fun j' => j'.val < j.val + 1), funContent i (e j')) =
        ∑ x ∈ ((univ : Finset (Fin (funContent i).support.card)).filter
          (fun j' => j'.val < j.val + 1)).map e.toEmbedding, funContent i x from
      (sum_map _ _ _).symm, hmap, ← card_filter_mem_eq_sum_funContent]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and]
  exact and_iff_right ((mem_support_funContent_iff i).2 ⟨a, rfl⟩)

/-- For monotone `i`, the partial sums of the composition formed by the nonzero exponents of
`x^i` are the ascents of `i`. -/
theorem partialSumSet_eq_ascentSet {i : Fin n → ℕ} (hi : Monotone i) (β : Composition n)
    (hβ : β.blocks = expSeq (funContent i)) : partialSumSet β = ascentSet i := by
  set e := (funContent i).support.orderEmbOfFin rfl
  have hlen : β.length = (funContent i).support.card := by
    rw [Composition.length, hβ, length_expSeq]
  have hmem : ∀ j, ∃ a, i a = e j := fun j =>
    (mem_support_funContent_iff i).1 (orderEmbOfFin_mem _ _ j)
  have hrange : ∀ a, ∃ j, e j = i a := fun a => by
    rw [← Set.mem_range, range_orderEmbOfFin]
    exact (mem_support_funContent_iff i).2 ⟨a, rfl⟩
  ext c
  simp only [partialSumSet, mem_image, mem_range, hlen, hβ]
  constructor
  · rintro ⟨j', hj', rfl⟩
    have hjk : j' < (funContent i).support.card := by omega
    have hj1k : j' + 1 < (funContent i).support.card := by omega
    rw [show ((expSeq (funContent i)).take (j' + 1)).sum = #{a | i a ≤ e ⟨j', hjk⟩} from
      sum_take_expSeq_funContent i ⟨j', hjk⟩]
    obtain ⟨a0, ha0⟩ := hmem ⟨j', hjk⟩
    obtain ⟨b0, hb0⟩ := hmem ⟨j' + 1, hj1k⟩
    have hjj1 : e ⟨j', hjk⟩ < e ⟨j' + 1, hj1k⟩ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
    generalize e ⟨j', hjk⟩ = v at ha0 hjj1 ⊢
    have h1 := (le_iff_lt_card_of_monotone hi a0 v).1 ha0.le
    have h2 : ¬ b0.val < #{b | i b ≤ v} := by
      rwa [← le_iff_lt_card_of_monotone hi, hb0, not_le]
    have hb0n := b0.isLt
    refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, fun a b ha hb => ?_⟩
    have ha' := (le_iff_lt_card_of_monotone hi a v).2 (by omega)
    have hb' : ¬ i b ≤ v := by rw [le_iff_lt_card_of_monotone hi]; omega
    omega
  · intro hc
    obtain ⟨hc1, hc2⟩ := mem_Icc.1 (ascentSet_subset_Icc i hc)
    have hab : i ⟨c - 1, by omega⟩ < i ⟨c, by omega⟩ :=
      (mem_filter.1 hc).2 _ _ (show c - 1 + 1 = c by omega) rfl
    obtain ⟨j, hj⟩ := hrange ⟨c - 1, by omega⟩
    obtain ⟨j1, hj1⟩ := hrange ⟨c, by omega⟩
    have hjj1 : j < j1 := e.lt_iff_lt.1 (by rw [hj, hj1]; exact hab)
    have hj1k := j1.isLt
    refine ⟨j.val, by have := Fin.lt_def.1 hjj1; omega, ?_⟩
    rw [sum_take_expSeq_funContent i j, hj]
    have h1 := (le_iff_lt_card_of_monotone hi ⟨c - 1, by omega⟩ (i ⟨c - 1, by omega⟩)).1 le_rfl
    have h2 : ¬ (⟨c, by omega⟩ : Fin n).val < #{x | i x ≤ i ⟨c - 1, by omega⟩} := by
      rwa [← le_iff_lt_card_of_monotone hi, not_le]
    simp only at h1 h2
    omega

/-- For monotone `i : [n] → ℕ`, the nonzero exponents of `x^i` are the parts of `co(T)`, `T` the
ascent set of `i`. -/
theorem expSeq_funContent_eq_blocks {i : Fin n → ℕ} (hi : Monotone i) :
    expSeq (funContent i) = (compOfSet n (ascentSet i)).blocks := by
  obtain ⟨β, hβ⟩ := exists_composition_blocks_eq (n := n) (l := expSeq (funContent i))
    (fun _ hk => pos_of_mem_expSeq hk) (by rw [sum_expSeq]; exact sum_funContent i)
  rw [← partialSumSet_eq_ascentSet hi β hβ, compOfSet_partialSumSet, hβ]

end Ascent

/-! ### Proposition 7.19.1 -/

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^d` in `L_α` is the number of index sequences `i₁ ≤ ⋯ ≤ iₙ`, strict
at the positions of `S_α`, with `x_{i₁} ⋯ x_{iₙ} = x^d`. -/
theorem coeff_fundamentalQSym {n : ℕ} (α : Composition n) (d : ℕ →₀ ℕ) :
    coeff d (fundamentalQSym R α) = (Nat.card {i : Fin n → ℕ // (Monotone i ∧
      ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b) ∧
        funContent i = d} : R) :=
  rfl

/-- The coefficient of `x^d` in `L_α`, for `d` the content of a monotone `i : [n] → ℕ`: it is `1`
if `S_α` is contained in the ascent set of `i`, and `0` otherwise. -/
private theorem coeff_funContent_fundamentalQSym' {n : ℕ} (α : Composition n) {i₀ : Fin n → ℕ}
    (hi₀ : Monotone i₀) :
    coeff (funContent i₀) (fundamentalQSym R α) =
      if partialSumSet α ⊆ ascentSet i₀ then 1 else 0 := by
  rw [coeff_fundamentalQSym]
  have huniq : ∀ i : Fin n → ℕ, ((Monotone i ∧
      ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b) ∧
        funContent i = funContent i₀) ↔ (partialSumSet α ⊆ ascentSet i₀ ∧ i = i₀) := by
    intro i
    constructor
    · rintro ⟨⟨hm, hs⟩, hc⟩
      obtain rfl := eq_of_monotone_of_funContent_eq' hm hi₀ hc
      exact ⟨(forall_lt_iff_subset_ascentSet (partialSumSet_subset_Icc α)).1 hs, rfl⟩
    · rintro ⟨hs, rfl⟩
      exact ⟨⟨hi₀, (forall_lt_iff_subset_ascentSet (partialSumSet_subset_Icc α)).2 hs⟩, rfl⟩
  simp_rw [huniq]
  split_ifs with hP
  · simp only [hP, true_and]
    rw [Nat.card_unique (α := {i : Fin n → ℕ // i = i₀}), Nat.cast_one]
  · simp only [hP, false_and]
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- Proposition 7.19.1, (7.90) (p. 357): for `α ∈ Comp(n)`,
`L_α = ∑_{S_α ⊆ T ⊆ [n-1]} M_{co(T)}`. -/
@[enumerative_combinatorics "prop_7_19_1a"]
theorem fundamentalQSym_eq_sum_monomialQSym {n : ℕ} (α : Composition n) :
    fundamentalQSym R α =
      ∑ T ∈ (Icc 1 (n - 1)).powerset with partialSumSet α ⊆ T,
        monomialQSym R (compOfSet n T) := by
  classical
  ext d
  rw [map_sum]
  simp_rw [coeff_monomialQSym]
  by_cases h : ∃ i₀ : Fin n → ℕ, Monotone i₀ ∧ funContent i₀ = d
  · obtain ⟨i₀, hm, rfl⟩ := h
    rw [coeff_funContent_fundamentalQSym' R α hm]
    have key : ∀ T ∈ (Icc 1 (n - 1)).powerset.filter (partialSumSet α ⊆ ·),
        (expSeq (funContent i₀) = (compOfSet n T).blocks ↔ ascentSet i₀ = T) := by
      intro T hT
      rw [expSeq_funContent_eq_blocks hm, ← Composition.ext_iff]
      exact (compOfSet_injOn n).eq_iff (ascentSet_subset_Icc i₀)
        (mem_powerset.1 (mem_filter.1 hT).1)
    rw [sum_congr rfl fun T hT => if_congr (key T hT) rfl rfl, sum_ite_eq]
    by_cases hP : partialSumSet α ⊆ ascentSet i₀
    · rw [if_pos hP, if_pos (mem_filter.2 ⟨mem_powerset.2 (ascentSet_subset_Icc _), hP⟩)]
    · rw [if_neg hP, if_neg fun h => hP (mem_filter.1 h).2]
  · rw [coeff_fundamentalQSym]
    have hempty : IsEmpty {i : Fin n → ℕ // (Monotone i ∧
        ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b) ∧
          funContent i = d} :=
      ⟨fun i => h ⟨i.1, i.2.1.1, i.2.2⟩⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    refine (sum_eq_zero fun T _ => if_neg fun he => h ?_).symm
    refine exists_monotone_funContent_eq d n ?_
    exact (sum_expSeq d).symm.trans (by rw [he, Composition.blocks_sum])

/-- `∑_{S ⊆ T ⊆ U} (-1)^{#(T - S)} = [S = U]`, for `S, U ⊆ [n-1]`. -/
theorem sum_neg_one_pow_card_sdiff {n : ℕ} {S U : Finset ℕ} (hU : U ⊆ Icc 1 (n - 1)) :
    (∑ T ∈ (Icc 1 (n - 1)).powerset,
      if S ⊆ T ∧ T ⊆ U then (-1 : R) ^ (T \ S).card else 0) = if U = S then 1 else 0 := by
  classical
  rw [← sum_filter]
  by_cases hSU : S ⊆ U
  · have hfilt : (Icc 1 (n - 1)).powerset.filter (fun T => S ⊆ T ∧ T ⊆ U) =
        (U \ S).powerset.image (S ∪ ·) := by
      rw [← Finset.Icc_eq_image_powerset hSU]
      ext T
      simp only [mem_filter, mem_powerset, Finset.mem_Icc]
      exact ⟨fun h => h.2, fun h => ⟨h.2.trans hU, h⟩⟩
    rw [hfilt, sum_image]
    · have hcard : ∀ V ∈ (U \ S).powerset, ((S ∪ V) \ S).card = V.card := fun V hV => by
        rw [union_sdiff_left, sdiff_eq_self_of_disjoint
          (disjoint_of_subset_left (mem_powerset.1 hV) sdiff_disjoint)]
      rw [sum_congr rfl fun V hV => by rw [hcard V hV]]
      have := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := U \ S))
      push_cast at this
      rw [this]
      by_cases hUS : U = S
      · simp [hUS]
      · rw [if_neg hUS, if_neg fun h => hUS (subset_antisymm (sdiff_eq_empty_iff_subset.1 h) hSU)]
    · intro V hV W hW hVW
      have hV' := disjoint_of_subset_left (mem_powerset.1 hV) sdiff_disjoint
      have hW' := disjoint_of_subset_left (mem_powerset.1 hW) sdiff_disjoint
      have := congrArg (· \ S) hVW
      simp only [union_sdiff_left] at this
      rwa [sdiff_eq_self_of_disjoint hV', sdiff_eq_self_of_disjoint hW'] at this
  · rw [sum_eq_zero fun T hT => absurd ((mem_filter.1 hT).2.1.trans (mem_filter.1 hT).2.2) hSU,
      if_neg fun h => hSU (by rw [h])]

end EnumerativeCombinatorics
