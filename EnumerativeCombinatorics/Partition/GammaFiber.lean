/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.DoublePartition

/-!
# The fibres of the maps `Γ_i`

Let `i ≥ 1` and let `y = (c, ã, b̃)` be a V-partition of `n` with `c > ã₁ > ⋯ > ã_{i-1}`. A
preimage `(a, b)` of `y` under `Γ_i` (`gammaMap i`) is of the first kind (`b₁ ≤ a₁ + i - 1`) or of
the second kind. There is exactly one preimage of the first kind,
`(c - (i - 1), ã₁ - (i - 2), …, ã_{i-1} - 0, ã_i, …; b̃)`, and one of the second kind,
`(ã₁ - (i - 1), …, ã_i - 0, ã_{i+1}, …; c, b̃₁, b̃₂, …)`, exactly when moreover `ã_{i-1} > ã_i`.

An array is handled through its terms `arrayEntry s k`: a multiset of positive integers is
determined by them (`EnumerativeCombinatorics.eq_of_arrayEntry_eq`), and every antitone function
`ℕ → ℕ` that vanishes eventually is the sequence of terms of an array (`arrayEntry_arrayOfTerms`).

## Main definitions

* `arrayOfTerms F N`: the positive values among `F 0, F 1, …, F (N - 1)`.
* `gammaPreimageFirst`, `gammaPreimageSecond`: the two preimages.

## Main results

* `gammaMap_gammaPreimageFirst`, `gammaMap_gammaPreimageSecond`: the two
  preimages map to `y`.
* `eq_gammaPreimage_of_gammaMap_eq`: every preimage is one of them.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 1][stanley2012], Section 2.5.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Arrays given by their terms -/

/-- The multiset of the positive values among `F 0, F 1, …, F (N - 1)`; for antitone `F` this is
the array with these terms (`arrayEntry_arrayOfTerms`). -/
def arrayOfTerms (F : ℕ → ℕ) (N : ℕ) : Multiset ℕ :=
  (((List.range N).map F).filter (0 < ·) : List ℕ)

/-- Every element of `arrayOfTerms F N` is positive. -/
theorem pos_of_mem_arrayOfTerms {F : ℕ → ℕ} {N x : ℕ} (hx : x ∈ arrayOfTerms F N) : 0 < x := by
  simp only [arrayOfTerms, Multiset.mem_coe, List.mem_filter] at hx
  simpa using hx.2

/-- If `F` is antitone and vanishes from `N` on, the `k`-th term of `arrayOfTerms F N` is `F k`. -/
theorem arrayEntry_arrayOfTerms {F : ℕ → ℕ} {N : ℕ} (hF : Antitone F) (hN : ∀ k, N ≤ k → F k = 0)
    (k : ℕ) : arrayEntry (arrayOfTerms F N) k = F k := by
  have hl : ((List.range N).map F).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun h => hF h.le
  rw [arrayOfTerms, arrayEntry_coe_filter_pos hl, List.getD_eq_getElem?_getD]
  by_cases hk : k < N
  · simp [hk]
  · simp [hk, hN k (by omega)]

/-- The sum of `arrayOfTerms F N` is `∑ k ∈ range N, F k`. -/
theorem sum_arrayOfTerms (F : ℕ → ℕ) (N : ℕ) : (arrayOfTerms F N).sum = ∑ k ∈ range N, F k := by
  rw [arrayOfTerms, Multiset.sum_coe, sum_filter_pos]
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- A nonempty list, as a multiset, is its head added to its tail. -/
theorem coe_eq_cons_tail {l : List ℕ} (hl : l ≠ []) :
    (l : Multiset ℕ) = l.getD 0 0 ::ₘ (l.tail : Multiset ℕ) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x t => simp

/-! ### Functions decreasing strictly at the start -/

/-- If `G (k + 1) < G k` for all `k < m`, then `m - k ≤ G k` for every `k`. -/
theorem sub_le_of_strictAnti {G : ℕ → ℕ} {m : ℕ} (hs : ∀ k < m, G (k + 1) < G k) (k : ℕ) :
    m - k ≤ G k := by
  suffices ∀ j k, m - k = j → j ≤ G k from this _ k rfl
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
    intro k hk
    have h1 := ih (k + 1) (by omega)
    have h2 := hs k (by omega)
    omega

/-- If `G` is antitone and `G (k + 1) < G k` for all `k < m`, then `k ↦ G k - (m - k)` is
antitone. -/
theorem antitone_sub_of_strictAnti {G : ℕ → ℕ} {m : ℕ} (hG : Antitone G)
    (hs : ∀ k < m, G (k + 1) < G k) : Antitone fun k => G k - (m - k) := by
  refine antitone_nat_of_succ_le fun k => ?_
  change G (k + 1) - (m - (k + 1)) ≤ G k - (m - k)
  have h1 : G (k + 1) ≤ G k := hG (Nat.le_succ k)
  by_cases hk : k < m
  · have := hs k hk
    omega
  · omega

/-- For `i ≤ N`, `∑ k ∈ range N, (i - 1 - k) = i.choose 2`. -/
theorem sum_range_sub_eq_choose {i N : ℕ} (hN : i ≤ N) :
    ∑ k ∈ range N, (i - 1 - k) = i.choose 2 := by
  rw [← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_reflect (fun k => k) i,
    Finset.sum_range_id, Nat.choose_two_right]
  have : ∑ k ∈ Ico i N, (i - 1 - k) = 0 :=
    Finset.sum_eq_zero fun k hk => by simp at hk; omega
  rw [this, add_zero]

/-! ### The two preimages of a V-partition -/

/-- The terms `c, ã₁, ã₂, …` of the top row of the V-partition `y = (c, ã, b̃)`, root included. -/
def vPartitionTopEntry (y : ℕ × Multiset ℕ × Multiset ℕ) (k : ℕ) : ℕ :=
  if k = 0 then y.1 else arrayEntry y.2.1 (k - 1)

/-- The `0`-th term of `vPartitionTopEntry y` is the root `y.1`. -/
@[simp] theorem vPartitionTopEntry_zero (y : ℕ × Multiset ℕ × Multiset ℕ) :
    vPartitionTopEntry y 0 = y.1 := rfl

/-- The `(k + 1)`-th term of `vPartitionTopEntry y` is `arrayEntry y.2.1 k`. -/
@[simp] theorem vPartitionTopEntry_succ (y : ℕ × Multiset ℕ × Multiset ℕ) (k : ℕ) :
    vPartitionTopEntry y (k + 1) = arrayEntry y.2.1 k := by
  simp [vPartitionTopEntry]

/-- The preimage of the first kind of `y = (c, ã, b̃)` under `Γ_i`: the double partition `(a, b̃)`
with `a = (c - (i - 1), ã₁ - (i - 2), …, ã_{i-1} - 0, ã_i, ã_{i+1}, …)`. -/
def gammaPreimageFirst (i : ℕ) (y : ℕ × Multiset ℕ × Multiset ℕ) : Multiset ℕ × Multiset ℕ :=
  (arrayOfTerms (fun k => vPartitionTopEntry y k - (i - 1 - k)) (Multiset.card y.2.1 + i), y.2.2)

/-- The preimage of the second kind of `y = (c, ã, b̃)` under `Γ_i`: the double partition
`(a, (c, b̃₁, b̃₂, …))` with `a = (ã₁ - (i - 1), …, ã_i - 0, ã_{i+1}, …)`. -/
def gammaPreimageSecond (i : ℕ) (y : ℕ × Multiset ℕ × Multiset ℕ) : Multiset ℕ × Multiset ℕ :=
  (arrayOfTerms (fun k => arrayEntry y.2.1 k - (i - 1 - k)) (Multiset.card y.2.1 + i),
    y.1 ::ₘ y.2.2)

/-- The second component of `gammaPreimageFirst i y` is `y.2.2`. -/
@[simp] theorem gammaPreimageFirst_snd (i : ℕ) (y : ℕ × Multiset ℕ × Multiset ℕ) :
    (gammaPreimageFirst i y).2 = y.2.2 := rfl

/-- The second component of `gammaPreimageSecond i y` is `y.1 ::ₘ y.2.2`. -/
@[simp] theorem gammaPreimageSecond_snd (i : ℕ) (y : ℕ × Multiset ℕ × Multiset ℕ) :
    (gammaPreimageSecond i y).2 = y.1 ::ₘ y.2.2 := rfl

section Preimages

variable {n i : ℕ} {y : ℕ × Multiset ℕ × Multiset ℕ}

/-- For a V-partition `y = (c, ã, b̃)`, the sequence `c, ã₁, ã₂, …` is antitone. -/
theorem antitone_vPartitionTopEntry (hy : y ∈ vPartitions n) : Antitone (vPartitionTopEntry y) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rcases k with _ | k
  · simpa [vPartitionTopEntry] using
      arrayEntry_le_of_forall_le (fun a ha => ((mem_vPartitions.mp hy).1 a ha).2) 0
  · simpa [vPartitionTopEntry] using antitone_arrayEntry y.2.1 (Nat.le_succ k)

/-- For `y = (c, ã, b̃)` in `vPartitionsStrict n (i - 1)`, `c > ã₁ > ⋯ > ã_{i-1}`. -/
theorem vPartitionTopEntry_succ_lt (hy : y ∈ vPartitionsStrict n (i - 1)) :
    ∀ k < i - 1, vPartitionTopEntry y (k + 1) < vPartitionTopEntry y k := by
  intro k hk
  have := (mem_filter.mp hy).2 k hk
  simp only [vPartitionTopEntry, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  exact this

/-- For `y = (c, ã, b̃)` in `vPartitionsStrict n i`, `ã₁ > ã₂ > ⋯ > ã_i`. -/
theorem arrayEntry_succ_lt_of_mem_vPartitionsStrict (hy : y ∈ vPartitionsStrict n i) :
    ∀ k < i - 1, arrayEntry y.2.1 (k + 1) < arrayEntry y.2.1 k := by
  intro k hk
  have := (mem_filter.mp hy).2 (k + 1) (by omega)
  simpa using this

/-- For `i ≥ 1` and `y = (c, ã, b̃)` in `vPartitionsStrict n i`, `ã₁ < c`. -/
theorem arrayEntry_zero_lt_of_mem_vPartitionsStrict (hi : 1 ≤ i) (hy : y ∈ vPartitionsStrict n i) :
    arrayEntry y.2.1 0 < y.1 := by
  simpa using (mem_filter.mp hy).2 0 (by omega)

/-- The `k`-th term of the first component of `gammaPreimageFirst i y` is
`vPartitionTopEntry y k - (i - 1 - k)`. -/
theorem arrayEntry_gammaPreimageFirst (hi : 1 ≤ i) (hy : y ∈ vPartitionsStrict n (i - 1))
    (k : ℕ) : arrayEntry (gammaPreimageFirst i y).1 k = vPartitionTopEntry y k - (i - 1 - k) := by
  refine arrayEntry_arrayOfTerms
    (antitone_sub_of_strictAnti (antitone_vPartitionTopEntry (mem_filter.mp hy).1)
      (vPartitionTopEntry_succ_lt hy)) (fun k hk => ?_) k
  have : vPartitionTopEntry y k = 0 := by
    rw [vPartitionTopEntry, if_neg (by omega)]
    exact arrayEntry_eq_zero_of_card_le (by omega)
  omega

/-- The `k`-th entry of `gammaList i` of the first component of `gammaPreimageFirst i y` is
`vPartitionTopEntry y k`. -/
theorem getD_gammaList_gammaPreimageFirst (hi : 1 ≤ i) (hy : y ∈ vPartitionsStrict n (i - 1))
    (k : ℕ) : (gammaList i (gammaPreimageFirst i y).1).getD k 0 = vPartitionTopEntry y k := by
  rw [getD_gammaList, arrayEntry_gammaPreimageFirst hi hy]
  have := sub_le_of_strictAnti (vPartitionTopEntry_succ_lt hy) k
  omega

/-- The `k`-th term of the first component of `gammaPreimageSecond i y` is
`arrayEntry y.2.1 k - (i - 1 - k)`. -/
theorem arrayEntry_gammaPreimageSecond (hy : y ∈ vPartitionsStrict n i)
    (k : ℕ) : arrayEntry (gammaPreimageSecond i y).1 k = arrayEntry y.2.1 k - (i - 1 - k) := by
  refine arrayEntry_arrayOfTerms
    (antitone_sub_of_strictAnti (antitone_arrayEntry _)
      (arrayEntry_succ_lt_of_mem_vPartitionsStrict hy))
    (fun k hk => ?_) k
  have : arrayEntry y.2.1 k = 0 := arrayEntry_eq_zero_of_card_le (by omega)
  omega

/-- The `k`-th entry of `gammaList i` of the first component of `gammaPreimageSecond i y` is
`arrayEntry y.2.1 k`. -/
theorem getD_gammaList_gammaPreimageSecond (hy : y ∈ vPartitionsStrict n i)
    (k : ℕ) : (gammaList i (gammaPreimageSecond i y).1).getD k 0 = arrayEntry y.2.1 k := by
  rw [getD_gammaList, arrayEntry_gammaPreimageSecond hy]
  have := sub_le_of_strictAnti (arrayEntry_succ_lt_of_mem_vPartitionsStrict hy) k
  omega

/-- For `i ≥ 1` and `y ∈ vPartitionsStrict n (i - 1)`, the preimage of the first kind
`gammaPreimageFirst i y` is a double partition of `n - i.choose 2`. -/
theorem gammaPreimageFirst_mem_doublePartitions (hi : 1 ≤ i)
    (hy : y ∈ vPartitionsStrict n (i - 1)) :
    gammaPreimageFirst i y ∈ doublePartitions (n - i.choose 2) := by
  have hV := mem_vPartitions.mp (mem_filter.mp hy).1
  refine mem_doublePartitions.mpr ⟨fun a ha => pos_of_mem_arrayOfTerms ha,
    fun b hb => (hV.2.1 b hb).1, ?_⟩
  have hle := sub_le_of_strictAnti (vPartitionTopEntry_succ_lt hy)
  have hN : i ≤ Multiset.card y.2.1 + i := by omega
  have hG : ∑ k ∈ range (Multiset.card y.2.1 + i), vPartitionTopEntry y k = y.1 + y.2.1.sum := by
    rw [show Multiset.card y.2.1 + i = (Multiset.card y.2.1 + i - 1) + 1 by omega,
      sum_range_succ', ← sum_range_arrayEntry (s := y.2.1) (L := Multiset.card y.2.1 + i - 1)
        (by omega)]
    simp [vPartitionTopEntry, add_comm]
  have hC : i.choose 2 ≤ ∑ k ∈ range (Multiset.card y.2.1 + i), vPartitionTopEntry y k := by
    rw [← sum_range_sub_eq_choose hN]
    exact sum_le_sum fun k _ => hle k
  simp only [gammaPreimageFirst]
  rw [sum_arrayOfTerms, sum_tsub_distrib _ (fun k _ => hle k), sum_range_sub_eq_choose hN]
  omega

/-- For `i ≥ 1` and `y ∈ vPartitionsStrict n i`, the preimage of the second kind
`gammaPreimageSecond i y` is a double partition of `n - i.choose 2`. -/
theorem gammaPreimageSecond_mem_doublePartitions (hi : 1 ≤ i)
    (hy : y ∈ vPartitionsStrict n i) :
    gammaPreimageSecond i y ∈ doublePartitions (n - i.choose 2) := by
  have hV := mem_vPartitions.mp (mem_filter.mp hy).1
  have h0 := arrayEntry_zero_lt_of_mem_vPartitionsStrict hi hy
  refine mem_doublePartitions.mpr ⟨fun a ha => pos_of_mem_arrayOfTerms ha, fun b hb => ?_, ?_⟩
  · rcases Multiset.mem_cons.mp hb with rfl | hb
    · omega
    · exact (hV.2.1 b hb).1
  have hle := sub_le_of_strictAnti (arrayEntry_succ_lt_of_mem_vPartitionsStrict hy)
  have hN : i ≤ Multiset.card y.2.1 + i := by omega
  have hG : ∑ k ∈ range (Multiset.card y.2.1 + i), arrayEntry y.2.1 k = y.2.1.sum :=
    sum_range_arrayEntry (by omega)
  have hC : i.choose 2 ≤ ∑ k ∈ range (Multiset.card y.2.1 + i), arrayEntry y.2.1 k := by
    rw [← sum_range_sub_eq_choose hN]
    exact sum_le_sum fun k _ => hle k
  simp only [gammaPreimageSecond]
  rw [sum_arrayOfTerms, sum_tsub_distrib _ (fun k _ => hle k), sum_range_sub_eq_choose hN,
    Multiset.sum_cons]
  omega

/-- For `i ≥ 1` and `y ∈ vPartitionsStrict n (i - 1)`, `Γ_i` maps `gammaPreimageFirst i y` to
`y`. -/
theorem gammaMap_gammaPreimageFirst (hi : 1 ≤ i) (hy : y ∈ vPartitionsStrict n (i - 1)) :
    gammaMap i (gammaPreimageFirst i y) = y := by
  have hV := mem_vPartitions.mp (mem_filter.mp hy).1
  rw [gammaMap_eq, List.headD_eq_getD, if_pos]
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · rw [getD_gammaList_gammaPreimageFirst hi hy]
      simp [vPartitionTopEntry]
    · refine eq_of_arrayEntry_eq (fun z hz => ?_) (fun z hz => (hV.1 z hz).1) fun k => ?_
      · simp only [Multiset.mem_coe, List.mem_filter] at hz
        simpa using hz.2
      · rw [arrayEntry_coe_filter_pos ((pairwise_gammaList _ _).sublist (List.tail_sublist _)),
          getD_tail, getD_gammaList_gammaPreimageFirst hi hy]
        simp [vPartitionTopEntry]
  · rw [getD_gammaList_gammaPreimageFirst hi hy]
    simpa [vPartitionTopEntry, gammaPreimageFirst] using
      arrayEntry_le_of_forall_le (fun b hb => (hV.2.1 b hb).2) 0

/-- For `i ≥ 1` and `y ∈ vPartitionsStrict n i`, `Γ_i` maps `gammaPreimageSecond i y` to `y`. -/
theorem gammaMap_gammaPreimageSecond (hi : 1 ≤ i) (hy : y ∈ vPartitionsStrict n i) :
    gammaMap i (gammaPreimageSecond i y) = y := by
  have hV := mem_vPartitions.mp (mem_filter.mp hy).1
  have h0 := arrayEntry_zero_lt_of_mem_vPartitionsStrict hi hy
  have hsort : (y.1 ::ₘ y.2.2).sort (· ≥ ·) = y.1 :: y.2.2.sort (· ≥ ·) :=
    Multiset.sort_cons _ _ _ fun b hb => (hV.2.1 b hb).2
  have hb0 : arrayEntry (gammaPreimageSecond i y).2 0 = y.1 := by
    simp [gammaPreimageSecond, arrayEntry, hsort]
  rw [gammaMap_eq, List.headD_eq_getD,
    if_neg (by rw [hb0, getD_gammaList_gammaPreimageSecond hy]; omega)]
  refine Prod.ext hb0 (Prod.ext ?_ ?_)
  · refine eq_of_arrayEntry_eq (fun z hz => ?_) (fun z hz => (hV.1 z hz).1) fun k => ?_
    · simp only [Multiset.mem_coe, List.mem_filter] at hz
      simpa using hz.2
    · rw [arrayEntry_coe_filter_pos (pairwise_gammaList _ _),
        getD_gammaList_gammaPreimageSecond hy]
  · simp [gammaPreimageSecond, hsort, Multiset.sort_eq]

/-- The preimages of the first and second kind of `y` are distinct. -/
theorem gammaPreimageFirst_ne_gammaPreimageSecond (i : ℕ) (y : ℕ × Multiset ℕ × Multiset ℕ) :
    gammaPreimageFirst i y ≠ gammaPreimageSecond i y := by
  intro h
  have := congrArg (fun p => Multiset.card p.2) h
  simp [gammaPreimageFirst, gammaPreimageSecond] at this

/-- For `i ≥ 1` and `y ∈ vPartitionsStrict n (i - 1)`, a double partition `x` with
`gammaMap i x = y` is either `gammaPreimageFirst i y`, or `gammaPreimageSecond i y` with moreover
`y ∈ vPartitionsStrict n i`. -/
theorem eq_gammaPreimage_of_gammaMap_eq (hi : 1 ≤ i) (hy : y ∈ vPartitionsStrict n (i - 1))
    {m : ℕ} {x : Multiset ℕ × Multiset ℕ} (hx : x ∈ doublePartitions m)
    (h : gammaMap i x = y) :
    x = gammaPreimageFirst i y ∨ (y ∈ vPartitionsStrict n i ∧ x = gammaPreimageSecond i y) := by
  obtain ⟨hpa, -, -⟩ := mem_doublePartitions.mp hx
  obtain ⟨a, b⟩ := x
  rw [gammaMap_eq, List.headD_eq_getD] at h
  dsimp only at h hpa
  split_ifs at h with hc
  · left
    subst h
    refine Prod.ext ?_ rfl
    refine eq_of_arrayEntry_eq hpa (fun z hz => pos_of_mem_arrayOfTerms hz) fun k => ?_
    dsimp only
    rw [arrayEntry_gammaPreimageFirst hi hy]
    have : vPartitionTopEntry ((gammaList i a).getD 0 0,
        (((gammaList i a).tail.filter (0 < ·) : List ℕ) : Multiset ℕ), b) k =
        arrayEntry a k + (i - 1 - k) := by
      rcases k with _ | k
      · rw [vPartitionTopEntry, if_pos rfl, getD_gammaList]
      · simp only [vPartitionTopEntry, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
        rw [arrayEntry_coe_filter_pos ((pairwise_gammaList _ _).sublist (List.tail_sublist _)),
          getD_tail, getD_gammaList]
    omega
  · right
    subst h
    rw [getD_gammaList] at hc
    have hV : (arrayEntry b 0, (((gammaList i a).filter (0 < ·) : List ℕ) : Multiset ℕ),
        (((b.sort (· ≥ ·)).tail : List ℕ) : Multiset ℕ)) ∈ vPartitionsStrict n i := by
      refine mem_filter.mpr ⟨(mem_filter.mp hy).1, fun k hk => ?_⟩
      simp only
      rw [arrayEntry_coe_filter_pos (pairwise_gammaList _ _), getD_gammaList]
      split_ifs with hk0
      · subst hk0
        omega
      · rw [arrayEntry_coe_filter_pos (pairwise_gammaList _ _), getD_gammaList]
        have := antitone_arrayEntry a (Nat.sub_le k 1)
        omega
    refine ⟨hV, Prod.ext ?_ ?_⟩
    · refine eq_of_arrayEntry_eq hpa (fun z hz => pos_of_mem_arrayOfTerms hz) fun k => ?_
      rw [arrayEntry_gammaPreimageSecond hV]
      simp only
      rw [arrayEntry_coe_filter_pos (pairwise_gammaList _ _), getD_gammaList]
      omega
    · have hne : b.sort (· ≥ ·) ≠ [] := by
        intro h0
        apply hc
        simp [arrayEntry, h0]
      change b = arrayEntry b 0 ::ₘ (((b.sort (· ≥ ·)).tail : List ℕ) : Multiset ℕ)
      conv_lhs => rw [← Multiset.sort_eq b (· ≥ ·)]
      exact coe_eq_cons_tail hne

end Preimages

end EnumerativeCombinatorics
