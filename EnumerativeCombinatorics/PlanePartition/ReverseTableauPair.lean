/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PlanePartition.Basic
public import EnumerativeCombinatorics.Partition.DurfeeSquare
public import EnumerativeCombinatorics.YoungTableau.PartitionYoungDiagram

/-!
# Merging two reverse SSYT into a plane partition (proof of Theorem 7.20.1)

Section 7.20 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 366-370:

* the shifted Ferrers diagram of a partition with distinct parts and the merged partition
  `ρ(λ, μ)` of two such partitions with the same number `k` of parts; `(λ, μ) ↦ ρ(λ, μ)` is a
  bijection onto the partitions of rank `k`, and `|ρ| = |λ| + |μ| - ℓ(λ)` (pp. 366-367);
* the arrays `π(P, Q)` and `π′(P, Q)` of a pair of reverse SSYT of the same shape, which are plane
  partitions (p. 367);
* `(P, Q) ↦ π′(P, Q)` is a bijection onto all plane partitions, with the statistics (7.98)
  (p. 368), and `π′(P, Q)` is symmetric iff `P = Q` (p. 370).

## Implementation notes

The book's reverse SSYT have positive entries; the shared `SkewReverseTableau lam ⊥` has entries in
`ℕ`, and the book's entry is the Lean entry plus one (`SkewReverseTableau.bookEntry`). The array
`π′(P, Q)` is a function `ℕ × ℕ → ℕ`; that it is a plane partition is a lemma.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

noncomputable section

/-! ### Merging partitions with distinct parts (pp. 366-367) -/

/-- The shifted Ferrers diagram of a partition `λ` (p. 366): the Ferrers diagram with row `i`
indented `i - 1` places, i.e. the cells `(i, j)` with `i ≤ j < i + λ_i`. In `0`-based coordinates
it is `{(i, j) | i ≤ j ∧ j - i < λ_{i+1}}`. It is used for `λ` with distinct parts. -/
@[enumerative_combinatorics "def_7_20_p366_shifted_diagram"]
def shiftedDiagram {n : ℕ} (l : Nat.Partition n) : Set (ℕ × ℕ) :=
  {u | u.1 ≤ u.2 ∧ u.2 - u.1 < partitionPart l u.1}

/-- The merged diagram of `λ` and `μ` (p. 367): the shifted diagram of `λ` and the transposed
shifted diagram of `μ`, with their main diagonals identified. In `0`-based coordinates it is
`{(i, j) | i ≤ j ∧ j - i < λ_{i+1}} ∪ {(i, j) | j ≤ i ∧ i - j < μ_{j+1}}`. -/
@[enumerative_combinatorics "def_7_20_p367_merge"]
def mergedDiagram {a b : ℕ} (l : Nat.Partition a) (m : Nat.Partition b) : Set (ℕ × ℕ) :=
  shiftedDiagram l ∪ Prod.swap ⁻¹' shiftedDiagram m

/-- The partition `ρ(λ, μ)` (p. 367) of two partitions `λ`, `μ` with distinct parts and the same
number of parts: the partition whose Ferrers diagram is `mergedDiagram λ μ`. It is defined by its
row lengths: row `i` (`0`-based) has the `j < |λ| + |μ|` with `(i, j)` in the merged diagram, for
the rows `i < |λ| + |μ|` (for such `λ`, `μ` every cell of the merged diagram lies in
`[0, |λ| + |μ|)²`; that this is the merged diagram is
`mem_youngDiagramOf_mergePartition_iff`). Example: `ρ(532, 631) = 544211`. -/
@[enumerative_combinatorics "def_7_20_p367_merge"]
def mergePartition {a b : ℕ} (l : Nat.Partition a) (m : Nat.Partition b) :
    Σ n, Nat.Partition n :=
  partitionOfParts
    (((Multiset.range (a + b)).map fun i =>
      ((range (a + b)).filter fun j =>
        (i ≤ j ∧ j - i < partitionPart l i) ∨ (j ≤ i ∧ i - j < partitionPart m j)).card).filter
      (0 < ·))
    fun _ hx => (Multiset.mem_filter.1 hx).2

/-- A downward closed predicate on `ℕ` holding only below `K` holds exactly below the number of
`j < K` satisfying it. -/
theorem iff_lt_card_filter_range_of_downward_closed (P : ℕ → Prop) [DecidablePred P] (K : ℕ)
    (hd : ∀ j j', j' ≤ j → P j → P j') (hK : ∀ j, P j → j < K) (j : ℕ) :
    P j ↔ j < ((range K).filter P).card := by
  constructor
  · intro hj
    have hsub : range (j + 1) ⊆ (range K).filter P := fun x hx => by
      rw [mem_range] at hx
      have hx' : P x := hd j x (by omega) hj
      exact mem_filter.2 ⟨mem_range.2 (hK x hx'), hx'⟩
    simpa using card_le_card hsub
  · intro hj
    by_contra hPj
    have hsub : (range K).filter P ⊆ range j := fun x hx => by
      rw [mem_filter] at hx
      rw [mem_range]
      by_contra hxj
      exact hPj (hd x j (by omega) hx.2)
    have := card_le_card hsub
    rw [card_range] at this
    omega

/-- `λ_{t+1} > 0` iff `λ` has more than `t` parts. -/
theorem partitionPart_pos_iff {n : ℕ} (l : Nat.Partition n) (t : ℕ) :
    0 < partitionPart l t ↔ t < l.parts.card := by
  rw [← lt_card_filter_parts_iff, card_filter_zero_lt_parts]

/-- For distinct parts, `λ_{j+1} ≥ λ_{i+1} + (i - j)` when `j ≤ i` and `λ_{i+1} > 0`. -/
private theorem add_sub_le_partitionPart {n : ℕ} {l : Nat.Partition n} (hl : l.parts.Nodup)
    {i j : ℕ} (hij : j ≤ i) (hi : 0 < partitionPart l i) :
    partitionPart l i + (i - j) ≤ partitionPart l j := by
  -- The parts of a partition with distinct parts strictly decrease.
  have hlt : ∀ t, 0 < partitionPart l (t + 1) → partitionPart l (t + 1) < partitionPart l t := by
    intro t ht
    rw [← lt_card_filter_parts_iff]
    have h1 : t + 1 < (l.parts.filter (partitionPart l (t + 1) - 1 < ·)).card :=
      (lt_card_filter_parts_iff l (t + 1) _).2 (by omega)
    rw [Multiset.filter_congr (q := (partitionPart l (t + 1) ≤ ·)) fun x _ => by omega] at h1
    have h2 := card_filter_le_eq_count_add l.parts (partitionPart l (t + 1))
    have h3 := Multiset.nodup_iff_count_le_one.1 hl (partitionPart l (t + 1))
    omega
  induction i, hij using Nat.le_induction with
  | base => simp
  | succ i hji ih =>
    have h1 := hlt i hi
    have h2 := ih (by omega)
    omega

/-- `∑_{t < N} λ_{t+1} = n` once `N ≥ ℓ(λ)`. -/
theorem sum_range_partitionPart_of_card_parts_le {n : ℕ} (l : Nat.Partition n) {N : ℕ}
    (hN : l.parts.card ≤ N) : ∑ t ∈ range N, partitionPart l t = n :=
  sum_partitionPart l fun _ hi => partitionPart_eq_zero l (hN.trans hi)

/-- `i + λ_{i+1} ≤ n` when `λ_{i+1} > 0`. -/
theorem add_partitionPart_le_of_pos {n : ℕ} (l : Nat.Partition n) {i : ℕ}
    (hi : 0 < partitionPart l i) : i + partitionPart l i ≤ n := by
  have hcard := (partitionPart_pos_iff l i).1 hi
  have h1 : ∑ t ∈ range (i + 1), partitionPart l t ≤ n :=
    (sum_le_sum_of_subset (range_subset_range.2 hcard)).trans
      (sum_range_partitionPart_of_card_parts_le l le_rfl).le
  have h2 : i ≤ ∑ t ∈ range i, partitionPart l t := by
    calc i = ∑ _t ∈ range i, 1 := by simp
      _ ≤ _ := sum_le_sum fun t ht =>
        hi.trans_le (antitone_partitionPart l (mem_range.1 ht).le)
  rw [sum_range_succ] at h1
  omega

/-- A partition is determined by its parts `λ_1, λ_2, …`. -/
theorem sigma_partition_eq_of_partitionPart_eq {x y : Σ n, Nat.Partition n}
    (h : ∀ i, partitionPart x.2 i = partitionPart y.2 i) : x = y := by
  obtain ⟨n, p⟩ := x
  obtain ⟨n', p'⟩ := y
  have hparts : p.parts = p'.parts :=
    multiset_eq_of_card_filter_lt (fun x hx => p.parts_pos hx) (fun x hx => p'.parts_pos hx)
      fun t => eq_of_forall_lt_iff fun c => by
        rw [lt_card_filter_parts_iff, lt_card_filter_parts_iff, h c]
  have hn : n = n' := by rw [← p.parts_sum, ← p'.parts_sum, hparts]
  subst hn
  rw [Nat.Partition.ext hparts]

/-- The partition with parts `r 0, r 1, …` for a decreasing `r` vanishing from `N` on. -/
private theorem partitionPart_partitionOfParts_filter {r : ℕ → ℕ} (hr : Antitone r) {N : ℕ}
    (hN : ∀ i, N ≤ i → r i = 0)
    (hs : ∀ x ∈ ((Multiset.range N).map r).filter (0 < ·), 0 < x) (t : ℕ) :
    partitionPart (partitionOfParts _ hs).2 t = r t := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← lt_card_filter_parts_iff]
  have hfilter : (partitionOfParts _ hs).2.parts.filter (j < ·) =
      ((Multiset.range N).filter fun i => j < r i).map r := by
    change (((Multiset.range N).map r).filter (0 < ·)).filter (j < ·) = _
    rw [Multiset.filter_filter, Multiset.filter_congr (q := (j < ·)) fun x _ => by omega,
      Multiset.filter_map]
    rfl
  rw [hfilter, Multiset.card_map]
  exact (iff_lt_card_filter_range_of_downward_closed (fun i => j < r i) N
    (fun i i' h hi => hi.trans_le (hr h))
    (fun i hi => by
      by_contra h
      rw [hN i (by omega)] at hi
      omega) t).symm

/-- The rank of `ν` is `k` iff the diagonal cells of `ν` are the `(i, i)` with `i < k`. -/
theorem partitionRank_eq_iff_forall_lt_partitionPart_iff {n : ℕ} (ν : n.Partition) (k : ℕ) :
    partitionRank ν = k ↔ ∀ i, (i < partitionPart ν i ↔ i < k) := by
  have hmono : ∀ i j, i ≤ j → j < partitionPart ν j → i < partitionPart ν i :=
    fun i j hij h => by
      have := antitone_partitionPart ν hij
      omega
  unfold partitionRank
  rw [Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨-, hk, hgt⟩ i
    constructor
    · intro hi
      by_contra hik
      have := partitionPart_le ν i
      exact hgt (n := i + 1) (by omega) (by omega) (by rwa [Nat.add_sub_cancel])
    · intro hik
      have := hk (by omega)
      exact hmono i (k - 1) (by omega) (by omega)
  · intro h
    refine ⟨?_, fun hk => ?_, fun j hkj _ hj => ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · omega
      · have := (h (k - 1)).2 (by omega)
        have := partitionPart_le ν (k - 1)
        omega
    · have := (h (k - 1)).2 (by omega)
      omega
    · have := (h (j - 1)).1 (by omega)
      omega

/-- Every cell of the merged diagram lies in `[0, |λ| + |μ|)²`. -/
private theorem merge_lt {a b : ℕ} (l : Nat.Partition a) (m : Nat.Partition b) {i j : ℕ}
    (h : (i ≤ j ∧ j - i < partitionPart l i) ∨ (j ≤ i ∧ i - j < partitionPart m j)) :
    i < a + b ∧ j < a + b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := add_partitionPart_le_of_pos l (i := i) (by omega)
    omega
  · have := add_partitionPart_le_of_pos m (i := j) (by omega)
    omega

/-- Each row of the merged diagram is an initial segment of `ℕ`. -/
private theorem merge_down {a b : ℕ} {l : Nat.Partition a} {m : Nat.Partition b}
    (hm : m.parts.Nodup) (hlm : l.parts.card = m.parts.card) {i j j' : ℕ} (hj : j' ≤ j)
    (h : (i ≤ j ∧ j - i < partitionPart l i) ∨ (j ≤ i ∧ i - j < partitionPart m j)) :
    (i ≤ j' ∧ j' - i < partitionPart l i) ∨ (j' ≤ i ∧ i - j' < partitionPart m j') := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hij : i ≤ j'
    · exact Or.inl ⟨hij, by omega⟩
    · have hμ : 0 < partitionPart m i := by
        rw [partitionPart_pos_iff, ← hlm, ← partitionPart_pos_iff]
        omega
      have := add_sub_le_partitionPart hm (j := j') (by omega) hμ
      exact Or.inr ⟨by omega, by omega⟩
  · have := add_sub_le_partitionPart hm hj (by omega)
    exact Or.inr ⟨by omega, by omega⟩

/-- The row length of `ρ(λ, μ)` is the number of cells in that row of the merged diagram. -/
private theorem partitionPart_mergePartition {a b : ℕ} {l : Nat.Partition a}
    {m : Nat.Partition b} (hl : l.parts.Nodup) (hlm : l.parts.card = m.parts.card) (i : ℕ) :
    partitionPart (mergePartition l m).2 i =
      ((range (a + b)).filter fun j =>
        (i ≤ j ∧ j - i < partitionPart l i) ∨ (j ≤ i ∧ i - j < partitionPart m j)).card := by
  unfold mergePartition
  refine partitionPart_partitionOfParts_filter (r := fun i => ((range (a + b)).filter fun j =>
    (i ≤ j ∧ j - i < partitionPart l i) ∨ (j ≤ i ∧ i - j < partitionPart m j)).card) ?_ ?_ _ i
  · refine antitone_nat_of_succ_le fun i => card_le_card fun j hj => ?_
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, (merge_down hl hlm.symm (Nat.le_succ i) hj.2.symm).symm⟩
  · intro i hi
    rw [card_eq_zero, filter_eq_empty_iff]
    intro j _ h
    have := (merge_lt l m h).1
    omega

/-- A cell `(i, j)` is in the merged diagram iff `j < ρ_{i+1}`. -/
private theorem merge_iff_lt_partitionPart {a b : ℕ} {l : Nat.Partition a} {m : Nat.Partition b}
    (hl : l.parts.Nodup) (hm : m.parts.Nodup) (hlm : l.parts.card = m.parts.card) (i j : ℕ) :
    ((i ≤ j ∧ j - i < partitionPart l i) ∨ (j ≤ i ∧ i - j < partitionPart m j)) ↔
      j < partitionPart (mergePartition l m).2 i := by
  rw [partitionPart_mergePartition hl hlm]
  exact iff_lt_card_filter_range_of_downward_closed _ (a + b)
    (fun _ _ hj h => merge_down hm hlm hj h)
    (fun _ h => (merge_lt l m h).2) j

/-- The cells `(i, i + t)` of the merged diagram are those with `t < λ_{i+1}`. -/
private theorem merge_iff_fst {a b : ℕ} {l : Nat.Partition a} {m : Nat.Partition b}
    (hlm : l.parts.card = m.parts.card) (i t : ℕ) :
    ((i ≤ i + t ∧ i + t - i < partitionPart l i) ∨
        (i + t ≤ i ∧ i - (i + t) < partitionPart m (i + t))) ↔ t < partitionPart l i := by
  constructor
  · rintro (⟨-, h⟩ | ⟨h1, h2⟩)
    · omega
    · obtain rfl : t = 0 := by omega
      rw [add_zero] at h2
      rw [partitionPart_pos_iff, hlm, ← partitionPart_pos_iff]
      omega
  · intro h
    exact Or.inl ⟨by omega, by omega⟩

/-- For `λ`, `μ` with distinct parts and the same number of parts, the Ferrers diagram of
`ρ(λ, μ)` is the merged diagram of `λ` and `μ` (p. 367: the definition of `ρ`). -/
@[enumerative_combinatorics "lem_7_20_p367_merge_diagram"]
theorem mem_youngDiagramOf_mergePartition_iff {a b : ℕ} (l : Nat.Partition a)
    (m : Nat.Partition b) (hl : l.parts.Nodup) (hm : m.parts.Nodup)
    (hlm : l.parts.card = m.parts.card) (u : ℕ × ℕ) :
    u ∈ youngDiagramOf (mergePartition l m).2 ↔ u ∈ mergedDiagram l m := by
  rw [mem_youngDiagramOf_iff, ← merge_iff_lt_partitionPart hl hm hlm]
  rfl

/-- A decreasing sequence `f` whose diagonal cells are the `i < k` gives the parts
`f i - i` (`i < k`). -/
private def rowPart (k : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := if i < k then f i - i else 0

/-- From a decreasing `f` with `i < f i ↔ i < k`, a partition with `k` distinct parts
`f i - i` (`i < k`). -/
private theorem exists_partition_rowPart {k : ℕ} {f : ℕ → ℕ} (hf : Antitone f)
    (hfk : ∀ i, i < f i ↔ i < k) :
    ∃ p : Σ n, Nat.Partition n, p.2.parts.Nodup ∧ p.2.parts.card = k ∧
      ∀ i, partitionPart p.2 i = rowPart k f i := by
  have hanti : Antitone (rowPart k f) := antitone_nat_of_succ_le fun i => by
    have h1 : f (i + 1) ≤ f i := hf (Nat.le_succ i)
    unfold rowPart
    split_ifs <;> omega
  have hpos : ∀ i, 0 < rowPart k f i ↔ i < k := fun i => by
    have := hfk i
    unfold rowPart
    split_ifs <;> omega
  have hparts : ∀ i, partitionPart (partitionOfParts (((Multiset.range k).map (rowPart k f)).filter
      (0 < ·)) fun _ hx => (Multiset.mem_filter.1 hx).2).2 i = rowPart k f i :=
    partitionPart_partitionOfParts_filter hanti (N := k) (fun i hi => by
      unfold rowPart
      rw [if_neg (by omega)]) _
  refine ⟨_, ?_, eq_of_forall_lt_iff fun t => by rw [← partitionPart_pos_iff, hparts, hpos],
    hparts⟩
  refine Multiset.Nodup.filter _ (Multiset.Nodup.map_on (fun x hx y hy hxy => ?_)
    (Multiset.nodup_range k))
  rw [Multiset.mem_range] at hx hy
  have hx' := hfk x
  have hy' := hfk y
  unfold rowPart at hxy
  rw [if_pos hx, if_pos hy] at hxy
  rcases lt_trichotomy x y with hxy' | hxy' | hxy'
  · have := hf hxy'.le
    omega
  · exact hxy'
  · have := hf hxy'.le
    omega

/-- The map `(λ, μ) ↦ ρ(λ, μ)` is a bijection from the pairs of partitions with `k` distinct
parts each onto the partitions of rank `k` (p. 367). -/
@[enumerative_combinatorics "lem_7_20_p367_merge_bij"]
theorem mergePartition_bijOn (k : ℕ) :
    Set.BijOn (fun x : (Σ n, Nat.Partition n) × (Σ n, Nat.Partition n) =>
        mergePartition x.1.2 x.2.2)
      {x | x.1.2.parts.Nodup ∧ x.2.2.parts.Nodup ∧ x.1.2.parts.card = k ∧
        x.2.2.parts.card = k}
      {l | partitionRank l.2 = k} := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨hl, hm, hlk, hmk⟩ := hx
    have hlm : x.1.2.parts.card = x.2.2.parts.card := hlk.trans hmk.symm
    change partitionRank (mergePartition x.1.2 x.2.2).2 = k
    rw [partitionRank_eq_iff_forall_lt_partitionPart_iff]
    intro i
    rw [← merge_iff_lt_partitionPart hl hm hlm, ← hlk]
    -- The diagonal cells of the merged diagram are the `(i, i)` with `i < k`.
    have h1 := partitionPart_pos_iff x.1.2 i
    have h2 := partitionPart_pos_iff x.2.2 i
    rw [← hlm] at h2
    simp only [le_refl, Nat.sub_self, true_and]
    tauto
  · obtain ⟨hl, hm, hlk, hmk⟩ := hx
    obtain ⟨hl', hm', hlk', hmk'⟩ := hy
    have hlm : x.1.2.parts.card = x.2.2.parts.card := hlk.trans hmk.symm
    have hlm' : y.1.2.parts.card = y.2.2.parts.card := hlk'.trans hmk'.symm
    have hcell : ∀ i j, ((i ≤ j ∧ j - i < partitionPart x.1.2 i) ∨
        (j ≤ i ∧ i - j < partitionPart x.2.2 j)) ↔
        ((i ≤ j ∧ j - i < partitionPart y.1.2 i) ∨ (j ≤ i ∧ i - j < partitionPart y.2.2 j)) :=
      fun i j => by
        rw [merge_iff_lt_partitionPart hl hm hlm, merge_iff_lt_partitionPart hl' hm' hlm']
        exact iff_of_eq (congrArg (fun p : Σ n, Nat.Partition n => j < partitionPart p.2 i) hxy)
    refine Prod.ext
      (sigma_partition_eq_of_partitionPart_eq fun i => eq_of_forall_lt_iff fun t => ?_)
      (sigma_partition_eq_of_partitionPart_eq fun j => eq_of_forall_lt_iff fun t => ?_)
    · rw [← merge_iff_fst hlm, ← merge_iff_fst hlm', hcell]
    · rw [← merge_iff_fst (l := x.2.2) (m := x.1.2) hlm.symm j t,
        ← merge_iff_fst (l := y.2.2) (m := y.1.2) hlm'.symm j t, or_comm, hcell, or_comm]
  · have hy' : partitionRank y.2 = k := hy
    rw [partitionRank_eq_iff_forall_lt_partitionPart_iff] at hy'
    have hconj : ∀ t j, t < partitionPart y.2 j ↔ j < partitionPart (partitionConjugate y.2) t :=
      lt_partitionPart_iff_lt_partitionPart_partitionConjugate y.2
    have hy'' : ∀ j, j < partitionPart (partitionConjugate y.2) j ↔ j < k := fun j => by
      rw [← hconj, hy']
    obtain ⟨p, hp, hpk, hpart⟩ := exists_partition_rowPart (antitone_partitionPart y.2) hy'
    obtain ⟨q, hq, hqk, hqart⟩ :=
      exists_partition_rowPart (antitone_partitionPart (partitionConjugate y.2)) hy''
    refine ⟨(p, q), ⟨hp, hq, hpk, hqk⟩, ?_⟩
    have hpq : p.2.parts.card = q.2.parts.card := hpk.trans hqk.symm
    refine sigma_partition_eq_of_partitionPart_eq fun i => eq_of_forall_lt_iff fun t => ?_
    change t < partitionPart (mergePartition p.2 q.2).2 i ↔ _
    rw [← merge_iff_lt_partitionPart hp hq hpq, hpart, hqart]
    have hdi := hy' i
    have hdt := hy'' t
    have hci := hconj i i
    have hti := hconj t i
    unfold rowPart
    rcases lt_trichotomy i t with hit | rfl | hit
    · have : ¬ (t ≤ i) := by omega
      simp only [this, false_and, or_false]
      split_ifs with hik <;> omega
    · simp only [le_refl, Nat.sub_self, true_and]
      split_ifs <;> omega
    · have : ¬ (i ≤ t) := by omega
      simp only [this, false_and, false_or]
      split_ifs with htk <;> omega

/-- `#{x < N : c ≤ x < c + v} = v` when `c + v ≤ N` or `v = 0`. -/
theorem card_filter_range_le_and_sub_lt {N c v : ℕ} (h : 0 < v → c + v ≤ N) :
    ((range N).filter fun x => c ≤ x ∧ x - c < v).card = v := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · have hset : ((range N).filter fun x => c ≤ x ∧ x - c < v) = Ico c (c + v) := by
      ext x
      simp only [mem_filter, mem_range, mem_Ico]
      have := h hv
      omega
    rw [hset, Nat.card_Ico]
    omega

/-- `|ρ(λ, μ)| = |λ| + |μ| - ℓ(λ)` for `λ`, `μ` with distinct parts and the same number of parts
(p. 367). -/
@[enumerative_combinatorics "lem_7_20_p367_merge_size"]
theorem mergePartition_size {a b : ℕ} (l : Nat.Partition a) (m : Nat.Partition b)
    (hl : l.parts.Nodup) (hm : m.parts.Nodup) (hlm : l.parts.card = m.parts.card) :
    (mergePartition l m).1 = a + b - l.parts.card := by
  -- Distinctness of the parts is not needed.
  have _ := hl
  have _ := hm
  set N := a + b with hN
  set k := l.parts.card with hk
  have hka : k ≤ a := card_parts_le l
  have hkb : m.parts.card ≤ b := card_parts_le m
  change (((Multiset.range N).map fun i => ((range N).filter fun j =>
      (i ≤ j ∧ j - i < partitionPart l i) ∨ (j ≤ i ∧ i - j < partitionPart m j)).card).filter
      (0 < ·)).sum = N - k
  have hpos : ∀ s : Multiset ℕ, (s.filter (0 < ·)).sum = s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.filter_cons]
      split_ifs with h
      · simp [ih]
      · simp [ih, show a = 0 by omega]
  rw [hpos]
  change ∑ i ∈ range N, ((range N).filter fun j =>
      (i ≤ j ∧ j - i < partitionPart l i) ∨ (j ≤ i ∧ i - j < partitionPart m j)).card = N - k
  -- the cells of the shifted diagram of `λ`
  have hA : ∑ i ∈ range N, ((range N).filter fun j =>
      i ≤ j ∧ j - i < partitionPart l i).card = a := by
    refine (sum_congr rfl fun i _ => ?_).trans
      (sum_range_partitionPart_of_card_parts_le l (N := N) (by omega))
    exact card_filter_range_le_and_sub_lt fun h =>
      (add_partitionPart_le_of_pos l h).trans (by omega)
  -- the cells of the transposed shifted diagram of `μ`
  have hB : ∑ i ∈ range N, ((range N).filter fun j =>
      j ≤ i ∧ i - j < partitionPart m j).card = b := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine (sum_congr rfl fun j _ => ?_).trans
      (sum_range_partitionPart_of_card_parts_le m (N := N) (by omega))
    rw [← card_filter]
    exact card_filter_range_le_and_sub_lt fun h =>
      (add_partitionPart_le_of_pos m h).trans (by omega)
  -- the diagonal cells, common to both
  have hAB : ∑ i ∈ range N, ((range N).filter fun j =>
      (i ≤ j ∧ j - i < partitionPart l i) ∧ (j ≤ i ∧ i - j < partitionPart m j)).card = k := by
    have hrow : ∀ i ∈ range N, ((range N).filter fun j =>
        (i ≤ j ∧ j - i < partitionPart l i) ∧ (j ≤ i ∧ i - j < partitionPart m j)).card =
        if i < k then 1 else 0 := by
      intro i hi
      rw [mem_range] at hi
      rw [filter_congr (q := fun j => j = i ∧ i < k) fun j _ => ?_]
      · split_ifs with hik
        · rw [card_eq_one]
          refine ⟨i, ?_⟩
          ext j
          simp only [mem_filter, mem_range, mem_singleton]
          omega
        · rw [card_eq_zero, filter_eq_empty_iff]
          intro j _ h
          omega
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, -⟩
        obtain rfl : j = i := le_antisymm h3 h1
        exact ⟨rfl, by rw [hk, ← partitionPart_pos_iff]; omega⟩
      · rintro ⟨rfl, h⟩
        have h1 := (partitionPart_pos_iff l j).2 h
        have h2 := (partitionPart_pos_iff m j).2 (hlm ▸ h)
        exact ⟨⟨le_rfl, by omega⟩, le_rfl, by omega⟩
    rw [sum_congr rfl hrow, sum_boole, Nat.cast_id,
      show (range N).filter (· < k) = range k by ext; simp only [mem_filter, mem_range]; omega,
      card_range]
  have hsplit : ∀ i ∈ range N,
      ((range N).filter fun j =>
        (i ≤ j ∧ j - i < partitionPart l i) ∨ (j ≤ i ∧ i - j < partitionPart m j)).card +
      ((range N).filter fun j =>
        (i ≤ j ∧ j - i < partitionPart l i) ∧ (j ≤ i ∧ i - j < partitionPart m j)).card =
      ((range N).filter fun j => i ≤ j ∧ j - i < partitionPart l i).card +
      ((range N).filter fun j => j ≤ i ∧ i - j < partitionPart m j).card := by
    intro i _
    have := card_union_add_card_inter ((range N).filter fun j => i ≤ j ∧ j - i < partitionPart l i)
      ((range N).filter fun j => j ≤ i ∧ i - j < partitionPart m j)
    rw [← filter_or, ← filter_and] at this
    exact this
  have := sum_congr rfl hsplit
  rw [sum_add_distrib, sum_add_distrib, hA, hB, hAB] at this
  omega

/-! ### The plane partitions `π(P, Q)` and `π′(P, Q)` (pp. 367-368)

The book's reverse SSYT have positive entries; a `SkewReverseTableau lam ⊥` has entries in `ℕ`.
The book's `P` is read as a Lean tableau `P` with the book's entry in cell `(i, j)` equal to
`P.entry i j + 1` (`bookEntry`); this is a bijection between the two kinds of tableaux of shape
`λ`. So the book's `|P|` is `∑_{u ∈ λ} (P.entry u + 1)` and `max(P) = P_{11}` is
`P.bookEntry 0 0` (`0` for the empty shape). -/

/-- The book's array of a reverse SSYT `P` (p. 314, with positive entries): `P.entry i j + 1` on
the shape `λ` and `0` outside it. Its value at `(0, 0)` is `max(P) = P_{11}` (p. 368). -/
@[enumerative_combinatorics "def_7_20_p367_pi_PQ"]
def SkewReverseTableau.bookEntry {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥)
    (i j : ℕ) : ℕ :=
  if (i, j) ∈ lam then P.entry i j + 1 else 0

/-- The `c`-th column (`0`-based) of an array `p` on a shape `λ`, with entries shifted by one,
as a partition: its parts are `p i c + 1` for the cells `(i, c)` of `λ`. For `p = P.entry`, a
reverse SSYT, these are the book's entries of the column, a partition with distinct parts
(p. 367: `λ^{c+1}`). -/
@[enumerative_combinatorics "def_7_20_p367_pi_PQ"]
def columnPartition (lam : YoungDiagram) (p : ℕ → ℕ → ℕ) (c : ℕ) : Σ n, Nat.Partition n :=
  partitionOfParts ((lam.cells.filter fun u => u.2 = c).val.map fun u => p u.1 c + 1)
    fun _ hx => by
      obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 hx
      exact Nat.succ_pos _

/-- The array `π(P, Q)` of two reverse SSYT `P`, `Q` of the same shape (p. 367): its column `c`
is `ρ(λ^c, μ^c)`, where `λ^c`, `μ^c` are the `c`-th columns of `P`, `Q` (in the book's entries).
In `0`-based indices, `piPQ P Q (i, c)` is the `(i + 1)`-st part of `ρ(λ^{c+1}, μ^{c+1})`, the
book's `π(P, Q)_{i+1, c+1}`. -/
@[enumerative_combinatorics "def_7_20_p367_pi_PQ"]
def piPQ {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥) : ℕ × ℕ → ℕ := fun u =>
  partitionPart
    (mergePartition (columnPartition lam P.entry u.2).2 (columnPartition lam Q.entry u.2).2).2
    u.1

/-- The array `π′(P, Q)` (p. 367): every row of `π(P, Q)` replaced by its conjugate, so
`π′(P, Q)_{i, s} = #{c : π(P, Q)_{i, c} ≥ s}`. In `0`-based indices, `piPrime P Q (i, s)` is the
number of columns `c < λ_1` with `s < piPQ P Q (i, c)` (the columns `c ≥ λ_1` of `π(P, Q)` are
`0`). -/
@[enumerative_combinatorics "def_7_20_p367_pi_prime"]
def piPrime {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥) : ℕ × ℕ → ℕ := fun u =>
  ((range (lam.rowLen 0)).filter fun c => u.2 < piPQ P Q (u.1, c)).card

/-- The entries `p i c + 1` of the `c`-th column of an array on the shape `λ`, top to bottom. -/
private def columnEntryList (lam : YoungDiagram) (p : ℕ → ℕ → ℕ) (c : ℕ) : List ℕ :=
  (List.range (lam.colLen c)).map fun i => p i c + 1

/-- The parts of `columnPartition lam p c` are the entries of the `c`-th column, top to
bottom. -/
private theorem columnPartition_parts_eq_columnEntryList (lam : YoungDiagram) (p : ℕ → ℕ → ℕ)
    (c : ℕ) :
    (columnPartition lam p c).2.parts = ↑(columnEntryList lam p c) := by
  have hcol : lam.cells.filter (fun u => u.2 = c) =
      (range (lam.colLen c)).map ⟨fun i => (i, c), fun _ _ h => (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    simp only [mem_filter, YoungDiagram.mem_cells, mem_map, mem_range]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨i, YoungDiagram.mem_iff_lt_colLen.1 h, rfl⟩
    · rintro ⟨i, hi, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨YoungDiagram.mem_iff_lt_colLen.2 hi, rfl⟩
  change (lam.cells.filter fun u => u.2 = c).val.map (fun u => p u.1 c + 1) = _
  rw [hcol, map_val, Multiset.map_map, range_val]
  rfl

/-- The entries of a column of a reverse SSYT strictly decrease. -/
private theorem pairwise_gt_columnEntryList (lam : YoungDiagram) (T : SkewReverseTableau lam ⊥)
    (c : ℕ) : (columnEntryList lam T.entry c).Pairwise (· > ·) := by
  rw [columnEntryList, List.pairwise_map]
  refine (List.pairwise_lt_range).imp_of_mem fun {a b} _ hb hab => ?_
  have hb' : (b, c) ∈ lam := YoungDiagram.mem_iff_lt_colLen.2 (List.mem_range.1 hb)
  exact Nat.succ_lt_succ (T.col_strict' hab hb' (YoungDiagram.notMem_bot _))

/-- The `(i + 1)`-st part of the `c`-th column of a reverse SSYT `T` is its book entry
`T_{i+1, c+1}` (`0` off the shape). -/
private theorem partitionPart_columnPartition_entry {lam : YoungDiagram}
    (T : SkewReverseTableau lam ⊥) (i c : ℕ) :
    partitionPart (columnPartition lam T.entry c).2 i = T.bookEntry i c := by
  rw [partitionPart, columnPartition_parts_eq_columnEntryList, Multiset.coe_sort,
    List.mergeSort_eq_self _ ((pairwise_gt_columnEntryList lam T c).imp le_of_lt)]
  unfold SkewReverseTableau.bookEntry columnEntryList
  by_cases h : (i, c) ∈ lam
  · have hi := YoungDiagram.mem_iff_lt_colLen.1 h
    rw [if_pos h, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  · rw [if_neg h, List.getD_eq_default]
    simpa [YoungDiagram.mem_iff_lt_colLen] using h

/-- The columns of a reverse SSYT, read as partitions, have distinct parts. -/
theorem nodup_parts_columnPartition {lam : YoungDiagram} (T : SkewReverseTableau lam ⊥)
    (c : ℕ) : (columnPartition lam T.entry c).2.parts.Nodup := by
  rw [columnPartition_parts_eq_columnEntryList, Multiset.coe_nodup]
  exact (pairwise_gt_columnEntryList lam T c).imp ne_of_gt

/-- The `c`-th column of an array on `λ`, read as a partition, has `λ'_{c+1}` parts. -/
theorem card_parts_columnPartition (lam : YoungDiagram) (p : ℕ → ℕ → ℕ) (c : ℕ) :
    (columnPartition lam p c).2.parts.card = lam.colLen c := by
  rw [columnPartition_parts_eq_columnEntryList, Multiset.coe_card, columnEntryList, List.length_map,
    List.length_range]

/-- The book entries of a reverse SSYT weakly decrease along rows (also off the shape). -/
theorem SkewReverseTableau.antitone_bookEntry {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥)
    (i : ℕ) :
    Antitone (P.bookEntry i) := by
  intro c₁ c₂ hc
  unfold SkewReverseTableau.bookEntry
  by_cases h₂ : (i, c₂) ∈ lam
  · rw [if_pos h₂, if_pos (lam.up_left_mem le_rfl hc h₂)]
    rcases hc.lt_or_eq with hlt | rfl
    · exact Nat.succ_le_succ (P.row_weak' hlt h₂ (YoungDiagram.notMem_bot _))
    · rfl
  · rw [if_neg h₂]
    exact Nat.zero_le _

/-- `s < π(P, Q)_{i+1, c+1}` iff `(i, s)` lies in the merged diagram of the `c`-th columns of `P`
and `Q`. -/
theorem lt_piPQ_iff {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥)
    (i c s : ℕ) :
    s < piPQ P Q (i, c) ↔
      (i ≤ s ∧ s - i < P.bookEntry i c) ∨ (s ≤ i ∧ i - s < Q.bookEntry s c) := by
  change s < partitionPart _ i ↔ _
  rw [← mem_youngDiagramOf_iff _ (i, s), mem_youngDiagramOf_mergePartition_iff _ _
    (nodup_parts_columnPartition P c) (nodup_parts_columnPartition Q c)
    (by rw [card_parts_columnPartition, card_parts_columnPartition])]
  simp only [mergedDiagram, shiftedDiagram, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq,
    Prod.fst_swap, Prod.snd_swap, partitionPart_columnPartition_entry]

/-- The array `π(P, Q)` is antitone for the componentwise order. -/
theorem antitone_piPQ {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥) :
    Antitone (piPQ P Q) := by
  rintro ⟨i, c⟩ ⟨i', c'⟩ ⟨hi, hc⟩
  dsimp only at hi hc
  refine le_trans (b := piPQ P Q (i', c)) ?_ ?_
  · refine le_of_forall_lt fun s hs => ?_
    rw [lt_piPQ_iff] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2.trans_le (P.antitone_bookEntry i' hc)⟩
    · exact Or.inr ⟨h1, h2.trans_le (Q.antitone_bookEntry s hc)⟩
  · refine le_of_forall_lt fun s hs => ?_
    change s < partitionPart _ i
    change s < partitionPart _ i' at hs
    rw [← mem_youngDiagramOf_iff _ (i', s)] at hs
    rw [← mem_youngDiagramOf_iff _ (i, s)]
    exact YoungDiagram.up_left_mem _ hi le_rfl hs

/-- The nonzero entries of `π(P, Q)` lie in the rows `i ≤ Q_{11}` and the columns `c < λ_1`. -/
private theorem mem_range_product_of_piPQ_ne_zero {lam : YoungDiagram}
    (P Q : SkewReverseTableau lam ⊥)
    {i c : ℕ} (h : piPQ P Q (i, c) ≠ 0) :
    (i, c) ∈ range (Q.entry 0 0 + 2) ×ˢ range (lam.rowLen 0) := by
  have h0 := (lt_piPQ_iff P Q i c 0).1 (Nat.pos_of_ne_zero h)
  have hQ : Q.bookEntry 0 c ≤ Q.entry 0 0 + 1 := by
    have := Q.antitone_bookEntry 0 (Nat.zero_le c)
    unfold SkewReverseTableau.bookEntry at this ⊢
    split_ifs at this ⊢ <;> omega
  have hmem : ∀ T : SkewReverseTableau lam ⊥, 0 < T.bookEntry 0 c → c < lam.rowLen 0 :=
    fun T hT => YoungDiagram.mem_iff_lt_rowLen.1 <| by
      by_contra hn
      simp [SkewReverseTableau.bookEntry, hn] at hT
  simp only [mem_product, mem_range]
  rcases h0 with ⟨h1, h2⟩ | ⟨-, h2⟩
  · obtain rfl : i = 0 := Nat.le_zero.1 h1
    exact ⟨by omega, hmem P h2⟩
  · rw [Nat.sub_zero] at h2
    exact ⟨by omega, hmem Q (by omega)⟩

/-- The entries of `π′(P, Q)` (pp. 367-368): `π′_{is}` is the number of columns `c` such that
`(i, s)` lies in the merged diagram of the `c`-th columns of `P` and `Q`, that is, with
`i ≤ s` and `s - i + 1 ≤ P_{ic}`, or with `s ≤ i` and `i - s + 1 ≤ Q_{sc}` (book entries,
`bookEntry`; `0`-based indices `i`, `s`, `c`). -/
@[enumerative_combinatorics "lem_7_20_p367_pi_prime_entry"]
theorem piPrime_eq_card_filter {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥)
    (i s : ℕ) :
    piPrime P Q (i, s) = ((range (lam.rowLen 0)).filter fun c =>
      (i ≤ s ∧ s - i < P.bookEntry i c) ∨ (s ≤ i ∧ i - s < Q.bookEntry s c)).card := by
  unfold piPrime
  exact congrArg card (filter_congr fun c _ => lt_piPQ_iff P Q i c s)

/-- `π(P, Q)` is a plane partition (p. 367). -/
@[enumerative_combinatorics "lem_7_20_p367_pi_PQ_plane"]
theorem exists_planePartition_eq_piPQ {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥) :
    ∃ π : PlanePartition, ⇑π.toFinsupp = piPQ P Q :=
  ⟨⟨Finsupp.onFinset _ (piPQ P Q) fun _ h => mem_range_product_of_piPQ_ne_zero P Q h,
    antitone_piPQ P Q⟩, rfl⟩

/-- `π′(P, Q)` is a plane partition (p. 367). -/
@[enumerative_combinatorics "lem_7_20_p367_pi_prime_plane"]
theorem exists_planePartition_eq_piPrime {lam : YoungDiagram}
    (P Q : SkewReverseTableau lam ⊥) : ∃ π : PlanePartition, ⇑π.toFinsupp = piPrime P Q := by
  have hanti := antitone_piPQ P Q
  have hsupp : ∀ u, piPrime P Q u ≠ 0 →
      u ∈ range (Q.entry 0 0 + 2) ×ˢ range (piPQ P Q (0, 0)) := by
    rintro ⟨i, s⟩ hu
    obtain ⟨c, -, hc⟩ := card_ne_zero.1 hu |>.imp fun c hc => mem_filter.1 hc
    have hi := mem_product.1 (mem_range_product_of_piPQ_ne_zero P Q (Nat.ne_zero_of_lt hc))
    exact mem_product.2 ⟨hi.1, mem_range.2 (hc.trans_le (hanti ⟨Nat.zero_le i, Nat.zero_le c⟩))⟩
  refine ⟨⟨Finsupp.onFinset _ (piPrime P Q) hsupp, fun a b hab => ?_⟩, rfl⟩
  refine card_le_card (s := (range (lam.rowLen 0)).filter fun c => b.2 < piPQ P Q (b.1, c))
    (t := (range (lam.rowLen 0)).filter fun c => a.2 < piPQ P Q (a.1, c)) fun c hc => ?_
  rw [mem_filter] at hc ⊢
  exact ⟨hc.1, (hab.2.trans_lt hc.2).trans_le (hanti ⟨hab.1, le_rfl⟩)⟩

/-- For a weakly decreasing `f` vanishing from `B` on, `c < f t` iff `t` is less than the number
of `t' < B` with `c < f t'`: the conjugate of a partition counts its parts. -/
theorem lt_iff_lt_card_filter_range_of_antitone {f : ℕ → ℕ} (hf : Antitone f) {B : ℕ}
    (hB : ∀ t, B ≤ t → f t = 0) (c t : ℕ) :
    c < f t ↔ t < ((range B).filter fun t' => c < f t').card :=
  iff_lt_card_filter_range_of_downward_closed (fun t => c < f t) B
    (fun _ _ h hj => hj.trans_le (hf h))
    (fun t ht => by
      by_contra h
      rw [hB t (by omega)] at ht
      omega) t

/-- The book entry of a reverse SSYT is positive exactly on its shape. -/
theorem SkewReverseTableau.bookEntry_pos_iff {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥)
    (i c : ℕ) :
    0 < P.bookEntry i c ↔ (i, c) ∈ lam := by
  unfold SkewReverseTableau.bookEntry
  split_ifs with h <;> simp [h]

/-- The book entries of a reverse SSYT of shape `λ` vanish in the columns `c ≥ λ_1`. -/
theorem SkewReverseTableau.bookEntry_eq_zero_of_rowLen_zero_le {lam : YoungDiagram}
    (P : SkewReverseTableau lam ⊥) {i c : ℕ}
    (hc : lam.rowLen 0 ≤ c) : P.bookEntry i c = 0 := by
  unfold SkewReverseTableau.bookEntry
  rw [if_neg]
  rw [YoungDiagram.mem_iff_lt_rowLen]
  have := lam.rowLen_anti 0 i (Nat.zero_le _)
  omega

/-- The book entry of a reverse SSYT on its shape is the entry plus one. -/
theorem SkewReverseTableau.bookEntry_of_mem {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥)
    {i c : ℕ} (h : (i, c) ∈ lam) : P.bookEntry i c = P.entry i c + 1 :=
  if_pos h

/-- The book entry of a reverse SSYT off its shape is `0`. -/
theorem SkewReverseTableau.bookEntry_of_notMem {lam : YoungDiagram} (P : SkewReverseTableau lam ⊥)
    {i c : ℕ} (h : (i, c) ∉ lam) : P.bookEntry i c = 0 :=
  if_neg h

/-- Two reverse SSYT of shape `λ` with the same book entries on `λ` are equal. -/
theorem SkewReverseTableau.ext_of_bookEntry {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥)
    (h : ∀ i c, (i, c) ∈ lam → P.bookEntry i c = Q.bookEntry i c) : P = Q := by
  have he : P.entry = Q.entry := by
    funext i c
    by_cases hm : (i, c) ∈ lam
    · have := h i c hm
      rw [P.bookEntry_of_mem hm, Q.bookEntry_of_mem hm] at this
      omega
    · rw [P.zeros' (Or.inl hm), Q.zeros' (Or.inl hm)]
  cases P
  cases Q
  congr

/-- A row of book entries is determined by its conjugate. -/
private theorem bookEntry_eq_of_card_eq {lam lam' : YoungDiagram} (P : SkewReverseTableau lam ⊥)
    (P' : SkewReverseTableau lam' ⊥) (i : ℕ)
    (h : ∀ t, ((range (lam.rowLen 0)).filter fun c => t < P.bookEntry i c).card =
      ((range (lam'.rowLen 0)).filter fun c => t < P'.bookEntry i c).card) (c : ℕ) :
    P.bookEntry i c = P'.bookEntry i c := by
  refine eq_of_forall_lt_iff fun t => ?_
  rw [lt_iff_lt_card_filter_range_of_antitone (P.antitone_bookEntry i)
      (fun _ => P.bookEntry_eq_zero_of_rowLen_zero_le), h,
    ← lt_iff_lt_card_filter_range_of_antitone (P'.antitone_bookEntry i)
      (fun _ => P'.bookEntry_eq_zero_of_rowLen_zero_le)]

/-- Row `i` of `π′(P, Q)` from the diagonal on is the conjugate of row `i` of `P`. -/
private theorem piPrime_add_right {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥)
    (i t : ℕ) :
    piPrime P Q (i, i + t) =
      ((range (lam.rowLen 0)).filter fun c => t < P.bookEntry i c).card := by
  rw [piPrime_eq_card_filter]
  congr 1
  refine filter_congr fun c _ => ?_
  rcases t with _ | t
  · simp [SkewReverseTableau.bookEntry_pos_iff]
  · constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> omega
    · intro h
      exact Or.inl ⟨by omega, by omega⟩

/-- Column `s` of `π′(P, Q)` from the diagonal on is the conjugate of row `s` of `Q`. -/
private theorem piPrime_add_left {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥)
    (s t : ℕ) :
    piPrime P Q (s + t, s) =
      ((range (lam.rowLen 0)).filter fun c => t < Q.bookEntry s c).card := by
  rw [piPrime_eq_card_filter]
  congr 1
  refine filter_congr fun c _ => ?_
  rcases t with _ | t
  · simp [SkewReverseTableau.bookEntry_pos_iff]
  · constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> omega
    · intro h
      exact Or.inr ⟨by omega, by omega⟩

/-- The cells `(i, c)` with `c < π_{ii}`: the diagonal of `π` as a Young diagram. -/
private def diagCells (π : PlanePartition) : Finset (ℕ × ℕ) :=
  ((π.toFinsupp.support.image Prod.fst) ×ˢ range (π.toFinsupp (0, 0))).filter
    fun u => u.2 < π.toFinsupp (u.1, u.1)

private theorem mem_diagCells (π : PlanePartition) (u : ℕ × ℕ) :
    u ∈ diagCells π ↔ u.2 < π.toFinsupp (u.1, u.1) := by
  unfold diagCells
  simp only [mem_filter, mem_product, mem_image, mem_range, Finsupp.mem_support_iff]
  refine ⟨fun h => h.2, fun h => ⟨⟨⟨(u.1, u.1), by omega, rfl⟩, ?_⟩, h⟩⟩
  exact lt_of_lt_of_le h (π.antitone' (Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩))

/-- The shape `diag(π)` of the preimage of a plane partition `π`: row `i` has length `π_{ii}`. -/
private def diagShape (π : PlanePartition) : YoungDiagram where
  cells := diagCells π
  isLowerSet := fun a b hba ha => by
    simp only [mem_coe, mem_diagCells] at ha ⊢
    exact lt_of_le_of_lt hba.2 (lt_of_lt_of_le ha (π.antitone' (Prod.mk_le_mk.2 ⟨hba.1, hba.1⟩)))

private theorem mem_diagShape (π : PlanePartition) (i c : ℕ) :
    (i, c) ∈ diagShape π ↔ c < π.toFinsupp (i, i) := by
  rw [← YoungDiagram.mem_cells]
  exact mem_diagCells π (i, c)

/-- The conjugate of the hook `(G(i, i), G(i, i + 1), …)` truncated at `B`: the number of `t < B`
with `c < G(i, i + t)`. -/
private def hookCount (G : ℕ × ℕ → ℕ) (B i c : ℕ) : ℕ :=
  ((range B).filter fun t => c < G (i, i + t)).card

section Hook

variable {G : ℕ × ℕ → ℕ} (hG : Antitone G) {B : ℕ} (hB : ∀ u : ℕ × ℕ, B ≤ u.2 → G u = 0)

include hG hB

private theorem lt_iff_lt_hookCount (i c t : ℕ) : c < G (i, i + t) ↔ t < hookCount G B i c :=
  lt_iff_lt_card_filter_range_of_antitone (f := fun t => G (i, i + t))
    (fun _ _ h => hG (Prod.mk_le_mk.2 ⟨le_rfl, Nat.add_le_add_left h i⟩))
    (fun t ht => hB (i, i + t) (by simp only; omega)) c t

private theorem hookCount_pos_iff (i c : ℕ) : 0 < hookCount G B i c ↔ c < G (i, i) := by
  rw [← lt_iff_lt_hookCount hG hB, Nat.add_zero]

end Hook

/-- The reverse SSYT of shape `diag(π)` whose row `i` is the conjugate of the hook
`(G(i, i), G(i, i + 1), …)` (`G = π` for `P`, `G = π` transposed for `Q`), in Lean entries. -/
private def hookTableau (π : PlanePartition) (G : ℕ × ℕ → ℕ) (hG : Antitone G)
    (hdiag : ∀ i, G (i, i) = π.toFinsupp (i, i)) (B : ℕ) (hB : ∀ u : ℕ × ℕ, B ≤ u.2 → G u = 0) :
    SkewReverseTableau (diagShape π) ⊥ where
  inner_le := bot_le
  entry i c := hookCount G B i c - 1
  row_weak' {i j₁ j₂} hj _ _ := by
    refine Nat.sub_le_sub_right (card_le_card fun t ht => ?_) 1
    simp only [mem_filter] at ht ⊢
    exact ⟨ht.1, by omega⟩
  col_strict' {i₁ i₂ j} hi h₂ _ := by
    rw [mem_diagShape, ← hdiag, ← hookCount_pos_iff hG hB] at h₂
    have hk := (lt_iff_lt_hookCount hG hB i₂ j (hookCount G B i₂ j - 1)).2 (by omega)
    have h₁ : j < G (i₁, i₁ + (i₂ - i₁ + (hookCount G B i₂ j - 1))) := by
      refine lt_of_lt_of_le hk (hG (Prod.mk_le_mk.2 ⟨hi.le, ?_⟩))
      omega
    have := (lt_iff_lt_hookCount hG hB i₁ j _).1 h₁
    omega
  zeros' {i j} h := by
    have hm : (i, j) ∉ diagShape π := by
      rcases h with h | h
      · exact h
      · exact absurd h (YoungDiagram.notMem_bot _)
    rw [mem_diagShape, ← hdiag, ← hookCount_pos_iff hG hB] at hm
    omega

private theorem bookEntry_hookTableau (π : PlanePartition) (G : ℕ × ℕ → ℕ) (hG : Antitone G)
    (hdiag : ∀ i, G (i, i) = π.toFinsupp (i, i)) (B : ℕ) (hB : ∀ u : ℕ × ℕ, B ≤ u.2 → G u = 0)
    (i c : ℕ) : (hookTableau π G hG hdiag B hB).bookEntry i c = hookCount G B i c := by
  unfold SkewReverseTableau.bookEntry
  have := hookCount_pos_iff hG hB i c
  rw [hdiag, ← mem_diagShape] at this
  split_ifs with h
  · change hookCount G B i c - 1 + 1 = _
    have := this.2 h
    omega
  · have := mt this.1 h
    omega

/-- Counting the columns `c < N` with `c < G(i, i + t)` recovers `G(i, i + t)` when `G` is at
most `N`. -/
private theorem card_filter_hookCount {G : ℕ × ℕ → ℕ} (hG : Antitone G) {B : ℕ}
    (hB : ∀ u : ℕ × ℕ, B ≤ u.2 → G u = 0) {N : ℕ} (hN : G (0, 0) ≤ N) (i t : ℕ) :
    ((range N).filter fun c => t < hookCount G B i c).card = G (i, i + t) := by
  have hle : G (i, i + t) ≤ N :=
    le_trans (hG (Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩)) hN
  rw [← card_range (G (i, i + t))]
  congr 1
  ext c
  simp only [mem_filter, mem_range, ← lt_iff_lt_hookCount hG hB]
  omega

/-- The map `(P, Q) ↦ π′(P, Q)` is a bijection from the pairs of reverse SSYT of the same shape
onto the plane partitions (p. 368). -/
@[enumerative_combinatorics "lem_7_20_p368_pi_prime_bij"]
theorem piPrime_bijOn :
    Set.BijOn
      (fun x : Σ lam : YoungDiagram, SkewReverseTableau lam ⊥ × SkewReverseTableau lam ⊥ =>
        piPrime x.2.1 x.2.2)
      Set.univ (Set.range fun π : PlanePartition => ⇑π.toFinsupp) := by
  refine ⟨fun x _ => ?_, ?_, ?_⟩
  · exact exists_planePartition_eq_piPrime x.2.1 x.2.2
  · rintro ⟨lam, P, Q⟩ - ⟨lam', P', Q'⟩ - hPQ
    simp only at hPQ
    have hP : ∀ i c, P.bookEntry i c = P'.bookEntry i c := fun i =>
      bookEntry_eq_of_card_eq P P' i fun t => by
        rw [← piPrime_add_right P Q, ← piPrime_add_right P' Q', hPQ]
    have hQ : ∀ i c, Q.bookEntry i c = Q'.bookEntry i c := fun i =>
      bookEntry_eq_of_card_eq Q Q' i fun t => by
        rw [← piPrime_add_left P Q, ← piPrime_add_left P' Q', hPQ]
    have hlam : lam = lam' := YoungDiagram.ext <| Finset.ext fun ⟨i, c⟩ => by
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, ← SkewReverseTableau.bookEntry_pos_iff P,
        ← SkewReverseTableau.bookEntry_pos_iff P', hP]
    subst hlam
    rw [SkewReverseTableau.ext_of_bookEntry P P' fun i c _ => hP i c,
      SkewReverseTableau.ext_of_bookEntry Q Q' fun i c _ => hQ i c]
  · rintro _ ⟨π, rfl⟩
    set F : ℕ × ℕ → ℕ := ⇑π.toFinsupp with hF
    set B := π.toFinsupp.support.sup fun u => u.1 + u.2 + 1
    have hbound : ∀ u : ℕ × ℕ, F u ≠ 0 → u.1 + u.2 < B := fun u hu =>
      Finset.le_sup (f := fun u : ℕ × ℕ => u.1 + u.2 + 1) (Finsupp.mem_support_iff.2 hu)
    have hFa : Antitone F := π.antitone'
    have hFB : ∀ u : ℕ × ℕ, B ≤ u.2 → F u = 0 := fun u hu => by
      by_contra h
      have := hbound u h
      omega
    have hGa : Antitone fun u : ℕ × ℕ => F u.swap := fun u v h =>
      hFa (Prod.mk_le_mk.2 ⟨h.2, h.1⟩)
    have hGB : ∀ u : ℕ × ℕ, B ≤ u.2 → F u.swap = 0 := fun u hu => by
      by_contra h
      have := hbound u.swap h
      simp only [Prod.fst_swap, Prod.snd_swap] at this
      omega
    let P := hookTableau π F hFa (fun _ => rfl) B hFB
    let Q := hookTableau π (fun u => F u.swap) hGa (fun _ => rfl) B hGB
    refine ⟨⟨diagShape π, P, Q⟩, Set.mem_univ _, ?_⟩
    funext ⟨i, s⟩
    simp only
    have hN : (diagShape π).rowLen 0 = F (0, 0) :=
      eq_of_forall_lt_iff fun c => by rw [← YoungDiagram.mem_iff_lt_rowLen, mem_diagShape]
    rcases le_total i s with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [piPrime_add_right]
      simp_rw [P, bookEntry_hookTableau]
      exact card_filter_hookCount hFa hFB hN.ge i t
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [piPrime_add_left]
      simp_rw [Q, bookEntry_hookTableau]
      exact card_filter_hookCount hGa hGB hN.ge s t

/-- A cell `(i, c)` of a Young diagram `λ` has `c < λ_1`. -/
theorem lt_rowLen_zero_of_mem {lam : YoungDiagram} {u : ℕ × ℕ} (h : u ∈ lam) :
    u.2 < lam.rowLen 0 :=
  YoungDiagram.mem_iff_lt_rowLen.1 (lam.up_left_mem (Nat.zero_le _) le_rfl h)

/-- Row `i` of a Young diagram `λ` has `λ_{i+1}` cells among the columns `c < λ_1`. -/
theorem card_filter_mem_range_rowLen_zero (lam : YoungDiagram) (i : ℕ) :
    #{c ∈ range (lam.rowLen 0) | (i, c) ∈ lam} = lam.rowLen i := by
  have : {c ∈ range (lam.rowLen 0) | (i, c) ∈ lam} = range (lam.rowLen i) := by
    ext c
    simp only [mem_filter, mem_range]
    exact ⟨fun h => YoungDiagram.mem_iff_lt_rowLen.1 h.2,
      fun h => ⟨lt_rowLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.2 h),
        YoungDiagram.mem_iff_lt_rowLen.2 h⟩⟩
  rw [this, card_range]

/-- A double sum over `[0, N) × [0, λ₁)` of a function vanishing off `λ` is its sum over `λ`. -/
theorem sum_range_sum_range_rowLen_zero_eq_sum_cells (lam : YoungDiagram) (N : ℕ)
    (hN : ∀ u ∈ lam.cells, u.1 < N)
    (f : ℕ → ℕ → ℕ) (hf : ∀ i c, (i, c) ∉ lam → f i c = 0) :
    ∑ i ∈ range N, ∑ c ∈ range (lam.rowLen 0), f i c = ∑ u ∈ lam.cells, f u.1 u.2 := by
  calc ∑ i ∈ range N, ∑ c ∈ range (lam.rowLen 0), f i c
      = ∑ u ∈ range N ×ˢ range (lam.rowLen 0), f u.1 u.2 := by
        rw [sum_product]
    _ = ∑ u ∈ lam.cells, f u.1 u.2 := by
      refine (sum_subset (fun u hu => ?_) fun u _ hu => hf u.1 u.2 hu).symm
      rw [mem_product, mem_range, mem_range]
      exact ⟨hN u hu, lt_rowLen_zero_of_mem hu⟩

private lemma exists_bound_cells_entry_add_entry {lam : YoungDiagram}
    (P Q : SkewReverseTableau lam ⊥) :
    ∃ N, ∀ u ∈ lam.cells, u.1 + P.entry u.1 u.2 + Q.entry u.1 u.2 + 1 ≤ N :=
  ⟨∑ u ∈ lam.cells, (u.1 + P.entry u.1 u.2 + Q.entry u.1 u.2 + 1), fun _ hu =>
    single_le_sum (f := fun u => u.1 + P.entry u.1 u.2 + Q.entry u.1 u.2 + 1)
      (fun _ _ => Nat.zero_le _) hu⟩

private lemma add_bookEntry_le_of_bound_left {lam : YoungDiagram} {P Q : SkewReverseTableau lam ⊥}
    {N : ℕ}
    (hN : ∀ u ∈ lam.cells, u.1 + P.entry u.1 u.2 + Q.entry u.1 u.2 + 1 ≤ N) {i c : ℕ}
    (h : 0 < P.bookEntry i c) : i + P.bookEntry i c ≤ N := by
  have hm := (P.bookEntry_pos_iff i c).1 h
  have := hN (i, c) hm
  rw [P.bookEntry_of_mem hm]
  dsimp only at this
  omega

private lemma add_bookEntry_le_of_bound_right {lam : YoungDiagram} {P Q : SkewReverseTableau lam ⊥}
    {N : ℕ}
    (hN : ∀ u ∈ lam.cells, u.1 + P.entry u.1 u.2 + Q.entry u.1 u.2 + 1 ≤ N) {i c : ℕ}
    (h : 0 < Q.bookEntry i c) : i + Q.bookEntry i c ≤ N := by
  have hm := (Q.bookEntry_pos_iff i c).1 h
  have := hN (i, c) hm
  rw [Q.bookEntry_of_mem hm]
  dsimp only at this
  omega

private lemma fst_lt_of_bound_cells {lam : YoungDiagram} {P Q : SkewReverseTableau lam ⊥} {N : ℕ}
    (hN : ∀ u ∈ lam.cells, u.1 + P.entry u.1 u.2 + Q.entry u.1 u.2 + 1 ≤ N) :
    ∀ u ∈ lam.cells, u.1 < N := fun u hu => by
  have := hN u hu
  omega

private lemma support_subset_range_product_of_bound {lam : YoungDiagram}
    (P Q : SkewReverseTableau lam ⊥)
    (π : PlanePartition) (hπ : ⇑π.toFinsupp = piPrime P Q) {N : ℕ}
    (hN : ∀ u ∈ lam.cells, u.1 + P.entry u.1 u.2 + Q.entry u.1 u.2 + 1 ≤ N) :
    π.toFinsupp.support ⊆ range N ×ˢ range N := by
  rintro ⟨i, s⟩ hu
  rw [Finsupp.mem_support_iff, hπ, piPrime_eq_card_filter, ← Nat.pos_iff_ne_zero,
    card_pos, filter_nonempty_iff] at hu
  rw [mem_product, mem_range, mem_range]
  obtain ⟨c, -, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hu
  · have := add_bookEntry_le_of_bound_left hN (show 0 < P.bookEntry i c by omega)
    omega
  · have := add_bookEntry_le_of_bound_right hN (show 0 < Q.bookEntry s c by omega)
    omega

/-- (7.98), first line (p. 368): `|π′(P, Q)| = |P| + |Q| - |sh(P)|`, with the book's sizes
`|P| = ∑_{u ∈ λ} (P.entry u + 1)`. -/
@[enumerative_combinatorics "lem_7_20_p368_eq7_98_size"]
theorem size_eq_of_toFinsupp_eq_piPrime {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥)
    (π : PlanePartition) (hπ : ⇑π.toFinsupp = piPrime P Q) :
    π.size = (∑ u ∈ lam.cells, (P.entry u.1 u.2 + 1)) + (∑ u ∈ lam.cells, (Q.entry u.1 u.2 + 1)) -
      lam.cells.card := by
  obtain ⟨N, hN⟩ := exists_bound_cells_entry_add_entry P Q
  have hcells := fst_lt_of_bound_cells hN
  -- Split the cells of the merged diagrams of column `c` into those on or above the diagonal
  -- (from `P`) and those strictly below it (from `Q`).
  have hx : ∀ x ∈ range N ×ˢ range N, π.toFinsupp x =
      (∑ c ∈ range (lam.rowLen 0),
        if x.1 ≤ x.2 ∧ x.2 - x.1 < P.bookEntry x.1 c then 1 else 0) +
      ∑ c ∈ range (lam.rowLen 0),
        if x.2 + 1 ≤ x.1 ∧ x.1 - (x.2 + 1) < Q.bookEntry x.2 c - 1 then 1 else 0 := by
    rintro ⟨i, s⟩ -
    rw [hπ, piPrime_eq_card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    dsimp only
    rcases lt_trichotomy i s with h | rfl | h
    · split_ifs <;> omega
    · have hpq := (P.bookEntry_pos_iff i c).trans (Q.bookEntry_pos_iff i c).symm
      by_cases hp : 0 < P.bookEntry i c
      · have hq := hpq.1 hp
        split_ifs <;> omega
      · have hq : ¬ 0 < Q.bookEntry i c := fun hq => hp (hpq.2 hq)
        split_ifs <;> omega
    · split_ifs <;> omega
  have hP : ∑ x ∈ range N ×ˢ range N, ∑ c ∈ range (lam.rowLen 0),
      (if x.1 ≤ x.2 ∧ x.2 - x.1 < P.bookEntry x.1 c then 1 else 0) =
      ∑ u ∈ lam.cells, (P.entry u.1 u.2 + 1) := by
    rw [sum_product]
    calc _ = ∑ i ∈ range N, ∑ c ∈ range (lam.rowLen 0), P.bookEntry i c :=
          sum_congr rfl fun i _ => by
            rw [sum_comm]
            refine sum_congr rfl fun c _ => ?_
            rw [← card_filter]
            exact card_filter_range_le_and_sub_lt (add_bookEntry_le_of_bound_left hN)
      _ = ∑ u ∈ lam.cells, P.bookEntry u.1 u.2 :=
          sum_range_sum_range_rowLen_zero_eq_sum_cells lam N hcells _ fun _ _ h =>
            P.bookEntry_of_notMem h
      _ = _ := sum_congr rfl fun u hu => P.bookEntry_of_mem hu
  have hQ : ∑ x ∈ range N ×ˢ range N, ∑ c ∈ range (lam.rowLen 0),
      (if x.2 + 1 ≤ x.1 ∧ x.1 - (x.2 + 1) < Q.bookEntry x.2 c - 1 then 1 else 0) =
      ∑ u ∈ lam.cells, Q.entry u.1 u.2 := by
    rw [sum_product_right]
    calc _ = ∑ s ∈ range N, ∑ c ∈ range (lam.rowLen 0), (Q.bookEntry s c - 1) :=
          sum_congr rfl fun s _ => by
            rw [sum_comm]
            refine sum_congr rfl fun c _ => ?_
            dsimp only
            rw [← card_filter]
            refine card_filter_range_le_and_sub_lt (N := N) (c := s + 1) fun hk => ?_
            have := add_bookEntry_le_of_bound_right hN (show 0 < Q.bookEntry s c by omega)
            omega
      _ = ∑ u ∈ lam.cells, (Q.bookEntry u.1 u.2 - 1) :=
          sum_range_sum_range_rowLen_zero_eq_sum_cells lam N hcells _ fun _ _ h => by
            rw [Q.bookEntry_of_notMem h]
      _ = _ := sum_congr rfl fun u hu => by rw [Q.bookEntry_of_mem hu, Nat.add_sub_cancel]
  rw [PlanePartition.size,
    Finsupp.sum_of_support_subset _ (support_subset_range_product_of_bound P Q π hπ hN) _
      fun _ _ => rfl,
    sum_congr rfl hx, sum_add_distrib, hP, hQ]
  have hQ₁ : ∑ u ∈ lam.cells, (Q.entry u.1 u.2 + 1) =
      ∑ u ∈ lam.cells, Q.entry u.1 u.2 + lam.cells.card := by
    rw [sum_add_distrib, card_eq_sum_ones]
  omega

/-- (7.98), second line (p. 368): `diag(π′(P, Q)) = sh(P)`, i.e. `π′_{ii} = λ_i`; in `0`-based
indices `π′(i, i)` is the length of row `i` of `λ`. -/
@[enumerative_combinatorics "lem_7_20_p368_eq7_98_diag"]
theorem toFinsupp_diag_eq_of_toFinsupp_eq_piPrime {lam : YoungDiagram}
    (P Q : SkewReverseTableau lam ⊥) (π : PlanePartition) (hπ : ⇑π.toFinsupp = piPrime P Q)
    (i : ℕ) : π.toFinsupp (i, i) = lam.rowLen i := by
  rw [hπ, piPrime_eq_card_filter, ← card_filter_mem_range_rowLen_zero lam i]
  congr 1
  refine filter_congr fun c _ => ?_
  simp only [le_refl, Nat.sub_self, true_and, SkewReverseTableau.bookEntry_pos_iff, or_self]

/-- (7.98), second line (p. 368): `tr(π′(P, Q)) = |sh(P)|`. -/
@[enumerative_combinatorics "lem_7_20_p368_eq7_98_trace"]
theorem trace_eq_of_toFinsupp_eq_piPrime {lam : YoungDiagram} (P Q : SkewReverseTableau lam ⊥)
    (π : PlanePartition) (hπ : ⇑π.toFinsupp = piPrime P Q) : π.trace = lam.cells.card := by
  obtain ⟨N, hN⟩ := exists_bound_cells_entry_add_entry P Q
  have hcard : lam.cells.card = ∑ i ∈ range N, lam.rowLen i := by
    calc lam.cells.card
        = ∑ u ∈ lam.cells, (fun i c => if (i, c) ∈ lam then 1 else 0) u.1 u.2 := by
          rw [card_eq_sum_ones]
          exact sum_congr rfl fun u hu => (if_pos hu).symm
      _ = ∑ i ∈ range N, ∑ c ∈ range (lam.rowLen 0), if (i, c) ∈ lam then 1 else 0 :=
          (sum_range_sum_range_rowLen_zero_eq_sum_cells lam N (fst_lt_of_bound_cells hN) _
            fun i c h => if_neg h).symm
      _ = ∑ i ∈ range N, lam.rowLen i :=
          sum_congr rfl fun i _ => by rw [← card_filter, card_filter_mem_range_rowLen_zero]
  rw [PlanePartition.trace,
    Finsupp.sum_of_support_subset _ (support_subset_range_product_of_bound P Q π hπ hN) _
      fun _ _ => by simp,
    sum_product, hcard]
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [sum_ite_eq, if_pos hi, toFinsupp_diag_eq_of_toFinsupp_eq_piPrime P Q π hπ]

/-- (7.98), third line (p. 368): `ℓ₁(π′(P, Q)) = max(Q)`, with `max(Q) = Q_{11}` the book's
largest entry (`0` for the empty shape). -/
@[enumerative_combinatorics "lem_7_20_p368_eq7_98_rows"]
theorem numRows_eq_of_toFinsupp_eq_piPrime {lam : YoungDiagram}
    (P Q : SkewReverseTableau lam ⊥) (π : PlanePartition) (hπ : ⇑π.toFinsupp = piPrime P Q) :
    π.numRows = Q.bookEntry 0 0 := by
  have key : ∀ i, π.toFinsupp (i, 0) ≠ 0 ↔ i < Q.bookEntry 0 0 := by
    intro i
    rw [hπ, piPrime_eq_card_filter, ← Nat.pos_iff_ne_zero, card_pos, filter_nonempty_iff]
    constructor
    · rintro ⟨c, -, ⟨hi, hc⟩ | ⟨-, hc⟩⟩
      · obtain rfl : i = 0 := by omega
        have h0 : (0, 0) ∈ lam := lam.up_left_mem le_rfl (Nat.zero_le _)
          ((P.bookEntry_pos_iff 0 c).1 (by omega))
        exact (Q.bookEntry_pos_iff 0 0).2 h0
      · exact lt_of_lt_of_le (by omega) (Q.antitone_bookEntry 0 (Nat.zero_le c))
    · intro h
      refine ⟨0, mem_range.2 ?_, Or.inr ⟨Nat.zero_le _, by omega⟩⟩
      exact lt_rowLen_zero_of_mem ((Q.bookEntry_pos_iff 0 0).1 (by omega))
  have hmem : ∀ i, i < π.numRows ↔ i < Q.bookEntry 0 0 := fun i => by
    rw [PlanePartition.numRows, ← YoungDiagram.mem_iff_lt_colLen, ← key]
    exact Finsupp.mem_support_iff
  exact eq_of_forall_lt_iff hmem

/-- (7.98), fourth line (p. 368): `ℓ₂(π′(P, Q)) = max(P)`, with `max(P) = P_{11}` the book's
largest entry (`0` for the empty shape). -/
@[enumerative_combinatorics "lem_7_20_p368_eq7_98_cols"]
theorem numCols_eq_of_toFinsupp_eq_piPrime {lam : YoungDiagram}
    (P Q : SkewReverseTableau lam ⊥) (π : PlanePartition) (hπ : ⇑π.toFinsupp = piPrime P Q) :
    π.numCols = P.bookEntry 0 0 := by
  have key : ∀ s, π.toFinsupp (0, s) ≠ 0 ↔ s < P.bookEntry 0 0 := by
    intro s
    rw [hπ, piPrime_eq_card_filter, ← Nat.pos_iff_ne_zero, card_pos, filter_nonempty_iff]
    constructor
    · rintro ⟨c, -, ⟨-, hc⟩ | ⟨hs, hc⟩⟩
      · exact lt_of_lt_of_le (by omega) (P.antitone_bookEntry 0 (Nat.zero_le c))
      · obtain rfl : s = 0 := by omega
        have h0 : (0, 0) ∈ lam := lam.up_left_mem le_rfl (Nat.zero_le _)
          ((Q.bookEntry_pos_iff 0 c).1 (by omega))
        exact (P.bookEntry_pos_iff 0 0).2 h0
    · intro h
      refine ⟨0, mem_range.2 ?_, Or.inl ⟨Nat.zero_le _, by omega⟩⟩
      exact lt_rowLen_zero_of_mem ((P.bookEntry_pos_iff 0 0).1 (by omega))
  have hmem : ∀ s, s < π.numCols ↔ s < P.bookEntry 0 0 := fun s => by
    rw [PlanePartition.numCols, ← YoungDiagram.mem_iff_lt_rowLen, ← key]
    exact Finsupp.mem_support_iff
  exact eq_of_forall_lt_iff hmem

/-- An antitone sequence is bounded by any antitone sequence with the same conjugate. -/
theorem le_of_card_filter_range_lt_eq (R : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ c₁ c₂, c₁ ≤ c₂ → a c₂ ≤ a c₁) (hb : ∀ c₁ c₂, c₁ ≤ c₂ → b c₂ ≤ b c₁)
    (h : ∀ t, #{c ∈ range R | t < a c} = #{c ∈ range R | t < b c}) {c : ℕ} (hc : c < R) :
    b c ≤ a c := by
  by_contra! hlt
  have h₁ : range (c + 1) ⊆ {c' ∈ range R | a c < b c'} := fun c' hc' => by
    rw [mem_range] at hc'
    rw [mem_filter, mem_range]
    exact ⟨by omega, lt_of_lt_of_le hlt (hb _ _ (by omega))⟩
  have h₂ : {c' ∈ range R | a c < a c'} ⊆ range c := fun c' hc' => by
    rw [mem_filter] at hc'
    rw [mem_range]
    by_contra hcc
    exact absurd (ha _ _ (not_lt.1 hcc)) (not_le.2 hc'.2)
  have e := h (a c)
  have k₁ := card_le_card h₁
  have k₂ := card_le_card h₂
  rw [card_range] at k₁ k₂
  omega

/-- `π′(P, Q)` is symmetric if and only if `P = Q` (p. 370, first proof of Theorem 7.20.4). -/
@[enumerative_combinatorics "lem_7_20_p370_symm_iff"]
theorem isSymmetric_iff_of_toFinsupp_eq_piPrime {lam : YoungDiagram}
    (P Q : SkewReverseTableau lam ⊥) (π : PlanePartition) (hπ : ⇑π.toFinsupp = piPrime P Q) :
    π.IsSymmetric ↔ P = Q := by
  constructor
  · intro hs
    refine SkewReverseTableau.ext_of_bookEntry P Q fun i c hm => ?_
    -- Row `i` of `P` and row `i` of `Q` have the same conjugate, hence are equal.
    have h : ∀ t, #{c ∈ range (lam.rowLen 0) | t < P.bookEntry i c} =
        #{c ∈ range (lam.rowLen 0) | t < Q.bookEntry i c} := fun t => by
      rw [← piPrime_add_right P Q i t, ← piPrime_add_left P Q i t, ← hπ]
      exact hs i (i + t)
    have hc := lt_rowLen_zero_of_mem hm
    have hPa : ∀ c₁ c₂, c₁ ≤ c₂ → P.bookEntry i c₂ ≤ P.bookEntry i c₁ :=
      fun _ _ h => P.antitone_bookEntry i h
    have hQa : ∀ c₁ c₂, c₁ ≤ c₂ → Q.bookEntry i c₂ ≤ Q.bookEntry i c₁ :=
      fun _ _ h => Q.antitone_bookEntry i h
    exact le_antisymm (le_of_card_filter_range_lt_eq _ _ _ hQa hPa (fun t => (h t).symm) hc)
      (le_of_card_filter_range_lt_eq _ _ _ hPa hQa h hc)
  · rintro rfl i j
    rw [hπ, piPrime_eq_card_filter, piPrime_eq_card_filter]
    congr 1
    exact filter_congr fun c _ => Or.comm

/-- A plane partition is determined by its entries. -/
theorem PlanePartition.ext_of_coe_eq {π π' : PlanePartition}
    (h : ⇑π.toFinsupp = ⇑π'.toFinsupp) : π = π' := by
  obtain ⟨f, _⟩ := π
  obtain ⟨g, _⟩ := π'
  obtain rfl : f = g := DFunLike.coe_injective h
  rfl

end

end EnumerativeCombinatorics
