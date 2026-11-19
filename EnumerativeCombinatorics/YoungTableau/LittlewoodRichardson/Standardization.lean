/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.ReadingOrder
public import EnumerativeCombinatorics.YoungTableau.PartitionYoungDiagram
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.HorizontalStrip

/-!
# The blocks of a standardization

Let `L` be a semistandard tableau of shape `λ/μ` and type `ν`, and let `N_i = ν_1 + ⋯ + ν_i`
(`rowStart`). The standardization `st(L)` (Definition A1.3.5 of Stanley, *Enumerative
Combinatorics* Vol. 2, p. 433) replaces the entries `i` of `L` (the book's `i + 1`), from left to
right, by `N_i, …, N_{i+1} - 1`. This file proves:

* a cell holding `v` in `L` holds a value `N_v ≤ x < N_{v+1}` in `st(L)`;
* the cells of `st(L)` holding a value `N_i ≤ x < N_{i+1}` are the cells where `L` holds `i`, and
  they read (in the reading order: bottom row first, each row left to right) as the increasing
  word `N_i, N_i + 1, …, N_{i+1} - 1`;
* standardization is injective on the tableaux of shape `λ/μ` and type `ν`.

## Main results

* `rowStart_le_standardization_and_lt`
* `restrictEntries_standardization_cells_and_readingWord`
* `standardization_injOn`

## Implementation notes

The reading word statement uses that equal entries of a semistandard tableau lying in a strictly
lower row lie in a strictly smaller column, `col_lt_of_entry_eq_of_row_lt`.

## References

* [Sta99] R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Appendix 1, Section A1.3.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

variable {lam mu : YoungDiagram}

/-! ### The partial sums `N_i` -/

/-- `N_{i+1} = N_i + ν_{i+1}`, for the shape of a partition `ν`. -/
theorem rowStart_youngDiagramOf_succ {n : ℕ} (nu : n.Partition) (i : ℕ) :
    rowStart (youngDiagramOf nu) (i + 1) = rowStart (youngDiagramOf nu) i + partitionPart nu i := by
  rw [rowStart_succ, rowLen_youngDiagramOf]

/-- The blocks `N_a ≤ x < N_{a+1}` are pairwise disjoint: a value lies in at most one of them. -/
theorem eq_of_rowStart_le_of_lt (nu : YoungDiagram) {a b x : ℕ} (ha : rowStart nu a ≤ x)
    (ha' : x < rowStart nu (a + 1)) (hb : rowStart nu b ≤ x) (hb' : x < rowStart nu (b + 1)) :
    a = b := by
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact absurd (ha'.trans_le ((rowStart_mono nu h).trans hb)) (lt_irrefl x)
  · exact absurd (hb'.trans_le ((rowStart_mono nu h).trans ha)) (lt_irrefl x)

/-! ### Standardization -/

open SkewSemistandardYoungTableau

variable (L : SkewSemistandardYoungTableau lam mu)

/-- The entry of the standardization at a cell of `λ/μ`: the number of cells of `λ/μ` with a
smaller key. -/
theorem SkewSemistandardYoungTableau.standardization_apply_of_mem {c : ℕ × ℕ}
    (hc : c ∈ lam.cells \ mu.cells) :
    L.standardization c.1 c.2 = #{d ∈ lam.cells \ mu.cells | L.stdKey d < L.stdKey c} := by
  change (if (c.1, c.2) ∈ lam.cells \ mu.cells then _ else _) = _
  rw [if_pos hc]

/-- Standardization is strictly monotone in the key on the cells of `λ/μ`. -/
theorem standardization_lt_of_stdKey_lt {c d : ℕ × ℕ} (hc : c ∈ lam.cells \ mu.cells)
    (hd : d ∈ lam.cells \ mu.cells) (h : L.stdKey c < L.stdKey d) :
    L.standardization c.1 c.2 < L.standardization d.1 d.2 := by
  rw [L.standardization_apply_of_mem hc, L.standardization_apply_of_mem hd]
  refine card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
  · simp only [mem_filter] at he ⊢
    exact ⟨he.1, he.2.trans h⟩
  · simpa using hsub (mem_filter.2 ⟨hc, h⟩)

/-- The number of cells of `λ/μ` with an entry less than `v` is `N_v`, for `L` of type `ν`. -/
theorem card_filter_lt_eq_rowStart {n : ℕ} (nu : n.Partition)
    (hL : ∀ k, L.content k = partitionPart nu k) (v : ℕ) :
    #{d ∈ lam.cells \ mu.cells | L d.1 d.2 < v} = rowStart (youngDiagramOf nu) v := by
  induction v with
  | zero => simp [rowStart]
  | succ v ih =>
    rw [rowStart_youngDiagramOf_succ, ← ih, ← hL, SkewSemistandardYoungTableau.content,
      ← card_union_of_disjoint (disjoint_filter.2 fun _ _ h₁ h₂ => by omega), ← filter_or]
    congr 1
    exact filter_congr fun _ _ => by omega

/-- Standardization sends the entries `v` of a tableau of type `ν` into the `v`-th block
(Definition A1.3.5, p. 433: the book's `i`'s become `N_{i-1} + 1, …, N_i`): if `L` has type `ν`
and the cell `c` of `λ/μ` holds `v` (the book's `v + 1`), then `N_v ≤ st(L)(c) < N_{v+1}`. -/
@[enumerative_combinatorics "lem_7A1_3_p433_st_mem_block"]
theorem rowStart_le_standardization_and_lt {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau lam mu) (hL : ∀ k, L.content k = partitionPart nu k)
    {c : ℕ × ℕ} (hc : c ∈ lam.cells \ mu.cells) :
    rowStart (youngDiagramOf nu) (L c.1 c.2) ≤ L.standardization c.1 c.2 ∧
      L.standardization c.1 c.2 < rowStart (youngDiagramOf nu) (L c.1 c.2 + 1) := by
  rw [← card_filter_lt_eq_rowStart L nu hL, ← card_filter_lt_eq_rowStart L nu hL,
    L.standardization_apply_of_mem hc]
  refine ⟨card_le_card fun d hd => ?_, card_lt_card ⟨fun d hd => ?_, fun hsub => ?_⟩⟩
  · simp only [mem_filter] at hd ⊢
    refine ⟨hd.1, ?_⟩
    rw [stdKey, stdKey, Prod.Lex.toLex_lt_toLex]
    exact Or.inl hd.2
  · simp only [mem_filter] at hd ⊢
    refine ⟨hd.1, ?_⟩
    rw [stdKey, stdKey, Prod.Lex.toLex_lt_toLex] at hd
    omega
  · simpa using hsub (mem_filter.2 ⟨hc, Nat.lt_succ_self _⟩)

/-- A cell of `λ/μ` whose standardized entry lies in the `i`-th block holds `i`, for `L` of
type `ν`. -/
theorem eq_of_rowStart_le_standardization {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau lam mu) (hL : ∀ k, L.content k = partitionPart nu k)
    {c : ℕ × ℕ} (hc : c ∈ lam.cells \ mu.cells) {i : ℕ}
    (h₁ : rowStart (youngDiagramOf nu) i ≤ L.standardization c.1 c.2)
    (h₂ : L.standardization c.1 c.2 < rowStart (youngDiagramOf nu) (i + 1)) :
    L c.1 c.2 = i :=
  have h := rowStart_le_standardization_and_lt nu L hL hc
  eq_of_rowStart_le_of_lt _ h.1 h.2 h₁ h₂

/-! ### The reading word of a block -/

/-- The letters of the reading word of a filling are its entries. -/
theorem mem_readingWord {F : SkewFilling} {x : ℕ} :
    x ∈ F.readingWord ↔ ∃ c ∈ F.cells, F.entry c = x := by
  simp only [SkewFilling.readingWord, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, -, j, ⟨-, hc⟩, rfl⟩
    exact ⟨(r, j), hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.1, Nat.lt_succ_of_le (le_sup (f := Prod.fst) hc), c.2,
      ⟨Nat.lt_succ_of_le (le_sup (f := Prod.snd) hc), hc⟩, rfl⟩

/-- The reading word of a filling is strictly increasing as soon as the entries increase from
left to right along each row and from each cell to every cell in a strictly higher row. -/
theorem pairwise_lt_readingWord (F : SkewFilling)
    (hrow : ∀ r j j', (r, j) ∈ F.cells → (r, j') ∈ F.cells → j < j' →
      F.entry (r, j) < F.entry (r, j'))
    (hcol : ∀ r r' j j', (r, j) ∈ F.cells → (r', j') ∈ F.cells → r < r' →
      F.entry (r', j') < F.entry (r, j)) :
    F.readingWord.Pairwise (· < ·) := by
  rw [SkewFilling.readingWord, List.pairwise_flatMap, List.pairwise_reverse]
  refine ⟨fun r _ => ?_, List.pairwise_lt_range.imp fun {r r'} hrr' x hx y hy => ?_⟩
  · rw [List.pairwise_map, List.pairwise_filter]
    exact List.pairwise_lt_range.imp fun hjj' hj hj' =>
      hrow _ _ _ (of_decide_eq_true hj) (of_decide_eq_true hj') hjj'
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx hy
    obtain ⟨j', ⟨-, hj'⟩, rfl⟩ := hx
    obtain ⟨j, ⟨-, hj⟩, rfl⟩ := hy
    exact hcol _ _ _ _ hj hj' hrr'

/-- A strictly increasing list of `m` letters, all in `[a, a + m)`, is `a, a + 1, …, a + m - 1`;
stated through its letters: those are the values in `[a, a + m)`. -/
theorem eq_range'_of_pairwise_lt {l : List ℕ} {a m : ℕ} (hl : l.Pairwise (· < ·))
    (h : ∀ x, x ∈ l ↔ a ≤ x ∧ x < a + m) : l = List.range' a m :=
  hl.eq_of_mem_iff List.pairwise_lt_range' fun x => by rw [h, List.mem_range'_1]

/-- The cells of `λ/μ` holding `i` in `L` lie in distinct columns. -/
theorem eq_of_snd_eq (L : SkewSemistandardYoungTableau lam mu) {i : ℕ} {c d : ℕ × ℕ}
    (hc : c ∈ lam.cells \ mu.cells) (hd : d ∈ lam.cells \ mu.cells) (hci : L c.1 c.2 = i)
    (hdi : L d.1 d.2 = i) (h : c.2 = d.2) : c = d := by
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨d₁, d₂⟩ := d
  simp only at h hci hdi
  subst h
  simp only [mem_sdiff, YoungDiagram.mem_cells] at hc hd
  rcases lt_trichotomy c₁ d₁ with h₁ | rfl | h₁
  · have h₂ : L c₁ c₂ < L d₁ c₂ := L.col_strict' h₁ hd.1 hc.2
    omega
  · rfl
  · have h₂ : L d₁ c₂ < L c₁ c₂ := L.col_strict' h₁ hc.1 hd.2
    omega

/-- On the cells holding `i`, standardization is strictly increasing from left to right. -/
theorem standardization_lt_of_snd_lt (L : SkewSemistandardYoungTableau lam mu) {i : ℕ}
    {c d : ℕ × ℕ} (hc : c ∈ lam.cells \ mu.cells) (hd : d ∈ lam.cells \ mu.cells)
    (hci : L c.1 c.2 = i) (hdi : L d.1 d.2 = i) (h : c.2 < d.2) :
    L.standardization c.1 c.2 < L.standardization d.1 d.2 := by
  refine standardization_lt_of_stdKey_lt L hc hd ?_
  rw [stdKey, stdKey, Prod.Lex.toLex_lt_toLex, hci, hdi]
  exact Or.inr ⟨rfl, h⟩

/-- The cells of the partial tableau of `st(L)` formed by the entries `N_i ≤ x < N_{i+1}`
are the cells where `L` holds `i`, and there it has the entries of `st(L)`. -/
theorem restrictEntries_standardization_cells {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau lam mu) (hL : ∀ k, L.content k = partitionPart nu k)
    (i : ℕ) :
    ((SkewFilling.ofSkewSSYT L.standardization).restrictEntries (rowStart (youngDiagramOf nu) i)
        (rowStart (youngDiagramOf nu) (i + 1))).cells =
        {c ∈ lam.cells \ mu.cells | L c.1 c.2 = i} := by
  refine filter_congr fun c (hc : c ∈ lam.cells \ mu.cells) => ?_
  change rowStart _ i ≤ (if c ∈ lam.cells \ mu.cells then _ else _) ∧
    (if c ∈ lam.cells \ mu.cells then _ else _) < rowStart _ (i + 1) ↔ _
  rw [if_pos hc]
  constructor
  · exact fun h => eq_of_rowStart_le_standardization nu L hL hc h.1 h.2
  · rintro rfl
    exact rowStart_le_standardization_and_lt nu L hL hc

/-- A block of the standardization of a tableau of type `ν` reads as an increasing word (p. 433:
"the numbers increase left-to-right within each of these horizontal strips"): for `L` of type `ν`,
the partial tableau of `st(L)` formed by the entries `N_i ≤ x < N_{i+1}` (the book's
`N_{i-1} + 1, …, N_i` for its `i + 1`) has as cells the cells where `L` holds `i`, and its reading
word is `N_i, N_i + 1, …, N_{i+1} - 1`. -/
@[enumerative_combinatorics "lem_7A1_3_p433_st_block_reading"]
theorem restrictEntries_standardization_cells_and_readingWord {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau lam mu) (hL : ∀ k, L.content k = partitionPart nu k)
    (i : ℕ) :
    ((SkewFilling.ofSkewSSYT L.standardization).restrictEntries (rowStart (youngDiagramOf nu) i)
        (rowStart (youngDiagramOf nu) (i + 1))).cells =
        {c ∈ lam.cells \ mu.cells | L c.1 c.2 = i} ∧
      ((SkewFilling.ofSkewSSYT L.standardization).restrictEntries (rowStart (youngDiagramOf nu) i)
        (rowStart (youngDiagramOf nu) (i + 1))).readingWord =
        List.range' (rowStart (youngDiagramOf nu) i) (partitionPart nu i) := by
  set F := (SkewFilling.ofSkewSSYT L.standardization).restrictEntries
    (rowStart (youngDiagramOf nu) i) (rowStart (youngDiagramOf nu) (i + 1))
  have hcells : F.cells = {c ∈ lam.cells \ mu.cells | L c.1 c.2 = i} :=
    restrictEntries_standardization_cells nu L hL i
  have hmem {c : ℕ × ℕ} (hc : c ∈ F.cells) : c ∈ lam.cells \ mu.cells ∧ L c.1 c.2 = i := by
    rw [hcells] at hc
    exact mem_filter.1 hc
  have hentry {c : ℕ × ℕ} (hc : c ∈ F.cells) : F.entry c = L.standardization c.1 c.2 := by
    change (if c ∈ F.cells then (if c ∈ lam.cells \ mu.cells then _ else _) else _) = _
    rw [if_pos hc, if_pos (hmem hc).1]
  have hlt {c d : ℕ × ℕ} (hc : c ∈ F.cells) (hd : d ∈ F.cells) (h : c.2 < d.2) :
      F.entry c < F.entry d := by
    rw [hentry hc, hentry hd]
    exact standardization_lt_of_snd_lt L (hmem hc).1 (hmem hd).1 (hmem hc).2 (hmem hd).2 h
  refine ⟨hcells, eq_range'_of_pairwise_lt ?_ fun x => ?_⟩
  · refine pairwise_lt_readingWord F (fun r j j' hj hj' h => hlt hj hj' h)
      fun r r' j j' hj hj' h => hlt hj' hj ?_
    exact col_lt_of_entry_eq_of_row_lt L (hmem hj').1 (hmem hj).1
      ((hmem hj').2.trans (hmem hj).2.symm) h
  · rw [← rowStart_youngDiagramOf_succ, mem_readingWord]
    -- The entries of `F` are distinct values in `[N_i, N_{i+1})`, as many as there are values.
    have hinj : Set.InjOn F.entry F.cells := by
      intro c hc d hd h
      by_contra hcd
      rcases lt_trichotomy c.2 d.2 with h' | h' | h'
      · exact absurd h (hlt hc hd h').ne
      · exact hcd (eq_of_snd_eq L (hmem hc).1 (hmem hd).1 (hmem hc).2 (hmem hd).2 h')
      · exact absurd h (hlt hd hc h').ne'
    have hsub : F.cells.image F.entry ⊆
        Ico (rowStart (youngDiagramOf nu) i) (rowStart (youngDiagramOf nu) (i + 1)) := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      rw [hentry hc, mem_Ico, ← (hmem hc).2]
      exact rowStart_le_standardization_and_lt nu L hL (hmem hc).1
    have hcard : (Ico (rowStart (youngDiagramOf nu) i) (rowStart (youngDiagramOf nu) (i + 1))).card
        ≤ (F.cells.image F.entry).card := by
      rw [card_image_of_injOn hinj, Nat.card_Ico, rowStart_youngDiagramOf_succ, hcells, ← hL i,
        SkewSemistandardYoungTableau.content]
      omega
    rw [← mem_Ico, ← eq_of_subset_of_card_le hsub hcard, mem_image]

/-- Standardization is injective on the semistandard tableaux of shape `λ/μ` and type `ν`, in
particular on the Littlewood-Richardson tableaux of shape `λ/μ` and type `ν` (proof of
Theorem A1.3.3, p. 434: "st is injective on `𝓛_ν`"). The type must be fixed: the one-row
tableaux `0 0` and `0 1` both standardize to `0 1`. -/
@[enumerative_combinatorics "lem_7A1_3_p434_st_injOn"]
theorem standardization_injOn {n : ℕ} (nu : n.Partition) :
    Set.InjOn SkewSemistandardYoungTableau.standardization
      {L : SkewSemistandardYoungTableau lam mu | ∀ k, L.content k = partitionPart nu k} := by
  intro L hL L' hL' h
  apply DFunLike.coe_injective
  funext i j
  by_cases hc : (i, j) ∈ lam.cells \ mu.cells
  · have h' := rowStart_le_standardization_and_lt nu L' hL' hc
    rw [← h] at h'
    exact eq_of_rowStart_le_standardization nu L hL hc h'.1 h'.2
  · have hz : (i, j) ∉ lam ∨ (i, j) ∈ mu := by rwa [mem_sdiff, not_and_or, not_not] at hc
    exact (L.zeros' hz).trans (L'.zeros' hz).symm

end

end EnumerativeCombinatorics
