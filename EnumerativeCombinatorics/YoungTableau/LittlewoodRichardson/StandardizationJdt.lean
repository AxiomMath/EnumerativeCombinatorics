/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.ReadingOrder
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.HorizontalStrip
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Rectify
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideTableau
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideReverse
public import EnumerativeCombinatorics.YoungTableau.Knuth.TwoRowExchange
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideKnuth
public import EnumerativeCombinatorics.YoungTableau.Evacuation.DeltaOperator
public import EnumerativeCombinatorics.YoungTableau.Evacuation.PosetEvacuation
public import EnumerativeCombinatorics.YoungTableau.Evacuation.PermSharp
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.RestrictEntries
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Relabel
public import EnumerativeCombinatorics.YoungTableau.Evacuation.PermSharpRSK
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.Standardization

/-!
# Standardizations of tableaux of type `ν`, block by block

The first step of the proof of Lemma A1.3.6 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), pp. 433-434. Let `ν ⊢ n`, with partial sums `N_i = ν_1 + ⋯ + ν_i`, and let `T`
be a standard tableau of shape `λ/μ` with `n` cells. Write `B_i(T)` for the partial tableau of the
entries `N_i ≤ x < N_{i+1}` of `T`. Then `T` is the standardization of a semistandard tableau of
type `ν` if and only if `B_i(T)` is jeu de taquin equivalent to `B_i(P_ν)`, row `i` of `P_ν`, for
every row `i` of `ν`.

The proof rests on a one-row criterion: a tableau `F` is jeu de taquin equivalent to a tableau `G`
whose reading word is increasing if and only if `F` and `G` have the same reading word. Indeed an
increasing word is Knuth equivalent only to itself, since no Knuth transformation applies to it;
so if `F ~ G` then the common rectification has the reading word of `G`, hence so does `F`, and
conversely two tableaux with the same reading word have the same rectification.

For the converse direction of the lemma, the block index `L(c)` of a cell `c` (the `i` with
`N_i ≤ T(c) < N_{i+1}`) defines a semistandard tableau of type `ν`: within a block the reading word
increases, so a lower cell holds a smaller entry, two cells of one block lie in distinct columns,
and within a block the order of the entries is the order of the columns. Hence `st(L) = T`.

## Main results

* `jdtEquiv_iff_readingWord_eq`: the one-row criterion.
* `exists_content_standardization_iff_jdtEquiv_restrictEntries`: the block condition.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

variable {lam mu : YoungDiagram}

/-! ### The one-row criterion -/

/-- A tableau `F` is jeu de taquin equivalent to a tableau `G` with an increasing reading word if
and only if `F` and `G` have the same reading word (proof of Lemma A1.3.6, p. 434). -/
theorem jdtEquiv_iff_readingWord_eq {F G : SkewFilling} (hF : F.IsTableau) (hG : G.IsTableau)
    (hw : G.readingWord.Pairwise (· < ·)) : JdtEquiv F G ↔ F.readingWord = G.readingWord := by
  obtain ⟨hFt, hFs, hFj, hFu⟩ := rectify_spec hF
  obtain ⟨hGt, hGs, hGj, -⟩ := rectify_spec hG
  have hG' : (rectify G).readingWord = G.readingWord :=
    eq_of_knuthEquiv_of_pairwise (knuthEquiv_readingWord_rectify hG) (Or.inr hw)
  constructor
  · intro h
    have hFG : rectify G = rectify F := hFu _ hGt hGs (h.trans hGj)
    have hF' := knuthEquiv_readingWord_rectify hF
    rw [← hFG, hG'] at hF'
    exact (eq_of_knuthEquiv_of_pairwise hF' (Or.inl hw)).symm
  · intro h
    have hK : KnuthEquiv (rectify F).readingWord (rectify G).readingWord :=
      Relation.EqvGen.trans _ _ _ (knuthEquiv_readingWord_rectify hF)
        (h ▸ Relation.EqvGen.symm _ _ (knuthEquiv_readingWord_rectify hG))
    have hFG := SkewFilling.eq_of_isStraight_of_knuthEquiv hFt hFs hGt hGs hK
    exact hFj.trans (hFG ▸ JdtEquiv.symm hG hGj)

/-! ### Standard tableaux -/

section Standard

variable (T : SkewStandardYoungTableau lam mu)

/-- The values of the standard tableau `T` on `λ/μ` are `0, …, N - 1`. -/
theorem image_eq_range_of_skewStandardYoungTableau :
    (lam.cells \ mu.cells).image (fun c : ℕ × ℕ => T.1 c.1 c.2) =
      range (lam.cells \ mu.cells).card := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (T.entry_lt hc)
  · rw [card_image_of_injOn fun c hc d hd => eq_of_entry_eq T hc hd, card_range]

/-- Counting the cells of a standard tableau by a condition on their entries. -/
theorem card_filter_of_skewStandardYoungTableau (p : ℕ → Prop) [DecidablePred p] :
    #{c ∈ lam.cells \ mu.cells | p (T.1 c.1 c.2)} =
      #{x ∈ range (lam.cells \ mu.cells).card | p x} := by
  rw [← image_eq_range_of_skewStandardYoungTableau T, filter_image,
    card_image_of_injOn fun c hc d hd =>
      eq_of_entry_eq T (filter_subset _ _ hc) (filter_subset _ _ hd)]

/-- The entry of a cell of a standard tableau is the number of smaller entries. -/
theorem card_filter_lt_of_skewStandardYoungTableau {c : ℕ × ℕ} (hc : c ∈ lam.cells \ mu.cells) :
    #{d ∈ lam.cells \ mu.cells | T.1 d.1 d.2 < T.1 c.1 c.2} = T.1 c.1 c.2 := by
  rw [card_filter_of_skewStandardYoungTableau T (· < T.1 c.1 c.2),
    show {x ∈ range (lam.cells \ mu.cells).card | x < T.1 c.1 c.2} = range (T.1 c.1 c.2) by
      ext x
      have := T.entry_lt hc
      simp only [mem_filter, mem_range]
      omega, card_range]

end Standard

/-- The cells of a partial tableau of a semistandard tableau. -/
theorem mem_restrictEntries_ofSkewSSYT_cells {T : SkewSemistandardYoungTableau lam mu}
    {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ ((SkewFilling.ofSkewSSYT T).restrictEntries a b).cells ↔
      c ∈ lam.cells \ mu.cells ∧ a ≤ T c.1 c.2 ∧ T c.1 c.2 < b := by
  change c ∈ (lam.cells \ mu.cells).filter (fun c => a ≤ (SkewFilling.ofSkewSSYT T).entry c ∧
    (SkewFilling.ofSkewSSYT T).entry c < b) ↔ _
  rw [mem_filter]
  exact and_congr_right fun hc => by
    rw [show (SkewFilling.ofSkewSSYT T).entry c = T c.1 c.2 from if_pos hc]

/-- The entries of a partial tableau of a semistandard tableau. -/
theorem restrictEntries_ofSkewSSYT_entry {T : SkewSemistandardYoungTableau lam mu} {a b : ℕ}
    {c : ℕ × ℕ} (hc : c ∈ ((SkewFilling.ofSkewSSYT T).restrictEntries a b).cells) :
    ((SkewFilling.ofSkewSSYT T).restrictEntries a b).entry c = T c.1 c.2 := by
  change (if _ then (SkewFilling.ofSkewSSYT T).entry c else 0) = _
  split_ifs with h
  · exact if_pos (mem_restrictEntries_ofSkewSSYT_cells.1 hc).1
  · exact absurd hc h

/-! ### The partial sums `N_i` and the block index -/

/-- `N_i ≤ |ν|`. -/
theorem rowStart_le_card (nu : YoungDiagram) (i : ℕ) : rowStart nu i ≤ #nu.cells :=
  (card_filter_fst_lt nu i).symm.trans_le (card_filter_le _ _)

/-- `N_k = |ν|` for `k` the number of rows of `ν`. -/
theorem rowStart_colLen (nu : YoungDiagram) : rowStart nu (nu.colLen 0) = #nu.cells := by
  rw [rowStart, ← card_filter_fst_lt, filter_true_of_mem]
  intro d hd
  exact (YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hd)).trans_le
    (nu.colLen_anti 0 d.2 (Nat.zero_le _))

/-- The block index of a value `x < |ν|`: the row `i` of `ν` with `N_i ≤ x < N_{i+1}`. -/
def rowBlockIndex (nu : YoungDiagram) (x : ℕ) : ℕ :=
  Nat.findGreatest (fun i => rowStart nu i ≤ x) (nu.colLen 0)

/-- The block index is monotone. -/
theorem rowBlockIndex_mono (nu : YoungDiagram) : Monotone (rowBlockIndex nu) :=
  fun _ _ h => Nat.findGreatest_mono_left (fun _ hi => hi.trans h) _

/-- A value `x < |ν|` lies in the block of its block index, a row of `ν`. -/
theorem rowBlockIndex_spec (nu : YoungDiagram) {x : ℕ} (hx : x < rowStart nu (nu.colLen 0)) :
    rowBlockIndex nu x < nu.colLen 0 ∧ rowStart nu (rowBlockIndex nu x) ≤ x ∧
      x < rowStart nu (rowBlockIndex nu x + 1) := by
  have hP : rowStart nu (rowBlockIndex nu x) ≤ x :=
    Nat.findGreatest_spec (P := fun i => rowStart nu i ≤ x) (m := 0) (Nat.zero_le _)
      (by simp [rowStart])
  have hlt : rowBlockIndex nu x < nu.colLen 0 := by
    refine (Nat.findGreatest_le (P := fun i => rowStart nu i ≤ x) _).lt_of_ne fun h => ?_
    rw [rowBlockIndex, h] at hP
    omega
  exact ⟨hlt, hP, not_le.1 (Nat.findGreatest_is_greatest (P := fun i => rowStart nu i ≤ x)
    (Nat.lt_succ_self _) hlt)⟩

/-- The block index of `x < |ν|` is the `v` with `N_v ≤ x < N_{v+1}`. -/
theorem rowBlockIndex_eq_iff (nu : YoungDiagram) {x : ℕ} (hx : x < rowStart nu (nu.colLen 0))
    (v : ℕ) : rowBlockIndex nu x = v ↔ rowStart nu v ≤ x ∧ x < rowStart nu (v + 1) := by
  obtain ⟨-, h₁, h₂⟩ := rowBlockIndex_spec nu hx
  refine ⟨fun h => h ▸ ⟨h₁, h₂⟩, fun ⟨h₃, h₄⟩ => ?_⟩
  rcases lt_trichotomy (rowBlockIndex nu x) v with h | h | h
  · have := rowStart_mono nu (show rowBlockIndex nu x + 1 ≤ v by omega)
    omega
  · exact h
  · have := rowStart_mono nu (show v + 1 ≤ rowBlockIndex nu x by omega)
    omega

/-! ### The tableau with `i`'s in row `i` -/

/-- The tableau of shape `ν` with `i` in every cell of row `i`. -/
def rowIndexTableau (nu : YoungDiagram) : SkewSemistandardYoungTableau nu ⊥ where
  inner_le := bot_le
  entry i j := if (i, j) ∈ nu then i else 0
  row_weak' := by
    intro i j₁ j₂ hj h₂ _
    rw [if_pos (nu.up_left_mem le_rfl hj.le h₂), if_pos h₂]
  col_strict' := by
    intro i₁ i₂ j hi h₂ _
    rw [if_pos (nu.up_left_mem hi.le le_rfl h₂), if_pos h₂]
    exact hi
  zeros' := by
    rintro i j (h | h)
    · rw [if_neg h]
    · exact absurd h (YoungDiagram.notMem_bot _)

/-- The tableau with `i`'s in row `i` has type `ν`. -/
theorem content_rowIndexTableau (nu : YoungDiagram) (k : ℕ) :
    (rowIndexTableau nu).content k = nu.rowLen k := by
  rw [YoungDiagram.rowLen_eq_card, SkewSemistandardYoungTableau.content, YoungDiagram.row,
    YoungDiagram.cells_bot, sdiff_empty]
  congr 1
  refine filter_congr fun c hc => ?_
  change (if (c.1, c.2) ∈ nu then c.1 else 0) = k ↔ _
  rw [if_pos ((YoungDiagram.mem_cells _).1 hc)]

/-- The standardization of the tableau with `i`'s in row `i` is `P_ν`. -/
theorem ofSkewSSYT_standardization_rowIndexTableau (nu : YoungDiagram) :
    SkewFilling.ofSkewSSYT (rowIndexTableau nu).standardization = rowFilling nu := by
  ext c
  · change c ∈ nu.cells \ (⊥ : YoungDiagram).cells ↔ c ∈ nu.cells
    simp
  · change (if c ∈ nu.cells \ (⊥ : YoungDiagram).cells then
        (if (c.1, c.2) ∈ nu.cells \ (⊥ : YoungDiagram).cells then
          #{d ∈ nu.cells \ (⊥ : YoungDiagram).cells |
            (rowIndexTableau nu).stdKey d < (rowIndexTableau nu).stdKey (c.1, c.2)} else 0)
        else 0) =
      if c ∈ nu.cells then (if (c.1, c.2) ∈ nu then lexRank nu.cells (c.1, c.2) else 0) else 0
    simp only [YoungDiagram.cells_bot, sdiff_empty, Prod.mk.eta, YoungDiagram.mem_cells]
    split_ifs with hc
    · rw [lexRank]
      congr 1
      refine filter_congr fun d hd => ?_
      have hd' : (d.1, d.2) ∈ nu := (YoungDiagram.mem_cells _).1 hd
      simp only [SkewSemistandardYoungTableau.stdKey]
      change toLex ((if (d.1, d.2) ∈ nu then d.1 else 0), d.2) <
          toLex ((if (c.1, c.2) ∈ nu then c.1 else 0), c.2) ↔ _
      rw [if_pos hd', if_pos hc]
    · rfl

/-! ### Recovering a tableau of type `ν` from its standardization -/

/-- A cell of `λ` outside `μ` and a cell weakly to its upper left outside `μ` both lie in `λ/μ`. -/
theorem mem_cells_sdiff_of_le {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j' ≤ j) (h : (i, j) ∈ lam)
    (h' : (i', j') ∉ mu) :
    (i', j') ∈ lam.cells \ mu.cells ∧ (i, j) ∈ lam.cells \ mu.cells :=
  ⟨mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 (lam.up_left_mem hi hj h), h'⟩,
    mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 h,
      fun h'' => h' (mu.up_left_mem hi hj ((YoungDiagram.mem_cells _).1 h''))⟩⟩

section OfPairwise

variable {n : ℕ} (nu : n.Partition) (T : SkewStandardYoungTableau lam mu)

/-- The entries of a standard tableau with `|ν|` cells are below `N_k = |ν|`. -/
theorem entry_lt_rowStart_colLen (hn : (lam.cells \ mu.cells).card = n) {c : ℕ × ℕ}
    (hc : c ∈ lam.cells \ mu.cells) :
    T.1 c.1 c.2 < rowStart (youngDiagramOf nu) ((youngDiagramOf nu).colLen 0) := by
  rw [rowStart_colLen, card_cells_youngDiagramOf nu, ← hn]
  exact T.entry_lt hc

variable (hn : (lam.cells \ mu.cells).card = n)
  (h : ∀ i < (youngDiagramOf nu).colLen 0,
    ((SkewFilling.ofSkewSSYT T.1).restrictEntries (rowStart (youngDiagramOf nu) i)
      (rowStart (youngDiagramOf nu) (i + 1))).readingWord.Pairwise (· < ·))

include hn h

/-- Within a block of `T`, a cell in a lower row holds a smaller entry. -/
theorem entry_lt_of_blockIndex_eq_of_fst_lt {c d : ℕ × ℕ} (hc : c ∈ lam.cells \ mu.cells)
    (hd : d ∈ lam.cells \ mu.cells)
    (hcd : rowBlockIndex (youngDiagramOf nu) (T.1 c.1 c.2) =
      rowBlockIndex (youngDiagramOf nu) (T.1 d.1 d.2))
    (hrow : c.1 < d.1) : T.1 d.1 d.2 < T.1 c.1 c.2 := by
  obtain ⟨hv, h₁, h₂⟩ := rowBlockIndex_spec _ (entry_lt_rowStart_colLen nu T hn hc)
  obtain ⟨-, h₃, h₄⟩ := rowBlockIndex_spec _ (entry_lt_rowStart_colLen nu T hn hd)
  rw [← hcd] at h₃ h₄
  have hc' := mem_restrictEntries_ofSkewSSYT_cells.2 ⟨hc, h₁, h₂⟩
  have hd' := mem_restrictEntries_ofSkewSSYT_cells.2 ⟨hd, h₃, h₄⟩
  have := entry_lt_of_readsBefore (h _ hv) hd' hc' (Or.inl hrow)
  rwa [restrictEntries_ofSkewSSYT_entry hc', restrictEntries_ofSkewSSYT_entry hd'] at this

/-- Two cells of one block of `T` lie in distinct columns. -/
theorem rowBlockIndex_ne_of_snd_eq_of_fst_lt {c d : ℕ × ℕ} (hc : c ∈ lam.cells \ mu.cells)
    (hd : d ∈ lam.cells \ mu.cells) (hcol : c.2 = d.2) (hrow : c.1 < d.1) :
    rowBlockIndex (youngDiagramOf nu) (T.1 c.1 c.2) ≠
      rowBlockIndex (youngDiagramOf nu) (T.1 d.1 d.2) := by
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨d₁, d₂⟩ := d
  obtain rfl : c₂ = d₂ := hcol
  exact fun hcd => lt_asymm (entry_lt_of_blockIndex_eq_of_fst_lt nu T hn h hc hd hcd hrow)
    (T.1.col_strict' hrow (mem_sdiff.1 hd).1 (mem_sdiff.1 hc).2)

/-- Within a block of `T`, the entries increase with the columns. -/
theorem entry_lt_of_blockIndex_eq_of_snd_lt {c d : ℕ × ℕ} (hc : c ∈ lam.cells \ mu.cells)
    (hd : d ∈ lam.cells \ mu.cells)
    (hcd : rowBlockIndex (youngDiagramOf nu) (T.1 c.1 c.2) =
      rowBlockIndex (youngDiagramOf nu) (T.1 d.1 d.2))
    (hlt : d.2 < c.2) : T.1 d.1 d.2 < T.1 c.1 c.2 := by
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨d₁, d₂⟩ := d
  rcases lt_trichotomy d₁ c₁ with hr | rfl | hr
  · exact entry_lt_of_lt_of_le T.1 (mem_sdiff.1 hc).1 (mem_sdiff.1 hd).2 hr hlt.le
  · refine (T.1.row_weak' hlt (mem_sdiff.1 hc).1 (mem_sdiff.1 hd).2).lt_of_ne fun he => ?_
    have := eq_of_entry_eq T hd hc he
    simp only [Prod.mk.injEq] at this
    omega
  · exact entry_lt_of_blockIndex_eq_of_fst_lt nu T hn h hc hd hcd hr

/-- The tableau holding in each cell `c` of `λ/μ` the block index of `T(c)`. -/
def blockIndexTableau : SkewSemistandardYoungTableau lam mu where
  inner_le := T.1.inner_le
  entry i j :=
    if (i, j) ∈ lam.cells \ mu.cells then rowBlockIndex (youngDiagramOf nu) (T.1 i j) else 0
  row_weak' := by
    intro i j₁ j₂ hj h₂ h₁
    obtain ⟨h₁', h₂'⟩ := mem_cells_sdiff_of_le le_rfl hj.le h₂ h₁
    rw [if_pos h₁', if_pos h₂']
    exact rowBlockIndex_mono _ (T.1.row_weak' hj h₂ h₁)
  col_strict' := by
    intro i₁ i₂ j hi h₂ h₁
    obtain ⟨h₁', h₂'⟩ := mem_cells_sdiff_of_le hi.le le_rfl h₂ h₁
    rw [if_pos h₁', if_pos h₂']
    exact (rowBlockIndex_mono _ (T.1.col_strict' hi h₂ h₁).le).lt_of_ne
      (rowBlockIndex_ne_of_snd_eq_of_fst_lt nu T hn h h₁' h₂' rfl hi)
  zeros' := by
    intro i j hij
    rw [if_neg]
    rcases hij with hij | hij <;> simp [hij]

/-- The entry of `blockIndexTableau` at a cell `c` of `λ/μ` is the block index of `T(c)`. -/
theorem blockIndexTableau_apply {c : ℕ × ℕ} (hc : c ∈ lam.cells \ mu.cells) :
    blockIndexTableau nu T hn h c.1 c.2 = rowBlockIndex (youngDiagramOf nu) (T.1 c.1 c.2) :=
  if_pos hc

/-- The standardization key of `blockIndexTableau` orders the cells as `T` does. -/
theorem stdKey_blockIndexTableau_lt_iff {c d : ℕ × ℕ} (hd : d ∈ lam.cells \ mu.cells)
    (hc : c ∈ lam.cells \ mu.cells) :
    (blockIndexTableau nu T hn h).stdKey d < (blockIndexTableau nu T hn h).stdKey c ↔
      T.1 d.1 d.2 < T.1 c.1 c.2 := by
  rw [SkewSemistandardYoungTableau.stdKey, SkewSemistandardYoungTableau.stdKey,
    blockIndexTableau_apply nu T hn h hd, blockIndexTableau_apply nu T hn h hc,
    Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h' | ⟨h', h''⟩)
    · by_contra hle
      exact (rowBlockIndex_mono _ (not_lt.1 hle)).not_gt h'
    · exact entry_lt_of_blockIndex_eq_of_snd_lt nu T hn h hc hd h'.symm h''
  · intro h'
    rcases (rowBlockIndex_mono _ h'.le).lt_or_eq with h₁ | h₁
    · exact Or.inl h₁
    refine Or.inr ⟨h₁, ?_⟩
    rcases lt_trichotomy d.2 c.2 with h₂ | h₂ | h₂
    · exact h₂
    · exfalso
      rcases lt_trichotomy d.1 c.1 with h₃ | h₃ | h₃
      · exact rowBlockIndex_ne_of_snd_eq_of_fst_lt nu T hn h hd hc h₂ h₃ h₁
      · exact h'.ne (by rw [show d = c from Prod.ext h₃ h₂])
      · exact rowBlockIndex_ne_of_snd_eq_of_fst_lt nu T hn h hc hd h₂.symm h₃ h₁.symm
    · exact absurd (entry_lt_of_blockIndex_eq_of_snd_lt nu T hn h hd hc h₁ h₂) (lt_asymm h')

/-- `blockIndexTableau` has type `ν`: its block `v` has `N_{v+1} - N_v = ν_v` cells. -/
theorem content_blockIndexTableau (v : ℕ) :
    (blockIndexTableau nu T hn h).content v = partitionPart nu v := by
  rw [SkewSemistandardYoungTableau.content]
  have hfilter : {c ∈ lam.cells \ mu.cells | blockIndexTableau nu T hn h c.1 c.2 = v} =
      {c ∈ lam.cells \ mu.cells | rowStart (youngDiagramOf nu) v ≤ T.1 c.1 c.2 ∧
        T.1 c.1 c.2 < rowStart (youngDiagramOf nu) (v + 1)} :=
    filter_congr fun c hc => by
      rw [blockIndexTableau_apply nu T hn h hc,
        rowBlockIndex_eq_iff _ (entry_lt_rowStart_colLen nu T hn hc)]
  have hIco : {x ∈ range (lam.cells \ mu.cells).card | rowStart (youngDiagramOf nu) v ≤ x ∧
      x < rowStart (youngDiagramOf nu) (v + 1)} =
      Ico (rowStart (youngDiagramOf nu) v) (rowStart (youngDiagramOf nu) (v + 1)) := by
    have := (rowStart_le_card (youngDiagramOf nu) (v + 1)).trans_eq
      ((card_cells_youngDiagramOf nu).trans hn.symm)
    ext x
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hfilter, card_filter_of_skewStandardYoungTableau T (fun x =>
      rowStart (youngDiagramOf nu) v ≤ x ∧ x < rowStart (youngDiagramOf nu) (v + 1)),
    hIco, Nat.card_Ico, rowStart_succ, Nat.add_sub_cancel_left, partitionPart_eq_rowLen]

/-- The standardization of `blockIndexTableau` is `T`. -/
theorem standardization_blockIndexTableau :
    (blockIndexTableau nu T hn h).standardization = T.1 := by
  refine DFunLike.coe_injective (funext fun i => funext fun j => ?_)
  change (if (i, j) ∈ lam.cells \ mu.cells then
    #{d ∈ lam.cells \ mu.cells | (blockIndexTableau nu T hn h).stdKey d <
      (blockIndexTableau nu T hn h).stdKey (i, j)} else 0) = T.1 i j
  split_ifs with hc
  · rw [← card_filter_lt_of_skewStandardYoungTableau T hc]
    exact congrArg card (filter_congr fun d hd => stdKey_blockIndexTableau_lt_iff nu T hn h hd hc)
  · refine (T.1.zeros' ?_).symm
    simpa only [mem_sdiff, YoungDiagram.mem_cells, not_and_or, not_not] using hc

end OfPairwise

/-- A standard tableau `T` of shape `λ/μ` with `|ν|` cells whose blocks `N_i ≤ x < N_{i+1}` all
have increasing reading words is the standardization of a semistandard tableau of type `ν`: the
tableau holding in each cell `c` the block index of `T(c)` (proof of Lemma A1.3.6, p. 433). -/
theorem exists_content_standardization_of_pairwise {n : ℕ} (nu : n.Partition)
    (hn : (lam.cells \ mu.cells).card = n) (T : SkewStandardYoungTableau lam mu)
    (h : ∀ i < (youngDiagramOf nu).colLen 0,
      ((SkewFilling.ofSkewSSYT T.1).restrictEntries (rowStart (youngDiagramOf nu) i)
        (rowStart (youngDiagramOf nu) (i + 1))).readingWord.Pairwise (· < ·)) :
    ∃ L : SkewSemistandardYoungTableau lam mu,
      (∀ k, L.content k = partitionPart nu k) ∧ L.standardization = T.1 :=
  ⟨blockIndexTableau nu T hn h, content_blockIndexTableau nu T hn h,
    standardization_blockIndexTableau nu T hn h⟩

/-! ### The block condition -/

/-- The block condition of the proof of Lemma A1.3.6 (pp. 433-434): a standard tableau `T` of
shape `λ/μ` with `|λ/μ| = |ν|` cells is the standardization of some semistandard tableau of type
`ν` (not necessarily a Littlewood-Richardson one) if and only if, for each row `i` of `ν`, the
partial tableau formed by the entries `N_i ≤ x < N_{i+1}` of `T` (the book's
`N_{i-1} + 1, …, N_i` for its row `i`) is jeu de taquin equivalent to the same partial tableau of
`P_ν`, which is row `i` of `P_ν` ((A1.149)). The size hypothesis is implicit in the book: without
it, `ν = (1)` and the column `T = 0/1` satisfy the condition. -/
@[enumerative_combinatorics "lem_7A1_3_p433_st_blocks"]
theorem exists_content_standardization_iff_jdtEquiv_restrictEntries {n : ℕ} (nu : n.Partition)
    (hn : (lam.cells \ mu.cells).card = n) (T : SkewStandardYoungTableau lam mu) :
    (∃ L : SkewSemistandardYoungTableau lam mu,
        (∀ k, L.content k = partitionPart nu k) ∧ L.standardization = T.1) ↔
      ∀ i < (youngDiagramOf nu).colLen 0,
        JdtEquiv
          ((SkewFilling.ofSkewSSYT T.1).restrictEntries (rowStart (youngDiagramOf nu) i)
            (rowStart (youngDiagramOf nu) (i + 1)))
          ((rowFilling (youngDiagramOf nu)).restrictEntries (rowStart (youngDiagramOf nu) i)
            (rowStart (youngDiagramOf nu) (i + 1))) := by
  have hst := ofSkewSSYT_standardization_rowIndexTableau (youngDiagramOf nu)
  have hL₀ : ∀ k, (rowIndexTableau (youngDiagramOf nu)).content k = partitionPart nu k :=
    fun k => by rw [content_rowIndexTableau, partitionPart_eq_rowLen]
  have hGw : ∀ i, ((rowFilling (youngDiagramOf nu)).restrictEntries (rowStart (youngDiagramOf nu) i)
      (rowStart (youngDiagramOf nu) (i + 1))).readingWord =
        List.range' (rowStart (youngDiagramOf nu) i) (partitionPart nu i) := fun i => by
    rw [← hst]
    exact (restrictEntries_standardization_cells_and_readingWord nu _ hL₀ i).2
  have hGt : ∀ i, ((rowFilling (youngDiagramOf nu)).restrictEntries
      (rowStart (youngDiagramOf nu) i) (rowStart (youngDiagramOf nu) (i + 1))).IsTableau :=
    fun i => by
      rw [← hst]
      exact (isTableau_ofSkewSSYT
        ⟨_, isSkewStandardTableau_standardization _⟩).restrictEntries _ _
  have hcrit : ∀ i, JdtEquiv
      ((SkewFilling.ofSkewSSYT T.1).restrictEntries (rowStart (youngDiagramOf nu) i)
        (rowStart (youngDiagramOf nu) (i + 1)))
      ((rowFilling (youngDiagramOf nu)).restrictEntries (rowStart (youngDiagramOf nu) i)
        (rowStart (youngDiagramOf nu) (i + 1))) ↔
      ((SkewFilling.ofSkewSSYT T.1).restrictEntries (rowStart (youngDiagramOf nu) i)
        (rowStart (youngDiagramOf nu) (i + 1))).readingWord =
        List.range' (rowStart (youngDiagramOf nu) i) (partitionPart nu i) := fun i => by
    rw [jdtEquiv_iff_readingWord_eq ((isTableau_ofSkewSSYT T).restrictEntries _ _) (hGt i)
      (by rw [hGw i]; exact List.pairwise_lt_range'), hGw i]
  simp only [hcrit]
  constructor
  · rintro ⟨L, hL, hLT⟩ i -
    rw [← hLT]
    exact (restrictEntries_standardization_cells_and_readingWord nu L hL i).2
  · intro h
    refine exists_content_standardization_of_pairwise nu hn T fun i hi => ?_
    rw [h i hi]
    exact List.pairwise_lt_range'

end

end EnumerativeCombinatorics
