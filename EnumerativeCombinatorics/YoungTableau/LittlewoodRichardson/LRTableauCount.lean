/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.Evacuation.DeltaOperator
public import EnumerativeCombinatorics.YoungTableau.Evacuation.PosetEvacuation
public import EnumerativeCombinatorics.YoungTableau.Evacuation.PermSharp
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.RestrictEntries
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Relabel
public import EnumerativeCombinatorics.YoungTableau.Evacuation.PermSharpRSK
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideTableau
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideReverse
public import EnumerativeCombinatorics.YoungTableau.Knuth.TwoRowExchange
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideKnuth
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.JeuDeTaquinRule
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.JdtGrowthCount
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.DescentSet
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.Standardization
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.StraightLRTableau
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.HorizontalStrip
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.LatticeWindow
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.StandardizationJdt

/-!
# The Littlewood-Richardson rule

Let `ν ⊢ n`, let `N_i = ν_1 + ⋯ + ν_i` and let `P_ν` be the standard tableau of shape `ν` filled
row by row. This file proves the Littlewood-Richardson rule (Theorem A1.3.3 of Stanley,
*Enumerative Combinatorics* Vol. 2, p. 432): `c^λ_{μν}` is the number of semistandard tableaux of
shape `λ/μ` and type `ν` whose reverse reading word is a lattice permutation. The proof goes
through the standardizations of these Littlewood-Richardson tableaux:

* (Lemma A1.3.6, corrected) a standard tableau `T` of shape `λ/μ` with `|ν|` cells is the
  standardization of a Littlewood-Richardson tableau of type `ν` if and only if, for each
  `i < ℓ(ν)`, its partial tableau of the entries `N_i ≤ x < N_{i+2}` is jeu de taquin equivalent
  to that of `P_ν`;
* (Lemma A1.3.7) this holds if and only if `T` is jeu de taquin equivalent to `P_ν`, since the
  windows are invariant under jeu de taquin and `P_ν` is the standardization of the only
  straight-shape Littlewood-Richardson tableau of type `ν`;
* (Theorem A1.3.3) by Theorem A1.3.1 with `P = P_ν`, `c^λ_{μν}` counts the standard tableaux of
  shape `λ/μ` jeu de taquin equivalent to `P_ν`, and standardization is a bijection from the
  Littlewood-Richardson tableaux of shape `λ/μ` and type `ν` onto them.

Entries are `0`-indexed: the entry `i` stands for the book's `i + 1`.

## Main results

* `exists_isLRTableau_standardization_iff_jdtEquiv_restrictEntries`: Lemma A1.3.6.
* `exists_isLRTableau_standardization_iff_jdtEquiv`: Lemma A1.3.7.
* `lrCoeff_eq_card_isLRTableau`: Theorem A1.3.3.

## References

* [Sta99] R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Appendix 1, Section A1.3.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

variable {lam mu : YoungDiagram}

/-! ### Partitions -/

/-- The parts `ν_{m+1}` of `ν` vanish from the `ℓ(ν)`-th on. -/
theorem partitionPart_eq_zero_of_colLen_le {n : ℕ} (nu : n.Partition) {m : ℕ}
    (hm : (youngDiagramOf nu).colLen 0 ≤ m) : partitionPart nu m = 0 := by
  rw [← rowLen_youngDiagramOf]
  by_contra h
  have := YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  omega

/-! ### Partial tableaux -/

/-- Restricting the entries to `[a, c)` and then to `[a, b)`, `b ≤ c`, is restricting them to
`[a, b)`. -/
theorem restrictEntries_restrictEntries_of_le (F : SkewFilling) {a b c : ℕ} (h : b ≤ c) :
    (F.restrictEntries a c).restrictEntries a b = F.restrictEntries a b := by
  have hcells : ((F.restrictEntries a c).restrictEntries a b).cells =
      (F.restrictEntries a b).cells := by
    ext x
    simp only [SkewFilling.restrictEntries, SkewFilling.mk', mem_filter]
    grind
  refine SkewFilling.ext hcells (funext fun x => ?_)
  by_cases hx : x ∈ (F.restrictEntries a b).cells
  · have hx' := hcells ▸ hx
    rw [restrictEntries_entry_of_mem hx', restrictEntries_entry_of_mem hx,
      restrictEntries_entry_of_mem (mem_restrictEntries_cells.1 hx').1]
  · rw [SkewFilling.entry_eq_zero _ _ hx, SkewFilling.entry_eq_zero _ _ (hcells ▸ hx)]

/-! ### Lemma A1.3.6 -/

/-- Lemma A1.3.6 (p. 433), in corrected form: a standard tableau `T` of shape `λ/μ` with
`|λ/μ| = |ν|` cells is the standardization of a Littlewood-Richardson tableau of type `ν`
(`T ∈ st(𝓛_ν)`) if and only if, for `i = 1, …, k` (`k` the number of parts of `ν`, and
`N_{k+1} = N_k`), the partial tableaux formed by the entries `N_{i-1} + 1, …, N_{i+1}` of `T` and
of `P_ν` are jeu de taquin equivalent (A1.150). With `0`-indexed entries the book's entries
`N_{i-1} + 1, …, N_{i+1}` are the values `N_{i-1} ≤ x < N_{i+1}`; writing `i` for the book's
`i - 1`, the windows are `rowStart i ≤ x < rowStart (i + 2)` for `i = 0, …, k - 1`, and
`rowStart (k + 1) = rowStart k` gives `N_{k+1} = N_k`.

As printed (the condition only for `i = 1, …, k - 1`, no condition on the size) the lemma is
false: for `ν = (2)` the column `0/1` satisfies the empty condition but is no standardization of
an SSYT of type `(2)`; for `ν = (1, 1)` the column `0/1/2` satisfies (A1.150) but has three
cells. -/
@[enumerative_combinatorics "lem_7A1_3_6"]
theorem exists_isLRTableau_standardization_iff_jdtEquiv_restrictEntries {n : ℕ}
    (nu : n.Partition) (hn : (lam.cells \ mu.cells).card = n)
    (T : SkewStandardYoungTableau lam mu) :
    (∃ L : SkewSemistandardYoungTableau lam mu, IsLRTableau nu L ∧ L.standardization = T.1) ↔
      ∀ i < (youngDiagramOf nu).colLen 0,
        JdtEquiv
          ((SkewFilling.ofSkewSSYT T.1).restrictEntries (rowStart (youngDiagramOf nu) i)
            (rowStart (youngDiagramOf nu) (i + 2)))
          ((rowFilling (youngDiagramOf nu)).restrictEntries (rowStart (youngDiagramOf nu) i)
            (rowStart (youngDiagramOf nu) (i + 2))) := by
  constructor
  · rintro ⟨L, ⟨hL, -, hlat⟩, hst⟩ i -
    rw [← hst]
    refine (jdtEquiv_restrictEntries_standardization_iff nu L hL i).2 fun j => ?_
    have hlen := (length_revReadingWord L).trans hn
    rcases le_or_gt j n with hj | hj
    · rw [count_take_eq_card_filter hlen, count_take_eq_card_filter hlen]
      exact hlat j hj i
    · rw [List.take_of_length_le (by omega), ← List.take_of_length_le hlen.le,
        count_take_eq_card_filter hlen, count_take_eq_card_filter hlen]
      exact hlat n le_rfl i
  · intro hw
    have hblocks : ∀ i < (youngDiagramOf nu).colLen 0,
        JdtEquiv
          ((SkewFilling.ofSkewSSYT T.1).restrictEntries (rowStart (youngDiagramOf nu) i)
            (rowStart (youngDiagramOf nu) (i + 1)))
          ((rowFilling (youngDiagramOf nu)).restrictEntries (rowStart (youngDiagramOf nu) i)
            (rowStart (youngDiagramOf nu) (i + 1))) := by
      intro i hi
      have hle : rowStart (youngDiagramOf nu) (i + 1) ≤ rowStart (youngDiagramOf nu) (i + 2) :=
        rowStart_mono _ (Nat.le_succ _)
      have h := JdtEquiv.restrictEntries
        ((isTableau_ofSkewSSYT T).restrictEntries _ _) (hw i hi)
        (rowStart (youngDiagramOf nu) i) (rowStart (youngDiagramOf nu) (i + 1))
      rwa [restrictEntries_restrictEntries_of_le _ hle, restrictEntries_restrictEntries_of_le _ hle]
        at h
    obtain ⟨L, hL, hst⟩ :=
      (exists_content_standardization_iff_jdtEquiv_restrictEntries nu hn T).2 hblocks
    have hlen := (length_revReadingWord L).trans hn
    refine ⟨L, ⟨hL, fun i => ?_, fun j hj i => ?_⟩, hst⟩
    · rw [← count_eq_card_filter hlen, count_revReadingWord, hL]
    · rw [← count_take_eq_card_filter hlen, ← count_take_eq_card_filter hlen]
      by_cases hi : i < (youngDiagramOf nu).colLen 0
      · exact (jdtEquiv_restrictEntries_standardization_iff nu L hL i).1 (hst ▸ hw i hi) j
      · have h0 : (revReadingWord L).count (i + 1) = 0 := by
          rw [count_revReadingWord, hL, partitionPart_eq_zero_of_colLen_le nu (by omega)]
        have := (List.take_sublist j (revReadingWord L)).count_le (i + 1)
        omega

/-! ### Lemma A1.3.7 -/

/-- A standard tableau of straight shape `κ` satisfying the windows (A1.150) of `ν` is `P_ν` (proof
of Lemma A1.3.7, p. 434): by Lemma A1.3.6 it is the standardization of a Littlewood-Richardson
tableau of straight shape, which has shape `ν` and standardization `P_ν`. -/
theorem ofSkewSSYT_eq_rowFilling_of_jdtEquiv_restrictEntries
    {n : ℕ} (nu : n.Partition) {κ : YoungDiagram}
    (hn : (κ.cells \ (⊥ : YoungDiagram).cells).card = n) (U : SkewStandardYoungTableau κ ⊥)
    (hw : ∀ i < (youngDiagramOf nu).colLen 0,
      JdtEquiv
        ((SkewFilling.ofSkewSSYT U.1).restrictEntries (rowStart (youngDiagramOf nu) i)
          (rowStart (youngDiagramOf nu) (i + 2)))
        ((rowFilling (youngDiagramOf nu)).restrictEntries (rowStart (youngDiagramOf nu) i)
          (rowStart (youngDiagramOf nu) (i + 2)))) :
    SkewFilling.ofSkewSSYT U.1 = rowFilling (youngDiagramOf nu) := by
  obtain ⟨L, hL, hst⟩ :=
    (exists_isLRTableau_standardization_iff_jdtEquiv_restrictEntries nu hn U).2 hw
  obtain rfl := eq_youngDiagramOf_of_isLRTableau_bot nu L hL
  exact hst ▸ ofSkewSSYT_standardization_eq_rowFilling nu L hL

/-- Lemma A1.3.7 (p. 434): the set `st(𝓛_ν)` of standardizations of Littlewood-Richardson
tableaux of type `ν` coincides with the jeu de taquin equivalence class of `P_ν`. Stated per
shape: a standard tableau `T` of shape `λ/μ` is the standardization of a Littlewood-Richardson
tableau of shape `λ/μ` and type `ν` if and only if `T` is jeu de taquin equivalent to `P_ν`.
(Standard entries are `0`-indexed on both sides.) -/
@[enumerative_combinatorics "lem_7A1_3_7"]
theorem exists_isLRTableau_standardization_iff_jdtEquiv {n : ℕ} (nu : n.Partition)
    (T : SkewStandardYoungTableau lam mu) :
    (∃ L : SkewSemistandardYoungTableau lam mu, IsLRTableau nu L ∧ L.standardization = T.1) ↔
      JdtEquiv (SkewFilling.ofSkewSSYT T.1) (rowFilling (youngDiagramOf nu)) := by
  have hT := isTableau_ofSkewSSYT T
  have hA136 := exists_isLRTableau_standardization_iff_jdtEquiv_restrictEntries (lam := lam)
    (mu := mu) (n := n)
  constructor
  · rintro ⟨L, hL, hst⟩
    have hn := card_cells_eq_of_content nu L hL.1
    have hw := (hA136 nu hn T).1 ⟨L, hL, hst⟩
    obtain ⟨hU, hs, hTU, -⟩ := rectify_spec hT
    set U := rectify (SkewFilling.ofSkewSSYT T.1)
    obtain ⟨-, himage⟩ := JdtEquiv.isTableau_and_image_eq hT hTU
    have hcard : U.cells.card = (SkewFilling.ofSkewSSYT T.1).cells.card :=
      JdtEquiv.card_cells_eq hT hTU
    obtain ⟨U', hU'⟩ : ∃ U' : SkewStandardYoungTableau ⟨U.cells, hs⟩ ⊥,
        SkewFilling.ofSkewSSYT U'.1 = U :=
      ⟨_, ofSkewSSYT_toSkewSYT U
        ⟨hU, by rw [himage, image_entry_ofSkewSSYT, hcard, ofSkewSSYT_cells]⟩ bot_le
        (by rw [YoungDiagram.cells_bot, sdiff_empty])⟩
    have hn' : ((⟨U.cells, hs⟩ : YoungDiagram).cells \ (⊥ : YoungDiagram).cells).card = n := by
      simpa using hcard.trans hn
    have hP := ofSkewSSYT_eq_rowFilling_of_jdtEquiv_restrictEntries nu hn' U'
      fun i hi => by
        rw [hU']
        exact (JdtEquiv.restrictEntries hU (JdtEquiv.symm hT hTU) _ _).trans (hw i hi)
    rwa [← hP, hU']
  · intro h
    have hn : (lam.cells \ mu.cells).card = n := by
      rw [← ofSkewSSYT_cells, ← JdtEquiv.card_cells_eq hT h]
      exact card_cells_youngDiagramOf nu
    exact (hA136 nu hn T).2 fun i _ => JdtEquiv.restrictEntries hT h _ _

/-! ### Theorem A1.3.3 -/

/-- The Littlewood-Richardson rule (Theorem A1.3.3, p. 432): the Littlewood-Richardson
coefficient `c^λ_{μν}` is the number of semistandard tableaux of shape `λ/μ` and type `ν` whose
reverse reading word is a lattice permutation (with the letters `0, 1, …` for the book's
`1, 2, …`). -/
@[enumerative_combinatorics "thm_7A1_3_3"]
theorem lrCoeff_eq_card_isLRTableau {n : ℕ} (nu : n.Partition) :
    lrCoeff lam mu (youngDiagramOf nu) =
      Nat.card {T : SkewSemistandardYoungTableau lam mu // IsLRTableau nu T} := by
  rw [lrCoeff_eq_card_jdtEquiv lam mu (youngDiagramOf nu)
    ⟨rowReadingTableau _, isStandardTableau_rowReadingTableau _⟩]
  congr 1
  have hA137 := exists_isLRTableau_standardization_iff_jdtEquiv (lam := lam) (mu := mu) nu
  let f : {L : SkewSemistandardYoungTableau lam mu // IsLRTableau nu L} →
      {T : SkewStandardYoungTableau lam mu //
        JdtEquiv (SkewFilling.ofSkewSSYT T.1)
          (SkewFilling.ofSSYT (⟨rowReadingTableau _, isStandardTableau_rowReadingTableau _⟩ :
            StandardYoungTableau (youngDiagramOf nu)).1)} := fun L =>
    ⟨⟨L.1.standardization, isSkewStandardTableau_standardization L.1⟩,
      (hA137 _).1 ⟨L.1, L.2, rfl⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun L L' h => ?_, fun T => ?_⟩)).symm
  · exact Subtype.ext (standardization_injOn nu L.2.1 L'.2.1 (congrArg (·.1.1) h))
  · obtain ⟨L, hL, hst⟩ := (hA137 T.1).2 T.2
    exact ⟨⟨L, hL⟩, Subtype.ext (Subtype.ext hst)⟩

end

end EnumerativeCombinatorics
