/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic

/-!
# Chains of Young diagrams and slide sequences

Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 423: the boxes of a Young diagram can be removed one corner at a time, so
valid sequences of inner slides exist; and a chain `c 0 ⊆ c 1 ⊆ ⋯ ⊆ c m` of Young diagrams, each
with one cell more than the one before, encodes a standard tableau of shape `c m / c 0`.

## Main results

* `exists_isInnerSlideSeq`: a valid sequence of `|μ|` inner slides into `μ` exists.
* `ofChain_isStandard`: `ofChain c m` is the standard tableau with cells `c m \ c 0` whose
  cell added in the step from `c i` to `c (i + 1)` holds `i`.

## Implementation notes

The slide sequence is built by induction on the number of cells: a maximal cell `b` of a finite
lower set `S` is a corner, `S.erase b` is again a lower set, and `b` followed by a sequence for
`S.erase b` is a sequence for `S`.

## Jeu de taquin growth diagrams

Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), "Jeu de Taquin" (by S. Fomin), pp. 422-425: a complete sequence of inner
slides of a standard skew tableau ends in its rectification, whatever the order (p. 424); the
shapes of a jeu de taquin growth diagram are Young diagrams, each edge adding one box (p. 424);
the local rule (A1.136) of Proposition A1.2.7; and the symmetry of jeu de taquin (p. 425): the
recording tableau is the rectification of the tableau encoded by the upper-right side.

### Conventions

* Cells are `0`-indexed `(row, column)` pairs, row `0` on top; a standard tableau with `N` cells
  has entries `0, …, N - 1` (the book's `1, …, N`).
* A standard tableau `T` of shape `λ/μ` is Chapter 7's `SkewStandardYoungTableau lam mu`, read as
  a filling by `SkewFilling.ofSkewSSYT T.1`.
* A sequence of slides into the boxes `bs[0], bs[1], …` of `μ`, one corner of the current inner
  shape at a time, is `IsInnerSlideSeq mu.cells bs`; slides into a corner with no box of the
  tableau to its right or below it (which move nothing) are allowed.
* The vertex `(k, j)` of the growth diagram is `jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j`:
  `k` slides done, the entries `< j` placed. In Figure A1-11 it lies `|μ| - k` steps up-left and
  `j` steps up-right of the bottom vertex, so a rhombus has `ρ = (k, j + 1)` on top,
  `μ = (k, j)` on the left, `λ = (k + 1, j + 1)` on the right and `ν = (k + 1, j)` at the bottom.
  The upper-left side (`k = 0`) encodes `T`, the lower-left side (`j = 0`) the recording
  tableau `R`, the lower-right side (`k = |μ|`) `jdt(T)` and the upper-right side
  (`j = |λ/μ|`) the tableau `S` of p. 425.

The tagged statements of this group are stated in the files that prove them:
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath`, this file,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideSequence`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthDiagramShape`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthLocalRule`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthSymmetry`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset SkewFilling

/-! ### Valid slide sequences -/

/-- Removing a maximal element of a finite lower set leaves a lower set. -/
theorem isLowerSet_erase_of_maximal {S : Finset (ℕ × ℕ)} (hS : IsLowerSet (S : Set (ℕ × ℕ)))
    {b : ℕ × ℕ} (hmax : ∀ x ∈ S, ¬ b < x) :
    IsLowerSet ((S.erase b : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro y x hxy hy
  simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hy ⊢
  refine ⟨hS hxy hy.1, ?_⟩
  rintro rfl
  exact hmax y hy.1 (lt_of_le_of_ne hxy fun h => hy.2 h.symm)

/-- Every finite lower set `S` of cells has a valid sequence of `|S|` inner slides. -/
theorem exists_isInnerSlideSeq_of_isLowerSet :
    ∀ (n : ℕ) (S : Finset (ℕ × ℕ)), IsLowerSet (S : Set (ℕ × ℕ)) → S.card = n →
      ∃ bs : List (ℕ × ℕ), IsInnerSlideSeq S bs ∧ bs.length = S.card
  | 0, S, _, hn => ⟨[], fun k h => absurd h (Nat.not_lt_zero _), by simp [hn]⟩
  | n + 1, S, hS, hn => by
    obtain ⟨b, hb⟩ := S.exists_maximal (card_pos.mp (by omega))
    have hbS : b ∈ S := hb.1
    have hmax : ∀ x ∈ S, ¬ b < x := fun x hx hlt => hlt.not_ge (hb.2 hx hlt.le)
    have hS' := isLowerSet_erase_of_maximal hS hmax
    obtain ⟨bs, hbs, hlen⟩ :=
      exists_isInnerSlideSeq_of_isLowerSet n (S.erase b) hS' (by rw [card_erase_of_mem hbS]; omega)
    refine ⟨b :: bs, ?_, ?_⟩
    · rintro (_ | k) hk
      · simpa only [List.take_zero, List.toFinset_nil, sdiff_empty, List.getElem_cons_zero]
          using ⟨hbS, hS'⟩
      · have hset : S \ ((b :: bs).take (k + 1)).toFinset = S.erase b \ (bs.take k).toFinset := by
          ext x
          simp only [List.take_succ_cons, List.toFinset_cons, mem_sdiff, mem_insert, mem_erase]
          tauto
        simpa only [hset, List.getElem_cons_succ] using hbs k (by simpa using hk)
    · rw [List.length_cons, hlen, card_erase_of_mem hbS]
      omega

/-- Valid sequences of slides exist (p. 423): the boxes of every Young diagram `μ` can be removed
one corner at a time, so there is a sequence `bs` of `|μ|` inner slides into the boxes of `μ`. -/
@[enumerative_combinatorics "lem_7A1_2_p423_exists_isInnerSlideSeq"]
theorem exists_isInnerSlideSeq (mu : YoungDiagram) :
    ∃ bs : List (ℕ × ℕ), IsInnerSlideSeq mu.cells bs ∧ bs.length = mu.cells.card :=
  exists_isInnerSlideSeq_of_isLowerSet _ mu.cells mu.isLowerSet rfl

/-! ### The tableau of a chain -/

section OfChain

variable {c : ℕ → Finset (ℕ × ℕ)} {m : ℕ}

/-- A chain of sets indexed by `0, …, m` is monotone. -/
theorem chain_mono (hsub : ∀ i < m, c i ⊆ c (i + 1)) {i i' : ℕ} (hii' : i ≤ i')
    (hi' : i' ≤ m) : c i ⊆ c i' := by
  induction i', hii' using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (ih (by omega)).trans (hsub n (by omega))

/-- In a chain where each step adds one cell, `c m` has `m` cells more than `c 0`. -/
theorem card_chain (hcard : ∀ i < m, (c (i + 1)).card = (c i).card + 1) {i : ℕ} (hi : i ≤ m) :
    (c i).card = (c 0).card + i := by
  induction i with
  | zero => rfl
  | succ n ih => rw [hcard n (by omega), ih (by omega), Nat.add_assoc]

/-- Each step of the chain adds exactly one cell. -/
theorem card_sdiff_succ (hsub : ∀ i < m, c i ⊆ c (i + 1))
    (hcard : ∀ i < m, (c (i + 1)).card = (c i).card + 1) {i : ℕ} (hi : i < m) :
    (c (i + 1) \ c i).card = 1 := by
  rw [card_sdiff_of_subset (hsub i hi), hcard i hi]
  omega

/-- A cell added in some step of the chain lies in `c m \ c 0`. -/
theorem mem_sdiff_of_mem_sdiff_succ (hsub : ∀ i < m, c i ⊆ c (i + 1)) {i : ℕ} (hi : i < m)
    {x : ℕ × ℕ} (hx : x ∈ c (i + 1) \ c i) : x ∈ c m \ c 0 := by
  rw [mem_sdiff] at hx ⊢
  exact ⟨chain_mono hsub (by omega) le_rfl hx.1,
    fun h => hx.2 (chain_mono hsub (Nat.zero_le i) hi.le h)⟩

/-- The entry of the cell added in the step from `c i` to `c (i + 1)` is `i`. -/
theorem ofChain_entry_of_mem (hsub : ∀ i < m, c i ⊆ c (i + 1)) {i : ℕ} (hi : i < m)
    {x : ℕ × ℕ} (hx : x ∈ c (i + 1) \ c i) : (ofChain c m).entry x = i := by
  simp only [ofChain, mk', if_pos (mem_sdiff_of_mem_sdiff_succ hsub hi hx)]
  rw [mem_sdiff] at hx
  convert card_range i using 2
  ext k
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hk, hxk⟩
    by_contra hik
    exact hxk (chain_mono hsub (by omega) (by omega) hx.1)
  · intro hk
    exact ⟨by omega, fun h => hx.2 (chain_mono hsub (by omega) hi.le h)⟩

/-- Every cell of `c m \ c 0` is added in some step of the chain. -/
theorem exists_mem_sdiff_succ {x : ℕ × ℕ} (hx : x ∈ c m \ c 0) :
    ∃ i < m, x ∈ c (i + 1) \ c i := by
  rw [mem_sdiff] at hx
  have hex : ∃ k, x ∈ c k := ⟨m, hx.1⟩
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h => hx.2 (h ▸ Nat.find_spec hex)
  refine ⟨Nat.find hex - 1, by have := Nat.find_min' hex hx.1; omega, ?_⟩
  rw [Nat.sub_add_cancel hpos, mem_sdiff]
  exact ⟨Nat.find_spec hex, Nat.find_min hex (by omega)⟩

/-- Two cells added in the same step of the chain are equal. -/
theorem eq_of_mem_sdiff_succ (hsub : ∀ i < m, c i ⊆ c (i + 1))
    (hcard : ∀ i < m, (c (i + 1)).card = (c i).card + 1) {i : ℕ} (hi : i < m)
    {x y : ℕ × ℕ} (hx : x ∈ c (i + 1) \ c i) (hy : y ∈ c (i + 1) \ c i) : x = y :=
  card_le_one.mp (card_sdiff_succ hsub hcard hi).le x hx y hy

/-- The entries of `ofChain c m` strictly increase along the componentwise order. -/
theorem ofChain_entry_lt (hlow : ∀ i ≤ m, IsLowerSet (c i : Set (ℕ × ℕ)))
    (hsub : ∀ i < m, c i ⊆ c (i + 1)) (hcard : ∀ i < m, (c (i + 1)).card = (c i).card + 1)
    {x y : ℕ × ℕ} (hx : x ∈ c m \ c 0) (hy : y ∈ c m \ c 0) (hxy : x ≤ y) (hne : x ≠ y) :
    (ofChain c m).entry x < (ofChain c m).entry y := by
  obtain ⟨i, hi, hxi⟩ := exists_mem_sdiff_succ hx
  obtain ⟨i', hi', hyi'⟩ := exists_mem_sdiff_succ hy
  rw [ofChain_entry_of_mem hsub hi hxi, ofChain_entry_of_mem hsub hi' hyi']
  have hxi' : x ∈ c (i' + 1) := hlow (i' + 1) hi' hxy (mem_sdiff.mp hyi').1
  have hle : i ≤ i' := by
    by_contra h
    exact (mem_sdiff.mp hxi).2 (chain_mono hsub (by omega) hi.le hxi')
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  exact hne (eq_of_mem_sdiff_succ hsub hcard hi hxi hyi')

/-- The tableau of a chain of Young diagrams (p. 423): if `c 0 ⊆ c 1 ⊆ ⋯ ⊆ c m` are Young
diagrams, each with one cell more than the one before, then `ofChain c m` is the standard tableau
with cells `c m \ c 0` in which the cell of `c (i + 1) \ c i` holds the entry `i` (the book's
`i + 1`). -/
@[enumerative_combinatorics "lem_7A1_2_p423_ofChain_standard"]
theorem ofChain_isStandard {c : ℕ → Finset (ℕ × ℕ)} {m : ℕ}
    (hlow : ∀ i ≤ m, IsLowerSet (c i : Set (ℕ × ℕ))) (hsub : ∀ i < m, c i ⊆ c (i + 1))
    (hcard : ∀ i < m, (c (i + 1)).card = (c i).card + 1) :
    (ofChain c m).IsStandard ∧ (ofChain c m).cells = c m \ c 0 ∧
      ∀ i < m, ∀ x ∈ c (i + 1) \ c i, (ofChain c m).entry x = i := by
  have hcells : (ofChain c m).cells = c m \ c 0 := rfl
  have hentry : ∀ i < m, ∀ x ∈ c (i + 1) \ c i, (ofChain c m).entry x = i :=
    fun i hi x hx => ofChain_entry_of_mem hsub hi hx
  have hm : (c m \ c 0).card = m := by
    rw [card_sdiff_of_subset (chain_mono hsub (Nat.zero_le m) le_rfl), card_chain hcard le_rfl]
    omega
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, hcells, hentry⟩
  · exact ⟨⟨c m, hlow m le_rfl⟩, ⟨c 0, hlow 0 (Nat.zero_le m)⟩,
      chain_mono hsub (Nat.zero_le m) le_rfl, rfl⟩
  · intro i j j' h h' hjj'
    exact ofChain_entry_lt hlow hsub hcard h h' (Prod.mk_le_mk.mpr ⟨le_rfl, hjj'.le⟩)
      (by simp [hjj'.ne])
  · intro i i' j h h' hii'
    exact ofChain_entry_lt hlow hsub hcard h h' (Prod.mk_le_mk.mpr ⟨hii'.le, le_rfl⟩)
      (by simp [hii'.ne])
  · intro x hx y hy hxy
    obtain ⟨i, hi, hxi⟩ := exists_mem_sdiff_succ (hcells ▸ hx)
    obtain ⟨i', hi', hyi'⟩ := exists_mem_sdiff_succ (hcells ▸ hy)
    rw [hentry i hi x hxi, hentry i' hi' y hyi'] at hxy
    subst hxy
    exact eq_of_mem_sdiff_succ hsub hcard hi hxi hyi'
  · rw [hcells, hm]
    ext k
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, hxi⟩ := exists_mem_sdiff_succ hx
      rw [hentry i hi x hxi]
      exact hi
    · intro hk
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_sdiff_succ hsub hcard hk]; omega)
      exact ⟨x, mem_sdiff_of_mem_sdiff_succ hsub hk hx, hentry k hk x hx⟩

end OfChain

end

end EnumerativeCombinatorics
