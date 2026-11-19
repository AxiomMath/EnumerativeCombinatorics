/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.ReadingOrder
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.DiagramChain
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideSequence
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthDiagramShape
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthLocalRule
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthSymmetry

/-!
# Counting jeu de taquin growths

Equations (A1.145) and (A1.146) of Section A1.3 of Appendix 1 to Chapter 7 of Stanley,
*Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 431. Let `P` be a standard tableau of
shape `ν`. A standard tableau `T` of shape `λ/μ` with `jdt(T) = P` together with a standard
tableau `R` of shape `μ` (the order in which the boxes of `μ` are slid into) gives a jeu de taquin
growth diagram; its upper-right side encodes a standard tableau `S` of shape `λ/ν` with
`jdt(S) = R`. Conversely, the growth diagram of `S` and the slide order `P` gives back a standard
tableau of shape `λ/μ` rectifying to `P`. Both maps are injective, because a growth diagram is
determined by its two right sides: the local rule (A1.136) determines the left vertex of a
rhombus from the other three. Hence
`#{T of shape λ/μ : jdt(T) = P} · f^μ = #{S of shape λ/ν : sh(jdt(S)) = μ}` (A1.145), and since
the right side does not involve `P` and `f^μ > 0`, the count on the left depends only on the shape
of `P` (A1.146).

## Main results

* `EnumerativeCombinatorics.card_mul_numSYT`: (A1.145), without the size hypothesis.
* `EnumerativeCombinatorics.card_rectify_eq_mul_numSYT`: (A1.145).
* `EnumerativeCombinatorics.card_rectify_eq_card_rectify`: (A1.146).

## Implementation notes

Rather than the two mutually inverse bijections of the book, the proof gives an injection in each
direction; both injectivity statements are instances of `eq_of_upperRight_eq`, which says that
the growth diagram of `T` and a slide sequence is determined by `jdt(T)` and the upper-right
side. The local rule enters through `IsRuled`, read from the right
(`jdtGrowth_isRuled_symm`): it determines the left vertex of a rhombus from the other three.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset SkewFilling

/-! ### Chains of shapes and the tableaux they encode -/

section Chain

/-- The entry of a cell in the tableau encoded by a chain. -/
theorem ofChain_entry {c : ℕ → Finset (ℕ × ℕ)} {m : ℕ} {x : ℕ × ℕ} (hx : x ∈ c m \ c 0) :
    (ofChain c m).entry x = #{k ∈ range m | x ∉ c (k + 1)} := by
  simp only [ofChain, mk', if_pos hx]

/-- The tableau encoded by a chain `c 0, …, c m` only depends on these sets. -/
theorem ofChain_congr {c c' : ℕ → Finset (ℕ × ℕ)} {m : ℕ} (h : ∀ i ≤ m, c i = c' i) :
    ofChain c m = ofChain c' m := by
  unfold ofChain
  rw [h m le_rfl, h 0 (Nat.zero_le _)]
  congr 1
  funext x
  congr 1
  refine filter_congr fun k hk => ?_
  rw [h (k + 1) (mem_range.1 hk)]

/-- The members of a set of a chain: those of the first set, and the cells of the encoded tableau
with a smaller entry than the index. -/
theorem mem_chain_iff {c : ℕ → Finset (ℕ × ℕ)} {m : ℕ} (hsub : ∀ i < m, c i ⊆ c (i + 1))
    {i : ℕ} (hi : i ≤ m) (x : ℕ × ℕ) :
    x ∈ c i ↔ x ∈ c 0 ∨ (x ∈ (ofChain c m).cells ∧ (ofChain c m).entry x < i) := by
  have hcells : (ofChain c m).cells = c m \ c 0 := rfl
  constructor
  · intro hx
    by_cases h0 : x ∈ c 0
    · exact Or.inl h0
    · right
      have hxc : x ∈ c m \ c 0 := mem_sdiff.2 ⟨chain_mono hsub hi le_rfl hx, h0⟩
      refine ⟨hcells ▸ hxc, ?_⟩
      have hpos : 0 < i := Nat.pos_of_ne_zero fun h => h0 (h ▸ hx)
      rw [ofChain_entry hxc]
      calc #{k ∈ range m | x ∉ c (k + 1)} ≤ (range (i - 1)).card := by
            refine card_le_card fun k hk => ?_
            simp only [mem_filter, mem_range] at hk ⊢
            by_contra hki
            exact hk.2 (chain_mono hsub (i := i) (i' := k + 1) (by omega) (by omega) hx)
        _ < i := by rw [card_range]; omega
  · rintro (h0 | ⟨hxc, hlt⟩)
    · exact chain_mono hsub (Nat.zero_le _) hi h0
    · by_contra hx
      have hsub' : range i ⊆ (range m).filter fun k => x ∉ c (k + 1) := by
        intro k hk
        simp only [mem_filter, mem_range] at hk ⊢
        exact ⟨by omega, fun hk' => hx (chain_mono hsub (i := k + 1) (i' := i) (by omega) hi hk')⟩
      have hle := card_le_card hsub'
      rw [card_range, ← ofChain_entry (hcells ▸ hxc)] at hle
      omega

/-- A chain is determined by its first set and the tableau it encodes. -/
theorem chain_eq_of_ofChain_eq {c c' : ℕ → Finset (ℕ × ℕ)} {m : ℕ}
    (hsub : ∀ i < m, c i ⊆ c (i + 1)) (hsub' : ∀ i < m, c' i ⊆ c' (i + 1)) (h0 : c 0 = c' 0)
    (h : ofChain c m = ofChain c' m) {i : ℕ} (hi : i ≤ m) : c i = c' i := by
  ext x
  rw [mem_chain_iff hsub hi, mem_chain_iff hsub' hi, h0, h]

/-- The chain `s ∪ F_{<0} ⊆ s ∪ F_{<1} ⊆ ⋯ ⊆ s ∪ F_{<m}` of a filling `F` disjoint from `s`
whose entries are smaller than `m` encodes `F`. -/
theorem ofChain_eq {c : ℕ → Finset (ℕ × ℕ)} {m : ℕ} {s : Finset (ℕ × ℕ)} {F : SkewFilling}
    (hc : ∀ i ≤ m, c i = s ∪ F.cells.filter fun x => F.entry x < i)
    (hdisj : Disjoint s F.cells) (hlt : ∀ x ∈ F.cells, F.entry x < m) : ofChain c m = F := by
  have hcells : c m \ c 0 = F.cells := by
    rw [hc m le_rfl, hc 0 (Nat.zero_le _)]
    ext x
    simp only [mem_sdiff, mem_union, mem_filter, Nat.not_lt_zero, and_false, or_false]
    exact ⟨fun ⟨h, hs⟩ => (h.resolve_left hs).1,
      fun hx => ⟨Or.inr ⟨hx, hlt x hx⟩, fun hs => disjoint_left.1 hdisj hs hx⟩⟩
  refine SkewFilling.ext hcells ?_
  funext x
  by_cases hx : x ∈ F.cells
  · rw [ofChain_entry (hcells ▸ hx)]
    have hxs : x ∉ s := fun hs => disjoint_left.1 hdisj hs hx
    rw [show ((range m).filter fun k => x ∉ c (k + 1)) = range (F.entry x) from ?_, card_range]
    ext k
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hk, hx'⟩
      by_contra h
      apply hx'
      rw [hc (k + 1) hk]
      exact mem_union_right _ (mem_filter.2 ⟨hx, by omega⟩)
    · intro hk
      have := hlt x hx
      refine ⟨by omega, ?_⟩
      rw [hc (k + 1) (by omega)]
      simp only [mem_union, mem_filter, not_or, not_and, not_lt]
      exact ⟨hxs, fun _ => by omega⟩
  · rw [F.entry_eq_zero x hx, (ofChain c m).entry_eq_zero x (by rwa [← hcells] at hx)]

end Chain

/-! ### Standard fillings and standard tableaux -/

section Standard

variable {lam mu : YoungDiagram}

/-- A semistandard tableau of shape `λ` is determined by its filling. -/
theorem ofSSYT_injective :
    Function.Injective (ofSSYT : SemistandardYoungTableau lam → SkewFilling) := by
  intro T T' h
  ext i j
  by_cases hc : (i, j) ∈ lam.cells
  · simpa only [ofSSYT_entry _ hc] using congrArg (fun F => F.entry (i, j)) h
  · rw [YoungDiagram.mem_cells] at hc
    rw [T.zeros hc, T'.zeros hc]

/-- The cells of a semistandard tableau of straight shape with an entry `< t` form a Young
diagram. -/
theorem isLowerSet_filter_lt (R : SemistandardYoungTableau mu) (t : ℕ) :
    IsLowerSet ((mu.cells.filter fun c => R c.1 c.2 < t : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro x y hyx hx
  simp only [coe_filter, Set.mem_ofPred_eq, YoungDiagram.mem_cells] at hx ⊢
  have hy : y ∈ mu := mu.isLowerSet hyx hx.1
  refine ⟨hy, lt_of_le_of_lt ?_ hx.2⟩
  calc R y.1 y.2 ≤ R y.1 x.2 := R.row_weak_of_le hyx.2 (mu.up_left_mem hyx.1 le_rfl hx.1)
    _ ≤ R x.1 x.2 := R.col_weak hyx.1 hx.1

end Standard

/-! ### The slide order of a standard tableau of straight shape -/

section SlideOrder

variable {mu : YoungDiagram}

/-- The order in which a standard tableau `R` of shape `μ` slides into the boxes of `μ`: the box
holding the largest entry first. -/
noncomputable def slideOrder (R : StandardYoungTableau mu) : List (ℕ × ℕ) :=
  (List.range mu.cells.card).map fun k => cellOf R.1 (mu.cells.card - 1 - k)

/-- The slide order of `R` lists each box of `μ` once, so it has length `|μ|`. -/
@[simp]
theorem length_slideOrder (R : StandardYoungTableau mu) :
    (slideOrder R).length = mu.cells.card := by
  simp [slideOrder]

/-- After `k` slides in the order of `R`, the boxes of `μ` left are those with an entry
`< |μ| - k`. -/
theorem sdiff_take_slideOrder (R : StandardYoungTableau mu) {k : ℕ} (hk : k ≤ mu.cells.card) :
    mu.cells \ ((slideOrder R).take k).toFinset =
      mu.cells.filter fun c => R.1 c.1 c.2 < mu.cells.card - k := by
  ext c
  simp only [slideOrder, ← List.map_take, List.take_range, mem_sdiff, mem_filter,
    List.mem_toFinset, List.mem_map, List.mem_range, not_exists, not_and]
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc, ?_⟩
    by_contra h
    have hlt := IsStandardTableau.entry_lt_card R.2 hc
    refine hn (mu.cells.card - 1 - R.1 c.1 c.2) (by omega) ?_
    rw [show mu.cells.card - 1 - (mu.cells.card - 1 - R.1 c.1 c.2) = R.1 c.1 c.2 by omega]
    exact cellOf_entry R.2 hc
  · rintro ⟨hc, hlt⟩
    refine ⟨hc, fun t ht he => ?_⟩
    have hs := (cellOf_spec R.2 (k := mu.cells.card - 1 - t) (by omega)).2
    rw [he] at hs
    omega

/-- The slides in the order of `R` form a valid sequence of inner slides into the boxes of
`μ`. -/
theorem isInnerSlideSeq_slideOrder (R : StandardYoungTableau mu) :
    IsInnerSlideSeq mu.cells (slideOrder R) := by
  intro k hk
  have hk' : k < mu.cells.card := by simpa using hk
  have hget : (slideOrder R)[k] = cellOf R.1 (mu.cells.card - 1 - k) := by
    simp [slideOrder]
  have hspec := cellOf_spec R.2 (k := mu.cells.card - 1 - k) (by omega)
  rw [hget, sdiff_take_slideOrder R hk'.le]
  refine ⟨mem_filter.2 ⟨hspec.1, by omega⟩, ?_⟩
  have herase : (mu.cells.filter fun c => R.1 c.1 c.2 < mu.cells.card - k).erase
      (cellOf R.1 (mu.cells.card - 1 - k)) =
        mu.cells.filter fun c => R.1 c.1 c.2 < mu.cells.card - 1 - k := by
    ext c
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨hne, hc, hlt⟩
      refine ⟨hc, ?_⟩
      have : R.1 c.1 c.2 ≠ mu.cells.card - 1 - k := fun h =>
        hne (by rw [← h]; exact (cellOf_entry R.2 hc).symm)
      omega
    · rintro ⟨hc, hlt⟩
      refine ⟨?_, hc, by omega⟩
      rintro rfl
      rw [hspec.2] at hlt
      omega
  rw [herase]
  exact isLowerSet_filter_lt R.1 _

/-- The chain of the boxes of `μ` left during the slides in the order of `R` encodes `R`. -/
theorem ofChain_slideOrder (R : StandardYoungTableau mu) :
    ofChain (fun i => mu.cells \ ((slideOrder R).take ((slideOrder R).length - i)).toFinset)
      (slideOrder R).length = ofSSYT R.1 := by
  rw [length_slideOrder]
  refine ofChain_eq (s := ∅) (fun i hi => ?_) (disjoint_empty_left _) (fun x hx => ?_)
  · rw [sdiff_take_slideOrder R (Nat.sub_le _ _), empty_union, ofSSYT_cells,
      Nat.sub_sub_self hi]
    refine filter_congr fun c hc => ?_
    rw [ofSSYT_entry _ hc]
  · rw [ofSSYT_cells] at hx
    rw [ofSSYT_entry _ hx]
    exact IsStandardTableau.entry_lt_card R.2 hx

end SlideOrder

/-! ### Jeu de taquin growth diagrams -/

section Growth

variable {lam mu : YoungDiagram}

/-- The vertex `(k, j)` of the jeu de taquin growth diagram of `T` and the slide sequence `bs`:
`k` slides done, the entries `< j` placed. -/
def skewSYTGrowth (T : SkewStandardYoungTableau lam mu) (bs : List (ℕ × ℕ)) (k j : ℕ) :
    Finset (ℕ × ℕ) :=
  jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j

/-- The tableau `S` encoded by the upper-right side of the growth diagram of `T` and `bs`. -/
def upperRight (T : SkewStandardYoungTableau lam mu) (bs : List (ℕ × ℕ)) : SkewFilling :=
  ofChain (fun i => skewSYTGrowth T bs (bs.length - i) (lam.cells \ mu.cells).card) bs.length

/-- The upper-left side of the growth diagram: `μ` together with the entries `< j` of `T`. -/
theorem skewSYTGrowth_zero (T : SkewStandardYoungTableau lam mu) (bs : List (ℕ × ℕ)) (j : ℕ) :
    skewSYTGrowth T bs 0 j =
      mu.cells ∪ (ofSkewSSYT T.1).cells.filter fun c => (ofSkewSSYT T.1).entry c < j := by
  simp only [skewSYTGrowth, jdtGrowth, slideSeq, List.take_zero, List.foldl_nil, List.toFinset_nil,
    sdiff_empty]
  rfl

/-- The top vertex of the growth diagram is `λ`. -/
theorem skewSYTGrowth_zero_card (T : SkewStandardYoungTableau lam mu) (bs : List (ℕ × ℕ)) :
    skewSYTGrowth T bs 0 (lam.cells \ mu.cells).card = lam.cells := by
  rw [skewSYTGrowth_zero]
  ext x
  simp only [mem_union, mem_filter, ofSkewSSYT_cells]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact YoungDiagram.cells_subset_iff.2 T.1.inner_le h
    · exact (mem_sdiff.1 h).1
  · intro hx
    by_cases hm : x ∈ mu.cells
    · exact Or.inl hm
    · have hx' : x ∈ lam.cells \ mu.cells := mem_sdiff.2 ⟨hx, hm⟩
      exact Or.inr ⟨hx', by rw [ofSkewSSYT_entry _ hx']; exact T.entry_lt hx'⟩

/-- The lower-left side of the growth diagram: the boxes of `μ` not yet slid into. -/
theorem skewSYTGrowth_left (T : SkewStandardYoungTableau lam mu) (bs : List (ℕ × ℕ)) (k : ℕ) :
    skewSYTGrowth T bs k 0 = mu.cells \ (bs.take k).toFinset := by
  simp [skewSYTGrowth, jdtGrowth]

/-- Each slide of a valid sequence removes one box of `μ`. -/
theorem card_sdiff_take {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs) :
    ∀ k ≤ bs.length, (mu.cells \ (bs.take k).toFinset).card = mu.cells.card - k
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k < bs.length := hk
    have h : mu.cells \ (bs.take (k + 1)).toFinset =
        (mu.cells \ (bs.take k).toFinset).erase bs[k] := by
      rw [List.take_succ_eq_append_getElem hk']
      ext x
      simp only [mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_singleton, mem_erase]
      tauto
    rw [h, card_erase_of_mem (hbs k hk').1, card_sdiff_take hbs k hk'.le]
    omega

/-- A complete valid sequence of slides uses every box of `μ`. -/
theorem sdiff_toFinset_eq_empty {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs)
    (hlen : bs.length = mu.cells.card) : mu.cells \ bs.toFinset = ∅ := by
  have := card_sdiff_take hbs bs.length le_rfl
  rwa [List.take_length, hlen, Nat.sub_self, card_eq_zero] at this

/-- The rectification of a standard tableau `T` of shape `λ/μ` is standard with `|λ/μ|`
cells. -/
theorem rectify_isStandard (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) (hlen : bs.length = mu.cells.card) :
    (rectify (ofSkewSSYT T.1)).IsStandard ∧
      (rectify (ofSkewSSYT T.1)).cells.card = (lam.cells \ mu.cells).card := by
  have h := slideSeq_isStandard T hbs (le_refl bs.length)
  rw [slideSeq_length_eq_rectify T hbs hlen] at h
  exact ⟨h.1, h.2.1⟩

/-- The lower-right side of the growth diagram: the entries `< j` of `jdt(T)`. -/
theorem skewSYTGrowth_last (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) (hlen : bs.length = mu.cells.card) (j : ℕ) :
    skewSYTGrowth T bs mu.cells.card j =
      (rectify (ofSkewSSYT T.1)).cells.filter fun c => (rectify (ofSkewSSYT T.1)).entry c < j := by
  rw [← hlen]
  simp only [skewSYTGrowth, jdtGrowth, List.take_length, sdiff_toFinset_eq_empty hbs hlen,
    empty_union, slideSeq_length_eq_rectify T hbs hlen]

/-- The right vertex of the growth diagram is the shape of `jdt(T)`. -/
theorem skewSYTGrowth_last_card (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) (hlen : bs.length = mu.cells.card) :
    skewSYTGrowth T bs mu.cells.card (lam.cells \ mu.cells).card =
      (rectify (ofSkewSSYT T.1)).cells := by
  rw [skewSYTGrowth_last T hbs hlen, filter_true_of_mem]
  intro c hc
  have := entry_lt_card (rectify_isStandard T hbs hlen).1 hc
  rwa [(rectify_isStandard T hbs hlen).2] at this

/-- Every vertex of the growth diagram is the set of cells of a Young diagram. -/
theorem skewSYTGrowth_young (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) {k : ℕ} (hk : k ≤ bs.length) (j : ℕ) :
    ∃ κ : YoungDiagram, κ.cells = skewSYTGrowth T bs k j :=
  (jdtGrowth_cover T hbs).1 k hk j

/-- The vertex `(k, j)` is the vertex `(k + 1, j)` with one new cell added: undoing a slide
adds one box. -/
theorem skewSYTGrowth_succ_left (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) {k : ℕ} (hk : k < bs.length) (j : ℕ) :
    ∃ c, c ∉ skewSYTGrowth T bs (k + 1) j ∧
      skewSYTGrowth T bs k j = insert c (skewSYTGrowth T bs (k + 1) j) :=
  (jdtGrowth_cover T hbs).2.2 k hk j

/-- The vertex `(k, j + 1)` is the vertex `(k, j)` with one new cell added: placing one more
entry of `T` adds one box. -/
theorem skewSYTGrowth_succ_right (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) {k : ℕ} (hk : k ≤ bs.length) {j : ℕ}
    (hj : j < (lam.cells \ mu.cells).card) :
    ∃ c, c ∉ skewSYTGrowth T bs k j ∧
      skewSYTGrowth T bs k (j + 1) = insert c (skewSYTGrowth T bs k j) :=
  (jdtGrowth_cover T hbs).2.1 k hk j hj

/-- The upper-right side of the growth diagram is a chain. -/
theorem upperChain_sub (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) {a : ℕ} (ha : bs.length = a) :
    ∀ i < a, skewSYTGrowth T bs (a - i) (lam.cells \ mu.cells).card ⊆
      skewSYTGrowth T bs (a - (i + 1)) (lam.cells \ mu.cells).card := by
  intro i hi
  obtain ⟨x, -, hx⟩ := skewSYTGrowth_succ_left T hbs (k := a - (i + 1)) (by omega)
    (lam.cells \ mu.cells).card
  rw [hx, show a - (i + 1) + 1 = a - i by omega]
  exact subset_insert _ _

/-- The upper-right side of the growth diagram encodes a standard tableau of shape
`λ/sh(jdt(T))`. -/
theorem upperRight_spec (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) (hlen : bs.length = mu.cells.card) :
    (upperRight T bs).IsStandard ∧
      (upperRight T bs).cells = lam.cells \ (rectify (ofSkewSSYT T.1)).cells ∧
      (rectify (ofSkewSSYT T.1)).cells ⊆ lam.cells := by
  have hsub := upperChain_sub T hbs rfl
  have hcard : ∀ i < bs.length,
      (skewSYTGrowth T bs (bs.length - (i + 1)) (lam.cells \ mu.cells).card).card =
        (skewSYTGrowth T bs (bs.length - i) (lam.cells \ mu.cells).card).card + 1 := by
    intro i hi
    obtain ⟨x, hx', hx⟩ := skewSYTGrowth_succ_left T hbs (k := bs.length - (i + 1)) (by omega)
      (lam.cells \ mu.cells).card
    rw [hx, card_insert_of_notMem hx', show bs.length - (i + 1) + 1 = bs.length - i by omega]
  have hlow : ∀ i ≤ bs.length, IsLowerSet
      ((skewSYTGrowth T bs (bs.length - i) (lam.cells \ mu.cells).card : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) := by
    intro i hi
    obtain ⟨κ, hκ⟩ := skewSYTGrowth_young T hbs (k := bs.length - i) (by omega)
      (lam.cells \ mu.cells).card
    rw [← hκ]
    exact κ.isLowerSet
  obtain ⟨h1, h2, -⟩ := ofChain_isStandard hlow hsub hcard
  have hc0 : skewSYTGrowth T bs (bs.length - 0) (lam.cells \ mu.cells).card =
      (rectify (ofSkewSSYT T.1)).cells := by
    rw [Nat.sub_zero, hlen]
    exact skewSYTGrowth_last_card T hbs hlen
  have hcm :
      skewSYTGrowth T bs (bs.length - bs.length) (lam.cells \ mu.cells).card = lam.cells := by
    rw [Nat.sub_self]
    exact skewSYTGrowth_zero_card T bs
  refine ⟨h1, ?_, ?_⟩
  · rw [upperRight, h2, hc0, hcm]
  · have := chain_mono hsub (Nat.zero_le _) (le_refl bs.length)
    rwa [hc0, hcm] at this

/-- The symmetry of jeu de taquin: the tableau encoded by the upper-right side rectifies to the
recording tableau of the slides. -/
theorem rectify_upperRight (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) (hlen : bs.length = mu.cells.card) :
    rectify (upperRight T bs) =
      ofChain (fun i => mu.cells \ (bs.take (bs.length - i)).toFinset) bs.length :=
  rectify_upperRight_eq_recording T hbs hlen

/-! ### The local rule -/

/-- Every rhombus of a jeu de taquin growth diagram satisfies the local rule (A1.136) read from
the right: the left vertex `(k, j)` is ruled by the other three. -/
theorem isRuled_skewSYTGrowth (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) {k j : ℕ} (hk : k < bs.length)
    (hj : j < (lam.cells \ mu.cells).card) (ν μ' l' ρ : YoungDiagram)
    (hν : ν.cells = skewSYTGrowth T bs (k + 1) j) (hμ : μ'.cells = skewSYTGrowth T bs k j)
    (hl : l'.cells = skewSYTGrowth T bs (k + 1) (j + 1))
    (hρ : ρ.cells = skewSYTGrowth T bs k (j + 1)) :
    IsRuled ν l' μ' ρ :=
  jdtGrowth_isRuled_symm T hbs (fun _ hk' _ hj' => skewSYTGrowth_succ_right T hbs hk' hj')
    (fun _ hk' j' => skewSYTGrowth_succ_left T hbs hk' j') hk hj ν μ' l' ρ hν hμ hl hρ

/-! ### A growth diagram is determined by its right sides -/

/-- Two jeu de taquin growth diagrams of standard tableaux of shape `λ/μ` with the same
rectification and the same upper-right side coincide. -/
theorem skewSYTGrowth_eq_of_upperRight_eq {T₁ T₂ : SkewStandardYoungTableau lam mu}
    {bs₁ bs₂ : List (ℕ × ℕ)} (hbs₁ : IsInnerSlideSeq mu.cells bs₁)
    (hbs₂ : IsInnerSlideSeq mu.cells bs₂) (hlen₁ : bs₁.length = mu.cells.card)
    (hlen₂ : bs₂.length = mu.cells.card)
    (hrect : rectify (ofSkewSSYT T₁.1) = rectify (ofSkewSSYT T₂.1))
    (hup : upperRight T₁ bs₁ = upperRight T₂ bs₂) :
    ∀ k ≤ mu.cells.card, ∀ j ≤ (lam.cells \ mu.cells).card,
      skewSYTGrowth T₁ bs₁ k j = skewSYTGrowth T₂ bs₂ k j := by
  have hright : ∀ j,
      skewSYTGrowth T₁ bs₁ mu.cells.card j = skewSYTGrowth T₂ bs₂ mu.cells.card j := fun j => by
    rw [skewSYTGrowth_last T₁ hbs₁ hlen₁, skewSYTGrowth_last T₂ hbs₂ hlen₂, hrect]
  have hupper : ∀ k ≤ mu.cells.card, skewSYTGrowth T₁ bs₁ k (lam.cells \ mu.cells).card =
      skewSYTGrowth T₂ bs₂ k (lam.cells \ mu.cells).card := by
    intro k hk
    have e : ∀ (T : SkewStandardYoungTableau lam mu) (bs : List (ℕ × ℕ)),
        bs.length = mu.cells.card → upperRight T bs =
          ofChain (fun i => skewSYTGrowth T bs (mu.cells.card - i) (lam.cells \ mu.cells).card)
            mu.cells.card := fun T bs h => by rw [upperRight, h]
    have := chain_eq_of_ofChain_eq (upperChain_sub T₁ hbs₁ hlen₁) (upperChain_sub T₂ hbs₂ hlen₂)
      (by simpa using hright _)
      (by rw [← e T₁ bs₁ hlen₁, ← e T₂ bs₂ hlen₂, hup]) (Nat.sub_le _ k)
    simpa only [Nat.sub_sub_self hk] using this
  have main : ∀ d k, k ≤ mu.cells.card → mu.cells.card - k = d →
      ∀ e j, j ≤ (lam.cells \ mu.cells).card → (lam.cells \ mu.cells).card - j = e →
        skewSYTGrowth T₁ bs₁ k j = skewSYTGrowth T₂ bs₂ k j := by
    intro d
    induction d with
    | zero =>
      intro k hk hd e j hj he
      obtain rfl : k = mu.cells.card := by omega
      exact hright j
    | succ d ihd =>
      intro k hk hd e
      induction e with
      | zero =>
        intro j hj he
        obtain rfl : j = (lam.cells \ mu.cells).card := by omega
        exact hupper k hk
      | succ e ihe =>
        intro j hj he
        have hka : k < bs₁.length := by omega
        have hkb : k < bs₂.length := by omega
        have hjN : j < (lam.cells \ mu.cells).card := by omega
        obtain ⟨ν, hν⟩ := skewSYTGrowth_young T₁ hbs₁ (k := k + 1) hka j
        obtain ⟨μ₁, hμ₁⟩ := skewSYTGrowth_young T₁ hbs₁ hka.le j
        obtain ⟨μ₂, hμ₂⟩ := skewSYTGrowth_young T₂ hbs₂ hkb.le j
        obtain ⟨l', hl⟩ := skewSYTGrowth_young T₁ hbs₁ (k := k + 1) hka (j + 1)
        obtain ⟨ρ, hρ⟩ := skewSYTGrowth_young T₁ hbs₁ hka.le (j + 1)
        have r₁ := isRuled_skewSYTGrowth T₁ hbs₁ hka hjN ν μ₁ l' ρ hν hμ₁ hl hρ
        rw [ihd (k + 1) (by omega) (by omega) _ j hj rfl] at hν
        rw [ihd (k + 1) (by omega) (by omega) _ (j + 1) (by omega) rfl] at hl
        rw [ihe (j + 1) (by omega) (by omega)] at hρ
        have r₂ := isRuled_skewSYTGrowth T₂ hbs₂ hkb hjN ν μ₂ l' ρ hν hμ₂ hl hρ
        rw [← hμ₁, ← hμ₂, r₁.unique r₂]
  intro k hk j hj
  exact main _ k hk rfl _ j hj rfl

/-- A standard tableau `T` of shape `λ/μ` and a complete valid slide sequence are determined by
`jdt(T)` and the upper-right side of their growth diagram (up to the order of the slides: the
boxes left after each slide). -/
theorem eq_of_upperRight_eq {T₁ T₂ : SkewStandardYoungTableau lam mu}
    {bs₁ bs₂ : List (ℕ × ℕ)} (hbs₁ : IsInnerSlideSeq mu.cells bs₁)
    (hbs₂ : IsInnerSlideSeq mu.cells bs₂) (hlen₁ : bs₁.length = mu.cells.card)
    (hlen₂ : bs₂.length = mu.cells.card)
    (hrect : rectify (ofSkewSSYT T₁.1) = rectify (ofSkewSSYT T₂.1))
    (hup : upperRight T₁ bs₁ = upperRight T₂ bs₂) :
    T₁ = T₂ ∧ ∀ k ≤ mu.cells.card,
      mu.cells \ (bs₁.take k).toFinset = mu.cells \ (bs₂.take k).toFinset := by
  have h := skewSYTGrowth_eq_of_upperRight_eq hbs₁ hbs₂ hlen₁ hlen₂ hrect hup
  refine ⟨?_, fun k hk => by
    rw [← skewSYTGrowth_left T₁ bs₁ k, ← skewSYTGrowth_left T₂ bs₂ k]
    exact h k hk 0 (Nat.zero_le _)⟩
  have e : ∀ (T : SkewStandardYoungTableau lam mu) (bs : List (ℕ × ℕ)),
      ofChain (fun j => skewSYTGrowth T bs 0 j) (lam.cells \ mu.cells).card = ofSkewSSYT T.1 :=
    fun T bs => ofChain_eq (s := mu.cells) (fun i _ => skewSYTGrowth_zero T bs i)
      (by rw [ofSkewSSYT_cells]; exact disjoint_sdiff)
      (fun x hx => by rw [ofSkewSSYT_entry _ hx]; exact T.entry_lt hx)
  refine Subtype.ext (ofSkewSSYT_injective ?_)
  rw [← e T₁ bs₁, ← e T₂ bs₂]
  exact ofChain_congr fun i hi => h 0 (Nat.zero_le _) i hi

end Growth

/-! ### The two injections -/

section Count

variable {lam mu nu : YoungDiagram}

/-- The growth map `(T, R) ↦ S` (p. 431): `S` is encoded by the upper-right side of the growth
diagram of `T` and the slides in the order of `R`. -/
noncomputable def growthMap (P : StandardYoungTableau nu)
    (p : {T : SkewStandardYoungTableau lam mu // rectify (ofSkewSSYT T.1) = ofSSYT P.1} ×
      StandardYoungTableau mu) :
    {S : SkewStandardYoungTableau lam nu // (rectify (ofSkewSSYT S.1)).cells = mu.cells} :=
  have spec := upperRight_spec p.1.1 (isInnerSlideSeq_slideOrder p.2) (length_slideOrder p.2)
  have hν : (rectify (ofSkewSSYT p.1.1.1)).cells = nu.cells := by rw [p.1.2, ofSSYT_cells]
  ⟨toSkewSYT (upperRight p.1.1 (slideOrder p.2)) spec.1
      (YoungDiagram.cells_subset_iff.1 (hν ▸ spec.2.2)) (hν ▸ spec.2.1),
    by
      rw [ofSkewSSYT_toSkewSYT, rectify_upperRight p.1.1 (isInnerSlideSeq_slideOrder p.2)
        (length_slideOrder p.2), ofChain_slideOrder, ofSSYT_cells]⟩

/-- The filling underlying `growthMap P (T, R)` is the upper-right side of the growth diagram of
`T` and the slide order of `R`. -/
theorem ofSkewSSYT_growthMap (P : StandardYoungTableau nu)
    (p : {T : SkewStandardYoungTableau lam mu // rectify (ofSkewSSYT T.1) = ofSSYT P.1} ×
      StandardYoungTableau mu) :
    ofSkewSSYT (growthMap P p).1.1 = upperRight p.1.1 (slideOrder p.2) := by
  simp only [growthMap]
  exact ofSkewSSYT_toSkewSYT _ _ _ _

/-- The growth map is injective. -/
theorem growthMap_injective (P : StandardYoungTableau nu) :
    Function.Injective (growthMap (lam := lam) (mu := mu) P) := by
  rintro ⟨T₁, R₁⟩ ⟨T₂, R₂⟩ h
  have hup : upperRight T₁.1 (slideOrder R₁) = upperRight T₂.1 (slideOrder R₂) := by
    simpa only [ofSkewSSYT_growthMap] using congrArg (fun S => ofSkewSSYT S.1.1) h
  obtain ⟨hT, hR⟩ := eq_of_upperRight_eq (isInnerSlideSeq_slideOrder R₁)
    (isInnerSlideSeq_slideOrder R₂) (length_slideOrder R₁) (length_slideOrder R₂)
    (by rw [T₁.2, T₂.2]) hup
  refine Prod.ext (Subtype.ext hT) (Subtype.ext (ofSSYT_injective ?_))
  rw [← ofChain_slideOrder R₁, ← ofChain_slideOrder R₂, length_slideOrder, length_slideOrder]
  exact ofChain_congr fun i _ => hR _ (Nat.sub_le _ _)

/-- The inverse construction `S ↦ (T', jdt(S))` (p. 431): `T'` is encoded by the upper-right side
of the growth diagram of `S` and the slides in the order of `P`. -/
noncomputable def recordingMap (P : StandardYoungTableau nu)
    (S : {S : SkewStandardYoungTableau lam nu // (rectify (ofSkewSSYT S.1)).cells = mu.cells}) :
    {T : SkewStandardYoungTableau lam mu // rectify (ofSkewSSYT T.1) = ofSSYT P.1} ×
      StandardYoungTableau mu :=
  have spec := upperRight_spec S.1 (isInnerSlideSeq_slideOrder P) (length_slideOrder P)
  (⟨toSkewSYT (upperRight S.1 (slideOrder P)) spec.1
      (YoungDiagram.cells_subset_iff.1 (S.2 ▸ spec.2.2))
      (by rw [spec.2.1, S.2]),
    by
      rw [ofSkewSSYT_toSkewSYT, rectify_upperRight S.1 (isInnerSlideSeq_slideOrder P)
        (length_slideOrder P), ofChain_slideOrder]⟩,
    toSYT (rectify (ofSkewSSYT S.1.1))
      (rectify_isStandard S.1 (isInnerSlideSeq_slideOrder P) (length_slideOrder P)).1 S.2)

/-- The recording map is injective. -/
theorem recordingMap_injective (P : StandardYoungTableau nu) :
    Function.Injective (recordingMap (lam := lam) (mu := mu) P) := by
  intro S₁ S₂ h
  have hup : upperRight S₁.1 (slideOrder P) = upperRight S₂.1 (slideOrder P) := by
    simpa only [recordingMap, ofSkewSSYT_toSkewSYT] using congrArg (fun p => ofSkewSSYT p.1.1.1) h
  have hrect : rectify (ofSkewSSYT S₁.1.1) = rectify (ofSkewSSYT S₂.1.1) := by
    simpa only [recordingMap, ofSSYT_toSYT] using congrArg (fun p => ofSSYT p.2.1) h
  exact Subtype.ext (eq_of_upperRight_eq (isInnerSlideSeq_slideOrder P)
    (isInnerSlideSeq_slideOrder P) (length_slideOrder P) (length_slideOrder P) hrect hup).1

/-- (A1.145), p. 431, for all `λ, μ, ν`: both sides vanish unless `|μ| + |ν| = |λ|`. -/
theorem card_mul_numSYT (P : StandardYoungTableau nu) :
    Nat.card {T : SkewStandardYoungTableau lam mu //
        rectify (SkewFilling.ofSkewSSYT T.1) = SkewFilling.ofSSYT P.1} * numSYT mu =
      Nat.card {S : SkewStandardYoungTableau lam nu //
        (rectify (SkewFilling.ofSkewSSYT S.1)).cells = mu.cells} := by
  rw [numSYT, ← Nat.card_prod]
  exact le_antisymm (Nat.card_le_card_of_injective _ (growthMap_injective P))
    (Nat.card_le_card_of_injective _ (recordingMap_injective P))

end Count

/-! ### Equations (A1.145) and (A1.146) -/

/-- (A1.145), p. 431: if `|μ| + |ν| = |λ|` and `P` is a standard tableau of shape `ν`, then
`#{SYT T of shape λ/μ : jdt(T) = P} · f^μ = #{SYT S of shape λ/ν : sh(jdt(S)) = μ}`, counting the
jeu de taquin growths of Figure A1-14 in two ways. (Entries are `0`-based, the book's entries
shifted by one.) -/
@[enumerative_combinatorics "lem_7A1_3_p431_eqA1_145"]
theorem card_rectify_eq_mul_numSYT {lam mu nu : YoungDiagram}
    (h : mu.cells.card + nu.cells.card = lam.cells.card) (P : StandardYoungTableau nu) :
    Nat.card {T : SkewStandardYoungTableau lam mu //
        rectify (SkewFilling.ofSkewSSYT T.1) = SkewFilling.ofSSYT P.1} * numSYT mu =
      Nat.card {S : SkewStandardYoungTableau lam nu //
        (rectify (SkewFilling.ofSkewSSYT S.1)).cells = mu.cells} := by
  -- The size hypothesis is not needed: `card_mul_numSYT` holds for all `λ, μ, ν`.
  have _ := h
  exact card_mul_numSYT P

/-- (A1.146), p. 431: the number `C^λ_{μν} = #{SYT T of shape λ/μ : jdt(T) = P}` depends only on
the shape `ν` of the standard tableau `P`, not on `P` itself. (Entries are `0`-based, the book's
entries shifted by one.) -/
@[enumerative_combinatorics "lem_7A1_3_p431_eqA1_146"]
theorem card_rectify_eq_card_rectify {lam mu nu : YoungDiagram} (P P' : StandardYoungTableau nu) :
    Nat.card {T : SkewStandardYoungTableau lam mu //
        rectify (SkewFilling.ofSkewSSYT T.1) = SkewFilling.ofSSYT P.1} =
      Nat.card {T : SkewStandardYoungTableau lam mu //
        rectify (SkewFilling.ofSkewSSYT T.1) = SkewFilling.ofSSYT P'.1} :=
  Nat.eq_of_mul_eq_mul_right (numSYT_pos mu)
    ((card_mul_numSYT (lam := lam) P).trans (card_mul_numSYT P').symm)

end

end EnumerativeCombinatorics
