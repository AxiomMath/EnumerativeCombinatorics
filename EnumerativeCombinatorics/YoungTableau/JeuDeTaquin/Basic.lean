/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Jeu de taquin: tableaux, growth diagrams, evacuation and `w^♯`

The definitions of Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999), "Jeu de Taquin" (by S. Fomin), pp. 419-429, that are not
shared with the other sections of the appendix: (skew) tableaux and standard tableaux as fillings,
Chapter 7's row lists as fillings, the transpose of a filling, the antidiagonal tableau `T_w` of a
permutation (p. 422), jeu de taquin growth diagrams (pp. 422-424), the operator `Δ` and the
Schützenberger involution `evac` (Definition A1.2.8) and the permutation `w^♯` (p. 427).

## Conventions

* Cells are `0`-indexed `(row, column)` pairs, row `0` on top (English notation), as in the
  conventions of Appendix 1 below.
* A standard tableau with `N` cells has entries `0, …, N - 1` (the book's `1, …, N`).
* A permutation `w ∈ 𝔖_n` is an `Equiv.Perm (Fin n)` with values `0, …, n - 1`; its one-line word
  is `oneLineWord w`. Products of permutations are compositions: `(u * v) k = u (v k)`.
* Chapter 7's tableaux are row lists, top row first (the output of `rsk`); `SkewFilling.ofRows`
  reads them as fillings.

## Skew shapes are the finite order-connected sets of cells

A finite set `S` of cells is a skew shape `λ/μ` if and only if it is order-connected for the
componentwise order on `ℕ × ℕ` (Stanley, *Enumerative Combinatorics* Vol. 2, p. 419): if
`x ≤ y ≤ z` with `x, z ∈ S` then `y ∈ S`. Conversely, an order-connected `S` is `λ/μ` with `λ`
the lower closure of `S` and `μ = λ \ S`.

Consequences: the boxes marked `•` and `∘` (Definition A1.2.1) are characterised by
order-connectedness, the entries of a tableau weakly increase along the componentwise order, and
restricting a tableau to a range of entries gives a tableau (p. 428).

### Main results

* `isSkewShape_iff_ordConnected`: skew shapes are the finite order-connected sets.
* `isInnerBox_iff`, `isOuterBox_iff`: the boxes `•` and `∘` via order-connectedness.
* `entry_le_of_le`: the entries of a tableau are monotone on its cells.
* `SkewFilling.IsTableau.restrictEntries`: the partial tableau of the entries `a ≤ x < b` is a
  tableau.

### References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Appendix 1, Section A1.2.

## Shared definitions of the Chapter 7 appendices

The objects that several groups of the appendices to Chapter 7 of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999) state results about.

Appendix 1, "Knuth Equivalence, Jeu de Taquin, and the Littlewood-Richardson Rule" (by
S. Fomin): the one-line word of a permutation, skew tableaux as fillings of finite sets of cells
(`SkewFilling`), their reading words (Definition A1.1.5), straight shapes, the boxes `•` and `∘`
of Definition A1.2.1, jeu de taquin slides, jeu de taquin equivalence (Definition A1.2.2) and
rectification.

The definitions of Chapter 7 (Schur functions, Schur polynomials, RSK, skew tableaux,
Littlewood-Richardson coefficients) are in `EnumerativeCombinatorics.Definitions`.

### Appendix 1: words, skew tableaux, reading words and jeu de taquin

Conventions of Appendix 1 (as in Chapter 7): cells are `0`-indexed `(row, column)` pairs, row `0`
on top (English notation); a standard tableau with `N` cells has entries `0, …, N - 1` (the book's
`1, …, N`); a permutation `w ∈ 𝔖_n` is an `Equiv.Perm (Fin n)` with values `0, …, n - 1`.

A skew tableau is a `SkewFilling`: a finite set of cells with an entry function that is `0` off
the cells. Appendix 1 treats a skew shape as a set of boxes (Definition A1.2.1 asks whether
`{b} ∪ λ/μ` "is a valid skew shape", and a jeu de taquin slide changes both `λ` and `μ`), so the
filling forgets the pair `(λ, μ)`; `SkewFilling.ofSkewSSYT` and `SkewFilling.ofSSYT` read
Chapter 7's pair-indexed tableaux and Mathlib's straight ones this way.

## Jeu de taquin slides: tableaux, reversal, symmetry and Knuth equivalence

The claims about a single jeu de taquin slide in Section A1.2 of Appendix 1 to Chapter 7 of
Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), "Jeu de Taquin" (by S. Fomin),
p. 420: a slide of a tableau is a tableau ("indeed, it will be an SYT"); a slide into a box `b` is
reversed by the slide into the box it vacates; hence jeu de taquin equivalence is symmetric; and
a slide converts the reading word into a Knuth-equivalent one (Lemma A1.2.3). Along the way:
skew shapes are the finite order-connected sets of cells (p. 419), the path of the hole of a
slide and the order of the intermediate fillings (p. 420), and the two-row exchange of Knuth
equivalence that the proof of Lemma A1.2.3 uses (p. 421).

### Conventions

* Cells are `0`-indexed `(row, column)` pairs, row `0` on top (English notation), as in the
  conventions of Appendix 1 below.
* A tableau is a `SkewFilling` with `SkewFilling.IsTableau`: a skew shape, rows and columns
  strictly increasing, distinct entries. The book states the slide claims for standard tableaux;
  they are stated here for tableaux with distinct entries, which is more general (the standard
  case is `SkewFilling.IsStandard.jdtSlide`).
* A box marked `•` (resp. `∘`) for the tableau `F` is `IsInnerBox F.cells b`
  (resp. `IsOuterBox F.cells b`); the slide into it is `jdtSlide F b`, and the box vacated at the
  end of the slide is `slideHole F b`.
* Knuth equivalence is Chapter 7's `KnuthEquiv`.

The tagged statements of this group are stated in the files that prove them: this file,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideTableau`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideReverse`,
`EnumerativeCombinatorics.YoungTableau.Knuth.TwoRowExchange`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideKnuth`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace SkewFilling

end SkewFilling

/-! ### Jeu de taquin growth diagrams (pp. 422-424)

A sequence of slides of a tableau `F` of shape `λ/μ` into the boxes `b_0, b_1, …` of `μ` (one
corner of the current inner shape at a time) is recorded by a two-parameter family of shapes:
the vertex `(k, j)` of the growth diagram is the shape
`μ_k ∪ {cells of the k-th tableau with entry < j}`, where `μ_k` is `μ` with `b_0, …, b_{k-1}`
removed and the `k`-th tableau is `F` after `k` slides. In Figure A1-11 the vertex `(k, j)` lies
`m - k` steps up-left and `j` steps up-right of the bottom vertex, `m = |μ|`: the lower-left
boundary (`j = 0`) is the chain of the `μ_k`, encoding the slide order, and the lower-right
boundary (`k = m`) encodes the rectification. -/

/-- The `(k + 1)`-st tableau of a slide sequence is the slide of the `k`-th one into `bs[k]`. -/
theorem slideSeq_succ (F : SkewFilling) {bs : List (ℕ × ℕ)} {k : ℕ} (hk : k < bs.length) :
    slideSeq F bs (k + 1) = jdtSlide (slideSeq F bs k) bs[k] := by
  simp only [slideSeq, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The inner shape after `k + 1` slides is the one after `k` slides without `bs[k]`. -/
theorem sdiff_take_succ (mu : Finset (ℕ × ℕ)) {bs : List (ℕ × ℕ)} {k : ℕ}
    (hk : k < bs.length) :
    mu \ (bs.take (k + 1)).toFinset = (mu \ (bs.take k).toFinset).erase bs[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.toFinset_append]
  ext x
  simp only [mem_sdiff, mem_union, List.mem_toFinset, List.mem_singleton, mem_erase]
  tauto

/-- The inner shapes along a valid slide sequence are lower sets. -/
theorem isLowerSet_sdiff_take {mu : YoungDiagram} {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) {k : ℕ} (hk : k ≤ bs.length) :
    IsLowerSet ((mu.cells \ (bs.take k).toFinset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rcases k with _ | k
  · simpa using mu.isLowerSet
  · rw [sdiff_take_succ _ hk]
    exact (hbs k hk).2

/-! ### The Schützenberger involution (Definition A1.2.8) -/

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

section

open Finset

/-- The entries of a standard tableau are smaller than its number of cells. -/
theorem entry_lt_card {V : SkewFilling} (hV : V.IsStandard) {x : ℕ × ℕ} (hx : x ∈ V.cells) :
    V.entry x < V.cells.card :=
  mem_range.1 (hV.2 ▸ mem_image_of_mem V.entry hx)

/-- The lower closure of a finite set of cells, as a Young diagram. -/
def lowerClosureDiagram (S : Finset (ℕ × ℕ)) : YoungDiagram where
  cells := S.biUnion fun c => range (c.1 + 1) ×ˢ range (c.2 + 1)
  isLowerSet := by
    intro x y hxy hy
    simp only [coe_biUnion, coe_product, coe_range, Set.mem_iUnion, Set.mem_prod, Set.mem_Iio,
      mem_coe] at hy ⊢
    obtain ⟨c, hc, h1, h2⟩ := hy
    exact ⟨c, hc, hxy.1.trans_lt h1, hxy.2.trans_lt h2⟩

/-- A cell lies in the lower closure of `S` iff it lies weakly below some cell of `S`. -/
theorem mem_lowerClosureDiagram {S : Finset (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ (lowerClosureDiagram S).cells ↔ ∃ c ∈ S, x ≤ c := by
  simp only [lowerClosureDiagram, mem_biUnion, mem_product, mem_range, Nat.lt_succ_iff,
    Prod.le_def]

/-- A skew shape is convex (p. 419): if `S` is a skew shape and `x ≤ y ≤ z` are cells
(componentwise) with `x, z ∈ S`, then `y ∈ S`; that is, `S` is order-connected. Stated as an
equivalence: conversely every finite order-connected set of cells (the empty set included) is a
skew shape `λ/μ`, with `λ` the lower closure of `S` and `μ = λ \ S`. -/
@[enumerative_combinatorics "lem_7A1_2_p419_skew_shape_convex"]
theorem isSkewShape_iff_ordConnected (S : Finset (ℕ × ℕ)) :
    IsSkewShape S ↔ (S : Set (ℕ × ℕ)).OrdConnected := by
  constructor
  · rintro ⟨lam, mu, -, rfl⟩
    refine ⟨fun x hx z hz y hy => ?_⟩
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at hx hz ⊢
    exact ⟨lam.isLowerSet hy.2 hz.1, fun h => hx.2 (mu.isLowerSet hy.1 h)⟩
  · intro hS
    let lam := lowerClosureDiagram S
    have hSlam : S ⊆ lam.cells := fun c hc => mem_lowerClosureDiagram.2 ⟨c, hc, le_rfl⟩
    let mu : YoungDiagram :=
      { cells := lam.cells \ S
        isLowerSet := by
          intro y x hxy hy
          simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at hy ⊢
          refine ⟨lam.isLowerSet hxy hy.1, fun hx => hy.2 ?_⟩
          obtain ⟨z, hz, hyz⟩ := mem_lowerClosureDiagram.1 hy.1
          exact hS.out hx hz ⟨hxy, hyz⟩ }
    refine ⟨lam, mu, sdiff_subset, ?_⟩
    change S = lam.cells \ (lam.cells \ S)
    rw [sdiff_sdiff_right_self, inf_eq_inter, inter_eq_right.2 hSlam]

/-- A box marked `•` (Definition A1.2.1) via order-connectedness. -/
theorem isInnerBox_iff {S : Finset (ℕ × ℕ)} {b : ℕ × ℕ} :
    IsInnerBox S b ↔ b ∉ S ∧ ((b.1 + 1, b.2) ∈ S ∨ (b.1, b.2 + 1) ∈ S) ∧
      ((insert b S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected := by
  rw [IsInnerBox, isSkewShape_iff_ordConnected]

/-- A box marked `∘` (Definition A1.2.1) via order-connectedness. -/
theorem isOuterBox_iff {S : Finset (ℕ × ℕ)} {b : ℕ × ℕ} :
    IsOuterBox S b ↔ b ∉ S ∧
      ((0 < b.1 ∧ (b.1 - 1, b.2) ∈ S) ∨ (0 < b.2 ∧ (b.1, b.2 - 1) ∈ S)) ∧
      ((insert b S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected := by
  rw [IsOuterBox, isSkewShape_iff_ordConnected]

/-- The cells of a tableau form an order-connected set. -/
theorem ordConnected_cells {F : SkewFilling} (hF : F.IsTableau) :
    (F.cells : Set (ℕ × ℕ)).OrdConnected :=
  (isSkewShape_iff_ordConnected _).1 hF.isSkewShape

/-- The entries of a tableau weakly increase along the componentwise order of its cells. -/
theorem entry_le_of_le {F : SkewFilling} (hF : F.IsTableau) {x y : ℕ × ℕ} (hx : x ∈ F.cells)
    (hy : y ∈ F.cells) (hxy : x ≤ y) : F.entry x ≤ F.entry y := by
  obtain ⟨i, j⟩ := x
  obtain ⟨i', j'⟩ := y
  obtain ⟨hi, hj⟩ := Prod.mk_le_mk.1 hxy
  have hm : (i, j') ∈ F.cells :=
    (ordConnected_cells hF).out (mem_coe.2 hx) (mem_coe.2 hy)
      ⟨Prod.mk_le_mk.2 ⟨le_rfl, hj⟩, Prod.mk_le_mk.2 ⟨hi, le_rfl⟩⟩
  have h1 : F.entry (i, j) ≤ F.entry (i, j') := by
    rcases hj.lt_or_eq with hj | rfl
    · exact (hF.row_lt i j j' hx hm hj).le
    · exact le_rfl
  have h2 : F.entry (i, j') ≤ F.entry (i', j') := by
    rcases hi.lt_or_eq with hi | rfl
    · exact (hF.col_lt i i' j' hm hy hi).le
    · exact le_rfl
  exact h1.trans h2

/-- The cells of `F.restrictEntries a b` are the cells of `F` with entry in `[a, b)`. -/
theorem mem_restrictEntries_cells {F : SkewFilling} {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ (F.restrictEntries a b).cells ↔ c ∈ F.cells ∧ a ≤ F.entry c ∧ F.entry c < b := by
  simp [SkewFilling.restrictEntries, SkewFilling.mk']

/-- On its cells, `F.restrictEntries a b` has the same entries as `F`. -/
theorem restrictEntries_entry_of_mem {F : SkewFilling} {a b : ℕ} {c : ℕ × ℕ}
    (hc : c ∈ (F.restrictEntries a b).cells) : (F.restrictEntries a b).entry c = F.entry c := by
  simp only [SkewFilling.restrictEntries, SkewFilling.mk'] at hc ⊢
  exact if_pos hc

/-- Restricting a tableau to a range of entries gives a tableau (p. 428, implicit in the book's
"partial tableau `P^♯_{≤ j}`"): if `F` is a tableau, then for all `a, b` the partial tableau
`F|_{[a, b)}` of its entries `a ≤ x < b` is a tableau. -/
@[enumerative_combinatorics "lem_7A1_2_p428_restrict_tableau"]
theorem SkewFilling.IsTableau.restrictEntries {F : SkewFilling} (hF : F.IsTableau) (a b : ℕ) :
    (F.restrictEntries a b).IsTableau := by
  have he := fun {c} (hc : c ∈ (F.restrictEntries a b).cells) => restrictEntries_entry_of_mem hc
  refine ⟨(isSkewShape_iff_ordConnected _).2 ⟨fun x hx z hz y hy => ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_coe, mem_restrictEntries_cells] at hx hz ⊢
    have hyF : y ∈ F.cells := (ordConnected_cells hF).out (mem_coe.2 hx.1) (mem_coe.2 hz.1) hy
    exact ⟨hyF, hx.2.1.trans (entry_le_of_le hF hx.1 hyF hy.1),
      (entry_le_of_le hF hyF hz.1 hy.2).trans_lt hz.2.2⟩
  · intro i j j' h h' hjj'
    rw [he h, he h']
    exact hF.row_lt i j j' (mem_restrictEntries_cells.1 h).1 (mem_restrictEntries_cells.1 h').1
      hjj'
  · intro i i' j h h' hii'
    rw [he h, he h']
    exact hF.col_lt i i' j (mem_restrictEntries_cells.1 h).1 (mem_restrictEntries_cells.1 h').1
      hii'
  · intro x hx y hy hxy
    rw [mem_coe] at hx hy
    rw [he hx, he hy] at hxy
    exact hF.injOn (mem_restrictEntries_cells.1 hx).1 (mem_restrictEntries_cells.1 hy).1 hxy

end

end EnumerativeCombinatorics
