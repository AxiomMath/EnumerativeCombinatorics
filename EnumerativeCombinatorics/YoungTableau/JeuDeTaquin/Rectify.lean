/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideTableau
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideReverse
public import EnumerativeCombinatorics.YoungTableau.Knuth.TwoRowExchange
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideKnuth
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows

/-!
# Rectification by a chain of inner slides

The proofs of the claims of Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999), "Jeu de Taquin" (by S. Fomin), pp. 421-422 about the
rectification `jdt(T)`.

The rectification `rectify F` slides, one at a time, into the lexicographically largest cell `b` of
the smallest inner shape `I(F)` of `F`. For a tableau `F` this `b` is a box marked `•`, and the
slide shrinks `I(F)` strictly: the final hole `h` of the slide is a cell of `F` with no cell of
`{b} ∪ F` strictly above it componentwise, so `h` leaves the lower closure of the cells. After
`#I(F)` steps the inner shape is empty, that is, the shape is straight. Uniqueness comes from
Lemma A1.2.3 and the fact that straight-shape tableaux with Knuth equivalent reading words are
equal.

## Main results

* `isInnerBox_rectifyBox`: the box of a rectification step is marked `•`.
* `card_innerShape_rectifyStep_lt`: a rectification step shrinks the inner shape.
* `rectify_isTableau_isStraight_jdtEquiv`: `rectify F` is a straight-shape tableau
  jeu de taquin equivalent to `F`.
* `existsUnique_isStraight_jdtEquiv`: Theorem A1.2.4.
* `jdtEquiv_iff_knuthEquiv`: Corollary A1.2.5.
* `rectify_antidiagonalOfPerm`: Corollary A1.2.6.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Appendix 1, Section A1.2.

## Rectification: the fundamental theorem of jeu de taquin

Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), "Jeu de Taquin" (by S. Fomin), pp. 421-422: each jeu de taquin equivalence
class of tableaux contains exactly one tableau of straight shape (Theorem A1.2.4), its
rectification `jdt(T)`; the reading word of `jdt(T)` is Knuth equivalent to that of `T`
((A1.133)); two standard tableaux are jeu de taquin equivalent if and only if their reading words
are Knuth equivalent (Corollary A1.2.5); and the rectification of the antidiagonal tableau `T_w`
of a permutation `w` is the insertion tableau of `w` (Corollary A1.2.6).

### Main statements

* `existsUnique_isStraight_jdtEquiv`: Theorem A1.2.4.
* `rectify_spec`: `rectify F` is the book's `jdt(F)`.
* `knuthEquiv_readingWord_rectify`: (A1.133).
* `jdtEquiv_iff_knuthEquiv`: Corollary A1.2.5.
* `rectify_antidiagonalOfPerm`: Corollary A1.2.6.

### Conventions

* Cells are `0`-indexed `(row, column)` pairs, row `0` on top (English notation); a tableau is a
  `SkewFilling` satisfying `SkewFilling.IsTableau` (skew shape, rows and columns strictly
  increasing, distinct entries), a standard one satisfies `SkewFilling.IsStandard` (entries
  `0, …, N - 1`, the book's `1, …, N`); skew standard tableaux are included.
* Theorem A1.2.4, the characterisation of `rectify` and (A1.133) are stated for tableaux with
  distinct entries, not only for standard ones; Corollary A1.2.5 is for standard tableaux, as
  printed.
* The rectification `jdt(T)` is the shared `rectify`, defined by a fixed order of slides;
  `rectify_spec` says it is the unique straight-shape tableau jeu de taquin equivalent to `T`,
  the book's definition.
* A permutation `w ∈ 𝔖_n` is an `Equiv.Perm (Fin n)` with values `0, …, n - 1`; its insertion
  tableau is Chapter 7's `(rsk (permNatMatrix w)).1`, a row list (top row first), read as a
  filling by `SkewFilling.ofRows`.

The tagged statements of this group are stated in the files that prove them: this file,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### The smallest inner shape -/

/-- A cell lies in the inner shape of `F` iff it lies below some cell of `F` and is not a cell of
`F`. -/
theorem mem_innerShape {F : SkewFilling} {x : ℕ × ℕ} :
    x ∈ F.innerShape ↔ (∃ c ∈ F.cells, x ≤ c) ∧ x ∉ F.cells := by
  rw [SkewFilling.innerShape, mem_sdiff]
  exact and_congr_left' mem_lowerClosureDiagram

/-- A filling with empty inner shape has straight shape. -/
theorem isStraight_of_innerShape_eq_empty {F : SkewFilling} (h : F.innerShape = ∅) :
    F.IsStraight := by
  intro y x hxy hy
  by_contra hx
  have : x ∈ F.innerShape := mem_innerShape.2 ⟨⟨y, hy, hxy⟩, hx⟩
  simp [h] at this

/-- A cell of the inner shape of a tableau that is maximal in it (componentwise) is a box marked
`•` (Definition A1.2.1). -/
theorem isInnerBox_of_maximal {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : b ∈ F.innerShape) (hmax : ∀ y ∈ F.innerShape, b ≤ y → y = b) :
    IsInnerBox F.cells b := by
  have hconv := ordConnected_cells hF
  obtain ⟨⟨c, hc, hbc⟩, hbF⟩ := mem_innerShape.1 hb
  have key : ∀ y, b ≤ y → y ≤ c → y ≠ b → y ∈ F.cells := by
    intro y hby hyc hyb
    by_contra hyF
    exact hyb (hmax y (mem_innerShape.2 ⟨⟨c, hc, hyc⟩, hyF⟩) hby)
  refine isInnerBox_iff.2 ⟨hbF, ?_, ⟨fun x hx z hz y hy => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.le_def.1 hbc
    rcases h2.lt_or_eq with h2 | h2
    · right
      exact key _ (Prod.le_def.2 ⟨le_rfl, Nat.le_succ _⟩) (Prod.le_def.2 ⟨h1, h2⟩)
        (fun h => by simp [Prod.ext_iff] at h)
    · have h1 : b.1 < c.1 := h1.lt_of_ne fun h1 => hbF (Prod.ext h1 h2 ▸ hc)
      left
      exact key _ (Prod.le_def.2 ⟨Nat.le_succ _, le_rfl⟩) (Prod.le_def.2 ⟨h1, h2.le⟩)
        (fun h => by simp [Prod.ext_iff] at h)
  · simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hz ⊢
    rcases hx with rfl | hx
    · rcases hz with rfl | hz
      · exact Or.inl (le_antisymm hy.2 hy.1)
      · by_cases hyb : y = x
        · exact Or.inl hyb
        · right
          by_contra hyF
          exact hyb (hmax y (mem_innerShape.2 ⟨⟨z, hz, hy.2⟩, hyF⟩) hy.1)
    · rcases hz with rfl | hz
      · exact absurd (hconv.out (mem_coe.2 hx) (mem_coe.2 hc) ⟨hy.1.trans hy.2, hbc⟩) hbF
      · exact Or.inr (hconv.out (mem_coe.2 hx) (mem_coe.2 hz) hy)

/-- The box of a rectification step: the lexicographically largest cell of the inner shape. -/
def rectifyBox (F : SkewFilling) (h : F.innerShape.Nonempty) : ℕ × ℕ :=
  ofLex ((F.innerShape.image toLex).max' (h.image _))

/-- The box of a rectification step lies in the inner shape. -/
theorem rectifyBox_mem {F : SkewFilling} (h : F.innerShape.Nonempty) :
    rectifyBox F h ∈ F.innerShape := by
  obtain ⟨x, hx, hx'⟩ := mem_image.1 ((F.innerShape.image toLex).max'_mem (h.image _))
  rwa [rectifyBox, ← hx']

/-- Every cell of the inner shape is lexicographically at most the box of a rectification step. -/
theorem toLex_le_rectifyBox {F : SkewFilling} (h : F.innerShape.Nonempty) {y : ℕ × ℕ}
    (hy : y ∈ F.innerShape) : toLex y ≤ toLex (rectifyBox F h) :=
  (F.innerShape.image toLex).le_max' _ (mem_image_of_mem _ hy)

/-- The box of a rectification step of a tableau is marked `•`. -/
theorem isInnerBox_rectifyBox {F : SkewFilling} (hF : F.IsTableau) (h : F.innerShape.Nonempty) :
    IsInnerBox F.cells (rectifyBox F h) := by
  refine isInnerBox_of_maximal hF (rectifyBox_mem h) fun y hy hby => ?_
  by_contra hne
  exact absurd (toLex_le_rectifyBox h hy)
    (not_le.2 (Prod.Lex.toLex_strictMono (lt_of_le_of_ne hby (Ne.symm hne))))

/-- For a nonempty inner shape, a rectification step is the slide into the box `rectifyBox F h`. -/
theorem rectifyStep_of_nonempty {F : SkewFilling} (h : F.innerShape.Nonempty) :
    rectifyStep F = jdtSlide F (rectifyBox F h) := by
  rw [rectifyStep, dif_pos h]
  rfl

/-- For an empty inner shape, a rectification step leaves the filling unchanged. -/
theorem rectifyStep_of_not_nonempty {F : SkewFilling} (h : ¬F.innerShape.Nonempty) :
    rectifyStep F = F := by
  rw [rectifyStep, dif_neg h]

/-! ### An inner slide into a cell of the inner shape shrinks it -/

/-- The slide of a tableau into a box marked `•` lying in its inner shape has an inner shape
contained in the old one without that box. -/
theorem innerShape_jdtSlide_subset {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b) (hbI : b ∈ F.innerShape) :
    (jdtSlide F b).innerShape ⊆ F.innerShape.erase b := by
  obtain ⟨-, m, hm1, -, h, h0, hrun, hholes, hmem, -, hlt, hright, hdown, -⟩ :=
    innerSlideAux_path hF hb
  have hconv := ordConnected_cells hF
  set e := h m with he
  have hhole : slideHole F b = e := by rw [slideHole, hrun, hholes m le_rfl]
  have hcells : (jdtSlide F b).cells = (insert b F.cells).erase e := by
    rw [← hhole]
    rfl
  have hbe : b < e := h0 ▸ hlt 0 m (by omega) le_rfl
  have heF : e ∈ F.cells := hmem m hm1 le_rfl
  obtain ⟨⟨cb, hcb, hbcb⟩, -⟩ := mem_innerShape.1 hbI
  have hnot : ∀ c ∈ insert b F.cells, e ≤ c → c = e := by
    intro c hc hec
    rcases mem_insert.1 hc with rfl | hc
    · exact absurd (lt_of_lt_of_le hbe hec) (lt_irrefl _)
    · by_contra hce
      obtain ⟨h1, h2⟩ := Prod.le_def.1 hec
      rcases h1.lt_or_eq with h1 | h1
      · exact hdown (mem_insert_of_mem (hconv.out (mem_coe.2 heF) (mem_coe.2 hc)
          ⟨Prod.le_def.2 ⟨Nat.le_succ _, le_rfl⟩, Prod.le_def.2 ⟨h1, h2⟩⟩))
      · have h2 : e.2 < c.2 := h2.lt_of_ne fun h2 => hce (Prod.ext h1 h2).symm
        exact hright (mem_insert_of_mem (hconv.out (mem_coe.2 heF) (mem_coe.2 hc)
          ⟨Prod.le_def.2 ⟨le_rfl, Nat.le_succ _⟩, Prod.le_def.2 ⟨h1.le, h2⟩⟩))
  intro x hx
  obtain ⟨⟨c, hc, hxc⟩, hxG⟩ := mem_innerShape.1 hx
  rw [hcells, mem_erase] at hc hxG
  refine mem_erase.2 ⟨fun hxb => hxG ⟨hxb ▸ hbe.ne, hxb ▸ mem_insert_self _ _⟩, ?_⟩
  refine mem_innerShape.2 ⟨?_, fun hxF => ?_⟩
  · rcases mem_insert.1 hc.2 with rfl | hc'
    · exact ⟨cb, hcb, hxc.trans hbcb⟩
    · exact ⟨c, hc', hxc⟩
  · have hxe : x = e := by
      by_contra hxe
      exact hxG ⟨hxe, mem_insert_of_mem hxF⟩
    exact hc.1 (hnot c hc.2 (hxe ▸ hxc))

/-- A rectification step of a tableau with nonempty inner shape strictly shrinks the inner
shape. -/
theorem card_innerShape_rectifyStep_lt {F : SkewFilling} (hF : F.IsTableau)
    (h : F.innerShape.Nonempty) : (rectifyStep F).innerShape.card < F.innerShape.card := by
  rw [rectifyStep_of_nonempty h]
  calc (jdtSlide F (rectifyBox F h)).innerShape.card
      ≤ (F.innerShape.erase (rectifyBox F h)).card :=
        card_le_card (innerShape_jdtSlide_subset hF (isInnerBox_rectifyBox hF h) (rectifyBox_mem h))
    _ < F.innerShape.card := card_erase_lt_of_mem (rectifyBox_mem h)

/-- A rectification step of a tableau is a tableau, jeu de taquin equivalent to it, whose inner
shape has at most `#I(F) - 1` cells. -/
theorem rectifyStep_spec {F : SkewFilling} (hF : F.IsTableau) :
    (rectifyStep F).IsTableau ∧ JdtEquiv F (rectifyStep F) ∧
      (rectifyStep F).innerShape.card ≤ F.innerShape.card - 1 := by
  by_cases h : F.innerShape.Nonempty
  · have hlt := card_innerShape_rectifyStep_lt hF h
    have hb := isInnerBox_rectifyBox hF h
    rw [rectifyStep_of_nonempty h] at hlt ⊢
    exact ⟨(hF.jdtSlide (Or.inl hb)).1,
      Relation.ReflTransGen.single ⟨_, Or.inl hb, rfl⟩, by omega⟩
  · rw [rectifyStep_of_not_nonempty h, not_nonempty_iff_eq_empty.1 h]
    exact ⟨hF, Relation.ReflTransGen.refl, by simp⟩

/-- After `k` rectification steps a tableau is still a tableau, jeu de taquin equivalent to the
original one, whose inner shape has at most `#I(F) - k` cells. -/
theorem iterate_rectifyStep_spec {F : SkewFilling} (hF : F.IsTableau) (k : ℕ) :
    (rectifyStep^[k] F).IsTableau ∧ JdtEquiv F (rectifyStep^[k] F) ∧
      (rectifyStep^[k] F).innerShape.card ≤ F.innerShape.card - k := by
  induction k with
  | zero => exact ⟨hF, Relation.ReflTransGen.refl, by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := rectifyStep_spec ih.1
    rw [Function.iterate_succ_apply']
    exact ⟨h1, ih.2.1.trans h2, by omega⟩

/-- The rectification of a tableau is a tableau of straight shape, jeu de taquin equivalent to
it. -/
theorem rectify_isTableau_isStraight_jdtEquiv {F : SkewFilling} (hF : F.IsTableau) :
    (rectify F).IsTableau ∧ (rectify F).IsStraight ∧ JdtEquiv F (rectify F) := by
  obtain ⟨h1, h2, h3⟩ := iterate_rectifyStep_spec hF F.innerShape.card
  refine ⟨h1, isStraight_of_innerShape_eq_empty ?_, h2⟩
  rw [← card_eq_zero, rectify]
  omega

/-! ### Jeu de taquin equivalence and Knuth equivalence -/

/-- Along a chain of slides of a tableau, every filling is a tableau and its reading word is Knuth
equivalent to the original one. -/
theorem isTableau_and_knuthEquiv_of_jdtEquiv {F G : SkewFilling} (hF : F.IsTableau)
    (h : JdtEquiv F G) : G.IsTableau ∧ KnuthEquiv G.readingWord F.readingWord := by
  induction h with
  | refl => exact ⟨hF, Relation.EqvGen.refl _⟩
  | tail _ hst ih =>
    obtain ⟨b, hb, rfl⟩ := hst
    exact ⟨(ih.1.jdtSlide hb).1, (knuthEquiv_readingWord_jdtSlide ih.1 hb).trans ih.2⟩

/-- Lemma A1.2.3 along a chain of slides (p. 421): if the tableau `G` is obtained from the tableau
`F` by a sequence of jeu de taquin slides, the reading word of `G` is Knuth equivalent to that of
`F`. -/
@[enumerative_combinatorics "lem_7A1_2_p421_knuthEquiv_of_jdtEquiv"]
theorem knuthEquiv_readingWord_of_jdtEquiv {F G : SkewFilling} (hF : F.IsTableau)
    (h : JdtEquiv F G) : KnuthEquiv G.readingWord F.readingWord :=
  (isTableau_and_knuthEquiv_of_jdtEquiv hF h).2

/-- The rectification `rectify F` is the book's `jdt(F)` (p. 421): it is a tableau of straight
shape, jeu de taquin equivalent to `F`, and it is the only straight-shape tableau jeu de taquin
equivalent to `F`. -/
@[enumerative_combinatorics "lem_7A1_2_p421_rectify_spec"]
theorem rectify_spec {F : SkewFilling} (hF : F.IsTableau) :
    (rectify F).IsTableau ∧ (rectify F).IsStraight ∧ JdtEquiv F (rectify F) ∧
      ∀ U : SkewFilling, U.IsTableau → U.IsStraight → JdtEquiv F U → U = rectify F := by
  obtain ⟨h1, h2, h3⟩ := rectify_isTableau_isStraight_jdtEquiv hF
  refine ⟨h1, h2, h3, fun U hU hU' hFU =>
    SkewFilling.eq_of_isStraight_of_knuthEquiv hU hU' h1 h2 ?_⟩
  exact (knuthEquiv_readingWord_of_jdtEquiv hF hFU).trans
    (knuthEquiv_readingWord_of_jdtEquiv hF h3).symm

/-- **Theorem A1.2.4** (the fundamental theorem of jeu de taquin, p. 421): the jeu de taquin
equivalence class of a (skew) tableau `F` contains exactly one tableau of straight shape. -/
@[enumerative_combinatorics "thm_7A1_2_4"]
theorem existsUnique_isStraight_jdtEquiv {F : SkewFilling} (hF : F.IsTableau) :
    ∃! U : SkewFilling, U.IsTableau ∧ U.IsStraight ∧ JdtEquiv F U := by
  obtain ⟨h1, h2, h3, h4⟩ := rectify_spec hF
  exact ⟨rectify F, ⟨h1, h2, h3⟩, fun U hU => h4 U hU.1 hU.2.1 hU.2.2⟩

/-- **(A1.133)** (p. 421): the reading word of the rectification `jdt(T)` of a tableau `T` is
Knuth equivalent to the reading word of `T`. -/
@[enumerative_combinatorics "lem_7A1_2_p421_eqA1_133"]
theorem knuthEquiv_readingWord_rectify {F : SkewFilling} (hF : F.IsTableau) :
    KnuthEquiv (rectify F).readingWord F.readingWord :=
  knuthEquiv_readingWord_of_jdtEquiv hF (rectify_isTableau_isStraight_jdtEquiv hF).2.2

/-- **Corollary A1.2.5** (p. 421): two standard (skew) tableaux are jeu de taquin equivalent if
and only if their reading words are Knuth equivalent. -/
@[enumerative_combinatorics "cor_7A1_2_5"]
theorem jdtEquiv_iff_knuthEquiv {F G : SkewFilling} (hF : F.IsStandard) (hG : G.IsStandard) :
    JdtEquiv F G ↔ KnuthEquiv F.readingWord G.readingWord := by
  refine ⟨fun h => (knuthEquiv_readingWord_of_jdtEquiv hF.1 h).symm, fun h => ?_⟩
  obtain ⟨hF1, hF2, hF3⟩ := rectify_isTableau_isStraight_jdtEquiv hF.1
  obtain ⟨hG1, hG2, hG3⟩ := rectify_isTableau_isStraight_jdtEquiv hG.1
  have heq : rectify F = rectify G :=
    SkewFilling.eq_of_isStraight_of_knuthEquiv hF1 hF2 hG1 hG2 <|
      ((knuthEquiv_readingWord_rectify hF.1).trans h).trans
        (knuthEquiv_readingWord_rectify hG.1).symm
  exact hF3.trans (heq ▸ JdtEquiv.symm hG.1 hG3)

/-! ### The antidiagonal tableau of a permutation -/

section Antidiagonal

variable {n : ℕ} (w : Equiv.Perm (Fin n))

/-- The cells of the antidiagonal tableau `T_w` are the cells `(n - 1 - j, j)` with `j < n`. -/
theorem mem_antidiagonalOfPerm_cells {c : ℕ × ℕ} :
    c ∈ (antidiagonalOfPerm w).cells ↔ c.2 < n ∧ c.1 = n - 1 - c.2 := by
  simp only [antidiagonalOfPerm, SkewFilling.mk', mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.2, rfl⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨c.2, h⟩, Prod.ext h'.symm rfl⟩

/-- The entry of `T_w` in the cell `(n - 1 - k, k)` is `w k`. -/
theorem entry_antidiagonalOfPerm {k : ℕ} (hk : k < n) :
    (antidiagonalOfPerm w).entry (n - 1 - k, k) = w ⟨k, hk⟩ := by
  have hmem := (mem_antidiagonalOfPerm_cells w (c := (n - 1 - k, k))).2 ⟨hk, rfl⟩
  exact (if_pos hmem).trans (dif_pos hk)

/-- The antidiagonal skew tableau `T_w` of a permutation is a tableau. -/
theorem isTableau_antidiagonalOfPerm : (antidiagonalOfPerm w).IsTableau := by
  have hm := fun c => mem_antidiagonalOfPerm_cells w (c := c)
  refine ⟨(isSkewShape_iff_ordConnected _).2 ⟨fun x hx z hz y hy => ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_coe, hm] at hx hz ⊢
    obtain ⟨h1, h2⟩ := Prod.le_def.1 hy.1
    obtain ⟨h3, h4⟩ := Prod.le_def.1 hy.2
    omega
  · intro i j j' h h' hjj'
    rw [hm] at h h'
    omega
  · intro i i' j h h' hii'
    rw [hm] at h h'
    omega
  · intro x hx y hy hxy
    rw [mem_coe, hm] at hx hy
    have ex : x = (n - 1 - x.2, x.2) := Prod.ext hx.2 rfl
    have ey : y = (n - 1 - y.2, y.2) := Prod.ext hy.2 rfl
    rw [ex, ey, entry_antidiagonalOfPerm w hx.1, entry_antidiagonalOfPerm w hy.1] at hxy
    have := Fin.ext_iff.1 (w.injective (Fin.ext hxy))
    rw [ex, ey, show x.2 = y.2 from this]

/-- The reading word of the antidiagonal tableau `T_w` is the one-line word of `w` (p. 422). -/
theorem readingWord_antidiagonalOfPerm :
    (antidiagonalOfPerm w).readingWord = oneLineWord w := by
  have hm := fun c => mem_antidiagonalOfPerm_cells w (c := c)
  rcases n with _ | m
  · have : (antidiagonalOfPerm w).cells = ∅ := by
      ext c
      simp only [hm, Finset.notMem_empty, iff_false]
      omega
    simp [SkewFilling.readingWord, this, oneLineWord]
  · set F := antidiagonalOfPerm w
    have hs1 : F.cells.sup Prod.fst = m := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) ?_
      · rw [hm] at hc
        omega
      · exact Finset.le_sup (f := Prod.fst) ((hm (m, 0)).2 ⟨by omega, rfl⟩)
    have hs2 : F.cells.sup Prod.snd = m := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) ?_
      · rw [hm] at hc
        omega
      · exact Finset.le_sup (f := Prod.snd) ((hm (0, m)).2 ⟨by omega, by simp⟩)
    have hrow : ∀ i ∈ (List.range (m + 1)).reverse,
        (((List.range (m + 1)).filter fun j => decide ((i, j) ∈ F.cells)).map
          fun j => F.entry (i, j)) = [F.entry (m - (m - i), m - i)] := by
      intro i hi
      rw [List.mem_reverse, List.mem_range] at hi
      have hfilter : ((List.range (m + 1)).filter fun j => decide ((i, j) ∈ F.cells)) =
          [m - i] := by
        rw [List.filter_congr (q := fun j => decide (j = m - i)) fun j hj => by
          rw [List.mem_range] at hj
          simp only [hm, decide_eq_decide]
          omega]
        rw [List.filter_eq, List.count_eq_one_of_mem List.nodup_range
          (List.mem_range.2 (by omega))]
        rfl
      rw [hfilter, List.map_singleton, show m - (m - i) = i by omega]
    rw [SkewFilling.readingWord, hs1, hs2, List.flatMap_congr hrow, ← List.map_eq_flatMap]
    have hmap : ∀ f : ℕ → ℕ, ((List.range (m + 1)).reverse.map fun i => f (m + 1 - 1 - i)) =
        List.ofFn fun j : Fin (m + 1) => f j := by
      intro f
      apply List.ext_getElem (by simp)
      intro k h1 _
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.getElem_ofFn,
        List.length_range]
      congr 1
      simp only [List.length_map, List.length_reverse, List.length_range] at h1
      omega
    refine (hmap fun k => F.entry (m + 1 - 1 - k, k)).trans ?_
    simp only [oneLineWord, F]
    congr 1
    funext j
    rw [entry_antidiagonalOfPerm w j.2]

end Antidiagonal

/-- **Corollary A1.2.6** (p. 422): for a permutation `w = w_1 ⋯ w_n ∈ 𝔖_n`, the rectification
`jdt(T_w)` of the antidiagonal skew tableau `T_w` (`w_1` bottom left, `w_n` top right) is the
insertion tableau of `w`. -/
@[enumerative_combinatorics "cor_7A1_2_6"]
theorem rectify_antidiagonalOfPerm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rectify (antidiagonalOfPerm w) = SkewFilling.ofRows (rsk (permNatMatrix w)).1 := by
  have hT := isTableau_antidiagonalOfPerm w
  obtain ⟨h1, h2, -⟩ := rectify_isTableau_isStraight_jdtEquiv hT
  have hP := isDistinctTableau_rsk_permNatMatrix_fst w
  refine SkewFilling.eq_of_isStraight_of_knuthEquiv h1 h2 (isTableau_ofRows hP)
    (isStraight_ofRows hP.2.2.1) ?_
  refine (knuthEquiv_readingWord_rectify hT).trans ?_
  rw [readingWord_antidiagonalOfPerm, readingWord_ofRows, rsk_permNatMatrix_fst]
  exact knuthEquiv_readingWord_insertWord (nodup_ofFn_perm w)

end

end EnumerativeCombinatorics

