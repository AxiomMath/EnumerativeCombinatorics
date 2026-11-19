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
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Rectify
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.DiagramChain
public import EnumerativeCombinatorics.PPartition.SchurLabeling

/-!
# The tableaux along a sequence of inner slides

Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), pp. 423-424: for a standard tableau `T` of shape `λ/μ` and a valid sequence of
inner slides into the boxes of `μ`, one corner of the current inner shape `μ_k` at a time, every
tableau along the way is a standard tableau of a skew shape `κ_k/μ_k`; and once every box of `μ`
has been slid into, the result is the rectification `jdt(T)`, whatever the order of the slides.

## Main results

* `slideSeq_isStandard`: the tableaux along a slide sequence are standard, of shape
  `κ_k/μ_k`.
* `slideSeq_length_eq_rectify`: a complete slide sequence ends in `jdt(T)`.

## Implementation notes

A slide into a corner `b` of `μ_k` with a cell of the tableau to its right or below it is a slide
into a box marked `•`; its vacated box is a maximal cell of `μ_k ∪ κ_k/μ_k`. A slide into a corner
with no cell of the tableau to its right or below it moves nothing: the run is the outer one, and
it stops at once since the cells to the left of and above `b` lie in `μ_k`. Such a slide is not a
jeu de taquin slide in the sense of `IsJdtSlide`, but it does not change the tableau, so the
tableau stays jeu de taquin equivalent to `T`, and `rectify_spec` identifies the final tableau.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset SkewFilling

/-- A standard tableau of shape `λ/μ` (Chapter 7's) is a standard tableau as a filling. -/
theorem isStandard_ofSkewSSYT {lam mu : YoungDiagram} (T : SkewStandardYoungTableau lam mu) :
    (ofSkewSSYT T.1).IsStandard := by
  have hentry : ∀ c ∈ lam.cells \ mu.cells, (ofSkewSSYT T.1).entry c = T.1 c.1 c.2 :=
    fun c hc => if_pos hc
  have hinj : Set.InjOn (ofSkewSSYT T.1).entry (ofSkewSSYT T.1).cells := by
    intro c hc d hd h
    have := SkewStandardYoungTableau.entry_injective T (a₁ := ⟨c, hc⟩) (a₂ := ⟨d, hd⟩)
      (by simpa [hentry c hc, hentry d hd] using h)
    exact congrArg Subtype.val this
  have hcells : (ofSkewSSYT T.1).cells = lam.cells \ mu.cells := rfl
  refine ⟨⟨⟨lam, mu, T.1.inner_le, rfl⟩, ?_, ?_, hinj⟩, ?_⟩
  · intro i j j' hj hj' hjj'
    rw [hentry _ hj, hentry _ hj']
    refine lt_of_le_of_ne (T.1.row_weak' hjj' (mem_sdiff.1 hj').1 (mem_sdiff.1 hj).2) ?_
    intro h
    have := hinj hj hj' (by rwa [hentry _ hj, hentry _ hj'])
    simp only [Prod.mk.injEq, true_and] at this
    omega
  · intro i i' j hi hi' hii'
    rw [hentry _ hi, hentry _ hi']
    exact T.1.col_strict' hii' (mem_sdiff.1 hi').1 (mem_sdiff.1 hi).2
  · refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      rw [mem_range, hentry c hc, hcells]
      exact T.entry_lt hc
    · rw [card_range, card_image_of_injOn hinj]

/-- Let `S` and `M` be lower sets of cells and `c ∉ M` a cell whose lower and right neighbours
lie in `M` whenever they lie in `S`. Then no cell of `S` is strictly above `c`. -/
theorem not_lt_of_neighbours {M S : Finset (ℕ × ℕ)} (hS : IsLowerSet (S : Set (ℕ × ℕ)))
    (hM : IsLowerSet (M : Set (ℕ × ℕ))) {c : ℕ × ℕ} (hcM : c ∉ M)
    (hdown : (c.1 + 1, c.2) ∈ S → (c.1 + 1, c.2) ∈ M)
    (hright : (c.1, c.2 + 1) ∈ S → (c.1, c.2 + 1) ∈ M) :
    ∀ x ∈ S, ¬ c < x := by
  intro x hx hlt
  rcases Prod.lt_iff.1 hlt with h | h
  · exact hcM (hM (Prod.mk_le_mk.2 ⟨Nat.le_succ _, le_rfl⟩)
      (hdown (hS (Prod.mk_le_mk.2 h : (c.1 + 1, c.2) ≤ x) hx)))
  · exact hcM (hM (Prod.mk_le_mk.2 ⟨le_rfl, Nat.le_succ _⟩)
      (hright (hS (Prod.mk_le_mk.2 h : (c.1, c.2 + 1) ≤ x) hx)))

/-- The outer sliding process stops at once at a hole with no cell to its left or above it. -/
theorem outerSlideAux_eq_self {S : Finset (ℕ × ℕ)} {b : ℕ × ℕ}
    (hleft : 0 < b.2 → (b.1, b.2 - 1) ∉ S) (habove : 0 < b.1 → (b.1 - 1, b.2) ∉ S)
    (n : ℕ) (f : ℕ × ℕ → ℕ) : outerSlideAux S n b f = (b, f) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : ¬ (0 < b.2 ∧ (b.1, b.2 - 1) ∈ S) := fun h => hleft h.1 h.2
    have h2 : ¬ (0 < b.1 ∧ (b.1 - 1, b.2) ∈ S) := fun h => habove h.1 h.2
    simp only [outerSlideAux, if_neg h1, if_neg h2]

/-- A slide into a box marked `•`: if `b` is a corner of the lower set `M` with a cell of the
standard tableau `G` to its right or below it, then `jdt_b(G)` is a jeu de taquin slide of `G`,
standard with as many cells as `G`, disjoint from `M.erase b`, with `M.erase b ∪ jdt_b(G)` a lower
set. -/
theorem jdtSlide_corner_of_mem {G : SkewFilling} (hG : G.IsStandard) {M : Finset (ℕ × ℕ)}
    (hM : IsLowerSet (M : Set (ℕ × ℕ))) (hdisj : Disjoint G.cells M)
    (hMG : IsLowerSet ((M ∪ G.cells : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) {b : ℕ × ℕ} (hbM : b ∈ M)
    (hMb : IsLowerSet ((M.erase b : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)))
    (hnb : (b.1 + 1, b.2) ∈ G.cells ∨ (b.1, b.2 + 1) ∈ G.cells) :
    (jdtSlide G b).IsStandard ∧ (jdtSlide G b).cells.card = G.cells.card ∧
      Disjoint (jdtSlide G b).cells (M.erase b) ∧
      IsLowerSet ((M.erase b ∪ (jdtSlide G b).cells : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∧
      IsJdtSlide G (jdtSlide G b) := by
  have hbG : b ∉ G.cells := fun h => disjoint_left.1 hdisj h hbM
  have hnotM : ∀ {x}, x ∈ G.cells → x ∉ M := fun hx => disjoint_left.1 hdisj hx
  have hcells : (jdtSlide G b).cells = (insert b G.cells).erase (slideHole G b) := rfl
  have hskew : IsSkewShape (insert b G.cells) := by
    refine ⟨⟨M ∪ G.cells, hMG⟩, ⟨M.erase b, hMb⟩, ?_, ?_⟩
    · intro x hx
      exact mem_union_left _ (mem_of_mem_erase hx)
    · ext x
      simp only [mem_insert, mem_sdiff, mem_union, mem_erase, not_and]
      grind
  have hinner : IsInnerBox G.cells b := ⟨hbG, hnb, hskew⟩
  obtain ⟨-, m, hm1, -, h, -, hrun, hholes, hmem, -, -, hright, hdown, -⟩ :=
    innerSlideAux_path hG.1 hinner
  have hhole : slideHole G b = h m := by
    rw [slideHole, hrun]
    exact hholes m le_rfl
  have hmG : h m ∈ G.cells := hmem m hm1 le_rfl
  refine ⟨hG.jdtSlide (Or.inl hinner), ?_, ?_, ?_, ⟨b, Or.inl hinner, rfl⟩⟩
  · rw [hcells, hhole, card_erase_of_mem (mem_insert_of_mem hmG), card_insert_of_notMem hbG,
      Nat.add_sub_cancel]
  · rw [hcells]
    refine disjoint_left.2 fun x hx hxM => ?_
    rcases mem_insert.1 (mem_of_mem_erase hx) with rfl | hx
    · exact (mem_erase.1 hxM).1 rfl
    · exact hnotM hx (mem_of_mem_erase hxM)
  · have heq : M.erase b ∪ (jdtSlide G b).cells = (M ∪ G.cells).erase (h m) := by
      rw [hcells, hhole]
      ext x
      simp only [mem_union, mem_erase, mem_insert]
      grind
    rw [heq]
    exact isLowerSet_erase_of_maximal hMG
      (not_lt_of_neighbours hMG hM (hnotM hmG)
        (fun hx => (mem_union.1 hx).resolve_right fun hx => hdown (mem_insert_of_mem hx))
        (fun hx => (mem_union.1 hx).resolve_right fun hx => hright (mem_insert_of_mem hx)))

/-- A slide into a hole `b` with no cell of `G` to its right, below it, to its left or above it
moves nothing: `jdt_b(G) = G`. -/
theorem jdtSlide_eq_self {G : SkewFilling} {b : ℕ × ℕ} (hbG : b ∉ G.cells)
    (hnb : ¬((b.1 + 1, b.2) ∈ G.cells ∨ (b.1, b.2 + 1) ∈ G.cells))
    (hleft : 0 < b.2 → (b.1, b.2 - 1) ∉ G.cells) (habove : 0 < b.1 → (b.1 - 1, b.2) ∉ G.cells) :
    jdtSlide G b = G := by
  have hrun : slideRun G b = (b, G.entry) := by
    rw [slideRun, if_neg hnb]
    exact outerSlideAux_eq_self hleft habove _ _
  ext1
  · change (insert b G.cells).erase (slideRun G b).1 = G.cells
    rw [hrun]
    exact erase_insert hbG
  · funext c
    change (if c ∈ (insert b G.cells).erase (slideRun G b).1 then (slideRun G b).2 c
      else 0) = G.entry c
    rw [hrun, erase_insert hbG]
    split_ifs with hc
    · rfl
    · exact (G.entry_eq_zero c hc).symm

/-- One step of a slide sequence (p. 423). Let `G` be a standard tableau whose cells are disjoint
from the lower set `M` with `M ∪ G` a lower set, and let `b` be a corner of `M` (`M.erase b` is a
lower set). Then `jdt_b(G)` is a standard tableau with as many cells as `G`, disjoint from
`M.erase b`, with `M.erase b ∪ jdt_b(G)` a lower set; and either `jdt_b(G)` is obtained from `G`
by a jeu de taquin slide, or (when no cell of `G` lies to the right of or below `b`) it is `G`. -/
theorem jdtSlide_corner {G : SkewFilling} (hG : G.IsStandard) {M : Finset (ℕ × ℕ)}
    (hM : IsLowerSet (M : Set (ℕ × ℕ))) (hdisj : Disjoint G.cells M)
    (hMG : IsLowerSet ((M ∪ G.cells : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) {b : ℕ × ℕ} (hbM : b ∈ M)
    (hMb : IsLowerSet ((M.erase b : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :
    (jdtSlide G b).IsStandard ∧ (jdtSlide G b).cells.card = G.cells.card ∧
      Disjoint (jdtSlide G b).cells (M.erase b) ∧
      IsLowerSet ((M.erase b ∪ (jdtSlide G b).cells : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∧
      (IsJdtSlide G (jdtSlide G b) ∨ jdtSlide G b = G) := by
  by_cases hnb : (b.1 + 1, b.2) ∈ G.cells ∨ (b.1, b.2 + 1) ∈ G.cells
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := jdtSlide_corner_of_mem hG hM hdisj hMG hbM hMb hnb
    exact ⟨h₁, h₂, h₃, h₄, Or.inl h₅⟩
  have hbG : b ∉ G.cells := fun h => disjoint_left.1 hdisj h hbM
  have hnotM : ∀ {x}, x ∈ G.cells → x ∉ M := fun hx => disjoint_left.1 hdisj hx
  rw [jdtSlide_eq_self hbG hnb
    (fun _ hx => hnotM hx (hM (Prod.mk_le_mk.2 ⟨le_rfl, Nat.sub_le _ _⟩) hbM))
    (fun _ hx => hnotM hx (hM (Prod.mk_le_mk.2 ⟨Nat.sub_le _ _, le_rfl⟩) hbM))]
  refine ⟨hG, rfl, disjoint_of_subset_right (erase_subset _ _) hdisj, ?_, Or.inr rfl⟩
  rw [← erase_eq_of_notMem hbG, ← erase_union_distrib]
  refine isLowerSet_erase_of_maximal hMG
    (not_lt_of_neighbours hMG hMb (fun h => (mem_erase.1 h).1 rfl) ?_ ?_)
  · intro hx
    rcases mem_union.1 hx with hx | hx
    · exact mem_erase.2 ⟨fun h => by simp [Prod.ext_iff] at h, hx⟩
    · exact absurd (Or.inl hx) hnb
  · intro hx
    rcases mem_union.1 hx with hx | hx
    · exact mem_erase.2 ⟨fun h => by simp [Prod.ext_iff] at h, hx⟩
    · exact absurd (Or.inr hx) hnb

/-- The invariants along a slide sequence: after `k ≤ #bs` slides the tableau is standard with
`|λ/μ|` cells, disjoint from the lower set `μ_k`, `μ_k` together with its cells is a lower set,
and the tableau is jeu de taquin equivalent to `T`. -/
theorem slideSeq_spec {lam mu : YoungDiagram} (T : SkewStandardYoungTableau lam mu)
    {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs) :
    ∀ k ≤ bs.length,
      ((slideSeq (ofSkewSSYT T.1) bs k).IsStandard ∧
        (slideSeq (ofSkewSSYT T.1) bs k).cells.card = (lam.cells \ mu.cells).card ∧
        Disjoint (slideSeq (ofSkewSSYT T.1) bs k).cells (mu.cells \ (bs.take k).toFinset) ∧
        IsLowerSet (((mu.cells \ (bs.take k).toFinset) ∪ (slideSeq (ofSkewSSYT T.1) bs k).cells :
          Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) ∧
      IsLowerSet ((mu.cells \ (bs.take k).toFinset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∧
      JdtEquiv (ofSkewSSYT T.1) (slideSeq (ofSkewSSYT T.1) bs k)
  | 0, _ => by
    have h0 : slideSeq (ofSkewSSYT T.1) bs 0 = ofSkewSSYT T.1 := rfl
    have hsub : mu.cells ⊆ lam.cells := T.1.inner_le
    simp only [h0, List.take_zero, List.toFinset_nil, sdiff_empty]
    refine ⟨⟨isStandard_ofSkewSSYT T, rfl, disjoint_sdiff_self_left, ?_⟩, mu.isLowerSet,
      Relation.ReflTransGen.refl⟩
    change IsLowerSet ((mu.cells ∪ (lam.cells \ mu.cells) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
    rw [union_sdiff_of_subset hsub]
    exact lam.isLowerSet
  | k + 1, hk => by
    have hk' : k < bs.length := hk
    obtain ⟨⟨hst, hcard, hdisj, hlow⟩, hM, hjdt⟩ := slideSeq_spec T hbs k hk'.le
    obtain ⟨hbM, hMb⟩ := hbs k hk'
    obtain ⟨hst', hcard', hdisj', hlow', hstep⟩ := jdtSlide_corner hst hM hdisj hlow hbM hMb
    rw [slideSeq_succ _ hk', sdiff_take_succ _ hk']
    refine ⟨⟨hst', hcard'.trans hcard, hdisj', hlow'⟩, hMb, ?_⟩
    rcases hstep with hstep | hstep
    · exact hjdt.tail hstep
    · rwa [hstep]

/-- The tableaux along a slide sequence (p. 423): for a standard tableau `T` of shape `λ/μ` and a
valid sequence `bs` of inner slides into the boxes of `μ`, after `k ≤ #bs` slides the tableau is a
standard tableau with `|λ/μ|` cells (entries `0, …, |λ/μ| - 1`, the book's `1, …, |λ/μ|`), its
cells are disjoint from the inner shape `μ_k = μ \ {bs[0], …, bs[k - 1]}`, and `μ_k` together with
its cells is a Young diagram: it has the skew shape `κ_k/μ_k`. -/
@[enumerative_combinatorics "lem_7A1_2_p423_slideSeq_tableau"]
theorem slideSeq_isStandard {lam mu : YoungDiagram} (T : SkewStandardYoungTableau lam mu)
    {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs) {k : ℕ} (hk : k ≤ bs.length) :
    (slideSeq (ofSkewSSYT T.1) bs k).IsStandard ∧
      (slideSeq (ofSkewSSYT T.1) bs k).cells.card = (lam.cells \ mu.cells).card ∧
      Disjoint (slideSeq (ofSkewSSYT T.1) bs k).cells (mu.cells \ (bs.take k).toFinset) ∧
      IsLowerSet (((mu.cells \ (bs.take k).toFinset) ∪ (slideSeq (ofSkewSSYT T.1) bs k).cells :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  (slideSeq_spec T hbs k hk).1

/-- Each slide of a valid sequence removes one box of `μ`: `|μ_k| + k = |μ|` for `k ≤ #bs`. -/
theorem card_sdiff_take_add {mu : Finset (ℕ × ℕ)} {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu bs) : ∀ k ≤ bs.length, (mu \ (bs.take k).toFinset).card + k = mu.card
  | 0, _ => by rw [List.take_zero, List.toFinset_nil, sdiff_empty, add_zero]
  | k + 1, hk => by
    have hk' : k < bs.length := hk
    have ih := card_sdiff_take_add hbs k hk'.le
    have hmem := (hbs k hk').1
    have hpos := card_pos.2 ⟨_, hmem⟩
    rw [sdiff_take_succ _ hk', card_erase_of_mem hmem]
    omega

/-- The result of a sequence of slides does not depend on their order (p. 424, by Theorem
A1.2.4): for a standard tableau `T` of shape `λ/μ` and any valid sequence `bs` of `|μ|` inner
slides into the boxes of `μ` (any recording tableau `R`), performing all the slides gives
`jdt(T)`. -/
@[enumerative_combinatorics "lem_7A1_2_p424_order_indep"]
theorem slideSeq_length_eq_rectify {lam mu : YoungDiagram}
    (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs)
    (hlen : bs.length = mu.cells.card) :
    slideSeq (ofSkewSSYT T.1) bs bs.length = rectify (ofSkewSSYT T.1) := by
  obtain ⟨⟨hst, -, -, hlow⟩, -, hjdt⟩ := slideSeq_spec T hbs bs.length le_rfl
  have hempty : mu.cells \ (bs.take bs.length).toFinset = ∅ := by
    have := card_sdiff_take_add hbs bs.length le_rfl
    exact card_eq_zero.1 (by omega)
  rw [hempty, empty_union] at hlow
  exact (rectify_spec (isStandard_ofSkewSSYT T).1).2.2.2 _ hst.1 hlow hjdt

end

end EnumerativeCombinatorics
