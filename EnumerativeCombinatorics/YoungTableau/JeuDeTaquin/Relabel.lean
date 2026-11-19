/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Rectify
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideTableau
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideReverse
public import EnumerativeCombinatorics.YoungTableau.Knuth.TwoRowExchange
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideKnuth
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.RestrictEntries

/-!
# Relabelling a slide, and the iterates of `Δ`

Two facts used on p. 428 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
Appendix 1 to Chapter 7, Section A1.2 "Jeu de Taquin" (by S. Fomin), in the proof of
Theorem A1.2.10.

A sliding process only compares entries of boxes of the shape, so relabelling the entries by a
map `φ` that is strictly increasing on them commutes with a slide: the holes are the same, and the
moved entries are relabelled by `φ`. With this, `Δ^k(P)` is the rectification of the partial
tableau `P|_{[k, N)}` of the entries `≥ k` of `P`, with `k` subtracted from its entries.

## Main results

* `innerSlideAux_relabel`, `outerSlideAux_relabel`: the sliding processes
  commute with a relabelling of the entries.
* `jdtSlide_relabel_of_cells_eq`, `jdtSlide_relabel`: a slide commutes with a
  relabelling of the entries.
* `delta_iterate_eq`: `Δ^k(P) = jdt(P|_{[k, N)}) - k`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-- The invariant of a relabelled sliding process with hole `c`: the entries of `f` on `S` lie in
`E`, and `f'` is `φ ∘ f` on `T` away from the hole. -/
def RelabelInv (S T : Finset (ℕ × ℕ)) (E : Set ℕ) (φ : ℕ → ℕ) (c : ℕ × ℕ)
    (f f' : ℕ × ℕ → ℕ) : Prop :=
  (∀ x ∈ S, f x ∈ E) ∧ ∀ x ∈ T, x ≠ c → f' x = φ (f x)

/-- One move of a sliding process keeps the invariant: the entry of the box `n ∈ S` next to the
hole `c` moves into `c`, and the hole moves to `n`. -/
theorem RelabelInv.update {S T : Finset (ℕ × ℕ)} {E : Set ℕ} {φ : ℕ → ℕ} {c n : ℕ × ℕ}
    {f f' : ℕ × ℕ → ℕ} (h : RelabelInv S T E φ c f f') (hST : S ⊆ T) (hn : n ∈ S)
    (hnc : n ≠ c) :
    RelabelInv S T E φ n (Function.update f c (f n)) (Function.update f' c (f' n)) := by
  refine ⟨fun x hx => ?_, fun x hx hxn => ?_⟩
  · rcases eq_or_ne x c with rfl | hxc
    · simpa using h.1 n hn
    · simpa [hxc] using h.1 x hx
  · rcases eq_or_ne x c with rfl | hxc
    · simpa using h.2 n (hST hn) hnc
    · simpa [hxc] using h.2 x hx hxc

/-- Under the invariant, two boxes of `S` other than the hole compare the same way under `f`
and under `f'`. -/
theorem RelabelInv.lt_iff {S T : Finset (ℕ × ℕ)} {E : Set ℕ} {φ : ℕ → ℕ}
    (hφ : StrictMonoOn φ E) {c : ℕ × ℕ} {f f' : ℕ × ℕ → ℕ} (h : RelabelInv S T E φ c f f')
    (hST : S ⊆ T) {x y : ℕ × ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxc : x ≠ c) (hyc : y ≠ c) :
    f' x < f' y ↔ f x < f y := by
  rw [h.2 x (hST hx) hxc, h.2 y (hST hy) hyc]
  exact hφ.lt_iff_lt (h.1 x hx) (h.1 y hy)

/-- The inner sliding process commutes with relabelling the entries by a map strictly increasing
on them: the final holes agree and the invariant holds at the end. -/
theorem innerSlideAux_relabel {S T : Finset (ℕ × ℕ)} (hST : S ⊆ T) {E : Set ℕ} {φ : ℕ → ℕ}
    (hφ : StrictMonoOn φ E) :
    ∀ (k : ℕ) (c : ℕ × ℕ) (f f' : ℕ × ℕ → ℕ), RelabelInv S T E φ c f f' →
      (innerSlideAux S k c f').1 = (innerSlideAux S k c f).1 ∧
        RelabelInv S T E φ (innerSlideAux S k c f).1 (innerSlideAux S k c f).2
          (innerSlideAux S k c f').2
  | 0, c, f, f', h => ⟨rfl, h⟩
  | k + 1, c, f, f', h => by
    have hr : (c.1, c.2 + 1) ≠ c := fun e => by simpa using congrArg Prod.snd e
    have hd : (c.1 + 1, c.2) ≠ c := fun e => by simpa using congrArg Prod.fst e
    simp only [innerSlideAux]
    by_cases h1 : (c.1, c.2 + 1) ∈ S
    · by_cases h2 : (c.1 + 1, c.2) ∈ S
      · have hlt := h.lt_iff hφ hST h2 h1 hd hr
        rw [if_pos h1, if_pos h1]
        by_cases h3 : f (c.1 + 1, c.2) < f (c.1, c.2 + 1)
        · rw [if_pos ⟨h2, hlt.2 h3⟩, if_pos ⟨h2, h3⟩]
          exact innerSlideAux_relabel hST hφ k _ _ _ (h.update hST h2 hd)
        · rw [if_neg (fun h' => h3 (hlt.1 h'.2)), if_neg (fun h' => h3 h'.2)]
          exact innerSlideAux_relabel hST hφ k _ _ _ (h.update hST h1 hr)
      · rw [if_pos h1, if_pos h1, if_neg (fun h' => h2 h'.1), if_neg (fun h' => h2 h'.1)]
        exact innerSlideAux_relabel hST hφ k _ _ _ (h.update hST h1 hr)
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : (c.1 + 1, c.2) ∈ S
      · rw [if_pos h2, if_pos h2]
        exact innerSlideAux_relabel hST hφ k _ _ _ (h.update hST h2 hd)
      · rw [if_neg h2, if_neg h2]
        exact ⟨rfl, h⟩

/-- The outer sliding process commutes with relabelling the entries by a map strictly increasing
on them: the final holes agree and the invariant holds at the end. -/
theorem outerSlideAux_relabel {S T : Finset (ℕ × ℕ)} (hST : S ⊆ T) {E : Set ℕ} {φ : ℕ → ℕ}
    (hφ : StrictMonoOn φ E) :
    ∀ (k : ℕ) (c : ℕ × ℕ) (f f' : ℕ × ℕ → ℕ), RelabelInv S T E φ c f f' →
      (outerSlideAux S k c f').1 = (outerSlideAux S k c f).1 ∧
        RelabelInv S T E φ (outerSlideAux S k c f).1 (outerSlideAux S k c f).2
          (outerSlideAux S k c f').2
  | 0, c, f, f', h => ⟨rfl, h⟩
  | k + 1, c, f, f', h => by
    simp only [outerSlideAux]
    by_cases h1 : 0 < c.2 ∧ (c.1, c.2 - 1) ∈ S
    · have hl : (c.1, c.2 - 1) ≠ c := by
        simp only [Ne, Prod.ext_iff]
        omega
      by_cases h2 : 0 < c.1 ∧ (c.1 - 1, c.2) ∈ S
      · have hu : (c.1 - 1, c.2) ≠ c := by
          simp only [Ne, Prod.ext_iff]
          omega
        have hlt := h.lt_iff hφ hST h1.2 h2.2 hl hu
        rw [if_pos h1, if_pos h1]
        by_cases h3 : f (c.1, c.2 - 1) < f (c.1 - 1, c.2)
        · rw [if_pos ⟨h2, hlt.2 h3⟩, if_pos ⟨h2, h3⟩]
          exact outerSlideAux_relabel hST hφ k _ _ _ (h.update hST h2.2 hu)
        · rw [if_neg (fun h' => h3 (hlt.1 h'.2)), if_neg (fun h' => h3 h'.2)]
          exact outerSlideAux_relabel hST hφ k _ _ _ (h.update hST h1.2 hl)
      · rw [if_pos h1, if_pos h1, if_neg (fun h' => h2 h'.1), if_neg (fun h' => h2 h'.1)]
        exact outerSlideAux_relabel hST hφ k _ _ _ (h.update hST h1.2 hl)
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : 0 < c.1 ∧ (c.1 - 1, c.2) ∈ S
      · have hu : (c.1 - 1, c.2) ≠ c := by
          simp only [Ne, Prod.ext_iff]
          omega
        rw [if_pos h2, if_pos h2]
        exact outerSlideAux_relabel hST hφ k _ _ _ (h.update hST h2.2 hu)
      · rw [if_neg h2, if_neg h2]
        exact ⟨rfl, h⟩

/-- A slide into any box commutes with relabelling the entries by a map strictly increasing on
them: if `F` and `F'` have the same cells and `F' = φ ∘ F` on them, then `jdt_b(F')` has the cells
of `jdt_b(F)` and `jdt_b(F') = φ ∘ jdt_b(F)` on them. -/
theorem jdtSlide_relabel_of_cells_eq {F F' : SkewFilling} (hcells : F'.cells = F.cells)
    {φ : ℕ → ℕ} (hφ : StrictMonoOn φ (F.entry '' F.cells))
    (hF' : ∀ x ∈ F.cells, F'.entry x = φ (F.entry x)) (b : ℕ × ℕ) :
    (jdtSlide F' b).cells = (jdtSlide F b).cells ∧
      ∀ x ∈ (jdtSlide F b).cells, (jdtSlide F' b).entry x = φ ((jdtSlide F b).entry x) := by
  have h0 : RelabelInv F.cells (insert b F.cells) (F.entry '' F.cells) φ b F.entry F'.entry :=
    ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx hxb => hF' x ((mem_insert.1 hx).resolve_left hxb)⟩
  have hST := subset_insert b F.cells
  have key : (slideRun F' b).1 = (slideRun F b).1 ∧
      RelabelInv F.cells (insert b F.cells) (F.entry '' F.cells) φ (slideRun F b).1
        (slideRun F b).2 (slideRun F' b).2 := by
    unfold slideRun
    rw [hcells]
    split_ifs
    · exact innerSlideAux_relabel hST hφ _ _ _ _ h0
    · exact outerSlideAux_relabel hST hφ _ _ _ _ h0
  have hcells' : (jdtSlide F' b).cells = (jdtSlide F b).cells := by
    simp only [jdtSlide, SkewFilling.mk', slideHole, hcells, key.1]
  refine ⟨hcells', fun x hx => ?_⟩
  have hx' := hx
  simp only [jdtSlide, SkewFilling.mk'] at hx'
  have hxh := (mem_erase.1 hx').1
  have hxS := (mem_erase.1 hx').2
  rw [← hcells'] at hx
  simp only [jdtSlide, SkewFilling.mk'] at hx ⊢
  rw [if_pos hx, if_pos hx']
  exact key.2.2 x hxS hxh

set_option linter.unusedVariables false in
/-- A slide into a box with no cell to its left or above it commutes with relabelling the entries
(p. 428, why "subtracting `a` from the remaining entries" changes nothing): let `F` and `F'` have
the same cells, `F` with distinct entries, and let `φ` be strictly increasing on the entries of
`F` with `F'(x) = φ(F(x))` on the cells. Let `b` be a box not among the cells such that no cell
lies immediately to the left of `b` or immediately above it. Then `jdt_b(F')` has the cells of
`jdt_b(F)`, and at each of them the entry of `jdt_b(F')` is `φ` of the entry of `jdt_b(F)`. -/
@[enumerative_combinatorics "lem_7A1_2_p428_jdt_relabel"]
theorem jdtSlide_relabel {F F' : SkewFilling} (hcells : F'.cells = F.cells)
    (hinj : Set.InjOn F.entry F.cells) {φ : ℕ → ℕ} (hφ : StrictMonoOn φ (F.entry '' F.cells))
    (hF' : ∀ x ∈ F.cells, F'.entry x = φ (F.entry x)) {b : ℕ × ℕ} (hb : b ∉ F.cells)
    (hleft : ¬ (0 < b.2 ∧ (b.1, b.2 - 1) ∈ F.cells))
    (habove : ¬ (0 < b.1 ∧ (b.1 - 1, b.2) ∈ F.cells)) :
    (jdtSlide F' b).cells = (jdtSlide F b).cells ∧
      ∀ x ∈ (jdtSlide F b).cells, (jdtSlide F' b).entry x = φ ((jdtSlide F b).entry x) :=
  jdtSlide_relabel_of_cells_eq hcells hφ hF' b

/-! ### The iterates of `Δ` -/

/-- Along a chain of slides of a tableau every filling is a tableau with the same set of entries
(`SkewFilling.IsTableau.jdtSlide` and induction). -/
theorem isTableau_image_of_jdtEquiv {F G : SkewFilling} (hF : F.IsTableau) (h : JdtEquiv F G) :
    G.IsTableau ∧ G.cells.image G.entry = F.cells.image F.entry := by
  induction h with
  | refl => exact ⟨hF, rfl⟩
  | tail _ hst ih =>
    obtain ⟨b, hb, rfl⟩ := hst
    obtain ⟨ht, him⟩ := ih.1.jdtSlide hb
    exact ⟨ht, him.trans ih.2⟩

/-- The entries of a partial tableau `F|_{[a, b)}` are the entries `a ≤ e < b` of `F`. -/
theorem mem_image_restrictEntries {F : SkewFilling} {a b e : ℕ} :
    e ∈ (F.restrictEntries a b).cells.image (F.restrictEntries a b).entry ↔
      e ∈ F.cells.image F.entry ∧ a ≤ e ∧ e < b := by
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [restrictEntries_entry_of_mem hx]
    obtain ⟨hx, h⟩ := mem_restrictEntries_cells.1 hx
    exact ⟨⟨x, hx, rfl⟩, h⟩
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    have hx' : x ∈ (F.restrictEntries a b).cells := mem_restrictEntries_cells.2 ⟨hx, h⟩
    exact ⟨x, hx', restrictEntries_entry_of_mem hx'⟩

/-- Restricting the entries twice, to `[a, b)` and then to `[a', b')` with `a ≤ a'` and
`b' ≤ b`, is restricting them to `[a', b')`. -/
theorem restrictEntries_restrictEntries (F : SkewFilling) {a b a' b' : ℕ} (ha : a ≤ a')
    (hb : b' ≤ b) : (F.restrictEntries a b).restrictEntries a' b' = F.restrictEntries a' b' := by
  have hc : ((F.restrictEntries a b).restrictEntries a' b').cells =
      (F.restrictEntries a' b').cells := by
    ext x
    rw [mem_restrictEntries_cells (F := F.restrictEntries a b),
      mem_restrictEntries_cells (F := F) (a := a') (b := b')]
    constructor
    · rintro ⟨hx, h⟩
      rw [restrictEntries_entry_of_mem hx] at h
      exact ⟨(mem_restrictEntries_cells.1 hx).1, h⟩
    · rintro ⟨hx, h⟩
      have hx' : x ∈ (F.restrictEntries a b).cells :=
        mem_restrictEntries_cells.2 ⟨hx, by omega, by omega⟩
      exact ⟨hx', by rwa [restrictEntries_entry_of_mem hx']⟩
  ext x
  · rw [hc]
  · by_cases hx : x ∈ (F.restrictEntries a' b').cells
    · have hx' := hc ▸ hx
      rw [restrictEntries_entry_of_mem hx', restrictEntries_entry_of_mem hx,
        restrictEntries_entry_of_mem (mem_restrictEntries_cells.1 hx').1]
    · rw [SkewFilling.entry_eq_zero _ _ hx, SkewFilling.entry_eq_zero _ _ (hc ▸ hx)]

/-- A filling all of whose entries are `< N` is its own partial tableau `F|_{[0, N)}`. -/
theorem restrictEntries_zero_of_lt {F : SkewFilling} {N : ℕ} (h : ∀ x ∈ F.cells, F.entry x < N) :
    F.restrictEntries 0 N = F := by
  have hc : (F.restrictEntries 0 N).cells = F.cells := by
    ext x
    simp only [mem_restrictEntries_cells, zero_le, true_and, and_iff_left_iff_imp]
    exact h x
  ext x
  · rw [hc]
  · by_cases hx : x ∈ F.cells
    · exact restrictEntries_entry_of_mem (hc ▸ hx)
    · rw [SkewFilling.entry_eq_zero _ _ hx, SkewFilling.entry_eq_zero _ _ (hc ▸ hx)]

/-- In a tableau of straight shape the corner `(0, 0)` holds the smallest entry. -/
theorem entry_zero_le {R : SkewFilling} (hR : R.IsTableau) (hRs : R.IsStraight) {x : ℕ × ℕ}
    (hx : x ∈ R.cells) : R.entry (0, 0) ≤ R.entry x := by
  have h0 : ((0 : ℕ), x.2) ∈ R.cells :=
    hRs (show ((0 : ℕ), x.2) ≤ x from ⟨Nat.zero_le _, le_rfl⟩) hx
  have h00 : ((0 : ℕ), (0 : ℕ)) ∈ R.cells :=
    hRs (show ((0 : ℕ), (0 : ℕ)) ≤ x from ⟨Nat.zero_le _, Nat.zero_le _⟩) hx
  have h1 : R.entry (0, 0) ≤ R.entry (0, x.2) := by
    rcases Nat.eq_zero_or_pos x.2 with h | h
    · rw [h]
    · exact (hR.row_lt 0 0 x.2 h00 h0 h).le
  have h2 : R.entry (0, x.2) ≤ R.entry x := by
    rcases Nat.eq_zero_or_pos x.1 with h | h
    · rw [show x = (0, x.2) from Prod.ext h rfl]
    · exact (hR.col_lt 0 x.1 x.2 h0 hx h).le
  exact h1.trans h2

/-- If the entries of a tableau `R` of straight shape are those of `[k, N)` with `k < N`, then
`(0, 0)` is a box of `R` holding `k`. -/
theorem mem_cells_zero_and_entry_zero_eq {R : SkewFilling} (hRt : R.IsTableau)
    (hRs : R.IsStraight) {k N : ℕ} (hRim : ∀ e, e ∈ R.cells.image R.entry ↔ k ≤ e ∧ e < N)
    (hk : k < N) : ((0 : ℕ), (0 : ℕ)) ∈ R.cells ∧ R.entry (0, 0) = k := by
  obtain ⟨y, hy, hyk⟩ := mem_image.1 ((hRim k).2 ⟨le_rfl, hk⟩)
  have h00 : ((0 : ℕ), (0 : ℕ)) ∈ R.cells :=
    hRs (show ((0 : ℕ), (0 : ℕ)) ≤ y from ⟨Nat.zero_le _, Nat.zero_le _⟩) hy
  have := ((hRim _).1 (mem_image_of_mem _ h00)).1
  have := entry_zero_le hRt hRs hy
  exact ⟨h00, by omega⟩

/-- If the entries of a tableau `R` are those of `[k, N)` and its box `(0, 0)` holds `k`, then the
boxes of `R|_{[k + 1, N)}` are those of `R` other than `(0, 0)`. -/
theorem restrictEntries_succ_cells {R : SkewFilling} (hRt : R.IsTableau) {k N : ℕ}
    (hRim : ∀ e, e ∈ R.cells.image R.entry ↔ k ≤ e ∧ e < N)
    (h00 : ((0 : ℕ), (0 : ℕ)) ∈ R.cells) (hR00 : R.entry (0, 0) = k) :
    (R.restrictEntries (k + 1) N).cells = R.cells.erase (0, 0) := by
  ext x
  rw [mem_restrictEntries_cells, mem_erase]
  constructor
  · rintro ⟨hx, h, -⟩
    refine ⟨?_, hx⟩
    rintro rfl
    omega
  · rintro ⟨hx0, hx⟩
    have h1 := (hRim _).1 (mem_image_of_mem _ hx)
    have h2 : R.entry x ≠ k := fun h => hx0 (hRt.injOn hx h00 (h.trans hR00.symm))
    exact ⟨hx, by omega, h1.2⟩

/-- In a tableau of straight shape, `(0, 0)` is an inner box of the other boxes, if there are
any. -/
theorem isInnerBox_erase_zero {R : SkewFilling} (hRt : R.IsTableau) (hRs : R.IsStraight)
    (h00 : ((0 : ℕ), (0 : ℕ)) ∈ R.cells) {z : ℕ × ℕ} (hz : z ∈ R.cells.erase (0, 0)) :
    IsInnerBox (R.cells.erase (0, 0)) (0, 0) := by
  obtain ⟨hz0, hzR⟩ := mem_erase.1 hz
  refine ⟨notMem_erase _ _, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos z.1 with h1 | h1
    · have h2 : 0 < z.2 := Nat.pos_of_ne_zero fun h2 => hz0 (Prod.ext h1 h2)
      right
      rw [mem_erase]
      exact ⟨by simp, hRs (show ((0 : ℕ), (0 : ℕ) + 1) ≤ z from ⟨by omega, by omega⟩) hzR⟩
    · left
      rw [mem_erase]
      exact ⟨by simp, hRs (show ((0 : ℕ) + 1, (0 : ℕ)) ≤ z from ⟨by omega, by omega⟩) hzR⟩
  · rw [insert_erase h00]
    exact hRt.isSkewShape

/-- A slide into `(0, 0)` of a filling with no boxes does nothing. -/
theorem jdtSlide_zero_of_cells_eq_empty {Y : SkewFilling} (hY : Y.cells = ∅) :
    jdtSlide Y (0, 0) = Y := by
  have hrun : slideRun Y (0, 0) = ((0, 0), Y.entry) := by
    simp [slideRun, hY, outerSlideAux]
  ext x
  · simp [jdtSlide, SkewFilling.mk', slideHole, hrun, hY]
  · simp only [jdtSlide, SkewFilling.mk', slideHole, hrun, hY, insert_empty,
      erase_singleton, notMem_empty, if_false]
    rw [SkewFilling.entry_eq_zero _ _ (by simp [hY])]

/-- A slide of a tableau into an inner box `(0, 0)` gives a tableau of straight shape. -/
theorem isStraight_jdtSlide_zero {Y : SkewFilling} (hYt : Y.IsTableau)
    (hinner : IsInnerBox Y.cells (0, 0)) : (jdtSlide Y (0, 0)).IsStraight := by
  have hGt := (hYt.jdtSlide (Or.inl hinner)).1
  obtain ⟨-, m, hm1, -, h, -, hrun, hpath, hmem, -⟩ := innerSlideAux_path hYt hinner
  have hhole : slideHole Y (0, 0) ∈ Y.cells := by
    rw [slideHole, hrun, hpath m le_rfl]
    exact hmem m hm1 le_rfl
  have hG00 : ((0 : ℕ), (0 : ℕ)) ∈ (jdtSlide Y (0, 0)).cells := by
    simp only [jdtSlide, SkewFilling.mk']
    exact mem_erase.2 ⟨fun h' => hinner.1 (h' ▸ hhole), mem_insert_self _ _⟩
  have hconn := (isSkewShape_iff_ordConnected _).1 hGt.isSkewShape
  intro a c hca ha
  exact hconn.out hG00 ha ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, hca⟩

/-- Sliding into `(0, 0)` a tableau whose boxes are those of a tableau `R` of straight shape other
than `(0, 0)` gives a tableau of straight shape, related to it by jeu de taquin. -/
theorem jdtSlide_zero_of_cells_eq_erase {R Y : SkewFilling} (hRt : R.IsTableau)
    (hRs : R.IsStraight) (h00 : ((0 : ℕ), (0 : ℕ)) ∈ R.cells) (hYt : Y.IsTableau)
    (hYc : Y.cells = R.cells.erase (0, 0)) :
    (jdtSlide Y (0, 0)).IsTableau ∧ (jdtSlide Y (0, 0)).IsStraight ∧
      JdtEquiv Y (jdtSlide Y (0, 0)) := by
  by_cases hY : Y.cells = ∅
  · rw [jdtSlide_zero_of_cells_eq_empty hY]
    refine ⟨hYt, ?_, Relation.ReflTransGen.refl⟩
    intro a b _ ha
    simp [hY] at ha
  · obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hY
    have hinner : IsInnerBox Y.cells (0, 0) := by
      rw [hYc]
      exact isInnerBox_erase_zero hRt hRs h00 (hYc ▸ hz)
    exact ⟨(hYt.jdtSlide (Or.inl hinner)).1, isStraight_jdtSlide_zero hYt hinner,
      Relation.ReflTransGen.single ⟨(0, 0), Or.inl hinner, rfl⟩⟩

/-- A standard tableau of straight shape is the rectification of its partial tableau
`P|_{[0, N)}`, `N` its number of boxes. -/
theorem rectify_restrictEntries_zero {P : SkewFilling} (hP : P.IsStandard) (hPs : P.IsStraight) :
    rectify (P.restrictEntries 0 P.cells.card) = P := by
  rw [restrictEntries_zero_of_lt fun x hx => by
    simpa [hP.2] using mem_image_of_mem P.entry hx]
  exact ((rectify_spec hP.1).2.2.2 P hP.1 hPs Relation.ReflTransGen.refl).symm

/-- The iterates of `Δ` are rectifications (p. 428, the identity behind
`sh(jdt(P_{>n-j})) = sh(evac(P)_{≤ j})`): if `P` is a standard tableau of straight shape with `N`
cells and `k ≤ N`, then `Δ^k(P)` has the cells of `jdt(P|_{[k, N)})`, and at each of them its entry
is the entry of `jdt(P|_{[k, N)})` minus `k`. (`P|_{[k, N)}` keeps the entries `k, …, N - 1`: the
book's `P_{>k}` before the subtraction of `k`.) -/
@[enumerative_combinatorics "lem_7A1_2_p428_delta_iterate"]
theorem delta_iterate_eq {P : SkewFilling} (hP : P.IsStandard) (hPs : P.IsStraight) {k : ℕ}
    (hk : k ≤ P.cells.card) :
    (delta^[k] P).cells = (rectify (P.restrictEntries k P.cells.card)).cells ∧
      ∀ x ∈ (delta^[k] P).cells,
        (delta^[k] P).entry x = (rectify (P.restrictEntries k P.cells.card)).entry x - k := by
  set N := P.cells.card
  have hPim : ∀ e, e ∈ P.cells.image P.entry ↔ e < N := fun e => by
    rw [hP.2, mem_range]
  induction k with
  | zero => simp [N, rectify_restrictEntries_zero hP hPs]
  | succ k ih =>
    obtain ⟨ihc, ihe⟩ := ih (by omega)
    have hPk := SkewFilling.IsTableau.restrictEntries hP.1 k N
    obtain ⟨hRt, hRs, hRj, -⟩ := rectify_spec hPk
    set D := delta^[k] P
    set R := rectify (P.restrictEntries k N)
    have hRim : ∀ e, e ∈ R.cells.image R.entry ↔ k ≤ e ∧ e < N := fun e => by
      rw [(isTableau_image_of_jdtEquiv hPk hRj).2, mem_image_restrictEntries, hPim]
      omega
    obtain ⟨h00, hR00⟩ := mem_cells_zero_and_entry_zero_eq hRt hRs hRim (by omega)
    set Y := R.restrictEntries (k + 1) N
    have hYt : Y.IsTableau := SkewFilling.IsTableau.restrictEntries hRt (k + 1) N
    have hYc : Y.cells = R.cells.erase (0, 0) := restrictEntries_succ_cells hRt hRim h00 hR00
    have hYe : ∀ x ∈ Y.cells, Y.entry x = R.entry x := fun x hx =>
      restrictEntries_entry_of_mem hx
    set X := SkewFilling.mk' (D.cells.erase (0, 0)) fun c => D.entry c - 1
    have hDX : delta^[k + 1] P = jdtSlide X (0, 0) := by
      rw [Function.iterate_succ_apply']
      rfl
    have hXc : X.cells = Y.cells := by
      rw [hYc]
      exact congrArg (fun s => s.erase (0, 0)) ihc
    have hb : ((0 : ℕ), (0 : ℕ)) ∉ Y.cells := by simp [hYc]
    obtain ⟨hcG, heG⟩ := jdtSlide_relabel (F := Y) (F' := X) (φ := fun e => e - (k + 1)) hXc
      hYt.injOn
      (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        have := (mem_restrictEntries_cells.1 ha).2.1
        rw [hYe a ha, hYe b hb] at hab ⊢
        simp only
        omega)
      (by
        intro x hx
        have hxD : x ∈ D.cells.erase (0, 0) := by rwa [← hXc] at hx
        simp only [X, SkewFilling.mk', if_pos hxD, ihe x (mem_erase.1 hxD).2, hYe x hx]
        omega)
      hb (by simp) (by simp)
    have hYj : JdtEquiv (P.restrictEntries (k + 1) N) Y := by
      have := JdtEquiv.restrictEntries hPk hRj (k + 1) N
      rwa [restrictEntries_restrictEntries P (Nat.le_succ k) le_rfl] at this
    obtain ⟨hGt, hGs, hYG⟩ := jdtSlide_zero_of_cells_eq_erase hRt hRs h00 hYt hYc
    have hGR : jdtSlide Y (0, 0) = rectify (P.restrictEntries (k + 1) N) :=
      (rectify_spec (SkewFilling.IsTableau.restrictEntries hP.1 (k + 1) N)).2.2.2 _ hGt hGs
        (Relation.ReflTransGen.trans hYj hYG)
    rw [hDX, hcG, ← hGR]
    exact ⟨rfl, heG⟩

end

end EnumerativeCombinatorics

