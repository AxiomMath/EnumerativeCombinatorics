/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath

/-!
# The intermediate fillings of a slide increase; a slide of a tableau is a tableau

Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), "Jeu de Taquin" (by S. Fomin), p. 420. Let `F` be a tableau with cells `S` and
`b` a box marked `•` (resp. `∘`) for `S`, so that `Q = {b} ∪ S` is a skew shape. Along the run of
the slide of `F` into `b`, with hole `h_t` and entries `f_t`, the following invariant holds: `h_t`
is a cell of `Q`, `f_t` increases strictly along `<` on `Q \ {h_t}`, is injective there, and takes
there exactly the values of `F` on `S`. Hence a slide of a tableau is a tableau with the same
entries, and a slide of a standard tableau is standard.

## Main results

* `innerSlideAux_entry_lt`, `outerSlideAux_entry_lt`: the intermediate fillings
  of an inner (resp. outer) slide increase.
* `SkewFilling.IsTableau.jdtSlide`: a slide of a tableau is a tableau with the same set
  of entries.
* `SkewFilling.IsStandard.jdtSlide`: a slide of a standard tableau is standard.

## Implementation notes

The invariant `SlideInv` is proved along the recursion of `innerSlideAux` and
`outerSlideAux` directly, for any number of steps allowed; the description of the path of the hole
is only needed for the shape of the slid tableau, where the hole at the end has no forward
neighbour in `Q`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-- A skew shape is order-connected (the easy direction of p. 419's convexity). -/
theorem ordConnected_of_isSkewShape {S : Finset (ℕ × ℕ)} (hS : IsSkewShape S) :
    (S : Set (ℕ × ℕ)).OrdConnected := by
  obtain ⟨lam, mu, -, rfl⟩ := hS
  refine ⟨fun x hx z hz y hy => ?_⟩
  simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at hx hz ⊢
  exact ⟨lam.isLowerSet hy.2 hz.1, fun h => hx.2 (mu.isLowerSet hy.1 h)⟩

/-- A cell `y > c` lies weakly below and to the right of the right or the lower neighbour
of `c`. -/
theorem exists_inner_nbr {c y : ℕ × ℕ} (h : c < y) :
    ∃ n, (n = (c.1, c.2 + 1) ∨ n = (c.1 + 1, c.2)) ∧ c < n ∧ n ≤ y := by
  rcases Prod.lt_iff.1 h with h | h
  · refine ⟨(c.1 + 1, c.2), Or.inr rfl, Prod.lt_iff.2 (Or.inl ⟨by simp, le_rfl⟩), ?_⟩
    exact Prod.mk_le_mk.2 ⟨h.1, h.2⟩
  · refine ⟨(c.1, c.2 + 1), Or.inl rfl, Prod.lt_iff.2 (Or.inr ⟨le_rfl, by simp⟩), ?_⟩
    exact Prod.mk_le_mk.2 ⟨h.1, h.2⟩

/-- A cell `x < c` lies weakly above and to the left of the left or the upper neighbour of `c`
(which is then defined). -/
theorem exists_outer_nbr {c x : ℕ × ℕ} (h : x < c) :
    ∃ n, ((0 < c.2 ∧ n = (c.1, c.2 - 1)) ∨ (0 < c.1 ∧ n = (c.1 - 1, c.2))) ∧ x ≤ n ∧ n < c := by
  rcases Prod.lt_iff.1 h with h | h
  · refine ⟨(c.1 - 1, c.2), Or.inr ⟨by omega, rfl⟩, Prod.mk_le_mk.2 ⟨by omega, h.2⟩, ?_⟩
    exact Prod.lt_iff.2 (Or.inl ⟨by simp; omega, le_rfl⟩)
  · refine ⟨(c.1, c.2 - 1), Or.inl ⟨by omega, rfl⟩, Prod.mk_le_mk.2 ⟨h.1, by omega⟩, ?_⟩
    exact Prod.lt_iff.2 (Or.inr ⟨le_rfl, by simp; omega⟩)

/-- The invariant of the run of a slide: the hole `c` is a cell of `Q`, and on `Q \ {c}` the
entries `f` increase strictly along `<`, are distinct, and form the set `img`. -/
structure SlideInv (Q : Finset (ℕ × ℕ)) (img : Finset ℕ) (c : ℕ × ℕ) (f : ℕ × ℕ → ℕ) :
    Prop where
  /-- The hole `c` is a cell of `Q`. -/
  mem : c ∈ Q
  /-- The entries on `Q \ {c}` increase strictly along `<`. -/
  lt : ∀ x ∈ Q.erase c, ∀ y ∈ Q.erase c, x < y → f x < f y
  /-- The entries on `Q \ {c}` are distinct. -/
  injOn : Set.InjOn f (Q.erase c)
  /-- The entries on `Q \ {c}` form the set `img`. -/
  image_eq : (Q.erase c).image f = img

/-- One move of the hole from `c` to another cell `c'` of `Q`, the entry of `c'` moving into `c`,
keeps the invariant, provided the moved entry is larger than the entries below `c` and smaller
than the entries above `c`. -/
theorem SlideInv.step {Q : Finset (ℕ × ℕ)} {img : Finset ℕ} {c c' : ℕ × ℕ} {f : ℕ × ℕ → ℕ}
    (h : SlideInv Q img c f) (hc' : c' ∈ Q) (hne : c' ≠ c)
    (hA : ∀ x ∈ Q.erase c, x ≠ c' → x < c → f x < f c')
    (hB : ∀ y ∈ Q.erase c, y ≠ c' → c < y → f c' < f y) :
    SlideInv Q img c' (Function.update f c (f c')) := by
  have himg : (Q.erase c').image (Function.update f c (f c')) = img := by
    have hcA : c ∈ Q.erase c' := mem_erase.2 ⟨hne.symm, h.mem⟩
    have hc'A : c' ∈ Q.erase c := mem_erase.2 ⟨hne, hc'⟩
    rw [← h.image_eq, ← insert_erase hcA, ← insert_erase hc'A, image_insert, image_insert,
      Function.update_self, erase_right_comm]
    congr 1
    refine image_congr fun x hx => Function.update_of_ne ?_ _ _
    simp only [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hx
    exact hx.1.2
  refine ⟨hc', fun x hx y hy hxy => ?_, ?_, himg⟩
  · rw [mem_erase] at hx hy
    by_cases hxc : x = c
    · subst hxc
      have hyc : y ≠ x := hxy.ne'
      rw [Function.update_self, Function.update_of_ne hyc]
      exact hB y (mem_erase.2 ⟨hyc, hy.2⟩) hy.1 hxy
    · rw [Function.update_of_ne hxc]
      by_cases hyc : y = c
      · subst hyc
        rw [Function.update_self]
        exact hA x (mem_erase.2 ⟨hxc, hx.2⟩) hx.1 hxy
      · rw [Function.update_of_ne hyc]
        exact h.lt x (mem_erase.2 ⟨hxc, hx.2⟩) y (mem_erase.2 ⟨hyc, hy.2⟩) hxy
  · refine card_image_iff.1 ?_
    rw [himg, ← h.image_eq, card_image_of_injOn h.injOn, card_erase_of_mem h.mem,
      card_erase_of_mem hc']

section Inner

variable {S : Finset (ℕ × ℕ)} {b : ℕ × ℕ}

/-- One move of an inner slide keeps the invariant: the hole moves from `c ≥ b` to its right or
lower neighbour `c' ∈ S`, whose entry is smaller than the entry of the other one if that lies
in `S`. -/
theorem slideInv_inner_move (hQ : ((insert b S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected)
    {img : Finset ℕ} {c c' : ℕ × ℕ} {f : ℕ × ℕ → ℕ} (h : SlideInv (insert b S) img c f)
    (hbc : b ≤ c) (hc'S : c' ∈ S) (hc' : c' = (c.1, c.2 + 1) ∨ c' = (c.1 + 1, c.2))
    (hch : ∀ n ∈ S, (n = (c.1, c.2 + 1) ∨ n = (c.1 + 1, c.2)) → n ≠ c' → f c' < f n) :
    SlideInv (insert b S) img c' (Function.update f c (f c')) ∧ b ≤ c' := by
  have hcc' : c < c' := by
    rcases hc' with rfl | rfl
    · exact Prod.lt_iff.2 (Or.inr ⟨le_rfl, by simp⟩)
    · exact Prod.lt_iff.2 (Or.inl ⟨by simp, le_rfl⟩)
  have hc'Q : c' ∈ insert b S := mem_insert_of_mem hc'S
  have hc'E : c' ∈ (insert b S).erase c := mem_erase.2 ⟨hcc'.ne', hc'Q⟩
  refine ⟨h.step hc'Q hcc'.ne' (fun x hx _ hxc => h.lt x hx c' hc'E (hxc.trans hcc'))
    (fun y hy hyc' hcy => ?_), hbc.trans hcc'.le⟩
  obtain ⟨n, hn, hcn, hny⟩ := exists_inner_nbr hcy
  have hyQ : y ∈ insert b S := mem_of_mem_erase hy
  have hnQ : n ∈ insert b S := hQ.out (mem_coe.2 h.mem) (mem_coe.2 hyQ) ⟨hcn.le, hny⟩
  have hnS : n ∈ S := by
    rcases mem_insert.1 hnQ with rfl | hnS
    · exact absurd (hbc.trans_lt hcn) (lt_irrefl _)
    · exact hnS
  have hnE : n ∈ (insert b S).erase c := mem_erase.2 ⟨hcn.ne', hnQ⟩
  by_cases hnc' : n = c'
  · subst hnc'
    exact h.lt n hnE y hy (lt_of_le_of_ne hny fun e => hyc' e.symm)
  · refine (hch n hnS hn hnc').trans_le ?_
    rcases eq_or_ne n y with rfl | hny'
    · exact le_rfl
    · exact (h.lt n hnE y hy (lt_of_le_of_ne hny hny')).le

/-- The invariant along an inner slide, for any number of moves allowed. -/
theorem slideInv_innerSlideAux (hQ : ((insert b S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected)
    {img : Finset ℕ} :
    ∀ (k : ℕ) (c : ℕ × ℕ) (f : ℕ × ℕ → ℕ), SlideInv (insert b S) img c f → b ≤ c →
      SlideInv (insert b S) img (innerSlideAux S k c f).1 (innerSlideAux S k c f).2 ∧
        b ≤ (innerSlideAux S k c f).1
  | 0, _, _, h, hbc => ⟨h, hbc⟩
  | k + 1, c, f, h, hbc => by
    rw [innerSlideAux]
    split_ifs with h1 h2 h3
    · obtain ⟨h', hb'⟩ := slideInv_inner_move hQ h hbc h2.1 (Or.inr rfl) fun n _ hn hne => by
        rcases hn with rfl | rfl
        · exact h2.2
        · exact absurd rfl hne
      exact slideInv_innerSlideAux hQ k _ _ h' hb'
    · obtain ⟨h', hb'⟩ := slideInv_inner_move hQ h hbc h1 (Or.inl rfl) fun n hnS hn hne => by
        rcases hn with rfl | rfl
        · exact absurd rfl hne
        · have hle : f (c.1, c.2 + 1) ≤ f (c.1 + 1, c.2) := not_lt.1 fun hlt => h2 ⟨hnS, hlt⟩
          refine lt_of_le_of_ne hle fun e => hne ?_
          have hmem : ∀ z ∈ S, z ≠ c → z ∈ ((insert b S).erase c : Set (ℕ × ℕ)) :=
            fun z hz hzc => mem_erase.2 ⟨hzc, mem_insert_of_mem hz⟩
          refine (h.injOn (hmem _ h1 ?_) (hmem _ hnS ?_) e).symm
          · intro e'; have := congrArg Prod.snd e'; simp at this
          · intro e'; have := congrArg Prod.fst e'; simp at this
      exact slideInv_innerSlideAux hQ k _ _ h' hb'
    · obtain ⟨h', hb'⟩ := slideInv_inner_move hQ h hbc h3 (Or.inr rfl) fun n hnS hn hne => by
        rcases hn with rfl | rfl
        · exact absurd hnS h1
        · exact absurd rfl hne
      exact slideInv_innerSlideAux hQ k _ _ h' hb'
    · exact ⟨h, hbc⟩

end Inner

section Outer

variable {S : Finset (ℕ × ℕ)} {b : ℕ × ℕ}

/-- One move of an outer slide keeps the invariant: the hole moves from `c ≤ b` to its left or
upper neighbour `c' ∈ S`, whose entry is larger than the entry of the other one if that lies
in `S`. -/
theorem slideInv_outer_move (hQ : ((insert b S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected)
    {img : Finset ℕ} {c c' : ℕ × ℕ} {f : ℕ × ℕ → ℕ} (h : SlideInv (insert b S) img c f)
    (hcb : c ≤ b) (hc'S : c' ∈ S)
    (hc' : (0 < c.2 ∧ c' = (c.1, c.2 - 1)) ∨ (0 < c.1 ∧ c' = (c.1 - 1, c.2)))
    (hch : ∀ n ∈ S, ((0 < c.2 ∧ n = (c.1, c.2 - 1)) ∨ (0 < c.1 ∧ n = (c.1 - 1, c.2))) →
      n ≠ c' → f n < f c') :
    SlideInv (insert b S) img c' (Function.update f c (f c')) ∧ c' ≤ b := by
  have hc'c : c' < c := by
    rcases hc' with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
    · exact Prod.lt_iff.2 (Or.inr ⟨le_rfl, by simp; omega⟩)
    · exact Prod.lt_iff.2 (Or.inl ⟨by simp; omega, le_rfl⟩)
  have hc'Q : c' ∈ insert b S := mem_insert_of_mem hc'S
  have hc'E : c' ∈ (insert b S).erase c := mem_erase.2 ⟨hc'c.ne, hc'Q⟩
  refine ⟨h.step hc'Q hc'c.ne (fun x hx hxc' hxc => ?_)
    (fun y hy _ hcy => h.lt c' hc'E y hy (hc'c.trans hcy)), hc'c.le.trans hcb⟩
  obtain ⟨n, hn, hxn, hnc⟩ := exists_outer_nbr hxc
  have hxQ : x ∈ insert b S := mem_of_mem_erase hx
  have hnQ : n ∈ insert b S := hQ.out (mem_coe.2 hxQ) (mem_coe.2 h.mem) ⟨hxn, hnc.le⟩
  have hnS : n ∈ S := by
    rcases mem_insert.1 hnQ with rfl | hnS
    · exact absurd (hnc.trans_le hcb) (lt_irrefl _)
    · exact hnS
  have hnE : n ∈ (insert b S).erase c := mem_erase.2 ⟨hnc.ne, hnQ⟩
  by_cases hnc' : n = c'
  · subst hnc'
    exact h.lt x hx n hnE (lt_of_le_of_ne hxn hxc')
  · refine lt_of_le_of_lt ?_ (hch n hnS hn hnc')
    rcases eq_or_ne x n with rfl | hxn'
    · exact le_rfl
    · exact (h.lt x hx n hnE (lt_of_le_of_ne hxn hxn')).le

/-- The invariant along an outer slide, for any number of moves allowed. -/
theorem slideInv_outerSlideAux (hQ : ((insert b S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected)
    {img : Finset ℕ} :
    ∀ (k : ℕ) (c : ℕ × ℕ) (f : ℕ × ℕ → ℕ), SlideInv (insert b S) img c f → c ≤ b →
      SlideInv (insert b S) img (outerSlideAux S k c f).1 (outerSlideAux S k c f).2 ∧
        (outerSlideAux S k c f).1 ≤ b
  | 0, _, _, h, hcb => ⟨h, hcb⟩
  | k + 1, c, f, h, hcb => by
    rw [outerSlideAux]
    split_ifs with h1 h2 h3
    · obtain ⟨h', hb'⟩ := slideInv_outer_move hQ h hcb h2.1.2 (Or.inr ⟨h2.1.1, rfl⟩)
        fun n _ hn hne => by
          rcases hn with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact h2.2
          · exact absurd rfl hne
      exact slideInv_outerSlideAux hQ k _ _ h' hb'
    · obtain ⟨h', hb'⟩ := slideInv_outer_move hQ h hcb h1.2 (Or.inl ⟨h1.1, rfl⟩)
        fun n hnS hn hne => by
          rcases hn with ⟨-, rfl⟩ | ⟨h0, rfl⟩
          · exact absurd rfl hne
          · have hle : f (c.1 - 1, c.2) ≤ f (c.1, c.2 - 1) :=
              not_lt.1 fun hlt => h2 ⟨⟨h0, hnS⟩, hlt⟩
            refine lt_of_le_of_ne hle fun e => hne ?_
            have hmem : ∀ z ∈ S, z ≠ c → z ∈ ((insert b S).erase c : Set (ℕ × ℕ)) :=
              fun z hz hzc => mem_erase.2 ⟨hzc, mem_insert_of_mem hz⟩
            refine h.injOn (hmem _ hnS ?_) (hmem _ h1.2 ?_) e
            · intro e'; have := congrArg Prod.fst e'; simp at this; omega
            · intro e'; have := congrArg Prod.snd e'; simp at this; omega
      exact slideInv_outerSlideAux hQ k _ _ h' hb'
    · obtain ⟨h', hb'⟩ := slideInv_outer_move hQ h hcb h3.2 (Or.inr ⟨h3.1, rfl⟩)
        fun n hnS hn hne => by
          rcases hn with ⟨h0, rfl⟩ | ⟨-, rfl⟩
          · exact absurd ⟨h0, hnS⟩ h1
          · exact absurd rfl hne
      exact slideInv_outerSlideAux hQ k _ _ h' hb'
    · exact ⟨h, hcb⟩

end Outer

/-- The entries of a tableau increase strictly along `<` on its cells. -/
theorem entry_lt_of_isTableau {F : SkewFilling} (hF : F.IsTableau) :
    ∀ x ∈ F.cells, ∀ y ∈ F.cells, x < y → F.entry x < F.entry y := by
  rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy hxy
  have hm : (i, j') ∈ F.cells :=
    (ordConnected_of_isSkewShape hF.isSkewShape).out (mem_coe.2 hx) (mem_coe.2 hy)
      ⟨Prod.mk_le_mk.2 ⟨le_rfl, hxy.le.2⟩, Prod.mk_le_mk.2 ⟨hxy.le.1, le_rfl⟩⟩
  rcases Prod.lt_iff.1 hxy with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · refine lt_of_le_of_lt ?_ (hF.col_lt i i' j' hm hy hi)
    rcases (show j ≤ j' from hj).lt_or_eq with hj | rfl
    · exact (hF.row_lt i j j' hx hm hj).le
    · exact le_rfl
  · refine lt_of_lt_of_le (hF.row_lt i j j' hx hm hj) ?_
    rcases (show i ≤ i' from hi).lt_or_eq with hi | rfl
    · exact (hF.col_lt i i' j' hm hy hi).le
    · exact le_rfl

/-- The invariant at the start of a slide of a tableau into a box `b` outside its cells. -/
theorem slideInv_start {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ} (hb : b ∉ F.cells) :
    SlideInv (insert b F.cells) (F.cells.image F.entry) b F.entry := by
  refine ⟨mem_insert_self _ _, ?_, ?_, ?_⟩ <;> rw [erase_insert hb]
  exacts [entry_lt_of_isTableau hF, hF.injOn]

/-- The invariant along the run of an inner slide of a tableau. -/
theorem slideInv_innerSlideAux_of_isTableau {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b) (t : ℕ) :
    SlideInv (insert b F.cells) (F.cells.image F.entry) (innerSlideAux F.cells t b F.entry).1
      (innerSlideAux F.cells t b F.entry).2 :=
  (slideInv_innerSlideAux (ordConnected_of_isSkewShape hb.2.2) t b F.entry (slideInv_start hF hb.1)
    le_rfl).1

/-- The invariant along the run of an outer slide of a tableau. -/
theorem slideInv_outerSlideAux_of_isTableau {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsOuterBox F.cells b) (t : ℕ) :
    SlideInv (insert b F.cells) (F.cells.image F.entry) (outerSlideAux F.cells t b F.entry).1
      (outerSlideAux F.cells t b F.entry).2 :=
  (slideInv_outerSlideAux (ordConnected_of_isSkewShape hb.2.2) t b F.entry (slideInv_start hF hb.1)
    le_rfl).1

/-- The intermediate fillings of an inner slide increase (p. 420): let `F` be a tableau and `b` a
box marked `•` for it. After any number `t` of steps of the run (`innerSlideAux` with `t` moves
allowed; beyond the last step the run no longer changes), with hole `h_t` and entries `f_t`,
`f_t x < f_t y` for all cells `x < y` (componentwise) of `({b} ∪ F.cells) \ {h_t}`. -/
@[enumerative_combinatorics "lem_7A1_2_p420_slide_monotone"]
theorem innerSlideAux_entry_lt {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b) (t : ℕ) :
    ∀ x ∈ (insert b F.cells).erase (innerSlideAux F.cells t b F.entry).1,
      ∀ y ∈ (insert b F.cells).erase (innerSlideAux F.cells t b F.entry).1, x < y →
        (innerSlideAux F.cells t b F.entry).2 x < (innerSlideAux F.cells t b F.entry).2 y :=
  (slideInv_innerSlideAux_of_isTableau hF hb t).lt

/-- The intermediate fillings of an outer slide increase (p. 420): let `F` be a tableau and `b` a
box marked `∘` for it. After any number `t` of steps of the run (`outerSlideAux` with `t` moves
allowed; beyond the last step the run no longer changes), with hole `h_t` and entries `f_t`,
`f_t x < f_t y` for all cells `x < y` (componentwise) of `({b} ∪ F.cells) \ {h_t}`. -/
@[enumerative_combinatorics "lem_7A1_2_p420_slide_monotone"]
theorem outerSlideAux_entry_lt {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsOuterBox F.cells b) (t : ℕ) :
    ∀ x ∈ (insert b F.cells).erase (outerSlideAux F.cells t b F.entry).1,
      ∀ y ∈ (insert b F.cells).erase (outerSlideAux F.cells t b F.entry).1, x < y →
        (outerSlideAux F.cells t b F.entry).2 x < (outerSlideAux F.cells t b F.entry).2 y :=
  (slideInv_outerSlideAux_of_isTableau hF hb t).lt

/-- Removing from an order-connected set `Q` a cell `h` whose right and lower neighbours are not in
`Q` leaves an order-connected set. -/
theorem ordConnected_erase_of_inner {Q : Finset (ℕ × ℕ)} {h : ℕ × ℕ}
    (hQ : (Q : Set (ℕ × ℕ)).OrdConnected) (hh : h ∈ Q) (hr : (h.1, h.2 + 1) ∉ Q)
    (hd : (h.1 + 1, h.2) ∉ Q) : ((Q.erase h : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected := by
  refine ⟨fun x hx z hz y hy => ?_⟩
  simp only [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, mem_coe] at hx hz ⊢
  refine ⟨hQ.out (mem_coe.2 hx.1) (mem_coe.2 hz.1) hy, fun hyh => ?_⟩
  subst hyh
  obtain ⟨n, hn, hyn, hnz⟩ := exists_inner_nbr (lt_of_le_of_ne hy.2 fun e => hz.2 e.symm)
  have hnQ : n ∈ Q := hQ.out (mem_coe.2 hh) (mem_coe.2 hz.1) ⟨hyn.le, hnz⟩
  rcases hn with rfl | rfl
  exacts [hr hnQ, hd hnQ]

/-- Removing from an order-connected set `Q` a cell `h` whose left and upper neighbours (where
defined) are not in `Q` leaves an order-connected set. -/
theorem ordConnected_erase_of_outer {Q : Finset (ℕ × ℕ)} {h : ℕ × ℕ}
    (hQ : (Q : Set (ℕ × ℕ)).OrdConnected) (hh : h ∈ Q) (hl : ¬(0 < h.2 ∧ (h.1, h.2 - 1) ∈ Q))
    (hu : ¬(0 < h.1 ∧ (h.1 - 1, h.2) ∈ Q)) :
    ((Q.erase h : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected := by
  refine ⟨fun x hx z hz y hy => ?_⟩
  simp only [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, mem_coe] at hx hz ⊢
  refine ⟨hQ.out (mem_coe.2 hx.1) (mem_coe.2 hz.1) hy, fun hyh => ?_⟩
  subst hyh
  obtain ⟨n, hn, hxn, hny⟩ := exists_outer_nbr (lt_of_le_of_ne hy.1 hx.2)
  have hnQ : n ∈ Q := hQ.out (mem_coe.2 hx.1) (mem_coe.2 hh) ⟨hxn, hny.le⟩
  rcases hn with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
  exacts [hl ⟨h0, hnQ⟩, hu ⟨h0, hnQ⟩]

/-- The filling of `Q \ {h}` by `g` is a tableau with the entries `img`, when `Q \ {h}` is a skew
shape and the invariant holds for the hole `h` and the entries `g`. -/
theorem isTableau_mk'_of_slideInv {Q : Finset (ℕ × ℕ)} {img : Finset ℕ} {h : ℕ × ℕ}
    {g : ℕ × ℕ → ℕ} (hP : IsSkewShape (Q.erase h)) (hI : SlideInv Q img h g) :
    (SkewFilling.mk' (Q.erase h) g).IsTableau ∧
      (SkewFilling.mk' (Q.erase h) g).cells.image (SkewFilling.mk' (Q.erase h) g).entry =
        img := by
  have hent : ∀ x ∈ Q.erase h, (SkewFilling.mk' (Q.erase h) g).entry x = g x :=
    fun x hx => if_pos hx
  refine ⟨⟨hP, fun i j j' hx hy hj => ?_, fun i i' j hx hy hi => ?_, ?_⟩, ?_⟩
  · rw [hent _ hx, hent _ hy]
    exact hI.lt _ hx _ hy (Prod.lt_iff.2 (Or.inr ⟨le_rfl, hj⟩))
  · rw [hent _ hx, hent _ hy]
    exact hI.lt _ hx _ hy (Prod.lt_iff.2 (Or.inl ⟨hi, le_rfl⟩))
  · exact hI.injOn.congr fun x hx => (hent x hx).symm
  · rw [← hI.image_eq]
    exact image_congr fun x hx => hent x hx

/-- A jeu de taquin slide of a tableau is a tableau (p. 420, "The resulting tableau (indeed, it
will be an SYT) is `jdt_b(T)`"): if `F` is a tableau and `b` is a box marked `•` or `∘` for it,
then `jdt_b(F)` is a tableau with the same set of entries. The book's claim is for standard
tableaux; here `F` is any tableau with distinct entries. -/
@[enumerative_combinatorics "lem_7A1_2_p420_slide_tableau"]
theorem SkewFilling.IsTableau.jdtSlide {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b ∨ IsOuterBox F.cells b) :
    (EnumerativeCombinatorics.jdtSlide F b).IsTableau ∧
      (EnumerativeCombinatorics.jdtSlide F b).cells.image
          (EnumerativeCombinatorics.jdtSlide F b).entry = F.cells.image F.entry := by
  refine isTableau_mk'_of_slideInv ((isSkewShape_iff_ordConnected _).2 ?_) ?_
  · rcases hb with hb | hb
    · obtain ⟨-, m, -, -, h, -, hrunm, hhole, -, -, -, hr, hd, -⟩ := innerSlideAux_path hF hb
      have hm : slideHole F b = h m := by
        rw [slideHole, hrunm]
        exact hhole m le_rfl
      have hI := slideInv_innerSlideAux_of_isTableau hF hb m
      rw [← hrunm, ← slideHole, hm] at hI
      rw [hm]
      exact ordConnected_erase_of_inner (ordConnected_of_isSkewShape hb.2.2) hI.mem hr hd
    · obtain ⟨-, m, -, -, h, -, hrunm, hhole, -, -, -, hl, hu, -⟩ := outerSlideAux_path hF hb
      have hm : slideHole F b = h m := by
        rw [slideHole, hrunm]
        exact hhole m le_rfl
      have hI := slideInv_outerSlideAux_of_isTableau hF hb m
      rw [← hrunm, ← slideHole, hm] at hI
      rw [hm]
      exact ordConnected_erase_of_outer (ordConnected_of_isSkewShape hb.2.2) hI.mem hl hu
  · rcases hb with hb | hb
    · rw [slideHole, (innerSlideAux_path hF hb).1]
      exact slideInv_innerSlideAux_of_isTableau hF hb _
    · rw [slideHole, (outerSlideAux_path hF hb).1]
      exact slideInv_outerSlideAux_of_isTableau hF hb _

/-- A jeu de taquin slide of a standard tableau is a standard tableau (p. 420, "indeed, it will be
an SYT"): if `F` is a standard tableau and `b` is a box marked `•` or `∘` for it, then `jdt_b(F)`
is standard. -/
@[enumerative_combinatorics "lem_7A1_2_p420_slide_tableau"]
theorem SkewFilling.IsStandard.jdtSlide {F : SkewFilling} (hF : F.IsStandard) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b ∨ IsOuterBox F.cells b) :
    (EnumerativeCombinatorics.jdtSlide F b).IsStandard := by
  obtain ⟨hT, himg⟩ := SkewFilling.IsTableau.jdtSlide hF.1 hb
  refine ⟨hT, ?_⟩
  rw [himg, hF.2, ← card_image_of_injOn hT.injOn, himg, hF.2, card_range]

end

end EnumerativeCombinatorics

