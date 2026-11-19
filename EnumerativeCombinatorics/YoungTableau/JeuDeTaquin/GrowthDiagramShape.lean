/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideSequence

/-!
# A slide commutes with keeping the small entries; edges of a growth diagram

Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 424. Let `F` be a tableau and `b` a cell outside it with no cell of `F`
immediately to its left or above it. The path of the slide of the entries `< j` of `F` into `b`
is the part of the path of the slide of `F` into `b` whose entries are `< j`, so keeping the
entries `< j` commutes with the slide: `(jdt_b F)_{<j} = jdt_b(F_{<j})`. Consequently every
shape of a jeu de taquin growth diagram is a Young diagram and every edge of the diagram adds a
single box.

## Main results

* `slide_path_unique`: the path of a slide is determined by the filling.
* `restrictEntries_jdtSlide`: `(jdt_b F)_{<j} = jdt_b(F_{<j})`.
* `jdtGrowth_cover`: the shapes of a growth diagram are Young diagrams, and each
  edge adds one box.

## Implementation notes

Both main results are proved from the path of a slide (`exists_jdtSlide_path`), and the second
also from the description of the tableaux along a slide sequence (`slideSeq_isStandard`).

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Appendix 1, Section A1.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset SkewFilling

/-- Two cells, each the right or the lower neighbour of `c`, each in `C`, and each of the smaller
`f`-value when both neighbours are in `C`, are equal (when `f` is injective on `C`). -/
theorem slide_step_unique {C : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ} (hf : Set.InjOn f C)
    {c x y : ℕ × ℕ}
    (hx : x = (c.1, c.2 + 1) ∨ x = (c.1 + 1, c.2)) (hxC : x ∈ C)
    (hxm : (c.1, c.2 + 1) ∈ C → (c.1 + 1, c.2) ∈ C →
      f x = min (f (c.1, c.2 + 1)) (f (c.1 + 1, c.2)))
    (hy : y = (c.1, c.2 + 1) ∨ y = (c.1 + 1, c.2)) (hyC : y ∈ C)
    (hym : (c.1, c.2 + 1) ∈ C → (c.1 + 1, c.2) ∈ C →
      f y = min (f (c.1, c.2 + 1)) (f (c.1 + 1, c.2))) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact hf hxC hyC ((hxm hxC hyC).trans (hym hxC hyC).symm)
  · exact hf hxC hyC ((hxm hyC hxC).trans (hym hyC hxC).symm)
  · rfl

/-- The path of a slide is unique: two paths with the same start satisfying parts (a)-(c) of
`exists_jdtSlide_path` for a filling with distinct entries have the same length and agree. -/
theorem slide_path_unique {F : SkewFilling} (hF : Set.InjOn F.entry F.cells)
    {r r' : ℕ} {p q : ℕ → ℕ × ℕ} (h0 : p 0 = q 0)
    (hpc : ∀ i, 1 ≤ i → i ≤ r → p i ∈ F.cells)
    (hps : ∀ i < r, (p (i + 1) = ((p i).1, (p i).2 + 1) ∨ p (i + 1) = ((p i).1 + 1, (p i).2)) ∧
      (((p i).1, (p i).2 + 1) ∈ F.cells → ((p i).1 + 1, (p i).2) ∈ F.cells →
        F.entry (p (i + 1)) =
          min (F.entry ((p i).1, (p i).2 + 1)) (F.entry ((p i).1 + 1, (p i).2))))
    (hpr1 : ((p r).1, (p r).2 + 1) ∉ F.cells) (hpr2 : ((p r).1 + 1, (p r).2) ∉ F.cells)
    (hqc : ∀ i, 1 ≤ i → i ≤ r' → q i ∈ F.cells)
    (hqs : ∀ i < r', (q (i + 1) = ((q i).1, (q i).2 + 1) ∨ q (i + 1) = ((q i).1 + 1, (q i).2)) ∧
      (((q i).1, (q i).2 + 1) ∈ F.cells → ((q i).1 + 1, (q i).2) ∈ F.cells →
        F.entry (q (i + 1)) =
          min (F.entry ((q i).1, (q i).2 + 1)) (F.entry ((q i).1 + 1, (q i).2))))
    (hqr1 : ((q r').1, (q r').2 + 1) ∉ F.cells) (hqr2 : ((q r').1 + 1, (q r').2) ∉ F.cells) :
    r = r' ∧ ∀ i ≤ r, p i = q i := by
  have key : ∀ i, i ≤ r → i ≤ r' → p i = q i := by
    intro i
    induction i with
    | zero => exact fun _ _ => h0
    | succ i ih =>
      intro hi hi'
      have e := ih (by omega) (by omega)
      obtain ⟨hs, hm⟩ := hps i (by omega)
      obtain ⟨hs', hm'⟩ := hqs i (by omega)
      rw [e] at hs hm
      exact slide_step_unique hF hs (hpc _ (by omega) hi) hm hs' (hqc _ (by omega) hi') hm'
  have hrr : r = r' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hmem := hqc (r + 1) (by omega) h
      have e := key r le_rfl h.le
      rcases (hqs r h).1 with h' | h' <;> rw [h', ← e] at hmem
      · exact hpr1 hmem
      · exact hpr2 hmem
    · have hmem := hpc (r' + 1) (by omega) h
      have e := key r' h.le le_rfl
      rcases (hps r' h).1 with h' | h' <;> rw [h', e] at hmem
      · exact hqr1 hmem
      · exact hqr2 hmem
  exact ⟨hrr, fun i hi => key i hi (hrr ▸ hi)⟩

/-- A cell lies in `F_{<j}` iff it is a cell of `F` with entry less than `j`. -/
theorem mem_restrictEntries_zero_cells {F : SkewFilling} {j : ℕ} {x : ℕ × ℕ} :
    x ∈ (F.restrictEntries 0 j).cells ↔ x ∈ F.cells ∧ F.entry x < j := by
  rw [mem_restrictEntries_cells]
  simp

/-- The cells of `F_{<j}` are the cells of `F` whose entry is less than `j`. -/
theorem restrictEntries_zero_cells (F : SkewFilling) (j : ℕ) :
    (F.restrictEntries 0 j).cells = F.cells.filter fun c => F.entry c < j := by
  ext x
  rw [mem_restrictEntries_zero_cells, mem_filter]

/-- Along a path of right and down steps, the antidiagonal index grows by one per step. -/
theorem path_sum_eq {r : ℕ} {p : ℕ → ℕ × ℕ}
    (hstep : ∀ i < r, p (i + 1) = ((p i).1, (p i).2 + 1) ∨ p (i + 1) = ((p i).1 + 1, (p i).2)) :
    ∀ i ≤ r, (p i).1 + (p i).2 = (p 0).1 + (p 0).2 + i := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    have := ih (by omega)
    rcases hstep i (by omega) with h | h <;> rw [h] <;> dsimp only <;> omega

/-- A path of right and down steps visits no cell twice. -/
theorem eq_of_path_eq {r : ℕ} {p : ℕ → ℕ × ℕ}
    (hstep : ∀ i < r, p (i + 1) = ((p i).1, (p i).2 + 1) ∨ p (i + 1) = ((p i).1 + 1, (p i).2))
    {i i' : ℕ} (hi : i ≤ r) (hi' : i' ≤ r) (h : p i = p i') : i = i' := by
  have h₁ := path_sum_eq hstep i hi
  rw [h, path_sum_eq hstep i' hi'] at h₁
  omega

/-- A path of right and down steps is monotone. -/
theorem path_mono {r : ℕ} {p : ℕ → ℕ × ℕ}
    (hstep : ∀ i < r, p (i + 1) = ((p i).1, (p i).2 + 1) ∨ p (i + 1) = ((p i).1 + 1, (p i).2))
    {i i' : ℕ} (hii' : i ≤ i') : i' ≤ r → p i ≤ p i' := by
  induction i', hii' using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ i' _ ih =>
    intro hi'
    refine (ih (by omega)).trans ?_
    rcases hstep i' (by omega) with h | h <;> rw [h] <;>
      exact Prod.le_def.2 ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- The cells of a path starting at `b` whose later cells lie in `C` lie in `insert b C`. -/
theorem mem_insert_of_path {C : Finset (ℕ × ℕ)} {p : ℕ → ℕ × ℕ} {b : ℕ × ℕ} {n i : ℕ}
    (hp0 : p 0 = b) (hpc : ∀ i, 1 ≤ i → i ≤ n → p i ∈ C) (hi : i ≤ n) : p i ∈ insert b C := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [hp0]
    exact mem_insert_self _ _
  · exact mem_insert_of_mem (hpc i h hi)

/-- A sequence `e` monotone on `[1, r]` has a cut `s ≤ r` with `e (i + 1) < j` for `i < s` and
`j ≤ e i` for `s < i ≤ r`. -/
theorem exists_cut {r j : ℕ} {e : ℕ → ℕ}
    (he : ∀ i i', 1 ≤ i → i ≤ i' → i' ≤ r → e i ≤ e i') :
    ∃ s ≤ r, (∀ i < s, e (i + 1) < j) ∧ ∀ i, s < i → i ≤ r → j ≤ e i := by
  have hex : ∃ s, s = r ∨ (s < r ∧ j ≤ e (s + 1)) := ⟨r, Or.inl rfl⟩
  obtain ⟨s, hsP, hsmin⟩ : ∃ s, (s = r ∨ (s < r ∧ j ≤ e (s + 1))) ∧
      ∀ i < s, ¬(i = r ∨ (i < r ∧ j ≤ e (i + 1))) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hsr : s ≤ r := by omega
  refine ⟨s, hsr, fun i hi => ?_, fun i hi hir => ?_⟩
  · have := hsmin i hi
    push Not at this
    exact this.2 (by omega)
  · rcases hsP with h | ⟨_, h⟩
    · omega
    · exact h.trans (he _ _ (by omega) (by omega) hir)

/-- If a slide path `p` of length `r` for `F` has all entries `≥ j` after step `s`, then the end
`p s` of the cut path has no neighbour in `F_{<j}`. -/
theorem notMem_restrictEntries_of_slide_end {F : SkewFilling} {j r s : ℕ} {p : ℕ → ℕ × ℕ}
    (hpc : ∀ i, 1 ≤ i → i ≤ r → p i ∈ F.cells)
    (hps : ∀ i < r, (p (i + 1) = ((p i).1, (p i).2 + 1) ∨ p (i + 1) = ((p i).1 + 1, (p i).2)) ∧
      (((p i).1, (p i).2 + 1) ∈ F.cells → ((p i).1 + 1, (p i).2) ∈ F.cells →
        F.entry (p (i + 1)) =
          min (F.entry ((p i).1, (p i).2 + 1)) (F.entry ((p i).1 + 1, (p i).2))))
    (hpr1 : ((p r).1, (p r).2 + 1) ∉ F.cells) (hpr2 : ((p r).1 + 1, (p r).2) ∉ F.cells)
    (hsr : s ≤ r) (hge : ∀ i, s < i → i ≤ r → j ≤ F.entry (p i)) {y : ℕ × ℕ}
    (hy : y = ((p s).1, (p s).2 + 1) ∨ y = ((p s).1 + 1, (p s).2)) :
    y ∉ (F.restrictEntries 0 j).cells := by
  intro hyF
  obtain ⟨hyC, hyj⟩ := mem_restrictEntries_zero_cells.1 hyF
  rcases hsr.eq_or_lt with rfl | hsr
  · rcases hy with rfl | rfl
    · exact hpr1 hyC
    · exact hpr2 hyC
  · have hpC := hpc (s + 1) (by omega) (by omega)
    have hj := hge (s + 1) (by omega) (by omega)
    obtain ⟨hst, hmin⟩ := hps s hsr
    have : F.entry (p (s + 1)) ≤ F.entry y := by
      rcases hst with h | h <;> rcases hy with rfl | rfl
      · rw [h]
      · rw [hmin (by rw [← h]; exact hpC) hyC]
        exact min_le_right _ _
      · rw [hmin hyC (by rw [← h]; exact hpC)]
        exact min_le_left _ _
      · rw [h]
    omega

/-- Comparison of two slides along a common path, at a cell `p i` of the path: `G` is the slide
of `F` along `p` up to `r`, `G'` that of `F_{<j}` along `p` up to the cut `s`. -/
theorem restrictEntries_slide_agree_of_mem_path {F G G' : SkewFilling} {b : ℕ × ℕ}
    {j r s i : ℕ} {p : ℕ → ℕ × ℕ} (hp0 : p 0 = b) (hpc : ∀ i, 1 ≤ i → i ≤ r → p i ∈ F.cells)
    (hpc' : ∀ i, 1 ≤ i → i ≤ s → p i ∈ (F.restrictEntries 0 j).cells)
    (hinj : ∀ i ≤ r, ∀ i' ≤ r, p i = p i' → i = i') (hsr : s ≤ r)
    (hlt : ∀ i < s, F.entry (p (i + 1)) < j) (hge : ∀ i, s < i → i ≤ r → j ≤ F.entry (p i))
    (hcells : G.cells = (insert b F.cells).erase (p r))
    (hmove : ∀ i < r, G.entry (p i) = F.entry (p (i + 1)))
    (hcells' : G'.cells = (insert b (F.restrictEntries 0 j).cells).erase (p s))
    (hmove' : ∀ i < s, G'.entry (p i) = (F.restrictEntries 0 j).entry (p (i + 1)))
    (hir : i ≤ r) :
    (p i ∈ (G.restrictEntries 0 j).cells ↔ p i ∈ G'.cells) ∧
      (p i ∈ (G.restrictEntries 0 j).cells →
        (G.restrictEntries 0 j).entry (p i) = G'.entry (p i)) := by
  by_cases his : i < s
  · have hGe : G.entry (p i) = F.entry (p (i + 1)) := hmove i (by omega)
    have hG : p i ∈ G.cells := by
      rw [hcells, mem_erase]
      exact ⟨fun h => absurd (hinj i hir r le_rfl h) (by omega), mem_insert_of_path hp0 hpc hir⟩
    have hR : p i ∈ G'.cells := by
      rw [hcells', mem_erase]
      exact ⟨fun h => absurd (hinj i hir s hsr h) (by omega), mem_insert_of_path hp0 hpc' his.le⟩
    have hL : p i ∈ (G.restrictEntries 0 j).cells :=
      mem_restrictEntries_zero_cells.2 ⟨hG, hGe ▸ hlt i his⟩
    refine ⟨iff_of_true hL hR, fun _ => ?_⟩
    rw [restrictEntries_entry_of_mem hL, hGe, hmove' i his,
      restrictEntries_entry_of_mem (hpc' (i + 1) (by omega) (by omega))]
  · have hL : p i ∉ (G.restrictEntries 0 j).cells := by
      intro h
      obtain ⟨hG, hGj⟩ := mem_restrictEntries_zero_cells.1 h
      rcases Nat.lt_or_ge i r with hir' | hir'
      · rw [hmove i hir'] at hGj
        have := hge (i + 1) (by omega) (by omega)
        omega
      · rw [hcells, show i = r by omega] at hG
        exact notMem_erase _ _ hG
    have hR : p i ∉ G'.cells := by
      rw [hcells', mem_erase]
      rintro ⟨hne, hmem⟩
      rcases Nat.lt_or_ge s i with h | h
      · rcases mem_insert.1 hmem with h' | h'
        · exact absurd (hinj i hir 0 (Nat.zero_le _) (h'.trans hp0.symm)) (by omega)
        · exact absurd (mem_restrictEntries_zero_cells.1 h').2 (not_lt.2 (hge i h hir))
      · exact hne (by rw [show i = s by omega])
    exact ⟨iff_of_false hL hR, fun h => absurd h hL⟩

/-- Comparison of two slides along a common path, at a cell `x` off the path: `G` is the slide
of `F` along `p` up to `r`, `G'` that of `F_{<j}` along `p` up to `s ≤ r`. -/
theorem restrictEntries_slide_agree_of_notMem_path {F G G' : SkewFilling} {b x : ℕ × ℕ}
    {j r s : ℕ} {p : ℕ → ℕ × ℕ} (hp0 : p 0 = b) (hsr : s ≤ r) (hx : ∀ i ≤ r, p i ≠ x)
    (hcells : G.cells = (insert b F.cells).erase (p r))
    (hrest : ∀ x ∈ G.cells, (∀ i < r, x ≠ p i) → G.entry x = F.entry x)
    (hcells' : G'.cells = (insert b (F.restrictEntries 0 j).cells).erase (p s))
    (hrest' : ∀ x ∈ G'.cells, (∀ i < s, x ≠ p i) →
      G'.entry x = (F.restrictEntries 0 j).entry x) :
    (x ∈ (G.restrictEntries 0 j).cells ↔ x ∈ G'.cells) ∧
      (x ∈ (G.restrictEntries 0 j).cells → (G.restrictEntries 0 j).entry x = G'.entry x) := by
  have hxb : x ≠ b := fun h => hx 0 (Nat.zero_le _) (hp0.trans h.symm)
  have hxne : ∀ i < r, x ≠ p i := fun i hi h => hx i hi.le h.symm
  have hxG : x ∈ G.cells ↔ x ∈ F.cells := by
    rw [hcells, mem_erase, mem_insert]
    simp [hxb, Ne.symm (hx r le_rfl)]
  have hxR : x ∈ G'.cells ↔ x ∈ (F.restrictEntries 0 j).cells := by
    rw [hcells', mem_erase, mem_insert]
    simp [hxb, Ne.symm (hx s hsr)]
  have hGe : x ∈ G.cells → G.entry x = F.entry x := fun h => hrest x h hxne
  refine ⟨?_, fun hL => ?_⟩
  · rw [mem_restrictEntries_zero_cells, hxR, mem_restrictEntries_zero_cells]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨hxG.1 h₁, hGe h₁ ▸ h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨hxG.2 h₁, (hGe (hxG.2 h₁)).symm ▸ h₂⟩
  · obtain ⟨hG, hGj⟩ := mem_restrictEntries_zero_cells.1 hL
    have hR : x ∈ G'.cells := hxR.2 (mem_restrictEntries_zero_cells.2 ⟨hxG.1 hG, hGe hG ▸ hGj⟩)
    rw [restrictEntries_entry_of_mem hL, hGe hG, hrest' x hR fun i hi => hxne i (by omega),
      restrictEntries_entry_of_mem (hxR.1 hR)]

/-- Two slides along a common path agree after keeping the entries `< j`: `G` is the slide of `F`
along `p` up to `r`, `G'` that of `F_{<j}` along `p` up to the cut `s`. -/
theorem restrictEntries_eq_of_slide_paths {F G G' : SkewFilling} {b : ℕ × ℕ}
    {j r s : ℕ} {p : ℕ → ℕ × ℕ} (hp0 : p 0 = b) (hpc : ∀ i, 1 ≤ i → i ≤ r → p i ∈ F.cells)
    (hpc' : ∀ i, 1 ≤ i → i ≤ s → p i ∈ (F.restrictEntries 0 j).cells)
    (hinj : ∀ i ≤ r, ∀ i' ≤ r, p i = p i' → i = i') (hsr : s ≤ r)
    (hlt : ∀ i < s, F.entry (p (i + 1)) < j) (hge : ∀ i, s < i → i ≤ r → j ≤ F.entry (p i))
    (hcells : G.cells = (insert b F.cells).erase (p r))
    (hmove : ∀ i < r, G.entry (p i) = F.entry (p (i + 1)))
    (hrest : ∀ x ∈ G.cells, (∀ i < r, x ≠ p i) → G.entry x = F.entry x)
    (hcells' : G'.cells = (insert b (F.restrictEntries 0 j).cells).erase (p s))
    (hmove' : ∀ i < s, G'.entry (p i) = (F.restrictEntries 0 j).entry (p (i + 1)))
    (hrest' : ∀ x ∈ G'.cells, (∀ i < s, x ≠ p i) →
      G'.entry x = (F.restrictEntries 0 j).entry x) :
    G.restrictEntries 0 j = G' := by
  have key : ∀ x, (x ∈ (G.restrictEntries 0 j).cells ↔ x ∈ G'.cells) ∧
      (x ∈ (G.restrictEntries 0 j).cells → (G.restrictEntries 0 j).entry x = G'.entry x) := by
    intro x
    by_cases hx : ∃ i ≤ r, p i = x
    · obtain ⟨i, hir, rfl⟩ := hx
      exact restrictEntries_slide_agree_of_mem_path hp0 hpc hpc' hinj hsr hlt hge hcells hmove
        hcells' hmove' hir
    · push Not at hx
      exact restrictEntries_slide_agree_of_notMem_path hp0 hsr hx hcells hrest hcells' hrest'
  have hc : (G.restrictEntries 0 j).cells = G'.cells := Finset.ext fun x => (key x).1
  refine SkewFilling.ext hc (funext fun x => ?_)
  by_cases hxL : x ∈ (G.restrictEntries 0 j).cells
  · exact (key x).2 hxL
  · rw [SkewFilling.entry_eq_zero _ x hxL, SkewFilling.entry_eq_zero _ x (hc ▸ hxL)]

/-- A slide commutes with keeping the small entries (p. 424): for a tableau `F` and a cell `b`
not in `F` with no cell of `F` immediately to its left or above it, keeping the entries `< j` of
`jdt_b(F)` gives the slide into `b` of the entries `< j` of `F`:
`(jdt_b F)_{<j} = jdt_b(F_{<j})`. -/
@[enumerative_combinatorics "lem_7A1_2_p424_slide_restrict"]
theorem restrictEntries_jdtSlide {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : b ∉ F.cells) (hleft : 0 < b.2 → (b.1, b.2 - 1) ∉ F.cells)
    (habove : 0 < b.1 → (b.1 - 1, b.2) ∉ F.cells) (j : ℕ) :
    (jdtSlide F b).restrictEntries 0 j = jdtSlide (F.restrictEntries 0 j) b := by
  obtain ⟨r, p, hp0, hpc, hps, hpr1, hpr2, -, hcells, hmove, hrest⟩ :=
    exists_jdtSlide_path hF.injOn hb hleft habove
  have hstep := fun i (hi : i < r) => (hps i hi).1
  obtain ⟨s, hsr, hlt, hge⟩ := exists_cut (j := j) (e := fun i => F.entry (p i))
    fun i i' h₁ h₂ h₃ => entry_le_of_le hF (hpc i h₁ (by omega)) (hpc i' (by omega) h₃)
      (path_mono hstep h₂ h₃)
  have hpc' : ∀ i, 1 ≤ i → i ≤ s → p i ∈ (F.restrictEntries 0 j).cells := by
    intro i h₁ h₂
    refine mem_restrictEntries_zero_cells.2 ⟨hpc i h₁ (by omega), ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact hlt i (by omega)
  have hps' : ∀ i < s,
      (p (i + 1) = ((p i).1, (p i).2 + 1) ∨ p (i + 1) = ((p i).1 + 1, (p i).2)) ∧
      (((p i).1, (p i).2 + 1) ∈ (F.restrictEntries 0 j).cells →
        ((p i).1 + 1, (p i).2) ∈ (F.restrictEntries 0 j).cells →
        (F.restrictEntries 0 j).entry (p (i + 1)) =
          min ((F.restrictEntries 0 j).entry ((p i).1, (p i).2 + 1))
            ((F.restrictEntries 0 j).entry ((p i).1 + 1, (p i).2))) := by
    intro i hi
    refine ⟨hstep i (by omega), fun h₁ h₂ => ?_⟩
    rw [restrictEntries_entry_of_mem h₁, restrictEntries_entry_of_mem h₂,
      restrictEntries_entry_of_mem (hpc' _ (by omega) (by omega))]
    exact (hps i (by omega)).2 (mem_restrictEntries_zero_cells.1 h₁).1
      (mem_restrictEntries_zero_cells.1 h₂).1
  have hF'tab := SkewFilling.IsTableau.restrictEntries hF 0 j
  have hsub : ∀ {x}, x ∈ (F.restrictEntries 0 j).cells → x ∈ F.cells :=
    fun h => (mem_restrictEntries_zero_cells.1 h).1
  obtain ⟨r', q, hq0, hqc, hqs, hqr1, hqr2, -, hcells', hmove', hrest'⟩ :=
    exists_jdtSlide_path hF'tab.injOn (fun h => hb (hsub h)) (fun h h' => hleft h (hsub h'))
      (fun h h' => habove h (hsub h'))
  obtain ⟨hsr', hpq⟩ := slide_path_unique hF'tab.injOn (hp0.trans hq0.symm) hpc' hps'
    (notMem_restrictEntries_of_slide_end hpc hps hpr1 hpr2 hsr hge (Or.inl rfl))
    (notMem_restrictEntries_of_slide_end hpc hps hpr1 hpr2 hsr hge (Or.inr rfl)) hqc hqs hqr1 hqr2
  subst hsr'
  rw [← hpq s le_rfl] at hcells'
  exact restrictEntries_eq_of_slide_paths hp0 hpc hpc'
    (fun i hi i' hi' => eq_of_path_eq hstep hi hi') hsr hlt hge hcells hmove hrest hcells'
    (fun i hi => by rw [hpq i hi.le, hpq (i + 1) hi]; exact hmove' i hi)
    (fun x hx hne => hrest' x hx fun i hi => by rw [← hpq i hi.le]; exact hne i hi)

/-! ### The growth diagram -/

/-- The vertex `(k, j)` of a growth diagram is the `k`-th inner shape together with the cells of
`F_{<j}` for the `k`-th tableau. -/
theorem jdtGrowth_eq_union (mu : Finset (ℕ × ℕ)) (F : SkewFilling) (bs : List (ℕ × ℕ)) (k j : ℕ) :
    jdtGrowth mu F bs k j =
      (mu \ (bs.take k).toFinset) ∪ ((slideSeq F bs k).restrictEntries 0 j).cells := by
  rw [restrictEntries_zero_cells]
  rfl

/-- If `D` and `D ∪ G` are lower sets for a tableau `G`, then so is `D ∪ G_{<j}`. -/
theorem isLowerSet_union_filter_entry_lt {D : Finset (ℕ × ℕ)} {G : SkewFilling}
    (hG : G.IsTableau) (hD : IsLowerSet (D : Set (ℕ × ℕ)))
    (hDG : IsLowerSet ((D ∪ G.cells : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) (j : ℕ) :
    IsLowerSet ((D ∪ G.cells.filter fun c => G.entry c < j : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro y x hxy hy
  simp only [mem_coe, mem_union, mem_filter] at hy ⊢
  rcases hy with hy | ⟨hyC, hyj⟩
  · exact Or.inl (hD hxy hy)
  · rcases mem_union.1 (hDG hxy (mem_coe.2 (mem_union_right _ hyC))) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, lt_of_le_of_lt (entry_le_of_le hG h hyC hxy) hyj⟩

/-- For a standard filling `G` disjoint from `D` and `j < #G`, the cells of `G` with entry
`< j + 1` are those with entry `< j` plus one box. -/
theorem exists_insert_union_filter_entry_lt_succ {D : Finset (ℕ × ℕ)} {G : SkewFilling}
    (hG : G.IsStandard) (hdisj : Disjoint G.cells D) {j : ℕ} (hj : j < G.cells.card) :
    ∃ c, c ∉ D ∪ G.cells.filter (fun c => G.entry c < j) ∧
      D ∪ G.cells.filter (fun c => G.entry c < j + 1) =
        insert c (D ∪ G.cells.filter fun c => G.entry c < j) := by
  have hjimg : j ∈ G.cells.image G.entry := by rwa [hG.2, mem_range]
  obtain ⟨c, hcS, hcj⟩ := mem_image.1 hjimg
  refine ⟨c, ?_, ?_⟩
  · rw [mem_union, not_or, mem_filter]
    exact ⟨disjoint_left.1 hdisj hcS, fun h => by omega⟩
  · ext x
    simp only [mem_union, mem_insert, mem_filter]
    constructor
    · rintro (h | ⟨hx, hxj⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_or_ge (G.entry x) j with h | h
        · exact Or.inr (Or.inr ⟨hx, h⟩)
        · exact Or.inl (hG.1.injOn hx hcS (by omega))
    · rintro (rfl | h | ⟨hx, hxj⟩)
      · exact Or.inr ⟨hcS, by omega⟩
      · exact Or.inl h
      · exact Or.inr ⟨hx, by omega⟩

/-- For a tableau `G` disjoint from a lower set `D` with `D ∪ G` a lower set, and a box `b` of `D`
whose removal leaves a lower set, `D ∪ G_{<j}` is `D \ {b}` together with `(jdt_b G)_{<j}` plus
one box. -/
theorem exists_insert_restrictEntries_jdtSlide {D : Finset (ℕ × ℕ)} {G : SkewFilling}
    (hG : G.IsTableau) (hD : IsLowerSet (D : Set (ℕ × ℕ)))
    (hdisj : Disjoint G.cells D) {b : ℕ × ℕ} (hb : b ∈ D) (j : ℕ) :
    ∃ c, c ∉ D.erase b ∪ ((jdtSlide G b).restrictEntries 0 j).cells ∧
      D ∪ (G.restrictEntries 0 j).cells =
        insert c (D.erase b ∪ ((jdtSlide G b).restrictEntries 0 j).cells) := by
  have hbS : b ∉ G.cells := fun h => disjoint_left.1 hdisj h hb
  have hleft : 0 < b.2 → (b.1, b.2 - 1) ∉ G.cells := fun _ h => disjoint_left.1 hdisj h
    (hD (show (b.1, b.2 - 1) ≤ b from Prod.le_def.2 ⟨le_rfl, Nat.sub_le _ _⟩) hb)
  have habove : 0 < b.1 → (b.1 - 1, b.2) ∉ G.cells := fun _ h => disjoint_left.1 hdisj h
    (hD (show (b.1 - 1, b.2) ≤ b from Prod.le_def.2 ⟨Nat.sub_le _ _, le_rfl⟩) hb)
  have hsub : ∀ {x}, x ∈ (G.restrictEntries 0 j).cells → x ∈ G.cells :=
    fun h => (mem_restrictEntries_zero_cells.1 h).1
  obtain ⟨r, p, hp0, hpc, -, -, -, -, hcells, -, -⟩ :=
    exists_jdtSlide_path (hG.restrictEntries 0 j).injOn (fun h => hbS (hsub h))
      (fun h h' => hleft h (hsub h')) (fun h h' => habove h (hsub h'))
  have hh := mem_insert_of_path hp0 hpc le_rfl
  rw [restrictEntries_jdtSlide hG hbS hleft habove j, hcells]
  refine ⟨p r, ?_, ?_⟩
  · rw [mem_union, not_or]
    refine ⟨fun h => ?_, notMem_erase _ _⟩
    obtain ⟨hne, hmu⟩ := mem_erase.1 h
    rcases mem_insert.1 hh with h' | h'
    · exact hne h'
    · exact disjoint_left.1 hdisj (hsub h') hmu
  · ext x
    simp only [mem_insert, mem_union, mem_erase]
    constructor
    · rintro (h | h)
      · by_cases h₁ : x = p r
        · exact Or.inl h₁
        by_cases h₂ : x = b
        · exact Or.inr (Or.inr ⟨h₁, Or.inl h₂⟩)
        exact Or.inr (Or.inl ⟨h₂, h⟩)
      · by_cases h₁ : x = p r
        · exact Or.inl h₁
        exact Or.inr (Or.inr ⟨h₁, Or.inr h⟩)
    · rintro (rfl | ⟨-, h⟩ | ⟨-, rfl | h⟩)
      · rcases mem_insert.1 hh with h | h
        · rw [h]
          exact Or.inl hb
        · exact Or.inr h
      · exact Or.inl h
      · exact Or.inl hb
      · exact Or.inr h

/-- The shapes of a jeu de taquin growth diagram (p. 424): for a standard tableau `T` of shape
`λ/μ` and a valid sequence `bs` of inner slides into the boxes of `μ`, every vertex `(k, j)`
(`k ≤ #bs`) is a Young diagram, and whenever one shape covers another in the diagram it is
obtained from it by adding a single box: the vertex `(k, j + 1)` is the vertex `(k, j)` plus one
box (`j < |λ/μ|`), and the vertex `(k, j)` is the vertex `(k + 1, j)` plus one box
(`k < #bs`). -/
@[enumerative_combinatorics "lem_7A1_2_p424_growth_cover"]
theorem jdtGrowth_cover {lam mu : YoungDiagram} (T : SkewStandardYoungTableau lam mu)
    {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs) :
    (∀ k ≤ bs.length, ∀ j, ∃ ν : YoungDiagram,
      ν.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j) ∧
    (∀ k ≤ bs.length, ∀ j < (lam.cells \ mu.cells).card, ∃ c,
      c ∉ jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j ∧
        jdtGrowth mu.cells (ofSkewSSYT T.1) bs k (j + 1) =
          insert c (jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j)) ∧
    (∀ k < bs.length, ∀ j, ∃ c,
      c ∉ jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) j ∧
        jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j =
          insert c (jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) j)) := by
  refine ⟨fun k hk j => ?_, fun k hk j hj => ?_, fun k hk j => ?_⟩
  · obtain ⟨hst, -, -, hlow⟩ := slideSeq_isStandard T hbs hk
    exact ⟨⟨_, isLowerSet_union_filter_entry_lt hst.1 (isLowerSet_sdiff_take hbs hk) hlow j⟩,
      rfl⟩
  · obtain ⟨hst, hcard, hdisj, -⟩ := slideSeq_isStandard T hbs hk
    exact exists_insert_union_filter_entry_lt_succ hst hdisj (by omega)
  · obtain ⟨hst, -, hdisj, -⟩ := slideSeq_isStandard T hbs hk.le
    rw [jdtGrowth_eq_union, jdtGrowth_eq_union, sdiff_take_succ _ hk, slideSeq_succ _ hk]
    exact exists_insert_restrictEntries_jdtSlide hst.1
      (isLowerSet_sdiff_take hbs hk.le) hdisj (hbs k hk).1 j

end

end EnumerativeCombinatorics
