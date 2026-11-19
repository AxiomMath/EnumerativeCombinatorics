/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthDiagramShape
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideSequence

/-!
# The local rule of jeu de taquin growth diagrams

Proposition A1.2.7 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 424, the local rule (A1.136): in a rhombus of a jeu de taquin growth diagram
with `ρ` on top, `μ` on the left, `λ` on the right and `ν` at the bottom, `λ` is determined by
`ν`, `μ` and `ρ`.

The proof has two parts. The first is about Young's lattice alone: if `ρ` is `ν` with two
distinct boxes `h` and `c` added, the interval `[ν, ρ]` consists of the Young diagrams among
`ν`, `ν ∪ {h}`, `ν ∪ {c}`, `ρ`, and it is a product of two `2`-element chains exactly when both
`ν ∪ {h}` and `ν ∪ {c}` are Young diagrams. The second is about the slide: with `F` the tableau
after `k` slides and `b` the next box, the bottom vertex is `μ \ {h}` for the end `h` of the
path of the slide of the entries `< j` of `F`, and the right vertex is either `ρ \ {h}` or, when
the path of the slide of the entries `≤ j` ends at the box `c` of the entry `j`, equal to `μ`; in
the latter case the path reaches `c` from `h`, so `h ≤ c`.

## Main results

* `nonempty_orderIso_iff`: the interval `[ν, ν ∪ {h, c}]` of Young's lattice is order
  isomorphic to `Fin 2 × Fin 2` if and only if `ν ∪ {h}` and `ν ∪ {c}` are Young diagrams.
* `jdtGrowth_localRule`: Proposition A1.2.7.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999], Appendix 1, Section A1.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset SkewFilling

/-! ### Intervals of length two in Young's lattice -/

section YoungLattice

variable {ν ρ κ κ' : YoungDiagram} {h c : ℕ × ℕ}

/-- A Young diagram between `ν` and `ν ∪ {h, c}` is `ν` together with those of `h` and `c` that it
contains. -/
theorem mem_cells_iff_of_mem_Icc (hρ : ρ.cells = insert h (insert c ν.cells)) (hνκ : ν ≤ κ)
    (hκρ : κ ≤ ρ) (x : ℕ × ℕ) :
    x ∈ κ.cells ↔ x ∈ ν.cells ∨ (x = h ∧ h ∈ κ.cells) ∨ (x = c ∧ c ∈ κ.cells) := by
  have h1 := YoungDiagram.cells_subset_iff.mpr hνκ
  have h2 := YoungDiagram.cells_subset_iff.mpr hκρ
  constructor
  · intro hx
    have := h2 hx
    rw [hρ, mem_insert, mem_insert] at this
    rcases this with rfl | rfl | hx'
    · exact Or.inr (Or.inl ⟨rfl, hx⟩)
    · exact Or.inr (Or.inr ⟨rfl, hx⟩)
    · exact Or.inl hx'
  · rintro (hx | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
    · exact h1 hx
    · exact hx
    · exact hx

/-- Two Young diagrams between `ν` and `ν ∪ {h, c}` compare as the sets of those of `h` and `c`
they contain. -/
theorem le_iff_of_mem_Icc (hρ : ρ.cells = insert h (insert c ν.cells)) (hνκ : ν ≤ κ)
    (hκρ : κ ≤ ρ) (hνκ' : ν ≤ κ') (hκ'ρ : κ' ≤ ρ) :
    κ ≤ κ' ↔ (h ∈ κ.cells → h ∈ κ'.cells) ∧ (c ∈ κ.cells → c ∈ κ'.cells) := by
  rw [← YoungDiagram.cells_subset_iff]
  constructor
  · intro hsub
    exact ⟨(hsub ·), (hsub ·)⟩
  · rintro ⟨hh, hc⟩ x hx
    rw [mem_cells_iff_of_mem_Icc hρ hνκ hκρ] at hx
    rw [mem_cells_iff_of_mem_Icc hρ hνκ' hκ'ρ]
    rcases hx with hx | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl ⟨rfl, hh hx⟩)
    · exact Or.inr (Or.inr ⟨rfl, hc hx⟩)

/-- A Young diagram between `ν` and `ν ∪ {h, c}` containing `h` but not `c` is `ν ∪ {h}`. -/
theorem cells_eq_insert_of_mem_Icc (hρ : ρ.cells = insert h (insert c ν.cells)) (hνκ : ν ≤ κ)
    (hκρ : κ ≤ ρ) (hhκ : h ∈ κ.cells) (hcκ : c ∉ κ.cells) : κ.cells = insert h ν.cells := by
  ext x
  rw [mem_cells_iff_of_mem_Icc hρ hνκ hκρ, mem_insert]
  constructor
  · rintro (hx | ⟨rfl, _⟩ | ⟨rfl, hx⟩)
    · exact Or.inr hx
    · exact Or.inl rfl
    · exact absurd hx hcκ
  · rintro (rfl | hx)
    · exact Or.inr (Or.inl ⟨rfl, hhκ⟩)
    · exact Or.inl hx

/-- A Young diagram strictly between `ν` and `ν ∪ {h, c}` in size, in the interval, is `ν ∪ {h}`
or `ν ∪ {c}`. -/
theorem cells_eq_or_eq_of_mem_Icc (hh : h ∉ ν.cells) (hc : c ∉ ν.cells) (hne : h ≠ c)
    (hρ : ρ.cells = insert h (insert c ν.cells)) (hνκ : ν ≤ κ) (hκρ : κ ≤ ρ)
    (hcard : κ.cells.card = ν.cells.card + 1) :
    κ.cells = insert h ν.cells ∨ κ.cells = insert c ν.cells := by
  have hmem := mem_cells_iff_of_mem_Icc hρ hνκ hκρ
  by_cases hhκ : h ∈ κ.cells <;> by_cases hcκ : c ∈ κ.cells
  · exfalso
    have : κ.cells = insert h (insert c ν.cells) := by
      ext x
      rw [hmem]
      simp only [mem_insert]
      tauto
    rw [this, card_insert_of_notMem (by simp [hne, hh]), card_insert_of_notMem hc] at hcard
    omega
  · left
    ext x
    rw [hmem]
    simp only [mem_insert]
    aesop
  · right
    ext x
    rw [hmem]
    simp only [mem_insert]
    aesop
  · exfalso
    have : κ.cells = ν.cells := by
      ext x
      rw [hmem]
      aesop
    rw [this] at hcard
    omega

/-- If the interval `[ν, ν ∪ {h, c}]` of Young's lattice is a product of two `2`-element chains,
then `ν ∪ {h}` and `ν ∪ {c}` are Young diagrams. -/
theorem exists_insert_of_nonempty_orderIso (hρ : ρ.cells = insert h (insert c ν.cells))
    (he : Nonempty (Set.Icc ν ρ ≃o Fin 2 × Fin 2)) :
    (∃ κ : YoungDiagram, κ.cells = insert h ν.cells) ∧
      ∃ κ : YoungDiagram, κ.cells = insert c ν.cells := by
  obtain ⟨e⟩ := he
  by_contra hnot
  -- Without one of `ν ∪ {h}`, `ν ∪ {c}` the interval is a chain, unlike `Fin 2 × Fin 2`.
  have hchain : ∀ x y : Set.Icc ν ρ, x ≤ y ∨ y ≤ x := by
    rintro ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩
    change x ≤ y ∨ y ≤ x
    rw [le_iff_of_mem_Icc hρ hx1 hx2 hy1 hy2, le_iff_of_mem_Icc hρ hy1 hy2 hx1 hx2]
    rw [not_and_or] at hnot
    rcases hnot with hn | hn
    · have key : ∀ z : YoungDiagram, ν ≤ z → z ≤ ρ → h ∈ z.cells → c ∈ z.cells := by
        intro z hz1 hz2 hhz
        by_contra hcz
        exact hn ⟨z, cells_eq_insert_of_mem_Icc hρ hz1 hz2 hhz hcz⟩
      have kx := key x hx1 hx2
      have ky := key y hy1 hy2
      by_cases hhx : h ∈ x.cells <;> by_cases hcx : c ∈ x.cells <;>
        by_cases hhy : h ∈ y.cells <;> by_cases hcy : c ∈ y.cells <;> simp_all
    · have key : ∀ z : YoungDiagram, ν ≤ z → z ≤ ρ → c ∈ z.cells → h ∈ z.cells := by
        intro z hz1 hz2 hcz
        by_contra hhz
        rw [insert_comm] at hρ
        exact hn ⟨z, cells_eq_insert_of_mem_Icc hρ hz1 hz2 hcz hhz⟩
      have kx := key x hx1 hx2
      have ky := key y hy1 hy2
      by_cases hhx : h ∈ x.cells <;> by_cases hcx : c ∈ x.cells <;>
        by_cases hhy : h ∈ y.cells <;> by_cases hcy : c ∈ y.cells <;> simp_all
  rcases hchain (e.symm (0, 1)) (e.symm (1, 0)) with hle | hle <;>
    simpa [Prod.mk_le_mk] using e.symm.le_iff_le.mp hle

/-- If `ν ∪ {h}` and `ν ∪ {c}` are Young diagrams (`h ≠ c` not in `ν`), the interval
`[ν, ν ∪ {h, c}]` of Young's lattice is a product of two `2`-element chains. -/
theorem nonempty_orderIso_of_exists_insert (hh : h ∉ ν.cells) (hc : c ∉ ν.cells) (hne : h ≠ c)
    (hρ : ρ.cells = insert h (insert c ν.cells))
    (hex : (∃ κ : YoungDiagram, κ.cells = insert h ν.cells) ∧
      ∃ κ : YoungDiagram, κ.cells = insert c ν.cells) :
    Nonempty (Set.Icc ν ρ ≃o Fin 2 × Fin 2) := by
  obtain ⟨⟨κh, hκh⟩, ⟨κc, hκc⟩⟩ := hex
  have hle : ∀ {κ κ' : YoungDiagram}, κ.cells ⊆ κ'.cells → κ ≤ κ' :=
    YoungDiagram.cells_subset_iff.mp
  have hνh : ν ≤ κh := hle (by rw [hκh]; exact subset_insert _ _)
  have hνc : ν ≤ κc := hle (by rw [hκc]; exact subset_insert _ _)
  have hhρ : κh ≤ ρ := hle (by rw [hκh, hρ]; exact insert_subset_insert _ (subset_insert _ _))
  have hcρ : κc ≤ ρ := hle (by rw [hκc, hρ]; exact subset_insert _ _)
  have hνρ : ν ≤ ρ := hνh.trans hhρ
  let f : Set.Icc ν ρ → Fin 2 × Fin 2 := fun κ =>
    (if h ∈ κ.1.cells then 1 else 0, if c ∈ κ.1.cells then 1 else 0)
  have hf : ∀ a b, f a ≤ f b ↔ a ≤ b := by
    rintro ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩
    change _ ↔ x ≤ y
    simp only [f, Prod.mk_le_mk]
    rw [le_iff_of_mem_Icc hρ hx1 hx2 hy1 hy2]
    split_ifs <;> simp_all
  have hsurj : Function.Surjective (OrderEmbedding.ofMapLEIff f hf) := by
    rintro ⟨a, b⟩
    have hc' : c ∉ insert h ν.cells := by simp [hne.symm, hc]
    have hh' : h ∉ insert c ν.cells := by simp [hne, hh]
    fin_cases a <;> fin_cases b
    · exact ⟨⟨ν, le_rfl, hνρ⟩, by simp [-YoungDiagram.mem_cells, f, hh, hc]⟩
    · exact ⟨⟨κc, hνc, hcρ⟩, by simp [-YoungDiagram.mem_cells, f, hκc, hh']⟩
    · exact ⟨⟨κh, hνh, hhρ⟩, by simp [-YoungDiagram.mem_cells, f, hκh, hc']⟩
    · exact ⟨⟨ρ, hνρ, le_rfl⟩, by simp [-YoungDiagram.mem_cells, f, hρ]⟩
  exact ⟨RelIso.ofSurjective _ hsurj⟩

/-- The interval `[ν, ν ∪ {h, c}]` of Young's lattice (`h ≠ c` not in `ν`) is a product of two
`2`-element chains if and only if `ν ∪ {h}` and `ν ∪ {c}` are Young diagrams. -/
theorem nonempty_orderIso_iff (hh : h ∉ ν.cells) (hc : c ∉ ν.cells) (hne : h ≠ c)
    (hρ : ρ.cells = insert h (insert c ν.cells)) :
    Nonempty (Set.Icc ν ρ ≃o Fin 2 × Fin 2) ↔
      (∃ κ : YoungDiagram, κ.cells = insert h ν.cells) ∧
        ∃ κ : YoungDiagram, κ.cells = insert c ν.cells :=
  ⟨exists_insert_of_nonempty_orderIso hρ, nonempty_orderIso_of_exists_insert hh hc hne hρ⟩

/-- The conclusion of the local rule from the shape of a rhombus: `ρ = μ ∪ {c}` (`c ∉ μ`),
`ν = μ \ {h}` (`h ∈ μ`), and either `λ = ρ \ {h}`, or `λ = μ` and `h ≤ c`. -/
theorem localRule_of_cells {ν μ' lam' ρ : YoungDiagram} (hc : c ∉ μ'.cells) (hh : h ∈ μ'.cells)
    (hρ : ρ.cells = insert c μ'.cells) (hν : ν.cells = μ'.cells.erase h)
    (hcase : lam'.cells = ρ.cells.erase h ∨ (lam' = μ' ∧ h ≤ c)) :
    ((∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = μ'.cells.card → κ = μ') →
        lam' = μ') ∧
    ((∃ κ : YoungDiagram, ν ≤ κ ∧ κ ≤ ρ ∧ κ.cells.card = μ'.cells.card ∧ κ ≠ μ') →
        lam' ≠ μ' ∧ ν ≤ lam' ∧ lam' ≤ ρ ∧ lam'.cells.card = μ'.cells.card ∧
        ∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = μ'.cells.card → κ ≠ μ' →
          κ = lam') ∧
    (μ' ≠ lam' ↔ Nonempty (Set.Icc ν ρ ≃o Fin 2 × Fin 2)) := by
  have hhν : h ∉ ν.cells := by rw [hν]; exact notMem_erase _ _
  have hcν : c ∉ ν.cells := fun h' => hc (by rw [hν] at h'; exact mem_of_mem_erase h')
  have hne : h ≠ c := fun h' => hc (h' ▸ hh)
  have hμ : μ'.cells = insert h ν.cells := by rw [hν, insert_erase hh]
  have hρ' : ρ.cells = insert h (insert c ν.cells) := by rw [hρ, hμ, insert_comm]
  have hle : ∀ {κ κ' : YoungDiagram}, κ.cells ⊆ κ'.cells → κ ≤ κ' :=
    YoungDiagram.cells_subset_iff.mp
  have hνμ : ν ≤ μ' := hle (by rw [hμ]; exact subset_insert _ _)
  have hμρ : μ' ≤ ρ := hle (by rw [hρ]; exact subset_insert _ _)
  have hcardμ : μ'.cells.card = ν.cells.card + 1 := by rw [hμ, card_insert_of_notMem hhν]
  have hsize : ∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = μ'.cells.card →
      κ = μ' ∨ κ.cells = insert c ν.cells := by
    intro κ h1 h2 h3
    exact (cells_eq_or_eq_of_mem_Icc hhν hcν hne hρ' h1 h2 (h3.trans hcardμ)).imp_left
      fun h4 => YoungDiagram.ext (h4.trans hμ.symm)
  have hiso := nonempty_orderIso_iff hhν hcν hne hρ'
  rcases hcase with hl | ⟨rfl, hhc⟩
  · have hlc : lam'.cells = insert c ν.cells := by
      rw [hl, hρ', erase_insert (by simp [hne, hhν])]
    have hlμ : lam' ≠ μ' := fun e => hc (by rw [← e, hlc]; exact mem_insert_self _ _)
    have hνl : ν ≤ lam' := hle (by rw [hlc]; exact subset_insert _ _)
    have hlρ : lam' ≤ ρ := hle (by rw [hlc, hρ']; exact subset_insert _ _)
    have hcardl : lam'.cells.card = μ'.cells.card := by
      rw [hlc, card_insert_of_notMem hcν, hcardμ]
    refine ⟨fun H => absurd (H lam' hνl hlρ hcardl) hlμ,
      fun _ => ⟨hlμ, hνl, hlρ, hcardl, fun κ h1 h2 h3 h4 => ?_⟩, ?_⟩
    · exact YoungDiagram.ext (((hsize κ h1 h2 h3).resolve_left h4).trans hlc.symm)
    · rw [hiso]
      exact iff_of_true (Ne.symm hlμ) ⟨⟨μ', hμ⟩, ⟨lam', hlc⟩⟩
  · have hno : ¬ ∃ κ : YoungDiagram, κ.cells = insert c ν.cells := by
      rintro ⟨κ, hκ⟩
      have hcκ : c ∈ (κ.cells : Set (ℕ × ℕ)) := by simp [-YoungDiagram.mem_cells, hκ]
      have := κ.isLowerSet hhc hcκ
      rw [mem_coe, hκ, mem_insert] at this
      exact this.elim hne hhν
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · rintro ⟨κ, h1, h2, h3, h4⟩
      rcases hsize κ h1 h2 h3 with h5 | h5
      · exact absurd h5 h4
      · exact absurd ⟨κ, h5⟩ hno
    · rw [hiso]
      simp only [ne_eq, not_true_eq_false, false_iff, not_and]
      exact fun _ => hno

end YoungLattice

/-! ### One slide of the growth diagram -/

section Slide

/-- The partial tableau of the entries `< i` keeps the entries of its cells. -/
theorem restrictEntries_zero_entry {F : SkewFilling} {i : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ (F.restrictEntries 0 i).cells) : (F.restrictEntries 0 i).entry x = F.entry x := by
  simp only [restrictEntries, mk'] at hx ⊢
  exact if_pos hx

/-- The partial tableau of the entries `< i` has its cells among those of the tableau. -/
theorem restrictEntries_zero_cells_subset (F : SkewFilling) (i : ℕ) :
    (F.restrictEntries 0 i).cells ⊆ F.cells := fun x hx => by
  rw [restrictEntries_zero_cells] at hx
  exact (mem_filter.mp hx).1

/-- The partial tableau of the entries `< i` of a filling with distinct entries has distinct
entries. -/
theorem injOn_restrictEntries_zero {F : SkewFilling} (hF : Set.InjOn F.entry F.cells) (i : ℕ) :
    Set.InjOn (F.restrictEntries 0 i).entry (F.restrictEntries 0 i).cells := by
  intro x hx y hy hxy
  rw [restrictEntries_zero_entry hx, restrictEntries_zero_entry hy] at hxy
  exact hF (restrictEntries_zero_cells_subset F i hx) (restrictEntries_zero_cells_subset F i hy) hxy

/-- In a filling with distinct entries, the cells of the entries `< j + 1` are those of the
entries `< j` and the cell `c` of the entry `j`. -/
theorem filter_entry_lt_succ_eq_insert {F : SkewFilling} (hF : Set.InjOn F.entry F.cells)
    {c : ℕ × ℕ} (hcF : c ∈ F.cells) {j : ℕ} (hcj : F.entry c = j) :
    (F.cells.filter fun x => F.entry x < j + 1) =
      insert c (F.cells.filter fun x => F.entry x < j) := by
  ext x
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨hx, hxj⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hxj with hxj | hxj
    · exact Or.inr ⟨hx, hxj⟩
    · exact Or.inl (hF hx hcF (hxj.trans hcj.symm))
  · rintro (rfl | ⟨hx, hxj⟩)
    · exact ⟨hcF, by omega⟩
    · exact ⟨hx, by omega⟩

/-- The cells of the entries `< i` after a slide into `b` are those of `F_{<i}` and `b`, but the
end of the path of the slide of `F_{<i}`, which is one of them. -/
theorem filter_jdtSlide_eq_erase {F : SkewFilling} {b : ℕ × ℕ} {i r : ℕ} {p : ℕ → ℕ × ℕ}
    (hsl : (jdtSlide F b).restrictEntries 0 i = jdtSlide (F.restrictEntries 0 i) b)
    (hp0 : p 0 = b) (hpc : ∀ k, 1 ≤ k → k ≤ r → p k ∈ (F.restrictEntries 0 i).cells)
    (hhole : slideHole (F.restrictEntries 0 i) b = p r)
    (hcells : (jdtSlide (F.restrictEntries 0 i) b).cells =
      (insert b (F.restrictEntries 0 i).cells).erase (p r)) :
    ((jdtSlide F b).cells.filter fun x => (jdtSlide F b).entry x < i) =
        (insert b (F.cells.filter fun x => F.entry x < i)).erase
          (slideHole (F.restrictEntries 0 i) b) ∧
      slideHole (F.restrictEntries 0 i) b ∈ insert b (F.cells.filter fun x => F.entry x < i) := by
  rw [← restrictEntries_zero_cells, hsl, hcells, restrictEntries_zero_cells, hhole]
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [hp0]
    exact mem_insert_self _ _
  · exact mem_insert_of_mem (by rw [← restrictEntries_zero_cells]; exact hpc r hr le_rfl)

/-- If the path of the slide of the entries `< j + 1` of `F` into `b` ends at the cell `c` of the
entry `j`, it passes through the end of the path of the slide of the entries `< j`, so that end
lies weakly above and to the left of `c`. -/
theorem slideHole_le_of_path_end {F : SkewFilling} (hF : Set.InjOn F.entry F.cells)
    {b c : ℕ × ℕ} {j r : ℕ} {p : ℕ → ℕ × ℕ} (hbF : b ∉ F.cells) (hcF : c ∈ F.cells)
    (hcj : F.entry c = j)
    (hsl : (jdtSlide F b).restrictEntries 0 (j + 1) = jdtSlide (F.restrictEntries 0 (j + 1)) b)
    (hfilter : ((jdtSlide F b).cells.filter fun x => (jdtSlide F b).entry x < j) =
      (insert b (F.cells.filter fun x => F.entry x < j)).erase
        (slideHole (F.restrictEntries 0 j) b))
    (hp0 : p 0 = b) (hpc : ∀ k, 1 ≤ k → k ≤ r → p k ∈ (F.restrictEntries 0 (j + 1)).cells)
    (hstep : ∀ k < r, p (k + 1) = ((p k).1, (p k).2 + 1) ∨ p (k + 1) = ((p k).1 + 1, (p k).2))
    (hcells : (jdtSlide (F.restrictEntries 0 (j + 1)) b).cells =
      (insert b (F.restrictEntries 0 (j + 1)).cells).erase (p r))
    (hentry : ∀ k < r, (jdtSlide (F.restrictEntries 0 (j + 1)) b).entry (p k) =
      (F.restrictEntries 0 (j + 1)).entry (p (k + 1)))
    (hpr : p r = c) :
    slideHole (F.restrictEntries 0 j) b ≤ c := by
  have hcG : c ∈ (F.restrictEntries 0 (j + 1)).cells := by
    rw [restrictEntries_zero_cells, mem_filter]
    exact ⟨hcF, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := by
    rcases r with _ | s
    · exact absurd (hp0 ▸ hpr ▸ hcF) hbF
    · exact ⟨s, rfl⟩
  have hps : p s ≤ c ∧ p s ≠ c := by
    rw [← hpr]
    rcases hstep s (Nat.lt_succ_self s) with h1 | h1 <;> rw [h1] <;>
      refine ⟨⟨by simp, by simp⟩, fun h2 => ?_⟩ <;> rw [Prod.ext_iff] at h2 <;> simp at h2
  have hpsG : p s ∈ insert b (F.restrictEntries 0 (j + 1)).cells := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [hp0]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (hpc s hs (Nat.le_succ s))
  have hpsJ : p s ∈ (jdtSlide (F.restrictEntries 0 (j + 1)) b).cells := by
    rw [hcells, hpr]
    exact mem_erase.mpr ⟨hps.2, hpsG⟩
  have hpsE : (jdtSlide (F.restrictEntries 0 (j + 1)) b).entry (p s) = j := by
    rw [hentry s (Nat.lt_succ_self s), hpr, restrictEntries_zero_entry hcG, hcj]
  rw [← hsl] at hpsJ hpsE
  rw [restrictEntries_zero_entry hpsJ] at hpsE
  have hnot : p s ∉ (jdtSlide F b).cells.filter fun x => (jdtSlide F b).entry x < j := by
    rw [mem_filter, hpsE]
    exact fun h1 => lt_irrefl _ h1.2
  rw [hfilter, mem_erase, not_and_or, not_not] at hnot
  have hpsA : p s ∈ insert b (F.cells.filter fun x => F.entry x < j) := by
    rw [restrictEntries_zero_cells, filter_entry_lt_succ_eq_insert hF hcF hcj, insert_comm] at hpsG
    exact (mem_insert.mp hpsG).resolve_left hps.2
  rcases hnot with h1 | h1
  · rw [← h1]
    exact hps.1
  · exact absurd hpsA h1

/-- Removing `b ∈ M` from `M` and the end `x` of a path starting at `b` from `{b} ∪ D` (`D`
disjoint from `M`) is removing `x` from `M ∪ D`. -/
theorem erase_union_erase_insert {α : Type*} [DecidableEq α] {M D : Finset α} {b x : α}
    (hb : b ∈ M) (hx : x ∈ insert b D) (hD : Disjoint D M) :
    M.erase b ∪ (insert b D).erase x = (M ∪ D).erase x := by
  have hxM : x ∈ M → x = b := fun hxM =>
    (mem_insert.mp hx).resolve_right fun h => disjoint_left.mp hD h hxM
  ext y
  simp only [mem_union, mem_erase, mem_insert]
  constructor
  · rintro (⟨hyb, hyM⟩ | ⟨hyx, rfl | hyD⟩)
    · exact ⟨fun hyx => hyb (hyx ▸ hxM (hyx ▸ hyM)), Or.inl hyM⟩
    · exact ⟨hyx, Or.inl hb⟩
    · exact ⟨hyx, Or.inr hyD⟩
  · rintro ⟨hyx, hyM | hyD⟩
    · by_cases hyb : y = b
      · exact Or.inr ⟨hyx, Or.inl hyb⟩
      · exact Or.inl ⟨hyb, hyM⟩
    · exact Or.inr ⟨hyx, Or.inr hyD⟩

/-- If removing `h` from `N` gives a subset of `{c} ∪ N` with `h'` removed, where `h'` is a box of
`{c} ∪ N`, then `h'` is `h` or `c`. -/
theorem eq_or_eq_of_erase_subset_erase {α : Type*} [DecidableEq α] {N : Finset α} {h h' c : α}
    (hh' : h' ∈ insert c N) (hsub : N.erase h ⊆ (insert c N).erase h') : h' = h ∨ h' = c := by
  by_contra! hne
  exact notMem_erase _ _ (hsub (mem_erase.mpr ⟨hne.1, (mem_insert.mp hh').resolve_left hne.2⟩))

/-- The local rule for one rhombus, in terms of the tableau `F` before the slide, the inner shape
`M` (a lower set disjoint from the cells of `F`), the box `b ∈ M` of the slide and an entry `j` of
`F`: the vertices are `ν = (M \ {b}) ∪ jdt_b(F)_{<j}`, `μ = M ∪ F_{<j}`,
`λ = (M \ {b}) ∪ jdt_b(F)_{<j+1}` and `ρ = M ∪ F_{<j+1}`. -/
theorem localRule_of_slide {F : SkewFilling} (hF : F.IsTableau) {M : Finset (ℕ × ℕ)}
    (hMlow : IsLowerSet (M : Set (ℕ × ℕ))) (hdisj : Disjoint F.cells M) {b : ℕ × ℕ}
    (hbM : b ∈ M) {j : ℕ} (hj : ∃ c ∈ F.cells, F.entry c = j) (ν μ' lam' ρ : YoungDiagram)
    (hν : ν.cells = M.erase b ∪ (jdtSlide F b).cells.filter fun x => (jdtSlide F b).entry x < j)
    (hμ : μ'.cells = M ∪ F.cells.filter fun x => F.entry x < j)
    (hlam : lam'.cells =
      M.erase b ∪ (jdtSlide F b).cells.filter fun x => (jdtSlide F b).entry x < j + 1)
    (hρ : ρ.cells = M ∪ F.cells.filter fun x => F.entry x < j + 1) :
    ((∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = μ'.cells.card → κ = μ') →
        lam' = μ') ∧
    ((∃ κ : YoungDiagram, ν ≤ κ ∧ κ ≤ ρ ∧ κ.cells.card = μ'.cells.card ∧ κ ≠ μ') →
        lam' ≠ μ' ∧ ν ≤ lam' ∧ lam' ≤ ρ ∧ lam'.cells.card = μ'.cells.card ∧
        ∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = μ'.cells.card → κ ≠ μ' →
          κ = lam') ∧
    (μ' ≠ lam' ↔ Nonempty (Set.Icc ν ρ ≃o Fin 2 × Fin 2)) := by
  -- The box `b` is not a cell of `F`, and neither are the boxes to its left and above it.
  have hbF : b ∉ F.cells := fun h => disjoint_left.mp hdisj h hbM
  have hleft : 0 < b.2 → (b.1, b.2 - 1) ∉ F.cells := fun _ h =>
    disjoint_left.mp hdisj h (hMlow (show (b.1, b.2 - 1) ≤ b from ⟨le_rfl, Nat.sub_le _ _⟩) hbM)
  have habove : 0 < b.1 → (b.1 - 1, b.2) ∉ F.cells := fun _ h =>
    disjoint_left.mp hdisj h (hMlow (show (b.1 - 1, b.2) ≤ b from ⟨Nat.sub_le _ _, le_rfl⟩) hbM)
  -- The same holds for the partial tableaux `F_{<i}`, which have distinct entries.
  have hsub := restrictEntries_zero_cells_subset F
  have hpath := fun i => exists_jdtSlide_path (injOn_restrictEntries_zero hF.injOn i)
    (fun h => hbF (hsub i h)) (fun h h' => hleft h (hsub i h')) (fun h h' => habove h (hsub i h'))
  -- Step 1: the cells of `jdt_b(F)_{<i}` are those of `F_{<i}` and `b`, but the end of the path.
  have step1 : ∀ i, ((jdtSlide F b).cells.filter fun x => (jdtSlide F b).entry x < i) =
        (insert b (F.cells.filter fun x => F.entry x < i)).erase
          (slideHole (F.restrictEntries 0 i) b) ∧
      slideHole (F.restrictEntries 0 i) b ∈ insert b (F.cells.filter fun x => F.entry x < i) := by
    intro i
    obtain ⟨r, p, hp0, hpc, -, -, -, hhole, hcells, -⟩ := hpath i
    exact filter_jdtSlide_eq_erase (restrictEntries_jdtSlide hF hbF hleft habove i) hp0 hpc hhole
      hcells
  -- Step 2: the cell `c` of the entry `j`.
  obtain ⟨c, hcF, hcj⟩ := hj
  have hCsucc := filter_entry_lt_succ_eq_insert hF.injOn hcF hcj
  have hcμ : c ∉ μ'.cells := by
    rw [hμ, mem_union, mem_filter, not_or]
    exact ⟨disjoint_left.mp hdisj hcF, fun h => by omega⟩
  have hρc : ρ.cells = insert c μ'.cells := by rw [hρ, hμ, hCsucc, union_insert]
  set h := slideHole (F.restrictEntries 0 j) b
  set h' := slideHole (F.restrictEntries 0 (j + 1)) b with hh'def
  have hdisj' : ∀ i, Disjoint (F.cells.filter fun x => F.entry x < i) M :=
    fun i => disjoint_of_subset_left (filter_subset _ _) hdisj
  have hhμ : h ∈ μ'.cells := by
    rw [hμ]
    exact insert_subset (mem_union_left _ hbM) subset_union_right (step1 j).2
  have hνc : ν.cells = μ'.cells.erase h := by
    rw [hν, (step1 j).1, erase_union_erase_insert hbM (step1 j).2 (hdisj' j), hμ]
  have hlc : lam'.cells = ρ.cells.erase h' := by
    rw [hlam, (step1 (j + 1)).1, erase_union_erase_insert hbM (step1 (j + 1)).2 (hdisj' _), hρ]
  -- Step 3: the end `h'` of the path for `F_{<j+1}` is `h` or `c`.
  have hh'ρ : h' ∈ ρ.cells := by
    rw [hρ]
    exact insert_subset (mem_union_left _ hbM) subset_union_right (step1 (j + 1)).2
  have hνl : ν.cells ⊆ lam'.cells := by
    rw [hν, hlam]
    exact union_subset_union_right (monotone_filter_right _ fun x hx => by omega)
  have hh'hc : h' = h ∨ h' = c := by
    rw [hρc] at hh'ρ
    rw [hνc, hlc, hρc] at hνl
    exact eq_or_eq_of_erase_subset_erase hh'ρ hνl
  refine localRule_of_cells hcμ hhμ hρc hνc ?_
  rcases hh'hc with hh' | hh'
  · exact Or.inl (hh' ▸ hlc)
  -- Step 4: if the path for `F_{<j+1}` ends at `c`, it reaches `c` from `h`, so `h ≤ c`.
  refine Or.inr ⟨YoungDiagram.ext (by rw [hlc, hh', hρc, erase_insert hcμ]), ?_⟩
  obtain ⟨r, p, hp0, hpc, hstep, -, -, hhole, hcells, hentry, -⟩ := hpath (j + 1)
  exact slideHole_le_of_path_end hF.injOn hbF hcF hcj
    (restrictEntries_jdtSlide hF hbF hleft habove (j + 1)) (step1 j).1 hp0 hpc
    (fun k hk => (hstep k hk).1) hcells hentry (by rw [← hhole, ← hh'def, hh'])

end Slide

/-! ### The growth diagram -/

section Growth

/-- The local rule of jeu de taquin growth (Proposition A1.2.7, (A1.136)): in a rhombus of a
jeu de taquin growth diagram with `ρ` on top, `μ` on the left, `λ` on the right and `ν` at the
bottom (here `ν = (k + 1, j)`, `μ' = (k, j)`, `lam' = (k + 1, j + 1)`, `ρ = (k, j + 1)`), `λ` is
determined by `ν`, `μ` and `ρ`: if `μ` is the only shape of its size containing `ν` and
contained in `ρ`, then `λ = μ`; otherwise there is a unique such shape different from `μ`, and it
is `λ`. In other words, `μ ≠ λ` if and only if the interval `[ν, ρ]` of Young's lattice is
isomorphic to a product of two `2`-element chains. -/
@[enumerative_combinatorics "prop_7A1_2_7"]
theorem jdtGrowth_localRule {lam mu : YoungDiagram} (T : SkewStandardYoungTableau lam mu)
    {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs) {k j : ℕ} (hk : k < bs.length)
    (hj : j < (lam.cells \ mu.cells).card) (ν μ' lam' ρ : YoungDiagram)
    (hν : ν.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) j)
    (hμ : μ'.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j)
    (hlam : lam'.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) (j + 1))
    (hρ : ρ.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs k (j + 1)) :
    ((∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = μ'.cells.card → κ = μ') →
        lam' = μ') ∧
    ((∃ κ : YoungDiagram, ν ≤ κ ∧ κ ≤ ρ ∧ κ.cells.card = μ'.cells.card ∧ κ ≠ μ') →
        lam' ≠ μ' ∧ ν ≤ lam' ∧ lam' ≤ ρ ∧ lam'.cells.card = μ'.cells.card ∧
        ∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = μ'.cells.card → κ ≠ μ' →
          κ = lam') ∧
    (μ' ≠ lam' ↔ Nonempty (Set.Icc ν ρ ≃o Fin 2 × Fin 2)) := by
  obtain ⟨hstd, hcard, hdisj, -⟩ := slideSeq_isStandard T hbs hk.le
  obtain ⟨hbM, -⟩ := hbs k hk
  have hj' : ∃ c ∈ (slideSeq (ofSkewSSYT T.1) bs k).cells,
      (slideSeq (ofSkewSSYT T.1) bs k).entry c = j := by
    have : j ∈ (slideSeq (ofSkewSSYT T.1) bs k).cells.image
        (slideSeq (ofSkewSSYT T.1) bs k).entry := by
      rw [hstd.2, hcard]
      exact mem_range.mpr hj
    exact mem_image.mp this
  have hG : ∀ i, jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) i =
      (mu.cells \ (bs.take k).toFinset).erase bs[k] ∪
        (jdtSlide (slideSeq (ofSkewSSYT T.1) bs k) bs[k]).cells.filter fun x =>
          (jdtSlide (slideSeq (ofSkewSSYT T.1) bs k) bs[k]).entry x < i := by
    intro i
    rw [jdtGrowth, slideSeq_succ _ hk, sdiff_take_succ _ hk]
  exact localRule_of_slide hstd.1
    (isLowerSet_sdiff_take hbs hk.le) hdisj hbM hj' ν μ' lam' ρ (hν.trans (hG j)) hμ
    (hlam.trans (hG (j + 1))) hρ

end Growth

end

end EnumerativeCombinatorics
