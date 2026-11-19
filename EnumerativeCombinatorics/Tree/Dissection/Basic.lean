/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic
public import EnumerativeCombinatorics.Tree.PlaneForestWord

/-!
# The plane tree of a dissection: definitions and basic facts (p. 170)

The objects behind the map `τ(D, e₀)` of Stanley, *Enumerative Combinatorics* Vol. 2, p. 170, in
the chord model of `EnumerativeCombinatorics.Definitions` (vertices `0, …, m`, root edge
`(0, m)`), and their first properties: vertices and type of the path extension `⟨ω⟩^[r]`, the
vertices visible from a chord, the decomposition of the chords below a chord, and the endpoints
of plane trees.

## Main definitions

* `visibleVertices D c`: the vertices counted by `regionSides D c`;
* `chordsBelow D c`: `c`, the chords of `D` below `c` and the polygon edges below `c`;
* `dissectionTree D μ c`: the plane tree `τ_{D,μ}(c)`.

## Main results

* `numVertices_iterate_node`, `typeCount_iterate_node`: vertices and type of `⟨ω⟩^[r]`.
* `left_mem_visibleVertices_and_right_mem`, `mem_of_consecutive_mem_visibleVertices`,
  `three_le_regionSides`, `chordsBelow_decomposition`: the region below a chord.
* `PlaneTree.one_le_typeCount_zero`, `PlaneTree.eq_iterate_of_typeCount_zero_eq_one`: endpoints
  of plane trees.

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

open scoped Classical in
/-- The vertices visible from the chord `c` in `D` (Definition of `regionSides`, p. 169): the
`v ∈ [c.1, c.2]` not strictly inside a chord `d ≠ c` of `D` lying below `c`. By definition
`regionSides D c = (visibleVertices D c).card`. -/
noncomputable def visibleVertices (D : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Finset ℕ :=
  (Finset.Icc c.1 c.2).filter fun v =>
    ¬ ∃ d ∈ D, d ≠ c ∧ c.1 ≤ d.1 ∧ d.2 ≤ c.2 ∧ d.1 < v ∧ v < d.2

/-- The chords at or below `c = (a, b)` (p. 170): the pairs `d` with `a ≤ d.1 < d.2 ≤ b` that are
`c` itself, members of `D`, or polygon edges `(i, i + 1)`. -/
@[enumerative_combinatorics "def_6_2_p170_chords_below"]
def chordsBelow (D : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc c.1 c.2 ×ˢ Finset.Icc c.1 c.2).filter fun d =>
    d.1 < d.2 ∧ (d = c ∨ d ∈ D ∨ d.2 = d.1 + 1)

/-- The plane tree `τ_{D,μ}(c)` of a dissection (p. 170), by recursion on `c.2 - c.1`: with
`v₀ < ⋯ < v_k` the vertices visible from `c`, `u = ⟨⟩` if `k ≤ 1` and
`u = ⟨τ(v₀, v₁), …, τ(v_{k-1}, v_k)⟩` otherwise, and `τ_{D,μ}(c) = ⟨u⟩^[μ c]`. (The guard
`p.2 - p.1 < c.2 - c.1` holds for every consecutive pair when `k ≥ 2`; it only makes the recursion
structurally well founded.) -/
@[enumerative_combinatorics "def_6_2_p170_tree_of_dissection"]
noncomputable def dissectionTree (D : Finset (ℕ × ℕ)) (μ : ℕ × ℕ →₀ ℕ) (c : ℕ × ℕ) :
    PlaneTree :=
  (fun t => PlaneTree.node [t])^[μ c]
    (if ((visibleVertices D c).sort (· ≤ ·)).length ≤ 2 then PlaneTree.node []
    else PlaneTree.node
      ((((visibleVertices D c).sort (· ≤ ·)).zip ((visibleVertices D c).sort (· ≤ ·)).tail).map
        fun p => if p.2 - p.1 < c.2 - c.1 then dissectionTree D μ p else PlaneTree.node []))
termination_by c.2 - c.1
decreasing_by all_goals assumption

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-! ### The path extension `⟨ω⟩^[r]` -/

/-- The number of vertices of `⟨ω⟩^[r]` (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_iterate_node_vertices"]
theorem numVertices_iterate_node (ω : PlaneTree) (r : ℕ) :
    ((fun t => PlaneTree.node [t])^[r] ω).numVertices = ω.numVertices + r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    simp only [PlaneTree.numVertices, PlaneTree.forestNumVertices] at ih ⊢
    omega

/-- The type of `⟨ω⟩^[r]` (p. 170): the `r` new vertices all have degree `1`. -/
@[enumerative_combinatorics "lem_6_2_p170_iterate_node_type"]
theorem typeCount_iterate_node (ω : PlaneTree) (r i : ℕ) :
    ((fun t => PlaneTree.node [t])^[r] ω).typeCount i = ω.typeCount i + if i = 1 then r else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    simp only [PlaneTree.typeCount, PlaneTree.forestTypeCount, List.length_singleton] at ih ⊢
    rw [ih]
    split_ifs <;> omega

/-! ### Visible vertices -/

/-- Membership in `visibleVertices D (a, b)`, unfolded. -/
theorem mem_visibleVertices_iff {D : Finset (ℕ × ℕ)} {a b v : ℕ} :
    v ∈ visibleVertices D (a, b) ↔
      a ≤ v ∧ v ≤ b ∧ ∀ d ∈ D, d ≠ (a, b) → a ≤ d.1 → d.2 ≤ b → d.1 < v → d.2 ≤ v := by
  simp only [visibleVertices, Finset.mem_filter, Finset.mem_Icc, not_exists, not_and, not_lt,
    and_assoc]

/-- The ends of a chord are visible (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_ends_visible"]
theorem left_mem_visibleVertices_and_right_mem (D : Finset (ℕ × ℕ)) {a b : ℕ} (hab : a ≤ b) :
    a ∈ visibleVertices D (a, b) ∧ b ∈ visibleVertices D (a, b) := by
  refine ⟨mem_visibleVertices_iff.2 ⟨le_rfl, hab, ?_⟩, mem_visibleVertices_iff.2 ⟨hab, le_rfl, ?_⟩⟩
  · intro d _ _ ha _ hlt
    omega
  · intro d _ _ _ hb _
    omega

/-- A vertex of `[a, b]` that is not visible from `(a, b)` lies strictly inside an admissible
chord. -/
theorem exists_of_not_mem_visibleVertices {D : Finset (ℕ × ℕ)} {a b x : ℕ} (hax : a ≤ x)
    (hxb : x ≤ b) (hx : x ∉ visibleVertices D (a, b)) :
    ∃ d ∈ D, d ≠ (a, b) ∧ a ≤ d.1 ∧ d.2 ≤ b ∧ d.1 < x ∧ x < d.2 := by
  rw [mem_visibleVertices_iff] at hx
  by_contra h
  push Not at h
  exact hx ⟨hax, hxb, h⟩

/-- Consecutive visible vertices at distance at least `2` span a chord of `D` (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_consecutive_visible"]
theorem mem_of_consecutive_mem_visibleVertices {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) {a b v w : ℕ} (hab : a < b)
    (hv : v ∈ visibleVertices D (a, b)) (hw : w ∈ visibleVertices D (a, b)) (hvw : v + 2 ≤ w)
    (hgap : ∀ u ∈ visibleVertices D (a, b), ¬ (v < u ∧ u < w)) :
    (v, w) ∈ D ∧ (v, w) ≠ (a, b) := by
  obtain ⟨hav, hvb, hvn⟩ := mem_visibleVertices_iff.1 hv
  obtain ⟨haw, hwb, hwn⟩ := mem_visibleVertices_iff.1 hw
  have hx : v + 1 ∉ visibleVertices D (a, b) := fun h => hgap _ h ⟨by omega, by omega⟩
  obtain ⟨d₀, hd₀, hne₀, ha₀, hb₀, hl₀, hr₀⟩ :=
    exists_of_not_mem_visibleVertices (by omega) (by omega) hx
  have _ := hab
  set H := D.filter fun d => d ≠ (a, b) ∧ a ≤ d.1 ∧ d.2 ≤ b ∧ d.1 < v + 1 ∧ v + 1 < d.2
  have hHne : H.Nonempty := ⟨d₀, Finset.mem_filter.2 ⟨hd₀, hne₀, ha₀, hb₀, hl₀, hr₀⟩⟩
  obtain ⟨d, hdH, hmax⟩ := H.exists_max_image Prod.snd hHne
  obtain ⟨hd, hne, ha, hb, hl, hr⟩ := Finset.mem_filter.1 hdH
  have h1 : d.1 = v := by
    by_contra h
    have := hvn d hd hne ha hb (by omega)
    omega
  have h2 : d.2 ≤ w := by
    by_contra h
    have := hwn d hd hne ha hb (by omega)
    omega
  have h3 : d.2 = w := by
    by_contra h
    have hq : d.2 ∉ visibleVertices D (a, b) := fun hq => hgap _ hq ⟨by omega, by omega⟩
    obtain ⟨d', hd', hne', ha', hb', hl', hr'⟩ :=
      exists_of_not_mem_visibleVertices (by omega) (by omega) hq
    rcases lt_trichotomy d'.1 v with hlt | heq | hgt
    · have := hvn d' hd' hne' ha' hb' hlt
      omega
    · have := hmax d' (Finset.mem_filter.2 ⟨hd', hne', ha', hb', by omega, by omega⟩)
      omega
    · exact hD d hd d' hd' ⟨by omega, hl', hr'⟩
  obtain rfl : d = (v, w) := Prod.ext h1 h3
  exact ⟨hd, hne⟩

/-- A chord of length at least `2` has at least three visible vertices (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_region_sides_ge_three"]
theorem three_le_regionSides {D : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    {a b : ℕ} (hab : a + 2 ≤ b) : 3 ≤ regionSides D (a, b) := by
  obtain ⟨ha, hb⟩ := left_mem_visibleVertices_and_right_mem D (a := a) (b := b) (by omega)
  obtain ⟨u, hu, hau, hub⟩ : ∃ u ∈ visibleVertices D (a, b), a < u ∧ u < b := by
    by_contra h
    push Not at h
    exact (mem_of_consecutive_mem_visibleVertices hD (by omega) ha hb hab
      fun u hu h' => absurd (h u hu h'.1) (not_le.2 h'.2)).2 rfl
  change 3 ≤ (visibleVertices D (a, b)).card
  exact Finset.two_lt_card.2 ⟨a, ha, u, hu, b, hb, by omega, by omega, by omega⟩

/-! ### The chords below a chord -/

/-- Membership in `chordsBelow D c`, unfolded. -/
theorem mem_chordsBelow_iff {D : Finset (ℕ × ℕ)} {c d : ℕ × ℕ} :
    d ∈ chordsBelow D c ↔
      c.1 ≤ d.1 ∧ d.2 ≤ c.2 ∧ d.1 < d.2 ∧ (d = c ∨ d ∈ D ∨ d.2 = d.1 + 1) := by
  simp only [chordsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, _, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, by omega⟩, by omega, h2⟩, h3, h4⟩

/-- A pair lies in `l.zip l.tail` if and only if it consists of two consecutive entries of `l`. -/
theorem mem_zip_tail_iff {l : List ℕ} {p : ℕ × ℕ} :
    p ∈ l.zip l.tail ↔ ∃ i, ∃ h : i + 1 < l.length, p = (l[i], l[i + 1]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zip, List.length_tail] at hi
    exact ⟨i, by omega, by simp [List.getElem_zip, List.getElem_tail]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp only [List.length_zip, List.length_tail]; omega,
      by simp [List.getElem_zip, List.getElem_tail]⟩

section SortedVisibleVertices

variable {D : Finset (ℕ × ℕ)} {a b : ℕ} {l : List ℕ}
  (hl : l = (visibleVertices D (a, b)).sort (· ≤ ·))

include hl

/-- The entries of the sorted list of vertices visible from `(a, b)` are the visible vertices. -/
theorem mem_sort_visibleVertices_iff {x : ℕ} : x ∈ l ↔ x ∈ visibleVertices D (a, b) := by
  rw [hl, Finset.mem_sort]

/-- The entries of the sorted list of vertices visible from `(a, b)` lie in `[a, b]`. -/
theorem bounds_getElem_sort_visibleVertices {i : ℕ} (h : i < l.length) :
    a ≤ l[i] ∧ l[i] ≤ b := by
  obtain ⟨h1, h2, _⟩ :=
    mem_visibleVertices_iff.1 ((mem_sort_visibleVertices_iff hl).1 (List.getElem_mem h))
  exact ⟨h1, h2⟩

/-- The first vertex visible from `(a, b)` is `a`. -/
theorem getElem_zero_sort_visibleVertices (hab : a ≤ b) (h : 0 < l.length) : l[0] = a := by
  have hs : l.SortedLT := hl ▸ Finset.sortedLT_sort _
  obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.1
    ((mem_sort_visibleVertices_iff hl).2 (left_mem_visibleVertices_and_right_mem D hab).1)
  have := (hs.getElem_le_getElem_iff (hi := h) (hj := hj)).2 (Nat.zero_le j)
  have := (bounds_getElem_sort_visibleVertices hl h).1
  omega

/-- The last vertex visible from `(a, b)` is `b`. -/
theorem getElem_length_sub_one_sort_visibleVertices (hab : a ≤ b) (h : 0 < l.length) :
    l[l.length - 1]'(by omega) = b := by
  have hs : l.SortedLT := hl ▸ Finset.sortedLT_sort _
  obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.1
    ((mem_sort_visibleVertices_iff hl).2 (left_mem_visibleVertices_and_right_mem D hab).2)
  have := (hs.getElem_le_getElem_iff (hi := hj) (hj := (by omega : l.length - 1 < l.length))).2
    (by omega)
  have := (bounds_getElem_sort_visibleVertices hl (by omega : l.length - 1 < l.length)).2
  omega

/-- For a noncrossing set of chords `D`, two consecutive vertices visible from `(a, b)` at
distance at least two form a chord of `D`. -/
theorem mem_of_consecutive_sort_visibleVertices (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    (hab : a < b) {i : ℕ} (h : i + 1 < l.length) (h2 : l[i] + 2 ≤ l[i + 1]) :
    (l[i], l[i + 1]) ∈ D := by
  have hs : l.SortedLT := hl ▸ Finset.sortedLT_sort _
  refine (mem_of_consecutive_mem_visibleVertices hD hab
    ((mem_sort_visibleVertices_iff hl).1 (List.getElem_mem _))
    ((mem_sort_visibleVertices_iff hl).1 (List.getElem_mem _)) h2 ?_).1
  rintro u hu ⟨h1, h2⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ((mem_sort_visibleVertices_iff hl).2 hu)
  have := (hs.getElem_lt_getElem_iff).1 h1
  have := (hs.getElem_lt_getElem_iff).1 h2
  omega

/-- For a noncrossing set of chords `D` and `a + 2 ≤ b`, at least three vertices are visible
from `(a, b)`. -/
theorem three_le_length_sort_visibleVertices (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    (hab : a + 2 ≤ b) : 3 ≤ l.length := by
  rw [hl, Finset.length_sort]
  exact three_le_regionSides hD hab

/-- For a noncrossing set of chords `D` and `a + 2 ≤ b`, every chord below `(a, b)` other than
`(a, b)` lies below a pair of consecutive vertices visible from `(a, b)`. -/
theorem exists_mem_zip_tail_of_mem_chordsBelow (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    (hab : a + 2 ≤ b) {d : ℕ × ℕ} (hd : d ∈ chordsBelow D (a, b)) (hdc : d ≠ (a, b)) :
    ∃ p ∈ l.zip l.tail, d ∈ chordsBelow D p := by
  have hlen := three_le_length_sort_visibleVertices hl hD hab
  obtain ⟨hd1, hd2, hd12, hdD⟩ := mem_chordsBelow_iff.1 hd
  simp only at hd1 hd2
  have hdD := hdD.resolve_left hdc
  have hP : ∃ i, ∃ h : i < l.length, d.1 < l[i] :=
    ⟨l.length - 1, by omega, by
      rw [getElem_length_sub_one_sort_visibleVertices hl (by omega) (by omega)]; omega⟩
  classical
  obtain ⟨hi, hlt⟩ := Nat.find_spec hP
  have hne0 : Nat.find hP ≠ 0 := by
    intro h0'
    have : l[Nat.find hP] = l[0] := by simp only [h0']
    rw [this, getElem_zero_sort_visibleVertices hl (by omega) (by omega)] at hlt
    omega
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hP = j + 1 := ⟨Nat.find hP - 1, by omega⟩
  have hmin := Nat.find_min hP (by omega : j < Nat.find hP)
  push Not at hmin
  have hjl : l[j]'(by omega) ≤ d.1 := hmin (by omega)
  have hil : d.2 ≤ l[j + 1]'(by omega) := by
    have hlt' : d.1 < l[j + 1]'(by omega) := by simpa only [hj] using hlt
    rcases hdD with h | h
    · exact (mem_visibleVertices_iff.1 ((mem_sort_visibleVertices_iff hl).1
        (List.getElem_mem _))).2.2 d h hdc hd1 hd2 hlt'
    · omega
  exact ⟨(l[j]'(by omega), l[j + 1]'(by omega)), mem_zip_tail_iff.2 ⟨j, by omega, rfl⟩,
    mem_chordsBelow_iff.2 ⟨hjl, hil, hd12, Or.inr hdD⟩⟩

/-- For a noncrossing set of chords `D` and `a + 2 ≤ b`, the chords below a pair of consecutive
vertices visible from `(a, b)` lie below `(a, b)`. -/
theorem mem_chordsBelow_of_mem_zip_tail (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    (hab : a + 2 ≤ b) {p d : ℕ × ℕ} (hp : p ∈ l.zip l.tail) (hd : d ∈ chordsBelow D p) :
    d ∈ chordsBelow D (a, b) := by
  have hs : l.SortedLT := hl ▸ Finset.sortedLT_sort _
  obtain ⟨i, hi, rfl⟩ := mem_zip_tail_iff.1 hp
  obtain ⟨hd1, hd2, hd12, hdD⟩ := mem_chordsBelow_iff.1 hd
  simp only at hd1 hd2
  have hb1 := bounds_getElem_sort_visibleVertices hl (by omega : i < l.length)
  have hb2 := bounds_getElem_sort_visibleVertices hl hi
  refine mem_chordsBelow_iff.2 ⟨by simp only; omega, by simp only; omega, hd12, ?_⟩
  rcases hdD with h | h
  · by_cases hgap : l[i] + 2 ≤ l[i + 1]
    · exact Or.inr (Or.inl (h ▸ mem_of_consecutive_sort_visibleVertices hl hD (by omega) hi hgap))
    · refine Or.inr (Or.inr ?_)
      rw [h]
      have := (hs.getElem_lt_getElem_iff (hi := (by omega : i < l.length)) (hj := hi)).2
        (by omega)
      simp only
      omega
  · exact Or.inr h

/-- For a noncrossing set of chords `D` and `a + 2 ≤ b`, the chords below `(a, b)` are `(a, b)`
together with the chords below the pairs of consecutive vertices visible from `(a, b)`. -/
theorem chordsBelow_eq_insert_biUnion (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    (hab : a + 2 ≤ b) :
    chordsBelow D (a, b) = insert (a, b) ((l.zip l.tail).toFinset.biUnion (chordsBelow D)) := by
  ext d
  simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · exact fun hd => (eq_or_ne d (a, b)).imp_right
      (exists_mem_zip_tail_of_mem_chordsBelow hl hD hab hd)
  · rintro (rfl | ⟨p, hp, hd⟩)
    · exact mem_chordsBelow_iff.2 ⟨le_rfl, le_rfl, by simp only; omega, Or.inl rfl⟩
    · exact mem_chordsBelow_of_mem_zip_tail hl hD hab hp hd

/-- For a noncrossing set of chords `D` and `a + 2 ≤ b`, the chord `(a, b)` does not lie below
any pair of consecutive vertices visible from `(a, b)`. -/
theorem notMem_chordsBelow_of_mem_zip_tail (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    (hab : a + 2 ≤ b) {p : ℕ × ℕ} (hp : p ∈ l.zip l.tail) : (a, b) ∉ chordsBelow D p := by
  have hs : l.SortedLT := hl ▸ Finset.sortedLT_sort _
  have hlen := three_le_length_sort_visibleVertices hl hD hab
  intro hab'
  obtain ⟨i, hi, rfl⟩ := mem_zip_tail_iff.1 hp
  obtain ⟨hd1, hd2, _, _⟩ := mem_chordsBelow_iff.1 hab'
  simp only at hd1 hd2
  have h0 := getElem_zero_sort_visibleVertices hl (by omega) (by omega)
  have hlast := getElem_length_sub_one_sort_visibleVertices hl (by omega) (by omega)
  have hi0 : l[i]'(by omega) ≤ l[0]'(by omega) := by omega
  have hi0' := (hs.getElem_le_getElem_iff).1 hi0
  have hil : l[l.length - 1]'(by omega) ≤ l[i + 1] := by omega
  have hil' := (hs.getElem_le_getElem_iff).1 hil
  omega

/-- The chords below distinct pairs of consecutive vertices visible from `(a, b)` are
disjoint. -/
theorem pairwise_disjoint_chordsBelow_zip_tail :
    (l.zip l.tail).Pairwise fun p q => Disjoint (chordsBelow D p) (chordsBelow D q) := by
  have hs : l.SortedLT := hl ▸ Finset.sortedLT_sort _
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_zip, List.length_tail] at hi hj
  simp only [List.getElem_zip, List.getElem_tail]
  rw [Finset.disjoint_left]
  intro d hd hd'
  obtain ⟨_, hd2, hd12, _⟩ := mem_chordsBelow_iff.1 hd
  obtain ⟨hd1', _, _, _⟩ := mem_chordsBelow_iff.1 hd'
  simp only at hd2 hd1'
  have := (hs.getElem_le_getElem_iff (hi := (by omega : i + 1 < l.length))
    (hj := (by omega : j < l.length))).2 (by omega)
  omega

end SortedVisibleVertices

/-- The chords at or below `(a, b)` are `(a, b)` and the chords at or below the chords
`(v_{i-1}, v_i)` of consecutive visible vertices, all these sets pairwise disjoint (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_below_decomposition"]
theorem chordsBelow_decomposition {D : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    {a b : ℕ} (hab : a + 2 ≤ b) (l : List ℕ) (hl : l = (visibleVertices D (a, b)).sort (· ≤ ·)) :
    chordsBelow D (a, b) = insert (a, b) ((l.zip l.tail).toFinset.biUnion (chordsBelow D)) ∧
      (∀ p ∈ l.zip l.tail, (a, b) ∉ chordsBelow D p) ∧
      (l.zip l.tail).Pairwise fun p q => Disjoint (chordsBelow D p) (chordsBelow D q) :=
  ⟨chordsBelow_eq_insert_biUnion hl hD hab,
    fun _ hp => notMem_chordsBelow_of_mem_zip_tail hl hD hab hp,
    pairwise_disjoint_chordsBelow_zip_tail hl⟩

/-! ### Endpoints of plane trees -/

/-- Every plane tree has an endpoint (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_endpoint_pos"]
theorem PlaneTree.one_le_typeCount_zero : ∀ ω : PlaneTree, 1 ≤ ω.typeCount 0
  | .node [] => by simp [PlaneTree.typeCount, PlaneTree.forestTypeCount]
  | .node (t :: ts) => by
    have := PlaneTree.one_le_typeCount_zero t
    simp only [PlaneTree.typeCount, PlaneTree.forestTypeCount] at this ⊢
    omega

/-- A plane tree with exactly one endpoint is the path `⟨•⟩^[n - 1]` on its `n` vertices. -/
theorem PlaneTree.eq_iterate_of_typeCount_zero_eq_one_rec :
    ∀ ω : PlaneTree, ω.typeCount 0 = 1 →
      ω = (fun t => PlaneTree.node [t])^[ω.numVertices - 1] (PlaneTree.node [])
  | .node [], _ => by simp [PlaneTree.numVertices, PlaneTree.forestNumVertices]
  | .node [t], hω => by
    have ht : t.typeCount 0 = 1 := by
      simpa [PlaneTree.typeCount, PlaneTree.forestTypeCount] using hω
    have ih := PlaneTree.eq_iterate_of_typeCount_zero_eq_one_rec t ht
    have hN : (PlaneTree.node [t]).numVertices - 1 = (t.numVertices - 1) + 1 := by
      have := one_le_numVertices t
      simp only [PlaneTree.numVertices, PlaneTree.forestNumVertices] at this ⊢
      omega
    rw [hN, Function.iterate_succ_apply', ← ih]
  | .node (t :: s :: ts), hω => by
    have h1 := PlaneTree.one_le_typeCount_zero t
    have h2 := PlaneTree.one_le_typeCount_zero s
    simp only [PlaneTree.typeCount, PlaneTree.forestTypeCount] at hω h1 h2
    omega

/-- A plane tree with one endpoint is a path (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_one_endpoint_path"]
theorem PlaneTree.eq_iterate_of_typeCount_zero_eq_one {ω : PlaneTree} (hω : ω.typeCount 0 = 1) :
    ω = (fun t => PlaneTree.node [t])^[ω.numVertices - 1] (PlaneTree.node []) :=
  PlaneTree.eq_iterate_of_typeCount_zero_eq_one_rec ω hω

end EnumerativeCombinatorics
