/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.Dissection.Basic

/-!
# Invariants of the plane tree of a dissection (p. 170)

For a set `D` of pairwise noncrossing chords and a chord `(a, b)` with `a < b`, the plane tree
`τ_{D,μ}(a, b)` of Stanley, *Enumerative Combinatorics* Vol. 2, p. 170, has `b - a` endpoints,
`#P + ∑_{d ∈ P} μ d` vertices where `P` is the set of chords at or below `(a, b)`, and is a plane
`S`-tree when the regions below `(a, b)` have the right numbers of sides. Moreover the tree of a
dissection of the `(m + 1)`-gon determines the dissection. The last three facts are proved in
`EnumerativeCombinatorics.Tree.Dissection.Bijection` from the lemmas here.

The facts are proved by strong induction on `b - a`, unfolding `dissectionTree` once: for
`a + 2 ≤ b` the subtrees of the root of the tree below the unary chain are the trees of the
chords `(v_{i-1}, v_i)` joining consecutive visible vertices.

## Main results

* `dissectionTree_of_add_two_le`, `dissectionTree_of_length_le`: the
  unfolding of `dissectionTree`.
* `typeCount_zero_dissectionTree`: `τ_{D,μ}(a, b)` has `b - a` endpoints.
* `chordsBelow_eq_of_dissectionTree_eq`: the tree at `(a, b)` determines the chords
  below `(a, b)` and their multiplicities.

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Strictly increasing lists -/

/-- A sorted list of a finset of naturals is strictly increasing. -/
theorem pairwise_lt_sort (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

/-- A pair of consecutive entries of a strictly increasing list: its entries are entries of the
list, in increasing order, with no entry strictly between them. -/
theorem mem_zip_tail {l : List ℕ} (hl : l.Pairwise (· < ·)) {v w : ℕ}
    (hp : (v, w) ∈ l.zip l.tail) : v < w ∧ v ∈ l ∧ w ∈ l ∧ ∀ u ∈ l, ¬ (v < u ∧ u < w) := by
  induction l with
  | nil => simp at hp
  | cons x t ih =>
    cases t with
    | nil => simp at hp
    | cons y t' =>
      rw [List.pairwise_cons] at hl
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | hp
      · refine ⟨hl.1 _ (by simp), by simp, by simp, ?_⟩
        rintro u hu ⟨h1, h2⟩
        simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | hu
        · omega
        · omega
        · have := (List.pairwise_cons.1 hl.2).1 u hu
          omega
      · obtain ⟨h1, h2, h3, h4⟩ := ih hl.2 hp
        refine ⟨h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3, ?_⟩
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · have := hl.1 _ h2
          omega
        · exact h4 u hu

/-- A strictly increasing list whose entries are at least its entry `a` starts with `a`. -/
theorem eq_cons_tail_of_mem {l : List ℕ} (hl : l.Pairwise (· < ·)) {a : ℕ} (ha : a ∈ l)
    (hle : ∀ x ∈ l, a ≤ x) : l = a :: l.tail := by
  cases l with
  | nil => simp at ha
  | cons x t =>
    rcases List.mem_cons.1 ha with rfl | ha
    · rfl
    · have := (List.pairwise_cons.1 hl).1 a ha
      have := hle x (by simp)
      omega

/-- The consecutive differences of a strictly increasing list with least entry `a` and largest
entry `b` sum to `b - a`. -/
theorem sum_map_zip_tail_sub {l : List ℕ} (hl : l.Pairwise (· < ·)) {a b : ℕ} (ha : a ∈ l)
    (hb : b ∈ l) (hab : ∀ x ∈ l, a ≤ x ∧ x ≤ b) :
    ((l.zip l.tail).map fun p => p.2 - p.1).sum = b - a := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x t ih =>
    obtain rfl : a = x := by
      rcases List.mem_cons.1 ha with h | h
      · exact h
      · have := (List.pairwise_cons.1 hl).1 a h
        have := (hab x (by simp)).1
        omega
    cases t with
    | nil =>
      obtain rfl : b = a := by simpa using hb
      simp
    | cons y t' =>
      have hl' := (List.pairwise_cons.1 hl).2
      have hay : a < y := (List.pairwise_cons.1 hl).1 y (by simp)
      have hb' : b ∈ y :: t' := by
        rcases List.mem_cons.1 hb with h | h
        · have := (hab y (by simp)).2
          omega
        · exact h
      have hyb : y ≤ b := (hab y (by simp)).2
      have key := ih hl' (a := y) (by simp) hb' fun z hz => by
        refine ⟨?_, (hab z (List.mem_cons_of_mem _ hz)).2⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact le_rfl
        · exact ((List.pairwise_cons.1 hl').1 z hz).le
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at key ⊢
      omega

/-- A strictly increasing list is determined by its first entry and its consecutive
differences. -/
theorem eq_of_map_zip_tail_sub {l l' : List ℕ} (hl : l.Pairwise (· < ·))
    (hl' : l'.Pairwise (· < ·)) (hhead : l.head? = l'.head?)
    (h : (l.zip l.tail).map (fun p => p.2 - p.1) = (l'.zip l'.tail).map (fun p => p.2 - p.1)) :
    l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons _ _ => simp at hhead
  | cons x t ih =>
    cases l' with
    | nil => simp at hhead
    | cons x' t' =>
      obtain rfl : x = x' := by simpa using hhead
      cases t with
      | nil =>
        cases t' with
        | nil => rfl
        | cons _ _ => simp at h
      | cons y s =>
        cases t' with
        | nil => simp at h
        | cons y' s' =>
          simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.cons.injEq] at h
          have hy := (List.pairwise_cons.1 hl).1 y (by simp)
          have hy' := (List.pairwise_cons.1 hl').1 y' (by simp)
          obtain rfl : y = y' := by omega
          rw [ih (List.pairwise_cons.1 hl).2 (List.pairwise_cons.1 hl').2 rfl h.2]

/-! ### Plane forests given as lists of trees -/

/-- The number of type-`i` vertices of the forest `L.map f` is the sum over `x ∈ L` of the number
of type-`i` vertices of `f x`. -/
theorem forestTypeCount_map {α : Type*} (i : ℕ) (f : α → PlaneTree) (L : List α) :
    PlaneTree.forestTypeCount i (L.map f) = (L.map fun x => (f x).typeCount i).sum := by
  induction L with
  | nil => simp [PlaneTree.forestTypeCount]
  | cons x L ih => simp [PlaneTree.forestTypeCount, ih]

/-- The number of vertices of the forest `L.map f` is the sum over `x ∈ L` of the number of
vertices of `f x`. -/
theorem forestNumVertices_map {α : Type*} (f : α → PlaneTree) (L : List α) :
    PlaneTree.forestNumVertices (L.map f) = (L.map fun x => (f x).numVertices).sum := by
  induction L with
  | nil => simp [PlaneTree.forestNumVertices]
  | cons x L ih => simp [PlaneTree.forestNumVertices, ih]

/-- The trees `⟨ω⟩^[r]` with `ω` not of root degree `1` determine `r` and `ω`. -/
theorem iterate_node_cancel {ω ω' : PlaneTree} (hω : ∀ t, ω ≠ PlaneTree.node [t])
    (hω' : ∀ t, ω' ≠ PlaneTree.node [t]) :
    ∀ {r r' : ℕ}, (fun t => PlaneTree.node [t])^[r] ω = (fun t => PlaneTree.node [t])^[r'] ω' →
      r = r' ∧ ω = ω'
  | 0, 0, h => ⟨rfl, h⟩
  | 0, r' + 1, h => by
    rw [Function.iterate_succ_apply'] at h
    exact absurd h (hω _)
  | r + 1, 0, h => by
    rw [Function.iterate_succ_apply'] at h
    exact absurd h.symm (hω' _)
  | r + 1, r' + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    have h' := List.head_eq_of_cons_eq (PlaneTree.node.inj h)
    obtain ⟨h1, h2⟩ := iterate_node_cancel hω hω' h'
    exact ⟨by rw [h1], h2⟩

/-- A plane tree whose root degree is not `1` is not of the form `⟨t⟩`. -/
theorem node_ne_node_singleton {L : List PlaneTree} (hL : L.length ≠ 1) (t : PlaneTree) :
    PlaneTree.node L ≠ PlaneTree.node [t] := fun h =>
  hL (by simpa using congrArg List.length (PlaneTree.node.inj h))

/-! ### Visible vertices and the chords below a chord -/

/-- A visible vertex of a chord `c` lies in the interval `[c.1, c.2]`. -/
theorem mem_Icc_of_mem_visibleVertices {D : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {v : ℕ}
    (h : v ∈ visibleVertices D c) : c.1 ≤ v ∧ v ≤ c.2 := by
  unfold visibleVertices at h
  simp only [mem_filter, mem_Icc] at h
  exact h.1

/-- The sorted visible vertices of a chord `(a, b)` with `a + 2 ≤ b`: a strictly increasing list
of at least three entries in `[a, b]`, containing `a` and `b`. -/
theorem sort_visibleVertices_props {D : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    {a b : ℕ} (hab : a + 2 ≤ b) :
    ((visibleVertices D (a, b)).sort (· ≤ ·)).Pairwise (· < ·) ∧
      a ∈ (visibleVertices D (a, b)).sort (· ≤ ·) ∧ b ∈ (visibleVertices D (a, b)).sort (· ≤ ·) ∧
      (∀ x ∈ (visibleVertices D (a, b)).sort (· ≤ ·), a ≤ x ∧ x ≤ b) ∧
      3 ≤ ((visibleVertices D (a, b)).sort (· ≤ ·)).length := by
  obtain ⟨ha, hb⟩ := left_mem_visibleVertices_and_right_mem D (a := a) (b := b) (by omega)
  refine ⟨pairwise_lt_sort _, (mem_sort _).2 ha, (mem_sort _).2 hb,
    fun x hx => mem_Icc_of_mem_visibleVertices ((mem_sort _).1 hx), ?_⟩
  rw [length_sort]
  exact three_le_regionSides hD hab

/-- The chord `(v, w)` joining consecutive visible vertices of `(a, b)`, `a + 2 ≤ b`, lies in
`[a, b]` and is strictly shorter than `(a, b)`. -/
theorem consecutive_visible_bounds {D : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    {a b : ℕ} (hab : a + 2 ≤ b) {p : ℕ × ℕ}
    (hp : p ∈ ((visibleVertices D (a, b)).sort (· ≤ ·)).zip
      ((visibleVertices D (a, b)).sort (· ≤ ·)).tail) :
    a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧ p.2 - p.1 < b - a := by
  obtain ⟨hl, ha, -, hbd, h3⟩ := sort_visibleVertices_props hD hab
  obtain ⟨v, w⟩ := p
  obtain ⟨h1, h2, h3', h4⟩ := mem_zip_tail hl hp
  have hv := hbd v h2
  have hw := hbd w h3'
  refine ⟨hv.1, h1, hw.2, ?_⟩
  by_contra hcon
  simp only at hcon
  obtain rfl : v = a := by omega
  obtain rfl : w = b := by omega
  have hcard : 1 < ((visibleVertices D (v, w)).erase v).card := by
    rw [card_erase_of_mem ((mem_sort _).1 ha)]
    rw [length_sort] at h3
    omega
  obtain ⟨u, hu, huw⟩ := exists_mem_ne hcard w
  obtain ⟨huv, hu⟩ := mem_erase.1 hu
  have := mem_Icc_of_mem_visibleVertices hu
  simp only at this
  exact h4 u ((mem_sort _).2 hu) ⟨by omega, by omega⟩

/-- `τ_{D,μ}(c)` when `c` has at most two visible vertices. -/
theorem dissectionTree_of_length_le (D : Finset (ℕ × ℕ)) (μ : ℕ × ℕ →₀ ℕ) (c : ℕ × ℕ)
    (h : ((visibleVertices D c).sort (· ≤ ·)).length ≤ 2) :
    dissectionTree D μ c = (fun t => PlaneTree.node [t])^[μ c] (PlaneTree.node []) := by
  rw [dissectionTree.eq_1, if_pos h]

/-- `τ_{D,μ}(a, b)` for `a + 2 ≤ b`: the root of the tree below the unary chain has the trees of
the chords joining consecutive visible vertices as subtrees. -/
theorem dissectionTree_of_add_two_le {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) (μ : ℕ × ℕ →₀ ℕ) {a b : ℕ} (hab : a + 2 ≤ b) :
    dissectionTree D μ (a, b) = (fun t => PlaneTree.node [t])^[μ (a, b)] (PlaneTree.node
      ((((visibleVertices D (a, b)).sort (· ≤ ·)).zip
        ((visibleVertices D (a, b)).sort (· ≤ ·)).tail).map (dissectionTree D μ))) := by
  rw [dissectionTree.eq_1, if_neg]
  · congr 2
    exact List.map_congr_left fun p hp => by
      rw [if_pos (consecutive_visible_bounds hD hab hp).2.2.2]
  · have := (sort_visibleVertices_props hD hab).2.2.2.2
    omega

/-- A chord `(a, a + 1)` has at most two visible vertices. -/
theorem length_sort_visibleVertices_succ (D : Finset (ℕ × ℕ)) (a : ℕ) :
    ((visibleVertices D (a, a + 1)).sort (· ≤ ·)).length ≤ 2 := by
  rw [length_sort]
  unfold visibleVertices
  calc _ ≤ (Finset.Icc a (a + 1)).card := card_le_card (filter_subset _ _)
    _ = 2 := by simp only [Nat.card_Icc]; omega

/-- The only chord at or below `(a, a + 1)` is `(a, a + 1)` itself. -/
theorem chordsBelow_succ (D : Finset (ℕ × ℕ)) (a : ℕ) :
    chordsBelow D (a, a + 1) = {(a, a + 1)} := by
  ext ⟨x, y⟩
  simp only [chordsBelow, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, -⟩
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨⟨le_rfl, by omega⟩, by omega, le_rfl⟩, by omega, Or.inl ⟨rfl, rfl⟩⟩

/-- A chord `c` with `c.1 < c.2` lies among the chords at or below `c`. -/
theorem self_mem_chordsBelow (D : Finset (ℕ × ℕ)) {c : ℕ × ℕ} (hc : c.1 < c.2) :
    c ∈ chordsBelow D c := by
  simp only [chordsBelow, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨le_rfl, hc.le⟩, hc.le, le_rfl⟩, hc, Or.inl trivial⟩

/-- A sum over the chords at or below `(a, b)`, `a + 2 ≤ b`, split along the decomposition
`chordsBelow_decomposition`. -/
theorem sum_chordsBelow_eq {D : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    {a b : ℕ} (hab : a + 2 ≤ b) (f : ℕ × ℕ → ℕ) :
    ∑ d ∈ chordsBelow D (a, b), f d = f (a, b) +
      ((((visibleVertices D (a, b)).sort (· ≤ ·)).zip
        ((visibleVertices D (a, b)).sort (· ≤ ·)).tail).map
          fun p => ∑ d ∈ chordsBelow D p, f d).sum := by
  obtain ⟨h1, h2, h3⟩ := chordsBelow_decomposition hD hab _ rfl
  have hdisj := @List.Pairwise.forall _ _ _ ⟨fun _ _ h => h.symm⟩ h3
  have hnodup : (((visibleVertices D (a, b)).sort (· ≤ ·)).zip
      ((visibleVertices D (a, b)).sort (· ≤ ·)).tail).Nodup := by
    refine h3.imp_of_mem fun {p q} hp _ hpq hne => ?_
    subst hne
    have hp' := self_mem_chordsBelow D (consecutive_visible_bounds hD hab hp).2.1
    exact Finset.disjoint_left.1 hpq hp' hp'
  rw [h1, sum_insert, sum_biUnion, List.sum_toFinset _ hnodup]
  · intro p hp q hq hpq
    exact hdisj (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hq) hpq
  · simp only [mem_biUnion, List.mem_toFinset, not_exists, not_and]
    exact h2

/-- The chords at or below a chord joining consecutive visible vertices of `(a, b)` lie at or
below `(a, b)`. -/
theorem chordsBelow_subset {D : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    {a b : ℕ} (hab : a + 2 ≤ b) {p : ℕ × ℕ}
    (hp : p ∈ ((visibleVertices D (a, b)).sort (· ≤ ·)).zip
      ((visibleVertices D (a, b)).sort (· ≤ ·)).tail) :
    chordsBelow D p ⊆ chordsBelow D (a, b) := by
  rw [(chordsBelow_decomposition hD hab _ rfl).1]
  exact (subset_biUnion_of_mem _ (List.mem_toFinset.2 hp)).trans (subset_insert _ _)

/-! ### The invariants -/

/-- The tree `τ_{D,μ}(a, b)` has `b - a` endpoints (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_tree_endpoints"]
theorem typeCount_zero_dissectionTree {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) (μ : ℕ × ℕ →₀ ℕ) {a b : ℕ} (hab : a < b) :
    (dissectionTree D μ (a, b)).typeCount 0 = b - a := by
  obtain ⟨n, hn⟩ : ∃ n, b - a = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  rcases Nat.lt_or_ge (a + 1) b with h2 | h2
  · rw [dissectionTree_of_add_two_le hD μ (by omega), typeCount_iterate_node,
      PlaneTree.typeCount.eq_1, forestTypeCount_map]
    obtain ⟨hl, ha, hb, hbd, h3⟩ := sort_visibleVertices_props hD (a := a) (b := b) (by omega)
    have hmap : (((visibleVertices D (a, b)).sort (· ≤ ·)).zip
        ((visibleVertices D (a, b)).sort (· ≤ ·)).tail).map
          (fun x => (dissectionTree D μ x).typeCount 0) =
        (((visibleVertices D (a, b)).sort (· ≤ ·)).zip
          ((visibleVertices D (a, b)).sort (· ≤ ·)).tail).map (fun p => p.2 - p.1) :=
      List.map_congr_left fun p hp => by
        obtain ⟨-, hp1, -, hp2⟩ := consecutive_visible_bounds hD (by omega) hp
        exact ih _ (by omega) hp1 rfl
    rw [hmap, sum_map_zip_tail_sub hl ha hb hbd]
    simp only [List.length_map, List.length_zip, List.length_tail]
    rw [if_neg (by omega), if_neg (by omega), zero_add, add_zero]
  · obtain rfl : b = a + 1 := by omega
    rw [dissectionTree_of_length_le D μ _ (length_sort_visibleVertices_succ D a),
      typeCount_iterate_node]
    simp [PlaneTree.typeCount, PlaneTree.forestTypeCount]

/-- The endpoint counts of the subtrees of the chords joining consecutive visible vertices of
`(a, b)`, `a + 2 ≤ b`, are the differences of those vertices. -/
theorem map_typeCount_zero_dissectionTree {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) (μ : ℕ × ℕ →₀ ℕ) {a b : ℕ} (hab : a + 2 ≤ b) :
    ((((visibleVertices D (a, b)).sort (· ≤ ·)).zip
      ((visibleVertices D (a, b)).sort (· ≤ ·)).tail).map (dissectionTree D μ)).map
        (PlaneTree.typeCount 0) =
      (((visibleVertices D (a, b)).sort (· ≤ ·)).zip
        ((visibleVertices D (a, b)).sort (· ≤ ·)).tail).map (fun p => p.2 - p.1) := by
  rw [List.map_map]
  exact List.map_congr_left fun p hp => typeCount_zero_dissectionTree hD μ
    (consecutive_visible_bounds hD hab hp).2.1

/-- Two dissections with the same tree at `(a, b)` have the same chords at or below `(a, b)` and
the same multiplicities there. -/
theorem chordsBelow_eq_of_dissectionTree_eq {D D' : Finset (ℕ × ℕ)} {μ μ' : ℕ × ℕ →₀ ℕ}
    (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) (hD' : ∀ d ∈ D', ∀ e ∈ D', ¬ Crosses d e) :
    ∀ n a b, b - a = n → a < b → dissectionTree D μ (a, b) = dissectionTree D' μ' (a, b) →
      chordsBelow D (a, b) = chordsBelow D' (a, b) ∧
        ∀ d ∈ chordsBelow D (a, b), μ d = μ' d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn hab h
  rcases Nat.lt_or_ge (a + 1) b with h2 | h2
  · rw [dissectionTree_of_add_two_le hD μ (by omega),
      dissectionTree_of_add_two_le hD' μ' (by omega)] at h
    obtain ⟨hl, ha, -, hbd, h3⟩ := sort_visibleVertices_props hD (a := a) (b := b) (by omega)
    obtain ⟨hl', ha', -, hbd', h3'⟩ :=
      sort_visibleVertices_props hD' (a := a) (b := b) (by omega)
    obtain ⟨hμc, hforest⟩ := iterate_node_cancel
      (node_ne_node_singleton (by
        simp only [List.length_map, List.length_zip, List.length_tail]; omega))
      (node_ne_node_singleton (by
        simp only [List.length_map, List.length_zip, List.length_tail]; omega)) h
    have hforest := PlaneTree.node.inj hforest
    have hdiff := congrArg (List.map (PlaneTree.typeCount 0)) hforest
    rw [map_typeCount_zero_dissectionTree hD μ (by omega),
      map_typeCount_zero_dissectionTree hD' μ' (by omega)] at hdiff
    have hll' := eq_of_map_zip_tail_sub hl hl'
      (by rw [eq_cons_tail_of_mem hl ha fun x hx => (hbd x hx).1,
        eq_cons_tail_of_mem hl' ha' fun x hx => (hbd' x hx).1]; rfl) hdiff
    rw [← hll', List.map_inj_left] at hforest
    have hIH : ∀ p ∈ ((visibleVertices D (a, b)).sort (· ≤ ·)).zip
        ((visibleVertices D (a, b)).sort (· ≤ ·)).tail,
        chordsBelow D p = chordsBelow D' p ∧ ∀ d ∈ chordsBelow D p, μ d = μ' d := by
      intro p hp
      obtain ⟨-, hp1, -, hp2⟩ := consecutive_visible_bounds hD (by omega) hp
      exact ih _ (by omega) p.1 p.2 rfl hp1 (hforest p hp)
    have hdec := (chordsBelow_decomposition hD (a := a) (b := b) (by omega) _ rfl).1
    have hdec' := (chordsBelow_decomposition hD' (a := a) (b := b) (by omega) _ hll').1
    refine ⟨?_, fun d hd => ?_⟩
    · rw [hdec, hdec']
      congr 1
      exact biUnion_congr rfl fun p hp => (hIH p (List.mem_toFinset.1 hp)).1
    · rw [hdec, mem_insert, mem_biUnion] at hd
      rcases hd with rfl | ⟨p, hp, hd⟩
      · exact hμc
      · exact (hIH p (List.mem_toFinset.1 hp)).2 d hd
  · obtain rfl : b = a + 1 := by omega
    rw [dissectionTree_of_length_le D μ _ (length_sort_visibleVertices_succ D a),
      dissectionTree_of_length_le D' μ' _ (length_sort_visibleVertices_succ D' a)] at h
    obtain ⟨hμc, -⟩ :=
      iterate_node_cancel (node_ne_node_singleton (by simp)) (node_ne_node_singleton (by simp)) h
    rw [chordsBelow_succ, chordsBelow_succ]
    simpa using hμc

/-- A set of diagonals of the `(m + 1)`-gon is recovered from its chords below `(0, m)`. -/
theorem mem_iff_mem_chordsBelow {m : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, IsPolygonDiagonal m d) (d : ℕ × ℕ) :
    d ∈ D ↔ d ∈ chordsBelow D (0, m) ∧ d ≠ (0, m) ∧ d.2 ≠ d.1 + 1 := by
  simp only [chordsBelow, mem_filter, mem_product, mem_Icc]
  constructor
  · intro hd
    obtain ⟨h1, h2, h3⟩ := hD d hd
    exact ⟨⟨⟨⟨by omega, by omega⟩, by omega, h2⟩, by omega, Or.inr (Or.inl hd)⟩, h3, by omega⟩
  · rintro ⟨⟨-, -, h | h | h⟩, h1, h2⟩
    · exact absurd h h1
    · exact h
    · exact absurd h h2

/-- A chord carrying a multiplicity lies at or below the root edge `(0, m)`. -/
theorem mem_chordsBelow_of_mem_support {m : ℕ} (hm : 2 ≤ m) {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, IsPolygonDiagonal m d) {c : ℕ × ℕ} (hc : c ∈ D ∨ IsPolygonEdge m c) :
    c ∈ chordsBelow D (0, m) := by
  rcases hc with hc | (⟨h1, h2⟩ | rfl)
  · exact ((mem_iff_mem_chordsBelow hD c).1 hc).1
  · simp only [chordsBelow, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, by omega, h2⟩, by omega, Or.inr (Or.inr h1.symm)⟩
  · exact self_mem_chordsBelow D (by simp only; omega)

end EnumerativeCombinatorics
