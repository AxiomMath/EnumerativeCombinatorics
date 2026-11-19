/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Edges and canonical forms of labelled binary trees

For a binary tree `t` labelled by natural numbers, `treeEdges t` is the set of its parent-child
pairs `(a, b)`. Forgetting which successor is the left one and which the right one, a tree with
distinct labels is recovered from its edge set and its root label: `buildTree` rebuilds the
*canonical* representative, in which a single successor is a left one and of two successors the
one with the larger label is the left one (`IsCanonical`).

The canonical increasing trees with label set `A` form the finite set `canonicalTrees A`; their
number depends only on `#A`, and splitting at the root gives the recurrence
`g(n + 1) = g(n) + ∑_{k=1}^{n-1} (n - 1 choose k - 1) g(k) g(n - k)` for
`g(n) = #canonicalTrees [n]` (`numCanonicalTrees_succ`).

## Main definitions

* `EnumerativeCombinatorics.treeEdges`: the parent-child pairs of a labelled binary tree.
* `EnumerativeCombinatorics.buildTree`: the canonical tree with a given edge set and root.
* `EnumerativeCombinatorics.canonTree`: the canonical form of a binary tree.
* `EnumerativeCombinatorics.addLeaf`: attaching a new leaf to a vertex.
* `EnumerativeCombinatorics.canonicalTrees`: the canonical increasing trees on a label set.

## Main results

* `EnumerativeCombinatorics.buildTree_treeEdges`: a canonical tree with distinct labels is
  rebuilt from its edges and its root.
* `EnumerativeCombinatorics.two_mul_numCanonicalTrees_succ`: the recurrence
  `2 g(n + 1) = 2 g(n) + ∑_{k=1}^{n-1} (n choose k) g(k) g(n - k)`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012], Section 1.6.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The label of the root of a binary tree, `0` for the empty tree. -/
def rootLabel : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node a _ _ => a

/-- The edge from `a` to the root of `t`, if `t` is nonempty. -/
def edgeTo (a : ℕ) : BinaryTree ℕ → Finset (ℕ × ℕ)
  | .nil => ∅
  | .node b _ _ => {(a, b)}

/-- The parent-child pairs `(a, b)` of a labelled binary tree. -/
def treeEdges : BinaryTree ℕ → Finset (ℕ × ℕ)
  | .nil => ∅
  | .node a l r => treeEdges l ∪ treeEdges r ∪ edgeTo a l ∪ edgeTo a r

/-- The successors of `v` in a set of edges. -/
def children (E : Finset (ℕ × ℕ)) (v : ℕ) : Finset ℕ := (E.filter (·.1 = v)).image Prod.snd

/-- The root label of `node a l r` is `a`. -/
@[simp] lemma rootLabel_node (a : ℕ) (l r : BinaryTree ℕ) : rootLabel (.node a l r) = a := rfl

/-- The empty tree has no edges. -/
@[simp] lemma treeEdges_nil : treeEdges .nil = ∅ := rfl

/-- The edges of `node a l r` are those of `l` and of `r`, together with the edges from `a` to
their roots. -/
lemma treeEdges_node (a : ℕ) (l r : BinaryTree ℕ) :
    treeEdges (.node a l r) = treeEdges l ∪ treeEdges r ∪ edgeTo a l ∪ edgeTo a r := rfl

/-- `edgeTo a t` consists of the pair `(a, rootLabel t)` when `t` is nonempty, and is empty
otherwise. -/
lemma mem_edgeTo {a : ℕ} {t : BinaryTree ℕ} {e : ℕ × ℕ} :
    e ∈ edgeTo a t ↔ t ≠ .nil ∧ e = (a, rootLabel t) := by
  cases t <;> simp [edgeTo]

/-- The root label of a nonempty tree is one of its labels. -/
lemma rootLabel_mem {t : BinaryTree ℕ} (ht : t ≠ .nil) : rootLabel t ∈ symmOrder t := by
  cases t with
  | nil => exact absurd rfl ht
  | node a l r => simp [symmOrder]

/-- An edge of `node a l r` is an edge of `l` or of `r`, or joins `a` to the root of a nonempty
subtree. -/
lemma mem_treeEdges_node {a : ℕ} {l r : BinaryTree ℕ} {e : ℕ × ℕ} :
    e ∈ treeEdges (.node a l r) ↔ e ∈ treeEdges l ∨ e ∈ treeEdges r ∨
      (l ≠ .nil ∧ e = (a, rootLabel l)) ∨ (r ≠ .nil ∧ e = (a, rootLabel r)) := by
  simp only [treeEdges_node, mem_union, mem_edgeTo]
  tauto

/-- The labels of `node a l r` are distinct if and only if those of `l` and of `r` are, `a` is a
label of neither, and `l` and `r` share no label. -/
lemma nodup_node_iff {a : ℕ} {l r : BinaryTree ℕ} :
    (symmOrder (.node a l r)).Nodup ↔ (symmOrder l).Nodup ∧ (symmOrder r).Nodup ∧
      a ∉ symmOrder l ∧ a ∉ symmOrder r ∧ ∀ x ∈ symmOrder l, x ∉ symmOrder r := by
  simp only [symmOrder, List.nodup_append, List.nodup_cons, List.mem_cons]
  constructor
  · rintro ⟨hl, ⟨har, hr⟩, hd⟩
    exact ⟨hl, hr, fun h => hd a h a (Or.inl rfl) rfl, har,
      fun x hx hxr => hd x hx x (Or.inr hxr) rfl⟩
  · rintro ⟨hl, hr, hal, har, hd⟩
    refine ⟨hl, ⟨har, hr⟩, ?_⟩
    rintro x hx y (rfl | hy) rfl
    · exact hal hx
    · exact hd x hx hy

/-- Both endpoints of an edge of `t` are labels of `t`. -/
lemma mem_of_mem_treeEdges {t : BinaryTree ℕ} {e : ℕ × ℕ} (he : e ∈ treeEdges t) :
    e.1 ∈ symmOrder t ∧ e.2 ∈ symmOrder t := by
  induction t with
  | nil => simp at he
  | node a l r ihl ihr =>
    simp only [symmOrder, List.mem_append, List.mem_cons]
    rcases mem_treeEdges_node.mp he with h | h | ⟨hl, rfl⟩ | ⟨hr, rfl⟩
    · exact ⟨Or.inl (ihl h).1, Or.inl (ihl h).2⟩
    · exact ⟨Or.inr (Or.inr (ihr h).1), Or.inr (Or.inr (ihr h).2)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inl (rootLabel_mem hl)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (rootLabel_mem hr))⟩

/-- In a tree with distinct labels, no edge ends at the root. -/
lemma snd_ne_rootLabel {t : BinaryTree ℕ} (hd : (symmOrder t).Nodup) {e : ℕ × ℕ}
    (he : e ∈ treeEdges t) : e.2 ≠ rootLabel t := by
  cases t with
  | nil => simp at he
  | node a l r =>
    obtain ⟨-, -, hal, har, -⟩ := nodup_node_iff.mp hd
    rw [rootLabel_node]
    rcases mem_treeEdges_node.mp he with h | h | ⟨hl, rfl⟩ | ⟨hr, rfl⟩
    · exact fun h' => hal (h' ▸ (mem_of_mem_treeEdges h).2)
    · exact fun h' => har (h' ▸ (mem_of_mem_treeEdges h).2)
    · exact fun h' => hal (h' ▸ rootLabel_mem hl)
    · exact fun h' => har (h' ▸ rootLabel_mem hr)

/-- In a tree with distinct labels, every label other than the root label ends some edge. -/
lemma exists_mem_treeEdges {t : BinaryTree ℕ} (hd : (symmOrder t).Nodup) {y : ℕ}
    (hy : y ∈ symmOrder t) (hyr : y ≠ rootLabel t) : ∃ x, (x, y) ∈ treeEdges t := by
  induction t with
  | nil => simp [symmOrder] at hy
  | node a l r ihl ihr =>
    obtain ⟨hdl, hdr, -, -, -⟩ := nodup_node_iff.mp hd
    simp only [symmOrder, List.mem_append, List.mem_cons] at hy
    rw [rootLabel_node] at hyr
    rcases hy with hy | rfl | hy
    · by_cases hyl : y = rootLabel l
      · exact ⟨a, mem_treeEdges_node.mpr (Or.inr (Or.inr (Or.inl
          ⟨by rintro rfl; simp [symmOrder] at hy, by rw [hyl]⟩)))⟩
      · obtain ⟨x, hx⟩ := ihl hdl hy hyl
        exact ⟨x, mem_treeEdges_node.mpr (Or.inl hx)⟩
    · exact absurd rfl hyr
    · by_cases hyr' : y = rootLabel r
      · exact ⟨a, mem_treeEdges_node.mpr (Or.inr (Or.inr (Or.inr
          ⟨by rintro rfl; simp [symmOrder] at hy, by rw [hyr']⟩)))⟩
      · obtain ⟨x, hx⟩ := ihr hdr hy hyr'
        exact ⟨x, mem_treeEdges_node.mpr (Or.inr (Or.inl hx))⟩

/-- In a tree with distinct labels, the edges into a label of the left subtree are its edges in
the left subtree and the edge from the root to the root of the left subtree. -/
lemma mem_treeEdges_node_of_mem_left {a : ℕ} {l r : BinaryTree ℕ}
    (hd : (symmOrder (.node a l r)).Nodup) {x y : ℕ} (hy : y ∈ symmOrder l)
    (h : (x, y) ∈ treeEdges (.node a l r)) :
    (x, y) ∈ treeEdges l ∨ (x = a ∧ y = rootLabel l) := by
  obtain ⟨-, -, -, -, hlr⟩ := nodup_node_iff.mp hd
  rcases mem_treeEdges_node.mp h with h1 | h1 | ⟨_, h1⟩ | ⟨hr, h1⟩
  · exact Or.inl h1
  · exact absurd (mem_of_mem_treeEdges h1).2 (hlr _ hy)
  · simp only [Prod.mk.injEq] at h1; exact Or.inr h1
  · simp only [Prod.mk.injEq] at h1
    exact absurd (by rw [h1.2]; exact rootLabel_mem hr) (hlr _ hy)

/-- In a tree with distinct labels, the edges into a label of the right subtree are its edges in
the right subtree and the edge from the root to the root of the right subtree. -/
lemma mem_treeEdges_node_of_mem_right {a : ℕ} {l r : BinaryTree ℕ}
    (hd : (symmOrder (.node a l r)).Nodup) {x y : ℕ} (hy : y ∈ symmOrder r)
    (h : (x, y) ∈ treeEdges (.node a l r)) :
    (x, y) ∈ treeEdges r ∨ (x = a ∧ y = rootLabel r) := by
  obtain ⟨-, -, -, -, hlr⟩ := nodup_node_iff.mp hd
  rcases mem_treeEdges_node.mp h with h1 | h1 | ⟨hl, h1⟩ | ⟨_, h1⟩
  · exact absurd hy (hlr _ (mem_of_mem_treeEdges h1).2)
  · exact Or.inl h1
  · simp only [Prod.mk.injEq] at h1
    exact absurd hy (hlr _ (by rw [h1.2]; exact rootLabel_mem hl))
  · simp only [Prod.mk.injEq] at h1; exact Or.inr h1

/-- In a tree with distinct labels, each label ends at most one edge. -/
lemma eq_of_mem_treeEdges {t : BinaryTree ℕ} (hd : (symmOrder t).Nodup) {x x' y : ℕ}
    (h : (x, y) ∈ treeEdges t) (h' : (x', y) ∈ treeEdges t) : x = x' := by
  induction t with
  | nil => simp at h
  | node a l r ihl ihr =>
    obtain ⟨hdl, hdr, -, -, -⟩ := nodup_node_iff.mp hd
    have hy := (mem_of_mem_treeEdges h).2
    have hya : y ≠ a := snd_ne_rootLabel hd h
    simp only [symmOrder, List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · rcases mem_treeEdges_node_of_mem_left hd hy h with h1 | ⟨rfl, h1⟩ <;>
        rcases mem_treeEdges_node_of_mem_left hd hy h' with h2 | ⟨rfl, h2⟩
      · exact ihl hdl h1 h2
      · exact absurd h2 (snd_ne_rootLabel hdl h1)
      · exact absurd h1 (snd_ne_rootLabel hdl h2)
      · rfl
    · exact absurd rfl hya
    · rcases mem_treeEdges_node_of_mem_right hd hy h with h1 | ⟨rfl, h1⟩ <;>
        rcases mem_treeEdges_node_of_mem_right hd hy h' with h2 | ⟨rfl, h2⟩
      · exact ihr hdr h1 h2
      · exact absurd h2 (snd_ne_rootLabel hdr h1)
      · exact absurd h1 (snd_ne_rootLabel hdr h2)
      · rfl

/-- Every edge of an increasing tree goes from a smaller label to a larger one. -/
lemma lt_of_mem_treeEdges {t : BinaryTree ℕ} (ht : IsIncreasing t) {e : ℕ × ℕ}
    (he : e ∈ treeEdges t) : e.1 < e.2 := by
  induction t with
  | nil => simp at he
  | node a l r ihl ihr =>
    obtain ⟨hal, har, hl, hr⟩ := ht
    rcases mem_treeEdges_node.mp he with h | h | ⟨hl', rfl⟩ | ⟨hr', rfl⟩
    · exact ihl hl h
    · exact ihr hr h
    · exact hal _ (rootLabel_mem hl')
    · exact har _ (rootLabel_mem hr')

/-- The root label of an increasing tree is at most each of its labels. -/
lemma rootLabel_le {t : BinaryTree ℕ} (ht : IsIncreasing t) {y : ℕ} (hy : y ∈ symmOrder t) :
    rootLabel t ≤ y := by
  cases t with
  | nil => simp [symmOrder] at hy
  | node a l r =>
    obtain ⟨hal, har, -, -⟩ := ht
    simp only [symmOrder, List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact (hal _ hy).le
    · exact le_rfl
    · exact (har _ hy).le

/-- The label of the root of `t` as a set: empty for the empty tree. -/
def rootFinset : BinaryTree ℕ → Finset ℕ
  | .nil => ∅
  | .node b _ _ => {b}

/-- `rootFinset t` consists of the root label of `t` when `t` is nonempty, and is empty
otherwise. -/
lemma mem_rootFinset {t : BinaryTree ℕ} {w : ℕ} :
    w ∈ rootFinset t ↔ t ≠ .nil ∧ w = rootLabel t := by
  cases t <;> simp [rootFinset]

/-- `w` is a successor of `v` in `E` if and only if `(v, w) ∈ E`. -/
@[simp] lemma mem_children {E : Finset (ℕ × ℕ)} {v w : ℕ} : w ∈ children E v ↔ (v, w) ∈ E := by
  simp [children]

/-- A vertex that is not a label of `t` has no successors in `t`. -/
lemma children_eq_empty_of_not_mem {t : BinaryTree ℕ} {v : ℕ} (hv : v ∉ symmOrder t) :
    children (treeEdges t) v = ∅ := by
  ext w
  simp only [mem_children, Finset.notMem_empty, iff_false]
  exact fun h => hv (mem_of_mem_treeEdges h).1

/-- A successor of a vertex in `t` is a label of `t`. -/
lemma mem_symmOrder_of_mem_children {t : BinaryTree ℕ} {v w : ℕ}
    (h : w ∈ children (treeEdges t) v) : w ∈ symmOrder t :=
  (mem_of_mem_treeEdges (mem_children.mp h)).2

/-- In `node a l r` with distinct labels, a label of `l` has the same successors as in `l`. -/
lemma children_node_left {a : ℕ} {l r : BinaryTree ℕ} (hd : (symmOrder (.node a l r)).Nodup)
    {v : ℕ} (hv : v ∈ symmOrder l) :
    children (treeEdges (.node a l r)) v = children (treeEdges l) v := by
  obtain ⟨-, -, hal, -, hlr⟩ := nodup_node_iff.mp hd
  ext w
  simp only [mem_children]
  refine ⟨fun h => ?_, fun h => mem_treeEdges_node.mpr (Or.inl h)⟩
  rcases mem_treeEdges_node.mp h with h | h | ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exact absurd (mem_of_mem_treeEdges h).1 (hlr _ hv)
  · simp only [Prod.mk.injEq] at h; exact absurd (h.1 ▸ hv) hal
  · simp only [Prod.mk.injEq] at h; exact absurd (h.1 ▸ hv) hal

/-- In `node a l r` with distinct labels, a label of `r` has the same successors as in `r`. -/
lemma children_node_right {a : ℕ} {l r : BinaryTree ℕ} (hd : (symmOrder (.node a l r)).Nodup)
    {v : ℕ} (hv : v ∈ symmOrder r) :
    children (treeEdges (.node a l r)) v = children (treeEdges r) v := by
  obtain ⟨-, -, -, har, hlr⟩ := nodup_node_iff.mp hd
  ext w
  simp only [mem_children]
  refine ⟨fun h => ?_, fun h => mem_treeEdges_node.mpr (Or.inr (Or.inl h))⟩
  rcases mem_treeEdges_node.mp h with h | h | ⟨_, h⟩ | ⟨_, h⟩
  · exact absurd hv (hlr _ (mem_of_mem_treeEdges h).1)
  · exact h
  · simp only [Prod.mk.injEq] at h; exact absurd (h.1 ▸ hv) har
  · simp only [Prod.mk.injEq] at h; exact absurd (h.1 ▸ hv) har

/-- In `node a l r` with distinct labels, the successors of `a` are the roots of `l` and `r`. -/
lemma children_node_root {a : ℕ} {l r : BinaryTree ℕ} (hd : (symmOrder (.node a l r)).Nodup) :
    children (treeEdges (.node a l r)) a = rootFinset l ∪ rootFinset r := by
  obtain ⟨-, -, hal, har, -⟩ := nodup_node_iff.mp hd
  ext w
  simp only [mem_children, mem_union, mem_rootFinset]
  constructor
  · intro h
    rcases mem_treeEdges_node.mp h with h | h | ⟨hl, h⟩ | ⟨hr, h⟩
    · exact absurd (mem_of_mem_treeEdges h).1 hal
    · exact absurd (mem_of_mem_treeEdges h).1 har
    · simp only [Prod.mk.injEq] at h; exact Or.inl ⟨hl, h.2⟩
    · simp only [Prod.mk.injEq] at h; exact Or.inr ⟨hr, h.2⟩
  · rintro (⟨hl, rfl⟩ | ⟨hr, rfl⟩)
    · exact mem_treeEdges_node.mpr (Or.inr (Or.inr (Or.inl ⟨hl, rfl⟩)))
    · exact mem_treeEdges_node.mpr (Or.inr (Or.inr (Or.inr ⟨hr, rfl⟩)))

/-- `rootFinset t` has at most one element. -/
lemma card_rootFinset_le (t : BinaryTree ℕ) : (rootFinset t).card ≤ 1 := by
  cases t <;> simp [rootFinset]

/-- In a binary tree with distinct labels, every vertex has at most two successors. -/
lemma card_children_le_two {t : BinaryTree ℕ} (hd : (symmOrder t).Nodup) (v : ℕ) :
    (children (treeEdges t) v).card ≤ 2 := by
  induction t with
  | nil => simp [children]
  | node a l r ihl ihr =>
    obtain ⟨hdl, hdr, -, -, -⟩ := nodup_node_iff.mp hd
    by_cases hva : v = a
    · subst hva
      rw [children_node_root hd]
      exact (card_union_le _ _).trans (add_le_add (card_rootFinset_le l) (card_rootFinset_le r))
    by_cases hvl : v ∈ symmOrder l
    · rw [children_node_left hd hvl]; exact ihl hdl
    by_cases hvr : v ∈ symmOrder r
    · rw [children_node_right hd hvr]; exact ihr hdr
    rw [children_eq_empty_of_not_mem]
    · simp
    · simp only [symmOrder, List.mem_append, List.mem_cons, not_or]
      exact ⟨hvl, hva, hvr⟩

/-- A binary tree is canonical if at every vertex a single successor is a left one, and of two
successors the one with the larger label is the left one. -/
def IsCanonical : BinaryTree ℕ → Prop
  | .nil => True
  | .node _ l r => (r = .nil ∨ rootLabel r < rootLabel l) ∧ IsCanonical l ∧ IsCanonical r

/-- The subtree hung on the left of a vertex with successors `c`: the one at its largest
successor. -/
def pickLeft (c : Finset ℕ) (g : ℕ → BinaryTree ℕ) : BinaryTree ℕ :=
  if h : c.Nonempty then g (c.max' h) else .nil

/-- The subtree hung on the right of a vertex with successors `c`: the one at its smallest
successor, when it has two. -/
def pickRight (c : Finset ℕ) (g : ℕ → BinaryTree ℕ) : BinaryTree ℕ :=
  if h : 1 < c.card then g (c.min' (card_pos.mp (by omega))) else .nil

/-- The canonical tree with edges `E` below the vertex `v`, built with a recursion budget given
by its second argument: the left successor of a vertex is its largest successor, the right
successor its smallest one when it has two. -/
def buildTree (E : Finset (ℕ × ℕ)) : ℕ → ℕ → BinaryTree ℕ
  | 0, _ => .nil
  | f + 1, v =>
    .node v (pickLeft (children E v) (buildTree E f)) (pickRight (children E v) (buildTree E f))

/-- `pickLeft c g` depends only on the values of `g` on `c`. -/
lemma pickLeft_congr {c : Finset ℕ} {g g' : ℕ → BinaryTree ℕ} (h : ∀ u ∈ c, g u = g' u) :
    pickLeft c g = pickLeft c g' := by
  unfold pickLeft
  split_ifs with hc
  · exact h _ (max'_mem _ _)
  · rfl

/-- `pickRight c g` depends only on the values of `g` on `c`. -/
lemma pickRight_congr {c : Finset ℕ} {g g' : ℕ → BinaryTree ℕ} (h : ∀ u ∈ c, g u = g' u) :
    pickRight c g = pickRight c g' := by
  unfold pickRight
  split_ifs with hc
  · exact h _ (min'_mem _ _)
  · rfl

/-- A vertex with no successors has an empty left subtree. -/
@[simp] lemma pickLeft_empty (g : ℕ → BinaryTree ℕ) : pickLeft ∅ g = .nil := by
  simp [pickLeft]

/-- A vertex with no successors has an empty right subtree. -/
@[simp] lemma pickRight_empty (g : ℕ → BinaryTree ℕ) : pickRight ∅ g = .nil := by
  simp [pickRight]

/-- A vertex whose only successor is `b` has the subtree at `b` on its left. -/
@[simp] lemma pickLeft_singleton (b : ℕ) (g : ℕ → BinaryTree ℕ) : pickLeft {b} g = g b := by
  simp [pickLeft]

/-- A vertex with a single successor has an empty right subtree. -/
@[simp] lemma pickRight_singleton (b : ℕ) (g : ℕ → BinaryTree ℕ) :
    pickRight {b} g = .nil := by
  simp [pickRight]

/-- A vertex with successors `c < b` has the subtree at `b` on its left. -/
lemma pickLeft_pair {b c : ℕ} (h : c < b) (g : ℕ → BinaryTree ℕ) :
    pickLeft ({b} ∪ {c}) g = g b := by
  have hne : ({b} ∪ {c} : Finset ℕ).Nonempty := by simp
  rw [pickLeft, dif_pos hne]
  congr 1
  refine le_antisymm (max'_le _ _ _ ?_) (le_max' _ _ (by simp))
  intro y hy
  simp only [mem_union, mem_singleton] at hy
  omega

/-- A vertex with successors `c < b` has the subtree at `c` on its right. -/
lemma pickRight_pair {b c : ℕ} (h : c < b) (g : ℕ → BinaryTree ℕ) :
    pickRight ({b} ∪ {c}) g = g c := by
  have hcard : 1 < ({b} ∪ {c} : Finset ℕ).card := by
    rw [card_union_of_disjoint (by simpa using h.ne')]; simp
  rw [pickRight, dif_pos hcard]
  congr 1
  refine le_antisymm (min'_le _ _ (by simp)) (le_min' _ _ _ ?_)
  intro y hy
  simp only [mem_union, mem_singleton] at hy
  omega

/-- `buildTree` only reads the successors of the vertices it visits. -/
lemma buildTree_congr {E E' : Finset (ℕ × ℕ)} {P : ℕ → Prop}
    (hc : ∀ w, P w → children E w = children E' w) (hs : ∀ w, P w → ∀ u ∈ children E' w, P u) :
    ∀ f v, P v → buildTree E f v = buildTree E' f v := by
  intro f
  induction f with
  | zero => intro v _; rfl
  | succ f ih =>
    intro v hv
    simp only [buildTree]
    rw [hc v hv]
    exact congrArg₂ (BinaryTree.node v) (pickLeft_congr fun u hu => ih u (hs v hv u hu))
      (pickRight_congr fun u hu => ih u (hs v hv u hu))

/-- In `node a l r` with distinct labels, the tree built below a label of `l` from the edges of
`node a l r` is the one built from the edges of `l`. -/
lemma buildTree_node_left {a : ℕ} {l r : BinaryTree ℕ} (hd : (symmOrder (.node a l r)).Nodup)
    (f : ℕ) {v : ℕ} (hv : v ∈ symmOrder l) :
    buildTree (treeEdges (.node a l r)) f v = buildTree (treeEdges l) f v :=
  buildTree_congr (P := (· ∈ symmOrder l)) (fun _ hw => children_node_left hd hw)
    (fun _ _ _ hu => mem_symmOrder_of_mem_children hu) f v hv

/-- In `node a l r` with distinct labels, the tree built below a label of `r` from the edges of
`node a l r` is the one built from the edges of `r`. -/
lemma buildTree_node_right {a : ℕ} {l r : BinaryTree ℕ} (hd : (symmOrder (.node a l r)).Nodup)
    (f : ℕ) {v : ℕ} (hv : v ∈ symmOrder r) :
    buildTree (treeEdges (.node a l r)) f v = buildTree (treeEdges r) f v :=
  buildTree_congr (P := (· ∈ symmOrder r)) (fun _ hw => children_node_right hd hw)
    (fun _ _ _ hu => mem_symmOrder_of_mem_children hu) f v hv

/-- A canonical tree with distinct labels is rebuilt from its edges and its root label. -/
theorem buildTree_treeEdges {t : BinaryTree ℕ} (hd : (symmOrder t).Nodup) (hc : IsCanonical t)
    (ht : t ≠ .nil) {f : ℕ} (hf : (symmOrder t).length ≤ f) :
    buildTree (treeEdges t) f (rootLabel t) = t := by
  induction t generalizing f with
  | nil => exact absurd rfl ht
  | node a l r ihl ihr =>
    obtain ⟨hdl, hdr, -, -, -⟩ := nodup_node_iff.mp hd
    obtain ⟨hcr, hcl, hcr'⟩ := hc
    simp only [symmOrder, List.length_append, List.length_cons] at hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hfl : (symmOrder l).length ≤ f := by omega
    have hfr : (symmOrder r).length ≤ f := by omega
    rw [rootLabel_node, buildTree, children_node_root hd]
    rcases l with _ | ⟨b, ll, lr⟩ <;> rcases r with _ | ⟨c, rl, rr⟩
    · simp [rootFinset]
    · simp [rootLabel] at hcr
    · have hch : rootFinset (.node b ll lr) ∪ rootFinset .nil = {b} := by simp [rootFinset]
      rw [hch, pickLeft_singleton, pickRight_singleton,
        buildTree_node_left hd f (by simp [symmOrder])]
      exact congrArg (BinaryTree.node a · .nil) (ihl hdl hcl (by simp) hfl)
    · have hcb : c < b := by simpa using hcr
      have hch : rootFinset (.node b ll lr) ∪ rootFinset (.node c rl rr) = {b} ∪ {c} := rfl
      rw [hch, pickLeft_pair hcb, pickRight_pair hcb,
        buildTree_node_left hd f (by simp [symmOrder]),
        buildTree_node_right hd f (by simp [symmOrder])]
      exact congrArg₂ (BinaryTree.node a) (ihl hdl hcl (by simp) hfl)
        (ihr hdr hcr' (by simp) hfr)

/-- The canonical form of a binary tree: at every vertex the two subtrees are interchanged when
needed to make the tree canonical. -/
def canonTree : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node a l r =>
    if r = .nil ∨ rootLabel r < rootLabel l then .node a (canonTree l) (canonTree r)
    else .node a (canonTree r) (canonTree l)

/-- The canonical form of `t` is empty if and only if `t` is. -/
lemma canonTree_eq_nil_iff {t : BinaryTree ℕ} : canonTree t = .nil ↔ t = .nil := by
  cases t with
  | nil => simp [canonTree]
  | node a l r => simp only [canonTree]; split_ifs <;> simp

/-- The canonical form of `t` has the same root label as `t`. -/
lemma rootLabel_canonTree (t : BinaryTree ℕ) : rootLabel (canonTree t) = rootLabel t := by
  cases t with
  | nil => rfl
  | node a l r => simp only [canonTree]; split_ifs <;> rfl

/-- The edge from `a` to the root of the canonical form of `t` is the edge from `a` to the root
of `t`. -/
lemma edgeTo_canonTree (a : ℕ) (t : BinaryTree ℕ) : edgeTo a (canonTree t) = edgeTo a t := by
  cases t with
  | nil => rfl
  | node b l r => simp only [canonTree]; split_ifs <;> rfl

/-- The labels of the canonical form of `t` in symmetric order are a permutation of those
of `t`. -/
lemma perm_symmOrder_canonTree (t : BinaryTree ℕ) :
    (symmOrder (canonTree t)).Perm (symmOrder t) := by
  induction t with
  | nil => exact List.Perm.refl _
  | node a l r ihl ihr =>
    simp only [canonTree]
    split_ifs
    · exact ihl.append (ihr.cons a)
    · simp only [symmOrder]
      exact List.perm_middle.trans
        ((((ihr.append ihl).trans List.perm_append_comm).cons a).trans List.perm_middle.symm)

/-- The canonical form of `t` has the same labels as `t`. -/
lemma mem_symmOrder_canonTree {t : BinaryTree ℕ} {y : ℕ} :
    y ∈ symmOrder (canonTree t) ↔ y ∈ symmOrder t :=
  (perm_symmOrder_canonTree t).mem_iff

/-- The canonical form of `t` has the same edges as `t`. -/
lemma treeEdges_canonTree (t : BinaryTree ℕ) : treeEdges (canonTree t) = treeEdges t := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [canonTree]
    split_ifs
    · rw [treeEdges_node, treeEdges_node, ihl, ihr, edgeTo_canonTree, edgeTo_canonTree]
    · rw [treeEdges_node, treeEdges_node, ihl, ihr, edgeTo_canonTree, edgeTo_canonTree]
      ext e
      simp only [mem_union]
      tauto

/-- The canonical form of an increasing tree is increasing. -/
lemma isIncreasing_canonTree {t : BinaryTree ℕ} (ht : IsIncreasing t) :
    IsIncreasing (canonTree t) := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    obtain ⟨hal, har, hl, hr⟩ := ht
    simp only [canonTree]
    split_ifs
    · exact ⟨fun b hb => hal b (mem_symmOrder_canonTree.mp hb),
        fun b hb => har b (mem_symmOrder_canonTree.mp hb), ihl hl, ihr hr⟩
    · exact ⟨fun b hb => har b (mem_symmOrder_canonTree.mp hb),
        fun b hb => hal b (mem_symmOrder_canonTree.mp hb), ihr hr, ihl hl⟩

/-- The canonical form of a tree with distinct labels is canonical. -/
lemma isCanonical_canonTree {t : BinaryTree ℕ} (hd : (symmOrder t).Nodup) :
    IsCanonical (canonTree t) := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    obtain ⟨hdl, hdr, -, -, hlr⟩ := nodup_node_iff.mp hd
    simp only [canonTree]
    split_ifs with h
    · refine ⟨?_, ihl hdl, ihr hdr⟩
      rwa [canonTree_eq_nil_iff, rootLabel_canonTree, rootLabel_canonTree]
    · refine ⟨?_, ihr hdr, ihl hdl⟩
      rw [canonTree_eq_nil_iff, rootLabel_canonTree, rootLabel_canonTree]
      rw [not_or, not_lt] at h
      by_cases hl : l = .nil
      · exact Or.inl hl
      · refine Or.inr (lt_of_le_of_ne h.2 fun he => ?_)
        exact hlr _ (rootLabel_mem hl) (he ▸ rootLabel_mem h.1)

/-- Attach a new leaf `b` to the vertex `v`: as its left successor if it has none, otherwise as
its right successor. -/
def addLeaf (v b : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node a l r =>
    if a = v then
      (if l = .nil then .node a (.node b .nil .nil) r else .node a l (.node b .nil .nil))
    else .node a (addLeaf v b l) (addLeaf v b r)

/-- Attaching a leaf to a vertex that is not a label of `t` leaves `t` unchanged. -/
lemma addLeaf_of_not_mem {v b : ℕ} {t : BinaryTree ℕ} (hv : v ∉ symmOrder t) :
    addLeaf v b t = t := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [symmOrder, List.mem_append, List.mem_cons, not_or] at hv
    simp only [addLeaf, if_neg (Ne.symm hv.2.1), ihl hv.1, ihr hv.2.2]

/-- Attaching a leaf to `t` does not change the edge from `a` to the root of `t`. -/
lemma edgeTo_addLeaf (a v b : ℕ) (t : BinaryTree ℕ) : edgeTo a (addLeaf v b t) = edgeTo a t := by
  cases t with
  | nil => rfl
  | node c l r => simp only [addLeaf]; split_ifs <;> rfl

/-- A label of `addLeaf v b t` is `b` or a label of `t`. -/
lemma mem_symmOrder_addLeaf {v b : ℕ} {t : BinaryTree ℕ} {y : ℕ}
    (hy : y ∈ symmOrder (addLeaf v b t)) : y = b ∨ y ∈ symmOrder t := by
  induction t with
  | nil => exact Or.inr hy
  | node a l r ihl ihr =>
    simp only [addLeaf] at hy
    simp only [symmOrder, List.mem_append, List.mem_cons] at hy ⊢
    split_ifs at hy with h1 h2
    · simp only [symmOrder, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        false_or] at hy
      tauto
    · simp only [symmOrder, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        false_or] at hy
      tauto
    · simp only [symmOrder, List.mem_append, List.mem_cons] at hy
      rcases hy with hy | hy | hy
      · rcases ihl hy with h | h <;> tauto
      · tauto
      · rcases ihr hy with h | h <;> tauto

/-- Attaching to an increasing tree a leaf larger than all of its labels gives an increasing
tree. -/
lemma isIncreasing_addLeaf {v b : ℕ} {t : BinaryTree ℕ} (ht : IsIncreasing t)
    (hb : ∀ y ∈ symmOrder t, y < b) : IsIncreasing (addLeaf v b t) := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    obtain ⟨hal, har, hl, hr⟩ := ht
    have hab : a < b := hb a (by simp [symmOrder])
    have hleaf : IsIncreasing (.node b .nil .nil) := ⟨by simp [symmOrder], by simp [symmOrder],
      trivial, trivial⟩
    simp only [addLeaf]
    split_ifs
    · exact ⟨by simpa [symmOrder] using hab, har, hleaf, hr⟩
    · exact ⟨hal, by simpa [symmOrder] using hab, hl, hleaf⟩
    · refine ⟨fun y hy => ?_, fun y hy => ?_, ihl hl fun y hy => hb y (by simp [symmOrder, hy]),
        ihr hr fun y hy => hb y (by simp [symmOrder, hy])⟩
      · rcases mem_symmOrder_addLeaf hy with rfl | hy
        · exact hab
        · exact hal y hy
      · rcases mem_symmOrder_addLeaf hy with rfl | hy
        · exact hab
        · exact har y hy

/-- If the root `a` of a tree with distinct labels has at most one successor, one of its subtrees
is empty. -/
lemma eq_nil_or_eq_nil_of_card_children_root_le_one {a : ℕ} {l r : BinaryTree ℕ}
    (hd : (symmOrder (.node a l r)).Nodup)
    (hc : (children (treeEdges (.node a l r)) a).card ≤ 1) : l = .nil ∨ r = .nil := by
  obtain ⟨-, -, -, -, hlr⟩ := nodup_node_iff.mp hd
  rw [children_node_root hd] at hc
  by_contra hne
  rw [not_or] at hne
  rw [card_union_of_disjoint] at hc
  · rcases l with _ | ⟨c, _, _⟩
    · exact hne.1 rfl
    rcases r with _ | ⟨d, _, _⟩
    · exact hne.2 rfl
    simp [rootFinset] at hc
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_rootFinset] at hx hx'
    exact hlr _ (hx.2 ▸ rootLabel_mem hx.1) (hx'.2 ▸ rootLabel_mem hx'.1)

/-- Attaching a leaf `b` to the root `a` of a tree one of whose subtrees is empty adds `b` to the
labels and the edge `(a, b)` to the edges. -/
lemma addLeaf_root_spec {a b : ℕ} {l r : BinaryTree ℕ} (hlr : l = .nil ∨ r = .nil) :
    (symmOrder (addLeaf a b (.node a l r))).Perm (b :: symmOrder (.node a l r)) ∧
      treeEdges (addLeaf a b (.node a l r)) = insert (a, b) (treeEdges (.node a l r)) := by
  simp only [addLeaf, if_true]
  split_ifs with hl
  · subst hl
    refine ⟨by simp [symmOrder], ?_⟩
    simp only [treeEdges_node, treeEdges_nil, edgeTo, empty_union, union_empty]
    ext e
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  · have hr : r = .nil := hlr.resolve_left hl
    subst hr
    refine ⟨?_, ?_⟩
    · simp only [symmOrder]
      simpa [List.append_assoc] using List.perm_append_singleton b (symmOrder l ++ [a])
    · simp only [treeEdges_node, treeEdges_nil, edgeTo, union_empty]
      ext e
      simp only [mem_union, mem_insert, mem_singleton]
      tauto

/-- Attaching a leaf `b` to a vertex `v` with at most one successor adds `b` to the labels and
the edge `(v, b)` to the edges. -/
lemma addLeaf_spec {v b : ℕ} {t : BinaryTree ℕ} (hd : (symmOrder t).Nodup)
    (hv : v ∈ symmOrder t) (hc : (children (treeEdges t) v).card ≤ 1) :
    (symmOrder (addLeaf v b t)).Perm (b :: symmOrder t) ∧
      treeEdges (addLeaf v b t) = insert (v, b) (treeEdges t) := by
  induction t with
  | nil => simp [symmOrder] at hv
  | node a l r ihl ihr =>
    obtain ⟨hdl, hdr, hal, har, hlr⟩ := nodup_node_iff.mp hd
    by_cases hav : a = v
    · subst hav
      exact addLeaf_root_spec (eq_nil_or_eq_nil_of_card_children_root_le_one hd hc)
    · have hv' := hv
      simp only [symmOrder, List.mem_append, List.mem_cons] at hv'
      simp only [addLeaf, if_neg hav]
      rcases hv' with hvl | rfl | hvr
      · have hvr : v ∉ symmOrder r := hlr _ hvl
        rw [addLeaf_of_not_mem hvr, children_node_left hd hvl] at *
        obtain ⟨h1, h2⟩ := ihl hdl hvl hc
        refine ⟨?_, ?_⟩
        · simp only [symmOrder]
          exact h1.append_right _
        · rw [treeEdges_node, treeEdges_node, h2, edgeTo_addLeaf]
          simp only [insert_union]
      · exact absurd rfl hav
      · have hvl : v ∉ symmOrder l := fun h => hlr _ h hvr
        rw [addLeaf_of_not_mem hvl, children_node_right hd hvr] at *
        obtain ⟨h1, h2⟩ := ihr hdr hvr hc
        refine ⟨?_, ?_⟩
        · simp only [symmOrder]
          exact ((h1.cons a).append_left _).trans ((List.perm_middle.trans
            (List.perm_middle.cons a)).trans ((List.Perm.swap b a _).trans
            (List.perm_middle.symm.cons b)))
        · rw [treeEdges_node, treeEdges_node, h2, edgeTo_addLeaf]
          ext e
          simp only [mem_union, mem_insert]
          tauto

/-! ### Relabelling -/

section map

variable {f g : ℕ → ℕ}

/-- Relabelling `node a l r` along `f` relabels its root and both of its subtrees. -/
lemma map_node' (a : ℕ) (l r : BinaryTree ℕ) :
    (BinaryTree.node a l r).map f = .node (f a) (l.map f) (r.map f) := rfl

/-- The labels of `t.map f` in symmetric order are the images under `f` of those of `t`. -/
lemma symmOrder_map (t : BinaryTree ℕ) : symmOrder (t.map f) = (symmOrder t).map f := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr => simp [map_node', symmOrder, ihl, ihr]

/-- A relabelled tree `t.map f` is empty if and only if `t` is. -/
lemma map_eq_nil_iff {t : BinaryTree ℕ} : t.map f = .nil ↔ t = .nil := by
  cases t <;> simp [map_node']; rfl

/-- The root label of `t.map f`, for `t` nonempty, is the image under `f` of the root label
of `t`. -/
lemma rootLabel_map {t : BinaryTree ℕ} (ht : t ≠ .nil) : rootLabel (t.map f) = f (rootLabel t) := by
  cases t with
  | nil => exact absurd rfl ht
  | node a l r => rfl

/-- Relabelling an increasing tree along a map strictly increasing on its labels gives an
increasing tree. -/
lemma isIncreasing_map {t : BinaryTree ℕ}
    (hf : ∀ x ∈ symmOrder t, ∀ y ∈ symmOrder t, x < y → f x < f y) (ht : IsIncreasing t) :
    IsIncreasing (t.map f) := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    obtain ⟨hal, har, hl, hr⟩ := ht
    have ha : a ∈ symmOrder (.node a l r) := by simp [symmOrder]
    have hl' : ∀ x ∈ symmOrder l, x ∈ symmOrder (.node a l r) := by simp_all [symmOrder]
    have hr' : ∀ x ∈ symmOrder r, x ∈ symmOrder (.node a l r) := by simp_all [symmOrder]
    refine ⟨?_, ?_, ihl (fun x hx y hy => hf x (hl' x hx) y (hl' y hy)) hl,
      ihr (fun x hx y hy => hf x (hr' x hx) y (hr' y hy)) hr⟩
    · intro b hb
      rw [symmOrder_map, List.mem_map] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      exact hf a ha x (hl' x hx) (hal x hx)
    · intro b hb
      rw [symmOrder_map, List.mem_map] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      exact hf a ha x (hr' x hx) (har x hx)

/-- Relabelling a canonical tree along a map strictly increasing on its labels gives a canonical
tree. -/
lemma isCanonical_map {t : BinaryTree ℕ}
    (hf : ∀ x ∈ symmOrder t, ∀ y ∈ symmOrder t, x < y → f x < f y) (ht : IsCanonical t) :
    IsCanonical (t.map f) := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    obtain ⟨hc, hl, hr⟩ := ht
    have hl' : ∀ x ∈ symmOrder l, x ∈ symmOrder (.node a l r) := by simp_all [symmOrder]
    have hr' : ∀ x ∈ symmOrder r, x ∈ symmOrder (.node a l r) := by simp_all [symmOrder]
    refine ⟨?_, ihl (fun x hx y hy => hf x (hl' x hx) y (hl' y hy)) hl,
      ihr (fun x hx y hy => hf x (hr' x hx) y (hr' y hy)) hr⟩
    rcases hc with rfl | hc
    · exact Or.inl rfl
    · by_cases hrn : r = .nil
      · exact Or.inl (by rw [hrn]; rfl)
      by_cases hln : l = .nil
      · subst hln; simp [rootLabel] at hc
      refine Or.inr ?_
      rw [rootLabel_map hrn, rootLabel_map hln]
      exact hf _ (hr' _ (rootLabel_mem hrn)) _ (hl' _ (rootLabel_mem hln)) hc

/-- Relabelling `t` along `f` and then along a left inverse of `f` on the labels of `t` gives
back `t`. -/
lemma map_map_of_leftInvOn {t : BinaryTree ℕ} (h : ∀ x ∈ symmOrder t, g (f x) = x) :
    (t.map f).map g = t := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [map_node']
    rw [h a (by simp [symmOrder]), ihl fun x hx => h x (by simp [symmOrder, hx]),
      ihr fun x hx => h x (by simp [symmOrder, hx])]

end map

/-! ### Canonical increasing trees on a label set -/

/-- `t` is a canonical increasing tree whose labels are the elements of `A`, each once. -/
def IsCanonicalTreeOn (A : Finset ℕ) (t : BinaryTree ℕ) : Prop :=
  IsIncreasing t ∧ IsCanonical t ∧ (symmOrder t).Nodup ∧ (symmOrder t).toFinset = A

/-- The labels of a canonical increasing tree on `A` are the elements of `A`. -/
lemma IsCanonicalTreeOn.mem_iff {A : Finset ℕ} {t : BinaryTree ℕ} (h : IsCanonicalTreeOn A t)
    {x : ℕ} : x ∈ symmOrder t ↔ x ∈ A := by
  rw [← h.2.2.2, List.mem_toFinset]

/-- A canonical increasing tree on `A` has `#A` vertices. -/
lemma IsCanonicalTreeOn.length {A : Finset ℕ} {t : BinaryTree ℕ} (h : IsCanonicalTreeOn A t) :
    (symmOrder t).length = A.card := by
  rw [← h.2.2.2, List.toFinset_card_of_nodup h.2.2.1]

/-- A canonical increasing tree on a nonempty set is nonempty. -/
lemma IsCanonicalTreeOn.ne_nil {A : Finset ℕ} {t : BinaryTree ℕ} (h : IsCanonicalTreeOn A t)
    (hA : A.Nonempty) : t ≠ .nil := by
  rintro rfl
  obtain ⟨x, hx⟩ := hA
  simpa [symmOrder] using h.mem_iff.mpr hx

open Classical in
/-- The canonical increasing trees with label set `A`. -/
noncomputable def canonicalTrees (A : Finset ℕ) : Finset (BinaryTree ℕ) :=
  (insert .nil (((A ×ˢ A).powerset ×ˢ A).image fun x => buildTree x.1 A.card x.2)).filter
    (IsCanonicalTreeOn A)

/-- The elements of `canonicalTrees A` are exactly the canonical increasing trees on `A`. -/
lemma mem_canonicalTrees {A : Finset ℕ} {t : BinaryTree ℕ} :
    t ∈ canonicalTrees A ↔ IsCanonicalTreeOn A t := by
  classical
  unfold canonicalTrees
  rw [mem_filter, and_iff_right_iff_imp]
  intro h
  rw [mem_insert]
  by_cases ht : t = .nil
  · exact Or.inl ht
  refine Or.inr (mem_image.mpr ⟨(treeEdges t, rootLabel t), ?_, ?_⟩)
  · simp only [mem_product, mem_powerset]
    refine ⟨fun e he => ?_, h.mem_iff.mp (rootLabel_mem ht)⟩
    have := mem_of_mem_treeEdges he
    exact mem_product.mpr ⟨h.mem_iff.mp this.1, h.mem_iff.mp this.2⟩
  · exact buildTree_treeEdges h.2.2.1 h.2.1 ht h.length.le

/-- Relabelling a canonical increasing tree on `A` along a map strictly increasing on `A` and
onto `B` gives a canonical increasing tree on `B`. -/
lemma IsCanonicalTreeOn.map {A B : Finset ℕ} {f : ℕ → ℕ} {t : BinaryTree ℕ}
    (ht : IsCanonicalTreeOn A t) (hf : ∀ x ∈ A, ∀ y ∈ A, x < y → f x < f y)
    (hfB : ∀ x ∈ A, f x ∈ B) (hsurj : ∀ y ∈ B, ∃ x ∈ A, f x = y) :
    IsCanonicalTreeOn B (t.map f) := by
  have hf' : ∀ x ∈ symmOrder t, ∀ y ∈ symmOrder t, x < y → f x < f y :=
    fun x hx y hy => hf x (ht.mem_iff.mp hx) y (ht.mem_iff.mp hy)
  refine ⟨isIncreasing_map hf' ht.1, isCanonical_map hf' ht.2.1, ?_, ?_⟩
  · rw [symmOrder_map]
    refine ht.2.2.1.map_on fun x hx y hy hxy => ?_
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (hf' x hx y hy h).ne
    · exact h
    · exact absurd hxy (hf' y hy x hx h).ne'
  · ext y
    rw [List.mem_toFinset, symmOrder_map, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hfB x (ht.mem_iff.mp hx)
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      exact ⟨x, ht.mem_iff.mpr hx, rfl⟩

/-- Relabelling along a strictly increasing bijection `A → B` matches the canonical trees on `A`
with those on `B`. -/
lemma card_canonicalTrees_of_bij {A B : Finset ℕ} {f g : ℕ → ℕ}
    (hf : ∀ x ∈ A, ∀ y ∈ A, x < y → f x < f y) (hg : ∀ x ∈ B, ∀ y ∈ B, x < y → g x < g y)
    (hfB : ∀ x ∈ A, f x ∈ B) (hgA : ∀ x ∈ B, g x ∈ A)
    (hgf : ∀ x ∈ A, g (f x) = x) (hfg : ∀ x ∈ B, f (g x) = x) :
    (canonicalTrees A).card = (canonicalTrees B).card := by
  refine card_nbij' (BinaryTree.map f) (BinaryTree.map g) (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => ?_) (fun t ht => ?_)
  · exact mem_canonicalTrees.mpr
      ((mem_canonicalTrees.mp ht).map hf hfB fun y hy => ⟨g y, hgA y hy, hfg y hy⟩)
  · exact mem_canonicalTrees.mpr
      ((mem_canonicalTrees.mp ht).map hg hgA fun y hy => ⟨f y, hfB y hy, hgf y hy⟩)
  · exact map_map_of_leftInvOn fun x hx =>
      hgf x ((mem_canonicalTrees.mp ht).mem_iff.mp hx)
  · exact map_map_of_leftInvOn fun x hx =>
      hfg x ((mem_canonicalTrees.mp ht).mem_iff.mp hx)

/-- The number of canonical increasing trees on a label set depends only on its size. -/
theorem card_canonicalTrees_congr {A B : Finset ℕ} (h : A.card = B.card) :
    (canonicalTrees A).card = (canonicalTrees B).card := by
  classical
  let φ : A ≃o B := (A.orderIsoOfFin rfl).symm.trans (B.orderIsoOfFin h.symm)
  let f : ℕ → ℕ := fun x => if hx : x ∈ A then (φ ⟨x, hx⟩ : ℕ) else 0
  let g : ℕ → ℕ := fun y => if hy : y ∈ B then (φ.symm ⟨y, hy⟩ : ℕ) else 0
  refine card_canonicalTrees_of_bij (f := f) (g := g) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [f, dif_pos hx, dif_pos hy]
    exact φ.strictMono (show (⟨x, hx⟩ : A) < ⟨y, hy⟩ from hxy)
  · intro x hx y hy hxy
    simp only [g, dif_pos hx, dif_pos hy]
    exact φ.symm.strictMono (show (⟨x, hx⟩ : B) < ⟨y, hy⟩ from hxy)
  · intro x hx
    simp only [f, dif_pos hx]
    exact (φ ⟨x, hx⟩).2
  · intro x hx
    simp only [g, dif_pos hx]
    exact (φ.symm ⟨x, hx⟩).2
  · intro x hx
    simp only [f, g, dif_pos hx, (φ ⟨x, hx⟩).2, dif_pos]
    simp
  · intro x hx
    simp only [f, g, dif_pos hx, (φ.symm ⟨x, hx⟩).2, dif_pos]
    simp

/-- The label set of `node a l r` consists of `a` and the labels of `l` and of `r`. -/
lemma toFinset_symmOrder_node (a : ℕ) (l r : BinaryTree ℕ) :
    (symmOrder (.node a l r)).toFinset =
      insert a ((symmOrder l).toFinset ∪ (symmOrder r).toFinset) := by
  ext x
  simp only [symmOrder, List.mem_toFinset, List.mem_append, List.mem_cons, mem_insert, mem_union]
  tauto

/-- A canonical increasing tree on `A` with root `a = min A` either has a single successor, a
canonical increasing tree on `A.erase a`, or two: a right one canonical on some `S ⊂ A.erase a`
containing the second smallest label `m`, and a left one canonical on `A.erase a \ S`. -/
theorem IsCanonicalTreeOn.eq_node_or {A : Finset ℕ} {a m : ℕ} {t : BinaryTree ℕ}
    (ht : IsCanonicalTreeOn A t) (ha : a ∈ A) (hamin : ∀ x ∈ A, a ≤ x) (hm : m ∈ A.erase a)
    (hmmin : ∀ x ∈ A.erase a, m ≤ x) :
    (∃ L, IsCanonicalTreeOn (A.erase a) L ∧ t = .node a L .nil) ∨
      ∃ S L R, S ⊆ A.erase a ∧ m ∈ S ∧ S ≠ A.erase a ∧ IsCanonicalTreeOn S R ∧
        IsCanonicalTreeOn (A.erase a \ S) L ∧ t = .node a L R := by
  have htn := ht.ne_nil ⟨a, ha⟩
  rcases t with _ | ⟨a0, L, R⟩
  · exact absurd rfl htn
  have ha0A : a0 ∈ A := ht.mem_iff.mp (by simp [symmOrder])
  have ha0 : a0 = a := le_antisymm (rootLabel_le ht.1 (ht.mem_iff.mpr ha)) (hamin a0 ha0A)
  subst a0
  obtain ⟨⟨_, _, hil, hir⟩, ⟨hc, hcl, hcr⟩, hnd, -⟩ := id ht
  obtain ⟨hdl, hdr, hal, har, hlr⟩ := nodup_node_iff.mp hnd
  have hLA : ∀ x ∈ symmOrder L, x ∈ A.erase a := fun x hx =>
    mem_erase.mpr ⟨fun h => hal (h ▸ hx), ht.mem_iff.mp (by simp [symmOrder, hx])⟩
  have hRA : ∀ x ∈ symmOrder R, x ∈ A.erase a := fun x hx =>
    mem_erase.mpr ⟨fun h => har (h ▸ hx), ht.mem_iff.mp (by simp [symmOrder, hx])⟩
  have hA'mem : ∀ x ∈ A.erase a, x ∈ symmOrder L ∨ x ∈ symmOrder R := by
    intro x hx
    have := ht.mem_iff.mpr (mem_of_mem_erase hx)
    simp only [symmOrder, List.mem_append, List.mem_cons] at this
    rcases this with h | h | h
    · exact Or.inl h
    · exact absurd h (ne_of_mem_erase hx)
    · exact Or.inr h
  by_cases hR : R = .nil
  · subst hR
    refine Or.inl ⟨L, ⟨hil, hcl, hdl, ?_⟩, rfl⟩
    ext x
    rw [List.mem_toFinset]
    exact ⟨hLA x, fun hx => (hA'mem x hx).resolve_right (by simp [symmOrder])⟩
  have hlt := hc.resolve_left hR
  have hL : L ≠ .nil := by rintro rfl; simp [rootLabel] at hlt
  refine Or.inr ⟨(symmOrder R).toFinset, L, R, fun x hx => hRA x (List.mem_toFinset.mp hx), ?_,
    fun heq => ?_, ⟨hir, hcr, hdr, rfl⟩, ⟨hil, hcl, hdl, ?_⟩, rfl⟩
  · refine List.mem_toFinset.mpr ((hA'mem m hm).resolve_left fun hmL => ?_)
    have h1 := rootLabel_le hil hmL
    have h2 := hmmin _ (hRA _ (rootLabel_mem hR))
    omega
  · have h1 : rootLabel L ∈ (symmOrder R).toFinset := heq ▸ hLA _ (rootLabel_mem hL)
    exact hlr _ (rootLabel_mem hL) (List.mem_toFinset.mp h1)
  · ext x
    rw [List.mem_toFinset, mem_sdiff, List.mem_toFinset]
    exact ⟨fun hx => ⟨hLA x hx, hlr x hx⟩, fun hx => (hA'mem x hx.1).resolve_right hx.2⟩

/-- Attaching a canonical increasing tree on `A.erase a` as the single successor of a root
`a = min A` gives a canonical increasing tree on `A`. -/
theorem isCanonicalTreeOn_node_nil {A : Finset ℕ} {a : ℕ} {L : BinaryTree ℕ} (ha : a ∈ A)
    (hamin : ∀ x ∈ A, a ≤ x) (hLc : IsCanonicalTreeOn (A.erase a) L) :
    IsCanonicalTreeOn A (.node a L .nil) := by
  have hlt : ∀ x ∈ symmOrder L, a < x := fun x hx =>
    have hx := hLc.mem_iff.mp hx
    lt_of_le_of_ne (hamin x (mem_of_mem_erase hx)) (Ne.symm (ne_of_mem_erase hx))
  refine ⟨⟨hlt, by simp [symmOrder], hLc.1, trivial⟩, ⟨Or.inl rfl, hLc.2.1, trivial⟩,
    nodup_node_iff.mpr ⟨hLc.2.2.1, List.nodup_nil, fun h => lt_irrefl a (hlt a h),
      by simp [symmOrder], by simp [symmOrder]⟩, ?_⟩
  rw [toFinset_symmOrder_node, hLc.2.2.2]
  simp [symmOrder, insert_erase ha]

/-- Attaching to a root `a = min A` a right subtree canonical on some `S ⊂ A.erase a` containing
the second smallest label `m` of `A`, and a left subtree canonical on `A.erase a \ S`, gives a
canonical increasing tree on `A`. -/
theorem isCanonicalTreeOn_node {A S : Finset ℕ} {a m : ℕ} {L R : BinaryTree ℕ} (ha : a ∈ A)
    (hamin : ∀ x ∈ A, a ≤ x) (hmmin : ∀ x ∈ A.erase a, m ≤ x) (hSA : S ⊆ A.erase a)
    (hmS : m ∈ S) (hSne : S ≠ A.erase a) (hRc : IsCanonicalTreeOn S R)
    (hLc : IsCanonicalTreeOn (A.erase a \ S) L) : IsCanonicalTreeOn A (.node a L R) := by
  have hltA' : ∀ x ∈ A.erase a, a < x := fun x hx =>
    lt_of_le_of_ne (hamin x (mem_of_mem_erase hx)) (Ne.symm (ne_of_mem_erase hx))
  have hRA : ∀ x ∈ symmOrder R, x ∈ A.erase a := fun x hx => hSA (hRc.mem_iff.mp hx)
  have hLA : ∀ x ∈ symmOrder L, x ∈ A.erase a := fun x hx =>
    (mem_sdiff.mp (hLc.mem_iff.mp hx)).1
  have hRne : R ≠ .nil := hRc.ne_nil ⟨m, hmS⟩
  have hLne : L ≠ .nil :=
    hLc.ne_nil (sdiff_nonempty.mpr fun hsub => hSne (Subset.antisymm hSA hsub))
  have hrootR : rootLabel R = m := le_antisymm (rootLabel_le hRc.1 (hRc.mem_iff.mpr hmS))
    (hmmin _ (hRA _ (rootLabel_mem hRne)))
  have hrootL := mem_sdiff.mp (hLc.mem_iff.mp (rootLabel_mem hLne))
  have hmL : m < rootLabel L := lt_of_le_of_ne (hmmin _ hrootL.1) (fun h => hrootL.2 (h ▸ hmS))
  refine ⟨⟨fun x hx => hltA' x (hLA x hx), fun x hx => hltA' x (hRA x hx), hLc.1, hRc.1⟩,
    ⟨Or.inr (hrootR ▸ hmL), hLc.2.1, hRc.2.1⟩,
    nodup_node_iff.mpr ⟨hLc.2.2.1, hRc.2.2.1, fun h => lt_irrefl a (hltA' a (hLA a h)),
      fun h => lt_irrefl a (hltA' a (hRA a h)), fun x hx hxR =>
        (mem_sdiff.mp (hLc.mem_iff.mp hx)).2 (hRc.mem_iff.mp hxR)⟩, ?_⟩
  rw [toFinset_symmOrder_node, hLc.2.2.2, hRc.2.2.2, sdiff_union_of_subset hSA, insert_erase ha]

/-- Splitting a canonical increasing tree on `A` at its root `a = min A`: either the root has a
single successor, or it has two, and the right subtree holds the second smallest label `m`. -/
theorem card_canonicalTrees_split {A : Finset ℕ} {a m : ℕ} (ha : a ∈ A)
    (hamin : ∀ x ∈ A, a ≤ x) (hm : m ∈ A.erase a) (hmmin : ∀ x ∈ A.erase a, m ≤ x) :
    (canonicalTrees A).card = (canonicalTrees (A.erase a)).card +
      ∑ S ∈ (A.erase a).powerset.filter (fun S => m ∈ S ∧ S ≠ A.erase a),
        (canonicalTrees S).card * (canonicalTrees (A.erase a \ S)).card := by
  classical
  set A' := A.erase a with hA'
  set P := A'.powerset.filter (fun S => m ∈ S ∧ S ≠ A') with hP
  have hsplit : canonicalTrees A = (canonicalTrees A').image (fun L => .node a L .nil) ∪
      P.biUnion (fun S => (canonicalTrees S ×ˢ canonicalTrees (A' \ S)).image
        (fun p => .node a p.2 p.1)) := by
    ext t
    rw [mem_canonicalTrees, mem_union, mem_image, mem_biUnion]
    refine ⟨fun ht => ?_, ?_⟩
    · rcases ht.eq_node_or ha hamin hm hmmin with
        ⟨L, hL, rfl⟩ | ⟨S, L, R, hSA, hmS, hSne, hR, hL, rfl⟩
      · exact Or.inl ⟨L, mem_canonicalTrees.mpr hL, rfl⟩
      · refine Or.inr ⟨S, ?_, mem_image.mpr ⟨(R, L), ?_, rfl⟩⟩
        · rw [hP, mem_filter, mem_powerset]
          exact ⟨hSA, hmS, hSne⟩
        · exact mem_product.mpr ⟨mem_canonicalTrees.mpr hR, mem_canonicalTrees.mpr hL⟩
    · rintro (⟨L, hL, rfl⟩ | ⟨S, hS, ht⟩)
      · exact isCanonicalTreeOn_node_nil ha hamin (mem_canonicalTrees.mp hL)
      · obtain ⟨⟨R, L⟩, hp, rfl⟩ := mem_image.mp ht
        rw [hP, mem_filter, mem_powerset] at hS
        rw [mem_product] at hp
        exact isCanonicalTreeOn_node ha hamin hmmin hS.1 hS.2.1 hS.2.2
          (mem_canonicalTrees.mp hp.1) (mem_canonicalTrees.mp hp.2)
  have hinj1 : Function.Injective (fun L : BinaryTree ℕ => BinaryTree.node a L .nil) :=
    fun _ _ h => (BinaryTree.node.inj h).2.1
  have hinj2 : Function.Injective
      (fun p : BinaryTree ℕ × BinaryTree ℕ => BinaryTree.node a p.2 p.1) :=
    fun p q h => Prod.ext (BinaryTree.node.inj h).2.2 (BinaryTree.node.inj h).2.1
  have hRne : ∀ S ∈ P, ∀ p ∈ canonicalTrees S ×ˢ canonicalTrees (A' \ S), p.1 ≠ .nil := by
    intro S hS p hp
    rw [hP, mem_filter] at hS
    exact (mem_canonicalTrees.mp (mem_product.mp hp).1).ne_nil ⟨m, hS.2.1⟩
  rw [hsplit, card_union_of_disjoint, card_image_of_injective _ hinj1, card_biUnion]
  · congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [card_image_of_injective _ hinj2, card_product]
  · intro S hS S' hS' hne
    rw [Function.onFun, disjoint_left]
    intro t ht ht'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨q, hq, hpq⟩ := mem_image.mp ht'
    have h1 : q.1 = p.1 := (BinaryTree.node.inj hpq).2.2
    have h2 := (mem_canonicalTrees.mp (mem_product.mp hp).1).2.2.2
    have h3 := (mem_canonicalTrees.mp (mem_product.mp hq).1).2.2.2
    exact hne (h2.symm.trans (h1 ▸ h3))
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨L, -, rfl⟩ := mem_image.mp ht
    obtain ⟨S, hS, ht'⟩ := mem_biUnion.mp ht'
    obtain ⟨p, hp, hpt⟩ := mem_image.mp ht'
    exact hRne S hS p hp (BinaryTree.node.inj hpt).2.2

/-- The number of canonical increasing trees on `[n]`. -/
noncomputable def numCanonicalTrees (n : ℕ) : ℕ := (canonicalTrees (Icc 1 n)).card

/-- The number of canonical increasing trees on `A` is `numCanonicalTrees #A`. -/
lemma card_canonicalTrees (A : Finset ℕ) :
    (canonicalTrees A).card = numCanonicalTrees A.card :=
  card_canonicalTrees_congr (by simp)

/-- Summing a function of the size over the subsets of `B` that contain `m ∉ B` and are not all
of `insert m B`. -/
lemma sum_filter_powerset_insert {B : Finset ℕ} {m : ℕ} (hm : m ∉ B) (F : ℕ → ℕ) :
    ∑ S ∈ (insert m B).powerset.filter (fun S => m ∈ S ∧ S ≠ insert m B), F S.card =
      ∑ j ∈ range B.card, B.card.choose j * F (j + 1) := by
  classical
  have h1 : ∑ S ∈ (insert m B).powerset.filter (fun S => m ∈ S ∧ S ≠ insert m B), F S.card =
      ∑ T ∈ B.powerset, (if T.card ≠ B.card then F (T.card + 1) else 0) := by
    rw [← sum_filter]
    refine sum_nbij' (fun S => S.erase m) (insert m) (fun S hS => ?_) (fun T hT => ?_)
      (fun S hS => ?_) (fun T hT => ?_) (fun S hS => ?_)
    · simp only [mem_filter, mem_powerset] at hS ⊢
      have hsub : S.erase m ⊆ B := fun x hx => by
        have := hS.1 (mem_of_mem_erase hx)
        rw [mem_insert] at this
        exact this.resolve_left (ne_of_mem_erase hx)
      refine ⟨hsub, fun hc => hS.2.2 ?_⟩
      rw [← insert_erase hS.2.1, eq_of_subset_of_card_le hsub hc.ge]
    · simp only [mem_filter, mem_powerset] at hT ⊢
      refine ⟨insert_subset_insert m hT.1, mem_insert_self m T, fun h => hT.2 ?_⟩
      have hmT : m ∉ T := fun h' => hm (hT.1 h')
      have := congrArg card h
      rw [card_insert_of_notMem hmT, card_insert_of_notMem hm] at this
      omega
    · simp only [mem_filter] at hS
      exact insert_erase hS.2.1
    · simp only [mem_filter, mem_powerset] at hT
      exact erase_insert fun h' => hm (hT.1 h')
    · simp only [mem_filter, mem_powerset] at hS
      rw [card_erase_of_mem hS.2.1, Nat.sub_add_cancel (card_pos.mpr ⟨m, hS.2.1⟩)]
  rw [h1, sum_powerset_apply_card (fun j => if j ≠ B.card then F (j + 1) else 0),
    sum_range_succ]
  simp only [ne_eq, not_true_eq_false, if_false, add_zero, smul_eq_mul, mul_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [if_pos (by simp only [mem_range] at hj; omega)]

/-- Splitting at the root: `g(n + 1) = g(n) + ∑_{k=1}^{n-1} (n - 1 choose k - 1) g(k) g(n - k)`
for `g = numCanonicalTrees` and `n ≥ 1`. -/
theorem numCanonicalTrees_succ {n : ℕ} (hn : 1 ≤ n) :
    numCanonicalTrees (n + 1) = numCanonicalTrees n +
      ∑ k ∈ Ioo 0 n, (n - 1).choose (k - 1) * numCanonicalTrees k *
        numCanonicalTrees (n - k) := by
  classical
  have hA' : (Icc 1 (n + 1)).erase 1 = insert 2 (Icc 3 (n + 1)) := by
    ext x; simp only [mem_erase, mem_Icc, mem_insert]; omega
  have hsplit := card_canonicalTrees_split (A := Icc 1 (n + 1)) (a := 1) (m := 2)
    (by simp) (fun x hx => (mem_Icc.mp hx).1) (by rw [hA']; exact mem_insert_self _ _)
    (fun x hx => by rw [hA', mem_insert, mem_Icc] at hx; omega)
  rw [numCanonicalTrees, hsplit, card_canonicalTrees]
  have h2 : (2 : ℕ) ∉ Icc 3 (n + 1) := by simp
  have hcard : (Icc 3 (n + 1)).card = n - 1 := by simp only [Nat.card_Icc]; omega
  congr 1
  · rw [hA', card_insert_of_notMem h2, hcard]; congr 1; omega
  · have : ∀ S ∈ ((Icc 1 (n + 1)).erase 1).powerset.filter
        (fun S => 2 ∈ S ∧ S ≠ (Icc 1 (n + 1)).erase 1),
        (canonicalTrees S).card * (canonicalTrees ((Icc 1 (n + 1)).erase 1 \ S)).card =
          numCanonicalTrees S.card * numCanonicalTrees (n - S.card) := by
      intro S hS
      rw [mem_filter, mem_powerset] at hS
      rw [card_canonicalTrees, card_canonicalTrees, card_sdiff_of_subset hS.1, hA',
        card_insert_of_notMem h2, hcard]
      congr 2
      omega
    rw [sum_congr rfl this, hA',
      sum_filter_powerset_insert h2 (fun j => numCanonicalTrees j * numCanonicalTrees (n - j)),
      hcard]
    refine sum_nbij' (· + 1) (· - 1) (fun j hj => ?_) (fun k hk => ?_) (fun j _ => ?_)
      (fun k hk => ?_) (fun j _ => ?_)
    · simp only [mem_range, mem_Ioo] at hj ⊢; omega
    · simp only [mem_range, mem_Ioo] at hk ⊢; omega
    · simp
    · simp only [mem_Ioo] at hk; omega
    · simp only [Nat.add_sub_cancel]; ring

/-- The recurrence `2 g(n + 1) = 2 g(n) + ∑_{k=1}^{n-1} (n choose k) g(k) g(n - k)` for
`g = numCanonicalTrees` and `n ≥ 1`. -/
theorem two_mul_numCanonicalTrees_succ {n : ℕ} (hn : 1 ≤ n) :
    2 * numCanonicalTrees (n + 1) = 2 * numCanonicalTrees n +
      ∑ k ∈ Ioo 0 n, n.choose k * numCanonicalTrees k * numCanonicalTrees (n - k) := by
  have hs := numCanonicalTrees_succ hn
  set g := numCanonicalTrees
  have hrefl : ∑ k ∈ Ioo 0 n, (n - 1).choose (k - 1) * g k * g (n - k) =
      ∑ k ∈ Ioo 0 n, (n - 1).choose k * g k * g (n - k) := by
    refine sum_nbij' (n - ·) (n - ·) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
      (fun k hk => ?_) (fun k hk => ?_)
    · simp only [mem_Ioo] at hk ⊢; omega
    · simp only [mem_Ioo] at hk ⊢; omega
    · simp only [mem_Ioo] at hk; omega
    · simp only [mem_Ioo] at hk; omega
    · simp only [mem_Ioo] at hk
      have h2 : (n - 1).choose (k - 1) = (n - 1).choose (n - k) := by
        rw [← Nat.choose_symm (by omega : k - 1 ≤ n - 1)]
        congr 1
        omega
      rw [show n - (n - k) = k by omega, h2]
      ring
  rw [hs, mul_add, two_mul (∑ k ∈ Ioo 0 n, _)]
  nth_rewrite 2 [hrefl]
  rw [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_Ioo] at hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
  ring

end EnumerativeCombinatorics
