/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic
public import EnumerativeCombinatorics.Digraph.OrientedTree
public import EnumerativeCombinatorics.Digraph.LaplacianEigenvalues
public import EnumerativeCombinatorics.Digraph.MatrixTree

/-!
# The Matrix-Tree Theorem for undirected multigraphs

## Spanning trees of `G` and oriented spanning subtrees of `Ĝ` (Section 5.6, p. 60)

For a finite graph `G` and a vertex `v`, forgetting the orientation, `(e, a, b) ↦ e`, is a
bijection from the oriented spanning subtrees of the doubled digraph `Ĝ` with root `v` onto the
spanning trees of `G` (Stanley, *Enumerative Combinatorics* Vol. 2, p. 60). Its inverse directs
each edge of a spanning tree `T` toward `v`: from the endpoint farther from `v` in the tree
`S_G(T)` to the nearer one. Hence `c(G) = τ(Ĝ, v)`.

## Undirected multigraphs and the Matrix-Tree Theorem (Section 5.6, p. 60)

For a finite undirected graph `G` (loops and multiple edges allowed), the doubled digraph `Ĝ` is
balanced, and connected when `G` is; the spanning trees of `G` correspond to the oriented spanning
subtrees of `Ĝ` with a given root; and `L(G) = L(Ĝ)`. From these follows the Matrix-Tree Theorem
5.6.8: for `G` connected and loopless, `c(G)` is the determinant of the Laplacian with one row and
the matching column removed, and is `1/p` times the product of the nonzero-indexed eigenvalues.
Finally, for a simple graph `H`, the Laplacian of its finite graph is Mathlib's `H.lapMatrix`, and
its complexity counts the subgraphs of `H` that are trees.

## A witness for the Matrix-Tree Theorem (Section 5.6, p. 60)

The complete graph `K₂` satisfies the hypotheses of the Matrix-Tree Theorem 5.6.8: it is
connected and loopless.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Distances to a vertex in a tree -/

namespace FinGraph

open SimpleGraph

variable {W : Type*} {H : SimpleGraph W}

/-- In an acyclic graph, every path is a shortest walk. -/
lemma _root_.SimpleGraph.IsAcyclic.length_eq_dist_of_isPath (hH : H.IsAcyclic) {a b : W}
    {p : H.Walk a b} (hp : p.IsPath) : p.length = H.dist a b := by
  obtain ⟨q, hq, hql⟩ := p.reachable.exists_path_of_dist
  rw [← hql, show p = q from congrArg Subtype.val ((hH.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩)]

/-- In an acyclic graph, if the path from `a` to `v` passes through a neighbour `b` of `a`, then
`b` is one step nearer to `v`. -/
private lemma dist_eq_add_one_of_mem_support (hH : H.IsAcyclic) {a b v : W} (hab : H.Adj a b)
    {p : H.Walk a v} (hp : p.IsPath) (hb : b ∈ p.support) : H.dist a v = H.dist b v + 1 := by
  classical
  have h1 : (p.takeUntil b hb).length = 1 := by
    have := (hH.subsingleton_path a b).elim ⟨_, hp.takeUntil hb⟩
      ⟨_, (Walk.cons_isPath_iff hab Walk.nil).2 ⟨Walk.IsPath.nil, by simpa using hab.ne⟩⟩
    rw [congrArg (fun q : H.Path a b => q.1.length) this]
    rfl
  have hlen := congrArg Walk.length (p.take_spec hb)
  rw [Walk.length_append, h1] at hlen
  rw [← hH.length_eq_dist_of_isPath hp, ← hH.length_eq_dist_of_isPath (hp.dropUntil hb)]
  omega

/-- In a tree, a vertex has at most one neighbour one step nearer to `v`. -/
private lemma eq_of_adj_of_dist_eq_add_one (hH : H.IsTree) {u w w' v : W} (hw : H.Adj u w)
    (hw' : H.Adj u w') (h : H.dist u v = H.dist w v + 1) (h' : H.dist u v = H.dist w' v + 1) :
    w = w' := by
  have hpath : ∀ x (hx : H.Adj u x), H.dist u v = H.dist x v + 1 →
      ∃ p : H.Walk x v, (Walk.cons hx p).IsPath := by
    intro x hx hd
    obtain ⟨p, hp, -⟩ := (hH.1.preconnected x v).exists_path_of_dist
    refine ⟨p, hp.cons fun hu => ?_⟩
    have := dist_eq_add_one_of_mem_support hH.2 hx.symm hp hu
    omega
  obtain ⟨p, hp⟩ := hpath w hw h
  obtain ⟨q, hq⟩ := hpath w' hw' h'
  simpa using congrArg (fun r : H.Path u v => r.1.getVert 1)
    ((hH.2.subsingleton_path u v).elim ⟨_, hp⟩ ⟨_, hq⟩)

end FinGraph

/-! ### Short closed walks -/

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

variable {D}

/-- If no closed walk of positive length lies in `T`, no two edges of `T` form a 2-cycle. -/
private lemma false_of_twoCycle_of_noCycle {T : Finset E}
    (hc : ∀ n, 1 ≤ n → ∀ (x : V) (γ : Fin n → E), D.IsWalk x x γ → ∃ t, γ t ∉ T)
    {e f : E} (he : e ∈ T) (hf : f ∈ T) (h1 : D.fin e = D.init f) (h2 : D.fin f = D.init e) :
    False := by
  obtain ⟨t, ht⟩ := hc 2 (by norm_num) (D.init e) ![e, f]
    ((D.isWalk_succ_iff _).2 ⟨rfl, (D.isWalk_succ_iff _).2
      ⟨by simpa using h1.symm, (D.isWalk_zero_iff _ _ _).2 (by simpa using h2)⟩⟩)
  fin_cases t <;> simp_all

end FinDigraph

namespace FinGraph

variable {V E : Type*} (G : FinGraph V E)

/-! ### From oriented trees of `Ĝ` to spanning trees of `G` -/

/-- A walk of `Ĝ` inside `T` stays connected in the underlying edge set of `T`. -/
private lemma reachable_of_isWalk_double [DecidableEq E]
    {T : Finset {x : E × V × V // G.ends x.1 = s(x.2.1, x.2.2)}} :
    ∀ k (y z : V) (γ : Fin k → _), G.double.IsWalk y z γ → (∀ i, γ i ∈ T) →
      (G.edgeSimpleGraph ↑(T.image (·.1.1))).Reachable y z := by
  intro k
  induction k with
  | zero =>
    intro y z γ h _
    rw [(G.double.isWalk_zero_iff _ _ γ).1 h]
  | succ k ih =>
    intro y z γ h hγT
    rw [FinDigraph.isWalk_succ_iff] at h
    refine SimpleGraph.Reachable.trans ?_ (ih _ _ _ h.2 fun i => hγT _)
    obtain ⟨h0, -⟩ := h
    by_cases hy : y = G.double.fin (γ 0)
    · rw [hy]
    · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨?_, hy⟩)
      rw [← h0]
      exact ⟨(γ 0).1.1, mem_coe.2 (mem_image_of_mem _ (hγT 0)), (γ 0).2⟩

/-- Forgetting the orientation of an oriented tree of `Ĝ` gives a spanning tree of `G`. -/
private lemma isSpanningTree_image [Finite V] [DecidableEq E]
    {T : Finset {x : E × V × V // G.ends x.1 = s(x.2.1, x.2.2)}} {v : V}
    (hT : G.double.IsOrientedTree T v) : G.IsSpanningTree (T.image (·.1.1)) := by
  have := Fintype.ofFinite V
  obtain ⟨ha, hb, hc⟩ := (G.double.isOrientedTree_iff T v).1 hT
  -- two edges of `T` with the same ends are equal
  have hinj : ∀ x ∈ T, ∀ y ∈ T, G.ends x.1.1 = G.ends y.1.1 → x = y := by
    intro x hx y hy h
    have h' : s(x.1.2.1, x.1.2.2) = s(y.1.2.1, y.1.2.2) := x.2.symm.trans (h.trans y.2)
    rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact (hb _ (ha x hx)).unique ⟨hx, rfl⟩ ⟨hy, h1.symm⟩
    · exact (FinDigraph.false_of_twoCycle_of_noCycle hc hx hy h2 h1.symm).elim
  have hloop : ∀ e ∈ T.image (·.1.1), ¬ (G.ends e).IsDiag := by
    simp only [mem_image]
    rintro _ ⟨x, hx, rfl⟩ hd
    rw [x.2, Sym2.mk_isDiag_iff] at hd
    exact hT.init_ne_fin hx hd
  have hInj : Set.InjOn G.ends ↑(T.image (·.1.1)) := by
    simp only [coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hinj x hx y hy h]
  refine ⟨hloop, hInj, ?_⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have hv : ∀ u, (G.edgeSimpleGraph ↑(T.image (·.1.1))).Reachable u v := by
      intro u
      obtain ⟨⟨n, γ⟩, ⟨hγ, hγT⟩, -⟩ := hT u
      exact G.reachable_of_isWalk_double n u v γ hγ hγT
    exact (SimpleGraph.connected_iff _).2 ⟨fun a b => (hv a).trans (hv b).symm, ⟨v⟩⟩
  · have hdiag : G.ends '' ↑(T.image (·.1.1)) \ Sym2.diagSet = G.ends '' ↑(T.image (·.1.1)) := by
      ext z
      simp only [Set.mem_sdiff, and_iff_left_iff_imp]
      rintro ⟨e, he, rfl⟩ hd
      exact hloop e he (Sym2.mem_diagSet.1 hd)
    have hcardT : #(T.image (·.1.1)) = #T :=
      card_image_of_injOn fun x hx y hy h => hinj x hx y hy (congrArg G.ends h)
    rw [edgeSimpleGraph, SimpleGraph.edgeSet_fromEdgeSet, hdiag, Nat.card_image_of_injOn hInj,
      Nat.card_coe_set_eq, Set.ncard_coe_finset, hcardT, hT.card_add_one,
      Nat.card_eq_fintype_card]

/-- An oriented tree of `Ĝ` is determined by its underlying edge set: if the edges of the oriented
tree `T₁` all underlie edges of the oriented tree `T₂`, then `T₁ ⊆ T₂`. -/
private lemma subset_of_image_subset_image [Finite V] [DecidableEq E]
    {T₁ T₂ : Finset {x : E × V × V // G.ends x.1 = s(x.2.1, x.2.2)}} {v : V}
    (h₁ : G.double.IsOrientedTree T₁ v) (h₂ : G.double.IsOrientedTree T₂ v)
    (himg : T₁.image (·.1.1) ⊆ T₂.image (·.1.1)) : T₁ ⊆ T₂ := by
  obtain ⟨ha₁, hb₁, hc₁⟩ := (G.double.isOrientedTree_iff T₁ v).1 h₁
  obtain ⟨ha₂, hb₂, -⟩ := (G.double.isOrientedTree_iff T₂ v).1 h₂
  -- induction on the length of the walk in `T₁` from the initial vertex to `v`
  have key : ∀ n u (γ : Fin n → _), G.double.IsWalk u v γ → (∀ i, γ i ∈ T₁) →
      ∀ x ∈ T₁, G.double.init x = u → x ∈ T₂ := by
    intro n
    induction n with
    | zero =>
      intro u γ hγ _ x hx hxu
      exact absurd (hxu.trans ((G.double.isWalk_zero_iff _ _ γ).1 hγ)) (ha₁ x hx)
    | succ n ih =>
      intro u γ hγ hγT x hx hxu
      rw [FinDigraph.isWalk_succ_iff] at hγ
      have hxγ : x = γ 0 := (hb₁ u (hxu ▸ ha₁ x hx)).unique ⟨hx, hxu⟩ ⟨hγT 0, hγ.1⟩
      rw [← hxγ] at hγ
      obtain ⟨y, hy, hyx⟩ := mem_image.1 (himg (mem_image_of_mem _ hx))
      have hs : s(y.1.2.1, y.1.2.2) = s(x.1.2.1, x.1.2.2) := y.2.symm.trans (hyx ▸ x.2)
      rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : y = x := Subtype.ext (Prod.ext hyx (Prod.ext h1 h2))
        exact this ▸ hy
      · -- `y` runs from `fin x` back to `init x`: it is the exit of `fin x` in both trees
        have hw : x.1.2.2 ≠ v := fun hw => ha₂ y hy (h1.trans hw)
        obtain ⟨z, ⟨hz, hzw⟩, -⟩ := hb₁ _ hw
        have hz₂ := ih _ _ hγ.2 (fun i => hγT _) z hz hzw
        have hyz : y = z := (hb₂ _ hw).unique ⟨hy, h1⟩ ⟨hz₂, hzw⟩
        refine (FinDigraph.false_of_twoCycle_of_noCycle hc₁ hx hz hzw.symm ?_).elim
        rwa [← hyz]
  intro x hx
  obtain ⟨⟨n, γ⟩, ⟨hγ, hγT⟩, -⟩ := h₁ (G.double.init x)
  exact key n _ γ hγ hγT x hx rfl

/-! ### From spanning trees of `G` to oriented trees of `Ĝ` -/

/-- Every spanning tree of `G` underlies an oriented tree of `Ĝ` with root `v`: direct each edge
toward `v`. -/
private lemma exists_isOrientedTree_image_eq [Finite V] [Finite E] [DecidableEq E]
    {T : Finset E} (hT : G.IsSpanningTree T) (v : V) :
    ∃ T' : Finset {x : E × V × V // G.ends x.1 = s(x.2.1, x.2.2)},
      G.double.IsOrientedTree T' v ∧ T'.image (·.1.1) = T := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  obtain ⟨hloop, hinj, htree⟩ := hT
  set H := G.edgeSimpleGraph ↑T with hH
  have hadj : ∀ {a b : V}, H.Adj a b ↔ (∃ e ∈ T, G.ends e = s(a, b)) ∧ a ≠ b := by
    intro a b
    rw [hH, edgeSimpleGraph, SimpleGraph.fromEdgeSet_adj]
    simp
  refine ⟨univ.filter fun x => x.1.1 ∈ T ∧ H.dist x.1.2.1 v = H.dist x.1.2.2 v + 1, ?_, ?_⟩
  · refine (G.double.isOrientedTree_iff _ v).2 ⟨?_, fun u hu => ?_, ?_⟩
    · intro x hx h
      have hx := (mem_filter.1 hx).2.2
      change x.1.2.1 = v at h
      rw [h, SimpleGraph.dist_self] at hx
      omega
    · -- in the tree `H`, every vertex `u ≠ v` has a neighbour one step nearer to `v`
      have hnear : ∀ {u' v' : V}, u' ≠ v' → ∃ w, H.Adj u' w ∧ H.dist u' v' = H.dist w v' + 1 := by
        intro u' v' huv
        obtain ⟨p, hp, -⟩ := (htree.1.preconnected u' v').exists_path_of_dist
        cases p with
        | nil => exact absurd rfl huv
        | cons h q =>
          refine ⟨_, h, ?_⟩
          rw [← htree.2.length_eq_dist_of_isPath hp, ← htree.2.length_eq_dist_of_isPath hp.of_cons]
          rfl
      obtain ⟨w, huw, hd⟩ := hnear hu
      obtain ⟨⟨e, he, hew⟩, -⟩ := hadj.1 huw
      refine ⟨⟨(e, u, w), hew⟩, ⟨mem_filter.2 ⟨mem_univ _, he, hd⟩, rfl⟩, ?_⟩
      rintro ⟨⟨f, u', w'⟩, hf⟩ ⟨hfm, rfl⟩
      obtain ⟨-, hfT, hfd⟩ := mem_filter.1 hfm
      have hw' : H.Adj u' w' := hadj.2 ⟨⟨f, hfT, hf⟩, fun h => hloop f hfT (by simp [hf, h])⟩
      obtain rfl : w' = w := eq_of_adj_of_dist_eq_add_one htree hw' huw hfd hd
      obtain rfl : f = e := hinj hfT he (hf.trans hew.symm)
      rfl
    · intro n hn x γ hγ
      by_contra h
      push Not at h
      have := G.double.eq_add_of_isWalk (ℓ := (H.dist · v)) (fun _ hx => (mem_filter.1 hx).2.2)
        n x x γ hγ h
      omega
  · ext e
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      exact hx
    · intro he
      obtain ⟨a, b, hab⟩ : ∃ a b, G.ends e = s(a, b) := Sym2.exists.1 ⟨G.ends e, rfl⟩
      have hne : a ≠ b := fun h => hloop e he (by rwa [hab, Sym2.mk_isDiag_iff])
      have hadj' : H.Adj a b := hadj.2 ⟨⟨e, he, hab⟩, hne⟩
      rcases (by simpa only [SimpleGraph.dist_comm (u := v)] using
          htree.dist_eq_dist_add_one_of_adj v hadj' :
          H.dist a v = H.dist b v + 1 ∨ H.dist b v = H.dist a v + 1) with hd | hd
      · exact ⟨⟨(e, a, b), hab⟩, ⟨he, hd⟩, rfl⟩
      · exact ⟨⟨(e, b, a), hab.trans Sym2.eq_swap⟩, ⟨he, hd⟩, rfl⟩

/-- The spanning trees of `G` correspond to the oriented spanning subtrees of `Ĝ` with root `v`
(direct each edge toward `v`), so `c(G) = τ(Ĝ, v)` (p. 60). No looplessness or connectivity is
assumed. -/
@[enumerative_combinatorics "lem_5_6_p60_tree_bij"]
theorem complexity_eq_numOrientedTrees_double [Fintype V] [DecidableEq V] [Fintype E] (v : V) :
    G.complexity = G.double.numOrientedTrees v := by
  classical
  rw [complexity, FinDigraph.numOrientedTrees]
  symm
  refine card_bij (fun T' _ => T'.image (·.1.1)) (fun T' hT' => ?_) (fun T₁ h₁ T₂ h₂ h => ?_)
    (fun T hT => ?_)
  · exact mem_filter.2 ⟨mem_univ _, G.isSpanningTree_image (mem_filter.1 hT').2⟩
  · have h₁ := (mem_filter.1 h₁).2
    have h₂ := (mem_filter.1 h₂).2
    exact (G.subset_of_image_subset_image h₁ h₂ h.le).antisymm
      (G.subset_of_image_subset_image h₂ h₁ h.ge)
  · obtain ⟨T', hT', himg⟩ := G.exists_isOrientedTree_image_eq (mem_filter.1 hT).2 v
    exact ⟨T', mem_filter.2 ⟨mem_univ _, hT'⟩, himg⟩

end FinGraph

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

namespace FinGraph

variable {V E : Type*} (G : FinGraph V E)

section Canonical

variable {E' : Type*} [Fintype E'] [DecidableEq V]

/- The counts of `Defs.lean` are defined with classical decidability; these restate them with
the decidability instances in context. -/

/-- The degree of `x` is the number of edges incident to `x`. -/
theorem degree_eq_card_filter (G : FinGraph V E') (x : V) :
    G.degree x = #(univ.filter fun e => x ∈ G.ends e) := by
  unfold degree
  congr

/-- The number of edges with the ends `{x, y}`. -/
theorem numEdges_eq_card_filter (G : FinGraph V E') (x y : V) :
    G.numEdges x y = #(univ.filter fun e => G.ends e = s(x, y)) := by
  unfold numEdges
  congr

end Canonical

/-- In `Ĝ`, the outdegree of `u` is the degree `deg u` of `u` in `G`: the edges `(e, u, w)` out
of `u` correspond to the edges `e` incident to `u`, `w` being the other end. -/
theorem double_outdeg_eq_degree [Fintype V] [DecidableEq V] [Fintype E] (u : V) :
    G.double.outdeg u = G.degree u := by
  rw [FinDigraph.outdeg_eq_card_filter, degree_eq_card_filter]
  refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
  · rintro ⟨⟨e, a, b⟩, h⟩ hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    change a = u at hx
    change G.ends e = s(a, b) at h
    rw [h, hx]
    exact Sym2.mem_mk_left _ _
  · rintro ⟨⟨e, a, b⟩, h⟩ hx ⟨⟨e', a', b'⟩, h'⟩ hx' rfl
    simp only [mem_filter, mem_univ, true_and] at hx hx'
    change a = u at hx
    change a' = u at hx'
    subst hx hx'
    obtain rfl := Sym2.congr_right.mp (h.symm.trans h')
    rfl
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    exact ⟨⟨(e, u, Sym2.Mem.other he), (Sym2.other_spec he).symm⟩,
      (mem_filter.mpr ⟨mem_univ _, rfl⟩), rfl⟩

/-- In `Ĝ`, the indegree of `u` is the degree `deg u` of `u` in `G`. -/
theorem double_indeg_eq_degree [Fintype V] [DecidableEq V] [Fintype E] (u : V) :
    G.double.indeg u = G.degree u := by
  rw [FinDigraph.indeg_eq_card_filter, degree_eq_card_filter]
  refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
  · rintro ⟨⟨e, a, b⟩, h⟩ hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    change b = u at hx
    change G.ends e = s(a, b) at h
    rw [h, hx]
    exact Sym2.mem_mk_right _ _
  · rintro ⟨⟨e, a, b⟩, h⟩ hx ⟨⟨e', a', b'⟩, h'⟩ hx' rfl
    simp only [mem_filter, mem_univ, true_and] at hx hx'
    change b = u at hx
    change b' = u at hx'
    subst hx hx'
    obtain rfl := Sym2.congr_left.mp (h.symm.trans h')
    rfl
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    exact ⟨⟨(e, Sym2.Mem.other he, u), (Sym2.other_spec he).symm.trans Sym2.eq_swap⟩,
      (mem_filter.mpr ⟨mem_univ _, rfl⟩), rfl⟩

/-- In `Ĝ`, the number of edges from `i` to `j` is the multiplicity `m_ij` in `G`. -/
theorem double_numEdges_eq_numEdges [Fintype V] [DecidableEq V] [Fintype E] (i j : V) :
    G.double.numEdges i j = G.numEdges i j := by
  rw [FinDigraph.numEdges_eq_card_filter, numEdges_eq_card_filter]
  refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
  · rintro ⟨⟨e, a, b⟩, h⟩ hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    change a = i ∧ b = j at hx
    change G.ends e = s(a, b) at h
    rw [h, hx.1, hx.2]
  · rintro ⟨⟨e, a, b⟩, h⟩ hx ⟨⟨e', a', b'⟩, h'⟩ hx' rfl
    simp only [mem_filter, mem_univ, true_and] at hx hx'
    change a = i ∧ b = j at hx
    change a' = i ∧ b' = j at hx'
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hx'
    rfl
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    exact ⟨⟨(e, i, j), he⟩, (mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩), rfl⟩

/-- The doubled digraph `Ĝ` of a finite graph `G` is balanced (p. 60). -/
@[enumerative_combinatorics "lem_5_6_p60_double_balanced"]
theorem isBalanced_double [Fintype V] [DecidableEq V] [Fintype E] :
    G.double.IsBalanced := fun u => by
  rw [double_indeg_eq_degree, double_outdeg_eq_degree]

/-- If the finite graph `G` is connected, so is the doubled digraph `Ĝ` (p. 60). -/
@[enumerative_combinatorics "lem_5_6_p60_double_connected"]
theorem connected_double (hG : G.Connected) : G.double.Connected := by
  refine hG.mono fun u w huw => ?_
  rw [edgeSimpleGraph, SimpleGraph.fromEdgeSet_adj] at huw
  obtain ⟨⟨e, -, he⟩, hne⟩ := huw
  rw [SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl ⟨⟨(e, u, w), he⟩, rfl, rfl⟩⟩

/-- The Laplacian of a finite graph equals the Laplacian of its doubled digraph,
`L(G) = L(Ĝ)` (p. 60), over any additive group with one. -/
@[enumerative_combinatorics "lem_5_6_p60_lap_double"]
theorem lapMatrix_double (R : Type*) [AddGroupWithOne R] [Fintype V] [DecidableEq V]
    [Fintype E] : G.lapMatrix R = G.double.lapMatrix R := by
  ext i j
  simp only [lapMatrix, FinDigraph.lapMatrix, double_outdeg_eq_degree,
    double_numEdges_eq_numEdges]

-- The book's hypotheses (connected, loopless) are kept in the statement but not needed: the
-- identity holds for every finite graph.
set_option linter.unusedVariables false in
/-- The Matrix-Tree Theorem, Theorem 5.6.8 (p. 60): for a finite connected graph `G` without
loops and any vertex `v`, `c(G) = det L₀`, where `L₀` is the Laplacian `L(G)` with the row and the
column of `v` removed. -/
@[enumerative_combinatorics "thm_5_6_8a"]
theorem complexity_eq_det [Fintype V] [DecidableEq V] [Fintype E] (hG : G.Connected)
    (hl : G.IsLoopless) (v : V) :
    (G.complexity : ℤ) =
      ((G.lapMatrix ℤ).submatrix (Subtype.val : {u // u ≠ v} → V) Subtype.val).det := by
  rw [G.complexity_eq_numOrientedTrees_double v, ← FinDigraph.det_reducedLap,
    FinDigraph.reducedLap, lapMatrix_double]

-- The book's looplessness hypothesis is kept in the statement but not needed; connectedness is
-- used only for `V` to be nonempty.
set_option linter.unusedVariables false in
/-- The Matrix-Tree Theorem in eigenvalue form, Theorem 5.6.8 (p. 60): for a finite connected
`p`-vertex graph `G` without loops, whose Laplacian has eigenvalues `μ₁, …, μ_p` with `μ_p = 0`,
`c(G) = (1/p) μ₁ ⋯ μ_{p-1}`. The product is that of the eigenvalue multiset of `L(G)` over `ℂ`
with one copy of `0` removed. -/
@[enumerative_combinatorics "thm_5_6_8b"]
theorem complexity_eq_prod_eigenvalues [Fintype V] [DecidableEq V] [Fintype E]
    (hG : G.Connected) (hl : G.IsLoopless) :
    (G.complexity : ℂ) =
      (1 / (Fintype.card V : ℂ)) * ((complexEigenvalues (G.lapMatrix ℂ)).erase 0).prod := by
  obtain ⟨v⟩ := hG.nonempty
  rw [G.complexity_eq_numOrientedTrees_double v,
    G.isBalanced_double.numOrientedTrees_eq_prod_complexEigenvalues v, lapMatrix_double]

/-- For a simple graph `H` on a finite vertex set, the Laplacian of its finite graph `G_H` is
Mathlib's Laplacian `H.lapMatrix R = D(H) - A(H)` (p. 60). -/
@[enumerative_combinatorics "lem_5_6_p60_simple_graph_bridge"]
theorem lapMatrix_ofSimpleGraph (R : Type*) [AddGroupWithOne R] [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Fintype H.edgeSet] :
    (ofSimpleGraph H).lapMatrix R = H.lapMatrix R := by
  have hdeg : ∀ u, (ofSimpleGraph H).degree u = H.degree u := fun u => by
    rw [← H.card_incidenceFinset_eq_degree, degree_eq_card_filter]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨e.2, he.2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro e he
      rw [SimpleGraph.mem_incidenceFinset] at he
      exact ⟨⟨e, he.1⟩, mem_filter.mpr ⟨mem_univ _, he.2⟩, rfl⟩
  have hnum : ∀ i j, (ofSimpleGraph H).numEdges i j = if H.Adj i j then 1 else 0 := fun i j => by
    rw [numEdges_eq_card_filter]
    split_ifs with h
    · rw [Finset.card_eq_one]
      refine ⟨⟨s(i, j), h⟩, ?_⟩
      ext ⟨e, he⟩
      rw [mem_filter, mem_singleton]
      exact ⟨fun h' => Subtype.ext h'.2, fun h' => ⟨mem_univ _, congrArg Subtype.val h'⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨e, he⟩ - (rfl : e = s(i, j))
      exact h he
  ext i j
  simp only [lapMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, hdeg, hnum]
  split_ifs with h1 h2 h2 <;> simp_all

/-- For a simple graph `H` on a finite vertex set, the complexity of its finite graph `G_H` is the
number of simple graphs `T ≤ H` on the same vertex set that are trees, the spanning trees of `H`
(p. 60). -/
@[enumerative_combinatorics "lem_5_6_p60_simple_graph_complexity"]
theorem complexity_ofSimpleGraph [Finite V] (H : SimpleGraph V) [Fintype H.edgeSet] :
    (ofSimpleGraph H).complexity = Set.ncard {T : SimpleGraph V | T ≤ H ∧ T.IsTree} := by
  classical
  set f : Finset H.edgeSet → SimpleGraph V := fun T => (ofSimpleGraph H).edgeSimpleGraph T
  have hedge : ∀ T, (f T).edgeSet = Subtype.val '' (T : Set H.edgeSet) := fun T => by
    simp only [f, edgeSimpleGraph, SimpleGraph.edgeSet_fromEdgeSet, ofSimpleGraph]
    refine sdiff_eq_left.mpr (Set.disjoint_left.mpr ?_)
    rintro _ ⟨e, -, rfl⟩
    exact H.not_isDiag_of_mem_edgeSet e.2
  have hf : Function.Injective f := fun T T' h => by
    have h' := congrArg SimpleGraph.edgeSet h
    rw [hedge, hedge, Set.image_eq_image Subtype.val_injective] at h'
    exact_mod_cast h'
  have hspan : ∀ T, (ofSimpleGraph H).IsSpanningTree T ↔ (f T).IsTree := fun T =>
    ⟨fun h => h.2.2, fun h => ⟨fun e _ => H.not_isDiag_of_mem_edgeSet e.2,
      Subtype.val_injective.injOn, h⟩⟩
  unfold complexity
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hf]
  congr 1
  ext T'
  simp only [coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq, hspan]
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨fun u w huw => ?_, hT⟩
    rw [← SimpleGraph.mem_edgeSet, hedge] at huw
    obtain ⟨e, -, he⟩ := huw
    rw [← SimpleGraph.mem_edgeSet, ← he]
    exact e.2
  · rintro ⟨hle, hT⟩
    have heq : f (univ.filter fun e => e.1 ∈ T'.edgeSet) = T' := by
      rw [← SimpleGraph.edgeSet_inj, hedge]
      ext e
      simp only [coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨e', he', h⟩ => h ▸ he', fun he =>
        ⟨⟨e, SimpleGraph.edgeSet_mono hle he⟩, he, rfl⟩⟩
    exact ⟨_, by rwa [heq], heq⟩

end FinGraph

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- The complete graph `K₂` on two vertices (one edge, no loop) is connected and loopless. -/
@[enumerative_combinatorics "lem_5_6_p60_matrix_tree_witness"]
theorem FinGraph.connected_ofSimpleGraph_top_and_isLoopless :
    (FinGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).Connected ∧
      (FinGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).IsLoopless := by
  refine ⟨?_, fun e => (⊤ : SimpleGraph (Fin 2)).not_isDiag_of_mem_edgeSet e.2⟩
  have h : (FinGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).edgeSimpleGraph Set.univ = ⊤ := by
    ext u w
    simp [FinGraph.edgeSimpleGraph, FinGraph.ofSimpleGraph]
  rw [FinGraph.Connected, h]
  exact SimpleGraph.connected_top

end EnumerativeCombinatorics
