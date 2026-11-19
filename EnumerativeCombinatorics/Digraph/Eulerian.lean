/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic

/-!
# Eulerian digraphs (Section 5.6)

The characterization of Eulerian digraphs, Theorem 5.6.1 of Stanley, *Enumerative Combinatorics*
Vol. 2 (1999): a finite digraph without isolated vertices is Eulerian if and only if it is
connected and balanced. With it come the facts its proof uses: an Eulerian digraph is connected,
a tour enters every vertex as often as it leaves it, every edge of a balanced digraph begins a
tour, and removing the edges of a tour from a balanced digraph leaves a balanced digraph.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

section Helpers

variable {D}

/-- The two endpoints of an edge are joined in the underlying simple graph. -/
private theorem reachable_init_fin (e : E) :
    (SimpleGraph.fromRel fun u v => ∃ e, D.init e = u ∧ D.fin e = v).Reachable
      (D.init e) (D.fin e) := by
  by_cases h : D.init e = D.fin e
  · rw [h]
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h, Or.inl ⟨e, rfl, rfl⟩⟩)

/-- Along a chain of edges, the initial vertex of every edge is reachable from the initial vertex
of the first one. -/
private theorem reachable_init_of_isChain :
    ∀ (a : E) (t : List E), (a :: t).IsChain (fun a b => D.fin a = D.init b) → ∀ e ∈ a :: t,
      (SimpleGraph.fromRel fun u v => ∃ e, D.init e = u ∧ D.fin e = v).Reachable
        (D.init a) (D.init e)
  | a, [], _, e, he => by rw [List.mem_singleton.1 he]
  | a, b :: t, h, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · rfl
    · obtain ⟨hab, h'⟩ := List.isChain_cons_cons.1 h
      refine (reachable_init_fin a).trans ?_
      rw [hab]
      exact reachable_init_of_isChain b t h' e he

/-- Along a nonempty chain `a :: t` of edges, the vertex `x` is entered as often as it is left,
up to the first initial vertex and the last final vertex. -/
private theorem countP_fin_add_ite [DecidableEq V] (x : V) :
    ∀ (a : E) (t : List E), (a :: t).IsChain (fun a b => D.fin a = D.init b) →
      (a :: t).countP (fun e => D.fin e = x) + (if D.init a = x then 1 else 0) =
      (a :: t).countP (fun e => D.init e = x) +
        (if D.fin ((a :: t).getLast (List.cons_ne_nil a t)) = x then 1 else 0)
  | a, [], _ => by
    simp only [List.countP_singleton, List.getLast_singleton]
    split_ifs <;> simp_all
  | a, b :: t, h => by
    obtain ⟨hab, h'⟩ := List.isChain_cons_cons.1 h
    have ih := countP_fin_add_ite x b t h'
    rw [List.getLast_cons_cons, List.countP_cons (l := b :: t), List.countP_cons (l := b :: t)]
    simp only [decide_eq_true_eq] at ih ⊢
    rw [hab]
    split_ifs at ih ⊢ <;> omega

/-- For a list of distinct edges, `countP` is the number of edges in the list with the
property. -/
private theorem countP_eq_card_filter [Fintype E] [DecidableEq E] {l : List E} (hl : l.Nodup)
    (p : E → Prop) [DecidablePred p] :
    l.countP p = #(univ.filter fun e => e ∈ l ∧ p e) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext e
  simp

/-- Splitting a filter of all edges into the edges in `l` and the others. -/
private theorem card_filter_eq_add [Fintype E] [DecidableEq E] (l : List E) (p : E → Prop)
    [DecidablePred p] :
    #(univ.filter p) = #(univ.filter fun e => e ∈ l ∧ p e) +
      #(univ.filter fun e => e ∉ l ∧ p e) := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    by_cases e ∈ l <;> simp_all
  · exact Finset.disjoint_filter.2 fun e _ h1 h2 => h2.1 h1.1

/-- A tour in the Option-valued form: the last edge ends where the first one begins. -/
private theorem isTour_iff {l : List E} :
    D.IsTour l ↔ l ≠ [] ∧ l.Nodup ∧ l.IsChain (fun a b => D.fin a = D.init b) ∧
      ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, D.fin a = D.init b := by
  constructor
  · rintro ⟨h, hn, hc, hfl⟩
    refine ⟨h, hn, hc, fun a ha b hb => ?_⟩
    rw [List.getLast?_eq_some_getLast h, Option.mem_some_iff] at ha
    rw [List.head?_eq_some_head h, Option.mem_some_iff] at hb
    rw [← ha, ← hb]
    exact hfl
  · rintro ⟨h, hn, hc, hfl⟩
    exact ⟨h, hn, hc, hfl _ (List.getLast?_eq_some_getLast h) _ (List.head?_eq_some_head h)⟩

/-- A non-isolated vertex is an endpoint of some edge. -/
private theorem exists_edge_of_not_isIsolated {v : V} (h : ¬ D.IsIsolated v) :
    ∃ e, D.init e = v ∨ D.fin e = v := by
  unfold IsIsolated at h
  push Not at h
  obtain ⟨e, he⟩ := h
  exact ⟨e, by tauto⟩

end Helpers

/-- An Eulerian digraph is connected (p. 54). -/
@[enumerative_combinatorics "lem_5_6_p54_eulerian_connected"]
theorem IsEulerian.connected {D : FinDigraph V E} (h : D.IsEulerian) : D.Connected := by
  obtain ⟨hiso, l, ⟨hne, -, hc, -⟩, hall⟩ := h
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have key : ∀ u, (SimpleGraph.fromRel fun u v => ∃ e, D.init e = u ∧ D.fin e = v).Reachable
      (D.init a) u := by
    intro u
    obtain ⟨e, he⟩ := exists_edge_of_not_isIsolated (hiso u)
    have hr := reachable_init_of_isChain a t hc e (hall e)
    rcases he with rfl | rfl
    · exact hr
    · exact hr.trans (reachable_init_fin e)
  rw [Connected, SimpleGraph.connected_iff]
  exact ⟨fun u v => (key u).symm.trans (key v), ⟨D.init a⟩⟩

/-- A tour `e₁, …, e_r` enters each vertex `w` as often as it leaves it: the number of `i` with
`init eᵢ = w` equals the number of `i` with `fin eᵢ = w` (proof of Theorem 5.6.1, pp. 54-55). -/
@[enumerative_combinatorics "lem_5_6_p54_tour_in_out"]
theorem IsTour.countP_init_eq_countP_fin [DecidableEq V] {D : FinDigraph V E} {l : List E}
    (hl : D.IsTour l) (w : V) :
    l.countP (fun e => D.init e = w) = l.countP (fun e => D.fin e = w) := by
  obtain ⟨hne, -, hc, hfl⟩ := hl
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have := countP_fin_add_ite w a t hc
  rw [hfl, List.head_cons] at this
  omega

/-- Every edge `e` of a balanced digraph is the first edge of some tour (proof of Theorem 5.6.1,
pp. 54-55; the book assumes `D` also connected, which is not needed). -/
@[enumerative_combinatorics "lem_5_6_p54_exists_tour_head"]
theorem IsBalanced.exists_isTour_head [Fintype E] {D : FinDigraph V E} (hD : D.IsBalanced)
    (e : E) : ∃ l : List E, D.IsTour l ∧ l.head? = some e := by
  classical
  -- A trail starting with `e` that cannot be extended ends at `init e`; we extend greedily.
  suffices H : ∀ n (t : List E), Fintype.card E - (e :: t).length = n → (e :: t).Nodup →
      (e :: t).IsChain (fun a b => D.fin a = D.init b) →
      ∃ l : List E, D.IsTour l ∧ l.head? = some e from
    H _ [] rfl (List.nodup_singleton e) (List.isChain_singleton e)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hn hnd hc
  by_cases hend : D.fin ((e :: t).getLast (List.cons_ne_nil _ _)) = D.init e
  · exact ⟨e :: t, ⟨List.cons_ne_nil _ _, hnd, hc, hend⟩, rfl⟩
  set x := D.fin ((e :: t).getLast (List.cons_ne_nil _ _)) with hx
  have key := countP_fin_add_ite x e t hc
  rw [if_neg (Ne.symm hend), if_pos hx.symm] at key
  have hin := countP_eq_card_filter hnd (fun f => D.fin f = x)
  have hle : #(univ.filter fun f => f ∈ e :: t ∧ D.fin f = x) ≤ D.indeg x := by
    rw [indeg_eq_card_filter]
    exact Finset.card_le_card fun f hf => by simp_all
  obtain ⟨f, hf, hfx⟩ : ∃ f, f ∉ e :: t ∧ D.init f = x := by
    by_contra hne
    push Not at hne
    have hout := countP_eq_card_filter hnd (fun f => D.init f = x)
    have : D.outdeg x ≤ #(univ.filter fun f => f ∈ e :: t ∧ D.init f = x) := by
      rw [outdeg_eq_card_filter]
      refine Finset.card_le_card fun g hg => ?_
      have hg' : D.init g = x := by simpa using hg
      by_cases hgl : g ∈ e :: t
      · exact mem_filter.2 ⟨mem_univ _, hgl, hg'⟩
      · exact absurd hg' (hne g hgl)
    have := hD x
    omega
  have hnd' : (e :: (t ++ [f])).Nodup := by
    rw [← List.cons_append, List.nodup_append]
    refine ⟨hnd, List.nodup_singleton f, fun a ha b hb hab => hf ?_⟩
    rw [List.mem_singleton] at hb
    rwa [← hb, ← hab]
  have hc' : (e :: (t ++ [f])).IsChain (fun a b => D.fin a = D.init b) := by
    rw [← List.cons_append, List.isChain_append]
    refine ⟨hc, List.isChain_singleton f, fun a ha b hb => ?_⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at ha
    rw [List.head?_singleton, Option.mem_some_iff] at hb
    rw [← ha, ← hb, hfx]
  have hlen := hnd'.length_le_card
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen hn
  refine ih (n - 1) (by omega) (t ++ [f]) ?_ hnd' hc'
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

/-- Off a tour `l` of a balanced digraph, every vertex is still entered as often as left. -/
private theorem card_compl_tour_eq [Fintype E] [DecidableEq E] [DecidableEq V]
    {D : FinDigraph V E} (hD : D.IsBalanced) {l : List E} (hl : D.IsTour l) (v : V) :
    #(univ.filter fun e => e ∉ l ∧ D.fin e = v) = #(univ.filter fun e => e ∉ l ∧ D.init e = v) := by
  have h1 := card_filter_eq_add l (fun e => D.fin e = v)
  have h2 := card_filter_eq_add l (fun e => D.init e = v)
  have h3 := hl.countP_init_eq_countP_fin v
  rw [countP_eq_card_filter hl.2.1 (fun e => D.init e = v),
    countP_eq_card_filter hl.2.1 (fun e => D.fin e = v)] at h3
  have h4 := hD v
  rw [indeg_eq_card_filter, outdeg_eq_card_filter] at h4
  omega

/-- Removing the edges of a tour from a balanced digraph leaves a balanced digraph (proof of
Theorem 5.6.1, p. 55). -/
@[enumerative_combinatorics "lem_5_6_p55_balanced_remove_tour"]
theorem IsBalanced.restrict_compl_tour [Fintype E] [DecidableEq E] {D : FinDigraph V E}
    (hD : D.IsBalanced) {l : List E} (hl : D.IsTour l) :
    (D.restrict (univ.filter fun e => e ∉ l)).IsBalanced := by
  classical
  -- The indegree in `D|_F` counts the edges of `F` ending at `v`.
  have indeg_restrict (F : Finset E) (v : V) :
      (D.restrict F).indeg v = #(F.filter fun e => D.fin e = v) := by
    rw [indeg_eq_card_filter]
    refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ?_)
    · simp only [mem_filter, mem_univ, true_and] at he
      exact mem_filter.2 ⟨e.2, he⟩
    · obtain ⟨heF, hv⟩ := mem_filter.1 he
      exact ⟨⟨e, heF⟩, mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩
  -- The outdegree in `D|_F` counts the edges of `F` starting at `v`.
  have outdeg_restrict (F : Finset E) (v : V) :
      (D.restrict F).outdeg v = #(F.filter fun e => D.init e = v) := by
    rw [outdeg_eq_card_filter]
    refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ?_)
    · simp only [mem_filter, mem_univ, true_and] at he
      exact mem_filter.2 ⟨e.2, he⟩
    · obtain ⟨heF, hv⟩ := mem_filter.1 he
      exact ⟨⟨e, heF⟩, mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩
  intro v
  rw [indeg_restrict, outdeg_restrict, Finset.filter_filter, Finset.filter_filter]
  exact card_compl_tour_eq hD hl v

/-- Splicing a tour `m` leaving `init e` into a tour `l₁ ++ e :: l₂` just before `e` gives a
tour, when `m` is disjoint from it. -/
private theorem isTour_splice {D : FinDigraph V E} {l₁ l₂ m : List E} {e f : E}
    (hl : D.IsTour (l₁ ++ e :: l₂)) (hm : D.IsTour m) (hmf : m.head? = some f)
    (hfe : D.init f = D.init e) (hdisj : ∀ x ∈ m, x ∉ l₁ ++ e :: l₂) :
    D.IsTour (l₁ ++ (m ++ e :: l₂)) := by
  rw [isTour_iff] at hl hm ⊢
  obtain ⟨-, hn, hc, hfl⟩ := hl
  obtain ⟨-, hmn, hmc, hmfl⟩ := hm
  obtain ⟨hc1, hc2, hc12⟩ := List.isChain_append.1 hc
  have hmlast : ∀ a ∈ m.getLast?, D.fin a = D.init e := fun a ha => (hmfl a ha f hmf).trans hfe
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.nodup_append] at hn ⊢
    obtain ⟨hn1, hn2, hn12⟩ := hn
    refine ⟨hn1, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hmn, hn2, fun a ha b hb hab => hdisj a ha (hab ▸ List.mem_append_right _ hb)⟩
    · intro a ha b hb hab
      rcases List.mem_append.1 hb with hb | hb
      · exact hdisj b hb (hab ▸ List.mem_append_left _ ha)
      · exact hn12 a ha b hb hab
  · rw [List.isChain_append, List.isChain_append]
    refine ⟨hc1, ⟨hmc, hc2, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · rw [List.head?_cons, Option.mem_some_iff] at hb
      rw [← hb]
      exact hmlast a ha
    · rw [List.head?_append, hmf, Option.some_or, Option.mem_some_iff] at hb
      rw [← hb, hfe]
      exact hc12 a ha e rfl
  · intro a ha b hb
    have hz := List.getLast?_eq_some_getLast (List.cons_ne_nil e l₂)
    rw [List.getLast?_append, List.getLast?_append, hz, Option.some_or, Option.some_or,
      Option.mem_some_iff] at ha
    rw [List.getLast?_append, hz, Option.some_or] at hfl
    subst ha
    cases l₁ with
    | nil =>
      rw [List.nil_append, List.head?_append, hmf, Option.some_or, Option.mem_some_iff] at hb
      rw [← hb, hfe]
      exact hfl _ rfl e rfl
    | cons c l₁ =>
      rw [List.cons_append, List.head?_cons, Option.mem_some_iff] at hb
      rw [← hb]
      exact hfl _ rfl c rfl

/-- In a connected balanced digraph, some edge missing from a tour leaves a vertex of the tour. -/
private theorem exists_notMem_init_eq_init_mem [Fintype E] {D : FinDigraph V E}
    (hD : D.IsBalanced) (hc : D.Connected) {l : List E} (hl : D.IsTour l) (hg : ∃ g, g ∉ l) :
    ∃ f, f ∉ l ∧ ∃ e ∈ l, D.init f = D.init e := by
  classical
  by_contra hno
  push Not at hno
  -- Then no missing edge enters a vertex of the tour either, by balance.
  have hno' : ∀ f, f ∉ l → ∀ e ∈ l, D.fin f ≠ D.init e := by
    intro f hf e he hfe
    have h := card_compl_tour_eq hD hl (D.init e)
    have hpos : 0 < #(univ.filter fun g => g ∉ l ∧ D.init g = D.init e) := by
      rw [← h]
      exact Finset.card_pos.2 ⟨f, by simp [hf, hfe]⟩
    obtain ⟨f', hf'⟩ := Finset.card_pos.1 hpos
    simp only [mem_filter, mem_univ, true_and] at hf'
    exact hno f' hf'.1 e he hf'.2
  have hfinS : ∀ e ∈ l, ∃ e' ∈ l, D.init e' = D.fin e := by
    intro e he
    have hpos : 0 < l.countP (fun x => D.init x = D.fin e) := by
      rw [hl.countP_init_eq_countP_fin]
      exact List.countP_pos_iff.2 ⟨e, he, by simp⟩
    obtain ⟨e', he', h'⟩ := List.countP_pos_iff.1 hpos
    exact ⟨e', he', by simpa using h'⟩
  obtain ⟨g, hg⟩ := hg
  have ha := List.head_mem hl.1
  have hreach := hc.preconnected (D.init (l.head hl.1)) (D.init g)
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  -- The vertices of the tour are closed under adjacency, so they contain `init g`.
  have hS : ∀ x, Relation.ReflTransGen
      (SimpleGraph.fromRel fun u v => ∃ e, D.init e = u ∧ D.fin e = v).Adj
      (D.init (l.head hl.1)) x → ∃ e ∈ l, D.init e = x := by
    intro x hx
    induction hx with
    | refl => exact ⟨_, ha, rfl⟩
    | tail _ hyz ih =>
      obtain ⟨e0, he0, rfl⟩ := ih
      rw [SimpleGraph.fromRel_adj] at hyz
      obtain ⟨-, ⟨e1, h1, rfl⟩ | ⟨e1, rfl, h1⟩⟩ := hyz
      · by_cases he1 : e1 ∈ l
        · exact hfinS e1 he1
        · exact absurd h1 (hno e1 he1 e0 he0)
      · by_cases he1 : e1 ∈ l
        · exact ⟨e1, he1, rfl⟩
        · exact absurd h1 (hno' e1 he1 e0 he0)
  obtain ⟨e, he, hge⟩ := hS _ hreach
  exact hno g hg e he hge.symm

/-- In a connected balanced digraph, a tour missing some edge can be lengthened. -/
private theorem exists_longer_tour [Fintype E] {D : FinDigraph V E} (hD : D.IsBalanced)
    (hc : D.Connected) {l : List E} (hl : D.IsTour l) (hg : ∃ g, g ∉ l) :
    ∃ l', D.IsTour l' ∧ l.length < l'.length := by
  classical
  -- A missing edge leaves a vertex of the tour.
  obtain ⟨f, hf, e, he, hfe⟩ := exists_notMem_init_eq_init_mem hD hc hl hg
  -- The remaining edges form a balanced digraph with a tour starting with `f`; splice it in.
  obtain ⟨l', hl', hl'h⟩ :=
    (hD.restrict_compl_tour hl).exists_isTour_head ⟨f, by simp [hf]⟩
  -- A tour of `D|_F` is a tour of `D`.
  have hm : D.IsTour (l'.map Subtype.val) := by
    obtain ⟨hne, hn, hc, hfl⟩ := hl'
    refine ⟨fun h => hne (List.map_eq_nil_iff.1 h), hn.map Subtype.val_injective, ?_, ?_⟩
    · rwa [List.isChain_map]
    · rwa [List.getLast_map, List.head_map]
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  refine ⟨l₁ ++ (l'.map Subtype.val ++ e :: l₂),
    isTour_splice hl hm (by rw [List.head?_map, hl'h]; rfl) hfe ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    simpa using y.2
  · have := List.length_pos_iff.2 hl'.1
    simp only [List.length_append, List.length_cons, List.length_map]
    omega

/-- In a connected balanced digraph, a tour lengthens to an Eulerian tour. -/
private theorem exists_isEulerianTour_of_isTour [Fintype E] {D : FinDigraph V E}
    (hb : D.IsBalanced) (hc : D.Connected) {l : List E} (hl : D.IsTour l) :
    ∃ l', D.IsEulerianTour l' := by
  classical
  -- Lengthen the tour until it uses every edge.
  suffices H : ∀ n (l : List E), Fintype.card E - l.length = n → D.IsTour l →
      ∃ l, D.IsEulerianTour l from H _ l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hn hl
  by_cases hall : ∀ g, g ∈ l
  · exact ⟨l, hl, hall⟩
  push Not at hall
  obtain ⟨l', hl', hlen⟩ := exists_longer_tour hb hc hl hall
  have := hl'.2.1.length_le_card
  exact ih _ (by omega) l' rfl hl'

/-- **Theorem 5.6.1** (p. 54). A digraph without isolated vertices is Eulerian if and only if it
is connected and balanced. -/
@[enumerative_combinatorics "thm_5_6_1"]
theorem isEulerian_iff_connected_and_isBalanced [Fintype E] (h : ∀ v, ¬ D.IsIsolated v) :
    D.IsEulerian ↔ D.Connected ∧ D.IsBalanced := by
  classical
  constructor
  · intro hE
    refine ⟨hE.connected, fun v => ?_⟩
    obtain ⟨-, l, hl, hall⟩ := hE
    have h := hl.countP_init_eq_countP_fin v
    rw [countP_eq_card_filter hl.2.1, countP_eq_card_filter hl.2.1] at h
    rw [indeg_eq_card_filter, outdeg_eq_card_filter]
    simpa [hall] using h.symm
  · rintro ⟨hc, hb⟩
    obtain ⟨v⟩ := hc.nonempty
    obtain ⟨e, -⟩ := exists_edge_of_not_isIsolated (h v)
    obtain ⟨l, hl, -⟩ := hb.exists_isTour_head e
    exact ⟨h, exists_isEulerianTour_of_isTour hb hc hl⟩

end FinDigraph

end EnumerativeCombinatorics
