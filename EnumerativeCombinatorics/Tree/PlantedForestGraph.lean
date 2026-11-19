/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.PlantedForest

/-!
# Planted forests as rooted forests (Section 5.3)

The underlying graph `G(σ)` of a planted forest `σ` is a forest with exactly one root in each
connected component, and every rooted forest arises in this way from exactly one planted forest.

## Main results

* `existsUnique_mem_roots_iterate`: every vertex has exactly one root among its ancestors.
* `isRootedForestPair_toGraph_roots`: `G(σ)` together with the roots of `σ` is a rooted forest.
* `bijOn_toGraph_roots`: `σ ↦ (G(σ), roots of σ)` is a bijection from planted forests to rooted
  forests.
* `numChildren_add_ite_eq_degree`: the degree of `v` in `G(σ)` is its number of children, plus
  one if `v` is not a root.

## Implementation notes

For a vertex `x`, the vertices `y` with `πʲ(x) = y` for some `j` are its ancestors (`x` included).
Being a descendant of a fixed vertex `s` is invariant along the edges of `G(σ)` when `s` is a root,
and along the edges other than `{v, π(v)}` when `s = v`; this gives the uniqueness of the root
reachable from a vertex, and that every edge of `G(σ)` is a bridge, i.e. that `G(σ)` is acyclic.
Conversely, from a rooted forest pair `(G, S)` the predecessor of `v ∉ S` is the second vertex of
the unique path from `v` to the element of `S` reachable from `v`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

open PlantedForest
  (iterate_none iterate_succ_some iterate_eq_none_of_lt)

section Iterate

variable {V : Type*}

/-- A vertex of a planted forest never returns to itself under a positive iterate of `π`. -/
lemma PlantedForest.iterate_ne_self (σ : PlantedForest V) (v : V) {n : ℕ} (hn : 0 < n) :
    (fun o : Option V => o.bind σ.parent)^[n] (some v) ≠ some v := by
  intro h
  obtain ⟨j, hj⟩ := σ.exists_iterate_eq_none v
  have hp : Function.IsPeriodicPt (fun o : Option V => o.bind σ.parent) n (some v) := h
  have h2 : (fun o : Option V => o.bind σ.parent)^[n * j] (some v) = some v := hp.mul_const j
  obtain ⟨k, hk⟩ : ∃ k, n * j = k + j :=
    ⟨n * j - j, by have := Nat.le_mul_of_pos_left j hn; omega⟩
  rw [hk, Function.iterate_add_apply, hj, iterate_none] at h2
  simp at h2

private lemma not_parent_parent (σ : PlantedForest V) {u v : V} (hu : σ.parent u = some v)
    (hv : σ.parent v = some u) : False := by
  apply σ.iterate_ne_self u (n := 2) (by norm_num)
  rw [iterate_succ_some, hu, iterate_succ_some, hv]; rfl

/-- Two vertices are adjacent in `G(σ)` iff one is the predecessor of the other. -/
lemma PlantedForest.toGraph_adj_iff (σ : PlantedForest V) {a b : V} :
    σ.toGraph.Adj a b ↔ σ.parent a = some b ∨ σ.parent b = some a := by
  unfold PlantedForest.toGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;>
    exact σ.iterate_ne_self a Nat.one_pos (by rw [iterate_succ_some, h]; rfl)

private lemma desc_of_parent (σ : PlantedForest V) {s x y : V} (hxy : σ.parent x = some y)
    (h : ∃ j, (fun o : Option V => o.bind σ.parent)^[j] (some y) = some s) :
    ∃ j, (fun o : Option V => o.bind σ.parent)^[j] (some x) = some s := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j + 1, by rwa [iterate_succ_some, hxy]⟩

private lemma desc_parent (σ : PlantedForest V) {s x y : V} (hxy : σ.parent x = some y)
    (h : ∃ j, (fun o : Option V => o.bind σ.parent)^[j] (some x) = some s) (hxs : x ≠ s) :
    ∃ j, (fun o : Option V => o.bind σ.parent)^[j] (some y) = some s := by
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero => exact absurd (Option.some_injective _ hj) hxs
  | succ j => exact ⟨j, by rwa [iterate_succ_some, hxy] at hj⟩

/-- A property preserved along the edges of `G` is preserved along walks: if `P a` and `b` is
reachable from `a`, then `P b`. -/
theorem _root_.SimpleGraph.Reachable.induction_on {G : SimpleGraph V} (P : V → Prop)
    (h : ∀ x y, G.Adj x y → P x → P y) {a b : V} (hab : G.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (h _ _ hadj ha)

private lemma reachable_of_iterate (σ : PlantedForest V) {v w : V} {j : ℕ}
    (h : (fun o : Option V => o.bind σ.parent)^[j] (some v) = some w) :
    σ.toGraph.Reachable v w := by
  induction j generalizing v with
  | zero => cases Option.some_injective _ h; rfl
  | succ j ih =>
    rw [iterate_succ_some] at h
    cases hp : σ.parent v with
    | none => simp [hp, iterate_none] at h
    | some u =>
      rw [hp] at h
      exact (σ.toGraph_adj_iff.2 (Or.inl hp)).reachable.trans (ih h)

end Iterate

section RootPath

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {t : V → V} {q : ∀ v, G.Walk v (t v)}

private def rootPar [DecidableEq V] (S : Finset V) (q : ∀ v, G.Walk v (t v)) (v : V) :
    Option V :=
  if v ∈ S then none else some (q v).snd

private lemma length_snd_eq (hp : IsRootedForestPair G S) (ht : ∀ v, t v ∈ S)
    (hq : ∀ v, (q v).IsPath) {v t' : V} (q' : G.Walk v t') (ht' : t' ∈ S) (hq' : q'.IsPath) :
    q'.length = (q v).length ∧ q'.snd = (q v).snd := by
  obtain rfl : t' = t v := (hp.2 v).unique ⟨ht', q'.reachable⟩ ⟨ht v, (q v).reachable⟩
  have := hp.1.subsingleton_path v (t v)
  obtain rfl : q' = q v :=
    congrArg Subtype.val (Subsingleton.elim (⟨q', hq'⟩ : G.Path v _) ⟨q v, hq v⟩)
  exact ⟨rfl, rfl⟩

private lemma rootPar_eq_some [DecidableEq V] (hp : IsRootedForestPair G S) (ht : ∀ v, t v ∈ S)
    (hq : ∀ v, (q v).IsPath) {v t' : V} (q' : G.Walk v t') (ht' : t' ∈ S) (hq' : q'.IsPath)
    (hv : v ∉ S) : rootPar S q v = some q'.snd := by
  rw [rootPar, if_neg hv, (length_snd_eq hp ht hq q' ht' hq').2]

private lemma exists_rootPar_step [DecidableEq V] (hp : IsRootedForestPair G S)
    (ht : ∀ v, t v ∈ S) (hq : ∀ v, (q v).IsPath) {v t' : V} (q' : G.Walk v t') (ht' : t' ∈ S)
    (hq' : q'.IsPath) (hv : v ∉ S) :
    ∃ w, G.Adj v w ∧ rootPar S q v = some w ∧
      ∃ q'' : G.Walk w t', q''.IsPath ∧ q''.length + 1 = q'.length := by
  cases q' with
  | nil => exact absurd ht' hv
  | cons h q'' =>
    refine ⟨_, h, ?_, q'', ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hq').1, rfl⟩
    rw [rootPar_eq_some hp ht hq _ ht' hq' hv, SimpleGraph.Walk.snd_cons]

private lemma iterate_rootPar_eq_none [DecidableEq V] (hp : IsRootedForestPair G S)
    (ht : ∀ v, t v ∈ S) (hq : ∀ v, (q v).IsPath) (n : ℕ) :
    ∀ v, (q v).length = n → (fun o : Option V => o.bind (rootPar S q))^[n + 1] (some v) = none := by
  induction n with
  | zero =>
    intro v hv
    by_cases hS : v ∈ S
    · rw [iterate_succ_some, rootPar, if_pos hS]
      rfl
    · obtain ⟨w, -, -, q'', -, hl⟩ := exists_rootPar_step hp ht hq (q v) (ht v) (hq v) hS
      omega
  | succ n ih =>
    intro v hv
    by_cases hS : v ∈ S
    · rw [iterate_succ_some, rootPar, if_pos hS, iterate_none]
    · obtain ⟨w, -, hw, q'', hq'', hl⟩ := exists_rootPar_step hp ht hq (q v) (ht v) (hq v) hS
      rw [iterate_succ_some, hw]
      exact ih w (by rw [← (length_snd_eq hp ht hq q'' (ht v) hq'').1]; omega)

private lemma rootPar_adj_iff [DecidableEq V] (hp : IsRootedForestPair G S) (ht : ∀ v, t v ∈ S)
    (hq : ∀ v, (q v).IsPath) {a b : V} :
    rootPar S q a = some b ∨ rootPar S q b = some a ↔ G.Adj a b := by
  have hdir : ∀ x y, rootPar S q x = some y → G.Adj x y := by
    intro x y hxy
    by_cases hS : x ∈ S
    · simp [rootPar, hS] at hxy
    · obtain ⟨w, hw, hw', -⟩ := exists_rootPar_step hp ht hq (q x) (ht x) (hq x) hS
      rw [hw'] at hxy
      cases Option.some_injective _ hxy
      exact hw
  refine ⟨fun h => h.elim (hdir a b) fun h => (hdir b a h).symm, fun hab => ?_⟩
  by_cases ha : a ∈ (q b).support
  · have hsnd := (hp.1.eq_snd_of_adj_start (hq b) hab.symm ha).symm
    have hbS : b ∉ S := fun hbS => hab.ne <| hsnd.symm.trans
      (length_snd_eq hp ht hq (SimpleGraph.Walk.nil : G.Walk b b) hbS
        SimpleGraph.Walk.IsPath.nil).2.symm
    exact Or.inr (by rw [rootPar_eq_some hp ht hq (q b) (ht b) (hq b) hbS, hsnd])
  · have hcons : (SimpleGraph.Walk.cons hab (q b)).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hq b, ha⟩
    have haS : a ∉ S := by
      intro haS
      have e : a = t b := (hp.2 a).unique ⟨haS, SimpleGraph.Reachable.refl a⟩
        ⟨ht b, (SimpleGraph.Walk.cons hab (q b)).reachable⟩
      exact ha (e ▸ (q b).end_mem_support)
    exact Or.inl (by rw [rootPar_eq_some hp ht hq _ (ht b) hcons haS, SimpleGraph.Walk.snd_cons])

end RootPath

section Descendants

variable {V : Type*} [Fintype V]

/-- The roots of a planted forest are the vertices without a predecessor. -/
lemma PlantedForest.mem_roots_iff (σ : PlantedForest V) {v : V} :
    v ∈ σ.roots ↔ σ.parent v = none := by
  simp [PlantedForest.roots]

/-- Being a descendant of a root is invariant along the edges of `G(σ)`. -/
private lemma desc_of_reachable (σ : PlantedForest V) {s a b : V} (hs : s ∈ σ.roots)
    (hab : σ.toGraph.Reachable a b)
    (ha : ∃ j, (fun o : Option V => o.bind σ.parent)^[j] (some a) = some s) :
    ∃ j, (fun o : Option V => o.bind σ.parent)^[j] (some b) = some s := by
  refine hab.induction_on
    (fun x => ∃ j, (fun o : Option V => o.bind σ.parent)^[j] (some x) = some s)
    (fun x y hxy hx => ?_) ha
  rcases σ.toGraph_adj_iff.1 hxy with h | h
  · refine desc_parent σ h hx ?_
    rintro rfl
    simp [σ.mem_roots_iff.1 hs] at h
  · exact desc_of_parent σ h hx

omit [Fintype V] in
/-- The edge from a vertex to its predecessor is a bridge of `G(σ)`. -/
private lemma not_reachable_deleteEdges (σ : PlantedForest V) {v u : V}
    (hvu : σ.parent v = some u) :
    ¬(σ.toGraph.deleteEdges {s(v, u)}).Reachable v u := by
  intro hr
  have key := SimpleGraph.Reachable.induction_on
    (fun x => ∃ j, (fun o : Option V => o.bind σ.parent)^[j] (some x) = some v)
    (fun x y hxy hx => by
      rw [SimpleGraph.deleteEdges_adj] at hxy
      obtain ⟨hxy, hne⟩ := hxy
      rcases σ.toGraph_adj_iff.1 hxy with h | h
      · refine desc_parent σ h hx ?_
        rintro rfl
        rw [hvu] at h
        cases Option.some_injective _ h
        exact hne rfl
      · exact desc_of_parent σ h hx) hr ⟨0, rfl⟩
  obtain ⟨j, hj⟩ := key
  exact σ.iterate_ne_self v (n := j + 1) (by omega) (by rwa [iterate_succ_some, hvu])

end Descendants

/-- Every vertex of a planted forest lies above exactly one root: there is exactly one root `s`
with `πʲ(v) = s` for some `j ≥ 0` (EC2 p. 23). -/
@[enumerative_combinatorics "lem_5_3_p23_unique_root"]
theorem existsUnique_mem_roots_iterate {V : Type*} [Fintype V]
    (σ : PlantedForest V) (v : V) :
    ∃! s, s ∈ σ.roots ∧ ∃ j, (fun o => o.bind σ.parent)^[j] (some v) = some s := by
  classical
  have hex := σ.exists_iterate_eq_none v
  have hspec : (fun o : Option V => o.bind σ.parent)^[Nat.find hex] (some v) = none :=
    Nat.find_spec hex
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine ⟨Nat.find hex - 1, ?_⟩
    have : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hspec
      simp at hspec
    omega
  have hkne : (fun o : Option V => o.bind σ.parent)^[k] (some v) ≠ none :=
    Nat.find_min hex (by omega)
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hkne
  have hsroot : σ.parent s = none := by
    rw [hk, Function.iterate_succ_apply', hs] at hspec
    exact hspec
  refine ⟨s, ⟨σ.mem_roots_iff.2 hsroot, k, hs⟩, ?_⟩
  rintro s' ⟨hs', b, hb⟩
  rcases lt_trichotomy k b with hlt | rfl | hgt
  · rw [iterate_eq_none_of_lt hs hsroot hlt] at hb
    simp at hb
  · rw [hs] at hb
    exact (Option.some_injective _ hb).symm
  · rw [iterate_eq_none_of_lt hb (σ.mem_roots_iff.1 hs') hgt] at hs
    simp at hs

variable {V : Type*} [Fintype V]

/-- The underlying graph of a planted forest, with its roots, is a forest with one root in each
component (EC2 p. 23). -/
@[enumerative_combinatorics "lem_5_3_p23_planted_forest_is_pair"]
theorem isRootedForestPair_toGraph_roots (σ : PlantedForest V) :
    IsRootedForestPair σ.toGraph σ.roots := by
  refine ⟨SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 fun v w hvw => ?_, fun v => ?_⟩
  · rw [SimpleGraph.isBridge_iff]
    rcases σ.toGraph_adj_iff.1 hvw with h | h
    · exact not_reachable_deleteEdges σ h
    · rw [Sym2.eq_swap]
      exact fun hr => not_reachable_deleteEdges σ h hr.symm
  · obtain ⟨s, ⟨hs, hjs⟩, huniq⟩ := existsUnique_mem_roots_iterate σ v
    refine ⟨s, ⟨hs, ?_⟩, fun y ⟨hy, hry⟩ => huniq y ⟨hy, ?_⟩⟩
    · obtain ⟨j, hj⟩ := hjs
      exact reachable_of_iterate σ hj
    · exact desc_of_reachable σ hy hry.symm ⟨0, rfl⟩

/-- A planted forest is determined by its underlying graph and its set of roots. -/
theorem eq_of_toGraph_eq_of_roots_eq {σ τ : PlantedForest V} (hG : σ.toGraph = τ.toGraph)
    (hR : σ.roots = τ.roots) : σ = τ := by
  have key : ∀ n v, (fun o : Option V => o.bind σ.parent)^[n] (some v) = none →
      σ.parent v = τ.parent v := by
    intro n
    induction n with
    | zero => intro v h; simp at h
    | succ n ih =>
      intro v hn
      cases hp : σ.parent v with
      | none =>
        have hv : v ∈ σ.roots := σ.mem_roots_iff.2 hp
        rw [hR] at hv
        exact (τ.mem_roots_iff.1 hv).symm
      | some u =>
        have hadj : σ.toGraph.Adj v u := σ.toGraph_adj_iff.2 (Or.inl hp)
        rw [hG, PlantedForest.toGraph_adj_iff] at hadj
        rcases hadj with h | h
        · exact h.symm
        · rw [iterate_succ_some, hp] at hn
          exact (not_parent_parent σ hp ((ih u hn).trans h)).elim
  exact PlantedForest.ext (funext fun v => key _ v (σ.exists_iterate_eq_none v).choose_spec)

/-- Planted forests on `V` are the forests on `V` with one chosen root in each component:
`σ ↦ (G(σ), roots σ)` is a bijection onto the rooted forest pairs (EC2 p. 23). -/
@[enumerative_combinatorics "lem_5_3_p23_planted_forest_graph"]
theorem bijOn_toGraph_roots :
    Set.BijOn (fun σ : PlantedForest V => (σ.toGraph, σ.roots)) Set.univ
      {p | IsRootedForestPair p.1 p.2} := by
  classical
  refine ⟨fun σ _ => isRootedForestPair_toGraph_roots σ, fun σ _ τ _ h =>
    eq_of_toGraph_eq_of_roots_eq (congrArg Prod.fst h) (congrArg Prod.snd h), ?_⟩
  rintro ⟨G, S⟩ (hp : IsRootedForestPair G S)
  have hex : ∀ v, ∃ t, t ∈ S ∧ ∃ q : G.Walk v t, q.IsPath := fun v => by
    obtain ⟨s, ⟨hs, ⟨w⟩⟩, -⟩ := hp.2 v
    exact ⟨s, hs, w.bypass, w.bypass_isPath⟩
  choose t ht q hq using hex
  let σ : PlantedForest V :=
    ⟨rootPar S q, fun v => ⟨_, iterate_rootPar_eq_none hp ht hq _ v rfl⟩⟩
  refine ⟨σ, Set.mem_univ _, Prod.ext ?_ ?_⟩
  · ext a b
    change σ.toGraph.Adj a b ↔ G.Adj a b
    rw [σ.toGraph_adj_iff]
    exact rootPar_adj_iff hp ht hq
  · ext v
    change v ∈ σ.roots ↔ v ∈ S
    rw [σ.mem_roots_iff]
    change rootPar S q v = none ↔ v ∈ S
    rw [rootPar]
    split_ifs with h <;> simp [h]

open Classical in
/-- `deg_σ v + [π(v) ≠ ⊥] = deg_{G(σ)} v`: the successors of `v` are its graph neighbours other
than its predecessor (EC2 p. 29). -/
@[enumerative_combinatorics "lem_5_3_p29_num_children_graph"]
theorem numChildren_add_ite_eq_degree [DecidableEq V]
    (σ : PlantedForest V) (v : V) :
    σ.numChildren v + (if σ.parent v = none then 0 else 1) = σ.toGraph.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : σ.toGraph.neighborFinset v = σ.children v ∪ (σ.parent v).toFinset := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, σ.toGraph_adj_iff, Finset.mem_union, Option.mem_toFinset,
      Option.mem_def, PlantedForest.children, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact Or.comm
  have hd : Disjoint (σ.children v) (σ.parent v).toFinset := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [PlantedForest.children, Finset.mem_filter] at hu
    rw [Option.mem_toFinset, Option.mem_def] at hu'
    exact not_parent_parent σ hu.2 hu'
  rw [hN, Finset.card_union_of_disjoint hd, PlantedForest.numChildren]
  rcases hpv : σ.parent v with _ | w <;> simp

end EnumerativeCombinatorics
