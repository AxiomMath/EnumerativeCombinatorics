/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.PlantedForest

/-!
# Recursions for planted forests (Section 5.3)

The two bijective recursions for planted forests: splitting off a component,
`k p_k(n) = ∑_j C(n, j) r(j) p_{k-1}(n - j)`, and deleting the root of a rooted tree,
`r(n) = n p(n - 1)`.

## Main results

* `mul_numPlantedForests_eq_sum`: `k p_k(n) = ∑_j C(n, j) r(j) p_{k-1}(n - j)` for `k ≥ 1`.
* `numRootedTrees_eq_mul`: `r(n) = n p(n - 1)` for `n ≥ 1`.

## Implementation notes

Both identities are proved by explicit bijections. For a predicate `P` on the vertex set,
`PlantedForest.restrict σ P` is the planted forest on `{v // P v}` obtained by cutting every edge
leaving `P`, and `PlantedForest.glue P τ ρ` puts a planted forest on `{v // P v}` next to one on
`{v // ¬ P v}`. The component of a root `s` is the set of vertices whose root (the last vertex
before `⊥` on the path of predecessors, `PlantedForest.root`) is `s`; splitting it off is
restriction, and gluing is the inverse. Deleting the root `s` of a rooted tree is restriction to
`{v // v ≠ s}`, inverted by `PlantedForest.attach`, which makes `s` the predecessor of every root.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999], Section 5.3.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace PlantedForest

open EnumerativeCombinatorics.PlantedForest

variable {V W : Type*}

/-! ### Restriction -/

/-- The predecessor map of `σ` restricted to `{v // P v}`: a predecessor outside `P` becomes
`⊥`. -/
def restrictParent (σ : PlantedForest V) (P : V → Prop) [DecidablePred P] (w : {v // P v}) :
    Option {v // P v} :=
  (σ.parent w.1).bind fun u => if h : P u then some ⟨u, h⟩ else none

/-- After `j` steps from `w`, the restricted predecessor map has either reached `⊥`, or agrees
with the predecessor map of `σ` after `j` steps from `w`. -/
theorem iterate_restrictParent (σ : PlantedForest V) (P : V → Prop) [DecidablePred P] (j : ℕ)
    (w : {v // P v}) :
    (fun o => o.bind (restrictParent σ P))^[j] (some w) = none ∨
      ((fun o => o.bind (restrictParent σ P))^[j] (some w)).map Subtype.val =
        (fun o => o.bind σ.parent)^[j] (some w.1) := by
  induction j generalizing w with
  | zero => exact Or.inr rfl
  | succ j ih =>
    rw [iterate_succ_some, iterate_succ_some]
    rcases hp : σ.parent w.1 with _ | u
    · left
      have : restrictParent σ P w = none := by simp [restrictParent, hp]
      rw [this, iterate_none]
    · by_cases hu : P u
      · have : restrictParent σ P w = some ⟨u, hu⟩ := by simp [restrictParent, hp, hu]
        rw [this]
        exact ih ⟨u, hu⟩
      · left
        have : restrictParent σ P w = none := by simp [restrictParent, hp, hu]
        rw [this, iterate_none]

/-- The restriction of a planted forest to `{v // P v}`, cutting the edges leaving `P`. -/
def restrict (σ : PlantedForest V) (P : V → Prop) [DecidablePred P] :
    PlantedForest {v // P v} where
  parent := restrictParent σ P
  exists_iterate_eq_none w := by
    obtain ⟨j, hj⟩ := σ.exists_iterate_eq_none w.1
    exact ⟨j, (iterate_restrictParent σ P j w).elim id
      fun h => Option.map_eq_none_iff.mp (h.trans hj)⟩

/-- The predecessor map of `restrict σ P` is `restrictParent σ P`. -/
theorem restrict_parent (σ : PlantedForest V) (P : V → Prop) [DecidablePred P] (w : {v // P v}) :
    (restrict σ P).parent w = restrictParent σ P w := rfl

/-- If `P` is closed under taking predecessors, the roots of `restrict σ P` are the roots of `σ`
lying in `P`. -/
theorem roots_restrict [Fintype V] (σ : PlantedForest V) (P : V → Prop) [DecidablePred P]
    [Fintype {v // P v}] (hP : ∀ v u, P v → σ.parent v = some u → P u) :
    (restrict σ P).roots = σ.roots.subtype P := by
  ext w
  simp only [roots, mem_filter, mem_univ, true_and, mem_subtype, restrict_parent, restrictParent]
  rcases hp : σ.parent w.1 with _ | u
  · simp [hp]
  · simp [hp, hP w.1 u w.2 hp]

/-- If `P` is closed under taking predecessors, the number of roots of `restrict σ P` is the number
of roots of `σ` lying in `P`. -/
theorem card_roots_restrict [Fintype V] (σ : PlantedForest V) (P : V → Prop) [DecidablePred P]
    [Fintype {v // P v}] (hP : ∀ v u, P v → σ.parent v = some u → P u) :
    #(restrict σ P).roots = #(σ.roots.filter P) := by
  rw [roots_restrict σ P hP, card_subtype]

/-! ### Gluing -/

/-- The predecessor map of two planted forests on `{v // P v}` and `{v // ¬ P v}` side by side. -/
def glueParent (P : V → Prop) [DecidablePred P] (τ : PlantedForest {v // P v})
    (ρ : PlantedForest {v // ¬ P v}) (v : V) : Option V :=
  if h : P v then (τ.parent ⟨v, h⟩).map Subtype.val else (ρ.parent ⟨v, h⟩).map Subtype.val

/-- On `{v // P v}`, `glueParent P τ ρ` is the predecessor map of `τ`. -/
theorem glueParent_left (P : V → Prop) [DecidablePred P] (τ : PlantedForest {v // P v})
    (ρ : PlantedForest {v // ¬ P v}) (w : {v // P v}) :
    glueParent P τ ρ w.1 = (τ.parent w).map Subtype.val := by
  simp [glueParent, w.2]

/-- On `{v // ¬ P v}`, `glueParent P τ ρ` is the predecessor map of `ρ`. -/
theorem glueParent_right (P : V → Prop) [DecidablePred P] (τ : PlantedForest {v // P v})
    (ρ : PlantedForest {v // ¬ P v}) (w : {v // ¬ P v}) :
    glueParent P τ ρ w.1 = (ρ.parent w).map Subtype.val := by
  simp [glueParent, w.2]

/-- Two planted forests on `{v // P v}` and `{v // ¬ P v}` side by side, a planted forest on
`V`. -/
def glue (P : V → Prop) [DecidablePred P] (τ : PlantedForest {v // P v})
    (ρ : PlantedForest {v // ¬ P v}) : PlantedForest V where
  parent := glueParent P τ ρ
  exists_iterate_eq_none v := by
    by_cases h : P v
    · obtain ⟨j, hj⟩ := τ.exists_iterate_eq_none ⟨v, h⟩
      exact ⟨j, by simpa [hj] using iterate_bind_map (glueParent_left P τ ρ) j (some ⟨v, h⟩)⟩
    · obtain ⟨j, hj⟩ := ρ.exists_iterate_eq_none ⟨v, h⟩
      exact ⟨j, by simpa [hj] using iterate_bind_map (glueParent_right P τ ρ) j (some ⟨v, h⟩)⟩

/-- The predecessor map of `glue P τ ρ` is `glueParent P τ ρ`. -/
theorem glue_parent (P : V → Prop) [DecidablePred P] (τ : PlantedForest {v // P v})
    (ρ : PlantedForest {v // ¬ P v}) (v : V) : (glue P τ ρ).parent v = glueParent P τ ρ v := rfl

/-- In `glue P τ ρ`, a vertex and its predecessor either both lie in `P` or both do not. -/
theorem glue_closed (P : V → Prop) [DecidablePred P] (τ : PlantedForest {v // P v})
    (ρ : PlantedForest {v // ¬ P v}) (v u : V) (h : (glue P τ ρ).parent v = some u) :
    (P v ↔ P u) := by
  rw [glue_parent, glueParent] at h
  split_ifs at h with hv
  · obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact iff_of_true hv u'.2
  · obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact iff_of_false hv u'.2

/-- Restricting `glue P τ ρ` to `{v // P v}` gives `τ`. -/
theorem restrict_glue_left (P : V → Prop) [DecidablePred P] (τ : PlantedForest {v // P v})
    (ρ : PlantedForest {v // ¬ P v}) : restrict (glue P τ ρ) P = τ := by
  ext1
  funext w
  rw [restrict_parent, restrictParent, glue_parent, glueParent_left]
  rcases τ.parent w with _ | u
  · rfl
  · simp [u.2]

/-- Restricting `glue P τ ρ` to `{v // ¬ P v}` gives `ρ`. -/
theorem restrict_glue_right (P : V → Prop) [DecidablePred P] (τ : PlantedForest {v // P v})
    (ρ : PlantedForest {v // ¬ P v}) : restrict (glue P τ ρ) (fun v => ¬ P v) = ρ := by
  ext1
  funext w
  rw [restrict_parent, restrictParent, glue_parent, glueParent_right]
  rcases ρ.parent w with _ | u
  · rfl
  · simp [u.2]

/-- If a vertex and its predecessor in `σ` always both lie in `P` or both do not, then `σ` is
the gluing of its restrictions to `{v // P v}` and `{v // ¬ P v}`. -/
theorem glue_restrict (σ : PlantedForest V) (P : V → Prop) [DecidablePred P]
    (hP : ∀ v u, σ.parent v = some u → (P v ↔ P u)) :
    glue P (restrict σ P) (restrict σ fun v => ¬ P v) = σ := by
  ext1
  funext v
  rw [glue_parent, glueParent]
  split_ifs with hv
  · rw [restrict_parent, restrictParent]
    rcases hp : σ.parent v with _ | u
    · rfl
    · simp [(hP v u hp).mp hv]
  · rw [restrict_parent, restrictParent]
    rcases hp : σ.parent v with _ | u
    · rfl
    · have hu : ¬ P u := fun h => hv ((hP v u hp).mpr h)
      simp [hu]

/-! ### Attaching a new root -/

/-- The predecessor map making `s` the predecessor of every root of a planted forest on
`{v // v ≠ s}`. -/
def attachParent (s : V) (ρ : PlantedForest {v // v ≠ s}) [DecidableEq V] (v : V) : Option V :=
  if h : v = s then none else some ((ρ.parent ⟨v, h⟩).elim s Subtype.val)

/-- If iterating the predecessor map of `ρ` from `w` reaches `⊥` after `j` steps, then iterating
`attachParent s ρ` from `w` reaches `s`. -/
theorem exists_iterate_attachParent [DecidableEq V] (s : V) (ρ : PlantedForest {v // v ≠ s})
    (j : ℕ) :
    ∀ w : {v // v ≠ s}, (fun o => o.bind ρ.parent)^[j] (some w) = none →
      ∃ m, (fun o => o.bind (attachParent s ρ))^[m] (some w.1) = some s := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro w h
    rw [iterate_succ_some] at h
    rcases hp : ρ.parent w with _ | u
    · refine ⟨1, ?_⟩
      simp [attachParent, w.2, hp]
    · rw [hp] at h
      obtain ⟨m, hm⟩ := ih u h
      refine ⟨m + 1, ?_⟩
      rw [iterate_succ_some]
      simpa [attachParent, w.2, hp] using hm

/-- Make `s` the predecessor of every root of a planted forest on `{v // v ≠ s}`: a rooted tree on
`V` with root `s`. -/
def attach [DecidableEq V] (s : V) (ρ : PlantedForest {v // v ≠ s}) : PlantedForest V where
  parent := attachParent s ρ
  exists_iterate_eq_none v := by
    obtain ⟨m, hm⟩ : ∃ m, (fun o => o.bind (attachParent s ρ))^[m] (some v) = some s := by
      by_cases h : v = s
      · exact ⟨0, by simp [h]⟩
      · obtain ⟨j, hj⟩ := ρ.exists_iterate_eq_none ⟨v, h⟩
        exact exists_iterate_attachParent s ρ j ⟨v, h⟩ hj
    refine ⟨m + 1, ?_⟩
    rw [Function.iterate_succ_apply', hm]
    simp [attachParent]

/-- The predecessor map of `attach s ρ` is `attachParent s ρ`. -/
theorem attach_parent [DecidableEq V] (s : V) (ρ : PlantedForest {v // v ≠ s}) (v : V) :
    (attach s ρ).parent v = attachParent s ρ v := rfl

/-- The only root of `attach s ρ` is `s`. -/
theorem roots_attach [Fintype V] [DecidableEq V] (s : V) (ρ : PlantedForest {v // v ≠ s}) :
    (attach s ρ).roots = {s} := by
  ext v
  by_cases h : v = s <;> simp [roots, attach_parent, attachParent, h]

/-- Restricting `attach s ρ` to `{v // v ≠ s}` gives `ρ`. -/
theorem restrict_attach [DecidableEq V] (s : V) (ρ : PlantedForest {v // v ≠ s}) :
    restrict (attach s ρ) (· ≠ s) = ρ := by
  ext1
  funext w
  rw [restrict_parent, restrictParent, attach_parent, attachParent, dif_neg w.2]
  rcases ρ.parent w with _ | u
  · simp
  · simp [u.2]

/-- A planted forest with sole root `s` is obtained by attaching `s` to its restriction to
`{v // v ≠ s}`. -/
theorem attach_restrict [Fintype V] [DecidableEq V] (s : V) (σ : PlantedForest V)
    (h : σ.roots = {s}) : attach s (restrict σ (· ≠ s)) = σ := by
  have hr : ∀ v, σ.parent v = none ↔ v = s := fun v => by
    simpa [roots] using congrArg (v ∈ ·) h
  ext1
  funext v
  rw [attach_parent, attachParent]
  split_ifs with hv
  · exact ((hr v).mpr hv).symm
  · rw [restrict_parent, restrictParent]
    rcases hp : σ.parent v with _ | u
    · exact absurd ((hr v).mp hp) hv
    · by_cases hu : u = s <;> simp [hu]

/-- The number of planted forests on `W` is `numAllPlantedForests (Fintype.card W)`. -/
theorem card_eq_numAllPlantedForests [Fintype W] :
    Fintype.card (PlantedForest W) = numAllPlantedForests (Fintype.card W) :=
  Fintype.card_congr (PlantedForest.congr (Fintype.equivFin W))

/-- The planted forests on `V` with sole root `s` are equinumerous with the planted forests on
`{v // v ≠ s}`. -/
theorem card_filter_roots_eq_singleton [Fintype V] [DecidableEq V] (s : V) :
    #{σ : PlantedForest V | σ.roots = {s}} = Fintype.card (PlantedForest {v // v ≠ s}) := by
  rw [← card_univ]
  exact card_bij' (fun σ _ => restrict σ (· ≠ s)) (fun ρ _ => attach s ρ) (by simp)
    (by simp [roots_attach]) (fun σ hσ => attach_restrict s σ (mem_filter.mp hσ).2)
    (fun ρ _ => restrict_attach s ρ)

/-- The number of planted forests on `V` with exactly one root is `|V| p(|V| - 1)`, where `p(m)`
is the number of planted forests on `m` vertices. -/
theorem card_filter_card_roots_eq_one [Fintype V] :
    #{σ : PlantedForest V | #σ.roots = 1} =
      Fintype.card V * numAllPlantedForests (Fintype.card V - 1) := by
  classical
  have : ({σ : PlantedForest V | #σ.roots = 1} : Finset _) =
      univ.biUnion fun s => {σ : PlantedForest V | σ.roots = {s}} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, card_eq_one]
  rw [this, card_biUnion]
  · simp_rw [card_filter_roots_eq_singleton, card_eq_numAllPlantedForests]
    simp [Fintype.card_subtype_compl]
  · intro s _ t _ hst
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro σ _ hs ht
    exact hst (singleton_injective (hs.symm.trans ht))

/-! ### The root below a vertex -/

/-- Iterating the predecessor map from any vertex reaches a root. -/
theorem exists_root (σ : PlantedForest V) (v : V) :
    ∃ s, σ.parent s = none ∧ ∃ j, (fun o => o.bind σ.parent)^[j] (some v) = some s := by
  obtain ⟨j, hj⟩ := σ.exists_iterate_eq_none v
  induction j generalizing v with
  | zero => simp at hj
  | succ j ih =>
    rw [iterate_succ_some] at hj
    rcases hp : σ.parent v with _ | u
    · exact ⟨v, hp, 0, rfl⟩
    · rw [hp] at hj
      obtain ⟨s, hs, m, hm⟩ := ih u hj
      exact ⟨s, hs, m + 1, by rw [iterate_succ_some, hp, hm]⟩

/-- Iterating the predecessor map from `v` reaches at most one root. -/
theorem eq_of_iterate_eq_some {σ : PlantedForest V} {v s t : V} {i j : ℕ}
    (hs : σ.parent s = none) (ht : σ.parent t = none)
    (hi : (fun o => o.bind σ.parent)^[i] (some v) = some s)
    (hj : (fun o => o.bind σ.parent)^[j] (some v) = some t) : s = t := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [iterate_eq_none_of_lt hi hs h] at hj
    simp at hj
  · rw [hi] at hj
    exact Option.some_injective _ hj
  · rw [iterate_eq_none_of_lt hj ht h] at hi
    simp at hi

/-- The root of the component of `v`: the root reached from `v` by iterating the predecessor
map. -/
noncomputable def root (σ : PlantedForest V) (v : V) : V :=
  (exists_root σ v).choose

/-- `root σ v` is a root of `σ`. -/
theorem parent_root (σ : PlantedForest V) (v : V) : σ.parent (root σ v) = none :=
  (exists_root σ v).choose_spec.1

/-- Iterating the predecessor map from `v` reaches `root σ v`. -/
theorem exists_iterate_root (σ : PlantedForest V) (v : V) :
    ∃ j, (fun o => o.bind σ.parent)^[j] (some v) = some (root σ v) :=
  (exists_root σ v).choose_spec.2

/-- If iterating the predecessor map from `v` reaches the root `s`, then `root σ v = s`. -/
theorem root_eq_of_iterate {σ : PlantedForest V} {v s : V} {j : ℕ} (hs : σ.parent s = none)
    (hj : (fun o => o.bind σ.parent)^[j] (some v) = some s) : root σ v = s := by
  obtain ⟨i, hi⟩ := exists_iterate_root σ v
  exact eq_of_iterate_eq_some (parent_root σ v) hs hi hj

/-- A root is its own root. -/
theorem root_eq_self {σ : PlantedForest V} {v : V} (h : σ.parent v = none) : root σ v = v :=
  root_eq_of_iterate (j := 0) h rfl

/-- A vertex and its predecessor have the same root. -/
theorem root_eq_root_of_parent {σ : PlantedForest V} {v u : V} (h : σ.parent v = some u) :
    root σ v = root σ u := by
  obtain ⟨j, hj⟩ := exists_iterate_root σ u
  exact root_eq_of_iterate (j := j + 1) (parent_root σ u) (by rw [iterate_succ_some, h, hj])

/-- A map compatible with the predecessor maps sends the root of `w` to the root of its image. -/
theorem root_map {σ : PlantedForest V} {τ : PlantedForest W} {i : W → V}
    (h : ∀ w, σ.parent (i w) = (τ.parent w).map i) (w : W) : root σ (i w) = i (root τ w) := by
  obtain ⟨j, hj⟩ := exists_iterate_root τ w
  refine root_eq_of_iterate (j := j) (by rw [h, parent_root]; rfl) ?_
  simpa [hj] using iterate_bind_map h j (some w)

/-! ### Splitting off a component -/

section Component

variable [Fintype V] [DecidableEq V]

/-- The vertex set of the component of `σ` with root `s`. -/
noncomputable def componentOf (σ : PlantedForest V) (s : V) : Finset V :=
  univ.filter fun v => root σ v = s

/-- A vertex lies in the component with root `s` if and only if its predecessor does. -/
theorem mem_componentOf_iff_of_parent {σ : PlantedForest V} {s v u : V}
    (h : σ.parent v = some u) : (v ∈ componentOf σ s ↔ u ∈ componentOf σ s) := by
  simp [componentOf, root_eq_root_of_parent h]

/-- The only root of `σ` in the component with root `s` is `s`. -/
theorem filter_roots_mem_componentOf {σ : PlantedForest V} {s : V} (hs : σ.parent s = none) :
    σ.roots.filter (fun v => v ∈ componentOf σ s) = {s} := by
  ext r
  simp only [mem_filter, roots, mem_univ, true_and, componentOf, mem_singleton]
  constructor
  · rintro ⟨hr, h⟩
    rwa [root_eq_self hr] at h
  · rintro rfl
    exact ⟨hs, root_eq_self hs⟩

/-- A root of a planted forest with exactly one root. -/
noncomputable def theRoot {τ : PlantedForest W} [Fintype W] (h : #τ.roots = 1) : W :=
  (card_eq_one.mp h).choose

/-- The roots of a planted forest with exactly one root are `{theRoot h}`. -/
theorem roots_eq_theRoot {τ : PlantedForest W} [Fintype W] (h : #τ.roots = 1) :
    τ.roots = {theRoot h} :=
  (card_eq_one.mp h).choose_spec

/-- The number of roots of `glue (· ∈ J) τ ρ` is the number of roots of `τ` plus that of `ρ`. -/
theorem card_roots_glue (J : Finset V) (τ : PlantedForest {v // v ∈ J})
    (ρ : PlantedForest {v // v ∉ J}) :
    #(glue (fun v => v ∈ J) τ ρ).roots = #τ.roots + #ρ.roots := by
  rw [← card_filter_add_card_filter_not (fun v => v ∈ J)]
  have hl := card_roots_restrict (glue (fun v => v ∈ J) τ ρ) (fun v => v ∈ J)
    (fun v u hv h => (glue_closed _ τ ρ v u h).mp hv)
  have hr := card_roots_restrict (glue (fun v => v ∈ J) τ ρ) (fun v => v ∉ J)
    (fun v u hv h => fun hu => hv ((glue_closed _ τ ρ v u h).mpr hu))
  rw [restrict_glue_left] at hl
  rw [restrict_glue_right] at hr
  rw [hl, hr]

/-- The component of `glue (· ∈ J) τ ρ` with root the root of the rooted tree `τ` is `J`. -/
theorem componentOf_glue (J : Finset V) {τ : PlantedForest {v // v ∈ J}}
    (ρ : PlantedForest {v // v ∉ J}) (hτ : #τ.roots = 1) :
    componentOf (glue (fun v => v ∈ J) τ ρ) (theRoot hτ).1 = J := by
  have htJ : (theRoot hτ).1 ∈ J := (theRoot hτ).2
  ext v
  simp only [componentOf, mem_filter, mem_univ, true_and]
  by_cases hv : v ∈ J
  · rw [show v = (⟨v, hv⟩ : {v // v ∈ J}).1 from rfl,
      root_map (glueParent_left (fun v => v ∈ J) τ ρ)]
    have : root τ ⟨v, hv⟩ ∈ τ.roots := mem_filter.mpr ⟨mem_univ _, parent_root τ _⟩
    rw [roots_eq_theRoot hτ, mem_singleton] at this
    rw [this]
    exact iff_of_true rfl hv
  · rw [show v = (⟨v, hv⟩ : {v // v ∉ J}).1 from rfl,
      root_map (glueParent_right (fun v => v ∈ J) τ ρ)]
    exact iff_of_false (fun h => (root ρ ⟨v, hv⟩).2 (h ▸ htJ)) hv

/-- For `k ≥ 1`, the pairs of a planted forest on `V` with `k` roots and one of its roots whose
component has vertex set `J` are equinumerous with the pairs of a rooted tree on `J` and a
planted forest on the complement of `J` with `k - 1` roots. -/
theorem card_fiber (k : ℕ) (hk : 1 ≤ k) (J : Finset V) :
    #{x ∈ (univ.filter fun σ : PlantedForest V => #σ.roots = k).sigma (fun σ => σ.roots) |
        componentOf x.1 x.2 = J} =
      #(({τ : PlantedForest {v // v ∈ J} | #τ.roots = 1} : Finset _) ×ˢ
        ({ρ : PlantedForest {v // v ∉ J} | #ρ.roots = k - 1} : Finset _)) := by
  refine card_bij' (fun x _ => (restrict x.1 (fun v => v ∈ J), restrict x.1 (fun v => v ∉ J)))
    (fun y hy => ⟨glue (fun v => v ∈ J) y.1 y.2,
      (theRoot (mem_filter.mp (mem_product.mp hy).1).2).1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨σ, s⟩ hx
    simp only [mem_filter, mem_sigma, mem_univ, true_and] at hx
    obtain ⟨⟨hk', hs⟩, rfl⟩ := hx
    have hs' : σ.parent s = none := (mem_filter.mp hs).2
    have hcl := fun v u => @mem_componentOf_iff_of_parent _ _ _ σ s v u
    simp only [mem_product, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [card_roots_restrict σ _ (fun v u hv h => (hcl v u h).mp hv),
        filter_roots_mem_componentOf hs', card_singleton]
    · rw [card_roots_restrict σ _ (fun v u hv h hu => hv ((hcl v u h).mpr hu)), ← hk',
        ← card_filter_add_card_filter_not (fun v => v ∈ componentOf σ s) (s := σ.roots),
        filter_roots_mem_componentOf hs', card_singleton]
      omega
  · rintro ⟨τ, ρ⟩ hy
    simp only [mem_product, mem_filter, mem_univ, true_and] at hy
    obtain ⟨hτ, hρ⟩ := hy
    set t := theRoot hτ
    have ht : τ.parent t = none := by
      simpa [roots] using (roots_eq_theRoot hτ).ge (mem_singleton_self t)
    simp only [mem_filter, mem_sigma, mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [card_roots_glue, hτ, hρ]
      omega
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [glue_parent, glueParent_left (fun v => v ∈ J) τ ρ t, ht]
      rfl
    · exact componentOf_glue J ρ hτ
  · rintro ⟨σ, s⟩ hx
    simp only [mem_filter, mem_sigma, mem_univ, true_and] at hx
    obtain ⟨⟨-, hs⟩, rfl⟩ := hx
    have hs' : σ.parent s = none := (mem_filter.mp hs).2
    have hcl := fun v u => @mem_componentOf_iff_of_parent _ _ _ σ s v u
    refine Sigma.ext (glue_restrict σ _ hcl) (heq_of_eq ?_)
    have hmem : (⟨s, by simp [componentOf, root_eq_self hs']⟩ :
        {v // v ∈ componentOf σ s}) ∈ (restrict σ (fun v => v ∈ componentOf σ s)).roots := by
      rw [roots_restrict σ _ (fun v u hv h => (hcl v u h).mp hv), mem_subtype]
      exact hs
    rw [roots_eq_theRoot, mem_singleton] at hmem
    exact congrArg Subtype.val hmem.symm
  · rintro ⟨τ, ρ⟩ -
    exact Prod.ext (restrict_glue_left _ τ ρ) (restrict_glue_right _ τ ρ)

/-- For `k ≥ 1`, `k` times the number of planted forests on `V` with `k` roots is the sum over
`J ⊆ V` of the number of rooted trees on `J` times the number of planted forests on the
complement of `J` with `k - 1` roots. -/
theorem mul_card_eq_sum (k : ℕ) (hk : 1 ≤ k) :
    k * #{σ : PlantedForest V | #σ.roots = k} =
      ∑ J : Finset V, #{τ : PlantedForest {v // v ∈ J} | #τ.roots = 1} *
        #{ρ : PlantedForest {v // v ∉ J} | #ρ.roots = k - 1} := by
  have h1 : #((univ.filter fun σ : PlantedForest V => #σ.roots = k).sigma fun σ => σ.roots) =
      k * #{σ : PlantedForest V | #σ.roots = k} := by
    rw [card_sigma, sum_congr rfl (fun σ hσ => (mem_filter.mp hσ).2), sum_const, smul_eq_mul,
      mul_comm]
  rw [← h1, card_eq_sum_card_fiberwise (f := fun x => componentOf x.1 x.2) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun J _ => ?_
  rw [card_fiber k hk J, card_product]

end Component

end PlantedForest

/-- Splitting off a component: `k p_k(n) = ∑_{j=0}^{n} C(n, j) r(j) p_{k-1}(n - j)` for `k ≥ 1`
(EC2 p. 23). -/
@[enumerative_combinatorics "lem_5_3_p23_component_recursion"]
theorem mul_numPlantedForests_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    k * numPlantedForests k n =
      ∑ j ∈ range (n + 1), n.choose j * numRootedTrees j * numPlantedForests (k - 1) (n - j) := by
  rw [numPlantedForests, PlantedForest.mul_card_eq_sum k hk]
  have hJ : ∀ J : Finset (Fin n),
      #{τ : PlantedForest {v // v ∈ J} | #τ.roots = 1} *
        #{ρ : PlantedForest {v // v ∉ J} | #ρ.roots = k - 1} =
      numRootedTrees #J * numPlantedForests (k - 1) (n - #J) := by
    intro J
    rw [card_filter_card_roots_eq, card_filter_card_roots_eq, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_fin, numRootedTrees]
  rw [sum_congr rfl fun J _ => hJ J, ← powerset_univ,
    sum_powerset_apply_card (fun m => numRootedTrees m * numPlantedForests (k - 1) (n - m)),
    card_univ, Fintype.card_fin]
  simp only [smul_eq_mul, mul_assoc]

/-- Equation (5.42): `r(n) = n p(n - 1)` for `n ≥ 1` (EC2 p. 25). -/
@[enumerative_combinatorics "lem_5_3_p25_rooted_eq_mul_planted"]
theorem numRootedTrees_eq_mul {n : ℕ} (hn : 1 ≤ n) :
    numRootedTrees n = n * numAllPlantedForests (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := PlantedForest.card_filter_card_roots_eq_one (V := Fin (m + 1))
  rw [Fintype.card_fin] at this
  rw [numRootedTrees, numPlantedForests, this]

end EnumerativeCombinatorics
