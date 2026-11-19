/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.PlantedForestGraph
public import EnumerativeCombinatorics.Tree.PlantedForestCount
public import EnumerativeCombinatorics.Tree.RootedTreeEGF

/-!
# Labeled trees and planted forests (Section 5.3, pp. 22-30)

The results of Section 5.3 of Stanley, *Enumerative Combinatorics* Vol. 2, on planted forests,
rooted trees and free trees on a labeled vertex set: the planted forests are the forests with a
chosen root in each component, the exponential generating function `R(x)` of rooted trees
satisfies `R = x e^R` (Proposition 5.3.1), and the counts are given by Proposition 5.3.2,
including Cayley's formula: the number `r(n)` of rooted trees on `[n]` equals `n t(n)`, where
`t(n)` is the number of free trees on `[n]`, hence `t(n) = n^{n-2}`, and the number `p(n)` of
planted forests on `[n]` equals `t(n + 1)` (EC2 p. 25).

## Main results

Proved in this file:

* `numRootedTrees_eq_mul_numFreeTrees`: `r(n) = n t(n)`.
* `numFreeTrees_eq`: Cayley's formula `t(n) = n^{n-2}` for `n ≥ 1`.
* `card_roots_eq_card_connectedComponent`: the roots of a planted forest count its components.
* `sum_typeCount_eq`: equation (5.49), the conditions satisfied by the type of a planted forest.
* `sum_powersetCard_sum_eq`: `∑_{#S' = j} ∑_{a ∈ S'} x_a = C(m - 1, j - 1) ∑_a x_a`.
* `numAllPlantedForests_eq_numFreeTrees_succ`: equation (5.42), `p(n) = t(n + 1)`.

Proved in the other files of `EnumerativeCombinatorics.Tree`:

* `bijOn_toGraph_roots` (`PlantedForestGraph`): planted forests on `V` are the forests on `V`
  with one root in each component.
* `mul_numPlantedForests_eq_sum` (`PlantedForestRecursion`): splitting off a component,
  `k p_k(n) = ∑_j C(n, j) r(j) p_{k-1}(n - j)`.
* `inv_factorial_smul_rootedTreeEGF_pow` (`RootedTreeEGF`): Proposition 5.3.1,
  `R(x)^k / k! = ∑ p_k(n) xⁿ / n!`.
* `rootedTreeEGF_eq_X_mul_exp` (`RootedTreeEGF`): Proposition 5.3.1, `R(x) = x e^{R(x)}`.
* `isCompInverse_rootedTreeEGF` (`RootedTreeEGF`): Proposition 5.3.1,
  `R(x) = (x e^{-x})^{⟨-1⟩}`.
* `degreeGF_eq_of_ne_univ` (`PlantedForestDegree`): the degree generating polynomial
  `F(V, S) = (∑_v x_v)^{#V - #S - 1} ∑_{s ∈ S} x_s`.
* `numPlantedForestsWithRoots_eq`, `numPlantedForests_eq`, `numPlantedForests_eq_choose_pred`,
  `numRootedTrees_eq`, `numAllPlantedForests_eq` (`PlantedForestCount`): Proposition 5.3.2,
  `p_S(n) = k n^{n-k-1}`, `p_k(n) = k C(n, k) n^{n-k-1} = C(n - 1, k - 1) n^{n-k}`,
  `r(n) = n^{n-1}` and `p(n) = (n + 1)^{n-1}`.
* `egf_subst_X_mul_rescale_exp_eq_X` (`RootedTreeEGF`): equation (5.44), `T(x e^{-x}) = x` for
  `T(x) = ∑_{n ≥ 1} n^{n-1} xⁿ / n!`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- A graph together with a single root is a rooted forest pair iff the graph is a tree. -/
theorem isRootedForestPair_singleton_iff {V : Type*} (G : SimpleGraph V) (s : V) :
    IsRootedForestPair G {s} ↔ G.IsTree := by
  have key : (∀ v, ∃! t, t ∈ ({s} : Finset V) ∧ G.Reachable v t) ↔ ∀ v, G.Reachable v s := by
    refine ⟨fun h v => ?_, fun h v => ⟨s, ⟨Finset.mem_singleton_self s, h v⟩, ?_⟩⟩
    · obtain ⟨t, ⟨ht, hr⟩, -⟩ := h v
      rwa [Finset.mem_singleton.mp ht] at hr
    · rintro t ⟨ht, -⟩
      exact Finset.mem_singleton.mp ht
  rw [IsRootedForestPair, key, SimpleGraph.isTree_iff, and_comm]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h v => h.preconnected v s⟩
  have : Nonempty V := ⟨s⟩
  exact SimpleGraph.Connected.mk fun u v => (h u).trans (h v).symm

/-- Equation (5.42): `r(n) = n t(n)` (EC2 p. 25). -/
@[enumerative_combinatorics "lem_5_3_p25_rooted_eq_mul_free"]
theorem numRootedTrees_eq_mul_numFreeTrees (n : ℕ) :
    numRootedTrees n = n * numFreeTrees n := by
  classical
  have hT : #(((univ.filter fun G : SimpleGraph (Fin n) => G.IsTree) ×ˢ
      (univ : Finset (Fin n))).image fun p => (p.1, ({p.2} : Finset (Fin n)))) =
      n * numFreeTrees n := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨G, s⟩ ⟨G', s'⟩ h
      simp only [Prod.mk.injEq, Finset.singleton_inj] at h
      rw [h.1, h.2]), Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm,
      numFreeTrees]
  rw [← hT, numRootedTrees, numPlantedForests]
  refine Finset.card_bij (fun σ _ => (σ.toGraph, σ.roots)) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hσ).2
    have h := isRootedForestPair_toGraph_roots σ
    rw [hs, isRootedForestPair_singleton_iff] at h
    exact Finset.mem_image.mpr ⟨(σ.toGraph, s), by simp [h], by simp [hs]⟩
  · intro σ _ τ _ h
    exact bijOn_toGraph_roots.injOn (Set.mem_univ σ) (Set.mem_univ τ) h
  · intro p hp
    obtain ⟨⟨G, s⟩, hGs, rfl⟩ := Finset.mem_image.mp hp
    have hG : G.IsTree := by simpa using hGs
    obtain ⟨σ, -, hσ⟩ := bijOn_toGraph_roots.surjOn
      (show (G, ({s} : Finset (Fin n))) ∈ {p : SimpleGraph (Fin n) × Finset (Fin n) |
        IsRootedForestPair p.1 p.2} from (isRootedForestPair_singleton_iff G s).mpr hG)
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ⟩
    simp only [Prod.mk.injEq] at hσ
    rw [hσ.2, Finset.card_singleton]

/-- Proposition 5.3.2 (Cayley's formula): `t(n) = n^{n-2}` for `n ≥ 1`, with an integer exponent
(EC2 p. 25). -/
@[enumerative_combinatorics "prop_5_3_2d"]
theorem numFreeTrees_eq {n : ℕ} (hn : 1 ≤ n) :
    (numFreeTrees n : ℚ) = (n : ℚ) ^ ((n : ℤ) - 2) := by
  have h := numRootedTrees_eq_mul_numFreeTrees n
  rw [numRootedTrees_eq hn] at h
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h' : ((n : ℚ) ^ (n - 1 : ℕ)) = n * numFreeTrees n := by exact_mod_cast h
  have h1 : ((n : ℚ) ^ (n - 1 : ℕ)) = (n : ℚ) ^ (((n : ℤ) - 2) + 1) := by
    rw [← zpow_natCast]
    congr 1
    omega
  rw [h1, zpow_add_one₀ hn0, mul_comm] at h'
  exact (mul_left_cancel₀ hn0 h').symm

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset PowerSeries

/-! ### Planted forests and graphs (pp. 23, 30) -/

section Graphs

variable {V : Type*} [Fintype V]

/-- The number of roots of a planted forest is the number of connected components of its
underlying graph (EC2 p. 23). -/
@[enumerative_combinatorics "lem_5_3_p23_roots_components"]
theorem card_roots_eq_card_connectedComponent (σ : PlantedForest V) :
    #σ.roots = Nat.card σ.toGraph.ConnectedComponent := by
  have hpair := isRootedForestPair_toGraph_roots σ
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun s : σ.roots => σ.toGraph.connectedComponentMk s) ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have hr : σ.toGraph.Reachable a b := SimpleGraph.ConnectedComponent.eq.1 h
    exact Subtype.ext ((hpair.2 a).unique (y₁ := b) (y₂ := a) ⟨hb, hr⟩
      ⟨ha, SimpleGraph.Reachable.refl a⟩).symm
  · intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      obtain ⟨s, ⟨hs, hr⟩, -⟩ := hpair.2 v
      exact ⟨⟨s, hs⟩, (SimpleGraph.ConnectedComponent.eq.2 hr).symm⟩

/-- Equation (5.49), necessity: `∑ᵢ rᵢ(σ) = n` and `∑ᵢ (i - 1) rᵢ(σ) = -k` for a planted forest
with `n` vertices and `k` components (EC2 p. 30); `rᵢ(σ) = 0` for `i > n`, so the sums are over
`i ≤ n`. -/
@[enumerative_combinatorics "lem_5_3_p30_type_condition"]
theorem sum_typeCount_eq [DecidableEq V] (σ : PlantedForest V) :
    ∑ i ∈ range (Fintype.card V + 1), σ.typeCount i = Fintype.card V ∧
      ∑ i ∈ range (Fintype.card V + 1), ((i : ℤ) - 1) * σ.typeCount i = -(#σ.roots : ℤ) := by
  have hmaps : ∀ v ∈ (univ : Finset V), σ.numChildren v ∈ range (Fintype.card V + 1) :=
    fun v _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ _))
  refine ⟨(card_eq_sum_card_fiberwise hmaps).symm.trans card_univ, ?_⟩
  have h := sum_fiberwise_of_maps_to hmaps fun v => ((σ.numChildren v : ℤ) - 1)
  have h2 : ∀ i ∈ range (Fintype.card V + 1),
      ∑ v ∈ univ with σ.numChildren v = i, ((σ.numChildren v : ℤ) - 1) =
        ((i : ℤ) - 1) * σ.typeCount i := by
    intro i _
    rw [sum_congr rfl (g := fun _ => (i : ℤ) - 1) (fun v hv => by rw [(mem_filter.1 hv).2]),
      sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [sum_congr rfl h2] at h
  rw [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have h4 : (∑ v, (σ.numChildren v : ℤ)) = (Fintype.card V : ℤ) - #σ.roots := by
    rw [← sum_numChildren_add_card_roots σ]
    push_cast
    ring
  rw [h4]
  ring

end Graphs

/-! ### Proposition 5.3.2 (pp. 25-29) -/

section Prop532

/-- Summing over the subsets of a given size: for `#U = m ≥ 1` and `j ≥ 1`,
`∑_{S' ⊆ U, #S' = j} ∑_{a ∈ S'} x_a = C(m - 1, j - 1) ∑_{a ∈ U} x_a` (EC2 p. 29). -/
@[enumerative_combinatorics "lem_5_3_p29_sum_subsets"]
theorem sum_powersetCard_sum_eq {R U : Type*} [CommRing R] [Fintype U]
    (x : U → R) (hm : 1 ≤ Fintype.card U) {j : ℕ} (hj : 1 ≤ j) :
    ∑ S' : Finset U with #S' = j, ∑ a ∈ S', x a =
      ((Fintype.card U - 1).choose (j - 1) : R) * ∑ a, x a :=
  -- the book's hypothesis `#U ≥ 1` is not needed
  have _ := hm
  sum_powersetCard_sum_eq' x hj

/-- Equation (5.42): `p(n) = t(n + 1)` (EC2 p. 25). -/
@[enumerative_combinatorics "lem_5_3_p25_planted_eq_free_succ"]
theorem numAllPlantedForests_eq_numFreeTrees_succ (n : ℕ) :
    numAllPlantedForests n = numFreeTrees (n + 1) := by
  have h1 := numAllPlantedForests_eq n
  have h2 := numFreeTrees_eq (n := n + 1) (by omega)
  have : ((n : ℚ) + 1) ^ ((n : ℤ) - 1) = ((n + 1 : ℕ) : ℚ) ^ (((n + 1 : ℕ) : ℤ) - 2) := by
    push_cast
    congr 1
    ring
  exact_mod_cast h1.trans (this.trans h2.symm)

end Prop532

/-! ### Witnesses: the hypotheses of the results of this section can hold -/

/-- The planted forest on `V` all of whose vertices are roots. -/
example (V : Type*) : PlantedForest V :=
  ⟨fun _ => none, fun _ => ⟨1, rfl⟩⟩

/-- `(⊥, V)`: the empty graph with every vertex a root is a rooted forest pair. -/
example (V : Type*) [Fintype V] [DecidableEq V] : IsRootedForestPair (⊥ : SimpleGraph V) univ :=
  ⟨SimpleGraph.isAcyclic_bot, fun v => ⟨v, ⟨mem_univ v, SimpleGraph.Reachable.refl v⟩,
    fun _ hs => (SimpleGraph.reachable_bot.mp hs.2).symm⟩⟩

/-- A root set `S ≠ V` with `#S ≥ 1` exists in `[2]`, so `degreeGF_eq_sum_of_ne_univ` and
`degreeGF_eq_of_ne_univ` are not vacuous in an interesting case. -/
example : ({0} : Finset (Fin 2)) ≠ univ ∧ 1 ≤ #({0} : Finset (Fin 2)) := by
  decide

end EnumerativeCombinatorics
