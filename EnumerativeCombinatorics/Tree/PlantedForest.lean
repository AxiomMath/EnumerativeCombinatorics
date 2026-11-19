/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse
public import EnumerativeCombinatorics.Digraph.FreeMonoidGF

/-!
# Planted forests (Section 5.3)

The vocabulary of Section 5.3 of Stanley, *Enumerative Combinatorics* Vol. 2, and elementary
counting of planted forests.

A planted forest on a finite set `V` is given by its predecessor map `V → Option V`, `none`
standing for the book's `⊥`, every vertex reaching `⊥` by iteration. Planted forests with their
roots, successors, degrees and type, the numbers `p_k(n)`, `r(n)`, `p_S(n)`, `t(n)`, `p(n)` of
planted forests, rooted trees and free trees on `[n]` (`Fin n`), the series `R(x)`, the weight `φ`
of a word over `{x₀, x₁, …}` (a list of natural numbers, `i` for `xᵢ`), the Łukasiewicz words `𝓑`,
plane trees and plane forests (a nested inductive type and its lists) with their vertex counts,
types and words `w(σ)` are in `EnumerativeCombinatorics.Definitions`. This file adds the
underlying simple graph of a planted forest, rooted forest pairs, the degree generating polynomial
`F(V, S)` and the words of a given type, and proves the degree sum, the conditions satisfied by
the type of a planted forest, invariance of the counts under relabelling of the vertices, and the
decomposition of the number of planted forests on `n` vertices according to the number of roots.

## Main definitions

* `PlantedForest.congr`: The bijection between planted forests on `V` and on `W` induced by a
  bijection `V ≃ W`.

## Main results

* `sum_numChildren_add_card_roots`: The numbers of children of the vertices, together with the
  number of roots, sum to the number of vertices.
* `card_filter_card_roots_eq`: relabelling, `#{σ on V with k roots} = p_k(#V)`.
* `numPlantedForests_zero`: `p_0(n)` is `1` if `n = 0` and `0` otherwise.
* `numAllPlantedForests_eq_sum`: `p(n) = ∑_k p_k(n)`.
* `numPlantedForests_eq_choose_mul`: `p_k(n) = (n choose k) p_S(n)` for any `S` with `#S = k`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

open scoped Computability

/-! ### Planted forests -/

/-- The underlying graph `G(σ)` of a planted forest (p. 23): `u ≠ v` are adjacent iff one is the
predecessor of the other. -/
@[enumerative_combinatorics "def_5_3_p23_underlying_graph"]
def PlantedForest.toGraph {V : Type*} (σ : PlantedForest V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => σ.parent u = some v

/-- `(G, S)` is a rooted forest pair (p. 23): `G` is acyclic and every vertex is joined by a walk
of `G` to exactly one vertex of `S` (every component of `G` is a tree with a chosen root). -/
@[enumerative_combinatorics "def_5_3_p23_forest_graph_pair"]
def IsRootedForestPair {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  G.IsAcyclic ∧ ∀ v, ∃! s, s ∈ S ∧ G.Reachable v s

/-- `F(V, S) = ∑_σ ∏_{v ∈ V} x_v^{deg_σ v}` in `ℤ[x_v : v ∈ V]`, over the planted forests on `V`
with root set `S` (p. 29). -/
@[enumerative_combinatorics "def_5_3_p29_degree_gf"]
noncomputable def degreeGF (V : Type*) [Fintype V] [DecidableEq V] (S : Finset V) :
    MvPolynomial V ℤ :=
  ∑ σ : PlantedForest V with σ.roots = S, ∏ v, MvPolynomial.X v ^ σ.numChildren v

/-- `ι_W^V : ℤ[x_w : w ∈ W] → ℤ[x_v : v ∈ V]` for `W ⊆ V`, sending `x_w` to `x_w` (p. 29). -/
@[enumerative_combinatorics "def_5_3_p29_var_inclusion"]
noncomputable def varInclusion {V : Type*} (W : Set V) : MvPolynomial W ℤ →ₐ[ℤ] MvPolynomial V ℤ :=
  MvPolynomial.rename Subtype.val

/-! ### Words -/

/-- `𝓐*_r` (p. 35): the words over `𝓐 = {x₀, x₁, …}` with exactly `rᵢ` letters `xᵢ` for every
`i`. -/
@[enumerative_combinatorics "def_5_3_p35_words_of_type"]
def wordsOfType (r : ℕ →₀ ℕ) : Set (List ℕ) :=
  {w | ∀ i, w.count i = r i}

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

namespace PlantedForest

variable {V W : Type*}

/-- Iterating the extended predecessor map commutes with a map compatible with the predecessor
maps. -/
theorem iterate_bind_map {p : V → Option V} {g : W → Option W} {i : W → V}
    (h : ∀ w, p (i w) = (g w).map i) (j : ℕ) (o : Option W) :
    (fun o => o.bind p)^[j] (o.map i) = ((fun o => o.bind g)^[j] o).map i := by
  induction j generalizing o with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    cases o <;> simp [h]

/-- Iterating the extended predecessor map from `⊥` stays at `⊥`. -/
theorem iterate_none (p : V → Option V) (j : ℕ) : (fun o => o.bind p)^[j] none = none :=
  Function.iterate_fixed rfl j

/-- Iterating the extended predecessor map `j + 1` times from `v` is iterating it `j` times
from the predecessor of `v`. -/
theorem iterate_succ_some (p : V → Option V) (j : ℕ) (v : V) :
    (fun o => o.bind p)^[j + 1] (some v) = (fun o => o.bind p)^[j] (p v) := by
  rw [Function.iterate_succ_apply]
  rfl

/-- If iterating the predecessor map `i` times from `v` reaches a root `s`, then iterating it
more than `i` times reaches `⊥`. -/
theorem iterate_eq_none_of_lt {σ : PlantedForest V} {v s : V} {i m : ℕ}
    (hi : (fun o => o.bind σ.parent)^[i] (some v) = some s) (hs : σ.parent s = none)
    (hm : i < m) : (fun o => o.bind σ.parent)^[m] (some v) = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [show i + d + 1 = d + (i + 1) by omega, Function.iterate_add_apply,
    Function.iterate_succ_apply', hi]
  simpa [hs] using iterate_none σ.parent d

/-- Transport of a planted forest along a bijection `e : V ≃ W` of vertex sets: the predecessor
of `e v` is the image under `e` of the predecessor of `v`. -/
def congr (e : V ≃ W) : PlantedForest V ≃ PlantedForest W where
  toFun σ :=
    { parent := fun w => (σ.parent (e.symm w)).map e
      exists_iterate_eq_none := fun w => by
        obtain ⟨j, hj⟩ := σ.exists_iterate_eq_none (e.symm w)
        refine ⟨j, ?_⟩
        simpa [hj] using iterate_bind_map (p := fun w => (σ.parent (e.symm w)).map e)
          (g := σ.parent) (i := e) (fun v => by simp) j (some (e.symm w)) }
  invFun τ :=
    { parent := fun v => (τ.parent (e v)).map e.symm
      exists_iterate_eq_none := fun v => by
        obtain ⟨j, hj⟩ := τ.exists_iterate_eq_none (e v)
        refine ⟨j, ?_⟩
        simpa [hj] using iterate_bind_map (p := fun v => (τ.parent (e v)).map e.symm)
          (g := τ.parent) (i := e.symm) (fun w => by simp) j (some (e v)) }
  left_inv σ := by
    ext v : 2
    simp [Option.map_map]
  right_inv τ := by
    ext w : 2
    simp [Option.map_map]

/-- The predecessor of `w` in `congr e σ` is the image under `e` of the predecessor of `e⁻¹ w`
in `σ`. -/
@[simp]
lemma congr_parent (e : V ≃ W) (σ : PlantedForest V) (w : W) :
    (congr e σ).parent w = (σ.parent (e.symm w)).map e :=
  rfl

/-- Relabelling along `e` maps the roots onto their image under `e`. -/
lemma roots_congr [Fintype V] [Fintype W] (e : V ≃ W) (σ : PlantedForest V) :
    (congr e σ).roots = σ.roots.map e.toEmbedding := by
  classical
  ext w
  simp only [EnumerativeCombinatorics.PlantedForest.roots, mem_filter, mem_univ, true_and,
    congr_parent, Option.map_eq_none_iff, mem_map_equiv]

/-- Relabelling a planted forest preserves its number of roots. -/
lemma card_roots_congr [Fintype V] [Fintype W] (e : V ≃ W) (σ : PlantedForest V) :
    #(congr e σ).roots = #σ.roots := by
  rw [roots_congr, card_map]

/-- A planted forest on a nonempty vertex set has a root. -/
lemma roots_nonempty [Fintype V] [Nonempty V] (σ : PlantedForest V) : σ.roots.Nonempty := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have h : ∃ j, (fun o => o.bind σ.parent)^[j] (some v) = none := σ.exists_iterate_eq_none v
  have hpos : 0 < Nat.find h :=
    Nat.pos_of_ne_zero fun h0 => by simpa [h0] using Nat.find_spec h
  obtain ⟨u, hu⟩ : ∃ u, (fun o => o.bind σ.parent)^[Nat.find h - 1] (some v) = some u := by
    rw [← Option.ne_none_iff_exists']
    exact Nat.find_min h (by omega)
  refine ⟨u, ?_⟩
  have := Nat.find_spec h
  rw [show Nat.find h = (Nat.find h - 1) + 1 by omega, Function.iterate_succ_apply', hu] at this
  simpa [EnumerativeCombinatorics.PlantedForest.roots] using this

end PlantedForest

section Fintype

variable {V : Type*} [Fintype V]

/-- `∑_v deg_σ v + #roots(σ) = #V` (EC2 p. 29). -/
@[enumerative_combinatorics "lem_5_3_p29_sum_degrees"]
theorem sum_numChildren_add_card_roots [DecidableEq V] (σ : PlantedForest V) :
    ∑ v, σ.numChildren v + #σ.roots = Fintype.card V := by
  have h := card_eq_sum_card_fiberwise (f := σ.parent) (s := univ) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))
  rw [card_univ, Fintype.sum_option] at h
  rw [h, add_comm]
  rfl

/-- Relabelling: the number of planted forests on a finite set `V` with `k` components is
`p_k(#V)` (EC2 p. 23). -/
@[enumerative_combinatorics "lem_5_3_p23_card_invariant"]
theorem card_filter_card_roots_eq (k : ℕ) :
    #(univ.filter fun σ : PlantedForest V => #σ.roots = k) =
      numPlantedForests k (Fintype.card V) := by
  refine card_equiv (PlantedForest.congr (Fintype.equivFin V)) fun σ => ?_
  simp [PlantedForest.card_roots_congr]

end Fintype

/-- `p₀(0) = 1` and `p₀(n) = 0` for `n ≥ 1` (EC2 p. 23). -/
@[enumerative_combinatorics "lem_5_3_p23_count_no_components"]
theorem numPlantedForests_zero (n : ℕ) :
    numPlantedForests 0 n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    have : Unique (PlantedForest (Fin 0)) :=
      { default := ⟨fun v => v.elim0, fun v => v.elim0⟩
        uniq := fun σ => PlantedForest.ext (funext fun v => v.elim0) }
    rw [numPlantedForests, filter_true_of_mem (fun σ _ => by simp [eq_empty_of_isEmpty]), card_univ,
      Fintype.card_unique]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rw [numPlantedForests, card_eq_zero, filter_eq_empty_iff]
    exact fun σ _ h => (PlantedForest.roots_nonempty σ).ne_empty (card_eq_zero.1 h)

/-- `p(n) = ∑_{k=0}^{n} p_k(n)`: all planted forests, by number of components (EC2 p. 24). -/
@[enumerative_combinatorics "lem_5_3_p24_planted_sum"]
theorem numAllPlantedForests_eq_sum (n : ℕ) :
    numAllPlantedForests n = ∑ k ∈ range (n + 1), numPlantedForests k n := by
  rw [numAllPlantedForests, ← card_univ,
    card_eq_sum_card_fiberwise (f := fun σ : PlantedForest (Fin n) => #σ.roots)
      (t := range (n + 1)) fun σ _ => ?_]
  · rfl
  · simpa [Nat.lt_succ_iff] using (card_le_univ σ.roots).trans_eq (Fintype.card_fin n)

/-- `p_S(n)` depends only on `#S`. -/
theorem numPlantedForestsWithRoots_eq_of_card_eq {n : ℕ} {S S' : Finset (Fin n)}
    (h : #S = #S') : numPlantedForestsWithRoots n S = numPlantedForestsWithRoots n S' := by
  have e₁ : {x // x ∈ S} ≃ {x // x ∈ S'} := Fintype.equivOfCardEq (by simpa using h)
  have e₂ : {x // x ∉ S} ≃ {x // x ∉ S'} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simpa using congrArg (n - ·) h)
  let e : Equiv.Perm (Fin n) := Equiv.subtypeCongr e₁ e₂
  have hS : S.map e.toEmbedding = S' := by
    ext y
    simp only [mem_map_equiv]
    by_cases hy : y ∈ S'
    · simp [e, Equiv.subtypeCongr, Equiv.sumCompl, hy]
    · simpa [e, Equiv.subtypeCongr, Equiv.sumCompl, hy] using (e₂.symm ⟨y, hy⟩).2
  refine card_equiv (PlantedForest.congr e) fun σ => ?_
  simp only [mem_filter, mem_univ, true_and, PlantedForest.roots_congr, ← hS]
  exact (map_injective e.toEmbedding).eq_iff.symm

/-- `p_k(n) = C(n, k) p_S(n)` for `S ⊆ [n]` with `#S = k` (EC2 p. 25). -/
@[enumerative_combinatorics "lem_5_3_p23_pk_eq_choose_mul_pS"]
theorem numPlantedForests_eq_choose_mul {n k : ℕ}
    {S : Finset (Fin n)} (hS : #S = k) :
    numPlantedForests k n = n.choose k * numPlantedForestsWithRoots n S := by
  have hmaps : Set.MapsTo (fun σ : PlantedForest (Fin n) => σ.roots)
      ↑(univ.filter fun σ : PlantedForest (Fin n) => #σ.roots = k)
      ↑(powersetCard k (univ : Finset (Fin n))) := fun σ hσ => by
    simpa using hσ
  rw [numPlantedForests, card_eq_sum_card_fiberwise hmaps]
  have h : ∀ S' ∈ powersetCard k (univ : Finset (Fin n)),
      #({σ ∈ univ.filter fun σ : PlantedForest (Fin n) => #σ.roots = k | σ.roots = S'}) =
        numPlantedForestsWithRoots n S := by
    intro S' hS'
    have hk : #S' = k := (mem_powersetCard.1 hS').2
    rw [numPlantedForestsWithRoots_eq_of_card_eq (hS.trans hk.symm), numPlantedForestsWithRoots,
      filter_filter]
    exact congrArg card (filter_congr fun σ _ => ⟨And.right, fun h => ⟨by rw [h, hk], h⟩⟩)
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

end EnumerativeCombinatorics
