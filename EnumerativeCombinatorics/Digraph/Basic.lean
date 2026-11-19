/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Digraph.Walk
public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse

/-!
# Finite digraphs and graphs: oriented trees and the Matrix-Tree Theorem

## Oriented trees and the Matrix-Tree Theorem: definitions (Section 5.6)

The vocabulary of Section 5.6 of Stanley, *Enumerative Combinatorics* Vol. 2 (1999). For a finite
digraph `D` (Volume 1's `FinDigraph`, loops and multiple edges allowed): its out- and indegrees,
connectedness, tours and Eulerian tours, oriented spanning subtrees, the numbers `τ(D, v)` and
`ε(D, e)`, the Laplacian `L(D)` and the reduced Laplacian `L₀(D, v)`; finite undirected
multigraphs `G`, their Laplacian `L(G)` and the complexity `c(G)`; binary de Bruijn sequences, the
de Bruijn graph `D_n`, the map `β` from tours of `D_n` to binary words, and the counts `B₀(n)`,
`B(n)` are in `EnumerativeCombinatorics.Definitions`. This file adds the subdigraph `D|_F` on
an edge set `F`, the last exits and exit orders of a tour, the digraph `D°` without loops, and the
doubled digraph `Ĝ`.

A tour is a list of edges. An edge set is a `Finset` of edges, and the digraph `D|_F` on an edge
set `F` has the edge type `F`. A binary word of length `m` is a function `Fin m → Bool`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- The outdegree of `v` is the number of edges with initial vertex `v`. -/
lemma outdeg_eq_card_filter [Fintype E] [DecidableEq V] (v : V) :
    D.outdeg v = #(univ.filter fun e => D.init e = v) := by
  unfold outdeg
  convert rfl

/-- The indegree of `v` is the number of edges with final vertex `v`. -/
lemma indeg_eq_card_filter [Fintype E] [DecidableEq V] (v : V) :
    D.indeg v = #(univ.filter fun e => D.fin e = v) := by
  unfold indeg
  convert rfl

private theorem cons_mem {T : Finset E} {n : ℕ} {e : E} {p : Fin n → E} (he : e ∈ T)
    (hp : ∀ i, p i ∈ T) (i : Fin (n + 1)) : (Fin.cons e p : Fin (n + 1) → E) i ∈ T := by
  induction i using Fin.cases with
  | zero => simpa using he
  | succ j => simpa using hp j

section

variable {D}

/-- Every vertex other than the root has an edge of the oriented tree leaving it. -/
theorem IsOrientedTree.exists_mem_init_eq {T : Finset E} {v : V} (hT : D.IsOrientedTree T v)
    {u : V} (hu : u ≠ v) : ∃ e ∈ T, D.init e = u := by
  obtain ⟨⟨n, p⟩, ⟨⟨x, hx0, hxl, hx⟩, hpT⟩, -⟩ := hT u
  cases n with
  | zero => exact absurd (hx0.symm.trans hxl) hu
  | succ n => exact ⟨p 0, hpT 0, (hx 0).1.trans hx0⟩

/-- Two edges of an oriented tree leaving the same vertex are equal. -/
theorem IsOrientedTree.eq_of_init_eq {T : Finset E} {v : V} (hT : D.IsOrientedTree T v)
    {e f : E} (he : e ∈ T) (hf : f ∈ T) (h : D.init e = D.init f) : e = f := by
  obtain ⟨⟨n, p⟩, ⟨hp, hpT⟩, -⟩ := hT (D.fin e)
  obtain ⟨⟨m, q⟩, ⟨hq, hqT⟩, -⟩ := hT (D.fin f)
  have hqw := D.isWalk_fin_cons hq
  rw [← h] at hqw
  have h' := (hT (D.init e)).unique (y₁ := ⟨n + 1, Fin.cons e p⟩) (y₂ := ⟨m + 1, Fin.cons f q⟩)
    ⟨D.isWalk_fin_cons hp, cons_mem he hpT⟩ ⟨hqw, cons_mem hf hqT⟩
  obtain ⟨hnm, hpq⟩ := Sigma.mk.inj_iff.mp h'
  obtain rfl : n = m := by omega
  simpa using congrFun (eq_of_heq hpq) 0

/-- No edge of an oriented tree leaves its root. -/
theorem IsOrientedTree.init_ne_root {T : Finset E} {v : V} (hT : D.IsOrientedTree T v)
    {e : E} (he : e ∈ T) : D.init e ≠ v := by
  intro hev
  obtain ⟨⟨n, p⟩, ⟨hp, hpT⟩, -⟩ := hT (D.fin e)
  have hw := D.isWalk_fin_cons hp
  rw [hev] at hw
  have h := (hT v).unique (y₁ := ⟨n + 1, Fin.cons e p⟩) ⟨hw, cons_mem he hpT⟩
    (y₂ := ⟨0, Fin.elim0⟩) ⟨⟨fun _ => v, rfl, rfl, fun i => i.elim0⟩, fun i => i.elim0⟩
  simpa using congrArg Sigma.fst h

/-- An oriented tree contains no loop. -/
theorem IsOrientedTree.init_ne_fin {T : Finset E} {v : V} (hT : D.IsOrientedTree T v)
    {e : E} (he : e ∈ T) : D.init e ≠ D.fin e := by
  intro h
  obtain ⟨⟨n, p⟩, ⟨hp, hpT⟩, -⟩ := hT (D.fin e)
  have hw := D.isWalk_fin_cons hp
  rw [h] at hw
  have h' := (hT (D.fin e)).unique (y₁ := ⟨n + 1, Fin.cons e p⟩) (y₂ := ⟨n, p⟩)
    ⟨hw, cons_mem he hpT⟩ ⟨hp, hpT⟩
  simpa using congrArg Sigma.fst h'

end

/-- `D|_F`: the digraph with the same vertices and the edges in `F` (p. 55). -/
@[enumerative_combinatorics "def_5_6_p55_edge_subdigraph"]
def restrict (F : Finset E) : FinDigraph V F where
  init e := D.init e.1
  fin e := D.fin e.1

/-- The last-exit set `T(Δ, v)` of a tour `Δ` (proof of Theorem 5.6.2, p. 56): the edges `f` of
`Δ` with `init f ≠ v` after which `Δ` never again leaves `init f`. -/
@[enumerative_combinatorics "def_5_6_p56_last_exit"]
noncomputable def lastExits (l : List E) (v : V) : Finset E := by
  classical exact
    l.toFinset.filter fun f => D.init f ≠ v ∧ ∀ g ∈ l.drop (l.idxOf f + 1), D.init g ≠ D.init f

/-- The exit order `σ_u(Δ)` of a list of edges at `u`: the subsequence of the edges leaving `u`
(p. 57). -/
@[enumerative_combinatorics "def_5_6_p57_exit_order"]
noncomputable def exitOrder (l : List E) (u : V) : List E := by
  classical exact l.filter fun f => D.init f = u

/-- `Ω(D, e, T)` (p. 57): the families `(σ_u)_u` of lists of edges such that each `σ_u` lists,
without repetition, exactly the edges leaving `u`; `σ_{init e}` is nonempty and begins with `e`;
and for `u ≠ init e`, `σ_u` is nonempty and its last entry lies in `T`. -/
@[enumerative_combinatorics "def_5_6_p57_exit_orderings"]
def exitOrderings (e : E) (T : Finset E) : Set (V → List E) :=
  {σ | ∀ u, (σ u).Nodup ∧ (∀ f, f ∈ σ u ↔ D.init f = u) ∧
    (u = D.init e → (σ u).head? = some e) ∧
    (u ≠ D.init e → ∃ f ∈ T, (σ u).getLast? = some f)}

/-- `D°`: `D` with its loops removed, `D|_F` for `F` the nonloop edges (p. 57). -/
@[enumerative_combinatorics "def_5_6_p57_delete_loops"]
def deleteLoops [Fintype E] [DecidableEq V] :
    FinDigraph V (univ.filter fun e => D.init e ≠ D.fin e) :=
  D.restrict (univ.filter fun e => D.init e ≠ D.fin e)

end FinDigraph

namespace FinGraph

variable {V E : Type*} (G : FinGraph V E)

/-- `Ĝ` (p. 60): the digraph whose edges are the triples `(e, u, w)` with `φ(e) = {u, w}`, from
`u` to `w`; an edge `{u, w}`, `u ≠ w`, gives the two directed edges `u → w` and `w → u`, a loop
gives one directed loop. -/
@[enumerative_combinatorics "def_5_6_p60_double"]
def double : FinDigraph V {x : E × V × V // G.ends x.1 = s(x.2.1, x.2.2)} where
  init x := x.1.2.1
  fin x := x.1.2.2

end FinGraph

end EnumerativeCombinatorics
