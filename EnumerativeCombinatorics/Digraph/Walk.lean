/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Finite digraphs: the digraph of a relation, and walks

## The transfer-matrix method: definitions (Sections 4.7.1-4.7.3)

The digraph of a relation (Section 4.7.2 of Stanley, *Enumerative Combinatorics* Vol. 1). Finite
digraphs `D = (V, E, φ)` with loops and multiple edges, their walks, the weight `A_ij(n)` of the
walks of length `n` from `i` to `j`, the weighted adjacency matrix, the walk generating function
`F_ij(D, λ)`, the weight `C_D(n)` of the closed walks of length `n`; factors and cyclic factors
of words, the numbers of words avoiding a set of factors, and the numbers of permutations `w`
with every `w_i - i` (or `w_i - i mod n`) in a given set are in
`EnumerativeCombinatorics.Definitions`.

A word of length `n` over `S` is a function `Fin n → S`, read as the list `List.ofFn a`.
Permutations of `[n]` are permutations of `Fin n`; the differences `w_i - i` do not depend on the
choice between `0`- and `1`-based indexing.

## Walks of a finite digraph: the first-edge recursion

A walk of length `n + 1` from `u` to `v` is an edge `e` with `init e = u` followed by a walk of
length `n` from `fin e` to `v`; the empty walk goes from `u` to `v` exactly when `u = v`. Hence
`A_uv(n + 1) = ∑_{init e = u} w(e) A_{fin e, v}(n)` and `A_uv(0) = δ_uv`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

namespace FinDigraph

variable {V E R : Type*} (D : FinDigraph V E)

/-- The digraph of a relation `r` on `V`: one edge `u → v` for each pair with `r u v` (p. 575).
For a graph `G`, `ofRel G.Adj` is the digraph `D_G` with the two edges `u → v`, `v → u` for each
edge `{u, v}` of `G`. -/
@[enumerative_combinatorics "def_4_7_p575_graph_digraph"]
def ofRel (r : V → V → Prop) : FinDigraph V {p : V × V // r p.1 p.2} where
  init e := e.1.1
  fin e := e.1.2

end FinDigraph

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E R : Type*} (D : FinDigraph V E)

/-- A walk `e γ` from `u` to `v` is an edge `e` out of `u` followed by a walk `γ` from `fin e`
to `v`. -/
theorem isWalk_cons_iff {n : ℕ} (u v : V) (e : E) (γ : Fin n → E) :
    D.IsWalk u v (Fin.cons e γ : Fin (n + 1) → E) ↔ D.init e = u ∧ D.IsWalk (D.fin e) v γ := by
  constructor
  · rintro ⟨x, h0, hl, h⟩
    refine ⟨by simpa [h0] using (h 0).1, Fin.tail x, (h 0).2.symm, ?_, fun i => ?_⟩
    · simpa [Fin.tail, ← Fin.succ_last] using hl
    · simpa [Fin.tail, ← Fin.succ_castSucc] using h i.succ
  · rintro ⟨he, x, h0, hl, h⟩
    refine ⟨Fin.cons u x, rfl, by simpa [← Fin.succ_last] using hl, Fin.cases ?_ fun j => ?_⟩
    · simpa [h0] using he
    · simpa [← Fin.succ_castSucc] using h j

/-- The empty walk goes from `u` to `v` exactly when `u = v`. -/
theorem isWalk_zero_iff (u v : V) (γ : Fin 0 → E) : D.IsWalk u v γ ↔ u = v :=
  ⟨fun ⟨_, h0, hl, _⟩ => h0.symm.trans hl, fun h => ⟨fun _ => u, rfl, h, fun i => i.elim0⟩⟩

open Classical in
/-- The total weight of walks of length `n` from `u` to `v` is the sum, over all edge sequences
`γ` of length `n`, of `∏ i, w (γ i)` when `γ` is a walk from `u` to `v` and `0` otherwise. -/
theorem walkWeight_eq_sum_ite [Fintype E] [CommSemiring R] (w : E → R) (n : ℕ) (u v : V) :
    D.walkWeight w n u v = ∑ γ : Fin n → E, if D.IsWalk u v γ then ∏ i, w (γ i) else 0 := by
  unfold walkWeight walks
  rw [Finset.sum_filter]

open Classical in
/-- `A_uv(n + 1) = ∑_{init e = u} w(e) A_{fin e, v}(n)`. -/
theorem walkWeight_succ [Fintype E] [CommSemiring R] (w : E → R) (n : ℕ) (u v : V) :
    D.walkWeight w (n + 1) u v =
      ∑ e, if D.init e = u then w e * D.walkWeight w n (D.fin e) v else 0 := by
  rw [walkWeight_eq_sum_ite, ← (Fin.consEquiv (fun _ : Fin (n + 1) => E)).sum_comp]
  simp only [show ∀ p : E × (Fin n → E), Fin.consEquiv (fun _ : Fin (n + 1) => E) p =
    Fin.cons p.1 p.2 from fun _ => rfl, Fintype.sum_prod_type, walkWeight_eq_sum_ite]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [isWalk_cons_iff, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  split_ifs with he <;> simp [he, Finset.mul_sum]

/-- `A_uv(0) = δ_uv`. -/
theorem walkWeight_zero [Fintype E] [CommSemiring R] [DecidableEq V] (w : E → R) (u v : V) :
    D.walkWeight w 0 u v = if u = v then 1 else 0 := by
  classical
  rw [walkWeight_eq_sum_ite]
  simp [isWalk_zero_iff]

/-- A walk of length `n + 1` from `u` to `w` is its first edge `γ 0`, out of `u`, followed by the
walk `Fin.tail γ` from `fin (γ 0)` to `w`. -/
theorem isWalk_succ_iff {n : ℕ} {u w : V} (γ : Fin (n + 1) → E) :
    D.IsWalk u w γ ↔ D.init (γ 0) = u ∧ D.IsWalk (D.fin (γ 0)) w (Fin.tail γ) := by
  conv_lhs => rw [← Fin.cons_self_tail γ]
  exact D.isWalk_cons_iff u w (γ 0) (Fin.tail γ)

/-- Prepending an edge `e` to a walk from `fin e` gives a walk from `init e`. -/
theorem isWalk_fin_cons {n : ℕ} {w : V} {e : E} {p : Fin n → E}
    (hp : D.IsWalk (D.fin e) w p) : D.IsWalk (D.init e) w (Fin.cons e p : Fin (n + 1) → E) := by
  obtain ⟨x, hx0, hxl, hx⟩ := hp
  refine ⟨Fin.cons (D.init e) x, rfl, ?_, fun i => ?_⟩
  · rw [← Fin.succ_last, Fin.cons_succ, hxl]
  · induction i using Fin.cases with
    | zero => simp [hx0]
    | succ j => simp [hx j]

end FinDigraph

end EnumerativeCombinatorics
