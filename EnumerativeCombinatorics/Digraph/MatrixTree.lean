/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic
public import EnumerativeCombinatorics.Digraph.OrientedTree

/-!
# The directed Matrix-Tree Theorem

## The reduced Laplacian of an oriented tree (Section 5.6)

A step of the proof of Theorem 5.6.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (1999): if
the whole edge set of a finite digraph `D` is an oriented spanning subtree with root `v`, then
`det L₀(D, v) = 1`. Every vertex `u ≠ v` has exactly one exit, and every edge goes from a vertex
to one strictly closer to `v` (so there are no loops). Ordering the vertices by their distance to
`v` makes `L₀(D, v)` triangular with ones on the diagonal.

## The Laplacian side of the Matrix-Tree Theorem (Section 5.6, p. 58)

The steps of the proof of Theorem 5.6.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (1999)
that concern the Laplacian `L(D)` and the reduced Laplacian `L₀(D, v)` of a finite digraph `D`:
the rows of `L(D)` as sums over the edges leaving a vertex, the same for an edge-subdigraph
`D|_F`, the invariance of `L₀(D, v)` under removing the edges leaving `v`, the splitting
`det L₀(D) = det L₀(D₁) + det L₀(D₂)` at an edge `e` with `init e ≠ v`, and the case of a vertex
`u ≠ v` of outdegree `0`.

## Counting oriented trees in the proof of the Matrix-Tree Theorem (Section 5.6)

The identities for the number `τ(D, v)` of oriented spanning subtrees used in the proof of
Theorem 5.6.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (1999), p. 58: the oriented trees of
an edge-subdigraph `D|_F` are the oriented trees of `D` contained in `F`; loops and edges leaving
the root lie in no oriented tree; `τ(D, v)` splits at an edge `e` with `init e ≠ v`; and when every
vertex other than the root has exactly one exit, the only possible oriented tree is the whole
edge set.

The basic facts, derived from the definition: in an oriented tree `T` with root `v`, no edge of
`T` leaves `v`, every vertex `u ≠ v` has an edge of `T` leaving it, two edges of `T` leaving the
same vertex are equal, and `T` contains no loop.

## The vanishing reduced Laplacians of the Matrix-Tree Theorem (Section 5.6)

Two steps of the proof of Theorem 5.6.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (1999),
p. 58: if `D` is not connected then `det L₀(D, v) = 0 = τ(D, v)`, and if no edge leaves `v`, every
other vertex has exactly one exit and `D` has a closed walk, then `det L₀(D, v) = 0`.

Both rest on one fact: if a nonempty set `S` of vertices, not containing `v`, is closed under
following edges, then the rows of `L₀(D, v)` indexed by `S` vanish outside the columns of `S` and
sum to zero on them, so `det L₀(D, v) = 0`.

## The directed Matrix-Tree Theorem (Section 5.6)

Theorem 5.6.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (1999): for a finite digraph `D`
and a vertex `v`, the determinant of the reduced Laplacian `L₀(D, v)`, over any commutative ring,
is the number `τ(D, v)` of oriented spanning subtrees of `D` with root `v`. The file states the
theorem as printed (for loopless `D`) and for every finite digraph, and runs the book's induction
on the number of edges. Its steps are proved in the files it imports: the rows of the Laplacian,
the splitting of `det L₀(D, v)` at an edge and the case of a vertex of outdegree `0`
(`MatrixTreeLap`); the oriented trees of an edge-subdigraph, the removal of loops and of the
edges leaving the root, and the splitting of `τ(D, v)` (`MatrixTreeTau`); the disconnected case
and the case of a cycle of exits (`MatrixTreeZero`); and the case of an oriented tree
(`MatrixTreeDetTree`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

section Tree

variable [Fintype E] {D} {v : V}

/-- The depth of `u`: the length of the unique walk from `u` to the root. -/
private noncomputable def depth (h : D.IsOrientedTree univ v) (u : V) : ℕ :=
  (h u).exists.choose.1

private lemma numEdges_eq_zero (h : D.IsOrientedTree univ v) {u w : V}
    (huw : depth h u ≠ depth h w + 1) : D.numEdges u w = 0 := by
  have hdepth : ∀ e, depth h (D.init e) = depth h (D.fin e) + 1 := fun e =>
    congrArg Sigma.fst ((h (D.init e)).unique (h (D.init e)).exists.choose_spec
      (y₂ := ⟨_, Fin.cons e (h (D.fin e)).exists.choose.2⟩)
      ⟨D.isWalk_fin_cons (h (D.fin e)).exists.choose_spec.1, fun _ => mem_univ _⟩)
  unfold numEdges
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_univ, true_implies]
  rintro e ⟨rfl, rfl⟩
  exact huw (hdepth e)

end Tree

/-- The reduced Laplacian of an oriented tree (proof of Theorem 5.6.4, p. 58): if the whole edge
set of `D` is an oriented spanning subtree with root `v`, then `det L₀(D, v) = 1`. -/
@[enumerative_combinatorics "lem_5_6_p58_det_tree"]
theorem det_reducedLap_of_isOrientedTree_univ (R : Type*) [CommRing R] [Fintype V]
    [Fintype E] [DecidableEq V] {v : V} (h : D.IsOrientedTree univ v) :
    (D.reducedLap R v).det = 1 := by
  set M := D.reducedLap R v
  have hoff : ∀ i j : {u // u ≠ v}, i ≠ j → depth h i.1 ≠ depth h j.1 + 1 → M i j = 0 := by
    intro i j hij hd
    have hij' : i.1 ≠ j.1 := fun h' => hij (Subtype.ext h')
    simp [M, reducedLap, lapMatrix, hij', numEdges_eq_zero h hd]
  have hdiag : ∀ i : {u // u ≠ v}, M i i = 1 := by
    intro i
    have hout : D.outdeg i.1 = 1 := by
      obtain ⟨e, -, he⟩ := h.exists_mem_init_eq i.2
      unfold outdeg
      rw [Finset.card_eq_one]
      refine ⟨e, ?_⟩
      ext e'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun he' => h.eq_of_init_eq (mem_univ _) (mem_univ _) (he'.trans he.symm),
        fun he' => he' ▸ he⟩
    simp [M, reducedLap, lapMatrix, hout, numEdges_eq_zero h (u := i.1) (w := i.1)]
  let b : {u // u ≠ v} → ℕᵒᵈ := fun u => OrderDual.toDual (depth h u.1)
  have hM : M.BlockTriangular b := by
    intro i j hji
    have hlt : depth h i.1 < depth h j.1 := hji
    exact hoff i j (by rintro rfl; omega) (by omega)
  rw [hM.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : M.toSquareBlock b a = 1 := by
    ext i j
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
    split_ifs with hij
    · rw [hij, hdiag]
    · have hd : depth h i.1.1 = depth h j.1.1 := OrderDual.toDual.injective (i.2.trans j.2.symm)
      exact hoff _ _ (fun h' => hij (Subtype.ext h')) (by omega)
  rw [this, Matrix.det_one]

end FinDigraph

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- The rows of the Laplacian (p. 58): `L(D)_xy = ∑_{init f = x} ([y = x] - [y = fin f])`. -/
@[enumerative_combinatorics "lem_5_6_p58_lap_row"]
theorem lapMatrix_apply_eq_sum (R : Type*) [CommRing R] [Fintype E] [DecidableEq V]
    (x y : V) :
    D.lapMatrix R x y =
      ∑ f ∈ univ.filter (fun f => D.init f = x),
        ((if y = x then 1 else 0) - (if y = D.fin f then 1 else 0)) := by
  classical
  have hout : (D.outdeg x : R) = #(univ.filter fun f => D.init f = x) := by
    unfold outdeg
    congr 2
    exact Finset.filter_congr_decidable _ _ _
  have hnum : ∀ z, (D.numEdges x z : R) =
      ∑ f ∈ univ.filter (fun f => D.init f = x), (if z = D.fin f then 1 else 0 : R) := by
    intro z
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one,
      Finset.filter_filter]
    unfold numEdges
    congr 2
    ext f
    simp [eq_comm]
  rw [Finset.sum_sub_distrib, ← hnum]
  unfold lapMatrix
  by_cases hxy : x = y
  · subst hxy
    simp [hout]
  · simp [hxy, Ne.symm hxy]

/-- The rows of the Laplacian of an edge-subdigraph `D|_F`, as a sum over the edges of `F`. -/
theorem restrict_lapMatrix_apply_eq_sum (R : Type*) [CommRing R] [DecidableEq V]
    (F : Finset E) (x y : V) :
    (D.restrict F).lapMatrix R x y =
      ∑ f ∈ F.filter (fun f => D.init f = x),
        ((if y = x then 1 else 0) - (if y = D.fin f then 1 else 0)) := by
  classical
  rw [lapMatrix_apply_eq_sum, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort F (fun f => if D.init f = x then
    ((if y = x then 1 else 0) - (if y = D.fin f then 1 else 0) : R) else 0)

/-- Edges leaving the root make no contribution to `L₀` (proof of Theorem 5.6.4, p. 58):
`L₀(D|_{init f ≠ v}, v) = L₀(D, v)`. -/
@[enumerative_combinatorics "lem_5_6_p58_reduced_lap_drop_root_edges"]
theorem reducedLap_restrict_init_ne (R : Type*) [CommRing R] [Fintype E] [DecidableEq V]
    (v : V) :
    (D.restrict (univ.filter (fun f => D.init f ≠ v))).reducedLap R v = D.reducedLap R v := by
  ext x y
  simp only [reducedLap, Matrix.submatrix_apply]
  rw [restrict_lapMatrix_apply_eq_sum, lapMatrix_apply_eq_sum, Finset.filter_filter]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun h => h ▸ x.2

/-- Two matrices that differ from `A` only in row `i`, with row `i` of `A` their sum: the
determinant of `A` is the sum of their determinants. -/
private theorem det_eq_add_of_row {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A B C : Matrix n n R) (i : n) (hi : A i = B i + C i) (hB : ∀ j, j ≠ i → B j = A j)
    (hC : ∀ j, j ≠ i → C j = A j) : A.det = B.det + C.det := by
  have hB' : B = A.updateRow i (B i) := by
    ext j k
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj, hB j hj]
  have hC' : C = A.updateRow i (C i) := by
    ext j k
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj, hC j hj]
  rw [hB', hC', ← Matrix.det_updateRow_add, ← hi, Matrix.updateRow_eq_self]

/-- Splitting the reduced Laplacian at an edge `e` with `init e ≠ v` (proof of Theorem 5.6.4,
p. 58): `det L₀(D) = det L₀(D₁) + det L₀(D₂)`, with `D₁`, `D₂` as in
`FinDigraph.numOrientedTrees_split`. -/
@[enumerative_combinatorics "lem_5_6_p58_det_split"]
theorem det_reducedLap_split (R : Type*) [CommRing R] [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (v : V) (e : E) (he : D.init e ≠ v) :
    (D.reducedLap R v).det =
      ((D.restrict (univ.erase e)).reducedLap R v).det +
        ((D.restrict (univ.filter (fun f => D.init f ≠ D.init e) ∪ {e})).reducedLap R v).det := by
  refine det_eq_add_of_row _ _ _ ⟨D.init e, he⟩ ?_ ?_ ?_
  · ext y
    simp only [reducedLap, Matrix.submatrix_apply, Pi.add_apply]
    rw [restrict_lapMatrix_apply_eq_sum, restrict_lapMatrix_apply_eq_sum,
      lapMatrix_apply_eq_sum]
    have h2 : (univ.filter (fun f => D.init f ≠ D.init e) ∪ {e}).filter
        (fun f => D.init f = D.init e) = {e} := by
      ext f
      simp only [mem_filter, mem_union, mem_univ, true_and, mem_singleton]
      grind
    rw [h2, Finset.filter_erase, Finset.sum_singleton, Finset.sum_erase_add]
    simp
  · rintro ⟨x, hx⟩ hxe
    ext y
    simp only [reducedLap, Matrix.submatrix_apply]
    rw [restrict_lapMatrix_apply_eq_sum, lapMatrix_apply_eq_sum]
    congr 1
    ext f
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
    rintro rfl rfl
    exact hxe rfl
  · rintro ⟨x, hx⟩ hxe
    ext y
    simp only [reducedLap, Matrix.submatrix_apply]
    rw [restrict_lapMatrix_apply_eq_sum, lapMatrix_apply_eq_sum]
    congr 1
    ext f
    simp only [mem_filter, mem_union, mem_univ, true_and, mem_singleton, and_iff_right_iff_imp]
    rintro rfl
    exact Or.inl fun h => hxe (Subtype.ext h)

/-- Theorem 5.6.4 when a vertex `u ≠ v` has outdegree `0` (proof of Theorem 5.6.4, p. 58):
`det L₀(D, v) = τ(D, v)`. -/
@[enumerative_combinatorics "lem_5_6_p58_outdeg_zero"]
theorem det_reducedLap_of_outdeg_eq_zero (R : Type*) [CommRing R] [Fintype V] [Fintype E]
    [DecidableEq V] {u v : V} (huv : u ≠ v) (hu : D.outdeg u = 0) :
    (D.reducedLap R v).det = D.numOrientedTrees v := by
  have hinit : ∀ f, D.init f ≠ u := by
    intro f hf
    rw [outdeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hu
    exact hu (mem_univ f) hf
  have hτ : D.numOrientedTrees v = 0 := by
    classical
    unfold numOrientedTrees
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _ hT
    obtain ⟨⟨n, γ⟩, ⟨⟨x, hx0, hxn, hγ⟩, _⟩, _⟩ := hT u
    cases n with
    | zero => exact huv (hx0.symm.trans hxn)
    | succ n => exact hinit (γ 0) ((hγ 0).1.trans hx0)
  rw [hτ, Nat.cast_zero]
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨u, huv⟩ fun y => ?_
  simp only [reducedLap, Matrix.submatrix_apply]
  rw [lapMatrix_apply_eq_sum]
  exact Finset.sum_eq_zero fun f hf => absurd (mem_filter.1 hf).2 (hinit f)

end FinDigraph

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- The oriented trees of `D|_F` are the oriented trees of `D`, viewed as edge sets of `D`. -/
theorem isOrientedTree_restrict_iff_map {F : Finset E} (T' : Finset F) (v : V) :
    (D.restrict F).IsOrientedTree T' v ↔
      D.IsOrientedTree (T'.map (Function.Embedding.subtype (· ∈ F))) v := by
  have key : ∀ {n : ℕ} (γ : Fin n → F), (∀ i, γ i ∈ T') ↔
      ∀ i, (γ i).1 ∈ T'.map (Function.Embedding.subtype (· ∈ F)) := fun γ =>
    forall_congr' fun i => (Finset.mem_map' (Function.Embedding.subtype (· ∈ F))).symm
  have memF : ∀ {x : E}, x ∈ T'.map (Function.Embedding.subtype (· ∈ F)) → x ∈ F := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx
    exact a.2
  constructor
  · intro hT u
    obtain ⟨⟨n, γ⟩, ⟨hγ, hγT⟩, huniq⟩ := hT u
    refine ⟨⟨n, fun i => (γ i).1⟩, ⟨hγ, (key γ).1 hγT⟩, ?_⟩
    rintro ⟨m, δ⟩ ⟨hδ, hδT⟩
    have h := huniq ⟨m, fun i => ⟨δ i, memF (hδT i)⟩⟩ ⟨hδ, (key _).2 hδT⟩
    exact congrArg (fun p : (Σ k, Fin k → F) => (⟨p.1, fun i => (p.2 i).1⟩ : Σ k, Fin k → E)) h
  · intro hT u
    obtain ⟨⟨n, γ⟩, ⟨hγ, hγT⟩, huniq⟩ := hT u
    refine ⟨⟨n, fun i => ⟨γ i, memF (hγT i)⟩⟩, ⟨hγ, (key _).2 hγT⟩, ?_⟩
    rintro ⟨m, δ⟩ ⟨hδ, hδT⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp (huniq ⟨m, fun i => (δ i).1⟩ ⟨hδ, (key δ).1 hδT⟩)
    exact Sigma.ext rfl (heq_of_eq (funext fun i => Subtype.ext (congrFun (eq_of_heq h) i)))

/-- `τ(D, v)` as the number of elements of the set of oriented trees with root `v`. -/
theorem numOrientedTrees_eq_ncard_setOf [Fintype E] (v : V) :
    D.numOrientedTrees v = Set.ncard {T : Finset E | D.IsOrientedTree T v} := by
  classical
  rw [numOrientedTrees, ← Set.ncard_coe_finset]
  congr 1
  ext T
  simp

/-- The oriented trees of an edge-subdigraph (p. 58): `τ(D|_F, v)` is the number of oriented
spanning subtrees `T ⊆ F` of `D` with root `v`. -/
@[enumerative_combinatorics "lem_5_6_p58_tau_restrict"]
theorem numOrientedTrees_restrict (F : Finset E) (v : V) :
    (D.restrict F).numOrientedTrees v =
      Set.ncard {T : Finset E | T ⊆ F ∧ D.IsOrientedTree T v} := by
  classical
  rw [numOrientedTrees_eq_ncard_setOf]
  have h : {T : Finset E | T ⊆ F ∧ D.IsOrientedTree T v} =
      Finset.map (Function.Embedding.subtype (· ∈ F)) ''
        {T' | (D.restrict F).IsOrientedTree T' v} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hTF, hT⟩
      have hmap := Finset.subtype_map_of_mem (p := (· ∈ F)) fun x hx => hTF hx
      refine ⟨T.subtype (· ∈ F), ?_, hmap⟩
      rwa [isOrientedTree_restrict_iff_map, hmap]
    · rintro ⟨T', hT', rfl⟩
      refine ⟨fun x hx => ?_, (D.isOrientedTree_restrict_iff_map T' v).1 hT'⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx
      exact a.2
  rw [h, Set.ncard_image_of_injective _ (Finset.map_injective _)]

/-- Loops do not change the number of oriented trees (p. 58): `τ(D°, v) = τ(D, v)`. -/
@[enumerative_combinatorics "lem_5_6_p58_tau_delete_loops"]
theorem numOrientedTrees_deleteLoops [Fintype E] [DecidableEq V] (v : V) :
    D.deleteLoops.numOrientedTrees v = D.numOrientedTrees v := by
  rw [deleteLoops, numOrientedTrees_restrict, numOrientedTrees_eq_ncard_setOf]
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hT e he
  simpa using hT.init_ne_fin he

/-- Edges leaving the root belong to no oriented tree with that root (proof of Theorem 5.6.4,
p. 58): `τ(D|_{init f ≠ v}, v) = τ(D, v)`. -/
@[enumerative_combinatorics "lem_5_6_p58_tau_drop_root_edges"]
theorem numOrientedTrees_restrict_init_ne [Fintype E] [DecidableEq V] (v : V) :
    (D.restrict (univ.filter (fun f => D.init f ≠ v))).numOrientedTrees v =
      D.numOrientedTrees v := by
  rw [numOrientedTrees_restrict, numOrientedTrees_eq_ncard_setOf]
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hT e he
  simpa using hT.init_ne_root he

/-- Splitting the oriented trees at an edge `e` with `init e ≠ v` (proof of Theorem 5.6.4,
p. 58): `τ(D, v) = τ(D₁, v) + τ(D₂, v)`, where `D₁` is `D` without `e` and `D₂` is `D` without
the edges `e' ≠ e` with `init e' = init e`. -/
@[enumerative_combinatorics "lem_5_6_p58_tau_split"]
theorem numOrientedTrees_split [Fintype E] [DecidableEq V] [DecidableEq E] (v : V) (e : E)
    (he : D.init e ≠ v) :
    D.numOrientedTrees v =
      (D.restrict (univ.erase e)).numOrientedTrees v +
        (D.restrict (univ.filter (fun f => D.init f ≠ D.init e) ∪ {e})).numOrientedTrees v := by
  rw [numOrientedTrees_restrict, numOrientedTrees_restrict,
    numOrientedTrees_eq_ncard_setOf]
  have h1 : {T : Finset E | T ⊆ univ.erase e ∧ D.IsOrientedTree T v} =
      {T | D.IsOrientedTree T v} \ {T | e ∈ T} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨hs, hT⟩
      exact ⟨hT, fun h => by simpa using hs h⟩
    · rintro ⟨hT, hn⟩
      exact ⟨fun x hx => mem_erase.2 ⟨fun h => hn (h ▸ hx), mem_univ _⟩, hT⟩
  have h2 : {T : Finset E | T ⊆ univ.filter (fun f => D.init f ≠ D.init e) ∪ {e} ∧
      D.IsOrientedTree T v} = {T | D.IsOrientedTree T v} ∩ {T | e ∈ T} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hs, hT⟩
      obtain ⟨f, hf, hfe⟩ := hT.exists_mem_init_eq he
      obtain rfl : f = e := by simpa [hfe] using hs hf
      exact ⟨hT, hf⟩
    · rintro ⟨hT, heT⟩
      refine ⟨fun f hf => ?_, hT⟩
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton]
      exact (em _).symm.imp id (hT.eq_of_init_eq hf heT)
  rw [h1, h2, add_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard]

open Classical in
/-- The oriented trees when no edge leaves the root `v` and every other vertex has outdegree `1`
(proof of Theorem 5.6.4, p. 58): `τ(D, v)` is `1` if the whole edge set is an oriented spanning
subtree with root `v`, and `0` otherwise. -/
@[enumerative_combinatorics "lem_5_6_p58_tau_functional"]
theorem numOrientedTrees_of_outdeg_eq_one [Fintype E] (v : V) (hv : ∀ f, D.init f ≠ v)
    (hout : ∀ u, u ≠ v → D.outdeg u = 1) :
    D.numOrientedTrees v = if D.IsOrientedTree univ v then 1 else 0 := by
  rw [numOrientedTrees_eq_ncard_setOf]
  have huniv : ∀ T, D.IsOrientedTree T v → T = univ := by
    intro T hT
    refine eq_univ_of_forall fun f => ?_
    obtain ⟨g, hg, hgf⟩ := hT.exists_mem_init_eq (hv f)
    have h1 := hout _ (hv f)
    rw [outdeg] at h1
    have hfg : f = g := Finset.card_le_one.mp h1.le f (by simp) g (by simp [hgf])
    exact hfg ▸ hg
  split_ifs with h
  · rw [Set.ncard_eq_one]
    exact ⟨univ, Set.ext fun T => ⟨huniv T, fun hT => (Set.mem_singleton_iff.mp hT) ▸ h⟩⟩
  · rw [Set.ncard_eq_zero]
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hT => h (huniv T hT ▸ hT)

end FinDigraph

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Matrix

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- A square matrix over a commutative ring killing a vector with a coordinate `1` has
determinant `0`. -/
theorem _root_.Matrix.det_eq_zero_of_mulVec_eq_zero_of_apply_eq_one {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (M : Matrix n n R) (w : n → R) (hw : M *ᵥ w = 0) (i : n)
    (hi : w i = 1) : M.det = 0 := by
  have h := congrArg (fun z => (M.adjugate *ᵥ z) i) hw
  simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, hi] using h

section closed

variable [Fintype E] [DecidableEq V]

/-- The number of edges from `x` to `y`, with the decidability instances in context. -/
theorem numEdges_eq_card_filter (x y : V) :
    D.numEdges x y = #(univ.filter fun e => D.init e = x ∧ D.fin e = y) := by
  unfold numEdges
  congr

/-- `∑_{y ∈ S} m_xy` is the number of edges from `x` into `S`. -/
private theorem sum_numEdges (x : V) (S : Finset V) :
    ∑ y ∈ S, D.numEdges x y = #(univ.filter fun f => D.init f = x ∧ D.fin f ∈ S) := by
  rw [card_eq_sum_card_fiberwise (f := D.fin) (t := S) (fun f hf => (mem_filter.mp hf).2.2)]
  refine sum_congr rfl fun y hy => ?_
  rw [numEdges_eq_card_filter, filter_filter]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨⟨h.1, h.2 ▸ hy⟩, h.2⟩
  · intro h
    exact ⟨h.1.1, h.2⟩

/-- The entries of the Laplacian: `L(D)_xy = [x = y] outdeg x - m_xy`. -/
theorem lapMatrix_apply (R : Type*) [AddGroupWithOne R] (x y : V) :
    D.lapMatrix R x y = (if x = y then (D.outdeg x : R) else 0) - D.numEdges x y := by
  unfold lapMatrix
  split_ifs with h
  · subst h; rfl
  · simp

/-- If a nonempty set `S` of vertices with `v ∉ S` is closed under following edges, then
`det L₀(D, v) = 0`. -/
theorem det_reducedLap_eq_zero_of_closed [Fintype V] (R : Type*) [CommRing R] (v : V) (S : Finset V)
    (hv : v ∉ S) (hne : S.Nonempty) (hcl : ∀ f, D.init f ∈ S → D.fin f ∈ S) :
    (D.reducedLap R v).det = 0 := by
  classical
  rw [Matrix.twoBlockTriangular_det (D.reducedLap R v) (fun i : {u // u ≠ v} => i.1 ∉ S)]
  · refine mul_eq_zero_of_right _ ?_
    obtain ⟨s, hs⟩ := hne
    have hsv : s ≠ v := fun h => hv (h ▸ hs)
    refine Matrix.det_eq_zero_of_mulVec_eq_zero_of_apply_eq_one _ (fun _ => 1) ?_
      ⟨⟨s, hsv⟩, not_not.mpr hs⟩ rfl
    ext i
    let e : {a : {u // u ≠ v} // ¬ a.1 ∉ S} ≃ S :=
      { toFun := fun a => ⟨a.1.1, not_not.mp a.2⟩
        invFun := fun y => ⟨⟨y.1, fun h => hv (h ▸ y.2)⟩, not_not.mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
    change ∑ x, D.lapMatrix R i.1.1 (e x).1 = 0
    rw [Fintype.sum_equiv e _ (fun y => D.lapMatrix R i.1.1 y.1) (fun _ => rfl),
      sum_coe_sort S (fun y => D.lapMatrix R i.1.1 y)]
    -- if every edge leaving `x` ends in `S`, the entries `L_xy`, `y ∈ S`, sum to `0`
    have hsum : ∀ x ∈ S, (∀ f, D.init f = x → D.fin f ∈ S) →
        ∑ y ∈ S, D.lapMatrix R x y = 0 := by
      intro x hx hcl
      simp only [lapMatrix_apply, sum_sub_distrib, sum_ite_eq, if_pos hx]
      rw [← Nat.cast_sum, sum_numEdges, sub_eq_zero, outdeg_eq_card_filter]
      congr 2
      ext f
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h, hcl f h⟩, fun h => h.1⟩
    exact hsum _ (not_not.mp i.2) fun f hf => hcl f (hf ▸ not_not.mp i.2)
  · intro i hi j hj
    have hij : i.1 ≠ j.1 := fun h => hj (h ▸ not_not.mp hi)
    simp only [reducedLap, Matrix.submatrix_apply, lapMatrix, if_neg hij, neg_eq_zero]
    rw [show D.numEdges i.1 j.1 = 0 from ?_, Nat.cast_zero]
    rw [numEdges_eq_card_filter]
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
    rintro f - ⟨h1, h2⟩
    exact hj (h2 ▸ hcl f (h1 ▸ not_not.mp hi))

end closed

/-- The undirected graph underlying `D`, whose connectedness is `D.Connected`. -/
abbrev undirected : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e, D.init e = u ∧ D.fin e = v

/-- The two ends of an edge are joined in the undirected graph underlying `D`. -/
theorem undirected_reachable_init_fin (f : E) : D.undirected.Reachable (D.init f) (D.fin f) := by
  by_cases h : D.init f = D.fin f
  · rw [h]
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, Or.inl ⟨f, rfl, rfl⟩⟩)

/-- The two ends of a walk of `D` are joined in the undirected graph underlying `D`. -/
theorem undirected_reachable_of_isWalk {n : ℕ} {u w : V} {γ : Fin n → E} (hγ : D.IsWalk u w γ) :
    D.undirected.Reachable u w := by
  obtain ⟨x, hx0, hxn, hx⟩ := hγ
  have key : ∀ k (hk : k ≤ n), D.undirected.Reachable u (x ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; rw [← hx0]; rfl
    | succ k ih =>
      intro hk
      have h := hx ⟨k, hk⟩
      have hr := D.undirected_reachable_init_fin (γ ⟨k, hk⟩)
      rw [h.1, h.2] at hr
      exact (ih (Nat.le_of_succ_le hk)).trans hr
  have := key n le_rfl
  rwa [show (⟨n, _⟩ : Fin (n + 1)) = Fin.last n from rfl, hxn] at this

/-- Theorem 5.6.4 for a digraph that is not connected (proof of Theorem 5.6.4, p. 58):
`det L₀(D, v) = τ(D, v)`. -/
@[enumerative_combinatorics "lem_5_6_p58_disconnected"]
theorem det_reducedLap_of_not_connected (R : Type*) [CommRing R] [Fintype V] [Fintype E]
    [DecidableEq V] (h : ¬ D.Connected) (v : V) :
    (D.reducedLap R v).det = D.numOrientedTrees v := by
  classical
  have hpre : ¬ D.undirected.Preconnected := fun hp =>
    h ((SimpleGraph.connected_iff _).mpr ⟨hp, ⟨v⟩⟩)
  have htau : D.numOrientedTrees v = 0 := by
    unfold numOrientedTrees
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun T _ hT => hpre fun a b => ?_)
    obtain ⟨⟨_, pa⟩, ⟨ha, -⟩, -⟩ := hT a
    obtain ⟨⟨_, pb⟩, ⟨hb, -⟩, -⟩ := hT b
    exact (D.undirected_reachable_of_isWalk ha).trans (D.undirected_reachable_of_isWalk hb).symm
  rw [htau, Nat.cast_zero]
  obtain ⟨a, b, hab⟩ : ∃ a b, ¬ D.undirected.Reachable a b := by
    simpa [SimpleGraph.Preconnected] using hpre
  obtain ⟨c, hc⟩ : ∃ c, ¬ D.undirected.Reachable v c := by
    by_contra hcon
    push Not at hcon
    exact hab ((hcon a).symm.trans (hcon b))
  refine D.det_reducedLap_eq_zero_of_closed R v (univ.filter fun u => ¬ D.undirected.Reachable v u)
    (by simp) ⟨c, by simpa using hc⟩ fun f hf => ?_
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  exact fun hr => hf (hr.trans (D.undirected_reachable_init_fin f).symm)

/-- The reduced Laplacian when the exits close a cycle (proof of Theorem 5.6.4, p. 58): if no
edge leaves `v`, every other vertex has outdegree `1`, and `D` has a closed walk of length
`n ≥ 1`, then `det L₀(D, v) = 0`. -/
@[enumerative_combinatorics "lem_5_6_p58_det_cycle"]
theorem det_reducedLap_eq_zero_of_isWalk (R : Type*) [CommRing R] [Fintype V] [Fintype E]
    [DecidableEq V] (v : V) (hv : ∀ f, D.init f ≠ v) (hout : ∀ u, u ≠ v → D.outdeg u = 1)
    {u : V} {n : ℕ} (hn : 1 ≤ n) {γ : Fin n → E} (hγ : D.IsWalk u u γ) :
    (D.reducedLap R v).det = 0 := by
  classical
  obtain ⟨x, hx0, hxn, hx⟩ := hγ
  -- every vertex of the walk is `x j.castSucc` for some `j : Fin n`
  have hcast : ∀ i : Fin (n + 1), ∃ j : Fin n, x j.castSucc = x i := by
    intro i
    by_cases hi : i = Fin.last n
    · refine ⟨⟨0, hn⟩, ?_⟩
      rw [hi, hxn, ← hx0]
      rfl
    · exact ⟨i.castPred hi, by rw [Fin.castSucc_castPred]⟩
  have hne : ∀ j : Fin n, x j.castSucc ≠ v := fun j h => hv (γ j) ((hx j).1.trans h)
  refine D.det_reducedLap_eq_zero_of_closed R v (univ.image x) ?_ ⟨x 0, by simp⟩ fun f hf => ?_
  · simp only [mem_image, mem_univ, true_and, not_exists]
    intro i hi
    obtain ⟨j, hj⟩ := hcast i
    exact hne j (hj.trans hi)
  · simp only [mem_image, mem_univ, true_and] at hf ⊢
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hcast i
    have h1 := hout _ (hne j)
    rw [outdeg_eq_card_filter] at h1
    obtain ⟨a, ha⟩ := card_eq_one.mp h1
    have hfa : f ∈ ({a} : Finset E) := by
      rw [← ha]; simp [hj, hi]
    have hγa : γ j ∈ ({a} : Finset E) := by
      rw [← ha]; simp [(hx j).1]
    rw [mem_singleton] at hfa hγa
    exact ⟨j.succ, by rw [← (hx j).2, hγa, hfa]⟩

end FinDigraph

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- The outdegree of `u` in `D|_F` is the number of edges of `F` leaving `u`. -/
private theorem outdeg_restrict [DecidableEq V] (F : Finset E) (u : V) :
    (D.restrict F).outdeg u = #(F.filter fun e => D.init e = u) := by
  classical
  unfold outdeg
  rw [← card_map (Function.Embedding.subtype (· ∈ F))]
  congr 1
  ext e
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  · rintro ⟨he, hu⟩
    exact ⟨⟨e, he⟩, hu, rfl⟩

/-- Theorem 5.6.4 when every vertex other than the root has outdegree `1`: drop the edges
leaving the root, then the whole edge set is either an oriented tree or closes a cycle. -/
private theorem det_reducedLap_of_forall_outdeg_eq_one (R : Type*) [CommRing R] [Fintype V]
    [Fintype E] [DecidableEq V] (v : V) (hout : ∀ u, u ≠ v → D.outdeg u = 1) :
    (D.reducedLap R v).det = D.numOrientedTrees v := by
  classical
  rw [← reducedLap_restrict_init_ne D R v, ← numOrientedTrees_restrict_init_ne D v]
  have hv : ∀ f, (D.restrict (univ.filter fun f => D.init f ≠ v)).init f ≠ v :=
    fun f => (mem_filter.1 f.2).2
  have hout' : ∀ u, u ≠ v → (D.restrict (univ.filter fun f => D.init f ≠ v)).outdeg u = 1 := by
    intro u hu
    rw [outdeg_restrict, filter_filter, ← hout u hu]
    unfold outdeg
    congr 1
    ext e
    simpa only [mem_filter, mem_univ, true_and] using and_iff_right_of_imp fun h => h ▸ hu
  rw [numOrientedTrees_of_outdeg_eq_one _ v hv hout']
  split_ifs with ht
  · simp [det_reducedLap_of_isOrientedTree_univ _ R ht]
  · rw [isOrientedTree_iff] at ht
    have hb : ∀ u, u ≠ v → ∃! e, e ∈ (univ : Finset _) ∧
        (D.restrict (univ.filter fun f => D.init f ≠ v)).init e = u := by
      intro u hu
      obtain ⟨a, ha⟩ := card_eq_one.1 (hout' u hu)
      have hmem : ∀ e, (D.restrict (univ.filter fun f => D.init f ≠ v)).init e = u ↔ e = a :=
        fun e => by simpa using Finset.ext_iff.1 ha e
      exact ⟨a, ⟨mem_univ _, (hmem a).2 rfl⟩, fun e he => (hmem e).1 he.2⟩
    have hc : ¬ ∀ n, 1 ≤ n → ∀ (x : V) (γ : Fin n → _),
        (D.restrict (univ.filter fun f => D.init f ≠ v)).IsWalk x x γ →
          ∃ t, γ t ∉ (univ : Finset _) :=
      fun h => ht ⟨fun e _ => hv e, hb, h⟩
    push Not at hc
    obtain ⟨n, hn, x, γ, hγ, -⟩ := hc
    simp [det_reducedLap_eq_zero_of_isWalk _ R v hv hout' hn hγ]

universe u in
/-- Theorem 5.6.4 for every finite digraph with `n` edges, by strong induction on `n`. -/
private theorem det_reducedLap_of_card_eq (R : Type*) [CommRing R] [Fintype V] [DecidableEq V]
    (v : V) (n : ℕ) : ∀ {E : Type u} [Fintype E] (D : FinDigraph V E), Fintype.card E = n →
      (D.reducedLap R v).det = D.numOrientedTrees v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ D hn
  classical
  by_cases h2 : ∃ u, u ≠ v ∧ 2 ≤ D.outdeg u
  · obtain ⟨u, huv, hu⟩ := h2
    unfold outdeg at hu
    obtain ⟨e, he, e', he', hne⟩ := one_lt_card.1 hu
    simp only [mem_filter, mem_univ, true_and] at he he'
    have hev : D.init e ≠ v := he ▸ huv
    rw [det_reducedLap_split D R v e hev, numOrientedTrees_split D v e hev, Nat.cast_add]
    have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨e⟩
    congr 1
    · refine ih _ ?_ _ rfl
      rw [Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ]
      omega
    · refine ih _ ?_ _ rfl
      rw [Fintype.card_coe, ← hn, ← card_univ]
      refine card_lt_card (ssubset_univ_iff.2 fun h => ?_)
      have := h ▸ mem_univ e'
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton] at this
      rcases this with h | h
      · exact h (he'.trans he.symm)
      · exact hne h.symm
  · push Not at h2
    by_cases h0 : ∃ u, u ≠ v ∧ D.outdeg u = 0
    · obtain ⟨u, huv, hu⟩ := h0
      exact det_reducedLap_of_outdeg_eq_zero D R huv hu
    · push Not at h0
      refine det_reducedLap_of_forall_outdeg_eq_one D R v fun u hu => ?_
      have := h2 u hu
      have := h0 u hu
      omega

-- The hypothesis `hl` is the book's; the identity holds for every finite digraph, loops allowed.
set_option linter.unusedVariables false in
/-- Theorem 5.6.4, eq. (5.83) (p. 58): for a loopless finite digraph `D` and a vertex `v`,
`det L₀(D, v) = τ(D, v)`. -/
@[enumerative_combinatorics "thm_5_6_4"]
theorem det_reducedLap_of_isLoopless (R : Type*) [CommRing R] [Fintype V] [Fintype E]
    [DecidableEq V] (hl : D.IsLoopless) (v : V) :
    (D.reducedLap R v).det = D.numOrientedTrees v :=
  det_reducedLap_of_card_eq R v _ D rfl

/-- Theorem 5.6.4 for every finite digraph, loops allowed (p. 58): `det L₀(D, v) = τ(D, v)`. -/
@[enumerative_combinatorics "lem_5_6_p58_det_reducedLap"]
theorem det_reducedLap (R : Type*) [CommRing R] [Fintype V] [Fintype E] [DecidableEq V]
    (v : V) :
    (D.reducedLap R v).det = D.numOrientedTrees v :=
  det_reducedLap_of_card_eq R v _ D rfl

end FinDigraph

end EnumerativeCombinatorics
