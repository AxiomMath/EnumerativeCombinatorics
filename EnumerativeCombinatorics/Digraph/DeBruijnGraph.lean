/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic

/-!
# The all-ones matrix and the de Bruijn graph (Section 5.6, pp. 60-63)

The characteristic polynomial `x^p - p x^{p-1}` of the `p × p` matrix `J` of all ones, over any
commutative ring; and the basic properties of the de Bruijn graph `D_n`, `n ≥ 1`: it has `2^{n-1}`
vertices and `2^n` edges, every vertex has indegree and outdegree `2`, so `D_n` is balanced,
between any two vertices there is exactly one walk of length `n - 1`, and `D_n` is connected.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

/-- The all-ones matrix (Example 5.6.9, p. 60): for a finite index set `V` with `p = |V|` and
`J` the `V × V` matrix with every entry `1` over a commutative ring `R`, the characteristic
polynomial of `J` is `det(xI - J) = x^p - p x^{p-1}` (the exponent `p - 1` read as `0` when
`p = 0`, where both sides are `1`). Over `ℂ`, `p ≥ 1`, its roots are `p` once and `0` exactly
`p - 1` times, the eigenvalues the book gives. -/
@[enumerative_combinatorics "ex_5_6_9a"]
theorem charpoly_of_const_one (R : Type*) [CommRing R] (V : Type*) [Fintype V] [DecidableEq V] :
    (Matrix.of fun _ _ : V => (1 : R)).charpoly =
      X ^ Fintype.card V - (Fintype.card V : R[X]) * X ^ (Fintype.card V - 1) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · have := Fintype.card_eq_zero_iff.mp h
    rw [Matrix.charpoly_isEmpty, h]
    simp
  -- `J` is the column of ones times the row of ones; the product the other way is `(p)`.
  have hJ : (Matrix.of fun _ _ : V => (1 : R)) =
      (Matrix.of fun _ _ => 1 : Matrix V Unit R) * (Matrix.of fun _ _ => 1 : Matrix Unit V R) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hJ, Matrix.charpoly_mul_comm_of_le _ _ (by simpa [Nat.one_le_iff_ne_zero] using h.ne')]
  have hBA : (Matrix.of fun _ _ => 1 : Matrix Unit V R) * (Matrix.of fun _ _ => 1 : Matrix V Unit R)
      = Matrix.of fun _ _ => (Fintype.card V : R) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hBA, Matrix.charpoly, Matrix.det_unique]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  rw [hk]
  simp
  ring

/-- The de Bruijn graph `D_n`, `n ≥ 1`, has `2^{n-1}` vertices, the binary words of length
`n - 1` (p. 63). -/
@[enumerative_combinatorics "lem_5_6_p63_de_bruijn_card_vertices"]
theorem card_deBruijn_vertices {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin (n - 1) → Bool) = 2 ^ (n - 1) := by
  -- the count holds for every `n`; the hypothesis `1 ≤ n` is not needed
  have _ := hn
  simp

/-- The de Bruijn graph `D_n`, `n ≥ 1`, has `2^n` edges, the binary words of length `n`
(p. 63). -/
@[enumerative_combinatorics "lem_5_6_p63_de_bruijn_card_edges"]
theorem card_deBruijn_edges {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin n → Bool) = 2 ^ n := by
  -- the count holds for every `n`; the hypothesis `1 ≤ n` is not needed
  have _ := hn
  simp

/-- An edge word of `D_{m+1}` has the final vertex obtained by dropping its first letter. -/
private lemma deBruijn_fin_eq (m : ℕ) (w : Fin (m + 1) → Bool) :
    (deBruijnDigraph (m + 1)).fin w = Fin.tail w := rfl

/-- Every vertex of the de Bruijn graph `D_n`, `n ≥ 1`, has outdegree `2` (p. 63). -/
@[enumerative_combinatorics "lem_5_6_p63_de_bruijn_outdeg"]
theorem outdeg_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) (v : Fin (n - 1) → Bool) :
    (deBruijnDigraph n).outdeg v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold FinDigraph.outdeg
  convert (show #(univ.filter fun w : Fin (m + 1) → Bool => Fin.init w = v) = 2 from ?_) using 3
  · exact Iff.rfl
  rw [card_eq_two]
  refine ⟨Fin.snoc (α := fun _ => Bool) v false, Fin.snoc (α := fun _ => Bool) v true, ?_, ?_⟩
  · intro h
    simpa using congrFun h (Fin.last m)
  · ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro rfl
      rw [← Fin.snoc_init_self w]
      cases w (Fin.last m) <;> simp
    · rintro (rfl | rfl) <;> simp

/-- Every vertex of the de Bruijn graph `D_n`, `n ≥ 1`, has indegree `2` (p. 63). -/
@[enumerative_combinatorics "lem_5_6_p63_de_bruijn_indeg"]
theorem indeg_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) (v : Fin (n - 1) → Bool) :
    (deBruijnDigraph n).indeg v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold FinDigraph.indeg
  convert (show #(univ.filter fun w : Fin (m + 1) → Bool => Fin.tail w = v) = 2 from ?_) using 3
  · exact Iff.rfl
  rw [card_eq_two]
  refine ⟨Fin.cons (α := fun _ => Bool) false v, Fin.cons (α := fun _ => Bool) true v, ?_, ?_⟩
  · intro h
    simpa using congrFun h 0
  · ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro rfl
      rw [← Fin.cons_self_tail w]
      cases w 0 <;> simp
    · rintro (rfl | rfl) <;> simp

/-- The de Bruijn graph `D_n`, `n ≥ 1`, is balanced (p. 63). -/
@[enumerative_combinatorics "lem_5_6_p63_de_bruijn_degrees"]
theorem isBalanced_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) : (deBruijnDigraph n).IsBalanced :=
  fun v => by rw [indeg_deBruijnDigraph hn, outdeg_deBruijnDigraph hn]

/-- The letter at position `k` of the word `u ++ v` (`false` past its end). -/
private def deBruijnConcat {m : ℕ} (u v : Fin m → Bool) (k : ℕ) : Bool :=
  if h : k < m then u ⟨k, h⟩ else if h' : k - m < m then v ⟨k - m, h'⟩ else false

/-- Along a walk of `D_{m+1}`, the vertex word shifts by one letter at each step. -/
private lemma deBruijn_walk_shift {m : ℕ} {γ : Fin m → Fin (m + 1) → Bool}
    {x : Fin (m + 1) → Fin m → Bool}
    (hx : ∀ i : Fin m, (deBruijnDigraph (m + 1)).init (γ i) = x i.castSucc ∧
      (deBruijnDigraph (m + 1)).fin (γ i) = x i.succ)
    (i j : Fin m) (hj : j.1 + 1 < m) : x i.succ j = x i.castSucc ⟨j + 1, hj⟩ := by
  rw [← (hx i).1, ← (hx i).2]
  rfl

/-- The vertex words of a walk of length `m` from `u` to `v` in `D_{m+1}` are the length-`m`
windows of `u ++ v`. -/
private lemma deBruijn_walk_vertex {m : ℕ} {u v : Fin m → Bool} {γ : Fin m → Fin (m + 1) → Bool}
    {x : Fin (m + 1) → Fin m → Bool} (hx0 : x 0 = u) (hxl : x (Fin.last m) = v)
    (hx : ∀ i : Fin m, (deBruijnDigraph (m + 1)).init (γ i) = x i.castSucc ∧
      (deBruijnDigraph (m + 1)).fin (γ i) = x i.succ)
    (i : Fin (m + 1)) (j : Fin m) : x i j = deBruijnConcat u v (i + j) := by
  by_cases hij : i.1 + j < m
  · -- forward: shift back to the vertex `u`
    have key : ∀ i : Fin (m + 1), ∀ j : Fin m, (h : i.1 + j < m) → x i j = u ⟨i + j, h⟩ := by
      intro i
      induction i using Fin.induction with
      | zero => intro j h; simp [hx0]
      | succ i ih =>
        intro j h
        simp only [Fin.val_succ] at h
        rw [deBruijn_walk_shift hx i j (by omega), ih ⟨j + 1, by omega⟩ (by simp; omega)]
        congr 2
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
    rw [key i j hij, deBruijnConcat, dif_pos hij]
  · -- backward: shift forward to the vertex `v`
    have key : ∀ i : Fin (m + 1), ∀ j : Fin m, (h : m ≤ i.1 + j) →
        x i j = v ⟨i + j - m, by omega⟩ := by
      intro i
      induction i using Fin.reverseInduction with
      | last => intro j h; simp [hxl]
      | cast i ih =>
        intro j h
        simp only [Fin.val_castSucc] at h
        have hj1 : 1 ≤ j.1 := by omega
        have := deBruijn_walk_shift hx i ⟨j - 1, by omega⟩ (by simp; omega)
        rw [show (⟨(⟨j.1 - 1, by omega⟩ : Fin m).1 + 1, by simp; omega⟩ : Fin m) = j from
          Fin.ext (by simp; omega)] at this
        rw [← this, ih _ (by simp; omega)]
        congr 1
        ext
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
    rw [key i j (by omega), deBruijnConcat, dif_neg hij, dif_pos (by omega)]

/-- Lemma 5.6.13 (p. 63): for `n ≥ 1` and any two vertices `u, v` of the de Bruijn graph `D_n`
there is exactly one walk of length `n - 1` from `u` to `v`. -/
@[enumerative_combinatorics "lem_5_6_13"]
theorem existsUnique_isWalk_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) (u v : Fin (n - 1) → Bool) :
    ∃! γ : Fin (n - 1) → Fin n → Bool, (deBruijnDigraph n).IsWalk u v γ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- The `i`-th edge is the length-`(m+1)` window of `u ++ v` starting at `i`.
  refine ⟨fun i j => deBruijnConcat u v (i + j), ?_, ?_⟩
  · refine ⟨fun i j => deBruijnConcat u v (i + j), ?_, ?_, fun i => ⟨rfl, ?_⟩⟩
    · funext j
      simp [deBruijnConcat]
    · funext j
      simp only [Fin.val_last, deBruijnConcat]
      rw [dif_neg (by omega), dif_pos (by simp)]
      simp
    · funext j
      simp only [deBruijn_fin_eq, Fin.tail, Fin.val_succ]
      congr 1
      omega
  · rintro γ ⟨x, hx0, hxl, hx⟩
    have hv := deBruijn_walk_vertex hx0 hxl hx
    funext i j
    have hi := i.isLt
    by_cases hj : j.1 < m
    · have h1 := congrFun (hx i).1 ⟨j, hj⟩
      rw [hv] at h1
      exact h1
    · have hjm : j.1 = m := by omega
      have h2 := congrFun (hx i).2 ⟨m - 1, by omega⟩
      rw [hv] at h2
      simp only [deBruijn_fin_eq, Fin.tail, Fin.val_succ] at h2
      rw [show j = (⟨m - 1, by omega⟩ : Fin m).succ from Fin.ext (by simp; omega), h2]
      simp only [Fin.val_succ]
      congr 1
      omega

/-- A walk from `u` to `v` makes `v` reachable from `u` in the underlying undirected graph. -/
private lemma reachable_of_isWalk {V E : Type*} (D : FinDigraph V E) {k : ℕ} {u v : V}
    {γ : Fin k → E} (h : D.IsWalk u v γ) :
    (SimpleGraph.fromRel fun a b => ∃ e, D.init e = a ∧ D.fin e = b).Reachable u v := by
  obtain ⟨x, hx0, hxl, hx⟩ := h
  have key : ∀ i : Fin (k + 1),
      (SimpleGraph.fromRel fun a b => ∃ e, D.init e = a ∧ D.fin e = b).Reachable u (x i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hx0]
    | succ i ih =>
      refine ih.trans ?_
      by_cases hne : x i.castSucc = x i.succ
      · rw [hne]
      · exact SimpleGraph.Adj.reachable
          ⟨hne, Or.inl ⟨γ i, (hx i).1, (hx i).2⟩⟩
  simpa [hxl] using key (Fin.last k)

/-- The de Bruijn graph `D_n`, `n ≥ 1`, is connected (p. 63). -/
@[enumerative_combinatorics "lem_5_6_p63_de_bruijn_connected"]
theorem connected_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) : (deBruijnDigraph n).Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨γ, hγ, -⟩ := existsUnique_isWalk_deBruijnDigraph hn u v
  exact reachable_of_isWalk _ hγ

end EnumerativeCombinatorics
