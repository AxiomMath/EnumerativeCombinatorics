/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic

/-!
# The Laplacian of a digraph (Section 5.6, pp. 57-58)

Elementary facts about the Laplacian `L(D)` of a finite digraph `D`: it does not see the loops
of `D`, it is the diagonal matrix of outdegrees minus the adjacency matrix `A(D)` (the adjacency
matrix of Section 4.7 with every edge of weight `1`), so that `L(D) = d I - A(D)` when every
vertex has outdegree `d`, and then the eigenvalues of `L(D)` are the numbers `d - λ` for the
eigenvalues `λ` of `A(D)`, with multiplicity.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E) [Fintype E] [DecidableEq V]

/-- In `D°` the outdegree of `u` is the outdegree in `D` minus the number of loops at `u`. -/
private lemma outdeg_deleteLoops_add (u : V) :
    D.deleteLoops.outdeg u + D.numEdges u u = D.outdeg u := by
  classical
  have h1 : #(univ.filter fun e => D.deleteLoops.init e = u) =
      #((univ.filter fun e => D.init e = u).filter fun e => D.init e ≠ D.fin e) := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext e
    simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h, hm⟩ => ⟨hm, h⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have h2 : #((univ.filter fun e => D.init e = u).filter fun e => ¬ D.init e ≠ D.fin e) =
      #(univ.filter fun e => D.init e = u ∧ D.fin e = u) := by
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, not_not]
    grind
  have h3 := card_filter_add_card_filter_not (s := univ.filter fun e => D.init e = u)
    (fun e => D.init e ≠ D.fin e)
  rw [← h1, h2] at h3
  simp only [outdeg, numEdges]
  convert h3

/-- In `D°` there are no loops, and the other edge counts are those of `D`. -/
lemma numEdges_deleteLoops (i j : V) :
    D.deleteLoops.numEdges i j = if i = j then 0 else D.numEdges i j := by
  classical
  have h1 : #(univ.filter fun e => D.deleteLoops.init e = i ∧ D.deleteLoops.fin e = j) =
      #(univ.filter fun e => D.init e = i ∧ D.fin e = j ∧ D.init e ≠ D.fin e) := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext e
    simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h, hm⟩ => ⟨hm.1, hm.2, h⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩⟩
  have h2 : #(univ.filter fun e => D.init e = i ∧ D.fin e = j ∧ D.init e ≠ D.fin e) =
      if i = j then 0 else D.numEdges i j := by
    split_ifs with h
    · subst h
      simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
      grind
    · simp only [numEdges]
      congr 1
      ext e
      simp only [mem_filter, mem_univ, true_and]
      grind
  rw [← h2, ← h1]
  simp only [numEdges]
  convert rfl

omit [DecidableEq V] in
/-- With every edge of weight `1`, the entries of the adjacency matrix are the edge counts. -/
lemma adjMatrix_one_apply (R : Type*) [CommRing R] (u v : V) :
    D.adjMatrix (fun _ => (1 : R)) u v = D.numEdges u v := by
  simp [adjMatrix, numEdges]

/-- The Laplacian is independent of the loops (p. 57): `L(D°) = L(D)`, where `D°` is `D` with
its loops removed. -/
@[enumerative_combinatorics "lem_5_6_p57_lap_delete_loops"]
theorem lapMatrix_deleteLoops (R : Type*) [CommRing R] :
    D.deleteLoops.lapMatrix R = D.lapMatrix R := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [lapMatrix, if_true, numEdges_deleteLoops, Nat.cast_zero, sub_zero,
      ← D.outdeg_deleteLoops_add i, Nat.cast_add, add_sub_cancel_right]
  · simp [lapMatrix, numEdges_deleteLoops, h]

/-- The Laplacian is the diagonal matrix of outdegrees minus the adjacency matrix (p. 58):
`L(D) = diag(outdeg u)_{u ∈ V} - A(D)`, where `A(D)` is the adjacency matrix of Section 4.7 for
the weight `1` on every edge. -/
@[enumerative_combinatorics "lem_5_6_p58_lap_eq_diagonal_sub_adj"]
theorem lapMatrix_eq_diagonal_sub_adjMatrix (R : Type*) [CommRing R] :
    D.lapMatrix R =
      Matrix.diagonal (fun u => (D.outdeg u : R)) - D.adjMatrix (fun _ => (1 : R)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [lapMatrix, adjMatrix_one_apply]
  · simp [lapMatrix, adjMatrix_one_apply, h]

/-- If every vertex has outdegree `d`, then `L(D) = d I - A(D)` (p. 58). -/
@[enumerative_combinatorics "lem_5_6_p58_regular_lap"]
theorem lapMatrix_eq_smul_one_sub_adjMatrix (R : Type*) [CommRing R] {d : ℕ}
    (hd : ∀ u, D.outdeg u = d) :
    D.lapMatrix R = (d : R) • (1 : Matrix V V R) - D.adjMatrix (fun _ => (1 : R)) := by
  rw [D.lapMatrix_eq_diagonal_sub_adjMatrix R]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp [hd]
  · simp [h]

/-- If every vertex has outdegree `d` and the adjacency matrix `A(D)` has eigenvalues
`λ₁, …, λ_p`, then the Laplacian `L(D)` has eigenvalues `d - λ₁, …, d - λ_p` (p. 58), as
multisets of complex numbers. -/
@[enumerative_combinatorics "lem_5_6_p58_regular_lap_roots"]
theorem complexEigenvalues_lapMatrix_of_outdeg_eq [Fintype V] {d : ℕ}
    (hd : ∀ u, D.outdeg u = d) :
    complexEigenvalues (D.lapMatrix ℂ) =
      (complexEigenvalues (D.adjMatrix (fun _ => (1 : ℂ)))).map fun μ => (d : ℂ) - μ := by
  have hchar : (D.lapMatrix ℂ).charpoly =
      Polynomial.C ((-1) ^ Fintype.card V) *
        (D.adjMatrix (fun _ => (1 : ℂ))).charpoly.comp
          (Polynomial.C (-1) * Polynomial.X + Polynomial.C (d : ℂ)) := by
    refine Polynomial.funext fun t => ?_
    rw [Matrix.eval_charpoly, Polynomial.eval_mul, Polynomial.eval_comp, Matrix.eval_charpoly,
      D.lapMatrix_eq_smul_one_sub_adjMatrix ℂ hd, Polynomial.eval_C]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← Matrix.det_neg]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h
      simp
      ring
    · simp [h]
  unfold complexEigenvalues
  rw [hchar, Polynomial.roots_C_mul _ (pow_ne_zero _ (by norm_num)),
    Polynomial.roots_comp_C_mul_X_add_C _ _ _ (by simp)]
  refine Multiset.map_congr rfl fun μ _ => ?_
  simp

end FinDigraph

end EnumerativeCombinatorics
