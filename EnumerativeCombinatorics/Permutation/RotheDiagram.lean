/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Permutation.Inversion
public import Mathlib.Data.Fintype.Prod

/-!
# The diagram of a permutation

Section 1.5 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 48-50): the permutation matrix
`P_w` (Mathlib's `Equiv.Perm.permMatrix`, whose entry `(i, j)` is `1` exactly when `w i = j`) and
the diagram `D_w` (`rotheDiagram`), whose column counts are the inversion table, whose row counts
are the code, whose transpose is `D_{w⁻¹}` and whose size is `inv(w)`.

Positions and values are `Fin n`, so `(i, j)` is the book's `(i + 1, j + 1)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

/-- The diagram `D_w` of a permutation, in matrix coordinates: the cells `(i, j)` with
`j < w i` and `i < w⁻¹ j`. -/
@[enumerative_combinatorics "def_1_5_p49_rothe_diagram"]
def rotheDiagram (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.2 < w p.1 ∧ p.1 < w.symm p.2

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

/-- Membership in the diagram `D_w`. -/
@[simp]
theorem mem_rotheDiagram {w : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ rotheDiagram w ↔ p.2 < w p.1 ∧ p.1 < w.symm p.2 := by
  simp [rotheDiagram]

/-- The `j`-th column of `D_w` has as many dots as there are entries to the left of `j` in `w`
that are greater than `j`: the `j`-th entry of the inversion table `I(w)`. -/
@[enumerative_combinatorics "lem_1_5_p49_diagram_columns"]
theorem card_rotheDiagram_column (w : Equiv.Perm (Fin n)) (j : Fin n) :
    ((rotheDiagram w).filter fun p => p.2 = j).card =
      (univ.filter fun i : Fin n => i < w.symm j ∧ j < w i).card := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_rotheDiagram] at hp
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hp
    simp [h1, h2]
  · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc (rfl : a = c)
    simp only [mem_filter] at ha hc
    rw [ha.2, hc.2]
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    exact ⟨(i, j), by simp [hi.1, hi.2], rfl⟩

/-- The `i`-th row of `D_w` has as many dots as there are later positions `k > i` with
`w k < w i`: the `i`-th entry of `code(w)`. -/
@[enumerative_combinatorics "lem_1_5_p50_diagram_rows"]
theorem card_rotheDiagram_row (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ((rotheDiagram w).filter fun p => p.1 = i).card =
      (univ.filter fun k : Fin n => i < k ∧ w k < w i).card := by
  refine card_bij (fun p _ => w.symm p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_rotheDiagram] at hp
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hp
    simp [h1, h2]
  · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
    simp only [mem_filter] at ha hc
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    rw [ha.2, hc.2, h]
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    exact ⟨(i, w k), by simp [hk.1, hk.2], by simp⟩

/-- The `j`-th column of `D_w` has `I(w)_j` dots, `I(w)` the inversion table of `w`. -/
@[enumerative_combinatorics "lem_1_5_p50_diagram_columns_inversion_table"]
theorem card_rotheDiagram_column_eq_inversionTable (w : Equiv.Perm (Fin n)) (j : Fin n) :
    ((rotheDiagram w).filter fun p => p.2 = j).card = inversionTable w j := by
  rw [card_rotheDiagram_column, inversionTable]
  refine card_bij (fun i _ => w i) ?_ (fun a _ b _ h => w.injective h) ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    simp [hi.1, hi.2]
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    exact ⟨w.symm k, by simp [hk.1, hk.2], by simp⟩

/-- The `i`-th row of `D_w` has `code(w)_i` dots. -/
@[enumerative_combinatorics "lem_1_5_p50_diagram_rows_code"]
theorem card_rotheDiagram_row_eq_permCode (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ((rotheDiagram w).filter fun p => p.1 = i).card = permCode w i := by
  rw [card_rotheDiagram_row, permCode, inversionTable]
  simp [Equiv.Perm.inv_def]

/-- The transpose of `D_w` is `D_{w⁻¹}`. -/
@[enumerative_combinatorics "lem_1_5_p50_diagram_transpose"]
theorem rotheDiagram_transpose (w : Equiv.Perm (Fin n)) :
    (rotheDiagram w).image Prod.swap = rotheDiagram w⁻¹ := by
  ext ⟨a, b⟩
  simp [Equiv.Perm.inv_def, and_comm]

/-- The diagram of `w` has `inv(w)` dots. -/
@[enumerative_combinatorics "lem_1_5_p50_card_diagram"]
theorem card_rotheDiagram (w : Equiv.Perm (Fin n)) :
    (rotheDiagram w).card = numInversions ⇑w := by
  rw [numInversions]
  refine card_bij (fun p _ => (p.1, w.symm p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [mem_rotheDiagram] at hp
    simp [hp.1, hp.2]
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    rw [h.1, h.2]
  · rintro ⟨a, k⟩ hk
    simp only [mem_filter, mem_univ, true_and] at hk
    exact ⟨(a, w k), by simp [hk.1, hk.2], by simp⟩

/-- If two permutations with the same diagram agree before position `i`, then `w i < v i` is
impossible. -/
theorem not_lt_of_rotheDiagram_eq {w v : Equiv.Perm (Fin n)}
    (h : rotheDiagram w = rotheDiagram v) {i : Fin n} (hlt : ∀ k < i, w k = v k) :
    ¬ w i < v i := by
  intro hwv
  have hk : i < v.symm (w i) := by
    rcases lt_trichotomy i (v.symm (w i)) with h1 | h1 | h1
    · exact h1
    · exact absurd (h1 ▸ v.apply_symm_apply _).symm hwv.ne
    · exact absurd (w.injective ((hlt _ h1).trans (v.apply_symm_apply _))) h1.ne
  have hmem : (i, w i) ∈ rotheDiagram v := by simp [hwv, hk]
  rw [← h] at hmem
  simp at hmem

/-- A permutation is determined by its diagram. -/
@[enumerative_combinatorics "lem_1_5_p50_diagram_injective"]
theorem rotheDiagram_injective : Function.Injective (rotheDiagram (n := n)) := by
  intro w v h
  ext i : 1
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    exact le_antisymm (not_lt.1 (not_lt_of_rotheDiagram_eq h.symm fun k hk => (ih k hk).symm))
      (not_lt.1 (not_lt_of_rotheDiagram_eq h ih))

end EnumerativeCombinatorics
