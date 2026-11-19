/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Bialternant.StrictChains

/-!
# Vertical strips and the exponent vectors `λ + δ`

For a Young diagram `ν` with at most `n` rows and a set `S` of rows, `ν + 1_S` (one cell added at
the end of each row in `S`) is a Young diagram exactly when `ν + δ + 1_S` is strictly decreasing;
it is then the diagram `λ` with `λ + δ = ν + δ + 1_S`, and `λ/ν` is a vertical strip
(Stanley, *Enumerative Combinatorics* Vol. 2, p. 337).

## Main definitions

* `EnumerativeCombinatorics.ofRowFun`: the Young diagram with weakly decreasing row lengths
  `f 0 ≥ f 1 ≥ ⋯ ≥ f (n - 1)`.
* `EnumerativeCombinatorics.addStrip`: the diagram `ν + 1_S`.

## Main results

* `EnumerativeCombinatorics.strictAnti_shiftedRows`: `λ + δ` is strictly decreasing.
* `EnumerativeCombinatorics.shiftedRows_injective`: `λ ↦ λ + δ` is injective on the
  diagrams with at most `n` rows.
* `EnumerativeCombinatorics.shiftedRows_addStrip`: `(ν + 1_S) + δ = ν + δ + 1_S`.
* `EnumerativeCombinatorics.mem_transpose_addStrip`: the cells of the transpose of
  `ν + 1_S` are those of `ν'` and the cells `(ν_j, j)`, `j ∈ S`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

/-! ### Row lengths -/

/-- In a diagram with at most `n` rows, every cell `(i, j)` has `i < n`. -/
theorem lt_of_mem_of_colLen_le {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {i j : ℕ}
    (h : (i, j) ∈ μ) : i < n :=
  lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le j) h)) hμ

/-- In a diagram with at most `n` rows, every row `i ≥ n` is empty. -/
theorem rowLen_eq_zero_of_le {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {i : ℕ} (hi : n ≤ i) :
    μ.rowLen i = 0 := by
  by_contra h
  have : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
  exact absurd (lt_of_mem_of_colLen_le hμ this) (not_lt.2 hi)

/-- A diagram with at most `n` rows has `∑_{i < n} λ_i` cells. -/
theorem card_cells_eq_sum_rowLen {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    μ.cells.card = ∑ i : Fin n, μ.rowLen i := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := range n), Finset.sum_range]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row]
  · intro c hc
    rw [Finset.mem_coe, YoungDiagram.mem_cells] at hc
    exact Finset.mem_range.2 (lt_of_mem_of_colLen_le hμ hc)

/-! ### Diagrams from row lengths -/

/-- The Young diagram with row lengths `f 0 ≥ f 1 ≥ ⋯ ≥ f (n - 1)` and no row `≥ n`. -/
def ofRowFun (f : Fin n → ℕ) (hf : Antitone f) : YoungDiagram where
  cells := (univ : Finset (Fin n)).biUnion fun i =>
    (range (f i)).map ⟨fun j => (i.val, j), fun _ _ h => (Prod.mk.inj h).2⟩
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.coe_map, Set.mem_image,
      Finset.coe_range, Set.mem_Iio] at ha ⊢
    obtain ⟨i, j, hj, rfl⟩ := ha
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hba
    exact ⟨⟨b.1, lt_of_le_of_lt h1 i.isLt⟩, b.2,
      lt_of_le_of_lt h2 (lt_of_lt_of_le hj (hf (Fin.mk_le_mk.2 h1))), rfl⟩

/-- The cells of `ofRowFun f hf` are the `(i, j)` with `i < n` and `j < f i`. -/
theorem mem_ofRowFun {f : Fin n → ℕ} {hf : Antitone f} {c : ℕ × ℕ} :
    c ∈ ofRowFun f hf ↔ ∃ h : c.1 < n, c.2 < f ⟨c.1, h⟩ := by
  change c ∈ (univ : Finset (Fin n)).biUnion _ ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    exact ⟨i.isLt, hj⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨c.1, h⟩, c.2, hc, rfl⟩

/-- The `i`-th row of `ofRowFun f hf` has length `f i`. -/
theorem rowLen_ofRowFun {f : Fin n → ℕ} {hf : Antitone f} (i : Fin n) :
    (ofRowFun f hf).rowLen i = f i := by
  refine le_antisymm (le_of_forall_lt fun j hj => ?_) (le_of_forall_lt fun j hj => ?_)
  · exact (mem_ofRowFun.1 (YoungDiagram.mem_iff_lt_rowLen.2 hj)).2
  · exact YoungDiagram.mem_iff_lt_rowLen.1 (mem_ofRowFun.2 ⟨i.isLt, hj⟩)

/-- The diagram `ofRowFun f hf` has at most `n` rows. -/
theorem colLen_ofRowFun_le {f : Fin n → ℕ} {hf : Antitone f} : (ofRowFun f hf).colLen 0 ≤ n := by
  by_contra h
  exact lt_irrefl _ (mem_ofRowFun.1 (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h))).1

/-! ### The exponent vector `λ + δ` -/

/-- `λ + δ` is strictly decreasing. -/
theorem strictAnti_shiftedRows (μ : YoungDiagram) : StrictAnti (shiftedRows n μ) := by
  intro i j hij
  have h1 := μ.rowLen_anti i j hij.le
  have h2 : (i : ℕ) < j := hij
  have h3 := j.isLt
  simp only [shiftedRows, staircase]
  omega

/-- `λ ↦ λ + δ` is injective on the diagrams with at most `n` rows. -/
theorem shiftedRows_injective {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    (h : shiftedRows n μ = shiftedRows n ν) : μ = ν := by
  have hrow : ∀ i, μ.rowLen i = ν.rowLen i := by
    intro i
    by_cases hi : i < n
    · simpa [shiftedRows] using congrFun h ⟨i, hi⟩
    · rw [rowLen_eq_zero_of_le hμ (not_lt.1 hi), rowLen_eq_zero_of_le hν (not_lt.1 hi)]
  refine YoungDiagram.ext (Finset.ext fun c => ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, hrow]

/-! ### Adding a vertical strip -/

/-- If `ν + δ + 1_S` is strictly decreasing, then the row lengths `ν_j + [j ∈ S]` are weakly
decreasing. -/
theorem antitone_rowLen_add_indicatorVec {ν : YoungDiagram} {S : Finset (Fin n)}
    (h : StrictAnti (shiftedRows n ν + indicatorVec S)) :
    Antitone fun i : Fin n => ν.rowLen i + indicatorVec S i := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ m =>
    rw [Fin.antitone_iff_succ_le]
    intro i
    have h1 := h (Fin.castSucc_lt_succ (i := i))
    have h2 := i.isLt
    simp only [Pi.add_apply, shiftedRows, staircase, Fin.val_succ, Fin.val_castSucc] at h1 ⊢
    omega

/-- Conversely, weakly decreasing row lengths `ν_j + [j ∈ S]` make `ν + δ + 1_S` strictly
decreasing. -/
theorem strictAnti_shiftedRows_add_indicatorVec {ν : YoungDiagram} {S : Finset (Fin n)}
    (h : Antitone fun i : Fin n => ν.rowLen i + indicatorVec S i) :
    StrictAnti (shiftedRows n ν + indicatorVec S) := by
  intro i j hij
  have h1 := h hij.le
  have h2 : (i : ℕ) < j := hij
  have h3 := j.isLt
  simp only [Pi.add_apply, shiftedRows, staircase] at h1 ⊢
  omega

/-- The diagram `ν + 1_S`: one cell added at the end of each row `j ∈ S` of `ν`, defined when
`ν + δ + 1_S` is strictly decreasing. -/
def addStrip (ν : YoungDiagram) (S : Finset (Fin n))
    (h : StrictAnti (shiftedRows n ν + indicatorVec S)) : YoungDiagram :=
  ofRowFun _ (antitone_rowLen_add_indicatorVec h)

variable {ν : YoungDiagram} {S : Finset (Fin n)} {h : StrictAnti (shiftedRows n ν + indicatorVec S)}

/-- The `i`-th row of `ν + 1_S` has length `ν_i + [i ∈ S]`. -/
theorem rowLen_addStrip (i : Fin n) :
    (addStrip ν S h).rowLen i = ν.rowLen i + indicatorVec S i :=
  rowLen_ofRowFun i

/-- The diagram `ν + 1_S` has at most `n` rows. -/
theorem colLen_addStrip_le : (addStrip ν S h).colLen 0 ≤ n :=
  colLen_ofRowFun_le

/-- `(ν + 1_S) + δ = ν + δ + 1_S`. -/
theorem shiftedRows_addStrip :
    shiftedRows n (addStrip ν S h) = shiftedRows n ν + indicatorVec S := by
  funext i
  simp only [shiftedRows, rowLen_addStrip, Pi.add_apply]
  ring

/-- `ν + 1_S` has `|ν| + #S` cells. -/
theorem card_cells_addStrip (hν : ν.colLen 0 ≤ n) :
    (addStrip ν S h).cells.card = ν.cells.card + S.card := by
  rw [card_cells_eq_sum_rowLen colLen_addStrip_le, card_cells_eq_sum_rowLen hν,
    ← sum_indicatorVec, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => rowLen_addStrip i

/-- The cells of the transpose of `ν + 1_S`: those of `ν'`, and the cell `(ν_j, j)` for each
`j ∈ S`. -/
theorem mem_transpose_addStrip (hν : ν.colLen 0 ≤ n) {r c : ℕ} :
    (r, c) ∈ (addStrip ν S h).transpose ↔
      (r, c) ∈ ν.transpose ∨ ∃ hc : c < n, (⟨c, hc⟩ : Fin n) ∈ S ∧ r = ν.rowLen c := by
  rw [YoungDiagram.mem_transpose, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  by_cases hc : c < n
  · have := rowLen_addStrip (h := h) ⟨c, hc⟩
    simp only at this
    rw [this, indicatorVec_apply]
    split_ifs with hS <;> simp [hS, hc]
    omega
  · rw [rowLen_eq_zero_of_le colLen_addStrip_le (not_lt.1 hc),
      rowLen_eq_zero_of_le hν (not_lt.1 hc)]
    simp [hc]

end EnumerativeCombinatorics
