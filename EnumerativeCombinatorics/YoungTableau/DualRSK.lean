/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.DualRSK.Bijection
public import EnumerativeCombinatorics.YoungTableau.DualRSK.Content

/-!
# The dual RSK algorithm (Section 7.14)

Section 7.14 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 331-333:

* the transpose `Pᵗ` of a tableau, read through `ssytCols` (p. 332): a tableau `P` whose
  transpose is an SSYT is the list of the columns of an SSYT `T` of the transposed shape;
* Theorem 7.14.2: the dual RSK algorithm `RSK*` (`rskStar`, defined in
  `EnumerativeCombinatorics.Definitions`) is a bijection from `(0,1)`-matrices of finite
  support to pairs `(P, Q)` with `Pᵗ` and `Q` SSYT of the same shape, and `col(A) = type(P)`,
  `row(A) = type(Q)`.

Theorem 7.14.3, the dual Cauchy identity `∏_{i,j} (1 + x_i y_j) = ∑_λ s_λ(x) s_{λ'}(y)`, is in
`EnumerativeCombinatorics.SymmetricFunction.DualCauchyIdentity`; the operator `ω_y`,
Lemma 7.14.4 and Theorem 7.14.5, `ω s_λ = s_{λ'}`, are in
`EnumerativeCombinatorics.SymmetricFunction.OmegaSchur`.

Indices are `0`-based throughout (the book's `x_i` is `X (Sum.inl (i - 1))`, `y_j` is
`X (Sum.inr (j - 1))`, a tableau entry `k` is the book's `k + 1`, and `A (i, j)` is the book's
`a_{i+1, j+1}`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp

open scoped MvPowerSeries.WithPiTopology

noncomputable section

/-! ### The transpose of a tableau (p. 332) -/

/-! ### Theorem 7.14.2 -/

/-- The dual RSK algorithm is a bijection (Theorem 7.14.2, p. 332): every `(0,1)`-matrix `A` of
finite support has `A →RSK* (P, Q)` with `Pᵗ` and `Q` SSYT and `sh(P) = sh(Q) = μ` (that is,
`P = ssytCols T` for an SSYT `T` of shape `μᵗ` and `Q` an SSYT of shape `μ`), and every such pair
`(P, Q)` comes from exactly one `(0,1)`-matrix of finite support. -/
@[enumerative_combinatorics "thm_7_14_2a"]
theorem rskStar_bijective :
    (∀ A : ℕ × ℕ →₀ ℕ, IsZeroOneMatrix A →
      ∃ (μ : YoungDiagram) (T : SemistandardYoungTableau μ.transpose)
        (Q : SemistandardYoungTableau μ), rskStar A = (ssytCols T, ssytRows Q)) ∧
    ∀ (μ : YoungDiagram) (T : SemistandardYoungTableau μ.transpose)
      (Q : SemistandardYoungTableau μ),
      ∃! A : ℕ × ℕ →₀ ℕ, IsZeroOneMatrix A ∧ rskStar A = (ssytCols T, ssytRows Q) := by
  refine ⟨fun A hA => ?_, fun μ T Q => ?_⟩
  · obtain ⟨hP, hQ, hl⟩ := forward_all _ (lexStrict_twoLineArray A hA)
    obtain ⟨μ, T, Q', h1, h2⟩ := exists_ssytCols_ssytRows _ _ hP hQ hl
    exact ⟨μ, T, Q', by rw [← h1, ← h2]; rfl⟩
  · have hl : (ssytCols T).map List.length = (ssytRows Q).map List.length := by
      rw [ssytCols_eq, map_length_mapIdx_rowLens]
      unfold ssytRows
      rw [map_length_mapIdx_rowLens]
    obtain ⟨w, hw, hrw⟩ := exists_rskListBy_eq _ _ _ (isDualRows_ssytCols T)
      (isSemistandardRows_ssytRows Q) hl rfl
    obtain ⟨A, hA, hAw⟩ := exists_twoLineArray_eq w hw
    refine ⟨A, ⟨hA, ?_⟩, fun B ⟨hB, hBr⟩ => ?_⟩
    · change rskListBy rskStarLt (twoLineArray A) = _
      rw [hAw, hrw]
    · refine eq_of_twoLineArray_eq ?_
      rw [hAw]
      refine eq_of_rskListBy_eq _ _ (lexStrict_twoLineArray B hB) hw ?_
      rw [hrw]
      exact hBr

/-- The contents under the dual RSK algorithm (Theorem 7.14.2, "Moreover", p. 332): if
`A →RSK* (P, Q)` with `P = ssytCols T` and `Q` read by rows, then `col(A) = type(P)` and
`row(A) = type(Q)` (`type(P)` is the type of `T`, since `P` and `T` have the same entries). The
book states this for `(0,1)`-matrices; it holds for every `ℕ`-matrix of finite support, since row
insertion keeps the multiset of entries. -/
@[enumerative_combinatorics "thm_7_14_2b"]
theorem tabContent_eq_colSums_and_rowSums_of_rskStar_eq {A : ℕ × ℕ →₀ ℕ} {μ : YoungDiagram}
    {T : SemistandardYoungTableau μ.transpose} {Q : SemistandardYoungTableau μ}
    (h : rskStar A = (ssytCols T, ssytRows Q)) :
    (∀ j, tabContent T j = colSums A j) ∧ ∀ i, tabContent Q i = rowSums A i := by
  obtain ⟨h1, h2⟩ := flatten_rskListBy_perm rskStarLt (twoLineArray A)
  have h' : rskListBy rskStarLt (twoLineArray A) = (ssytCols T, ssytRows Q) := h
  rw [h'] at h1 h2
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [← count_flatten_ssytCols, ← count_map_snd_twoLineArray]
    exact h1.count_eq j
  · rw [← count_flatten_ssytRows, ← count_map_fst_twoLineArray]
    exact h2.count_eq i

end

end EnumerativeCombinatorics
