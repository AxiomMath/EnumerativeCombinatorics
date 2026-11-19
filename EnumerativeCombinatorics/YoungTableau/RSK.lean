/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.RowInsertion
public import EnumerativeCombinatorics.YoungTableau.RSK.TwoLineArray
public import EnumerativeCombinatorics.YoungTableau.RowList
public import EnumerativeCombinatorics.YoungTableau.RSK.SemistandardPair
public import EnumerativeCombinatorics.YoungTableau.RSK.ReverseBumping
public import EnumerativeCombinatorics.YoungTableau.RSK.Bijection
public import EnumerativeCombinatorics.YoungTableau.RSK.Standardization

/-!
# The RSK algorithm (Section 7.11)

Section 7.11 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 318-322: the
two-line array `w_A` of an `ℕ`-matrix of finite support ((7.38)), the RSK algorithm `A ↦ (P, Q)`,
the RSK bijection between `ℕ`-matrices and pairs of semistandard tableaux of the same shape
(Theorem 7.11.5), its restriction to permutations, and standardization (Lemma 7.11.6).

An `ℕ`-matrix of finite support is `A : ℕ × ℕ →₀ ℕ`, `A (i, j)` the book's `a_{i+1, j+1}`; a
two-line array is the list of its columns `(i_r, j_r)`. RSK runs on row lists (`rskList`, `rsk`
in `EnumerativeCombinatorics.Definitions`), and a pair of Mathlib tableaux `(P, Q)` enters
through `(ssytRows P, ssytRows Q)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- Equal elements of `Q` are inserted strictly left to right (p. 320): if the columns `t` and
`t + 1` of `w_A` have the same top entry, the cell added at step `t + 1` of RSK lies in a column
strictly to the right of the cell added at step `t`. -/
@[enumerative_combinatorics "lem_7_11_p320_equal_left_to_right"]
theorem newCell_snd_lt_of_fst_eq (A : ℕ × ℕ →₀ ℕ) (t : ℕ) (ht : t + 1 < (twoLineArray A).length)
    (heq : ((twoLineArray A)[t]'(by omega)).1 = ((twoLineArray A)[t + 1]'ht).1) :
    (newCell (rskList ((twoLineArray A).take t)).1 ((twoLineArray A)[t]'(by omega)).2).2 <
      (newCell (rskList ((twoLineArray A).take (t + 1))).1
        ((twoLineArray A)[t + 1]'ht).2).2 := by
  have hsorted := (twoLineArray_spec.1 A).1
  have hle : ((twoLineArray A)[t]'(by omega)).2 ≤ ((twoLineArray A)[t + 1]'ht).2 := by
    have := Prod.Lex.toLex_le_toLex.mp
      (List.pairwise_iff_getElem.mp hsorted t (t + 1) (by omega) ht (by omega))
    omega
  obtain ⟨μ, P, Q, -, hPQ, -⟩ := exists_rskList_eq_ssytRows ((twoLineArray A).take t)
    (hsorted.sublist (List.take_sublist _ _))
  rw [rskList_take_succ_fst _ t (by omega), hPQ]
  exact lastCell_snd_lt_rowInsert _ (isSSYTRows_ssytRows P) 0 _ _ hle

/-- **Theorem 7.11.5** (p. 319), the RSK bijection. RSK sends every `ℕ`-matrix of finite support
to a pair `(P, Q)` of semistandard Young tableaux of the same shape, and every such pair comes
from exactly one `ℕ`-matrix. -/
@[enumerative_combinatorics "thm_7_11_5a"]
theorem rsk_bijective :
    (∀ A : ℕ × ℕ →₀ ℕ, ∃ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ),
      rsk A = (ssytRows P, ssytRows Q)) ∧
    ∀ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ),
      ∃! A : ℕ × ℕ →₀ ℕ, rsk A = (ssytRows P, ssytRows Q) := by
  refine ⟨fun A => ?_, fun μ P Q => ?_⟩
  · obtain ⟨μ, P, Q, -, h, -⟩ := exists_rskList_eq_ssytRows _ (twoLineArray_spec.1 A).1
    exact ⟨μ, P, Q, h⟩
  · obtain ⟨w, hw, hrsk⟩ := exists_rskList_eq _ μ P Q rfl
    obtain ⟨A, hA, -⟩ := twoLineArray_spec.2 w hw
    have hAr : rsk A = (ssytRows P, ssytRows Q) := by rw [rsk, hA, hrsk]
    refine ⟨A, hAr, fun B hB => ?_⟩
    have h : twoLineArray B = twoLineArray A :=
      rskList_inj (twoLineArray_spec.1 B).1 (twoLineArray_spec.1 A).1
        (hB.trans hAr.symm)
    ext p
    rw [← (twoLineArray_spec.1 B).2 p, ← (twoLineArray_spec.1 A).2 p, h]

/-- **Theorem 7.11.5**, (7.41) and (7.42) (p. 319). If `A ↦ (P, Q)` under RSK, then `j` occurs in
`P` exactly `∑_i a_{ij}` times and `i` occurs in `Q` exactly `∑_j a_{ij}` times:
`type(P) = col(A)` and `type(Q) = row(A)`. -/
@[enumerative_combinatorics "thm_7_11_5b"]
theorem tabContent_of_rsk_eq (A : ℕ × ℕ →₀ ℕ) {μ : YoungDiagram}
    (P Q : SemistandardYoungTableau μ) (h : rsk A = (ssytRows P, ssytRows Q)) :
    (∀ j, tabContent P j = colSums A j) ∧ ∀ i, tabContent Q i = rowSums A i := by
  obtain ⟨h₁, h₂⟩ := perm_flatten_rskList (twoLineArray A)
  have hP : (rskList (twoLineArray A)).1 = ssytRows P := congrArg Prod.fst h
  have hQ : (rskList (twoLineArray A)).2 = ssytRows Q := congrArg Prod.snd h
  rw [hP] at h₁
  rw [hQ] at h₂
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [← count_flatten_ssytRows, h₁.count_eq, (count_map_twoLineArray A j).1]
  · rw [← count_flatten_ssytRows, h₂.count_eq, (count_map_twoLineArray A i).2]

/-- RSK on permutations (p. 321). RSK sends the permutation matrix of `w ∈ 𝔖_n` to a pair of
standard Young tableaux of the same shape `λ ⊢ n`, and every such pair comes from exactly one
`w ∈ 𝔖_n`. -/
@[enumerative_combinatorics "thm_7_11_p321_rsk_perm"]
theorem rsk_permNatMatrix (n : ℕ) :
    (∀ w : Equiv.Perm (Fin n), ∃ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ),
      μ.cells.card = n ∧ IsStandardTableau P ∧ IsStandardTableau Q ∧
        rsk (permNatMatrix w) = (ssytRows P, ssytRows Q)) ∧
    ∀ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ), μ.cells.card = n →
      IsStandardTableau P → IsStandardTableau Q →
        ∃! w : Equiv.Perm (Fin n), rsk (permNatMatrix w) = (ssytRows P, ssytRows Q) := by
  refine ⟨fun w => ?_, fun μ P Q hμ hP hQ => ?_⟩
  · obtain ⟨μ, P, Q, hcard, h, -⟩ :=
      exists_rskList_eq_ssytRows _ (twoLineArray_spec.1 (permNatMatrix w)).1
    rw [length_twoLineArray_permNatMatrix] at hcard
    obtain ⟨hPc, hQc⟩ := tabContent_of_rsk_eq (permNatMatrix w) P Q h
    refine ⟨μ, P, Q, hcard, fun k => ?_, fun k => ?_, h⟩
    · rw [hPc, colSums_permNatMatrix, hcard]
    · rw [hQc, rowSums_permNatMatrix, hcard]
  · obtain ⟨A, hA, hAu⟩ := rsk_bijective.2 μ P Q
    obtain ⟨hPc, hQc⟩ := tabContent_of_rsk_eq A P Q hA
    have hr : rowSums A = onesExp n := Finsupp.ext fun i => by rw [← hQc, hQ i, hμ]
    have hc : colSums A = onesExp n := Finsupp.ext fun j => by rw [← hPc, hP j, hμ]
    obtain ⟨w, rfl⟩ := exists_permNatMatrix_eq n A hr hc
    exact ⟨w, hA, fun w' hw' => permNatMatrix_injective (hAu _ hw')⟩

/-- **Lemma 7.11.6** (pp. 321-322), standardization commutes with RSK. Let `w = w_A` have
bottom line `j_0, …, j_{n-1}` and top line `i_0, …, i_{n-1}`, and let `w̃_A ↦ (P̃, Q̃)` under
RSK. Replacing each entry `j̃_k` of `P̃` by `j_k` and each entry `k` of `Q̃` by `i_k` gives the
RSK pair of `w_A`. -/
@[enumerative_combinatorics "lem_7_11_6"]
theorem rskList_twoLineArray_eq_relabel (A : ℕ × ℕ →₀ ℕ) :
    rskList (twoLineArray A) =
      ((rskList (standardize (twoLineArray A))).1.map (List.map fun v =>
          ((twoLineArray A).map Prod.snd).getD
            ((stdWord ((twoLineArray A).map Prod.snd)).idxOf v) 0),
        (rskList (standardize (twoLineArray A))).2.map (List.map fun k =>
          ((twoLineArray A).map Prod.fst).getD k 0)) :=
  rskList_eq_relabel (twoLineArray A)

end EnumerativeCombinatorics
