/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.Evacuation.PermSharp
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.SymmetricFunction.SumSchurFun
public import EnumerativeCombinatorics.YoungTableau.RSK.Symmetry
public import EnumerativeCombinatorics.YoungTableau.Evacuation.DeltaOperator
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Relabel

/-!
# `w^♯ →RSK (evac(P), evac(Q))` and the recording tableau of `w w_0`

Theorem A1.2.10 and the recording half of Corollary A1.2.11 of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999), Appendix 1 to Chapter 7, Section A1.2, "Jeu de Taquin"
(by S. Fomin), pp. 427-429.

If `w →RSK (P, Q)`, then the cells of the insertion tableau `P^♯` of `w^♯` holding an entry `< j`
are the cells of the insertion tableau of the letters `≥ n - j` of `w`, reversed and complemented.
Reversing and complementing a word does not change its Greene invariants, so by Greene's theorem
these are the cells of the insertion tableau of the letters `≥ n - j` of `w`, that is, of the
rectification of the entries `≥ n - j` of `P`, which are the cells of `Δ^{n-j}(P)`, the cells of
`evac(P)` holding an entry `< j`. A standard tableau is determined by these sets, so
`P^♯ = evac(P)`; the recording tableaux follow from `w⁻¹ →RSK (Q, P)`.

## Main results

* `maxIncUnionLength_reverse_map`: reversing and complementing a word does not change
  its Greene invariants.
* `ofRows_transpose`: the filling of the transpose of a tableau with distinct entries is
  the transpose of its filling.
* `ofRows_rsk_permSharp_fst`: the insertion tableau of `w^♯` is `evac(P)`.
* `rsk_permSharp`: Theorem A1.2.10.
* `rsk_mul_revPerm_snd`: Corollary A1.2.11, recording half.

## Implementation notes

The book reads the shapes of the partial tableaux of `P^♯` off Theorem A1.1.1; here they are
obtained from Chapter 7's form of Greene's theorem for words with distinct letters
(`maxIncUnionLength_readingWord` and `KnuthEquiv.maxIncUnionLength_eq`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### Greene invariants of a reversed and complemented word -/

/-- Reversing a word with letters `< n` and replacing each letter `x` by `n - 1 - x` does not
change its Greene invariants. -/
theorem maxIncUnionLength_reverse_map {x : List ℕ} {n : ℕ} (hx : ∀ a ∈ x, a < n) (k : ℕ) :
    maxIncUnionLength ((x.map fun a => n - 1 - a).reverse).get k = maxIncUnionLength x.get k := by
  set y := (x.map fun a => n - 1 - a).reverse with hydef
  have hlen : y.length = x.length := by simp [y]
  let e : Fin y.length ≃ Fin x.length := (finCongr hlen).trans Fin.revPerm
  have he : ∀ i j, e i < e j ↔ j < i := fun i j => by
    change (Fin.cast hlen i).rev < (Fin.cast hlen j).rev ↔ j < i
    rw [Fin.rev_lt_rev, Fin.lt_def, Fin.lt_def, Fin.val_cast, Fin.val_cast]
  have hy : ∀ i, y.get i = n - 1 - x.get (e i) := fun i => by
    simp only [y, e, List.get_eq_getElem, List.getElem_reverse, List.getElem_map,
      Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_cast,
      List.length_map]
    congr 2
    simp only [hydef, List.length_reverse, List.length_map] at hlen ⊢
    omega
  have key : ∀ i j, y.get i < y.get j ↔ x.get (e j) < x.get (e i) := fun i j => by
    have h1 := hx _ (List.get_mem x (e i))
    have h2 := hx _ (List.get_mem x (e j))
    rw [hy, hy]
    omega
  apply le_antisymm
  · refine maxIncUnionLength_le_of_embedding e.toEmbedding (fun s hs => ?_) k
    intro a ha b hb hab
    simp only [coe_map, Equiv.coe_toEmbedding, Set.mem_image, mem_coe] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact (key b a).1 (hs hb ha ((he a b).1 hab))
  · refine maxIncUnionLength_le_of_embedding e.symm.toEmbedding (fun s hs => ?_) k
    intro a ha b hb hab
    simp only [coe_map, Equiv.coe_toEmbedding, Set.mem_image, mem_coe] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    have hba : b < a := by simpa using (he (e.symm b) (e.symm a)).2 hab
    refine (key _ _).2 ?_
    simpa using hs hb ha hba

/-! ### Row lengths of insertion tableaux -/

/-- The number of cells in the top `k` rows of the insertion tableau of a word with distinct
letters is its `k`-th Greene invariant. -/
theorem sum_length_insertWord {x : List ℕ} (hx : x.Nodup) (k : ℕ) :
    ∑ r ∈ range k, ((insertWord x).getD r []).length = maxIncUnionLength x.get k := by
  rw [← maxIncUnionLength_readingWord (isDistinctTableau_insertWord hx),
    ← KnuthEquiv.maxIncUnionLength_eq (knuthEquiv_readingWord_insertWord hx)]

/-- Words with distinct letters and the same Greene invariants have insertion tableaux with the
same cells. -/
theorem cells_ofRows_insertWord_eq {x y : List ℕ} (hx : x.Nodup) (hy : y.Nodup)
    (h : ∀ k, maxIncUnionLength x.get k = maxIncUnionLength y.get k) :
    (SkewFilling.ofRows (insertWord x)).cells = (SkewFilling.ofRows (insertWord y)).cells := by
  have hrow : ∀ r, ((insertWord x).getD r []).length = ((insertWord y).getD r []).length := by
    intro r
    have h1 := h (r + 1)
    have h0 := h r
    rw [← sum_length_insertWord hx, ← sum_length_insertWord hy] at h1 h0
    rw [sum_range_succ, sum_range_succ] at h1
    omega
  ext c
  simp only [mem_cells_ofRows, hrow]

/-! ### Insertion tableaux of permutations as fillings -/

/-- The insertion tableau of a permutation of `Fin n`, read as a filling, is a tableau of straight
shape with `n` cells and entries `0, …, n - 1`. -/
theorem ofRows_rsk_fst_spec {n : ℕ} (v : Equiv.Perm (Fin n)) :
    (SkewFilling.ofRows (rsk (permNatMatrix v)).1).IsTableau ∧
      (SkewFilling.ofRows (rsk (permNatMatrix v)).1).IsStraight ∧
      (SkewFilling.ofRows (rsk (permNatMatrix v)).1).cells.image
          (SkewFilling.ofRows (rsk (permNatMatrix v)).1).entry = range n ∧
      (SkewFilling.ofRows (rsk (permNatMatrix v)).1).cells.card = n := by
  rw [rsk_permNatMatrix_fst]
  obtain ⟨-, -, ht, hs, him⟩ := isTableau_ofRows_insertWord (nodup_ofFn_perm v)
  have hrange : (List.ofFn fun j => ((v j : Fin n) : ℕ)).toFinset = range n := by
    ext a
    simp only [List.mem_toFinset, List.mem_ofFn, mem_range]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (v j).isLt, fun ha => ⟨v⁻¹ ⟨a, ha⟩, by simp⟩⟩
  rw [hrange] at him
  refine ⟨ht, hs, him, ?_⟩
  rw [← card_image_of_injOn ht.injOn, him, card_range]

/-- The insertion tableau of a permutation, read as a filling, is a standard tableau. -/
theorem isStandard_ofRows_rsk_fst {n : ℕ} (v : Equiv.Perm (Fin n)) :
    (SkewFilling.ofRows (rsk (permNatMatrix v)).1).IsStandard := by
  obtain ⟨ht, -, him, hcard⟩ := ofRows_rsk_fst_spec v
  exact ⟨ht, by rw [hcard, him]⟩

/-! ### The insertion tableau of `w^♯` -/

/-- The letters `< j` of the reversed and complemented word are the reversed and complemented
letters `≥ n - j`. -/
theorem filter_lt_reverse_map {x : List ℕ} {n j : ℕ} (hx : ∀ a ∈ x, a < n) (hj : j ≤ n) :
    ((x.map fun a => n - 1 - a).reverse).filter (· < j) =
      (((x.filter (n - j ≤ ·)).map fun a => n - 1 - a).reverse) := by
  rw [List.filter_reverse, List.filter_map]
  congr 2
  refine List.filter_congr fun a ha => ?_
  have := hx a ha
  simp only [Function.comp_apply, decide_eq_decide]
  omega

/-- The letters of the one-line word of a permutation of `Fin n` are `< n`. -/
theorem lt_of_mem_oneLineWord {n : ℕ} (w : Equiv.Perm (Fin n)) : ∀ a ∈ oneLineWord w, a < n := by
  intro a ha
  simp only [oneLineWord, List.mem_ofFn] at ha
  obtain ⟨j, rfl⟩ := ha
  exact (w j).isLt

/-- The cells of the insertion tableau of `w^♯` holding an entry `< j` are the cells of
`Δ^{n-j}(P)`, where `P` is the insertion tableau of `w`. -/
theorem cells_restrictEntries_ofRows_rsk_permSharp_fst
    (delta_iterate_eq : ∀ {P : SkewFilling}, P.IsStandard → P.IsStraight → ∀ {k : ℕ},
      k ≤ P.cells.card →
      (delta^[k] P).cells = (rectify (P.restrictEntries k P.cells.card)).cells ∧
        ∀ x ∈ (delta^[k] P).cells,
          (delta^[k] P).entry x = (rectify (P.restrictEntries k P.cells.card)).entry x - k)
    {n : ℕ} (w : Equiv.Perm (Fin n)) {j : ℕ} (hj : j ≤ n) :
    ((SkewFilling.ofRows (rsk (permNatMatrix (permSharp w))).1).restrictEntries 0 j).cells =
      (delta^[n - j] (SkewFilling.ofRows (rsk (permNatMatrix w)).1)).cells := by
  obtain ⟨-, hPs, -, hPcard⟩ := ofRows_rsk_fst_spec w
  have hlt := lt_of_mem_oneLineWord w
  set v := (oneLineWord w).filter (n - j ≤ ·)
  have hv : v.Nodup := (nodup_ofFn_perm w).filter _
  have hvlt : ∀ a ∈ v, a < n := fun a ha => hlt a (List.mem_of_mem_filter ha)
  have hv' : ((v.map fun a => n - 1 - a).reverse).Nodup := by
    refine List.nodup_reverse.2 (List.Nodup.map_on (fun a ha b hb hab => ?_) hv)
    have := hvlt a ha
    have := hvlt b hb
    omega
  rw [← ofRows_insertWord_filter_lt, oneLineWord_permSharp,
    filter_lt_reverse_map hlt hj,
    cells_ofRows_insertWord_eq hv' hv (maxIncUnionLength_reverse_map hvlt),
    ofRows_insertWord_filter_eq_rectify w (n - j)]
  have := (delta_iterate_eq (isStandard_ofRows_rsk_fst w) hPs (k := n - j) (by omega)).1
  rw [hPcard] at this
  exact this.symm

/-- The insertion tableau of `w^♯` is the evacuation of the insertion tableau of `w`
(Theorem A1.2.10, first half). -/
theorem ofRows_rsk_permSharp_fst
    (evac_entry_lt_iff : ∀ {Q : SkewFilling}, Q.IsStandard → Q.IsStraight →
      (evac Q).IsStandard ∧ (evac Q).cells = Q.cells ∧
        ∀ j ≤ Q.cells.card, ∀ x ∈ Q.cells,
          (evac Q).entry x < j ↔ x ∈ (delta^[Q.cells.card - j] Q).cells)
    (delta_iterate_eq : ∀ {P : SkewFilling}, P.IsStandard → P.IsStraight → ∀ {k : ℕ},
      k ≤ P.cells.card →
      (delta^[k] P).cells = (rectify (P.restrictEntries k P.cells.card)).cells ∧
        ∀ x ∈ (delta^[k] P).cells,
          (delta^[k] P).entry x = (rectify (P.restrictEntries k P.cells.card)).entry x - k)
    {n : ℕ} (w : Equiv.Perm (Fin n)) :
    SkewFilling.ofRows (rsk (permNatMatrix (permSharp w))).1 =
      evac (SkewFilling.ofRows (rsk (permNatMatrix w)).1) := by
  obtain ⟨-, hPs, -, hPcard⟩ := ofRows_rsk_fst_spec w
  obtain ⟨-, -, hP'im, -⟩ := ofRows_rsk_fst_spec (permSharp w)
  have hS := fun j (hj : j ≤ n) =>
    cells_restrictEntries_ofRows_rsk_permSharp_fst delta_iterate_eq w hj
  set P := SkewFilling.ofRows (rsk (permNatMatrix w)).1
  set P' := SkewFilling.ofRows (rsk (permNatMatrix (permSharp w))).1
  obtain ⟨hEstd, hEcells, hE⟩ := evac_entry_lt_iff (isStandard_ofRows_rsk_fst w) hPs
  have hP'lt : ∀ x ∈ P'.cells, P'.entry x < n := fun x hx => by
    have : P'.entry x ∈ range n := by
      rw [← hP'im]
      exact mem_image_of_mem _ hx
    simpa using this
  have hcells : P'.cells = P.cells := by
    have h := hS n le_rfl
    rw [Nat.sub_self, Function.iterate_zero, id] at h
    rw [← h]
    ext x
    simp only [mem_restrictEntries_cells, zero_le, true_and, iff_self_and]
    exact hP'lt x
  have hentry : ∀ x ∈ P.cells, ∀ j ≤ n, P'.entry x < j ↔ (evac P).entry x < j := by
    intro x hx j hj
    have hx' : x ∈ P'.cells := hcells ▸ hx
    rw [hE j (by rwa [hPcard]) x hx, hPcard, ← hS j hj, mem_restrictEntries_cells]
    simp [hx']
  have hElt : ∀ x ∈ P.cells, (evac P).entry x < n := fun x hx => by
    have : (evac P).entry x ∈ range (evac P).cells.card := by
      rw [← hEstd.2]
      exact mem_image_of_mem _ (by rwa [hEcells])
    rw [hEcells, hPcard] at this
    simpa using this
  ext1
  · rw [hcells, hEcells]
  · funext x
    by_cases hx : x ∈ P.cells
    · have h1 := hP'lt x (by rwa [hcells])
      have h2 := hElt x hx
      have ha := (hentry x hx (P'.entry x + 1) (by omega)).1 (Nat.lt_succ_self _)
      have hb := (hentry x hx ((evac P).entry x + 1) (by omega)).2 (Nat.lt_succ_self _)
      omega
    · rw [P'.entry_eq_zero x (by rwa [hcells]), (evac P).entry_eq_zero x (by rwa [hEcells])]

/-- The recording tableau of a permutation is the insertion tableau of its inverse. -/
theorem rsk_snd_eq_rsk_inv_fst {n : ℕ} (v : Equiv.Perm (Fin n)) :
    (rsk (permNatMatrix v)).2 = (rsk (permNatMatrix v⁻¹)).1 := by
  rw [rsk_permNatMatrix_inv]
  rfl

/-- **Theorem A1.2.10** (p. 427): if `w →RSK (P, Q)`, then `w^♯ →RSK (evac(P), evac(Q))`. -/
@[enumerative_combinatorics "thm_7A1_2_10"]
theorem rsk_permSharp {n : ℕ} (w : Equiv.Perm (Fin n)) :
    SkewFilling.ofRows (rsk (permNatMatrix (permSharp w))).1 =
        evac (SkewFilling.ofRows (rsk (permNatMatrix w)).1) ∧
      SkewFilling.ofRows (rsk (permNatMatrix (permSharp w))).2 =
        evac (SkewFilling.ofRows (rsk (permNatMatrix w)).2) := by
  refine ⟨ofRows_rsk_permSharp_fst evac_entry_lt_iff delta_iterate_eq w, ?_⟩
  rw [rsk_snd_eq_rsk_inv_fst, rsk_snd_eq_rsk_inv_fst, ← permSharp_inv]
  exact ofRows_rsk_permSharp_fst evac_entry_lt_iff delta_iterate_eq w⁻¹

/-! ### Transposing a row list -/

/-- The filling of the transpose of a tableau with distinct entries is the transpose of its
filling. -/
theorem ofRows_transpose {T : List (List ℕ)} (hT : IsDistinctTableau T) :
    SkewFilling.ofRows T.transpose = (SkewFilling.ofRows T).transpose := by
  have hL : (T.map List.length).Pairwise (· ≥ ·) := hT.2.2.1
  have hcell : ∀ i k, k < (T.transpose.getD i []).length ↔ i < (T.getD k []).length := by
    intro i k
    rw [length_getD_transpose, lt_countP_iff_lt_getD_of_pairwise_ge hL,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases T[k]? <;> rfl
  ext1
  · ext ⟨i, k⟩
    simp only [mem_cells_ofRows, SkewFilling.transpose, mem_map_equiv,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, hcell]
  · funext c
    simp only [entry_ofRows, SkewFilling.transpose, Prod.fst_swap, Prod.snd_swap]
    rw [getD_transpose, List.getD_eq_getElem?_getD, getElem?_filterMap_getElem? hL,
      ← List.getD_eq_getElem?_getD]

/-! ### Reversing a permutation (Corollary A1.2.11) -/

/-- **Corollary A1.2.11**, recording half (pp. 428-429): if `w = w_1 ⋯ w_n →RSK (P, Q)`, then the
recording tableau of `w w_0 = w_n ⋯ w_1` is `evac(Q)ᵗ`. (The insertion half, `Pᵗ`, is
Theorem 7.23.16, `rsk_permNatMatrix_mul_revPerm_fst`.) -/
@[enumerative_combinatorics "cor_7A1_2_11b"]
theorem rsk_mul_revPerm_snd {n : ℕ} (w : Equiv.Perm (Fin n)) :
    SkewFilling.ofRows (rsk (permNatMatrix (w * Fin.revPerm))).2 =
      (evac (SkewFilling.ofRows (rsk (permNatMatrix w)).2)).transpose := by
  have h2 : (w * Fin.revPerm)⁻¹ = permSharp w⁻¹ * Fin.revPerm := by
    ext k
    simp [permSharp, Equiv.Perm.inv_def]
  rw [rsk_snd_eq_rsk_inv_fst, h2, rsk_permNatMatrix_mul_revPerm_fst,
    ofRows_transpose (isDistinctTableau_rsk_permNatMatrix_fst _),
    ofRows_rsk_permSharp_fst evac_entry_lt_iff delta_iterate_eq, rsk_snd_eq_rsk_inv_fst]

end

end EnumerativeCombinatorics
