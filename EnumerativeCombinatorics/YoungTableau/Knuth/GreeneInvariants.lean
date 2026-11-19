/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.GreeneTheorem
public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.Schensted

/-!
# Greene invariants of permutations (Appendix 1, Section A1.1)

Consequences of Greene's theorem (Theorem A1.1.1, which is Chapter 7's Theorems 7.23.13 and
7.23.17) in Section A1.1, "Knuth Equivalence and Greene's Theorem", of Appendix 1 to Chapter 7 of
Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 413-417: the shape of a
permutation is determined by its Greene invariants (p. 414), the Greene invariants define
conjugate partitions (Corollary A1.1.2), Knuth equivalent words have the same invariants `D_k`
(proof of Lemma A1.1.7, p. 416), and a permutation and the reading word of its insertion tableau
have the same Greene invariants (Corollary A1.1.9).

## Conventions

* A permutation `w ∈ 𝔖_n` is an `Equiv.Perm (Fin n)`, the word `w 0, …, w (n - 1)` with values
  `0, …, n - 1` (the book's `w_1 ⋯ w_n` with values `1, …, n`).
* The book's `I_k(w)` and `D_k(w)` are `maxIncUnionLength ⇑w k` and `maxDecUnionLength ⇑w k`;
  for a word `u : List ℕ` they are `maxIncUnionLength u.get k` and `maxDecUnionLength u.get k`.
* `sh(w)` is `rskShape w`; the book's `λ_i` is `(rskShape w).rowLen (i - 1)` and `λ'_j` is
  `(rskShape w).colLen (j - 1)` (rows and columns are `0`-indexed).
* The insertion tableau `P` of `w` is the row list `(rsk (permNatMatrix w)).1` (top row first),
  and `reading(P)` is Chapter 7's `readingWord (rsk (permNatMatrix w)).1`.

## Knuth invariance of the Greene invariants `D_k`

Knuth equivalent words have the same largest union of `k` decreasing subsequences (proof of
Lemma A1.1.7, p. 416, of Stanley, *Enumerative Combinatorics* Vol. 2), a permutation and the
reading word of its insertion tableau have the same Greene invariants (Corollary A1.1.9), and the
invariants `I_k`, `D_k` of a permutation are unchanged by a Knuth transformation (Lemma A1.1.7).

## The shape of a permutation is determined by its Greene invariants

The claim after Theorem A1.1.1 (p. 414) and Corollary A1.1.2 of Stanley, *Enumerative
Combinatorics* Vol. 2: the shape `sh(w)` is determined by the invariants `I_k(w)` (or by the
`D_k(w)`), and the successive differences of these invariants are the row and column lengths of
`sh(w)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

section Transport

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ}

/-- `maxDecUnionLength` does not see a reindexing of the positions along an equality of
lengths. -/
theorem maxDecUnionLength_comp_cast {m' : ℕ} (h : m = m') (v : Fin m' → α) (k : ℕ) :
    maxDecUnionLength (v ∘ Fin.cast h) k = maxDecUnionLength v k := by
  subst h
  rfl

/-- Composing a word with a strictly monotone map of the letters does not change
`maxDecUnionLength`. -/
theorem maxDecUnionLength_comp_strictMono {g : α → β} (hg : StrictMono g) (w : Fin m → α)
    (k : ℕ) : maxDecUnionLength (g ∘ w) k = maxDecUnionLength w k := by
  have key : ∀ s : Set (Fin m), StrictAntiOn (g ∘ w) s ↔ StrictAntiOn w s := fun s =>
    ⟨fun h _ ha _ hb hab => hg.lt_iff_lt.1 (h ha hb hab), fun h _ ha _ hb hab => hg (h ha hb hab)⟩
  unfold maxDecUnionLength
  simp only [key]

/-- The largest union of `k` decreasing subsequences of a word is that of `k` increasing
subsequences of the reversed word. -/
theorem maxDecUnionLength_get_eq_reverse (u : List ℕ) (k : ℕ) :
    maxDecUnionLength u.get k = maxIncUnionLength u.reverse.get k := by
  have h : u.reverse.get = (u.get ∘ Fin.rev) ∘ Fin.cast u.length_reverse := by
    funext i
    simp only [List.get_eq_getElem, List.getElem_reverse, Function.comp_apply, Fin.val_rev,
      Fin.val_cast]
    congr 1
    omega
  rw [h, maxIncUnionLength_comp_cast, maxIncUnionLength_comp_rev]

/-- The one-line word of a permutation has the same invariants `D_k` as the permutation. -/
theorem maxDecUnionLength_get_ofFn_perm {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    maxDecUnionLength (List.ofFn fun j => ((w j : Fin n) : ℕ)).get k =
      maxDecUnionLength ⇑w k := by
  have h : (List.ofFn fun j => ((w j : Fin n) : ℕ)).get =
      (Fin.val ∘ ⇑w) ∘ Fin.cast List.length_ofFn := by
    funext i
    simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
    rfl
  rw [h, maxDecUnionLength_comp_cast, maxDecUnionLength_comp_strictMono Fin.val_strictMono]

end Transport

/-- The `D_k` half of Lemma A1.1.7 for words (p. 416): Knuth equivalent words have the same
largest size of a union of `k` decreasing subsequences, for every `k`. (The `I_k` half is
Chapter 7's `KnuthEquiv.maxIncUnionLength_eq`; the book passes from `I_k` to `D_k` by reversing
the words.) -/
@[enumerative_combinatorics "lem_7A1_1_p416_knuthEquiv_maxDecUnionLength"]
theorem KnuthEquiv.maxDecUnionLength_eq {u v : List ℕ} (h : KnuthEquiv u v) (k : ℕ) :
    maxDecUnionLength u.get k = maxDecUnionLength v.get k := by
  rw [maxDecUnionLength_get_eq_reverse, maxDecUnionLength_get_eq_reverse]
  exact h.reverse.maxIncUnionLength_eq k

/-- Corollary A1.1.9 (p. 417): let `P` be the insertion tableau of `w ∈ 𝔖_n`. Then the
permutations `w` and `reading(P)` have the same values of the parameters `I_k` and `D_k`, for all
`k`. (`P` is the row list `(rsk (permNatMatrix w)).1`; its entries are `0, …, n - 1`, the book's
`1, …, n`.) -/
@[enumerative_combinatorics "cor_7A1_1_9"]
theorem maxIncUnionLength_readingWord_rsk_fst {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    maxIncUnionLength (readingWord (rsk (permNatMatrix w)).1).get k =
        maxIncUnionLength (⇑w) k ∧
      maxDecUnionLength (readingWord (rsk (permNatMatrix w)).1).get k =
        maxDecUnionLength (⇑w) k := by
  have h := knuthEquiv_readingWord_insertWord (nodup_ofFn_perm w)
  rw [← rsk_permNatMatrix_fst] at h
  exact ⟨(h.maxIncUnionLength_eq k).symm.trans (maxIncUnionLength_get_ofFn_perm w k),
    (KnuthEquiv.maxDecUnionLength_eq h k).symm.trans (maxDecUnionLength_get_ofFn_perm w k)⟩

/-- A Young diagram is determined by the partial sums of its row lengths. -/
theorem youngDiagram_eq_of_sum_rowLen {μ ν : YoungDiagram}
    (h : ∀ k, 1 ≤ k → ∑ r ∈ range k, μ.rowLen r = ∑ r ∈ range k, ν.rowLen r) : μ = ν := by
  have hs : ∀ k, ∑ r ∈ range k, μ.rowLen r = ∑ r ∈ range k, ν.rowLen r := by
    rintro (_ | k)
    · simp
    · exact h _ (Nat.succ_pos k)
  have hr : ∀ r, μ.rowLen r = ν.rowLen r := fun r => by
    have := hs (r + 1)
    rw [sum_range_succ, sum_range_succ, hs r] at this
    omega
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hr]

/-- A Young diagram is determined by the partial sums of its column lengths. -/
theorem youngDiagram_eq_of_sum_colLen {μ ν : YoungDiagram}
    (h : ∀ k, 1 ≤ k → ∑ r ∈ range k, μ.colLen r = ∑ r ∈ range k, ν.colLen r) : μ = ν := by
  have hs : ∀ k, ∑ r ∈ range k, μ.colLen r = ∑ r ∈ range k, ν.colLen r := by
    rintro (_ | k)
    · simp
    · exact h _ (Nat.succ_pos k)
  have hc : ∀ r, μ.colLen r = ν.colLen r := fun r => by
    have := hs (r + 1)
    rw [sum_range_succ, sum_range_succ, hs r] at this
    omega
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hc]

/-- `I_0(w) = 0`: a union of no subsequences is empty. -/
theorem maxIncUnionLength_zero {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) :
    maxIncUnionLength w 0 = 0 := by
  rw [maxIncUnionLength, ← Nat.le_zero]
  refine Finset.sup_le fun s hs => ?_
  obtain ⟨f, -, rfl⟩ := (mem_filter.1 hs).2
  simp

/-- `D_0(w) = 0`: a union of no subsequences is empty. -/
theorem maxDecUnionLength_zero {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) :
    maxDecUnionLength w 0 = 0 := by
  rw [maxDecUnionLength, ← Nat.le_zero]
  refine Finset.sup_le fun s hs => ?_
  obtain ⟨f, -, rfl⟩ := (mem_filter.1 hs).2
  simp

/-- Greene's theorem for rows, for every `k` (`k = 0` included). -/
theorem sum_rowLen_rskShape_eq_maxIncUnionLength' {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    ∑ r ∈ range k, (rskShape w).rowLen r = maxIncUnionLength (⇑w) k := by
  rcases k with _ | k
  · simp [maxIncUnionLength_zero]
  · exact sum_rowLen_rskShape_eq_maxIncUnionLength w _ (Nat.succ_pos k)

/-- Greene's theorem for columns, for every `k` (`k = 0` included). -/
theorem sum_colLen_rskShape_eq_maxDecUnionLength' {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    ∑ r ∈ range k, (rskShape w).colLen r = maxDecUnionLength (⇑w) k := by
  rcases k with _ | k
  · simp [maxDecUnionLength_zero]
  · exact sum_colLen_rskShape_eq_maxDecUnionLength w _ (Nat.succ_pos k)

/-- The claim after Theorem A1.1.1 (p. 414): two permutations, possibly of different sizes, have
the same shape `sh(u) = sh(v)` if and only if `I_k(u) = I_k(v)` for all `k ≥ 1`, and if and only
if `D_l(u) = D_l(v)` for all `l ≥ 1`. -/
@[enumerative_combinatorics "lem_7A1_1_p414_shape_eq_iff"]
theorem rskShape_eq_iff {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    (rskShape u = rskShape v ↔
        ∀ k, 1 ≤ k → maxIncUnionLength (⇑u) k = maxIncUnionLength (⇑v) k) ∧
      (rskShape u = rskShape v ↔
        ∀ l, 1 ≤ l → maxDecUnionLength (⇑u) l = maxDecUnionLength (⇑v) l) := by
  simp only [← sum_rowLen_rskShape_eq_maxIncUnionLength',
    ← sum_colLen_rskShape_eq_maxDecUnionLength']
  refine ⟨⟨?_, youngDiagram_eq_of_sum_rowLen⟩, ⟨?_, youngDiagram_eq_of_sum_colLen⟩⟩ <;>
    rintro h _ _ <;> rw [h]

/-- Corollary A1.1.2 (p. 414): for any permutation `w`, the sequences
`(I_1, I_2 - I_1, I_3 - I_2, …)` and `(D_1, D_2 - D_1, D_3 - D_2, …)` define conjugate
partitions: there is a Young diagram `μ` whose row `k` (`0`-indexed, the book's part `k + 1`) has
length `I_{k+1} - I_k` and whose column `k` has length `D_{k+1} - D_k`. The differences are
stated additively, so that no truncated subtraction can hide a decrease; `I_0 = D_0 = 0` makes
the first terms `I_1` and `D_1`. -/
@[enumerative_combinatorics "cor_7A1_1_2"]
theorem exists_youngDiagram_maxIncUnionLength_succ {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ∃ μ : YoungDiagram, ∀ k : ℕ,
      maxIncUnionLength (⇑w) k + μ.rowLen k = maxIncUnionLength (⇑w) (k + 1) ∧
        maxDecUnionLength (⇑w) k + μ.colLen k = maxDecUnionLength (⇑w) (k + 1) := by
  refine ⟨rskShape w, fun k => ?_⟩
  simp only [← sum_rowLen_rskShape_eq_maxIncUnionLength',
    ← sum_colLen_rskShape_eq_maxDecUnionLength', sum_range_succ, and_self]

end

end EnumerativeCombinatorics
