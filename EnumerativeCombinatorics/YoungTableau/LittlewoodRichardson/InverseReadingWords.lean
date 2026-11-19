/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.JeuDeTaquinRule
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.JdtGrowthCount
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.DescentSet
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Rectify
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows
public import EnumerativeCombinatorics.YoungTableau.Knuth.KnuthEquivalence
public import EnumerativeCombinatorics.YoungTableau.Knuth.KnuthReadingWord
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.RSKDescent
public import EnumerativeCombinatorics.YoungTableau.Schensted
public import EnumerativeCombinatorics.SymmetricFunction.Schur.LittlewoodRichardsonCoeff
public import EnumerativeCombinatorics.SymmetricGroupCharacter.PowerSumExpansion
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf

/-!
# Reading words of skew standard tableaux and inverse permutations

Section A1.3 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 435: Theorem A1.3.9 (Kerov; Garsia-Remmel), the intertwining number
`⟨s_θ, s_σ⟩` of two skew shapes `θ = λ/μ` and `σ = κ/ρ` is the number of pairs `(P, Q)` of
standard tableaux of shapes `θ` and `σ` whose reverse reading words are permutations inverse to
each other, together with its two helper lemmas.

The words of the standard tableaux of `θ`, read along the cells in the reading order (or against
it), are closed under equal recording tableaux: equal recording tableaux `B(u) = B(v)` make `u⁻¹`
and `v⁻¹` Knuth equivalent, a Knuth move of `x` exchanges two consecutive values `i, i + 1` of
`x⁻¹` with `i - 1` or `i + 2` standing between them (a dual Knuth move), and exchanging the entries
`i`, `i + 1` of a standard tableau in that situation gives a standard tableau. Since a value
strictly between two others in the reading order is also strictly between them in the reverse
order, the same argument applies to reverse reading words, and no evacuation is needed. The
standard tableaux of `θ` whose reading word has insertion tableau `U` are counted by `c^λ_{μν}`
(Theorem A1.3.1); for reverse reading words the insertion tableau is transposed
(Theorem 7.23.16). Counting the permutations `w` with `w` and `w⁻¹` reverse reading words through
RSK and comparing with `⟨s_θ, s_σ⟩ = ∑_ν c^θ_ν c^σ_ν` ((7.64) and orthonormality) gives the
theorem.

Cells are `0`-indexed `(row, column)` pairs, row `0` on top, and tableau entries, letters and
positions are `0, 1, …`, the book's `1, 2, …` shifted by one.

## Main results

* `EnumerativeCombinatorics.exists_readingWord_eq_oneLineWord_of_rsk_snd_eq`: the
  reading words of the standard tableaux of a skew shape are closed under equal recording
  tableaux.
* `EnumerativeCombinatorics.lrCoeff_eq_card_insertWord_readingWord`: `c^λ_{μν}` counts
  the standard tableaux of shape `λ/μ` whose reading word has a given insertion tableau of
  shape `ν`.
* `EnumerativeCombinatorics.hallInner_skewSchurFun_eq_card_inverseWords`:
  Theorem A1.3.9.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]

## Variations of the Littlewood-Richardson rule

Section A1.3 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), pp. 434-437: two combinatorial descriptions of the intertwining numbers
`⟨s_θ, s_σ⟩` of two skew shapes (Theorems A1.3.8 and A1.3.9), and the Berenstein-Zelevinsky
description of the Littlewood-Richardson coefficients (Theorem A1.3.11). The book states all three
without proof.

Cells are `0`-indexed `(row, column)` pairs, row `0` on top, and tableau entries `0, 1, …` stand
for the book's `1, 2, …`.

The tagged statements of this group are stated in the files that prove them: this file,
`EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.IntertwiningBijection`,
`EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.BZPattern`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

variable {lam mu kap rho : YoungDiagram}

/-! ### Standard tableaux of skew shape -/

/-- A cell weakly between two cells of `λ/μ` (componentwise) is a cell of `λ/μ`. -/
theorem mem_sdiff_of_le_of_le {a b c : ℕ × ℕ} (ha : a ∈ lam.cells \ mu.cells)
    (hc : c ∈ lam.cells \ mu.cells) (hab : a ≤ b) (hbc : b ≤ c) : b ∈ lam.cells \ mu.cells := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at ha hc ⊢
  exact ⟨lam.up_left_mem hbc.1 hbc.2 hc.1, fun hb => ha.2 (mu.up_left_mem hab.1 hab.2 hb)⟩

/-- The rows of a standard tableau strictly increase. -/
theorem entry_lt_of_row (T : SkewStandardYoungTableau lam mu) {i j₁ j₂ : ℕ} (hj : j₁ < j₂)
    (h₁ : (i, j₁) ∈ lam.cells \ mu.cells) (h₂ : (i, j₂) ∈ lam.cells \ mu.cells) :
    T.1 i j₁ < T.1 i j₂ := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells] at h₁ h₂
  refine lt_of_le_of_ne (T.1.row_weak' hj h₂.1 h₁.2) fun h => ?_
  have := eq_of_entry_eq T (c := (i, j₁)) (d := (i, j₂)) (by simpa using h₁) (by simpa using h₂) h
  simp only [Prod.mk.injEq, true_and] at this
  omega

/-- The rows of a standard tableau weakly increase. -/
theorem entry_le_of_row (T : SkewStandardYoungTableau lam mu) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (h₁ : (i, j₁) ∈ lam.cells \ mu.cells) (h₂ : (i, j₂) ∈ lam.cells \ mu.cells) :
    T.1 i j₁ ≤ T.1 i j₂ := by
  rcases hj.lt_or_eq with hj | rfl
  exacts [(entry_lt_of_row T hj h₁ h₂).le, le_rfl]

/-- The columns of a standard tableau strictly increase. -/
theorem entry_lt_of_col (T : SkewStandardYoungTableau lam mu) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (h₁ : (i₁, j) ∈ lam.cells \ mu.cells) (h₂ : (i₂, j) ∈ lam.cells \ mu.cells) :
    T.1 i₁ j < T.1 i₂ j := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells] at h₁ h₂
  exact T.1.col_strict' hi h₂.1 h₁.2

/-! ### One dual Knuth move -/

/-- If the entries `p` and `p + 1` of a standard tableau sit in the cells `(r, c)` and
`(r + 1, c)`, then no cell `(r + 1, z)` with `c < z` holds `p - 1` or `p + 2`. -/
theorem not_entry_of_lt_of_below (T : SkewStandardYoungTableau lam mu) {p r c z : ℕ}
    (hP : (r, c) ∈ lam.cells \ mu.cells) (hQ : (r + 1, c) ∈ lam.cells \ mu.cells)
    (hZ : (r + 1, z) ∈ lam.cells \ mu.cells) (hTP : T.1 r c = p) (hTQ : T.1 (r + 1) c = p + 1)
    (hTZ : T.1 (r + 1) z = p + 2 ∨ T.1 (r + 1) z + 1 = p) (hz : c < z) : False := by
  have hZQ := entry_lt_of_row T hz hQ hZ
  have hTZ' : T.1 (r + 1) z = p + 2 := by omega
  have hm₁ : (r + 1, c + 1) ∈ lam.cells \ mu.cells :=
    mem_sdiff_of_le_of_le hQ hZ (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
      (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
  have h₁ := entry_lt_of_row T (by omega : c < c + 1) hQ hm₁
  have h₂ := entry_le_of_row T (by omega : c + 1 ≤ z) hm₁ hZ
  have hm₂ : (r, c + 1) ∈ lam.cells \ mu.cells :=
    mem_sdiff_of_le_of_le hP hm₁ (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
      (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
  have h₃ := entry_lt_of_row T (by omega : c < c + 1) hP hm₂
  have h₄ := entry_lt_of_col T (by omega : r < r + 1) hm₂ hm₁
  have h₅ := eq_of_entry_eq T (c := (r, c + 1)) (d := (r + 1, c)) hm₂ hQ (by
    simp only
    omega)
  simp at h₅

/-- If the entries `p` and `p + 1` of a standard tableau sit in the cells `(r, c)` and
`(r + 1, c)`, then no cell `(r, z)` with `z < c` holds `p - 1` or `p + 2`. -/
theorem not_entry_of_lt_of_above (T : SkewStandardYoungTableau lam mu) {p r c z : ℕ}
    (hP : (r, c) ∈ lam.cells \ mu.cells) (hQ : (r + 1, c) ∈ lam.cells \ mu.cells)
    (hZ : (r, z) ∈ lam.cells \ mu.cells) (hTP : T.1 r c = p) (hTQ : T.1 (r + 1) c = p + 1)
    (hTZ : T.1 r z = p + 2 ∨ T.1 r z + 1 = p) (hz : z < c) : False := by
  have hZP := entry_lt_of_row T hz hZ hP
  have hm₁ : (r, c - 1) ∈ lam.cells \ mu.cells :=
    mem_sdiff_of_le_of_le hZ hP (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
      (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
  have h₁ := entry_le_of_row T (by omega : z ≤ c - 1) hZ hm₁
  have h₂ := entry_lt_of_row T (by omega : c - 1 < c) hm₁ hP
  have hm₂ : (r + 1, c - 1) ∈ lam.cells \ mu.cells :=
    mem_sdiff_of_le_of_le hm₁ hQ (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
      (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
  have h₃ := entry_lt_of_col T (by omega : r < r + 1) hm₁ hm₂
  have h₄ := entry_lt_of_row T (by omega : c - 1 < c) hm₂ hQ
  have h₅ := eq_of_entry_eq T (c := (r + 1, c - 1)) (d := (r, c)) hm₂ hP (by
    simp only
    omega)
  simp at h₅

/-- Step 1 of the proof of `exists_readingWord_eq_oneLineWord_of_rsk_snd_eq` (the geometric
core): if the entries `p` and `p + 1` of a standard tableau sit in cells `P` and `Q` of the same
row (`P` to the left) or of the same column (`P` above), then no cell holding `p - 1` or `p + 2`
lies strictly between `P` and `Q` in the reading order. -/
theorem not_readsBetween (T : SkewStandardYoungTableau lam mu) {p : ℕ} {P Q Z : ℕ × ℕ}
    (hP : P ∈ lam.cells \ mu.cells) (hQ : Q ∈ lam.cells \ mu.cells)
    (hZ : Z ∈ lam.cells \ mu.cells) (hTP : T.1 P.1 P.2 = p) (hTQ : T.1 Q.1 Q.2 = p + 1)
    (hTZ : T.1 Z.1 Z.2 = p + 2 ∨ T.1 Z.1 Z.2 + 1 = p)
    (hPQ : (P.1 = Q.1 ∧ P.2 < Q.2) ∨ (P.2 = Q.2 ∧ P.1 < Q.1))
    (hbtw : (ReadsBefore P Z ∧ ReadsBefore Z Q) ∨ (ReadsBefore Q Z ∧ ReadsBefore Z P)) :
    False := by
  obtain ⟨r, c⟩ := P
  obtain ⟨r', c'⟩ := Q
  obtain ⟨z₁, z₂⟩ := Z
  simp only [ReadsBefore] at hPQ hbtw hTP hTQ hTZ
  rcases hPQ with ⟨rfl, hcc⟩ | ⟨rfl, hrr⟩
  · -- the same row: `Z` lies in that row, strictly between `P` and `Q`
    obtain rfl : r = z₁ := by omega
    have h₁ := entry_lt_of_row T (by omega : c < z₂) hP hZ
    have h₂ := entry_lt_of_row T (by omega : z₂ < c') hZ hQ
    omega
  · -- the same column: first `Q` is just below `P`
    obtain rfl : r' = r + 1 := by
      by_contra hne
      have hm : (r + 1, c) ∈ lam.cells \ mu.cells :=
        mem_sdiff_of_le_of_le hP hQ (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
          (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
      have h₁ := entry_lt_of_col T (by omega : r < r + 1) hP hm
      have h₂ := entry_lt_of_col T (by omega : r + 1 < r') hm hQ
      omega
    rcases hbtw with h | h
    · omega
    · rcases (by omega : (z₁ = r + 1 ∧ c < z₂) ∨ (z₁ = r ∧ z₂ < c)) with ⟨hz1, hz⟩ | ⟨hz1, hz⟩
      · -- `Z` is to the right of `Q`, so it holds `p + 2`
        rw [hz1] at hZ hTZ
        exact not_entry_of_lt_of_below T hP hQ hZ hTP hTQ hTZ hz
      · -- `Z` is to the left of `P`, so it holds `p - 1`
        rw [hz1] at hZ hTZ
        exact not_entry_of_lt_of_above T hP hQ hZ hTP hTQ hTZ hz

/-! ### Exchanging two consecutive entries -/

/-- The transposition of `p` and `p + 1` preserves `x < y` unless `(x, y) = (p, p + 1)`. -/
theorem swap_lt_swap {p x y : ℕ} (hxy : x < y) (h : ¬ (x = p ∧ y = p + 1)) :
    Equiv.swap p (p + 1) x < Equiv.swap p (p + 1) y := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The tableau `T` with its entries `p` and `p + 1` exchanged; it is semistandard as long as
`p` and `p + 1` lie neither in one row nor in one column. -/
def swapEntries (T : SkewStandardYoungTableau lam mu) (p : ℕ)
    (h : ∀ a ∈ lam.cells \ mu.cells, ∀ b ∈ lam.cells \ mu.cells, T.1 a.1 a.2 = p →
      T.1 b.1 b.2 = p + 1 → ¬ ((a.1 = b.1 ∧ a.2 < b.2) ∨ (a.2 = b.2 ∧ a.1 < b.1))) :
    SkewSemistandardYoungTableau lam mu where
  inner_le := T.1.inner_le
  entry i j := if (i, j) ∈ lam.cells \ mu.cells then Equiv.swap p (p + 1) (T.1 i j) else 0
  row_weak' := by
    intro i j₁ j₂ hj h₂ h₁
    have h₁' : (i, j₁) ∈ lam.cells \ mu.cells := by
      simpa using ⟨lam.up_left_mem le_rfl hj.le h₂, h₁⟩
    have h₂' : (i, j₂) ∈ lam.cells \ mu.cells := by
      simpa using ⟨h₂, fun h => h₁ (mu.up_left_mem le_rfl hj.le h)⟩
    rw [if_pos h₁', if_pos h₂']
    exact (swap_lt_swap (entry_lt_of_row T hj h₁' h₂') fun hp =>
      h _ h₁' _ h₂' hp.1 hp.2 (Or.inl ⟨rfl, hj⟩)).le
  col_strict' := by
    intro i₁ i₂ j hi h₂ h₁
    have h₁' : (i₁, j) ∈ lam.cells \ mu.cells := by
      simpa using ⟨lam.up_left_mem hi.le le_rfl h₂, h₁⟩
    have h₂' : (i₂, j) ∈ lam.cells \ mu.cells := by
      simpa using ⟨h₂, fun h => h₁ (mu.up_left_mem hi.le le_rfl h)⟩
    rw [if_pos h₁', if_pos h₂']
    exact swap_lt_swap (entry_lt_of_col T hi h₁' h₂') fun hp =>
      h _ h₁' _ h₂' hp.1 hp.2 (Or.inr ⟨rfl, hi⟩)
  zeros' := by
    intro i j hij
    rw [if_neg]
    rcases hij with hij | hij <;> simp [hij]

/-- On a cell of `λ/μ`, `swapEntries T p h` is `T` followed by the transposition of `p` and
`p + 1`. -/
theorem swapEntries_apply_of_mem (T : SkewStandardYoungTableau lam mu) {p : ℕ}
    (h : ∀ a ∈ lam.cells \ mu.cells, ∀ b ∈ lam.cells \ mu.cells, T.1 a.1 a.2 = p →
      T.1 b.1 b.2 = p + 1 → ¬ ((a.1 = b.1 ∧ a.2 < b.2) ∨ (a.2 = b.2 ∧ a.1 < b.1)))
    {i j : ℕ} (hij : (i, j) ∈ lam.cells \ mu.cells) :
    swapEntries T p h i j = Equiv.swap p (p + 1) (T.1 i j) :=
  if_pos hij

/-- Exchanging the entries `p` and `p + 1` of a standard tableau, when they lie neither in one row
nor in one column, gives a standard tableau. -/
theorem isSkewStandardTableau_swapEntries (T : SkewStandardYoungTableau lam mu) {p : ℕ}
    (h : ∀ a ∈ lam.cells \ mu.cells, ∀ b ∈ lam.cells \ mu.cells, T.1 a.1 a.2 = p →
      T.1 b.1 b.2 = p + 1 → ¬ ((a.1 = b.1 ∧ a.2 < b.2) ∨ (a.2 = b.2 ∧ a.1 < b.1)))
    (hp : p + 1 < (lam.cells \ mu.cells).card) :
    IsSkewStandardTableau (swapEntries T p h) := by
  intro k
  have hc : (swapEntries T p h).content k = T.1.content (Equiv.swap p (p + 1) k) := by
    unfold SkewSemistandardYoungTableau.content
    congr 1
    refine Finset.filter_congr fun c hc => ?_
    rw [swapEntries_apply_of_mem T h hc]
    exact Equiv.swap_apply_eq_iff
  rw [hc, T.2, onesExp_apply, onesExp_apply]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

/-! ### Words read along a list of cells -/

/-- The permutation `u ∈ 𝔖_N` is the word of a standard tableau of shape `λ/μ` read along the
list of cells `C` (for `C` the reading order, `u` is a reading word). -/
def IsCellWord (lam mu : YoungDiagram) (C : List (ℕ × ℕ)) {N : ℕ} (u : Equiv.Perm (Fin N)) :
    Prop :=
  ∃ T : SkewStandardYoungTableau lam mu, C.map (fun c => T.1 c.1 c.2) = oneLineWord u

/-- The one-line word of a permutation of `Fin N` has length `N`. -/
theorem length_oneLineWord {N : ℕ} (u : Equiv.Perm (Fin N)) : (oneLineWord u).length = N := by
  simp [oneLineWord]

/-- The `j`-th letter of the one-line word of `u` is `u j`. -/
theorem getElem_oneLineWord {N : ℕ} (u : Equiv.Perm (Fin N)) {j : ℕ}
    (hj : j < (oneLineWord u).length) :
    (oneLineWord u)[j] = u ⟨j, by simpa [oneLineWord] using hj⟩ := by
  simp [oneLineWord]

/-- A list without duplicates whose members are exactly the cells of `λ/μ` has length the number
of cells of `λ/μ`. -/
theorem length_eq_card_of_mem_iff {C : List (ℕ × ℕ)} (hCmem : ∀ c, c ∈ C ↔ c ∈ lam.cells \ mu.cells)
    (hnd : C.Nodup) : C.length = (lam.cells \ mu.cells).card := by
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext c
  rw [List.mem_toFinset, hCmem]

/-- Step 1 of the proof of `exists_readingWord_eq_oneLineWord_of_rsk_snd_eq`, for any list of
cells sorted in (or against) the reading order: a dual Knuth move of a word of a standard
tableau, exchanging the values `i` and `i + 1` when `i - 1` or `i + 2` stands between them, is
again a word of a standard tableau, the one with the entries `i` and `i + 1` exchanged. -/
theorem isCellWord_mul_swap {C : List (ℕ × ℕ)} (hCmem : ∀ c, c ∈ C ↔ c ∈ lam.cells \ mu.cells)
    (hC : C.Pairwise ReadsBefore ∨ C.Pairwise (flip ReadsBefore)) {N : ℕ}
    {y : Equiv.Perm (Fin N)} (hy : IsCellWord lam mu C y⁻¹) {i j k : Fin N}
    (hij : (j : ℕ) = i + 1) (hk : (k : ℕ) = i + 2 ∨ (k : ℕ) + 1 = i)
    (hbtw : (y i < y k ∧ y k < y j) ∨ (y j < y k ∧ y k < y i)) :
    IsCellWord lam mu C (y * Equiv.swap i j)⁻¹ := by
  obtain ⟨T, hT⟩ := hy
  have hlen : C.length = N := by
    simpa [length_oneLineWord] using congrArg List.length hT
  have hnd : C.Nodup := by
    rcases hC with hC | hC <;> exact hC.imp fun h hab => by
      subst hab
      rcases h with h | h <;> omega
  have hcard : (lam.cells \ mu.cells).card = N :=
    (length_eq_card_of_mem_iff hCmem hnd).symm.trans hlen
  let cell : Fin N → ℕ × ℕ := fun e => C[(y e : ℕ)]'(by omega)
  have hmem : ∀ e, cell e ∈ lam.cells \ mu.cells := fun e => (hCmem _).1 (List.getElem_mem _)
  have hent : ∀ e : Fin N, T.1 (cell e).1 (cell e).2 = e := by
    intro e
    have h := List.getElem_of_eq hT (i := (y e : ℕ)) (by simp; omega)
    simp only [List.getElem_map, getElem_oneLineWord] at h
    simp [cell, h]
  have key : ∀ a b c : Fin N, y a < y b → y b < y c →
      (ReadsBefore (cell a) (cell b) ∧ ReadsBefore (cell b) (cell c)) ∨
        (ReadsBefore (cell c) (cell b) ∧ ReadsBefore (cell b) (cell a)) := by
    intro a b c hab hbc
    rcases hC with hC | hC
    · exact Or.inl ⟨List.pairwise_iff_getElem.1 hC _ _ _ _ hab,
        List.pairwise_iff_getElem.1 hC _ _ _ _ hbc⟩
    · exact Or.inr ⟨List.pairwise_iff_getElem.1 hC _ _ _ _ hbc,
        List.pairwise_iff_getElem.1 hC _ _ _ _ hab⟩
  have hb : ∀ a ∈ lam.cells \ mu.cells, ∀ b ∈ lam.cells \ mu.cells, T.1 a.1 a.2 = i →
      T.1 b.1 b.2 = i + 1 → ¬ ((a.1 = b.1 ∧ a.2 < b.2) ∨ (a.2 = b.2 ∧ a.1 < b.1)) := by
    intro a ha b hb' hTa hTb hab
    obtain rfl : a = cell i := eq_of_entry_eq T ha (hmem i) (by rw [hTa, hent])
    obtain rfl : b = cell j := eq_of_entry_eq T hb' (hmem j) (by rw [hTb, hent, hij])
    refine not_readsBetween T (hmem i) (hmem j) (hmem k) (hent i) (by rw [hent, hij])
      (by rwa [hent]) hab ?_
    exact hbtw.elim (fun h => key i k j h.1 h.2) fun h => (key j k i h.1 h.2).symm
  refine ⟨⟨swapEntries T i hb, isSkewStandardTableau_swapEntries T hb (by omega)⟩, ?_⟩
  rw [mul_inv_rev, Equiv.swap_inv]
  calc C.map (fun c => (swapEntries T i hb) c.1 c.2)
      = (C.map fun c => T.1 c.1 c.2).map (Equiv.swap (i : ℕ) (i + 1)) := by
        rw [List.map_map]
        refine List.map_congr_left fun c hc => ?_
        exact swapEntries_apply_of_mem T hb ((hCmem c).1 hc)
    _ = oneLineWord (Equiv.swap i j * y⁻¹) := by
        rw [hT, oneLineWord, oneLineWord, List.map_ofFn]
        congr 1
        funext e
        simp only [Function.comp_apply, Equiv.Perm.coe_mul]
        rw [← hij, ← Fin.val_injective.swap_apply]

/-! ### Knuth moves of the inverse permutation (Step 2) -/

/-- If `L` is the one-line word of `y`, then the letter of `L` at position `e` is `y e`. -/
theorem getElem?_of_oneLineWord_eq {N : ℕ} {y : Equiv.Perm (Fin N)} {L : List ℕ}
    (h : oneLineWord y = L) (e : Fin N) : L[(e : ℕ)]? = some (y e : ℕ) := by
  rw [← h]
  simp [oneLineWord]

/-- Exchanging two adjacent letters of a one-line word is multiplying by a transposition on the
right. -/
theorem oneLineWord_mul_swap {N : ℕ} {y : Equiv.Perm (Fin N)} {x z : List ℕ} {s t : ℕ}
    (h : oneLineWord y = x ++ s :: t :: z) {i j : Fin N} (hi : (i : ℕ) = x.length)
    (hj : (j : ℕ) = x.length + 1) :
    oneLineWord (y * Equiv.swap i j) = x ++ t :: s :: z := by
  have hlen : N = x.length + (z.length + 2) := by
    have := congrArg List.length h
    simp only [length_oneLineWord, List.length_append, List.length_cons] at this
    omega
  apply List.ext_getElem?
  intro n
  by_cases hn : n < N
  · rw [getElem?_of_oneLineWord_eq rfl ⟨n, hn⟩, Equiv.Perm.coe_mul, Function.comp_apply,
      ← getElem?_of_oneLineWord_eq h]
    rcases lt_trichotomy n x.length with hlt | heq | hgt
    · rw [Equiv.swap_apply_of_ne_of_ne (by rw [Ne, Fin.ext_iff, hi]; simp; omega)
        (by rw [Ne, Fin.ext_iff, hj]; simp; omega)]
      simp [List.getElem?_append_left hlt]
    · have : (⟨n, hn⟩ : Fin N) = i := Fin.ext (by simp [hi, heq])
      rw [this, Equiv.swap_apply_left, hj, heq]
      simp
    · rcases (by omega : n = x.length + 1 ∨ x.length + 1 < n) with heq | hgt'
      · have : (⟨n, hn⟩ : Fin N) = j := Fin.ext (by simp [hj, heq])
        rw [this, Equiv.swap_apply_right, hi, heq]
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne (by rw [Ne, Fin.ext_iff, hi]; simp; omega)
          (by rw [Ne, Fin.ext_iff, hj]; simp; omega)]
        obtain ⟨m, rfl⟩ : ∃ m, n = x.length + (m + 2) := ⟨n - x.length - 2, by omega⟩
        simp only [List.getElem?_append_right (by omega : x.length ≤ x.length + (m + 2)),
          Nat.add_sub_cancel_left, List.getElem?_cons_succ]
  · rw [List.getElem?_eq_none (by simp [length_oneLineWord]; omega),
      List.getElem?_eq_none (by simp; omega)]

/-- One dual Knuth move, in terms of the one-line word of the inverse: if `y` has the one-line
word `X s t Z`, `y⁻¹` is a word of a standard tableau read along `C`, and the letter at
position `m = |X| - 1` or `m = |X| + 2` lies strictly between `s` and `t`, then the permutation
with the one-line word `X t s Z` also has this property. -/
theorem exists_isCellWord_of_swap {C : List (ℕ × ℕ)}
    (hCmem : ∀ c, c ∈ C ↔ c ∈ lam.cells \ mu.cells)
    (hC : C.Pairwise ReadsBefore ∨ C.Pairwise (flip ReadsBefore)) {N : ℕ}
    {y : Equiv.Perm (Fin N)} (hyC : IsCellWord lam mu C y⁻¹) {X Z : List ℕ} {s t : ℕ}
    (hy : oneLineWord y = X ++ s :: t :: Z) {m v : ℕ} (hm : m = X.length + 2 ∨ m + 1 = X.length)
    (hv : (X ++ s :: t :: Z)[m]? = some v) (hmid : (s < v ∧ v < t) ∨ (t < v ∧ v < s)) :
    ∃ y' : Equiv.Perm (Fin N), oneLineWord y' = X ++ t :: s :: Z ∧ IsCellWord lam mu C y'⁻¹ := by
  have hlen : N = X.length + (Z.length + 2) := by
    have := congrArg List.length hy
    simp only [length_oneLineWord, List.length_append, List.length_cons] at this
    omega
  have hmN : m < N := by
    have := (List.getElem?_eq_some_iff.1 hv).1
    simp only [List.length_append, List.length_cons] at this
    omega
  let i : Fin N := ⟨X.length, by omega⟩
  let j : Fin N := ⟨X.length + 1, by omega⟩
  let k : Fin N := ⟨m, hmN⟩
  have hyi : (y i : ℕ) = s :=
    Option.some.inj ((getElem?_of_oneLineWord_eq hy i).symm.trans (by simp [i]))
  have hyj : (y j : ℕ) = t :=
    Option.some.inj ((getElem?_of_oneLineWord_eq hy j).symm.trans (by simp [j]))
  have hyk : (y k : ℕ) = v := Option.some.inj ((getElem?_of_oneLineWord_eq hy k).symm.trans hv)
  refine ⟨y * Equiv.swap i j, oneLineWord_mul_swap hy rfl rfl,
    isCellWord_mul_swap hCmem hC hyC rfl (k := k) hm ?_⟩
  simpa only [Fin.lt_def, hyi, hyj, hyk] using hmid

/-- The words of standard tableaux read along `C` (as inverses of permutations) are carried along
elementary Knuth moves, in both directions. -/
theorem exists_isCellWord_iff_of_knuthMove {C : List (ℕ × ℕ)}
    (hCmem : ∀ c, c ∈ C ↔ c ∈ lam.cells \ mu.cells)
    (hC : C.Pairwise ReadsBefore ∨ C.Pairwise (flip ReadsBefore)) {N : ℕ} {l₁ l₂ : List ℕ}
    (h : KnuthMove l₁ l₂) :
    (∃ y : Equiv.Perm (Fin N), oneLineWord y = l₁ ∧ IsCellWord lam mu C y⁻¹) ↔
      ∃ y : Equiv.Perm (Fin N), oneLineWord y = l₂ ∧ IsCellWord lam mu C y⁻¹ := by
  obtain ⟨x, z, a, b, c, hab, hbc, h⟩ := h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show x ++ [b, c, a] ++ z = (x ++ [b]) ++ c :: a :: z by simp,
      show x ++ [b, a, c] ++ z = (x ++ [b]) ++ a :: c :: z by simp]
    exact ⟨fun ⟨y, hy, hyC⟩ => exists_isCellWord_of_swap hCmem hC hyC hy (m := x.length)
        (Or.inr (by simp)) (by simp) (Or.inr ⟨hab, hbc⟩),
      fun ⟨y, hy, hyC⟩ => exists_isCellWord_of_swap hCmem hC hyC hy (m := x.length)
        (Or.inr (by simp)) (by simp) (Or.inl ⟨hab, hbc⟩)⟩
  · rw [show x ++ [a, c, b] ++ z = x ++ a :: c :: (b :: z) by simp,
      show x ++ [c, a, b] ++ z = x ++ c :: a :: (b :: z) by simp]
    exact ⟨fun ⟨y, hy, hyC⟩ => exists_isCellWord_of_swap hCmem hC hyC hy (Or.inl rfl) (by simp)
        (Or.inl ⟨hab, hbc⟩),
      fun ⟨y, hy, hyC⟩ => exists_isCellWord_of_swap hCmem hC hyC hy (Or.inl rfl) (by simp)
        (Or.inr ⟨hab, hbc⟩)⟩

/-- Step 2 of the proof of `exists_readingWord_eq_oneLineWord_of_rsk_snd_eq`, for any list of
cells sorted in (or against) the reading order: the words of the standard tableaux of shape
`λ/μ` read along `C` are closed under equal recording tableaux. Equal recording tableaux
`B(u) = B(v)` make `u⁻¹` and `v⁻¹` Knuth equivalent (`rsk_permNatMatrix_inv` and
Theorem A1.1.4), and a Knuth move of `x` is a dual Knuth move of `x⁻¹`. -/
theorem isCellWord_of_rsk_snd_eq {C : List (ℕ × ℕ)}
    (hCmem : ∀ c, c ∈ C ↔ c ∈ lam.cells \ mu.cells)
    (hC : C.Pairwise ReadsBefore ∨ C.Pairwise (flip ReadsBefore)) {N : ℕ}
    {u v : Equiv.Perm (Fin N)}
    (huv : (rsk (permNatMatrix u)).2 = (rsk (permNatMatrix v)).2)
    (hu : IsCellWord lam mu C u) : IsCellWord lam mu C v := by
  have hA : (rsk (permNatMatrix u⁻¹)).1 = (rsk (permNatMatrix v⁻¹)).1 := by
    rwa [rsk_permNatMatrix_inv, rsk_permNatMatrix_inv]
  have key : ∀ l₁ l₂, KnuthEquiv l₁ l₂ →
      ((∃ y : Equiv.Perm (Fin N), oneLineWord y = l₁ ∧ IsCellWord lam mu C y⁻¹) ↔
        ∃ y : Equiv.Perm (Fin N), oneLineWord y = l₂ ∧ IsCellWord lam mu C y⁻¹) := by
    intro l₁ l₂ h
    induction h with
    | rel _ _ h => exact exists_isCellWord_iff_of_knuthMove hCmem hC h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨y, hy, hyC⟩ :=
    (key _ _ ((knuthEquiv_oneLineWord_iff u⁻¹ v⁻¹).2 hA)).1 ⟨u⁻¹, rfl, by simpa using hu⟩
  obtain rfl := oneLineWord_injective hy
  simpa using hyC

/-! ### Reading words of standard tableaux -/

/-- The reverse reading word of a tableau of shape `λ/μ` lists its entries against the reading
order of the cells of `λ/μ`. -/
theorem revReadingWord_eq_map (T : SkewSemistandardYoungTableau lam mu) :
    revReadingWord T =
      (cellsInReadingOrder (lam.cells \ mu.cells)).reverse.map fun c => T c.1 c.2 := by
  rw [revReadingWord, readingWord_ofSkewSSYT, List.map_reverse]

/-- The reading word of a standard tableau has no repeated letters. -/
theorem nodup_readingWord_ofSkewSSYT (T : SkewStandardYoungTableau lam mu) :
    (SkewFilling.ofSkewSSYT T.1).readingWord.Nodup := by
  rw [readingWord_ofSkewSSYT]
  exact (nodup_cellsInReadingOrder _).map_on fun c hc d hd h =>
    eq_of_entry_eq T (mem_cellsInReadingOrder.1 hc) (mem_cellsInReadingOrder.1 hd) h

/-- A standard tableau `T` of shape `λ/μ` is jeu de taquin equivalent to a standard Young
tableau `U` if and only if the insertion tableau of the reading word of `T` is `U`. -/
theorem jdtEquiv_iff_insertWord_readingWord_eq (T : SkewStandardYoungTableau lam mu)
    {nu : YoungDiagram} (U : StandardYoungTableau nu) :
    JdtEquiv (SkewFilling.ofSkewSSYT T.1) (SkewFilling.ofSSYT U.1) ↔
      insertWord (SkewFilling.ofSkewSSYT T.1).readingWord = ssytRows U.1 := by
  have hU := isStandard_ofSkewSSYT ((skewStandardEquivOfBot nu).symm U)
  have hUw := nodup_readingWord_ofSkewSSYT ((skewStandardEquivOfBot nu).symm U)
  rw [ofSkewSSYT_eq_ofSSYT_skewStandardEquivOfBot, Equiv.apply_symm_apply] at hU hUw
  rw [SkewFilling.readingWord_ofSSYT] at hUw
  rw [jdtEquiv_iff_knuthEquiv (isStandard_ofSkewSSYT T) hU,
    SkewFilling.readingWord_ofSSYT,
    knuthEquiv_iff_insertWord_eq (nodup_readingWord_ofSkewSSYT T) hUw,
    insertWord_readingWord (isDistinctTableau_ssytRows U)]

/-! ### Two lemmas for Theorems A1.3.8 and A1.3.9 -/

/-- The reading words of the standard tableaux of a skew shape `θ = λ/μ` are closed under equal
recording tableaux (Haiman's dual equivalence): if two permutations `u, v ∈ 𝔖_N` have the same
recording tableau `B(u) = B(v)` under RSK, and the one-line word of `u` is the reading word of a
standard tableau of shape `θ`, then so is the one-line word of `v`. Words and entries are
`0, …, N - 1`, the book's shifted by one. No hypothesis `μ ⊆ λ` or `N = |θ|` is needed: both
follow from the tableau of `u`. -/
@[enumerative_combinatorics "lem_7A1_3_p435_reading_dual_closed"]
theorem exists_readingWord_eq_oneLineWord_of_rsk_snd_eq {N : ℕ} {u v : Equiv.Perm (Fin N)}
    (huv : (rsk (permNatMatrix u)).2 = (rsk (permNatMatrix v)).2)
    (hu : ∃ T : SkewStandardYoungTableau lam mu,
      (SkewFilling.ofSkewSSYT T.1).readingWord = oneLineWord u) :
    ∃ T' : SkewStandardYoungTableau lam mu,
      (SkewFilling.ofSkewSSYT T'.1).readingWord = oneLineWord v := by
  have h : IsCellWord lam mu (cellsInReadingOrder (lam.cells \ mu.cells)) u := by
    obtain ⟨T, hT⟩ := hu
    exact ⟨T, by rw [← hT, readingWord_ofSkewSSYT]⟩
  obtain ⟨T', hT'⟩ := isCellWord_of_rsk_snd_eq (fun _ => mem_cellsInReadingOrder)
    (Or.inl (pairwise_cellsInReadingOrder _)) huv h
  exact ⟨T', by rw [readingWord_ofSkewSSYT, hT']⟩

/-- The standard tableaux of a skew shape `θ = λ/μ` counted by the insertion tableau of their
reading words: for a standard tableau `U` of shape `ν`, the number of standard tableaux `T` of
shape `λ/μ` whose reading word has insertion tableau `U` is `c^λ_{μν}`. Entries and letters are
`0, …, N - 1`, the book's shifted by one. No hypothesis `μ ⊆ λ` or `|ν| = |λ/μ|` is needed:
otherwise both sides are `0`. -/
@[enumerative_combinatorics "lem_7A1_3_p435_reading_insertion_count"]
theorem lrCoeff_eq_card_insertWord_readingWord {nu : YoungDiagram}
    (U : StandardYoungTableau nu) :
    lrCoeff lam mu nu = Nat.card {T : SkewStandardYoungTableau lam mu //
      insertWord (SkewFilling.ofSkewSSYT T.1).readingWord = ssytRows U.1} := by
  rw [lrCoeff_eq_card_jdtEquiv lam mu nu U]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun T =>
    jdtEquiv_iff_insertWord_readingWord_eq T U))

/-! ### Words of standard tableaux as permutations -/

/-- A list of `N` distinct letters `< N` is the one-line word of a permutation of `Fin N`. -/
theorem exists_oneLineWord_eq {N : ℕ} {l : List ℕ} (hl : l.Nodup) (hlen : l.length = N)
    (hlt : ∀ x ∈ l, x < N) : ∃ w : Equiv.Perm (Fin N), oneLineWord w = l := by
  subst hlen
  let f : Fin l.length → Fin l.length := fun j => ⟨l[j], hlt _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hl).1 (congrArg Fin.val h))
  refine ⟨Equiv.ofBijective f hf.bijective_of_finite, ?_⟩
  apply List.ext_getElem (by simp [length_oneLineWord])
  intro n h₁ h₂
  simp [oneLineWord, f]

/-- The word of a standard tableau of shape `λ/μ` read along a list `C` of its cells, without
repetition, is a permutation of `0, …, |λ/μ| - 1`. -/
theorem exists_map_eq_oneLineWord {C : List (ℕ × ℕ)}
    (hCmem : ∀ c, c ∈ C ↔ c ∈ lam.cells \ mu.cells) (hnd : C.Nodup) {N : ℕ}
    (hN : (lam.cells \ mu.cells).card = N) (T : SkewStandardYoungTableau lam mu) :
    ∃ w : Equiv.Perm (Fin N), C.map (fun c => T.1 c.1 c.2) = oneLineWord w := by
  subst hN
  obtain ⟨w, hw⟩ := exists_oneLineWord_eq (l := C.map fun c => T.1 c.1 c.2)
    (hnd.map_on fun c hc d hd h => eq_of_entry_eq T ((hCmem c).1 hc) ((hCmem d).1 hd) h)
    (by rw [List.length_map, length_eq_card_of_mem_iff hCmem hnd])
    (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact T.entry_lt ((hCmem c).1 hc))
  exact ⟨w, hw.symm⟩

/-- A standard tableau is determined by its word read along a list of all its cells. -/
theorem eq_of_map_eq {C : List (ℕ × ℕ)} (hCmem : ∀ c, c ∈ C ↔ c ∈ lam.cells \ mu.cells)
    {T T' : SkewStandardYoungTableau lam mu}
    (h : C.map (fun c => T.1 c.1 c.2) = C.map fun c => T'.1 c.1 c.2) : T = T' := by
  rw [List.map_inj_left] at h
  apply Subtype.ext
  apply DFunLike.coe_injective
  funext i j
  by_cases hc : (i, j) ∈ lam.cells \ mu.cells
  · exact h (i, j) ((hCmem _).2 hc)
  · have hz : (i, j) ∉ lam ∨ (i, j) ∈ mu := by
      rw [Finset.mem_sdiff, not_and_or, not_not] at hc
      simpa using hc
    exact (T.1.zeros' hz).trans (T'.1.zeros' hz).symm

/-- Counting the permutations whose one-line word is a word of a standard tableau of shape `λ/μ`
along `C`, subject to a condition on the word, is counting these tableaux. -/
theorem card_isCellWord_and {C : List (ℕ × ℕ)}
    (hCmem : ∀ c, c ∈ C ↔ c ∈ lam.cells \ mu.cells) (hnd : C.Nodup) {N : ℕ}
    (hN : (lam.cells \ mu.cells).card = N) (Q : List ℕ → Prop) :
    Nat.card {w : Equiv.Perm (Fin N) // IsCellWord lam mu C w ∧ Q (oneLineWord w)} =
      Nat.card {T : SkewStandardYoungTableau lam mu // Q (C.map fun c => T.1 c.1 c.2)} := by
  subst hN
  have hex := exists_map_eq_oneLineWord hCmem hnd rfl
  let f : {T : SkewStandardYoungTableau lam mu // Q (C.map fun c => T.1 c.1 c.2)} →
      {w : Equiv.Perm (Fin (lam.cells \ mu.cells).card) //
        IsCellWord lam mu C w ∧ Q (oneLineWord w)} := fun T =>
    ⟨(hex T.1).choose, ⟨T.1, (hex T.1).choose_spec⟩, (hex T.1).choose_spec ▸ T.2⟩
  symm
  refine Nat.card_eq_of_bijective f ⟨fun T T' h => ?_, fun w => ?_⟩
  · have h' := congrArg (fun w => oneLineWord w.1) h
    simp only [f, ← (hex _).choose_spec] at h'
    exact Subtype.ext (eq_of_map_eq hCmem h')
  · obtain ⟨w, ⟨T, hT⟩, hQ⟩ := w
    exact ⟨⟨T, hT ▸ hQ⟩, Subtype.ext (oneLineWord_injective ((hex T).choose_spec.symm.trans hT))⟩

/-- For `i < N`, the `i`-th letter of the one-line word of `w` (with default `0`) is `w i`. -/
theorem getD_oneLineWord {N : ℕ} (w : Equiv.Perm (Fin N)) {i : ℕ} (hi : i < N) :
    (oneLineWord w).getD i 0 = w ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa [length_oneLineWord] using hi), getElem_oneLineWord]

/-- Two one-line words are permutations inverse to each other exactly when the permutations
are. -/
theorem areInverseWords_oneLineWord_iff {N : ℕ} (w w' : Equiv.Perm (Fin N)) :
    AreInverseWords (oneLineWord w) (oneLineWord w') ↔ w' = w⁻¹ := by
  simp only [AreInverseWords, length_oneLineWord]
  constructor
  · rintro ⟨-, -, h⟩
    have hw : ∀ i : Fin N, w' (w i) = i := fun i => Fin.ext (by
      have := h i i.2
      rwa [getD_oneLineWord w i.2, getD_oneLineWord w' (w _).2] at this)
    exact Equiv.ext fun j => by simpa using hw (w⁻¹ j)
  · rintro rfl
    refine ⟨by simp, fun i hi => ?_, fun i hi => ?_⟩
    · rw [getD_oneLineWord w hi]
      exact (w _).2
    · rw [getD_oneLineWord w hi, getD_oneLineWord _ (w _).2]
      simp

/-! ### Counting through RSK -/

/-- A set of permutations of `Fin N` is closed under equal recording tableaux. -/
def IsRecordingClosed {N : ℕ} (W : Equiv.Perm (Fin N) → Prop) : Prop :=
  ∀ u v, (rsk (permNatMatrix u)).2 = (rsk (permNatMatrix v)).2 → W u → W v

/-- `T` is a standard Young tableau with `N` cells that is the recording tableau of a
permutation in `W`. -/
def IsRecordingOf {N : ℕ} (W : Equiv.Perm (Fin N) → Prop) (μ : YoungDiagram)
    (T : SemistandardYoungTableau μ) : Prop :=
  μ.cells.card = N ∧ IsStandardTableau T ∧
    ∃ x : Equiv.Perm (Fin N), W x ∧ (rsk (permNatMatrix x)).2 = ssytRows T

/-- For sets `W₁`, `W₂ ⊆ 𝔖_N` closed under equal recording tableaux, the permutations `w` with
`w ∈ W₁` and `w⁻¹ ∈ W₂` are counted by RSK: `B(w) ∈ B(W₁)` and `A(w) = B(w⁻¹) ∈ B(W₂)`. -/
theorem card_and_inv_eq_sum {N : ℕ} {W₁ W₂ : Equiv.Perm (Fin N) → Prop}
    (h₁ : IsRecordingClosed W₁) (h₂ : IsRecordingClosed W₂) :
    Nat.card {w : Equiv.Perm (Fin N) // W₁ w ∧ W₂ w⁻¹} =
      ∑ l : N.Partition,
        Nat.card {T : SemistandardYoungTableau (youngDiagramOf l) // IsRecordingOf W₂ _ T} *
          Nat.card {T : SemistandardYoungTableau (youngDiagramOf l) // IsRecordingOf W₁ _ T} := by
  have hr₁ : ∀ w : {w : Equiv.Perm (Fin N) // W₁ w ∧ W₂ w⁻¹},
      ∃ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ),
        (IsRecordingOf W₂ μ P ∧ IsRecordingOf W₁ μ Q) ∧
          rsk (permNatMatrix w.1) = (ssytRows P, ssytRows Q) := by
    rintro ⟨w, hw₁, hw₂⟩
    obtain ⟨μ, P, Q, hcard, hP, hQ, h⟩ := (rsk_permNatMatrix N).1 w
    refine ⟨μ, P, Q, ⟨⟨hcard, hP, w⁻¹, hw₂, ?_⟩, ⟨hcard, hQ, w, hw₁, by rw [h]⟩⟩, h⟩
    rw [rsk_permNatMatrix_inv, h]
    rfl
  have hr₂ : ∀ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ),
      (IsRecordingOf W₂ μ P ∧ IsRecordingOf W₁ μ Q) →
        ∃! w : {w : Equiv.Perm (Fin N) // W₁ w ∧ W₂ w⁻¹},
          rsk (permNatMatrix w.1) = (ssytRows P, ssytRows Q) := by
    rintro μ P Q ⟨⟨hcard, hP, x₂, hx₂, hB₂⟩, ⟨-, hQ, x₁, hx₁, hB₁⟩⟩
    obtain ⟨w, hw, huniq⟩ := (rsk_permNatMatrix N).2 μ P Q hcard hP hQ
    have hw₁ : W₁ w := h₁ x₁ w (by rw [hB₁, hw]) hx₁
    have hw₂ : W₂ w⁻¹ := h₂ x₂ w⁻¹ (by rw [hB₂, rsk_permNatMatrix_inv, hw]; rfl) hx₂
    exact ⟨⟨w, hw₁, hw₂⟩, hw, fun x hx => Subtype.ext (huniq x.1 hx)⟩
  obtain ⟨e⟩ := nonempty_equiv_tableauPairs _ _ hr₁ hr₂
  have : Finite {y : Σ μ : YoungDiagram,
      SemistandardYoungTableau μ × SemistandardYoungTableau μ //
        IsRecordingOf W₂ y.1 y.2.1 ∧ IsRecordingOf W₁ y.1 y.2.2} := Finite.of_equiv _ e
  rw [Nat.card_congr e]
  exact card_tableauPairs_eq_sum N _ _ fun μ T h => h.1

/-- For a set `W ⊆ 𝔖_N` closed under equal recording tableaux and a standard Young tableau `U` of
shape `ν ⊢ N`, the recording tableaux of shape `ν` of the permutations in `W` are as many as the
permutations in `W` with insertion tableau `U` (they are `B(w)` for these `w`). -/
theorem card_isRecordingOf_eq {N : ℕ} {W : Equiv.Perm (Fin N) → Prop}
    (hW : IsRecordingClosed W) {l : N.Partition} (U : StandardYoungTableau (youngDiagramOf l)) :
    Nat.card {T : SemistandardYoungTableau (youngDiagramOf l) // IsRecordingOf W _ T} =
      Nat.card {w : Equiv.Perm (Fin N) // W w ∧ (rsk (permNatMatrix w)).1 = ssytRows U.1} := by
  have hcard : (youngDiagramOf l).cells.card = N := card_cells_youngDiagramOf l
  have hex : ∀ T : {T : SemistandardYoungTableau (youngDiagramOf l) // IsRecordingOf W _ T},
      ∃! w : Equiv.Perm (Fin N), rsk (permNatMatrix w) = (ssytRows U.1, ssytRows T.1) :=
    fun T => (rsk_permNatMatrix N).2 _ U.1 T.1 hcard U.2 T.2.2.1
  let f : {T : SemistandardYoungTableau (youngDiagramOf l) // IsRecordingOf W _ T} →
      {w : Equiv.Perm (Fin N) // W w ∧ (rsk (permNatMatrix w)).1 = ssytRows U.1} := fun T =>
    ⟨(hex T).exists.choose,
      hW T.2.2.2.choose _ (by rw [T.2.2.2.choose_spec.2, (hex T).exists.choose_spec])
        T.2.2.2.choose_spec.1,
      by rw [(hex T).exists.choose_spec]⟩
  refine Nat.card_eq_of_bijective f ⟨fun T T' h => ?_, fun w => ?_⟩
  · have h' := congrArg (fun w => (rsk (permNatMatrix w.1)).2) h
    simp only [f, (hex _).exists.choose_spec] at h'
    exact Subtype.ext (eq_of_ssytRows_eq h')
  · obtain ⟨w, hw, hA⟩ := w
    obtain ⟨μ, P, Q, hc, hP, hQ, h⟩ := (rsk_permNatMatrix N).1 w
    have hPU : ssytRows P = ssytRows U.1 := by rw [← hA, h]
    obtain ⟨rfl, hPU'⟩ := Sigma.mk.inj_iff.1 (ssytRows_injective P U.1 hPU)
    let T : {T : SemistandardYoungTableau (youngDiagramOf l) // IsRecordingOf W _ T} :=
      ⟨Q, hc, hQ, w, hw, by rw [h]⟩
    exact ⟨T, Subtype.ext ((hex T).unique (hex T).exists.choose_spec (by rw [h, hPU]))⟩

/-! ### Reversing a word transposes its insertion tableau -/

/-- The one-line word of `w * Fin.revPerm` is the reverse of the one-line word of `w`. -/
theorem oneLineWord_mul_revPerm {N : ℕ} (w : Equiv.Perm (Fin N)) :
    oneLineWord (w * Fin.revPerm) = (oneLineWord w).reverse := by
  apply List.ext_getElem (by simp [length_oneLineWord])
  intro i h₁ h₂
  simp only [getElem_oneLineWord, List.getElem_reverse, Equiv.Perm.coe_mul, Function.comp_apply,
    Fin.revPerm_apply, length_oneLineWord]
  congr 3
  ext
  simp only [Fin.val_rev]
  simp only [length_oneLineWord] at h₁
  omega

/-- Theorem 7.23.16 for one-line words: the insertion tableau of the reversed word is the
transpose of the insertion tableau. -/
theorem insertWord_reverse_oneLineWord {N : ℕ} (w : Equiv.Perm (Fin N)) :
    insertWord (oneLineWord w).reverse = (insertWord (oneLineWord w)).transpose := by
  have h := rsk_permNatMatrix_mul_revPerm_fst w
  rw [rsk_permNatMatrix_fst, rsk_permNatMatrix_fst] at h
  change insertWord (oneLineWord (w * Fin.revPerm)) = (insertWord (oneLineWord w)).transpose at h
  rwa [oneLineWord_mul_revPerm] at h

/-- The rows of the transpose of a standard Young tableau are the transpose of its rows. -/
theorem ssytRows_sytTranspose {nu : YoungDiagram} (U : StandardYoungTableau nu) :
    ssytRows (sytTranspose U).1 = (ssytRows U.1).transpose := by
  symm
  apply List.ext_getElem?
  intro j
  have hF : (ssytRows U.1).filterMap (·[j]?) =
      (List.range (nu.colLen j)).map fun i => U.1 i j := by
    apply List.ext_getElem?
    intro i
    rw [getElem?_filterMap_getElem? (isDistinctTableau_ssytRows U).2.2.1,
      getD_ssytRows]
    simp only [List.getElem?_map]
    by_cases h : (i, j) ∈ nu
    · simp [YoungDiagram.mem_iff_lt_rowLen.1 h, YoungDiagram.mem_iff_lt_colLen.1 h]
    · simp [mt YoungDiagram.mem_iff_lt_rowLen.2 h, mt YoungDiagram.mem_iff_lt_colLen.2 h]
  rw [getElem?_transpose, hF, getElem?_ssytRows, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_transpose]
  by_cases h : j < nu.rowLen 0
  · have hc : 0 < nu.colLen j :=
      YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 h)
    rw [if_pos h, if_neg (by simp; omega)]
    rfl
  · have hc : nu.colLen j = 0 := by
      by_contra h'
      exact h (YoungDiagram.mem_iff_lt_rowLen.1
        (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero h')))
    rw [if_neg h, if_pos (by simp [hc])]

/-! ### Reverse reading words -/

/-- The cells of the reversed list of reading cells of `S` are the cells of `S`. -/
theorem mem_reverse_cellsInReadingOrder {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ (cellsInReadingOrder S).reverse ↔ c ∈ S := by
  rw [List.mem_reverse, mem_cellsInReadingOrder]

/-- The reversed list of reading cells of `S` has no duplicates. -/
theorem nodup_reverse_cellsInReadingOrder (S : Finset (ℕ × ℕ)) :
    (cellsInReadingOrder S).reverse.Nodup :=
  List.nodup_reverse.2 (nodup_cellsInReadingOrder S)

/-- The insertion tableau of the reverse reading word of `T` is `U` if and only if the insertion
tableau of the reading word of `T` is `Uᵗ` (Theorem 7.23.16). -/
theorem insertWord_revReadingWord_eq_iff (T : SkewStandardYoungTableau lam mu)
    {nu : YoungDiagram} (U : StandardYoungTableau nu) :
    insertWord (revReadingWord T.1) = ssytRows U.1 ↔
      insertWord (SkewFilling.ofSkewSSYT T.1).readingWord = ssytRows (sytTranspose U).1 := by
  obtain ⟨w, hw⟩ := exists_map_eq_oneLineWord (fun _ => mem_reverse_cellsInReadingOrder)
    (nodup_reverse_cellsInReadingOrder _) rfl T
  rw [← revReadingWord_eq_map] at hw
  have hr : (SkewFilling.ofSkewSSYT T.1).readingWord = (oneLineWord w).reverse := by
    rw [← hw, revReadingWord, List.reverse_reverse]
  rw [hw, hr, insertWord_reverse_oneLineWord, ssytRows_sytTranspose]
  refine ⟨congrArg _, fun h => ?_⟩
  have hd : IsDistinctTableau (insertWord (oneLineWord w)) :=
    isDistinctTableau_insertWord (nodup_ofFn_perm w)
  have hU := isDistinctTableau_ssytRows U
  rw [← transpose_transpose_of_pairwise (fun r hr => (hd.2.1 r hr).1) hd.2.2.1, h,
    transpose_transpose_of_pairwise (fun r hr => (hU.2.1 r hr).1) hU.2.2.1]

/-- The permutations of `Fin N` that are reverse reading words of standard tableaux of shape
`λ/μ`. -/
abbrev IsRevReadingWord (lam mu : YoungDiagram) {N : ℕ} (w : Equiv.Perm (Fin N)) : Prop :=
  IsCellWord lam mu (cellsInReadingOrder (lam.cells \ mu.cells)).reverse w

/-- The reverse reading words of the standard tableaux of a skew shape are closed under equal
recording tableaux (the proof of `exists_readingWord_eq_oneLineWord_of_rsk_snd_eq` applies
verbatim, since reversing the reading order keeps "strictly between"). -/
theorem isRecordingClosed_isRevReadingWord (lam mu : YoungDiagram) (N : ℕ) :
    IsRecordingClosed (IsRevReadingWord lam mu (N := N)) := fun _ _ huv hu =>
  isCellWord_of_rsk_snd_eq (fun _ => mem_reverse_cellsInReadingOrder)
    (Or.inr (List.pairwise_reverse.2 (pairwise_cellsInReadingOrder _))) huv hu

/-- For a standard Young tableau `U` of shape `ν`, the reverse reading words of the standard
tableaux of shape `λ/μ` with insertion tableau `U` are `c^λ_{μν'}` in number. -/
theorem card_isRevReadingWord_rsk_fst_eq {N : ℕ} (hN : (lam.cells \ mu.cells).card = N)
    {nu : YoungDiagram} (U : StandardYoungTableau nu) :
    (Nat.card {w : Equiv.Perm (Fin N) //
      IsRevReadingWord lam mu w ∧ (rsk (permNatMatrix w)).1 = ssytRows U.1} : ℚ) =
      lrCoeff lam mu nu.transpose := by
  rw [lrCoeff_eq_card_insertWord_readingWord (sytTranspose U)]
  congr 1
  refine (Nat.card_congr (Equiv.subtypeEquivRight (q := fun w =>
    IsRevReadingWord lam mu w ∧ insertWord (oneLineWord w) = ssytRows U.1) fun w => by
      rw [rsk_permNatMatrix_fst]
      rfl)).trans ?_
  rw [card_isCellWord_and (fun _ => mem_reverse_cellsInReadingOrder)
      (nodup_reverse_cellsInReadingOrder _) hN (fun l => insertWord l = ssytRows U.1)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun T => by
    rw [← revReadingWord_eq_map]
    exact insertWord_revReadingWord_eq_iff T U)

/-- Pairs of standard tableaux of shapes `λ/μ` and `κ/ρ` whose reverse reading words are inverse
permutations are as many as the `w ∈ 𝔖_N` with `w`, `w⁻¹` reverse reading words of those shapes. -/
theorem card_areInverseWords_eq {N : ℕ} (hθ : (lam.cells \ mu.cells).card = N)
    (hσ : (kap.cells \ rho.cells).card = N) :
    Nat.card {PQ : SkewStandardYoungTableau lam mu × SkewStandardYoungTableau kap rho //
        AreInverseWords (revReadingWord PQ.1.1) (revReadingWord PQ.2.1)} =
      Nat.card {w : Equiv.Perm (Fin N) //
        IsRevReadingWord lam mu w ∧ IsRevReadingWord kap rho w⁻¹} := by
  have hexθ := exists_map_eq_oneLineWord (fun _ => mem_reverse_cellsInReadingOrder)
    (nodup_reverse_cellsInReadingOrder (lam.cells \ mu.cells)) hθ
  have hexσ := exists_map_eq_oneLineWord (fun _ => mem_reverse_cellsInReadingOrder)
    (nodup_reverse_cellsInReadingOrder (kap.cells \ rho.cells)) hσ
  have hQ : ∀ PQ : {PQ : SkewStandardYoungTableau lam mu × SkewStandardYoungTableau kap rho //
      AreInverseWords (revReadingWord PQ.1.1) (revReadingWord PQ.2.1)},
      (cellsInReadingOrder (kap.cells \ rho.cells)).reverse.map (fun c => PQ.1.2.1 c.1 c.2) =
        oneLineWord (hexθ PQ.1.1).choose⁻¹ := by
    intro PQ
    obtain ⟨w', hw'⟩ := hexσ PQ.1.2
    have h := PQ.2
    rw [revReadingWord_eq_map, revReadingWord_eq_map, (hexθ PQ.1.1).choose_spec, hw',
      areInverseWords_oneLineWord_iff] at h
    rw [hw', h]
  let f : {PQ : SkewStandardYoungTableau lam mu × SkewStandardYoungTableau kap rho //
      AreInverseWords (revReadingWord PQ.1.1) (revReadingWord PQ.2.1)} →
      {w : Equiv.Perm (Fin N) // IsRevReadingWord lam mu w ∧ IsRevReadingWord kap rho w⁻¹} :=
    fun PQ => ⟨(hexθ PQ.1.1).choose, ⟨PQ.1.1, (hexθ PQ.1.1).choose_spec⟩, ⟨PQ.1.2, hQ PQ⟩⟩
  refine Nat.card_eq_of_bijective f ⟨fun PQ PQ' h => ?_, fun w => ?_⟩
  · have hw : (hexθ PQ.1.1).choose = (hexθ PQ'.1.1).choose := congrArg Subtype.val h
    have h₁ : PQ.1.1 = PQ'.1.1 := eq_of_map_eq (fun _ => mem_reverse_cellsInReadingOrder)
      ((hexθ PQ.1.1).choose_spec.trans
        ((congrArg oneLineWord hw).trans (hexθ PQ'.1.1).choose_spec.symm))
    have h₂ : PQ.1.2 = PQ'.1.2 := eq_of_map_eq (fun _ => mem_reverse_cellsInReadingOrder)
      ((hQ PQ).trans ((congrArg (fun w => oneLineWord w⁻¹) hw).trans (hQ PQ').symm))
    exact Subtype.ext (Prod.ext h₁ h₂)
  · obtain ⟨w, ⟨T, hT⟩, ⟨T', hT'⟩⟩ := w
    refine ⟨⟨(T, T'), ?_⟩, Subtype.ext (oneLineWord_injective ?_)⟩
    · rw [revReadingWord_eq_map, revReadingWord_eq_map, hT, hT', areInverseWords_oneLineWord_iff]
    · exact ((hexθ T).choose_spec.symm.trans hT)

/-! ### The scalar product -/

/-- `⟨s_θ, s_σ⟩ = ∑_{ν ⊢ |σ|} c^σ_ν c^θ_ν` ((7.64) and orthonormality). -/
theorem hallInner_skewSchurFun_eq_sum_of_le (h₁ : mu ≤ lam) (h₂ : rho ≤ kap) {n : ℕ}
    (hn : (kap.cells \ rho.cells).card = n) :
    hallInner ℚ (skewSchurFun ℚ lam mu) (skewSchurFun ℚ kap rho) =
      ∑ nu : n.Partition,
        lrCoeff kap rho (youngDiagramOf nu) * lrCoeff lam mu (youngDiagramOf nu) := by
  have hn' : kap.cells.card - rho.cells.card = n := by
    rw [← hn, Finset.card_sdiff_of_subset h₂]
  subst hn'
  rw [skewSchurFun_eq_sum_lrCoeff_smul' kap rho,
    hallInner_sum_smul_right _ (mem_symmetricFunctions_of_mem_symmetricFunctionsDeg ℚ
      (skewSchurFun_mem_symmetricFunctionsDeg ℚ h₁))
      fun nu => schurFun_mem_symmetricFunctions _]
  refine Finset.sum_congr rfl fun nu _ => ?_
  rw [← (lrCoeff_eq_hallInner_skewSchurFun lam mu _).2]

/-- `c^λ_{μν} = 0` unless `|ν| = |λ/μ|`. -/
theorem lrCoeff_youngDiagramOf_eq_zero_of_card_sdiff_ne (h : mu ≤ lam) {m : ℕ}
    (hm : (lam.cells \ mu.cells).card ≠ m) (nu : m.Partition) :
    lrCoeff lam mu (youngDiagramOf nu) = 0 := by
  rw [(lrCoeff_eq_hallInner_skewSchurFun lam mu _).2, skewSchurFun_eq_sum_lrCoeff_smul' lam mu,
    hallInner_sum_smul_left _ (fun _ => schurFun_mem_symmetricFunctions _)
      (schurFun_mem_symmetricFunctions _)]
  refine Finset.sum_eq_zero fun rho _ => ?_
  rw [hallInner_schurFun_youngDiagramOf, if_neg, mul_zero]
  rw [Finset.card_sdiff_of_subset h] at hm
  exact fun h' => hm (congrArg Sigma.fst h')

/-! ### Theorem A1.3.9 -/

/-- Theorem A1.3.9 (p. 435): for skew shapes `θ = λ/μ` and `σ = κ/ρ`, the intertwining number
`⟨s_θ, s_σ⟩` is the number of pairs `(P, Q)` of standard Young tableaux of shapes `θ` and `σ` whose
reverse reading words are permutations inverse to each other. The book states it without proof
(Kerov; Garsia-Remmel). Entries are `0`-indexed, so the reverse reading words are permutations of
`0, …, N - 1`. No hypothesis `μ ⊆ λ`, `ρ ⊆ κ` is needed: otherwise there is no standard tableau of
that shape and both sides are `0`. -/
@[enumerative_combinatorics "thm_7A1_3_9"]
theorem hallInner_skewSchurFun_eq_card_inverseWords :
    hallInner ℚ (skewSchurFun ℚ lam mu) (skewSchurFun ℚ kap rho) =
      Nat.card {PQ : SkewStandardYoungTableau lam mu × SkewStandardYoungTableau kap rho //
        AreInverseWords (revReadingWord PQ.1.1) (revReadingWord PQ.2.1)} := by
  by_cases h₁ : mu ≤ lam
  swap
  · have : IsEmpty {PQ : SkewStandardYoungTableau lam mu × SkewStandardYoungTableau kap rho //
        AreInverseWords (revReadingWord PQ.1.1) (revReadingWord PQ.2.1)} :=
      ⟨fun PQ => h₁ PQ.1.1.1.inner_le⟩
    rw [skewSchurFun_of_not_le ℚ h₁, hallInner_zero_left, Nat.card_of_isEmpty,
      Nat.cast_zero]
  by_cases h₂ : rho ≤ kap
  swap
  · have : IsEmpty {PQ : SkewStandardYoungTableau lam mu × SkewStandardYoungTableau kap rho //
        AreInverseWords (revReadingWord PQ.1.1) (revReadingWord PQ.2.1)} :=
      ⟨fun PQ => h₂ PQ.1.2.1.inner_le⟩
    rw [skewSchurFun_of_not_le ℚ h₂, hallInner_zero_right, Nat.card_of_isEmpty,
      Nat.cast_zero]
  obtain ⟨N, hθ⟩ : ∃ N, (lam.cells \ mu.cells).card = N := ⟨_, rfl⟩
  by_cases hσ : (kap.cells \ rho.cells).card = N
  swap
  · -- the two shapes have different sizes: no pairs, and `⟨s_θ, s_σ⟩ = 0`
    have : IsEmpty {PQ : SkewStandardYoungTableau lam mu × SkewStandardYoungTableau kap rho //
        AreInverseWords (revReadingWord PQ.1.1) (revReadingWord PQ.2.1)} :=
      ⟨fun PQ => hσ (by
        have h := PQ.2.1
        rw [length_revReadingWord, length_revReadingWord] at h
        rw [← h, hθ])⟩
    rw [hallInner_skewSchurFun_eq_sum_of_le h₁ h₂ rfl, Nat.card_of_isEmpty, Nat.cast_zero]
    exact Finset.sum_eq_zero fun nu _ => by
      rw [lrCoeff_youngDiagramOf_eq_zero_of_card_sdiff_ne h₁ (fun h => hσ (h.symm.trans hθ)) nu,
        mul_zero]
  rw [hallInner_skewSchurFun_eq_sum_of_le h₁ h₂ hσ, card_areInverseWords_eq hθ hσ,
    card_and_inv_eq_sum (isRecordingClosed_isRevReadingWord lam mu N)
      (isRecordingClosed_isRevReadingWord kap rho N)]
  push_cast
  have hterm : ∀ l : N.Partition,
      (Nat.card {T : SemistandardYoungTableau (youngDiagramOf l) //
          IsRecordingOf (N := N) (IsRevReadingWord kap rho) _ T} : ℚ) *
        Nat.card {T : SemistandardYoungTableau (youngDiagramOf l) //
          IsRecordingOf (N := N) (IsRevReadingWord lam mu) _ T} =
      lrCoeff kap rho (youngDiagramOf (partitionConjugate l)) *
        lrCoeff lam mu (youngDiagramOf (partitionConjugate l)) := by
    intro l
    obtain ⟨U⟩ := (Nat.card_pos_iff.1 (numSYT_pos (youngDiagramOf l))).1
    rw [card_isRecordingOf_eq (isRecordingClosed_isRevReadingWord kap rho N) U,
      card_isRecordingOf_eq (isRecordingClosed_isRevReadingWord lam mu N) U,
      card_isRevReadingWord_rsk_fst_eq hσ U, card_isRevReadingWord_rsk_fst_eq hθ U,
      youngDiagramOf_partitionConjugate]
  rw [Finset.sum_congr rfl fun l _ => hterm l]
  exact (Equiv.sum_comp
    (Function.Involutive.toPerm _ (partitionConjugate_partitionConjugate (n := N)))
    fun l => lrCoeff kap rho (youngDiagramOf l) * lrCoeff lam mu (youngDiagramOf l)).symm

end

end EnumerativeCombinatorics
