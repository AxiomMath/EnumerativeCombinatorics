/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf

/-!
# Standard Young tableaux, lattice permutations and cone paths

Proposition 7.10.3(c)-(e) of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
p. 313. For `λ ⊢ n`, the number `f^λ` of standard Young tableaux of shape `λ` is

* the number of lattice permutations of type `λ`: the words `a₀ a₁ ⋯ a_{n-1}` in which the
  letter `i` occurs `λ_{i+1}` times and every left factor has at least as many `i`'s as
  `(i + 1)`'s;
* the number of lattice paths `0 = v₀, v₁, …, vₙ = λ` with unit coordinate steps staying in the
  cone `x₁ ≥ x₂ ≥ ⋯ ≥ 0`.

The bijections are the ones of the book. A standard tableau `T` gives the word whose letter at
position `k` is the row of the entry `k` of `T` (`sytWord`); conversely a lattice
word `a` gives the tableau whose entry at `(i, j)` is the position of the `(j + 1)`-st letter `i`
of `a` (`toTableau`). A word `a` gives the path whose `k`-th point counts the letters
of the left factor `a₀ ⋯ a_{k-1}` (`toPath`).

## Main results

* `sytWord_injective`, `sytWord_sytOfLatticeWord`: the word of a standard tableau and the tableau
  of a lattice permutation are inverse bijections, which gives `numSYT_eq_ncard_latticeWords`
  (`f^λ` is the number of lattice permutations of type `λ`).
* `ncard_latticeWords_eq_ncard_conePaths`: lattice permutations of type `λ` and cone paths
  ending at `λ` are equinumerous.

## Implementation notes

Letters, rows and tableau entries are `0`-indexed. The number of letters `i` in the left factor
of length `k` of a word `a` is `letterCount a i k`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section

variable {n : ℕ}

/-! ### The Young diagram of a partition -/

/-- Row `i` of the diagram of `λ` has `λ_{i+1}` cells. -/
theorem card_filter_fst_eq (lam : n.Partition) (i : ℕ) :
    #{c ∈ (youngDiagramOf lam).cells | c.1 = i} = partitionPart lam i := by
  rw [show {c ∈ (youngDiagramOf lam).cells | c.1 = i} = {i} ×ˢ range (partitionPart lam i) by
    ext ⟨a, b⟩
    simp only [mem_filter, YoungDiagram.mem_cells, mem_product, mem_singleton, mem_range,
      mem_youngDiagramOf_iff]
    grind]
  simp

/-! ### Standard tableaux -/

section Standard

variable {μ : YoungDiagram} {T : SemistandardYoungTableau μ}

/-- The entries of a standard tableau are smaller than its number of cells. -/
theorem IsStandardTableau.entry_lt_card (hT : IsStandardTableau T) {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    T c.1 c.2 < μ.cells.card := by
  by_contra h
  have h1 := hT (T c.1 c.2)
  rw [onesExp_apply, if_neg h, tabContent, card_eq_zero] at h1
  exact (eq_empty_iff_forall_notMem.1 h1) c (mem_filter.2 ⟨hc, rfl⟩)

/-- A standard tableau is injective on its cells. -/
theorem IsStandardTableau.eq_of_entry_eq (hT : IsStandardTableau T) {c d : ℕ × ℕ} (hc : c ∈ μ.cells)
    (hd : d ∈ μ.cells) (h : T c.1 c.2 = T d.1 d.2) : c = d := by
  have h1 := hT (T c.1 c.2)
  rw [onesExp_apply, if_pos (hT.entry_lt_card hc), tabContent] at h1
  exact card_le_one.1 h1.le c (mem_filter.2 ⟨hc, rfl⟩) d (mem_filter.2 ⟨hd, h.symm⟩)

/-- Every `k < |μ|` is an entry of a standard tableau of shape `μ`. -/
theorem exists_cell (hT : IsStandardTableau T) {k : ℕ} (hk : k < μ.cells.card) :
    ∃ c ∈ μ.cells, T c.1 c.2 = k := by
  have h1 := hT k
  rw [onesExp_apply, if_pos hk, tabContent] at h1
  obtain ⟨c, hc⟩ := card_pos.1 (h1 ▸ Nat.one_pos)
  exact ⟨c, mem_filter.1 hc⟩

/-- The rows of a standard tableau are strictly increasing. -/
theorem entry_lt_entry_of_lt (hT : IsStandardTableau T) {i j1 j2 : ℕ} (hj : j1 < j2)
    (h2 : (i, j2) ∈ μ) : T i j1 < T i j2 := by
  have h1 : (i, j1) ∈ μ := μ.up_left_mem le_rfl hj.le h2
  refine lt_of_le_of_ne (T.row_weak hj h2) fun h => hj.ne ?_
  exact congrArg Prod.snd (hT.eq_of_entry_eq ((YoungDiagram.mem_cells _).2 h1)
    ((YoungDiagram.mem_cells _).2 h2) h)

/-- The cell of `T` containing the entry `k` (an arbitrary value if there is none). -/
noncomputable def cellOf (T : SemistandardYoungTableau μ) (k : ℕ) : ℕ × ℕ :=
  if h : ∃ c ∈ μ.cells, T c.1 c.2 = k then h.choose else (0, 0)

/-- For `k < |μ|`, `cellOf T k` is a cell of `μ` whose entry is `k`. -/
theorem cellOf_spec (hT : IsStandardTableau T) {k : ℕ} (hk : k < μ.cells.card) :
    cellOf T k ∈ μ.cells ∧ T (cellOf T k).1 (cellOf T k).2 = k := by
  rw [cellOf, dif_pos (exists_cell hT hk)]
  exact (exists_cell hT hk).choose_spec

/-- In a standard tableau, the cell containing the entry of a cell `c` is `c`. -/
theorem cellOf_entry (hT : IsStandardTableau T) {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    cellOf T (T c.1 c.2) = c :=
  hT.eq_of_entry_eq (cellOf_spec hT (hT.entry_lt_card hc)).1 hc
    (cellOf_spec hT (hT.entry_lt_card hc)).2

/-- Counting positions `k < n` through the cells containing them. -/
theorem card_filter_cellOf (hT : IsStandardTableau T) (hN : μ.cells.card = n)
    (P : ℕ → ℕ × ℕ → Prop) [∀ k c, Decidable (P k c)] :
    #{k : Fin n | P k (cellOf T k)} = #{c ∈ μ.cells | P (T c.1 c.2) c} := by
  symm
  refine card_bij (fun c hc => ⟨T c.1 c.2, hN ▸ hT.entry_lt_card (mem_filter.1 hc).1⟩) ?_ ?_ ?_
  · intro c hc
    rw [mem_filter] at hc ⊢
    exact ⟨mem_univ _, (cellOf_entry hT hc.1).symm ▸ hc.2⟩
  · intro c hc d hd h
    exact hT.eq_of_entry_eq (mem_filter.1 hc).1 (mem_filter.1 hd).1 (Fin.ext_iff.1 h)
  · intro k hk
    have hs := cellOf_spec hT (k := k) (hN ▸ k.2)
    refine ⟨cellOf T k, mem_filter.2 ⟨hs.1, ?_⟩, Fin.ext hs.2⟩
    rw [hs.2]
    exact (mem_filter.1 hk).2

end Standard

/-! ### Counting letters in left factors -/

/-- `letterCount a i k` is the number of letters `i` among the first `k` letters of the word `a`. -/
def letterCount (a : Fin n → ℕ) (i k : ℕ) : ℕ := #{k' : Fin n | (k' : ℕ) < k ∧ a k' = i}

/-- `letterCount a i k` is monotone in `k`. -/
theorem letterCount_mono (a : Fin n → ℕ) (i : ℕ) {k k' : ℕ} (h : k ≤ k') :
    letterCount a i k ≤ letterCount a i k' :=
  card_le_card fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨by omega, hx.2⟩

/-- A left factor strictly longer than `k` has more letters `a k` than the left factor of
length `k`. -/
theorem letterCount_lt_of_lt (a : Fin n → ℕ) (k : Fin n) {k' : ℕ} (h : (k : ℕ) < k') :
    letterCount a (a k) k < letterCount a (a k) k' := by
  refine card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ⟨k, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨by omega, hx.2⟩
  · simp [h]
  · simp

/-- For `k ≥ n`, `letterCount a i k` is the total number of letters `i` of `a`. -/
theorem letterCount_of_le (a : Fin n → ℕ) (i : ℕ) {k : ℕ} (h : n ≤ k) :
    letterCount a i k = #{k' | a k' = i} := by
  simp only [letterCount]
  congr 1
  ext k'
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro
  have := k'.isLt
  omega

/-- Extending a left factor by the letter `a k` adds one to the count of `i` iff `a k = i`. -/
theorem letterCount_succ (a : Fin n → ℕ) (i : ℕ) (k : Fin n) :
    letterCount a i (k + 1) = letterCount a i k + if a k = i then 1 else 0 := by
  by_cases h : a k = i
  · have hk : k ∉ ({k' : Fin n | (k' : ℕ) < k ∧ a k' = i} : Finset (Fin n)) := by simp
    rw [if_pos h, letterCount, letterCount, ← card_insert_of_notMem hk]
    congr 1
    ext k'
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    grind [Fin.ext_iff]
  · rw [if_neg h, add_zero, letterCount, letterCount]
    congr 1
    ext k'
    simp only [mem_filter, mem_univ, true_and]
    grind [Fin.ext_iff]

/-- Two positions carrying the letter `i` with the same number of earlier `i`'s coincide. -/
theorem eq_of_letterCount_eq (a : Fin n → ℕ) {k1 k2 : Fin n} (h1 : a k1 = a k2)
    (h : letterCount a (a k1) k1 = letterCount a (a k2) k2) : k1 = k2 := by
  rcases lt_trichotomy k1 k2 with hlt | heq | hlt
  · have := letterCount_lt_of_lt a k1 (k' := k2) hlt
    rw [h1] at this h
    omega
  · exact heq
  · have := letterCount_lt_of_lt a k2 (k' := k1) hlt
    rw [h1] at h
    omega

/-- If `j` is smaller than the number of letters `i` of `a`, the `(j + 1)`-st letter `i`
exists. -/
theorem exists_letterCount_eq (a : Fin n → ℕ) {i j : ℕ} (hj : j < letterCount a i n) :
    ∃ k : Fin n, a k = i ∧ letterCount a i k = j := by
  have hex : ∃ m, j < letterCount a i m := ⟨n, hj⟩
  have hm := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hm
    simp [letterCount] at hm
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin : ¬ j < letterCount a i k := Nat.find_min hex (by omega)
  rw [hk] at hm
  by_cases hkn : k < n
  · have hs : letterCount a i (k + 1) = letterCount a i k + if a ⟨k, hkn⟩ = i then 1 else 0 :=
      letterCount_succ a i ⟨k, hkn⟩
    refine ⟨⟨k, hkn⟩, ?_, ?_⟩
    · by_contra hne
      rw [if_neg hne] at hs
      omega
    · change letterCount a i k = j
      split_ifs at hs <;> omega
  · rw [letterCount_of_le a i (k := k + 1) (by omega),
      ← letterCount_of_le a i (k := k) (by omega)] at hm
    exact absurd hm hmin

/-- The position of the `(j + 1)`-st letter `i` of `a` (`0` if there is none). -/
noncomputable def letterPos (a : Fin n → ℕ) (i j : ℕ) : ℕ :=
  if h : ∃ k : Fin n, a k = i ∧ letterCount a i k = j then (h.choose : ℕ) else 0

/-- If `k` carries the `(j + 1)`-st letter `a k`, where `j` is the number of earlier such
letters, then `letterPos a (a k) j = k`. -/
theorem letterPos_letterCount (a : Fin n → ℕ) (k : Fin n) :
    letterPos a (a k) (letterCount a (a k) k) = k := by
  have h : ∃ k' : Fin n, a k' = a k ∧ letterCount a (a k) k' = letterCount a (a k) k :=
    ⟨k, rfl, rfl⟩
  rw [letterPos, dif_pos h]
  congr 1
  refine eq_of_letterCount_eq a h.choose_spec.1 ?_
  rw [h.choose_spec.1]
  exact h.choose_spec.2

/-- If `a` has more than `j` letters `i`, then `letterPos a i j` is a position carrying the letter
`i` preceded by exactly `j` letters `i`. -/
theorem exists_letterPos_eq (a : Fin n → ℕ) {i j : ℕ} (hj : j < letterCount a i n) :
    ∃ k : Fin n, a k = i ∧ letterCount a i k = j ∧ letterPos a i j = k := by
  obtain ⟨k, hk, hkj⟩ := exists_letterCount_eq a hj
  refine ⟨k, hk, hkj, ?_⟩
  subst hk hkj
  exact letterPos_letterCount a k

/-! ### Lattice words -/

/-- A lattice permutation of type `λ` has `λ_{i+1}` letters `i`. -/
theorem letterCount_eq_partitionPart {lam : n.Partition} {a : Fin n → ℕ} (ha : a ∈ latticeWords lam)
    (i : ℕ) :
    letterCount a i n = partitionPart lam i := by
  rw [letterCount_of_le a i le_rfl]
  exact ha.1 i

/-- In every left factor of a lattice permutation, the number of letters `i` is antitone
in `i`. -/
theorem letterCount_antitone {lam : n.Partition} {a : Fin n → ℕ} (ha : a ∈ latticeWords lam) {m : ℕ}
    (hm : m ≤ n) : Antitone fun i => letterCount a i m :=
  antitone_nat_of_succ_le fun i => ha.2 m hm i

section ToTableau

variable {lam : n.Partition} {a : Fin n → ℕ}

/-- The standard tableau of a lattice word: the entry at `(i, j)` is the position of the
`(j + 1)`-st letter `i`. -/
noncomputable def toTableau (lam : n.Partition) (a : Fin n → ℕ) (ha : a ∈ latticeWords lam) :
    SemistandardYoungTableau (youngDiagramOf lam) where
  entry i j := if j < partitionPart lam i then letterPos a i j else 0
  row_weak' {i j1 j2} hj h2 := by
    have h2' : j2 < partitionPart lam i := (mem_youngDiagramOf_iff lam _).1 h2
    rw [if_pos h2', if_pos (hj.trans h2')]
    rw [← letterCount_eq_partitionPart ha] at h2'
    obtain ⟨k1, hk1, hkj1, hp1⟩ := exists_letterPos_eq a (hj.trans h2')
    obtain ⟨k2, hk2, hkj2, hp2⟩ := exists_letterPos_eq a h2'
    rw [hp1, hp2]
    by_contra hlt
    have := letterCount_lt_of_lt a k2 (k' := k1) (not_le.1 hlt)
    rw [hk2] at this
    omega
  col_strict' {i1 i2 j} hi h2 := by
    have h1 : j < partitionPart lam i1 :=
      (mem_youngDiagramOf_iff lam _).1 ((youngDiagramOf lam).up_left_mem hi.le le_rfl h2)
    have h2' : j < partitionPart lam i2 := (mem_youngDiagramOf_iff lam _).1 h2
    rw [if_pos h1, if_pos h2']
    rw [← letterCount_eq_partitionPart ha] at h1 h2'
    obtain ⟨k1, hk1, hkj1, hp1⟩ := exists_letterPos_eq a h1
    obtain ⟨k2, hk2, hkj2, hp2⟩ := exists_letterPos_eq a h2'
    rw [hp1, hp2]
    have hanti := letterCount_antitone ha (m := k2 + 1) k2.isLt hi.le
    simp only at hanti
    rw [letterCount_succ, letterCount_succ, if_pos hk2, if_neg (by omega), hkj2] at hanti
    by_contra hle
    have := letterCount_mono a i1 (not_lt.1 hle)
    omega
  zeros' {i j} h := by
    rw [if_neg (fun h' => h ((mem_youngDiagramOf_iff lam _).2 h'))]

/-- The entry of `toTableau lam a ha` at `(i, j)` is `letterPos a i j` inside the diagram and `0`
outside. -/
theorem toTableau_apply (ha : a ∈ latticeWords lam) (i j : ℕ) :
    toTableau lam a ha i j = if j < partitionPart lam i then letterPos a i j else 0 :=
  rfl

/-- For a lattice permutation of type `λ`, the cell `(a k, letterCount a (a k) k)` lies in the
diagram of `λ`. -/
theorem mem_youngDiagramOf_letterCount (ha : a ∈ latticeWords lam) (k : Fin n) :
    (a k, letterCount a (a k) k) ∈ youngDiagramOf lam := by
  rw [mem_youngDiagramOf_iff, ← letterCount_eq_partitionPart ha]
  exact letterCount_lt_of_lt a k k.isLt

/-- The entry of `toTableau lam a ha` at the cell `(a k, letterCount a (a k) k)` is `k`. -/
theorem toTableau_apply_letterCount (ha : a ∈ latticeWords lam) (k : Fin n) :
    toTableau lam a ha (a k) (letterCount a (a k) k) = k := by
  rw [toTableau_apply,
    if_pos ((mem_youngDiagramOf_iff lam _).1 (mem_youngDiagramOf_letterCount ha k)),
    letterPos_letterCount]

/-- The tableau of a lattice permutation is standard. -/
theorem isStandardTableau_toTableau (ha : a ∈ latticeWords lam) :
    IsStandardTableau (toTableau lam a ha) := by
  intro k
  rw [card_cells_youngDiagramOf, onesExp_apply, tabContent]
  by_cases hk : k < n
  · rw [if_pos hk, card_eq_one]
    refine ⟨(a ⟨k, hk⟩, letterCount a (a ⟨k, hk⟩) k), ?_⟩
    ext ⟨i, j⟩
    simp only [mem_filter, YoungDiagram.mem_cells, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hmem, he⟩
      have hj : j < partitionPart lam i := (mem_youngDiagramOf_iff lam _).1 hmem
      rw [toTableau_apply, if_pos hj] at he
      rw [← letterCount_eq_partitionPart ha] at hj
      obtain ⟨k', hk'i, hk'j, hp⟩ := exists_letterPos_eq a hj
      have hkk : k' = ⟨k, hk⟩ := Fin.ext (hp ▸ he)
      subst hkk
      exact ⟨hk'i.symm, hk'i ▸ hk'j.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨mem_youngDiagramOf_letterCount ha _, toTableau_apply_letterCount ha _⟩
  · rw [if_neg hk, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, j⟩ hc he
    have hj : j < partitionPart lam i :=
      (mem_youngDiagramOf_iff lam _).1 ((YoungDiagram.mem_cells _).1 hc)
    simp only [toTableau_apply, if_pos hj] at he
    rw [← letterCount_eq_partitionPart ha] at hj
    obtain ⟨k', -, -, hp⟩ := exists_letterPos_eq a hj
    rw [hp] at he
    exact hk (he ▸ k'.isLt)

/-- The standard Young tableau of a lattice word. -/
noncomputable def sytOfLatticeWord (lam : n.Partition) (a : Fin n → ℕ) (ha : a ∈ latticeWords lam) :
    StandardYoungTableau (youngDiagramOf lam) :=
  ⟨toTableau lam a ha, isStandardTableau_toTableau ha⟩

end ToTableau

/-! ### The word of a standard tableau -/

section SytWord

variable {lam : n.Partition}

/-- The word of a standard tableau: the letter at position `k` is the row of the entry `k`. -/
noncomputable def sytWord (T : StandardYoungTableau (youngDiagramOf lam)) (k : Fin n) : ℕ :=
  (cellOf T.1 k).1

/-- The number of letters `i` among the first `m` letters of the word of `T` is the number of
cells of row `i` whose entry is less than `m`. -/
theorem letterCount_sytWord (T : StandardYoungTableau (youngDiagramOf lam)) (i m : ℕ) :
    letterCount (sytWord T) i m = #{c ∈ (youngDiagramOf lam).cells | T.1 c.1 c.2 < m ∧ c.1 = i} :=
  card_filter_cellOf T.2 (card_cells_youngDiagramOf lam) (fun k c => k < m ∧ c.1 = i)

/-- The word of a standard tableau of shape `λ` is a lattice permutation of type `λ`. -/
theorem sytWord_mem (T : StandardYoungTableau (youngDiagramOf lam)) :
    sytWord T ∈ latticeWords lam := by
  refine ⟨fun i => ?_, fun m _ i => ?_⟩
  · rw [← card_filter_fst_eq lam i]
    exact card_filter_cellOf T.2 (card_cells_youngDiagramOf lam) (fun _ c => c.1 = i)
  · change letterCount (sytWord T) (i + 1) m ≤ letterCount (sytWord T) i m
    rw [letterCount_sytWord, letterCount_sytWord]
    refine card_le_card_of_injOn (fun c => (i, c.2)) (fun c hc => ?_) (fun c hc d hd h => ?_)
    · simp only [coe_filter, Set.mem_ofPred_eq, YoungDiagram.mem_cells, and_true] at hc ⊢
      obtain ⟨hmem, hlt, hi⟩ := hc
      have hmem' : (i + 1, c.2) ∈ youngDiagramOf lam := by
        rw [← hi]
        exact hmem
      refine ⟨(youngDiagramOf lam).up_left_mem (Nat.le_succ i) le_rfl hmem', ?_⟩
      calc T.1 i c.2 < T.1 (i + 1) c.2 := T.1.col_strict (Nat.lt_succ_self i) hmem'
        _ = T.1 c.1 c.2 := by rw [hi]
        _ < m := hlt
    · simp only [coe_filter, Set.mem_ofPred_eq] at hc hd
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hc.2.2.trans hd.2.2.symm) h.2

/-- In a standard tableau, the entry at `(i, j)` is the position of the `(j + 1)`-st letter `i`
of its word. -/
theorem entry_eq_letterPos (T : StandardYoungTableau (youngDiagramOf lam)) {i j : ℕ}
    (hc : (i, j) ∈ youngDiagramOf lam) : T.1 i j = letterPos (sytWord T) i j := by
  have hc' : (i, j) ∈ (youngDiagramOf lam).cells := (YoungDiagram.mem_cells _).2 hc
  set k : Fin n :=
    ⟨T.1 i j, (T.2.entry_lt_card hc').trans_eq (card_cells_youngDiagramOf lam)⟩ with hk
  have hw : sytWord T k = i := by
    simp only [sytWord, hk]
    rw [cellOf_entry T.2 hc']
  have hcnt : letterCount (sytWord T) i k = j := by
    rw [letterCount_sytWord, show {c ∈ (youngDiagramOf lam).cells | T.1 c.1 c.2 < k ∧ c.1 = i} =
        {i} ×ˢ range j by
      ext ⟨a, b⟩
      simp only [mem_filter, YoungDiagram.mem_cells, mem_product, mem_singleton, mem_range, hk]
      constructor
      · rintro ⟨hab, hlt, rfl⟩
        exact ⟨rfl, not_le.1 fun hb => absurd hlt (not_lt.2 (T.1.row_weak_of_le hb hab))⟩
      · rintro ⟨rfl, hb⟩
        exact ⟨(youngDiagramOf lam).up_left_mem le_rfl hb.le hc,
          entry_lt_entry_of_lt T.2 hb hc, rfl⟩]
    simp
  have := letterPos_letterCount (sytWord T) k
  rw [hw, hcnt] at this
  rw [this]

/-- A standard tableau is determined by its word. -/
theorem sytWord_injective : Function.Injective (sytWord (lam := lam)) := by
  intro T T' h
  refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
  by_cases hc : (i, j) ∈ youngDiagramOf lam
  · rw [entry_eq_letterPos T hc, entry_eq_letterPos T' hc, h]
  · rw [T.1.zeros hc, T'.1.zeros hc]

/-- The word of the standard tableau of a lattice permutation `a` is `a`. -/
theorem sytWord_sytOfLatticeWord {a : Fin n → ℕ} (ha : a ∈ latticeWords lam) :
    sytWord (sytOfLatticeWord lam a ha) = a := by
  funext k
  have h := cellOf_entry (sytOfLatticeWord lam a ha).2
    ((YoungDiagram.mem_cells _).2 (mem_youngDiagramOf_letterCount ha k))
  simp only [sytOfLatticeWord] at h ⊢
  rw [toTableau_apply_letterCount] at h
  rw [sytWord, h]

end SytWord

/-! ### Cone paths -/

/-- The path of a word: its `k`-th point counts the letters of the left factor of length `k`. -/
noncomputable def toPath (a : Fin n → ℕ) (k : Fin (n + 1)) : ℕ →₀ ℕ :=
  ∑ k' ∈ univ.filter (fun k' : Fin n => (k' : ℕ) < k), Finsupp.single (a k') 1

/-- The `i`-th coordinate of the `k`-th point of the path of `a` is `letterCount a i k`. -/
theorem toPath_apply (a : Fin n → ℕ) (k : Fin (n + 1)) (i : ℕ) :
    toPath a k i = letterCount a i k := by
  simp only [toPath, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_boole, letterCount,
    filter_filter, Nat.cast_id]

/-- The `k`-th step of the path of `a` is the unit vector in coordinate `a k`. -/
theorem toPath_succ (a : Fin n → ℕ) (k : Fin n) :
    toPath a k.succ = toPath a k.castSucc + Finsupp.single (a k) 1 := by
  ext i
  simp only [Finsupp.add_apply, toPath_apply, Fin.val_succ, Fin.val_castSucc, letterCount_succ,
    Finsupp.single_apply]

/-- The path of a lattice permutation of type `λ` is a cone path ending at `λ`. -/
theorem toPath_mem {lam : n.Partition} {a : Fin n → ℕ} (ha : a ∈ latticeWords lam) :
    toPath a ∈ conePaths lam := by
  refine ⟨?_, fun i => ?_, fun k => ⟨a k, toPath_succ a k⟩, fun k => ?_⟩
  · ext i
    simp [toPath_apply, letterCount]
  · rw [toPath_apply, Fin.val_last, letterCount_eq_partitionPart ha]
  · intro i i' h
    simp only [toPath_apply]
    exact letterCount_antitone ha (Nat.lt_succ_iff.1 k.isLt) h

/-- A word is determined by its path. -/
theorem toPath_injective : Function.Injective (toPath (n := n)) := by
  intro a b h
  funext k
  have h1 := toPath_succ a k
  rw [h, toPath_succ b k] at h1
  exact Finsupp.single_left_injective one_ne_zero (add_left_cancel h1).symm

/-- Lattice permutations of type `λ` and cone paths ending at `λ` are equinumerous. -/
theorem ncard_latticeWords_eq_ncard_conePaths (lam : n.Partition) :
    (latticeWords lam).ncard = (conePaths lam).ncard := by
  refine Set.ncard_congr (fun a _ => toPath a) (fun a ha => toPath_mem ha)
    (fun a b _ _ h => toPath_injective h) fun v hv => ?_
  obtain ⟨h0, hlast, hstep, hanti⟩ := hv
  choose b hb using hstep
  have hv : toPath b = v := by
    funext k
    induction k using Fin.induction with
    | zero =>
      rw [h0]
      ext i
      simp [toPath_apply, letterCount]
    | succ k ih => rw [toPath_succ, ih, hb k]
  refine ⟨b, ⟨fun i => ?_, fun m hm i => ?_⟩, hv⟩
  · have := toPath_apply b (Fin.last n) i
    rw [hv, hlast, Fin.val_last, letterCount_of_le b i le_rfl] at this
    exact this.symm
  · have h1 := toPath_apply b ⟨m, Nat.lt_succ_iff.2 hm⟩ (i + 1)
    have h2 := toPath_apply b ⟨m, Nat.lt_succ_iff.2 hm⟩ i
    rw [hv] at h1 h2
    change letterCount b (i + 1) m ≤ letterCount b i m
    rw [← h1, ← h2]
    exact hanti _ (Nat.le_succ i)

end

end EnumerativeCombinatorics
