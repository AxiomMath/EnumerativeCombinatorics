/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricGroupCharacter.ClassFunction
public import EnumerativeCombinatorics.SymmetricFunction.Schur.KostkaDominance

/-!
# Horizontal strips and standardization

Elementary facts behind Definition A1.3.5 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 433.

* The tableau `P_ν` holds `N_i + j` in the cell `(i, j)`, where `N_i = ν_1 + ⋯ + ν_i`
  ((A1.149)).
* The entries of a semistandard tableau `L` of shape `λ/μ` weakly increase along every
  south-east path: if the cell `d` is weakly northwest of `c`, then `L(d) ≤ L(c)`, strictly when
  `d` lies in a higher row. Hence equal entries lie in a horizontal strip whose lower cells are to
  the left, and the cells of `μ` together with the cells of `λ/μ` of entry less than `i`, resp. at
  most `i`, form Young diagrams differing by a horizontal strip.
* The standardization `st(L)` is a standard tableau: the key `c ↦ (L(c), column of c)` is
  injective on `λ/μ`, so ranking the cells by their key numbers them `0, …, N - 1`.

## Main results

* `rowReadingTableau_apply_eq_rowStart_add`: the entries of `P_ν`.
* `col_lt_of_entry_eq_of_row_lt`: equal entries in different rows lie in different
  columns, the lower one to the left.
* `exists_isHorizontalStrip_of_entry_eq`: the entries equal to `i` form a horizontal strip.
* `isSkewStandardTableau_standardization`: the standardization is standard.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]

## The Littlewood-Richardson rule

Section A1.3 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), pp. 432-434: the Littlewood-Richardson rule (Theorem A1.3.3), counting
`c^λ_{μν}` by the semistandard tableaux of shape `λ/μ` and type `ν` whose reverse reading word is a
lattice permutation, and its proof through the standardization of Littlewood-Richardson tableaux
(Lemmas A1.3.6 and A1.3.7): the standardizations of the Littlewood-Richardson tableaux of type `ν`
are exactly the tableaux jeu de taquin equivalent to `P_ν`.

Cells are `0`-indexed `(row, column)` pairs, row `0` on top, and tableau entries `0, 1, …` stand
for the book's `1, 2, …`; so a standard tableau with `N` cells has entries `0, …, N - 1`, the
book's entries `N_{i-1} + 1, …, N_i` are the values `N_{i-1} ≤ x < N_i` (`rowStart`), and row `i`
of a shape is the book's row `i + 1`.

The tagged statements of this group are stated in the files that prove them: this file,
`EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.Standardization`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.RectifyOneRow`,
`EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.LatticeWindow`,
`EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.StandardizationJdt`,
`EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.LRTableauCount`,
`EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.StraightLRTableau`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

variable {lam mu : YoungDiagram}

/-! ### The tableau `P_ν` -/

/-- The cells of `ν` in row `i` to the left of a cell `(i, j)` of `ν` number `j`. -/
theorem card_filter_fst_eq_snd_lt (nu : YoungDiagram) {i j : ℕ} (h : (i, j) ∈ nu) :
    #{d ∈ nu.cells | d.1 = i ∧ d.2 < j} = j := by
  have : {d ∈ nu.cells | d.1 = i ∧ d.2 < j} =
      (range j).map ⟨fun k => (i, k), fun _ _ hk => (Prod.mk.inj hk).2⟩ := by
    ext ⟨a, b⟩
    rw [mem_filter, mem_map]
    constructor
    · rintro ⟨-, rfl, hb⟩
      exact ⟨b, mem_range.2 hb, rfl⟩
    · rintro ⟨k, hk, hab⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      exact ⟨nu.up_left_mem le_rfl (mem_range.1 hk).le h, rfl, mem_range.1 hk⟩
  rw [this, card_map, card_range]

/-- The rows of `P_ν` ((A1.149), p. 433): the book's row `i` of `P_ν` is
`N_{i-1} + 1, …, N_i`. With `0`-indexed rows and entries, the cell `(i, j)` of `ν` holds
`N_i + j`. -/
@[enumerative_combinatorics "lem_7A1_3_p433_eqA1_149"]
theorem rowReadingTableau_apply_eq_rowStart_add (nu : YoungDiagram) {i j : ℕ}
    (h : (i, j) ∈ nu) : rowReadingTableau nu i j = rowStart nu i + j := by
  change (if (i, j) ∈ nu then lexRank nu.cells (i, j) else 0) = _
  rw [if_pos h, lexRank]
  calc #{d ∈ nu.cells | toLex d < toLex (i, j)}
      = #({d ∈ nu.cells | d.1 < i} ∪ {d ∈ nu.cells | d.1 = i ∧ d.2 < j}) := congrArg card ?_
    _ = #{d ∈ nu.cells | d.1 < i} + #{d ∈ nu.cells | d.1 = i ∧ d.2 < j} :=
      card_union_of_disjoint ?_
    _ = rowStart nu i + j := by
      rw [card_filter_fst_lt, card_filter_fst_eq_snd_lt nu h, rowStart]
  · ext ⟨a, b⟩
    simp only [mem_filter, mem_union, Prod.Lex.toLex_lt_toLex, and_or_left]
  · exact disjoint_filter.2 fun d _ h₁ h₂ => h₁.ne h₂.1

/-! ### Monotonicity of semistandard tableaux -/

/-- The entries of a semistandard tableau weakly increase from a cell `d` of `λ/μ` to a cell `c`
of `λ` weakly southeast of it. -/
theorem SkewSemistandardYoungTableau.entry_le_of_fst_le_of_snd_le
    (L : SkewSemistandardYoungTableau lam mu) {c d : ℕ × ℕ}
    (hc : c ∈ lam) (hd : d ∉ mu) (h₁ : d.1 ≤ c.1) (h₂ : d.2 ≤ c.2) :
    L d.1 d.2 ≤ L c.1 c.2 := by
  have hm : (d.1, c.2) ∉ mu := fun hm => hd (mu.up_left_mem le_rfl h₂ hm)
  have hrow : L d.1 d.2 ≤ L d.1 c.2 := by
    rcases h₂.lt_or_eq with h₂ | h₂
    · exact L.row_weak' h₂ (lam.up_left_mem h₁ le_rfl hc) hd
    · rw [h₂]
  refine hrow.trans ?_
  rcases h₁.lt_or_eq with h₁ | h₁
  · exact (L.col_strict' h₁ hc hm).le
  · rw [h₁]

/-- The entries of a semistandard tableau strictly increase from a cell `d` of `λ/μ` to a cell `c`
of `λ` weakly to its right in a strictly lower row. -/
theorem entry_lt_of_lt_of_le (L : SkewSemistandardYoungTableau lam mu) {c d : ℕ × ℕ}
    (hc : c ∈ lam) (hd : d ∉ mu) (h₁ : d.1 < c.1) (h₂ : d.2 ≤ c.2) :
    L d.1 d.2 < L c.1 c.2 := by
  have hm : (d.1, c.2) ∉ mu := fun hm => hd (mu.up_left_mem le_rfl h₂ hm)
  exact (L.entry_le_of_fst_le_of_snd_le (c := (d.1, c.2)) (lam.up_left_mem h₁.le le_rfl hc) hd
    le_rfl h₂).trans_lt (L.col_strict' h₁ hc hm)

/-- Equal entries of a semistandard tableau lie in a horizontal strip whose lower cells are to the
left (p. 433, in Definition A1.3.5): if two cells `c`, `d` of `λ/μ` hold the same entry of `L` and
`c` lies in a strictly lower row than `d`, then `c` lies in a strictly smaller column than `d`. -/
@[enumerative_combinatorics "lem_7A1_3_p433_horizontal_strip"]
theorem col_lt_of_entry_eq_of_row_lt (L : SkewSemistandardYoungTableau lam mu) {c d : ℕ × ℕ}
    (hc : c ∈ lam.cells \ mu.cells) (hd : d ∈ lam.cells \ mu.cells)
    (h : L c.1 c.2 = L d.1 d.2) (hrow : d.1 < c.1) : c.2 < d.2 := by
  rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc hd
  by_contra hcol
  exact (entry_lt_of_lt_of_le L hc.1 hd.2 hrow (not_lt.1 hcol)).ne' h

/-- Two cells of `λ/μ` with the same entry and the same column are equal. -/
theorem SkewSemistandardYoungTableau.eq_of_entry_eq_of_snd_eq
    (L : SkewSemistandardYoungTableau lam mu) {c d : ℕ × ℕ}
    (hc : c ∈ lam.cells \ mu.cells) (hd : d ∈ lam.cells \ mu.cells)
    (h : L c.1 c.2 = L d.1 d.2) (hcol : c.2 = d.2) : c = d := by
  rcases lt_trichotomy c.1 d.1 with hr | hr | hr
  · exact absurd hcol (col_lt_of_entry_eq_of_row_lt L hd hc h.symm hr).ne'
  · exact Prod.ext hr hcol
  · exact absurd hcol (col_lt_of_entry_eq_of_row_lt L hc hd h hr).ne

/-! ### Horizontal strips -/

/-- The cells of `μ` together with the cells of `λ/μ` whose entry satisfies a downward closed
condition form a Young diagram. -/
def lowerDiagram (L : SkewSemistandardYoungTableau lam mu) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ a b, a ≤ b → p b → p a) : YoungDiagram where
  cells := mu.cells ∪ {c ∈ lam.cells \ mu.cells | p (L c.1 c.2)}
  isLowerSet := by
    intro c d hdc hc
    simp only [coe_union, coe_filter, Set.mem_union, mem_coe, YoungDiagram.mem_cells,
      Set.mem_ofPred_eq, mem_sdiff] at hc ⊢
    by_cases hd : d ∈ mu
    · exact Or.inl hd
    · right
      have hcm : c ∉ mu := fun h => hd (mu.isLowerSet hdc h)
      rcases hc with hc | ⟨⟨hc, -⟩, hpc⟩
      · exact absurd hc hcm
      · exact ⟨⟨lam.isLowerSet hdc hc, hd⟩,
          hp _ _ (L.entry_le_of_fst_le_of_snd_le hc hd hdc.1 hdc.2) hpc⟩

/-- The entries of a semistandard tableau equal to `i` form a horizontal strip (p. 433, in
Definition A1.3.5): for a semistandard tableau `L` of shape `λ/μ`, the cells of `μ` together with
the cells of `λ/μ` with entry less than `i`, resp. at most `i`, form Young diagrams `λ^{(i-1)}`,
resp. `λ^{(i)}`, and `λ^{(i)}/λ^{(i-1)}`, the cells with entry `i`, is a horizontal strip. (Entries
are `0`-indexed: the entry `i` is the book's `i + 1`.) -/
@[enumerative_combinatorics "lem_7A1_3_p433_horizontal_strip"]
theorem exists_isHorizontalStrip_of_entry_eq (L : SkewSemistandardYoungTableau lam mu) (i : ℕ) :
    ∃ lo hi : YoungDiagram,
      lo.cells = mu.cells ∪ {c ∈ lam.cells \ mu.cells | L c.1 c.2 < i} ∧
      hi.cells = mu.cells ∪ {c ∈ lam.cells \ mu.cells | L c.1 c.2 ≤ i} ∧
      hi.cells \ lo.cells = {c ∈ lam.cells \ mu.cells | L c.1 c.2 = i} ∧
      IsHorizontalStrip lo hi := by
  let lo := lowerDiagram L (· < i) fun _ _ hab hb => hab.trans_lt hb
  let hi := lowerDiagram L (· ≤ i) fun _ _ hab hb => hab.trans hb
  have hdiff : hi.cells \ lo.cells = {c ∈ lam.cells \ mu.cells | L c.1 c.2 = i} := by
    ext c
    simp only [hi, lo, lowerDiagram, mem_sdiff, mem_union, mem_filter]
    constructor
    · rintro ⟨h | ⟨hc, hle⟩, hn⟩
      · exact absurd (Or.inl h) hn
      · exact ⟨hc, hle.antisymm (not_lt.1 fun hlt => hn (Or.inr ⟨hc, hlt⟩))⟩
    · rintro ⟨hc, rfl⟩
      exact ⟨Or.inr ⟨hc, le_rfl⟩, by rintro (h | ⟨-, h⟩) <;> [exact hc.2 h; exact h.false]⟩
  refine ⟨lo, hi, rfl, rfl, hdiff, ?_, ?_⟩
  · rw [← YoungDiagram.cells_subset_iff]
    exact union_subset_union subset_rfl
      (monotone_filter_right _ fun _ _ h => h.le)
  · rw [hdiff]
    intro c hc d hd hcol
    rw [mem_filter] at hc hd
    exact L.eq_of_entry_eq_of_snd_eq hc.1 hd.1 (hc.2.trans hd.2.symm) hcol

/-! ### Standardization -/

/-- Ranking the elements of `s` by an injective key numbers them `0, …, #s - 1`, each once. -/
theorem card_filter_card_filter_lt_eq {α β : Type*} [LinearOrder β]
    (s : Finset α) (f : α → β) (hf : Set.InjOn f s) (k : ℕ) :
    #{c ∈ s | #{d ∈ s | f d < f c} = k} = if k < #s then 1 else 0 := by
  classical
  set r : α → ℕ := fun c => #{d ∈ s | f d < f c}
  have hlt : ∀ {c d}, c ∈ s → f c < f d → r c < r d := by
    intro c d hc h
    refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans h⟩
    · simpa using hsub (mem_filter.2 ⟨hc, h⟩)
  have hinj : Set.InjOn r s := by
    intro c hc d hd h
    rcases lt_trichotomy (f c) (f d) with h' | h' | h'
    · exact absurd h (hlt hc h').ne
    · exact hf hc hd h'
    · exact absurd h (hlt hd h').ne'
  have hcard : ∀ {c}, c ∈ s → r c < #s := fun {c} hc =>
    card_lt_card ⟨filter_subset _ _, fun hsub => by simpa using hsub hc⟩
  have himage : s.image r = range #s := by
    refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 hk
      exact mem_range.2 (hcard hc)
    · rw [card_image_of_injOn hinj, card_range]
  change #{c ∈ s | r c = k} = _
  split_ifs with hk
  · rw [← mem_range, ← himage, mem_image] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    refine card_eq_one.2 ⟨c, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hc, rfl⟩, ?_⟩⟩
    intro d hd
    rw [mem_filter] at hd
    exact hinj hd.1 hc hd.2
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun c hc h => hk (h ▸ hcard hc))

/-- The standardization `st(L)` of a semistandard tableau `L` (Definition A1.3.5, p. 433) is a
standard tableau of the same shape: its entries are `0, …, N - 1` (the book's `1, …, N`), each
once, `N = |λ/μ|`. -/
@[enumerative_combinatorics "lem_7A1_3_p433_standardization_standard"]
theorem isSkewStandardTableau_standardization (L : SkewSemistandardYoungTableau lam mu) :
    IsSkewStandardTableau L.standardization := by
  intro k
  have hinj : Set.InjOn L.stdKey (lam.cells \ mu.cells : Finset (ℕ × ℕ)) := by
    intro c hc d hd h
    simp only [SkewSemistandardYoungTableau.stdKey, toLex_inj, Prod.mk.injEq] at h
    exact L.eq_of_entry_eq_of_snd_eq hc hd h.1 h.2
  have hones : onesExp #(lam.cells \ mu.cells) k =
      if k < #(lam.cells \ mu.cells) then 1 else 0 := by
    simp [onesExp, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [SkewSemistandardYoungTableau.content, hones,
    ← card_filter_card_filter_lt_eq _ _ hinj k]
  congr 1
  refine filter_congr fun c hc => ?_
  change (if (c.1, c.2) ∈ lam.cells \ mu.cells then _ else 0) = k ↔ _
  rw [if_pos hc]

end

end EnumerativeCombinatorics
