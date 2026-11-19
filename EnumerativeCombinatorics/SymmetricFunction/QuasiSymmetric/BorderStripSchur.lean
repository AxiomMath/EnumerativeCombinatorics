/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Basic
public import EnumerativeCombinatorics.YoungTableau.SkewTableau
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.RowInsertion
public import EnumerativeCombinatorics.Permutation.PatternAvoidance
public import EnumerativeCombinatorics.PPartition.SkewSchurFundamental
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.RSKDescent
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric

/-!
# Border strips and their Schur functions (Sections 7.23-7.24)

The cells of `borderStrip α = (λ, μ)` row by row (p. 383): with `s_k = α_1 + ⋯ + α_k`, row
`ℓ - 1 - k` (from the top, from `0`) of `λ/μ` consists of the columns
`s_k - k, …, s_{k+1} - k - 1`. From this, `B_α` is a border strip, has `α_{ℓ - r}` cells in row
`r`, and has `n` cells (`isBorderStrip_borderStrip`, `card_row_borderStrip`,
`card_borderStrip_cells`).

From Section 7.23 "Applications to permutation enumeration" of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999), pp. 383-384: the border strip `B_α` of a composition
`α` is a border strip with `α_i` squares in row `ℓ - i + 1` (p. 383); the Jordan–Hölder set of
`B_α` with its Schur labeling is `{w ∈ 𝔖_n : co(w⁻¹) = α}` (Lemma 7.23.3); hence
`s_{B_α} = ∑_{co(w⁻¹) = α} L_{co(w)}` (Corollary 7.23.4) and
`∑_{λ ⊢ n} s_λ(x) s_λ(y) = ∑_{α ∈ Comp(n)} L_α(x) s_{B_α}(y)` (Corollary 7.23.5, (7.116)).

Corollaries 7.23.6-7.23.8 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
Section 7.23 "Applications to permutation enumeration", pp. 384-385: the expansion
`f = ∑_{α ∈ Comp(n)} ⟨f, s_{B_α}⟩ L_α` of a symmetric function of degree `n` in the fundamental
quasisymmetric functions, the expansion of `∑_{λ ⊢ n} s_λ(x) s_λ(y)` in the products
`L_α(x) L_β(y)`, and the count of the permutations with prescribed descent sets of `w` and
`w⁻¹` as the scalar product `⟨s_{B_α}, s_{B_β}⟩`. A helper records that the skew Schur function
of the border strip `B_α` lies in `Λⁿ`.

## Conventions

* Rows and columns are `0`-indexed, rows numbered from the top: the book's row `ℓ - i + 1` is
  row `ℓ - i` here, and the book's `α_i` is `α.blocks[i - 1]`.
* The poset `P_{λ/μ}` (p. 360) is `SkewCells λ μ`, ordered componentwise, and its Schur
  labeling is `schurLabeling λ μ`, with labels `0, …, |λ/μ| - 1` (the book's `1, …, n`); for
  `B_α` it is transported to `Fin n` along `|B_α| = n`.
* `L(P, ω)` is Chapter 3's `jordanHolderSet ω`: `w ∈ L(P, ω)` iff `t ↦ w⁻¹ (ω t)` is
  order-preserving, i.e. the word `w 0, …, w (n - 1)` lists the labels along a linear
  extension.

* `s_{B_α}` is `skewSchurFun R (borderStrip α).1 (borderStrip α).2`, `L_α` is
  `fundamentalQSym R α`, `⟨f, g⟩` is `hallInner ℚ f g`, and `f(x) g(y)` is
  `xVars R f * yVars R g`.
* Corollary 7.23.8 is indexed by compositions: the book's `S, T ⊆ [n - 1]` are `S_α`, `S_β`
  (Chapter 1's `partialSumSet`), and `B_S = B_α`; `α ↦ S_α` is a bijection from `Comp(n)` onto
  the subsets of `[n - 1]` (Chapter 1's `bijOn_partialSumSet`). Descent sets are `1`-based.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- For a weakly decreasing list, `diagramOfRowLens` is `YoungDiagram.ofRowLens`. -/
theorem diagramOfRowLens_eq_ofRowLens {l : List ℕ} (hl : l.SortedGE) :
    diagramOfRowLens l = YoungDiagram.ofRowLens l hl := by
  unfold diagramOfRowLens
  congr 1
  refine List.Perm.eq_of_sortedGE
    (List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)) hl ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq]

/-- `diagramOfRowLens` only depends on the multiset of row lengths. -/
theorem diagramOfRowLens_reverse (l : List ℕ) :
    diagramOfRowLens l.reverse = diagramOfRowLens l := by
  simp only [diagramOfRowLens, Multiset.coe_reverse]

/-- The cells of `diagramOfRowLens` of the values `f 0, …, f (ℓ - 1)` of a function that is
weakly increasing on `[0, ℓ)`: row `r < ℓ` has length `f (ℓ - 1 - r)`. -/
theorem mem_diagramOfRowLens_map_range {ℓ : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i j, i ≤ j → j < ℓ → f i ≤ f j) (c : ℕ × ℕ) :
    c ∈ diagramOfRowLens ((List.range ℓ).map f) ↔ c.1 < ℓ ∧ c.2 < f (ℓ - 1 - c.1) := by
  have hs : ((List.range ℓ).map f).reverse.SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_reverse, List.pairwise_map]
    refine (List.pairwise_lt_range (n := ℓ)).imp_of_mem ?_
    intro a b _ hb hab
    exact hf a b hab.le (List.mem_range.mp hb)
  rw [← diagramOfRowLens_reverse, diagramOfRowLens_eq_ofRowLens hs, YoungDiagram.mem_ofRowLens]
  simp [List.getElem_reverse]

/-- Partial sums of a list of positive numbers grow by at least one per term. -/
theorem sum_take_add_sub_le_sum_take {b : List ℕ} (hb : ∀ x ∈ b, 1 ≤ x) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ b.length) : (b.take i).sum + (j - i) ≤ (b.take j).sum := by
  induction j with
  | zero => simp_all
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | h
    · simp
    · have h1 := ih (by omega) (by omega)
      have h2 := List.sum_take_succ b j (by omega)
      have h3 := hb _ (List.getElem_mem (l := b) (n := j) (by omega))
      omega

/-- `s_{i+1} - i` is weakly increasing in `i < ℓ`. -/
theorem sum_take_succ_sub_mono {n : ℕ} (α : Composition n) : ∀ i j, i ≤ j → j < α.length →
    (α.blocks.take (i + 1)).sum - i ≤ (α.blocks.take (j + 1)).sum - j := by
  intro i j hij hj
  have := sum_take_add_sub_le_sum_take (b := α.blocks) (fun x hx => α.one_le_blocks hx)
    (i := i + 1) (j := j + 1) (by omega) (by simp [Composition.length] at hj ⊢; omega)
  omega

/-- `s_i - i` is weakly increasing in `i < ℓ`. -/
theorem sum_take_sub_mono {n : ℕ} (α : Composition n) : ∀ i j, i ≤ j → j < α.length →
    (α.blocks.take i).sum - i ≤ (α.blocks.take j).sum - j := by
  intro i j hij hj
  have := sum_take_add_sub_le_sum_take (b := α.blocks) (fun x hx => α.one_le_blocks hx)
    (i := i) (j := j) hij (by simp [Composition.length] at hj ⊢; omega)
  omega

/-- The cells of `λ` for `borderStrip α = (λ, μ)`: row `r` (with `r + k + 1 = ℓ`) has length
`s_{k+1} - k`. -/
theorem mem_borderStrip_fst_iff {n : ℕ} (α : Composition n) {r j k : ℕ}
    (h : r + k + 1 = α.length) :
    (r, j) ∈ (borderStrip α).1 ↔ j < (α.blocks.take (k + 1)).sum - k := by
  simp only [borderStrip]
  rw [mem_diagramOfRowLens_map_range (sum_take_succ_sub_mono α)]
  simp only [show α.length - 1 - r = k by omega]
  omega

/-- The cells of `μ` for `borderStrip α = (λ, μ)`: row `r` (with `r + k + 1 = ℓ`) has length
`s_k - k`. -/
theorem mem_borderStrip_snd_iff {n : ℕ} (α : Composition n) {r j k : ℕ}
    (h : r + k + 1 = α.length) :
    (r, j) ∈ (borderStrip α).2 ↔ j < (α.blocks.take k).sum - k := by
  simp only [borderStrip]
  rw [mem_diagramOfRowLens_map_range (sum_take_sub_mono α)]
  simp only [show α.length - 1 - r = k by omega]
  omega

/-- No cell of `λ` or `μ` lies in a row `r ≥ ℓ`. -/
theorem lt_length_of_mem_borderStrip_fst {n : ℕ} (α : Composition n) {c : ℕ × ℕ}
    (hc : c ∈ (borderStrip α).1) : c.1 < α.length := by
  simp only [borderStrip] at hc
  exact ((mem_diagramOfRowLens_map_range (sum_take_succ_sub_mono α) c).mp hc).1

/-- No cell of `μ` lies in a row `r ≥ ℓ`. -/
theorem lt_length_of_mem_borderStrip_snd {n : ℕ} (α : Composition n) {c : ℕ × ℕ}
    (hc : c ∈ (borderStrip α).2) : c.1 < α.length := by
  simp only [borderStrip] at hc
  exact ((mem_diagramOfRowLens_map_range (sum_take_sub_mono α) c).mp hc).1

/-- The partial sums `s_k` of a composition satisfy `k + 1 ≤ s_{k+1}` and `s_k < s_{k+1}`
for `k < ℓ`. -/
theorem sum_take_succ_bounds {n : ℕ} (α : Composition n) {k : ℕ} (hk : k < α.length) :
    k + 1 ≤ (α.blocks.take (k + 1)).sum ∧
      (α.blocks.take k).sum + 1 ≤ (α.blocks.take (k + 1)).sum := by
  have hlen : α.blocks.length = α.length := rfl
  have h1 := sum_take_add_sub_le_sum_take (b := α.blocks) (fun x hx => α.one_le_blocks hx)
    (i := 0) (j := k + 1) (by omega) (by omega)
  have h2 := sum_take_add_sub_le_sum_take (b := α.blocks) (fun x hx => α.one_le_blocks hx)
    (i := k) (j := k + 1) (by omega) (by omega)
  simp at h1
  omega

/-- The cells of `λ/μ` in row `r` (with `r + k + 1 = ℓ`) are the columns
`s_k - k, …, s_{k+1} - k - 1`. -/
theorem mem_borderStrip_cells_iff {n : ℕ} (α : Composition n) {r j k : ℕ}
    (h : r + k + 1 = α.length) :
    (r, j) ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells ↔
      (α.blocks.take k).sum - k ≤ j ∧ j < (α.blocks.take (k + 1)).sum - k := by
  rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_borderStrip_fst_iff α h,
    mem_borderStrip_snd_iff α h]
  omega

/-- `∑_{r < |l|} l.getD r 0 = l.sum`. -/
theorem sum_range_length_getD_eq_sum (l : List ℕ) : ∑ r ∈ range l.length, l.getD r 0 = l.sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, sum_range_succ, List.sum_append,
      List.sum_singleton, ← ih]
    congr 1
    · refine sum_congr rfl fun r hr => ?_
      rw [List.getD_append _ _ _ _ (mem_range.mp hr)]
    · simp

/-- `μ ⊆ λ` for `borderStrip α = (λ, μ)`. -/
theorem borderStrip_snd_le_fst {n : ℕ} (α : Composition n) :
    (borderStrip α).2 ≤ (borderStrip α).1 := by
  rw [← YoungDiagram.cells_subset_iff]
  rintro ⟨r, j⟩ hc
  rw [YoungDiagram.mem_cells] at hc ⊢
  have hr := lt_length_of_mem_borderStrip_snd α hc
  obtain ⟨k, hk⟩ : ∃ k, r + k + 1 = α.length := ⟨α.length - 1 - r, by omega⟩
  rw [mem_borderStrip_snd_iff α hk] at hc
  rw [mem_borderStrip_fst_iff α hk]
  have := sum_take_succ_bounds α (k := k) (by omega)
  omega

/-- A horizontal segment of cells of `S` is connected inside `S`. -/
theorem reflTransGen_cellAdj_row {S : Finset (ℕ × ℕ)} {r j₀ : ℕ} (j : ℕ) (hj : j₀ ≤ j)
    (hS : ∀ i, j₀ ≤ i → i ≤ j → (r, i) ∈ S) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ CellAdj a b) (r, j) (r, j₀) := by
  induction j, hj using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ j hj ih =>
    refine Relation.ReflTransGen.head ⟨hS _ (by omega) le_rfl, hS _ hj (by omega), ?_⟩
      (ih fun i hi hij => hS i hi (by omega))
    exact Or.inl ⟨rfl, Or.inr rfl⟩

/-- Every cell of `B_α` is joined to the cell `(ℓ - 1, 0)` by a path of edge-adjacent cells
of `B_α`. -/
theorem reflTransGen_borderStrip_base {n : ℕ} (α : Composition n) :
    ∀ k r j, r + k + 1 = α.length →
      (r, j) ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells →
      Relation.ReflTransGen
        (fun a b => a ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells ∧
          b ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells ∧ CellAdj a b)
        (r, j) (α.length - 1, 0) := by
  intro k
  induction k with
  | zero =>
    intro r j hk hc
    obtain rfl : r = α.length - 1 := by omega
    refine reflTransGen_cellAdj_row j (Nat.zero_le _) fun i _ hij => ?_
    rw [mem_borderStrip_cells_iff (k := 0) α hk] at hc ⊢
    simp only [List.take_zero, List.sum_nil, Nat.zero_sub, zero_le, true_and] at hc ⊢
    omega
  | succ k ih =>
    intro r j hk hc
    have hb := sum_take_succ_bounds α (k := k) (by omega)
    have hb' := sum_take_succ_bounds α (k := k + 1) (by omega)
    have hc' := (mem_borderStrip_cells_iff α hk).mp hc
    have hk' : r + 1 + k + 1 = α.length := by omega
    refine Relation.ReflTransGen.trans
      (reflTransGen_cellAdj_row (j₀ := (α.blocks.take (k + 1)).sum - (k + 1)) j hc'.1
        fun i hi hij => (mem_borderStrip_cells_iff α hk).mpr ⟨hi, by omega⟩) ?_
    have hmem : (r, (α.blocks.take (k + 1)).sum - (k + 1)) ∈
        (borderStrip α).1.cells \ (borderStrip α).2.cells :=
      (mem_borderStrip_cells_iff α hk).mpr ⟨le_rfl, by omega⟩
    have hmem' : (r + 1, (α.blocks.take (k + 1)).sum - (k + 1)) ∈
        (borderStrip α).1.cells \ (borderStrip α).2.cells :=
      (mem_borderStrip_cells_iff α hk').mpr ⟨by omega, by omega⟩
    exact Relation.ReflTransGen.head ⟨hmem, hmem', Or.inr ⟨rfl, Or.inl rfl⟩⟩
      (ih _ _ hk' hmem')

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open Finset

/-! ### The border strip `B_α` (p. 383) -/

/-- `B_α` is a border strip (p. 383): for a composition `α` of `n`, the skew shape
`borderStrip α = (λ, μ)` has `μ ⊆ λ`, and `λ/μ` is connected with no `2 × 2` square. -/
@[enumerative_combinatorics "lem_7_23_p383_borderStrip_isBorderStrip"]
theorem isBorderStrip_borderStrip {n : ℕ} (α : Composition n) :
    IsBorderStrip (borderStrip α).1 (borderStrip α).2 := by
  refine ⟨borderStrip_snd_le_fst α, ?_, ?_⟩
  · have hsymm : ∀ a b : ℕ × ℕ,
        (a ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells ∧
          b ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells ∧ CellAdj a b) →
        b ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells ∧
          a ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells ∧ CellAdj b a := by
      rintro a b ⟨ha, hb, h⟩
      refine ⟨hb, ha, ?_⟩
      unfold CellAdj at h ⊢
      omega
    have hbase : ∀ c ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells,
        Relation.ReflTransGen
          (fun a b => a ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells ∧
            b ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells ∧ CellAdj a b)
          c (α.length - 1, 0) := by
      rintro ⟨r, j⟩ hc
      have hr : r < α.length := by
        rw [mem_sdiff, YoungDiagram.mem_cells] at hc
        exact lt_length_of_mem_borderStrip_fst α hc.1
      exact reflTransGen_borderStrip_base α (α.length - 1 - r) r j (by omega) hc
    intro c hc d hd
    exact (hbase c hc).trans ((@Relation.ReflTransGen.stdSymm _ _ ⟨hsymm⟩).symm _ _ (hbase d hd))
  · rintro i j ⟨h1, -, h3, h4⟩
    have hi : i + 1 < α.length := by
      rw [mem_sdiff, YoungDiagram.mem_cells] at h3
      exact lt_length_of_mem_borderStrip_fst α h3.1
    obtain ⟨k, hk⟩ : ∃ k, i + 1 + k + 1 = α.length := ⟨α.length - 2 - i, by omega⟩
    have hk' : i + (k + 1) + 1 = α.length := by omega
    have h1' := (mem_borderStrip_cells_iff α hk').mp h1
    have h4' := (mem_borderStrip_cells_iff α hk).mp h4
    have hb := sum_take_succ_bounds α (k := k) (by omega)
    omega

/-- `B_α` has `α_i` squares in row `ℓ - i + 1` (p. 383): with `0`-indexed rows from the top,
row `r` of `λ/μ` has `α_{ℓ - r}` cells for `r < ℓ` (the `r`-th entry of the reversed
composition) and no cell for `r ≥ ℓ`. -/
@[enumerative_combinatorics "lem_7_23_p383_borderStrip_row_card"]
theorem card_row_borderStrip {n : ℕ} (α : Composition n) (r : ℕ) :
    #{c ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells | c.1 = r} =
      α.blocks.reverse.getD r 0 := by
  by_cases hr : r < α.length
  · obtain ⟨k, hk⟩ : ∃ k, r + k + 1 = α.length := ⟨α.length - 1 - r, by omega⟩
    have hlen : α.blocks.length = α.length := rfl
    have hs := List.sum_take_succ α.blocks k (by omega)
    have hle := sum_take_add_sub_le_sum_take (b := α.blocks) (fun x hx => α.one_le_blocks hx)
      (i := 0) (j := k) (by omega) (by omega)
    have hb := α.one_le_blocks (List.getElem_mem (l := α.blocks) (n := k) (by omega))
    have heq : {c ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells | c.1 = r} =
        (Ico ((α.blocks.take k).sum - k) ((α.blocks.take (k + 1)).sum - k)).map
          ⟨fun j => (r, j), fun a b hab => by simpa using hab⟩ := by
      ext ⟨a, j⟩
      simp only [mem_filter, mem_map, mem_Ico]
      constructor
      · rintro ⟨hc, rfl⟩
        exact ⟨j, (mem_borderStrip_cells_iff α hk).mp hc, rfl⟩
      · rintro ⟨j', hj', h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨(mem_borderStrip_cells_iff α hk).mpr hj', rfl⟩
    rw [heq, card_map, Nat.card_Ico, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_reverse]
    have : α.blocks.length - 1 - r = k := by omega
    simp only [this]
    simp at hle
    omega
  · rw [List.getD_eq_default _ _ (by simp [Composition.length] at hr ⊢; omega), card_eq_zero,
      filter_eq_empty_iff]
    rintro c hc rfl
    rw [mem_sdiff, YoungDiagram.mem_cells] at hc
    exact hr (lt_length_of_mem_borderStrip_fst α hc.1)

/-- `B_α` has `n` squares (p. 383): `|λ/μ| = α_1 + ⋯ + α_ℓ = n`. -/
@[enumerative_combinatorics "lem_7_23_p383_borderStrip_card"]
theorem card_borderStrip_cells {n : ℕ} (α : Composition n) :
    #((borderStrip α).1.cells \ (borderStrip α).2.cells) = n := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range α.length)]
  · simp_rw [card_row_borderStrip]
    have : α.length = α.blocks.reverse.length := by simp [Composition.length]
    rw [this, sum_range_length_getD_eq_sum, List.sum_reverse, α.blocks_sum]
  · intro c hc
    rw [coe_sdiff, Set.mem_sdiff, mem_coe, YoungDiagram.mem_cells] at hc
    exact mem_range.mpr (lt_length_of_mem_borderStrip_fst α hc.1)

/-! ### Lemma 7.23.3 and its corollaries (pp. 383-384) -/

/-! ### Partial sums of a composition -/

/-- The partial sums of a composition grow by at least one per part:
`s_i + (j - i) ≤ s_j` for `i ≤ j ≤ ℓ`. -/
theorem sizeUpTo_add_sub_le {n : ℕ} (α : Composition n) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ α.length) : α.sizeUpTo i + (j - i) ≤ α.sizeUpTo j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 := α.sizeUpTo_strict_mono (i := m) (by omega)
    have := ih (by omega)
    omega

/-- The `k`-th partial sum of a composition is at least `k`. -/
theorem le_sizeUpTo {n : ℕ} (α : Composition n) {k : ℕ} (hk : k ≤ α.length) :
    k ≤ α.sizeUpTo k := by
  simpa using sizeUpTo_add_sub_le α (Nat.zero_le k) hk

/-- For a composition `α` of `n` and `D ⊆ [n - 1]`, `co(D) = α` iff `D = S_α`. -/
theorem compOfSet_eq_iff {n : ℕ} {D : Finset ℕ} (hD : D ⊆ Icc 1 (n - 1)) (α : Composition n) :
    compOfSet n D = α ↔ D = partialSumSet α := by
  have hb : ∀ m : ℕ, m ∈ α.boundaries.map Fin.valEmbedding ↔
      m ∈ partialSumSet α ∨ m = 0 ∨ m = n := by
    intro m
    rw [partialSumSet_eq_sdiff]
    have := zero_insert_subset_map_boundaries α (x := m)
    simp only [mem_sdiff, mem_insert, mem_singleton] at this ⊢
    tauto
  have hiff : compOfSet n D = α ↔ (compOfSet n D).boundaries = α.boundaries := by
    refine ⟨fun h => h ▸ rfl, fun h => (compositionEquiv n).injective ?_⟩
    change (compOfSet n D).toCompositionAsSet = α.toCompositionAsSet
    ext1
    simpa [Composition.toCompositionAsSet_boundaries] using h
  rw [hiff, compOfSet, CompositionAsSet.toComposition_boundaries]
  constructor
  · intro h
    ext m
    constructor
    · intro hm
      have hm' := hD hm
      rw [mem_Icc] at hm'
      have : (m : ℕ) ∈ α.boundaries.map Fin.valEmbedding := by
        rw [← h]
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
        exact ⟨⟨m, by omega⟩, Or.inr (Or.inr hm), rfl⟩
      rcases (hb m).1 this with h1 | h1 | h1 <;> first | exact h1 | omega
    · intro hm
      have hm3 := (hb m).2 (Or.inl hm)
      rw [← h] at hm3
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hm3
      obtain ⟨i, hi, rfl⟩ := hm3
      have hps := (partialSumSet_eq_sdiff α ▸ hm)
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hps
      tauto
  · rintro rfl
    ext i
    simp only [mem_filter, mem_univ, true_and]
    have := hb i
    simp only [mem_map, Fin.valEmbedding_apply] at this
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := this.2 (by tauto)
      exact (Fin.ext hji) ▸ hj
    · intro hi
      have := this.1 ⟨i, hi, rfl⟩
      tauto

/-! ### The cells of `B_α` -/

/-- The cells of `diagramOfRowLens l` for a weakly increasing `l`: its rows are those of `l`
read backwards. -/
theorem mem_diagramOfRowLens_of_sortedLE {l : List ℕ} (hl : l.SortedLE) {c : ℕ × ℕ} :
    c ∈ (diagramOfRowLens l).cells ↔
      ∃ h : c.1 < l.length, c.2 < l.reverse[c.1]'(by simpa using h) := by
  have hsort : ((l : Multiset ℕ).sort (· ≥ ·)) = l.reverse :=
    List.Perm.eq_of_sortedGE (List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _))
      (List.sortedGE_reverse.mpr hl)
      (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; exact (Multiset.coe_reverse l).symm)
  unfold diagramOfRowLens
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
  simp only [hsort, List.length_reverse]

/-- The cells of `B_α` (p. 383): with `k = ℓ - 1 - r`, the cell `(r, j)` lies in `B_α` iff
`r < ℓ` and `s_k ≤ j + k < s_{k+1}`. -/
theorem mem_borderStrip_cells_iff_sizeUpTo {n : ℕ} (α : Composition n) (c : ℕ × ℕ) :
    c ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells ↔
      c.1 < α.length ∧ α.sizeUpTo (α.length - 1 - c.1) ≤ c.2 + (α.length - 1 - c.1) ∧
        c.2 + (α.length - 1 - c.1) < α.sizeUpTo (α.length - 1 - c.1 + 1) := by
  have hl1 : ((List.range α.length).map fun k => (α.blocks.take (k + 1)).sum - k).SortedLE := by
    rw [List.sortedLE_iff_pairwise, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := α.length))
    intro a b ha hb hab
    simp only [List.mem_range] at ha hb
    have := sizeUpTo_add_sub_le α (i := a + 1) (j := b + 1) (by omega) (by omega)
    have h2 := le_sizeUpTo α (k := a + 1) (by omega)
    change α.sizeUpTo (a + 1) - a ≤ α.sizeUpTo (b + 1) - b
    omega
  have hl2 : ((List.range α.length).map fun k => (α.blocks.take k).sum - k).SortedLE := by
    rw [List.sortedLE_iff_pairwise, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := α.length))
    intro a b ha hb hab
    simp only [List.mem_range] at ha hb
    have := sizeUpTo_add_sub_le α (i := a) (j := b) (by omega) (by omega)
    have h2 := le_sizeUpTo α (k := a) (by omega)
    change α.sizeUpTo a - a ≤ α.sizeUpTo b - b
    omega
  simp only [Finset.mem_sdiff, borderStrip, mem_diagramOfRowLens_of_sortedLE hl1,
    mem_diagramOfRowLens_of_sortedLE hl2, List.getElem_reverse, List.getElem_map,
    List.getElem_range, List.length_map, List.length_range]
  change (∃ h : c.1 < α.length, c.2 < α.sizeUpTo (α.length - 1 - c.1 + 1) - _) ∧
    ¬ (∃ h : c.1 < α.length, c.2 < α.sizeUpTo (α.length - 1 - c.1) - _) ↔ _
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have k1 := le_sizeUpTo α (k := α.length - 1 - c.1) (by omega)
    have k2 := le_sizeUpTo α (k := α.length - 1 - c.1 + 1) (by omega)
    refine ⟨h1, ?_, by omega⟩
    by_contra h4
    exact h3 ⟨h1, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    have k1 := le_sizeUpTo α (k := α.length - 1 - c.1) (by omega)
    have k2 := le_sizeUpTo α (k := α.length - 1 - c.1 + 1) (by omega)
    refine ⟨⟨h1, by omega⟩, ?_⟩
    rintro ⟨_, h4⟩
    omega

/-! ### The Schur labeling of `B_α` -/

/-- The label `j + k` of the cell `(ℓ - 1 - k, j)` of `B_α` grows along the order in which the
Schur labeling numbers the cells (by column, then from the bottom up). -/
theorem lt_of_schurCellEquiv_lt_borderStrip {n : ℕ} (α : Composition n)
    {c d : SkewCells (borderStrip α).1 (borderStrip α).2}
    (hcd : schurCellEquiv _ _ c < schurCellEquiv _ _ d) :
    c.1.2 + (α.length - 1 - c.1.1) < d.1.2 + (α.length - 1 - d.1.1) := by
  have hc := (mem_borderStrip_cells_iff_sizeUpTo α c.1).1 c.2
  have hd := (mem_borderStrip_cells_iff_sizeUpTo α d.1).1 d.2
  have h : c.1.2 < d.1.2 ∨ (c.1.2 = d.1.2 ∧ d.1.1 < c.1.1) := by
    change toLex (c.1.2, OrderDual.toDual c.1.1) < toLex (d.1.2, OrderDual.toDual d.1.1) at hcd
    rw [Prod.Lex.toLex_lt_toLex] at hcd
    simpa using hcd
  rcases h with h1 | ⟨h1, h2⟩
  · by_contra hlt
    have hk : α.length - 1 - d.1.1 + 1 ≤ α.length - 1 - c.1.1 := by omega
    have := sizeUpTo_add_sub_le α hk (by omega)
    omega
  · omega

/-- The Schur labeling of `B_α` gives the cell `(ℓ - 1 - k, j)` the label `j + k`. -/
theorem schurLabeling_borderStrip_val {n : ℕ} (α : Composition n)
    (h : Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2) = n)
    (c : SkewCells (borderStrip α).1 (borderStrip α).2) :
    (schurLabeling (borderStrip α).1 (borderStrip α).2 c : ℕ) =
      c.1.2 + (α.length - 1 - c.1.1) := by
  set e := schurCellEquiv (borderStrip α).1 (borderStrip α).2
  set iso := Fintype.orderIsoFinOfCardEq (SchurKeyCells (borderStrip α).1 (borderStrip α).2)
    (Fintype.card_congr e).symm
  have hlab : ∀ d : SkewCells (borderStrip α).1 (borderStrip α).2,
      d.1.2 + (α.length - 1 - d.1.1) <
        Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2) := by
    intro d
    have hd := (mem_borderStrip_cells_iff_sizeUpTo α d.1).1 d.2
    have := α.monotone_sizeUpTo (show α.length - 1 - d.1.1 + 1 ≤ α.length by omega)
    rw [α.sizeUpTo_length] at this
    omega
  let F : Fin (Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2)) →
      Fin (Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2)) :=
    fun x => ⟨(e.symm (iso x)).1.2 + (α.length - 1 - (e.symm (iso x)).1.1), hlab _⟩
  have hF : StrictMono F := by
    intro x y hxy
    refine Fin.mk_lt_mk.2 (lt_of_schurCellEquiv_lt_borderStrip α ?_)
    simpa [e] using iso.strictMono hxy
  have := congrArg Fin.val (congrFun hF.eq_id (iso.symm (e c)))
  rw [show schurLabeling (borderStrip α).1 (borderStrip α).2 c = iso.symm (e c) from rfl]
  simpa [F] using this.symm

/-! ### Descents -/

section Descents

variable {n : ℕ} (g : Fin n → Fin n)

/-- `x + 1 ∈ D(g)` iff `g (x + 1) < g x`. -/
theorem succ_mem_descentSet_iff_exists (x : ℕ) :
    x + 1 ∈ descentSet g ↔ ∃ h : x + 1 < n, g ⟨x + 1, h⟩ < g ⟨x, by omega⟩ := by
  refine ⟨fun hx => ?_, fun ⟨h, hlt⟩ =>
    (succ_mem_descentSet_iff g (i := ⟨x, by omega⟩) (j := ⟨x + 1, h⟩) rfl).2 hlt⟩
  have h := (bounds_of_mem_descentSet hx).2
  exact ⟨h, (succ_mem_descentSet_iff g (i := ⟨x, by omega⟩) (j := ⟨x + 1, h⟩) rfl).1 hx⟩

variable {g}

/-- If no position in `(a, b]` is a descent of `g`, then `g a ≤ g b`. -/
theorem le_of_forall_notMem_descentSet {a b : Fin n} (hab : a ≤ b)
    (h : ∀ x, (a : ℕ) < x → x ≤ b → x ∉ descentSet g) : g a ≤ g b := by
  have key : ∀ m (hm : (a : ℕ) + m < n), (a : ℕ) + m ≤ b → g a ≤ g ⟨a + m, hm⟩ := by
    intro m
    induction m with
    | zero => exact fun _ _ => (congrArg g (Fin.ext (by simp))).le
    | succ m ih =>
      intro hm hmb
      refine (ih (by omega) (by omega)).trans ?_
      have hx := h (a + m + 1) (by omega) (by omega)
      rw [succ_mem_descentSet_iff_exists] at hx
      exact not_lt.1 fun h' => hx ⟨hm, h'⟩
  have := key (b - a) (by omega) (by omega)
  rwa [show (⟨a + (b - a), by omega⟩ : Fin n) = b from Fin.ext (by simp; omega)] at this

/-- If every position in `(b, a]` is a descent of `g`, then `g a ≤ g b`. -/
theorem le_of_forall_mem_descentSet {a b : Fin n} (hba : b ≤ a)
    (h : ∀ x, (b : ℕ) < x → x ≤ a → x ∈ descentSet g) : g a ≤ g b := by
  have key : ∀ m (hm : (b : ℕ) + m < n), (b : ℕ) + m ≤ a → g ⟨b + m, hm⟩ ≤ g b := by
    intro m
    induction m with
    | zero => exact fun _ _ => (congrArg g (Fin.ext (by simp))).le
    | succ m ih =>
      intro hm hma
      refine le_trans ?_ (ih (by omega) (by omega))
      have hx := h (b + m + 1) (by omega) (by omega)
      rw [succ_mem_descentSet_iff_exists] at hx
      exact hx.2.le
  have := key (a - b) (by omega) (by omega)
  rwa [show (⟨b + (a - b), by omega⟩ : Fin n) = a from Fin.ext (by simp; omega)] at this

end Descents

/-- `m ∈ S_α` iff `m = s_k` for some `1 ≤ k < ℓ`. -/
theorem mem_partialSumSet_iff {n : ℕ} (α : Composition n) (m : ℕ) :
    m ∈ partialSumSet α ↔ ∃ k, 1 ≤ k ∧ k < α.length ∧ α.sizeUpTo k = m := by
  simp only [partialSumSet, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨k, hk1, hk2, rfl⟩
    refine ⟨k - 1, by omega, ?_⟩
    change α.sizeUpTo (k - 1 + 1) = α.sizeUpTo k
    congr 1
    omega

/-! ### Lemma 7.23.3 -/

/-- The cell `(ℓ - 1 - k, j)` lies in `B_α` when `k < ℓ` and `s_k ≤ j + k < s_{k+1}`. -/
theorem mem_borderStrip_cells_of {n : ℕ} (α : Composition n) {k j : ℕ} (hk : k < α.length)
    (h1 : α.sizeUpTo k ≤ j + k) (h2 : j + k < α.sizeUpTo (k + 1)) :
    (α.length - 1 - k, j) ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells := by
  rw [mem_borderStrip_cells_iff_sizeUpTo]
  simp only [show α.length - 1 - (α.length - 1 - k) = k by omega]
  exact ⟨by omega, h1, h2⟩

/-- The Schur labeling of `B_α`, transported to `Fin n`, gives the cell `(ℓ - 1 - k, j)` the
label `j + k`. -/
theorem schurLabeling_trans_finCongr_borderStrip_val {n : ℕ} (α : Composition n)
    (h : Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2) = n)
    (c : SkewCells (borderStrip α).1 (borderStrip α).2) :
    ((schurLabeling (borderStrip α).1 (borderStrip α).2).trans (finCongr h) c : ℕ) =
      c.1.2 + (α.length - 1 - c.1.1) := by
  simp [schurLabeling_borderStrip_val α h]

/-- If `t ↦ g (ω t)` is order-preserving on `B_α`, then `D(g) ⊆ S_α`. -/
theorem descentSet_subset_partialSumSet_of_monotone {n : ℕ} (α : Composition n)
    (h : Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2) = n) {g : Fin n → Fin n}
    (hmon : Monotone
      (g ∘ ((schurLabeling (borderStrip α).1 (borderStrip α).2).trans (finCongr h)))) :
    descentSet g ⊆ partialSumSet α := by
  have hω := schurLabeling_trans_finCongr_borderStrip_val α h
  set ω := (schurLabeling (borderStrip α).1 (borderStrip α).2).trans (finCongr h)
  have hsn : α.sizeUpTo α.length = n := α.sizeUpTo_length
  intro x hx
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := by
    have := descentSet_subset_Icc g hx
    rw [mem_Icc] at this
    exact ⟨x - 1, by omega⟩
  obtain ⟨hy, hlt⟩ := (succ_mem_descentSet_iff_exists g y).1 hx
  have hy0 : y < n := by omega
  have hk1 := α.sizeUpTo_index_le ⟨y, hy0⟩
  have hk2 := α.lt_sizeUpTo_index_succ ⟨y, hy0⟩
  have hkl := (α.index ⟨y, hy0⟩).isLt
  simp only [Fin.val_succ] at hk1 hk2
  generalize (α.index ⟨y, hy0⟩ : ℕ) = k at hk1 hk2 hkl
  have kk := le_sizeUpTo α (k := k) (by omega)
  by_cases hyk : y + 1 < α.sizeUpTo (k + 1)
  · exfalso
    have hc := mem_borderStrip_cells_of α hkl (j := y - k) (by omega) (by omega)
    have hd := mem_borderStrip_cells_of α hkl (j := y + 1 - k) (by omega) (by omega)
    have hle := hmon (a := ⟨_, hc⟩) (b := ⟨_, hd⟩)
      (Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩))
    simp only [Function.comp] at hle
    rw [show ω ⟨_, hc⟩ = ⟨y, by omega⟩ from Fin.ext (by rw [hω]; simp; omega),
      show ω ⟨_, hd⟩ = ⟨y + 1, hy⟩ from Fin.ext (by rw [hω]; simp; omega)] at hle
    exact absurd hlt (not_lt.2 hle)
  · rw [mem_partialSumSet_iff]
    have hkl' : k + 1 < α.length := by
      by_contra hcon
      have : k + 1 = α.length := by omega
      rw [this] at hk2 hyk
      omega
    exact ⟨k + 1, by omega, hkl', by omega⟩

/-- If `t ↦ g (ω t)` is order-preserving on `B_α` and `g` is injective, then `S_α ⊆ D(g)`. -/
theorem partialSumSet_subset_descentSet_of_monotone {n : ℕ} (α : Composition n)
    (h : Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2) = n) {g : Fin n → Fin n}
    (hg : Function.Injective g)
    (hmon : Monotone
      (g ∘ ((schurLabeling (borderStrip α).1 (borderStrip α).2).trans (finCongr h)))) :
    partialSumSet α ⊆ descentSet g := by
  have hω := schurLabeling_trans_finCongr_borderStrip_val α h
  set ω := (schurLabeling (borderStrip α).1 (borderStrip α).2).trans (finCongr h)
  have hsn : α.sizeUpTo α.length = n := α.sizeUpTo_length
  intro x hx
  obtain ⟨k, hk1, hk2, rfl⟩ := (mem_partialSumSet_iff α _).1 hx
  have kk := le_sizeUpTo α (k := k) (by omega)
  have hlt := α.sizeUpTo_strict_mono (i := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hlt
  have hkn := sizeUpTo_add_sub_le α (le_of_lt hk2) le_rfl
  have hc := mem_borderStrip_cells_of α hk2 (j := α.sizeUpTo k - k) (by omega)
    (α.sizeUpTo_strict_mono hk2 |>.trans_le' (by omega))
  have hd := mem_borderStrip_cells_of α (k := k - 1) (by omega) (j := α.sizeUpTo k - k)
    (by omega) (by rw [show k - 1 + 1 = k by omega]; omega)
  have hle := hmon (a := ⟨_, hc⟩) (b := ⟨_, hd⟩)
    (Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩))
  simp only [Function.comp] at hle
  have hne : ω ⟨_, hc⟩ ≠ ω ⟨_, hd⟩ := fun he => by
    have := congrArg Fin.val he
    rw [hω, hω] at this
    simp at this
    omega
  have hlt' := lt_of_le_of_ne hle (hg.ne hne)
  rw [show α.sizeUpTo k = (α.sizeUpTo k - 1) + 1 by omega, succ_mem_descentSet_iff_exists]
  refine ⟨by omega, ?_⟩
  rwa [show ω ⟨_, hc⟩ = ⟨α.sizeUpTo k - 1 + 1, by omega⟩ from
      Fin.ext (by rw [hω]; simp; omega),
    show ω ⟨_, hd⟩ = ⟨α.sizeUpTo k - 1, by omega⟩ from
      Fin.ext (by rw [hω]; simp; omega)] at hlt'

/-- If `D(g) = S_α`, then `t ↦ g (ω t)` is order-preserving on `B_α`. -/
theorem monotone_comp_schurLabeling_borderStrip_of_descentSet_eq {n : ℕ} (α : Composition n)
    (h : Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2) = n) {g : Fin n → Fin n}
    (hD : descentSet g = partialSumSet α) :
    Monotone (g ∘ ((schurLabeling (borderStrip α).1 (borderStrip α).2).trans (finCongr h))) := by
  have hω := schurLabeling_trans_finCongr_borderStrip_val α h
  set ω := (schurLabeling (borderStrip α).1 (borderStrip α).2).trans (finCongr h)
  have hsn : α.sizeUpTo α.length = n := α.sizeUpTo_length
  intro c d hcd
  have hcd' : c.1.1 ≤ d.1.1 ∧ c.1.2 ≤ d.1.2 := Prod.mk_le_mk.1 (Subtype.coe_le_coe.2 hcd)
  have hc := (mem_borderStrip_cells_iff_sizeUpTo α c.1).1 c.2
  have hd := (mem_borderStrip_cells_iff_sizeUpTo α d.1).1 d.2
  simp only [Function.comp]
  by_cases hrow : c.1.1 = d.1.1
  · refine le_of_forall_notMem_descentSet (Fin.le_iff_val_le_val.2 ?_) ?_
    · rw [hω, hω, hrow]
      omega
    · intro x hx1 hx2
      rw [hω] at hx1 hx2
      rw [hD, mem_partialSumSet_iff]
      rintro ⟨m, hm1, hm2, rfl⟩
      rcases le_or_gt m (α.length - 1 - c.1.1) with hm | hm
      · have := α.monotone_sizeUpTo hm
        omega
      · have := α.monotone_sizeUpTo (show α.length - 1 - c.1.1 + 1 ≤ m by omega)
        rw [hrow] at this
        omega
  · have hlt : c.1.1 < d.1.1 := lt_of_le_of_ne hcd'.1 hrow
    have hs := sizeUpTo_add_sub_le α
      (show α.length - 1 - d.1.1 + 1 ≤ α.length - 1 - c.1.1 by omega) (by omega)
    refine le_of_forall_mem_descentSet (Fin.le_iff_val_le_val.2 ?_) ?_
    · rw [hω, hω]
      omega
    · intro x hx1 hx2
      rw [hω] at hx1 hx2
      rw [hD, mem_partialSumSet_iff]
      refine ⟨x - d.1.2, by omega, by omega, ?_⟩
      have h1 := sizeUpTo_add_sub_le α
        (show α.length - 1 - d.1.1 + 1 ≤ x - d.1.2 by omega) (by omega)
      have h2 := sizeUpTo_add_sub_le α
        (show x - d.1.2 ≤ α.length - 1 - c.1.1 by omega) (by omega)
      omega

/-- `w ∈ L(P_{B_α}, ω)` iff `D(w⁻¹) = S_α`, for any injective `g` in place of `w⁻¹`: the map
`t ↦ g (ω t)` is order-preserving iff `D(g) = S_α`. -/
theorem monotone_comp_schurLabeling_borderStrip_iff {n : ℕ} (α : Composition n)
    (h : Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2) = n)
    {g : Fin n → Fin n} (hg : Function.Injective g) :
    Monotone (g ∘ ((schurLabeling (borderStrip α).1 (borderStrip α).2).trans (finCongr h))) ↔
      descentSet g = partialSumSet α :=
  ⟨fun hmon => (descentSet_subset_partialSumSet_of_monotone α h hmon).antisymm
      (partialSumSet_subset_descentSet_of_monotone α h hg hmon),
    monotone_comp_schurLabeling_borderStrip_of_descentSet_eq α h⟩

/-- **Lemma 7.23.3** for any proof `h` of `|B_α| = n`. -/
theorem jordanHolderSet_borderStrip_of_card {n : ℕ} (α : Composition n)
    (h : Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2) = n) :
    jordanHolderSet ((schurLabeling (borderStrip α).1 (borderStrip α).2).trans (finCongr h)) =
      univ.filter fun w => descentComp w⁻¹ = α := by
  ext w
  simp only [jordanHolderSet, mem_filter, mem_univ, true_and]
  rw [monotone_comp_schurLabeling_borderStrip_iff α h w.symm.injective, descentComp,
    Equiv.Perm.inv_def, compOfSet_eq_iff (descentSet_subset_Icc _)]

/-- **Lemma 7.23.3** (p. 383). For a composition `α` of `n` and the Schur labeling `ω` of
`P_{B_α}` (transported to the labels `Fin n`), the Jordan–Hölder set `L(P_{B_α}, ω_{B_α})`
consists of the permutations `w ∈ 𝔖_n` with `co(w⁻¹) = α`. -/
@[enumerative_combinatorics "lem_7_23_3"]
theorem jordanHolderSet_borderStrip {n : ℕ} (α : Composition n) :
    jordanHolderSet ((schurLabeling (borderStrip α).1 (borderStrip α).2).trans
        (finCongr ((Fintype.card_coe _).trans (card_borderStrip_cells α)))) =
      univ.filter fun w => descentComp w⁻¹ = α :=
  jordanHolderSet_borderStrip_of_card α _

/-- Transporting a labeling along `p = q` does not change `K_{P,ω}`. -/
theorem reversePOmegaGF_trans_finCongr (R : Type*) [CommRing R] {P : Type*} [PartialOrder P]
    [Fintype P] {p q : ℕ} (ω : P ≃ Fin p) (h : p = q) :
    reversePOmegaGF R (ω.trans (finCongr h)) = reversePOmegaGF R ω := by
  subst h
  simp

/-- **Corollary 7.23.4** (p. 384). For a composition `α` of `n`,
`s_{B_α} = ∑_{w ∈ 𝔖_n, co(w⁻¹) = α} L_{co(w)}`. -/
@[enumerative_combinatorics "cor_7_23_4"]
theorem skewSchurFun_borderStrip (R : Type*) [CommRing R] {n : ℕ} (α : Composition n) :
    skewSchurFun R (borderStrip α).1 (borderStrip α).2 =
      ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => descentComp w⁻¹ = α),
        fundamentalQSym R (descentComp w) := by
  have h : Fintype.card (SkewCells (borderStrip α).1 (borderStrip α).2) = n :=
    (Fintype.card_coe _).trans (card_borderStrip_cells α)
  rw [← reversePOmegaGF_schurLabeling R (isBorderStrip_borderStrip α).1,
    ← reversePOmegaGF_trans_finCongr R _ h, reversePOmegaGF_eq_sum_fundamentalQSym,
    jordanHolderSet_borderStrip_of_card α h]

/-- **Corollary 7.23.5**, (7.116) (p. 384). For `n ∈ ℕ`,
`∑_{λ ⊢ n} s_λ(x) s_λ(y) = ∑_{α ∈ Comp(n)} L_α(x) s_{B_α}(y)`. -/
@[enumerative_combinatorics "cor_7_23_5"]
theorem sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym_mul_skewSchurFun_borderStrip
    (R : Type*) [CommRing R] (n : ℕ) :
    ∑ μ : n.Partition, xVars R (schurFun R (youngDiagramOf μ)) *
        yVars R (schurFun R (youngDiagramOf μ)) =
      ∑ α : Composition n, xVars R (fundamentalQSym R α) *
        yVars R (skewSchurFun R (borderStrip α).1 (borderStrip α).2) := by
  rw [sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym,
    ← Finset.sum_fiberwise univ (fun w : Equiv.Perm (Fin n) => descentComp w⁻¹)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [skewSchurFun_borderStrip, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.mp hw).2]

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open Finset MvPowerSeries

noncomputable section

/-- For `α ∈ Comp(n)`, the skew Schur function `s_{B_α}` of the border strip `B_α` is a
symmetric function homogeneous of degree `n` (used on pp. 384-385 by Corollaries 7.23.6-7.23.8). -/
@[enumerative_combinatorics "lem_7_23_p384_borderStrip_mem"]
theorem skewSchurFun_borderStrip_mem_symmetricFunctionsDeg (R : Type*) [CommRing R] {n : ℕ}
    (α : Composition n) :
    skewSchurFun R (borderStrip α).1 (borderStrip α).2 ∈ symmetricFunctionsDeg R n := by
  have h := skewSchurFun_mem_symmetricFunctionsDeg R (isBorderStrip_borderStrip α).1
  rwa [card_borderStrip_cells] at h

/-- A series of `Λⁿ_R` lies in `Λ_R`. -/
theorem symmetricFunctions_mem_of_mem_symmetricFunctionsDeg {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPowerSeries ℕ R} (hf : f ∈ symmetricFunctionsDeg R n) : f ∈ symmetricFunctions R :=
  (Submodule.mem_inf.1 hf).1

/-- The scalar product is linear in its first argument on `Λ_R`. -/
theorem hallInner_finset_sum_smul_left {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (c : ι → R) (f : ι → MvPowerSeries ℕ R) (hf : ∀ i, f i ∈ symmetricFunctions R)
    {g : MvPowerSeries ℕ R} (hg : g ∈ symmetricFunctions R) :
    hallInner R (∑ i ∈ s, c i • f i) g = ∑ i ∈ s, c i * hallInner R (f i) g := by
  obtain ⟨B, hB⟩ := exists_bilinForm_hallInner R
  set F : symmetricFunctions R := ∑ i ∈ s, c i • (⟨f i, hf i⟩ : symmetricFunctions R) with hF
  have hcoe : (F : MvPowerSeries ℕ R) = ∑ i ∈ s, c i • f i := by
    rw [hF, AddSubmonoidClass.coe_finsetSum]
    rfl
  have key : hallInner R (F : MvPowerSeries ℕ R) g = B F ⟨g, hg⟩ := (hB F ⟨g, hg⟩).symm
  rw [hcoe] at key
  rw [key, hF, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, hB, smul_eq_mul]

/-- `s_λ ∈ Λⁿ` for `λ ⊢ n`. -/
theorem schurFun_mem_symmetricFunctionsDeg (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    schurFun R (youngDiagramOf μ) ∈ symmetricFunctionsDeg R n := by
  obtain ⟨b, hb⟩ := exists_basis_schurFun R n
  exact hb μ ▸ (b μ).2

/-- The Schur functions `s_λ`, `λ ⊢ n`, are linearly independent. -/
theorem linearIndependent_schurFun (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R fun μ : n.Partition => schurFun R (youngDiagramOf μ) := by
  obtain ⟨b, hb⟩ := exists_basis_schurFun R n
  have h : (fun μ : n.Partition => schurFun R (youngDiagramOf μ)) =
      (symmetricFunctionsDeg R n).subtype ∘ b := funext fun μ => (hb μ).symm
  rw [h]
  exact b.linearIndependent.map' _ (Submodule.ker_subtype _)

/-- The fundamental quasisymmetric functions `L_α`, `α ∈ Comp(n)`, are linearly independent. -/
theorem linearIndependent_fundamentalQSym (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R fun α : Composition n => fundamentalQSym R α := by
  obtain ⟨b, hb⟩ := exists_basis_fundamentalQSym R n
  have h : (fun α : Composition n => fundamentalQSym R α) = (qsymDeg R n).subtype ∘ b :=
    funext fun α => (hb α).symm
  rw [h]
  exact b.linearIndependent.map' _ (Submodule.ker_subtype _)

/-- `⟨s_λ, s_μ⟩ = δ_{λμ}` for `λ, μ ⊢ n`. -/
theorem hallInner_schurFun_of_partition (R : Type*) [CommRing R] {n : ℕ} (μ ν : n.Partition) :
    hallInner R (schurFun R (youngDiagramOf μ)) (schurFun R (youngDiagramOf ν)) =
      if μ = ν then 1 else 0 := by
  have h := hallInner_schurFun R ⟨n, μ⟩ ⟨n, ν⟩
  simp only at h
  rw [h]
  congr 1
  exact propext ⟨fun h => by simpa using h, fun h => h ▸ rfl⟩

/-- Every `g ∈ Λⁿ` is `g = ∑_{λ ⊢ n} ⟨g, s_λ⟩ s_λ`. -/
theorem eq_sum_hallInner_schurFun_smul_schurFun {R : Type*} [CommRing R] {n : ℕ}
    {g : MvPowerSeries ℕ R} (hg : g ∈ symmetricFunctionsDeg R n) :
    g = ∑ μ : n.Partition, hallInner R g (schurFun R (youngDiagramOf μ)) •
      schurFun R (youngDiagramOf μ) := by
  obtain ⟨b, hb⟩ := exists_basis_schurFun R n
  have hrepr : g = ∑ μ : n.Partition, b.repr ⟨g, hg⟩ μ • schurFun R (youngDiagramOf μ) := by
    have := congrArg Subtype.val (b.sum_repr ⟨g, hg⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb] at this
    exact this.symm
  have hcoef : ∀ ν : n.Partition,
      hallInner R g (schurFun R (youngDiagramOf ν)) = b.repr ⟨g, hg⟩ ν := by
    intro ν
    conv_lhs => rw [hrepr]
    rw [hallInner_finset_sum_smul_left _ _ _
      (fun μ => symmetricFunctions_mem_of_mem_symmetricFunctionsDeg
        (schurFun_mem_symmetricFunctionsDeg R μ))
      (symmetricFunctions_mem_of_mem_symmetricFunctionsDeg
        (schurFun_mem_symmetricFunctionsDeg R ν))]
    simp [hallInner_schurFun_of_partition]
  conv_lhs => rw [hrepr]
  simp only [hcoef]

/-- If `∑_i a_i(x) b_i(y) = 0` with the `b_i` linearly independent, then every `a_i` is `0`. -/
theorem eq_zero_of_sum_xVars_mul_yVars_eq_zero {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a b : ι → MvPowerSeries ℕ R) (hb : LinearIndependent R b)
    (h : ∑ i, xVars R (a i) * yVars R (b i) = 0) (i : ι) : a i = 0 := by
  ext d
  have hsum : ∑ j, coeff d (a j) • b j = 0 := by
    ext e
    have := congrArg (coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, e))) h
    simp only [map_sum, coeff_sumFinsuppEquivProdFinsupp_symm_xVars_mul_yVars, map_zero] at this
    simpa [smul_eq_mul] using this
  simpa using Fintype.linearIndependent_iff.1 hb _ hsum i

/-- Corollary 7.23.6 for a Schur function:
`s_λ = ∑_{α ∈ Comp(n)} ⟨s_λ, s_{B_α}⟩ L_α` for `λ ⊢ n`. -/
theorem schurFun_eq_sum_hallInner_borderStrip_smul_fundamentalQSym {n : ℕ} (μ : n.Partition) :
    schurFun ℚ (youngDiagramOf μ) = ∑ α : Composition n,
      hallInner ℚ (schurFun ℚ (youngDiagramOf μ))
          (skewSchurFun ℚ (borderStrip α).1 (borderStrip α).2) •
        fundamentalQSym ℚ α := by
  set s : n.Partition → MvPowerSeries ℕ ℚ := fun μ => schurFun ℚ (youngDiagramOf μ) with hs
  set B : Composition n → MvPowerSeries ℕ ℚ :=
    fun α => skewSchurFun ℚ (borderStrip α).1 (borderStrip α).2 with hB
  have hBmem : ∀ α, B α ∈ symmetricFunctionsDeg ℚ n := fun α =>
    skewSchurFun_borderStrip_mem_symmetricFunctionsDeg ℚ α
  have hcauchy := sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym_mul_skewSchurFun_borderStrip ℚ n
  have hexp : ∀ α, yVars ℚ (B α) = ∑ ν, hallInner ℚ (B α) (s ν) • yVars ℚ (s ν) := by
    intro α
    conv_lhs => rw [eq_sum_hallInner_schurFun_smul_schurFun (hBmem α)]
    simp [map_sum, map_smul, hs]
  have hrhs : ∑ α : Composition n, xVars ℚ (fundamentalQSym ℚ α) * yVars ℚ (B α) =
      ∑ ν, xVars ℚ (∑ α, hallInner ℚ (B α) (s ν) • fundamentalQSym ℚ α) * yVars ℚ (s ν) := by
    simp only [hexp, mul_sum, map_sum, map_smul, sum_mul, mul_smul_comm, smul_mul_assoc]
    exact sum_comm
  have hzero : ∑ ν, xVars ℚ (s ν - ∑ α, hallInner ℚ (B α) (s ν) • fundamentalQSym ℚ α) *
      yVars ℚ (s ν) = 0 := by
    simp only [map_sub, sub_mul, sum_sub_distrib, ← hrhs]
    exact sub_eq_zero.2 hcauchy
  have hμ := eq_zero_of_sum_xVars_mul_yVars_eq_zero _ _ (linearIndependent_schurFun ℚ n) hzero μ
  rw [sub_eq_zero] at hμ
  refine hμ.trans (sum_congr rfl fun α _ => ?_)
  rw [hallInner_comm ℚ (symmetricFunctions_mem_of_mem_symmetricFunctionsDeg (hBmem α))
    (symmetricFunctions_mem_of_mem_symmetricFunctionsDeg (schurFun_mem_symmetricFunctionsDeg ℚ μ))]

/-- Corollary 7.23.6 (p. 384): every `f ∈ Λⁿ` satisfies
`f = ∑_{α ∈ Comp(n)} ⟨f, s_{B_α}⟩ L_α`. -/
@[enumerative_combinatorics "cor_7_23_6"]
theorem eq_sum_hallInner_borderStrip_smul_fundamentalQSym {n : ℕ} (f : MvPowerSeries ℕ ℚ)
    (hf : f ∈ symmetricFunctionsDeg ℚ n) :
    f = ∑ α : Composition n,
      hallInner ℚ f (skewSchurFun ℚ (borderStrip α).1 (borderStrip α).2) •
        fundamentalQSym ℚ α := by
  have hf' := eq_sum_hallInner_schurFun_smul_schurFun hf
  have hcoef : ∀ α : Composition n,
      hallInner ℚ f (skewSchurFun ℚ (borderStrip α).1 (borderStrip α).2) =
        ∑ μ : n.Partition, hallInner ℚ f (schurFun ℚ (youngDiagramOf μ)) *
          hallInner ℚ (schurFun ℚ (youngDiagramOf μ))
            (skewSchurFun ℚ (borderStrip α).1 (borderStrip α).2) := by
    intro α
    conv_lhs => rw [hf']
    exact hallInner_finset_sum_smul_left _ _ _
      (fun μ => symmetricFunctions_mem_of_mem_symmetricFunctionsDeg
        (schurFun_mem_symmetricFunctionsDeg ℚ μ))
      (symmetricFunctions_mem_of_mem_symmetricFunctionsDeg
        (skewSchurFun_borderStrip_mem_symmetricFunctionsDeg ℚ α))
  simp only [hcoef, sum_smul, mul_smul]
  rw [sum_comm]
  conv_lhs => rw [hf']
  refine sum_congr rfl fun μ _ => ?_
  rw [← smul_sum, ← schurFun_eq_sum_hallInner_borderStrip_smul_fundamentalQSym]

/-- Corollary 7.23.7 (p. 385): `∑_{λ ⊢ n} s_λ(x) s_λ(y) =
∑_{α, β ∈ Comp(n)} ⟨s_{B_α}, s_{B_β}⟩ L_α(x) L_β(y)`. -/
@[enumerative_combinatorics "cor_7_23_7"]
theorem sum_schurFun_mul_schurFun_eq_sum_hallInner_borderStrip (n : ℕ) :
    ∑ μ : n.Partition, xVars ℚ (schurFun ℚ (youngDiagramOf μ)) *
        yVars ℚ (schurFun ℚ (youngDiagramOf μ)) =
      ∑ α : Composition n, ∑ β : Composition n,
        hallInner ℚ (skewSchurFun ℚ (borderStrip α).1 (borderStrip α).2)
            (skewSchurFun ℚ (borderStrip β).1 (borderStrip β).2) •
          (xVars ℚ (fundamentalQSym ℚ α) * yVars ℚ (fundamentalQSym ℚ β)) := by
  rw [sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym_mul_skewSchurFun_borderStrip]
  refine sum_congr rfl fun α _ => ?_
  conv_lhs => rw [eq_sum_hallInner_borderStrip_smul_fundamentalQSym _
    (skewSchurFun_borderStrip_mem_symmetricFunctionsDeg ℚ α)]
  simp only [map_sum, map_smul, mul_sum, mul_smul_comm]

/-- For `w ∈ 𝔖_n` and `γ ∈ Comp(n)`, `D(w) = S_γ` iff `co(w) = γ`. -/
theorem descentSet_eq_partialSumSet_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (γ : Composition n) :
    descentSet ⇑w = partialSumSet γ ↔ descentComp w = γ := by
  constructor
  · intro h
    rw [descentComp, h, compOfSet_partialSumSet]
  · intro h
    rw [← h, descentComp, partialSumSet_compOfSet (descentSet_subset_Icc ⇑w)]

/-- Corollary 7.23.8 (p. 385), indexed by compositions: for `α, β ∈ Comp(n)`, the number of
`w ∈ 𝔖_n` with `D(w⁻¹) = S_α` and `D(w) = S_β` is `⟨s_{B_α}, s_{B_β}⟩`. -/
@[enumerative_combinatorics "cor_7_23_8"]
theorem card_invDescentSet_descentSet_eq_hallInner {n : ℕ} (α β : Composition n) :
    ((univ.filter fun w : Equiv.Perm (Fin n) =>
        invDescentSet w = partialSumSet α ∧ descentSet ⇑w = partialSumSet β).card : ℚ) =
      hallInner ℚ (skewSchurFun ℚ (borderStrip α).1 (borderStrip α).2)
        (skewSchurFun ℚ (borderStrip β).1 (borderStrip β).2) := by
  set N : Composition n → Composition n → ℚ := fun γ δ =>
    ((univ.filter fun w : Equiv.Perm (Fin n) =>
      descentComp w⁻¹ = γ ∧ descentComp w = δ).card : ℚ) with hN
  set H : Composition n → Composition n → ℚ := fun γ δ =>
    hallInner ℚ (skewSchurFun ℚ (borderStrip γ).1 (borderStrip γ).2)
      (skewSchurFun ℚ (borderStrip δ).1 (borderStrip δ).2) with hH
  set L : Composition n → MvPowerSeries ℕ ℚ := fun γ => fundamentalQSym ℚ γ with hL
  -- Step 2: regroup the permutations by `(co(w⁻¹), co(w))`.
  have hregroup : ∑ w : Equiv.Perm (Fin n), xVars ℚ (L (descentComp w⁻¹)) *
      yVars ℚ (L (descentComp w)) =
      ∑ γ, ∑ δ, N γ δ • (xVars ℚ (L γ) * yVars ℚ (L δ)) := by
    rw [← sum_fiberwise univ (fun w : Equiv.Perm (Fin n) => (descentComp w⁻¹, descentComp w)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun γ _ => sum_congr rfl fun δ _ => ?_
    rw [sum_congr rfl (g := fun _ => xVars ℚ (L γ) * yVars ℚ (L δ)), sum_const, hN,
      Nat.cast_smul_eq_nsmul]
    · congr 2
      ext w
      simp
    · intro w hw
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hw
      rw [hw.1, hw.2]
  have h1 := sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym ℚ n
  have h2 := sum_schurFun_mul_schurFun_eq_sum_hallInner_borderStrip n
  have hzero : ∑ δ, xVars ℚ (∑ γ, (N γ δ - H γ δ) • L γ) * yVars ℚ (L δ) = 0 := by
    have : ∑ γ, ∑ δ, N γ δ • (xVars ℚ (L γ) * yVars ℚ (L δ)) =
        ∑ γ, ∑ δ, H γ δ • (xVars ℚ (L γ) * yVars ℚ (L δ)) := by
      rw [← hregroup]
      exact h1.symm.trans h2
    simp only [sub_smul, sum_sub_distrib, map_sub, sub_mul, map_sum, map_smul, sum_mul,
      smul_mul_assoc]
    rw [sum_comm (γ := Composition n), sum_comm (s := (univ : Finset (Composition n)))
      (f := fun δ γ => H γ δ • (xVars ℚ (L γ) * yVars ℚ (L δ))), this, sub_self]
  -- Step 3: linear independence of the `L_γ(x) L_δ(y)`.
  have hc : ∀ γ δ, N γ δ = H γ δ := by
    intro γ δ
    have hδ := eq_zero_of_sum_xVars_mul_yVars_eq_zero _ _
      (linearIndependent_fundamentalQSym ℚ n) hzero δ
    have := Fintype.linearIndependent_iff.1 (linearIndependent_fundamentalQSym ℚ n) _ hδ γ
    exact sub_eq_zero.1 this
  -- Step 1: descent sets versus descent compositions.
  change _ = H α β
  rw [← hc α β, hN]
  congr 2
  ext w
  simp only [mem_filter, mem_univ, true_and, invDescentSet, descentSet_eq_partialSumSet_iff]

end

end EnumerativeCombinatorics
