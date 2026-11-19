/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Schur.LittlewoodRichardsonCoeff
public import EnumerativeCombinatorics.SymmetricFunction.Schur.SkewAdjoint
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.QExponential

/-!
# The Pieri rules (Section 7.15)

Lemmas for Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2, pp. 339-340, whose
results are in this file. A semistandard tableau of skew
shape `λ/ν` and type `(n)` has all its entries equal to `0` (the book's `1`). A tableau of the
one-row shape `(n)` is the weakly increasing arrangement of its entries, so `K_{(n),α} = 1` when
`|α| = n` and `0` otherwise, that is `s_n = h_n`.

Section 7.15 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 339-340:
the skew Kostka number `K_{λ/ν,n}` of the one-row type `(n)` is `1` when `λ/ν` is a horizontal
strip of size `n` and `0` otherwise (p. 340), Pieri's rule `s_ν s_n = ∑_λ s_λ` over the `λ` with
`λ/ν` a horizontal strip of size `n` (Theorem 7.15.7, (7.65)), and its skew version
`s_{λ/n} = ∑_ν s_ν` over the `ν ⊆ λ` with `λ/ν` a horizontal strip of size `n`
(Corollary 7.15.9).

Horizontal strips (`IsHorizontalStrip`) are defined in
`EnumerativeCombinatorics.Definitions`; the size of `λ/ν` is the number of cells
`(λ.cells \ ν.cells).card`. The type `(n)` is `Finsupp.single 0 n`: `n` entries equal to the
book's `1`, which is the entry `0` of a tableau in Lean.

## Main results

* `EnumerativeCombinatorics.skewTableau_eq_zero_of_content_eq_single`: a skew
  tableau of type `(n)` has all entries `0`.
* `EnumerativeCombinatorics.schurFun_indiscrete`: `s_n = h_n`.

## Implementation notes

The scalar product, and with it (7.61) and (7.64), lives over `ℚ`, while Pieri's rules are
stated over any commutative ring `R`. Both sides of each rule have coefficients that are sums of
products of Kostka numbers, so each side is the image of a series with coefficients in `ℕ`
(`kostkaSeries`, `skewKostkaSeries`); the identity of these `ℕ`-series follows from the one
over `ℚ`, since `ℕ → ℚ` is injective (`map_natCast_rat_injective`), and maps to every `R`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section SkewKostka

variable {lam nu : YoungDiagram}

/-- The filling of a horizontal strip `λ/ν` by zeros, a semistandard tableau of shape `λ/ν`. -/
def zeroSkewTableau (h : IsHorizontalStrip nu lam) : SkewSemistandardYoungTableau lam nu where
  inner_le := h.1
  entry _ _ := 0
  row_weak' _ _ _ := le_rfl
  col_strict' {i₁ i₂ j} hi h2 h1 := by
    exfalso
    have hc2 : (i₂, j) ∉ nu := fun hn => h1 (nu.up_left_mem hi.le le_rfl hn)
    have hc1 : (i₁, j) ∈ lam := lam.up_left_mem hi.le le_rfl h2
    have := h.2 (i₁, j) (by simp [hc1, h1]) (i₂, j) (by simp [h2, hc2]) rfl
    simp only [Prod.mk.injEq, and_true] at this
    omega
  zeros' _ := rfl

/-- An entry of a skew tableau in a cell of `λ/ν` has positive multiplicity in its type. -/
theorem skewTableau_content_pos (T : SkewSemistandardYoungTableau lam nu)
    {c : ℕ × ℕ} (hc : c ∈ lam.cells \ nu.cells) : 0 < T.content (T c.1 c.2) :=
  Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩

/-- A skew tableau of type `(n)` has all entries `0`. -/
theorem skewTableau_eq_zero_of_content_eq_single
    (T : SkewSemistandardYoungTableau lam nu) {n : ℕ}
    (hT : ∀ k, T.content k = Finsupp.single 0 n k) (i j : ℕ) : T i j = 0 := by
  by_cases hc : (i, j) ∈ lam.cells \ nu.cells
  · have := skewTableau_content_pos T hc
    rw [hT] at this
    by_contra h
    simp [Ne.symm h] at this
  · apply T.zeros'
    simp only [mem_sdiff, YoungDiagram.mem_cells, not_and, not_not] at hc
    tauto

end SkewKostka

/-! ### The one-row shape `(n)` -/

section RowShape

/-- The cells of the one-row shape `(n)` are `(0, j)`, `j < n`. -/
theorem mem_youngDiagramOf_indiscrete {n i j : ℕ} :
    (i, j) ∈ youngDiagramOf (Nat.Partition.indiscrete n) ↔ i = 0 ∧ j < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [youngDiagramOf, YoungDiagram.mem_ofRowLens, Nat.Partition.indiscrete]
  · simp only [youngDiagramOf, YoungDiagram.mem_ofRowLens, Nat.Partition.indiscrete_parts hn.ne',
      Multiset.sort_singleton, List.length_singleton, Nat.lt_one_iff]
    grind

/-- The cells of the one-row shape `(n)` are the image of `j ↦ (0, j)` on `range n`. -/
theorem cells_youngDiagramOf_indiscrete (n : ℕ) :
    (youngDiagramOf (Nat.Partition.indiscrete n)).cells =
      (range n).map ⟨fun j => (0, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_youngDiagramOf_indiscrete, mem_map, mem_range]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨j, h, rfl⟩
  · rintro ⟨j, h, rfl, rfl⟩
    exact ⟨rfl, h⟩

variable {n : ℕ} (T : SemistandardYoungTableau (youngDiagramOf (Nat.Partition.indiscrete n)))

/-- The number of entries `< k` of a tableau of shape `(n)`. -/
def rowCountLT (k : ℕ) : ℕ := #{j ∈ range n | T 0 j < k}

/-- The multiplicity of `k` in a tableau of shape `(n)` is the number of `j < n` with
`T 0 j = k`. -/
theorem tabContent_indiscrete (k : ℕ) : tabContent T k = #{j ∈ range n | T 0 j = k} := by
  rw [tabContent, cells_youngDiagramOf_indiscrete, filter_map, card_map]
  rfl

/-- No entry of a tableau of shape `(n)` is `< 0`. -/
theorem rowCountLT_zero : rowCountLT T 0 = 0 := by
  simp [rowCountLT]

/-- The number of entries `< k + 1` is the number of entries `< k` plus the multiplicity of
`k`. -/
theorem rowCountLT_succ (k : ℕ) : rowCountLT T (k + 1) = rowCountLT T k + tabContent T k := by
  rw [tabContent_indiscrete, rowCountLT, rowCountLT, ← card_union_of_disjoint
    (disjoint_filter.2 fun _ _ h1 h2 => by omega), ← filter_or]
  congr 1
  ext j
  simp only [mem_filter]
  exact and_congr_right fun _ => by omega

/-- The entries of a tableau of shape `(n)` weakly increase along the row. -/
theorem row_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (h₂ : j₂ < n) : T 0 j₁ ≤ T 0 j₂ := by
  rcases h.lt_or_eq with h | rfl
  · exact T.row_weak h (mem_youngDiagramOf_indiscrete.2 ⟨rfl, h₂⟩)
  · exact le_rfl

/-- For `j < n`, the `j`-th entry of a tableau of shape `(n)` is `< k` if and only if `j` is less
than the number of entries `< k`. -/
theorem lt_iff_lt_rowCountLT {j : ℕ} (hj : j < n) (k : ℕ) : T 0 j < k ↔ j < rowCountLT T k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : range (j + 1) ⊆ {j ∈ range n | T 0 j < k} := fun j' hj' => by
      rw [mem_range] at hj'
      exact mem_filter.2 ⟨mem_range.2 (by omega), (row_mono T (by omega) hj).trans_lt h⟩
    simpa [rowCountLT] using card_le_card this
  · by_contra hk
    have : {j ∈ range n | T 0 j < k} ⊆ range j := fun j' hj' => by
      rw [mem_filter, mem_range] at hj'
      rw [mem_range]
      by_contra hjj
      exact hk ((row_mono T (not_lt.1 hjj) hj'.1).trans_lt hj'.2)
    exact absurd h (not_lt.2 ((card_le_card this).trans_eq (card_range j)))

/-- `d_0 + ⋯ + d_{k-1}`. -/
def prefixSum (d : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, d i

/-- `prefixSum d` is monotone. -/
theorem prefixSum_mono (d : ℕ → ℕ) {k l : ℕ} (h : k ≤ l) : prefixSum d k ≤ prefixSum d l :=
  sum_le_sum_of_subset (range_mono h)

/-- Once `k` exceeds every index in the support of `d`, the partial sum is the degree of `d`. -/
theorem prefixSum_eq_degree (d : ℕ →₀ ℕ) {k : ℕ} (hk : d.support.sup id < k) :
    prefixSum d k = d.degree :=
  (sum_subset (fun i hi => mem_range.2 ((le_sup (f := id) hi).trans_lt hk))
    fun i _ hi => by simpa using hi).symm

/-- Every partial sum of `d` is at most the degree of `d`. -/
theorem prefixSum_le_degree (d : ℕ →₀ ℕ) (k : ℕ) : prefixSum d k ≤ d.degree := by
  rw [← prefixSum_eq_degree d (k := k + d.support.sup id + 1) (by omega)]
  exact prefixSum_mono d (by omega)

/-- For a tableau of shape `(n)` and type `d`, the number of entries `< k` is
`d_0 + ⋯ + d_{k-1}`. -/
theorem rowCountLT_eq_prefixSum {d : ℕ → ℕ} (hT : ∀ k, tabContent T k = d k) (k : ℕ) :
    rowCountLT T k = prefixSum d k := by
  induction k with
  | zero => simp [rowCountLT_zero, prefixSum]
  | succ k ih => rw [rowCountLT_succ, ih, hT, prefixSum, prefixSum, sum_range_succ]

/-- The type of a tableau of shape `(n)` has degree `n`. -/
theorem degree_eq_of_tabContent {d : ℕ →₀ ℕ} (hT : ∀ k, tabContent T k = d k) :
    d.degree = n := by
  set K := (range n).sup (T 0) + d.support.sup id + 1
  rw [← prefixSum_eq_degree d (k := K) (by omega), ← rowCountLT_eq_prefixSum T hT,
    rowCountLT, filter_true_of_mem, card_range]
  intro j hj
  have := le_sup (f := T 0) hj
  omega

/-- A tableau of shape `(n)` is determined by its type. -/
theorem eq_of_tabContent_eq
    {T T' : SemistandardYoungTableau (youngDiagramOf (Nat.Partition.indiscrete n))}
    (h : ∀ k, tabContent T k = tabContent T' k) : T = T' := by
  have hc : ∀ k, rowCountLT T k = rowCountLT T' k := fun k =>
    (rowCountLT_eq_prefixSum T h k).trans (rowCountLT_eq_prefixSum T' (fun _ => rfl) k).symm
  ext i j
  by_cases hij : i = 0 ∧ j < n
  · obtain ⟨rfl, hj⟩ := hij
    exact eq_of_forall_gt_iff fun k => by
      rw [lt_iff_lt_rowCountLT T hj, lt_iff_lt_rowCountLT T' hj, hc]
  · rw [T.zeros (mt mem_youngDiagramOf_indiscrete.1 hij),
      T'.zeros (mt mem_youngDiagramOf_indiscrete.1 hij)]

/-- For `j < |d|` there is a `k` with `j < d_0 + ⋯ + d_k`. -/
theorem exists_lt_prefixSum_succ {d : ℕ →₀ ℕ} {j : ℕ} (hj : j < d.degree) :
    ∃ k, j < prefixSum d (k + 1) :=
  ⟨d.support.sup id, by rwa [prefixSum_eq_degree d (by omega)]⟩

open scoped Classical in
/-- The `j`-th entry of the one-row tableau of type `d`. -/
noncomputable def rowTableauEntry (d : ℕ →₀ ℕ) (j : ℕ) : ℕ :=
  if hj : j < d.degree then Nat.find (exists_lt_prefixSum_succ hj) else 0

/-- For `j < |d|`, `rowTableauEntry d j < k` if and only if `j < d_0 + ⋯ + d_{k-1}`. -/
theorem rowTableauEntry_lt_iff {d : ℕ →₀ ℕ} {j : ℕ} (hj : j < d.degree) (k : ℕ) :
    rowTableauEntry d j < k ↔ j < prefixSum d k := by
  classical
  rw [rowTableauEntry, dif_pos hj, Nat.find_lt_iff]
  constructor
  · rintro ⟨m, hm, h⟩
    exact h.trans_le (prefixSum_mono d hm)
  · intro h
    obtain _ | k := k
    · simp [prefixSum] at h
    · exact ⟨k, by omega, h⟩

/-- The one-row tableau of shape `(|d|)` and type `d`. -/
noncomputable def rowTableau (d : ℕ →₀ ℕ) :
    SemistandardYoungTableau (youngDiagramOf (Nat.Partition.indiscrete d.degree)) where
  entry i j := if i = 0 then rowTableauEntry d j else 0
  row_weak' {i j₁ j₂} hj hc := by
    rw [mem_youngDiagramOf_indiscrete] at hc
    obtain ⟨rfl, hc⟩ := hc
    simp only [if_true]
    by_contra h
    have := (rowTableauEntry_lt_iff hc _).1 (not_le.1 h)
    exact lt_irrefl _ ((rowTableauEntry_lt_iff (hj.trans hc) _).2 (hj.trans this))
  col_strict' {i₁ i₂ j} hi hc := by
    rw [mem_youngDiagramOf_indiscrete] at hc
    omega
  zeros' {i j} hc := by
    rw [mem_youngDiagramOf_indiscrete] at hc
    split_ifs with hi
    · classical
      exact dif_neg (by omega)
    · rfl

/-- The number of entries `< k` of `rowTableau d` is `d_0 + ⋯ + d_{k-1}`. -/
theorem rowCountLT_rowTableau (d : ℕ →₀ ℕ) (k : ℕ) :
    rowCountLT (rowTableau d) k = prefixSum d k := by
  rw [rowCountLT]
  have : {j ∈ range d.degree | rowTableau d 0 j < k} = range (prefixSum d k) := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj, h⟩
      exact (rowTableauEntry_lt_iff hj k).1 h
    · intro h
      have hj := h.trans_le (prefixSum_le_degree d k)
      exact ⟨hj, (rowTableauEntry_lt_iff hj k).2 h⟩
  rw [this, card_range]

/-- `rowTableau d` has type `d`. -/
theorem tabContent_rowTableau (d : ℕ →₀ ℕ) (k : ℕ) : tabContent (rowTableau d) k = d k := by
  have := rowCountLT_succ (rowTableau d) k
  rw [rowCountLT_rowTableau, rowCountLT_rowTableau, prefixSum, prefixSum, sum_range_succ] at this
  omega

/-- The Kostka number of the one-row shape `(n)`: `K_{(n), α} = 1` if `|α| = n` and `0`
otherwise. -/
theorem kostka_indiscrete (n : ℕ) (d : ℕ →₀ ℕ) :
    kostka (youngDiagramOf (Nat.Partition.indiscrete n)) d = if d.degree = n then 1 else 0 := by
  unfold kostka
  split_ifs with h
  · subst h
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun T T' => Subtype.ext (eq_of_tabContent_eq fun k => (T.2 k).trans (T'.2 k).symm)⟩,
      ⟨⟨rowTableau d, tabContent_rowTableau d⟩⟩⟩
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun T => h (degree_eq_of_tabContent T.1 T.2)⟩

/-- `s_{(n)} = h_n`. -/
theorem schurFun_indiscrete (R : Type*) [CommRing R] (n : ℕ) :
    schurFun R (youngDiagramOf (Nat.Partition.indiscrete n)) = hsymmFun R n := by
  ext d
  classical
  change ((kostka _ d : ℕ) : R) = hsymmFun R n d
  rw [kostka_indiscrete]
  simp only [hsymmFun]
  split_ifs <;> simp

end RowShape

/-! ### The one-part partition `(n)` -/

section Rational

/-- The exponent vector of the one-part partition `(n)` is `Finsupp.single 0 n`. -/
theorem partitionExp_indiscrete (n : ℕ) :
    partitionExp (Nat.Partition.indiscrete n) = Finsupp.single 0 n := by
  ext i
  rw [partitionExp_apply, partitionPart]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.Partition.indiscrete]
  · rw [Nat.Partition.indiscrete_parts hn.ne', Multiset.sort_singleton, Finsupp.single_apply]
    rcases i with _ | i <;> simp

end Rational

/-! ### From `ℚ` to any commutative ring -/

section Transfer

open MvPowerSeries

/-- The Kostka numbers `K_{λ/μ, α}` as a series with coefficients in `ℕ`. -/
noncomputable def skewKostkaSeries (lam mu : YoungDiagram) : MvPowerSeries ℕ ℕ :=
  fun d => skewKostka lam mu d

/-- The Kostka numbers `K_{λ, α}` as a series with coefficients in `ℕ`. -/
noncomputable def kostkaSeries (lam : YoungDiagram) : MvPowerSeries ℕ ℕ := fun d => kostka lam d

/-- The image of `kostkaSeries λ` under `ℕ → R` is the Schur function `s_λ` over `R`. -/
theorem map_kostkaSeries (R : Type*) [CommRing R] (lam : YoungDiagram) :
    map (Nat.castRingHom R) (kostkaSeries lam) = schurFun R lam := by
  ext d
  rw [coeff_map]
  rfl

/-- The image of `skewKostkaSeries λ μ` under `ℕ → R` is the skew Schur function `s_{λ/μ}` over
`R`. -/
theorem map_skewKostkaSeries (R : Type*) [CommRing R] (lam mu : YoungDiagram) :
    map (Nat.castRingHom R) (skewKostkaSeries lam mu) = skewSchurFun R lam mu := by
  ext d
  rw [coeff_map]
  rfl

/-- Mapping power series in variables indexed by `ℕ` along `ℕ → ℚ` is injective. -/
theorem map_natCast_rat_injective :
    Function.Injective (map (σ := ℕ) (Nat.castRingHom ℚ)) := fun f g h => by
  ext d
  simpa using congrArg (coeff d) h

end Transfer

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

variable (R : Type*) [CommRing R]

/-- Every shape `ν/ν` is a horizontal strip (of size `0`): it has no cells. -/
theorem isHorizontalStrip_refl (nu : YoungDiagram) : IsHorizontalStrip nu nu :=
  ⟨le_rfl, by simp⟩

/-- A one-row shape `(n)/∅` is a horizontal strip: its `n` cells lie in `n` different columns. -/
theorem isHorizontalStrip_bot_ofRowLens_singleton (n : ℕ) :
    IsHorizontalStrip ⊥ (YoungDiagram.ofRowLens [n]
      (List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _))) := by
  refine ⟨bot_le, fun c hc d hd h => ?_⟩
  have hc' := (Finset.mem_sdiff.mp hc).1
  have hd' := (Finset.mem_sdiff.mp hd).1
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens] at hc' hd'
  obtain ⟨hc1, -⟩ := hc'
  obtain ⟨hd1, -⟩ := hd'
  simp only [List.length_singleton, Nat.lt_one_iff] at hc1 hd1
  exact Prod.ext (hc1.trans hd1.symm) h

open scoped Classical in
/-- The skew Kostka number of the one-row type `(n)` (p. 340): `K_{λ/ν,n} = 1` if `λ/ν` is a
horizontal strip of size `n`, and `K_{λ/ν,n} = 0` otherwise. The type `(n)` is
`Finsupp.single 0 n` (`n` entries equal to the book's `1`, the Lean entry `0`). -/
@[enumerative_combinatorics "lem_7_15_p340_skewKostka_row"]
theorem skewKostka_single_zero (lam nu : YoungDiagram) (n : ℕ) :
    skewKostka lam nu (Finsupp.single 0 n) =
      if IsHorizontalStrip nu lam ∧ (lam.cells \ nu.cells).card = n then 1 else 0 :=
  open Finset in by
  unfold skewKostka
  split_ifs with h
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun T T' => Subtype.ext (DFunLike.coe_injective (funext fun i => funext fun j =>
      (skewTableau_eq_zero_of_content_eq_single T.1 T.2 i j).trans
        (skewTableau_eq_zero_of_content_eq_single T'.1 T'.2 i j).symm))⟩,
      ⟨⟨zeroSkewTableau h.1, ?_⟩⟩⟩
    intro k
    change ((lam.cells \ nu.cells).filter fun _ => (0 : ℕ) = k).card = _
    by_cases hk : k = 0
    · simp [hk, h.2]
    · simp [Ne.symm hk]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨T, hT⟩ => h ⟨⟨T.inner_le, fun c hc d hd hcd => ?_⟩, ?_⟩⟩
    · by_contra hne
      have h1 : c.1 ≠ d.1 := fun h1 => hne (Prod.ext h1 hcd)
      have key : ∀ c d : ℕ × ℕ, c ∈ lam.cells \ nu.cells → d ∈ lam.cells \ nu.cells →
          c.2 = d.2 → c.1 < d.1 → False := by
        intro c d hc hd hcd hlt
        simp only [mem_sdiff, YoungDiagram.mem_cells] at hc hd
        have := T.col_strict' (j := c.2) hlt (hcd ▸ hd.1) hc.2
        have e1 : T.entry c.1 c.2 = 0 := skewTableau_eq_zero_of_content_eq_single T hT _ _
        have e2 : T.entry d.1 c.2 = 0 := skewTableau_eq_zero_of_content_eq_single T hT _ _
        omega
      rcases Nat.lt_or_gt_of_ne h1 with hlt | hlt
      · exact key c d hc hd hcd hlt
      · exact key d c hd hc hcd.symm hlt
    · have := hT 0
      simp only [Finsupp.single_eq_same] at this
      rw [← this, SkewSemistandardYoungTableau.content, Finset.filter_true_of_mem]
      intro c _
      exact skewTableau_eq_zero_of_content_eq_single T hT _ _

open Finset

open scoped Classical in
/-- `c^λ_{(n) ν} = 1` if `λ/ν` is a horizontal strip of size `n`, and `0` otherwise. -/
theorem lrCoeff_indiscrete (lam nu : YoungDiagram) (n : ℕ) :
    lrCoeff lam (youngDiagramOf (Nat.Partition.indiscrete n)) nu =
      if IsHorizontalStrip nu lam ∧ (lam.cells \ nu.cells).card = n then 1 else 0 := by
  rw [(lrCoeff_eq_hallInner_skewSchurFun _ _ _).1, schurFun_indiscrete,
    ← hsymmPartFun_indiscrete, hallInner_comm ℚ (skewSchurFun_mem (R := ℚ) lam nu)
      (Submodule.mem_inf.1 (hsymmPartFun_mem_symmetricFunctionsDeg ℚ _)).1,
    hallInner_hsymmPartFun_skewSchurFun, partitionExp_indiscrete, skewKostka_single_zero]
  split_ifs <;> simp

open scoped Classical in
/-- Pieri's rule over `ℚ`: `s_ν s_n` is the sum of `s_λ` over the partitions `λ` of `|ν| + n`
for which `λ/ν` is a horizontal strip. -/
theorem schurFun_mul_schurFun_indiscrete_rat (nu : YoungDiagram) (n : ℕ) :
    schurFun ℚ nu * schurFun ℚ (youngDiagramOf (Nat.Partition.indiscrete n)) =
      ∑ lam : (nu.cells.card + n).Partition with IsHorizontalStrip nu (youngDiagramOf lam),
        schurFun ℚ (youngDiagramOf lam) := by
  rw [mul_comm, schurFun_mul_schurFun_eq_sum_lrCoeff_smul]
  simp_rw [lrCoeff_indiscrete, ite_smul, one_smul, zero_smul]
  rw [← sum_filter]
  have hD := card_cells_youngDiagramOf (Nat.Partition.indiscrete n)
  rw [hD, add_comm n]
  refine sum_congr (filter_congr fun lam _ => and_iff_left_of_imp fun h => ?_) fun _ _ => rfl
  rw [card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 h.1), card_cells_youngDiagramOf]
  omega

open scoped Classical in
/-- The skew Pieri rule over `ℚ`: `s_{λ/n}` is the sum of `s_ν` over the partitions `ν` of
`|λ| - n` for which `λ/ν` is a horizontal strip of size `n`. -/
theorem skewSchurFun_indiscrete_rat (lam : YoungDiagram) (n : ℕ) :
    skewSchurFun ℚ lam (youngDiagramOf (Nat.Partition.indiscrete n)) =
      ∑ nu : (lam.cells.card - n).Partition with
        IsHorizontalStrip (youngDiagramOf nu) lam ∧
          (lam.cells \ (youngDiagramOf nu).cells).card = n,
        schurFun ℚ (youngDiagramOf nu) := by
  rw [skewSchurFun_eq_sum_lrCoeff_smul']
  simp_rw [lrCoeff_indiscrete, ite_smul, one_smul, zero_smul]
  rw [← sum_filter, card_cells_youngDiagramOf]

open scoped Classical in
/-- **Theorem 7.15.7** (Pieri's rule, (7.65), p. 339). `s_ν s_n = ∑_λ s_λ`, summed over all
partitions `λ` such that `λ/ν` is a horizontal strip of size `n`; here `s_n` is the Schur
function of the one-part partition `(n)`. Such a `λ` is a partition of `|ν| + n`, and a
horizontal strip `λ/ν` with `λ ⊢ |ν| + n` has size `n`, so the sum runs over the partitions of
`|ν| + n`. Stated over any commutative ring. -/
@[enumerative_combinatorics "thm_7_15_7"]
theorem schurFun_mul_schurFun_indiscrete (nu : YoungDiagram) (n : ℕ) :
    schurFun R nu * schurFun R (youngDiagramOf (Nat.Partition.indiscrete n)) =
      ∑ lam : (nu.cells.card + n).Partition with IsHorizontalStrip nu (youngDiagramOf lam),
        schurFun R (youngDiagramOf lam) :=
  by
  have key : kostkaSeries nu * kostkaSeries (youngDiagramOf (Nat.Partition.indiscrete n)) =
      ∑ lam : (nu.cells.card + n).Partition with IsHorizontalStrip nu (youngDiagramOf lam),
        kostkaSeries (youngDiagramOf lam) := by
    apply map_natCast_rat_injective
    simp only [map_mul, map_sum, map_kostkaSeries]
    exact schurFun_mul_schurFun_indiscrete_rat nu n
  simp only [← map_kostkaSeries R, ← map_mul, ← map_sum, key]

open scoped Classical in
/-- **Corollary 7.15.9** (the skew Pieri rule, p. 340). `s_{λ/n} = ∑_ν s_ν`, where `ν` ranges
over all partitions `ν ⊆ λ` for which `λ/ν` is a horizontal strip of size `n`; here `n` is the
one-part partition `(n)`. Such a `ν` is a partition of `|λ| - n`, so the sum runs over the
partitions of `|λ| - n`. The size condition is part of the sum: since `|λ| - n` is truncated
subtraction, without it `λ = (1)`, `n = 2` would give `s_{(1)/(2)} = 0` on the left and
`s_∅ = 1` on the right. Stated over any commutative ring. -/
@[enumerative_combinatorics "cor_7_15_9"]
theorem skewSchurFun_indiscrete (lam : YoungDiagram) (n : ℕ) :
    skewSchurFun R lam (youngDiagramOf (Nat.Partition.indiscrete n)) =
      ∑ nu : (lam.cells.card - n).Partition with
        IsHorizontalStrip (youngDiagramOf nu) lam ∧
          (lam.cells \ (youngDiagramOf nu).cells).card = n,
        schurFun R (youngDiagramOf nu) :=
  by
  have key : skewKostkaSeries lam (youngDiagramOf (Nat.Partition.indiscrete n)) =
      ∑ nu : (lam.cells.card - n).Partition with
        IsHorizontalStrip (youngDiagramOf nu) lam ∧
          (lam.cells \ (youngDiagramOf nu).cells).card = n,
        kostkaSeries (youngDiagramOf nu) := by
    apply map_natCast_rat_injective
    simp only [map_sum, map_kostkaSeries, map_skewKostkaSeries]
    exact skewSchurFun_indiscrete_rat lam n
  simp only [← map_kostkaSeries R, ← map_skewKostkaSeries R, ← map_sum, key]

end EnumerativeCombinatorics
