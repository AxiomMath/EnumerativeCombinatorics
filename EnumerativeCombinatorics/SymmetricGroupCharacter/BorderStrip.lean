/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Border strips with prescribed row lengths

The unnumbered claim of p. 345 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
Section 7.17: given positive integers `a₁, …, a_k` there is a unique (up to translation) border
strip `λ/μ` with `aᵢ = λᵢ - μᵢ` squares in row `i`.

* `exists_isBorderStrip_rowLen`: such a border strip exists, in the consecutive rows
  `i₀, …, i₀ + k - 1` for any first row `i₀`;
* `isBorderStrip_rowLen_unique`: two border strips with the same row lengths, in consecutive rows
  starting at `i₀` and at `i₁`, are translates of each other: the translation moves rows by
  `i₁ - i₀` and columns by some integer.

Rows and columns are `0`-indexed (Mathlib's `YoungDiagram`): Lean's row `i` is the book's row
`i + 1`, and `lam.rowLen i` is the book's `λ_{i+1}`. The border-strip definitions themselves
(`IsConnectedCells`, `IsBorderStripCells`, `IsBorderStrip`, `cellsHeight`) are in
`EnumerativeCombinatorics.Definitions`.

## Border strips through their row lengths

A skew shape `λ/μ` given by row lengths `p = (μ_i)` and `q = (λ_i)` (rows indexed from `0`) is a
nonempty border strip occupying rows `a, …, b` exactly when `λ_i = μ_i` outside `[a, b]`,
`μ_a < λ_a`, and `λ_i = μ_{i-1} + 1` for `a < i ≤ b` (the standard interlacing description used
in the proof of Theorem 7.17.1 of Stanley, *Enumerative Combinatorics* Vol. 2, p. 345). Its
height is then `b - a`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Relation

/-! ### Cells of a skew shape, row by row -/

/-- A cell of `λ/μ` lies in row `i` between columns `μ_i` (inclusive) and `λ_i` (exclusive). -/
theorem mem_cells_sdiff_iff {lam μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ lam.cells \ μ.cells ↔ μ.rowLen i ≤ j ∧ j < lam.rowLen i := by
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  omega

/-- In a border strip, two consecutive nonempty rows overlap in exactly one column: the lower
row ends directly below the first cell of the upper row. -/
theorem rowLen_succ_eq_of_isBorderStripCells {lam μ : YoungDiagram}
    (hS : IsBorderStripCells (lam.cells \ μ.cells)) {i : ℕ}
    (hi : μ.rowLen i < lam.rowLen i) (hi1 : μ.rowLen (i + 1) < lam.rowLen (i + 1)) :
    lam.rowLen (i + 1) = μ.rowLen i + 1 := by
  have hl := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
  have hm := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
  rcases lt_trichotomy (lam.rowLen (i + 1)) (μ.rowLen i + 1) with h | h | h
  · exfalso
    have hc : (i, μ.rowLen i) ∈ lam.cells \ μ.cells := mem_cells_sdiff_iff.2 ⟨le_rfl, hi⟩
    have hd : (i + 1, μ.rowLen (i + 1)) ∈ lam.cells \ μ.cells :=
      mem_cells_sdiff_iff.2 ⟨le_rfl, hi1⟩
    -- no path leaves the rows `≤ i`, since rows `i` and `i + 1` share no column
    have key : ∀ x, ReflTransGen (fun a b => a ∈ lam.cells \ μ.cells ∧
        b ∈ lam.cells \ μ.cells ∧ CellAdj a b) (i, μ.rowLen i) x → x.1 ≤ i := by
      intro x hx
      induction hx with
      | refl => exact le_rfl
      | @tail b c _ hbc ih =>
        obtain ⟨hb, hc', hadj⟩ := hbc
        obtain ⟨b1, b2⟩ := b
        obtain ⟨c1, c2⟩ := c
        rw [mem_cells_sdiff_iff] at hb hc'
        simp only [CellAdj] at hadj ih ⊢
        by_contra hne
        obtain rfl : b1 = i := by omega
        obtain rfl : c1 = b1 + 1 := by omega
        omega
    exact absurd (key _ (hS.1 _ hc _ hd)) (by simp)
  · exact h
  · exact absurd ⟨mem_cells_sdiff_iff.2 ⟨le_rfl, hi⟩, mem_cells_sdiff_iff.2 ⟨by omega, by omega⟩,
      mem_cells_sdiff_iff.2 ⟨hm, by omega⟩, mem_cells_sdiff_iff.2 ⟨by omega, by omega⟩⟩
      (hS.2 i (μ.rowLen i))

/-- A positive list `a` has positive entries exactly at its indices. -/
theorem pos_getD_iff {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) {t : ℕ} :
    0 < a.getD t 0 ↔ t < a.length := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h'
    rw [List.getD_eq_default _ _ (not_lt.1 h')] at h
    exact lt_irrefl _ h
  · rw [List.getD_eq_getElem _ _ h]
    exact ha _ (List.getElem_mem h)

/-- The cells of a skew shape `λ/μ` with row lengths `a` in the rows starting at `i₀`: row
`i₀ + t` holds the columns `μ_{i₀+t}, …, μ_{i₀+t} + a_t - 1`. -/
theorem mem_cells_sdiff_iff_of_rowLen {lam μ : YoungDiagram} {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) {i₀ : ℕ}
    (hrow : ∀ i, lam.rowLen i - μ.rowLen i = if i₀ ≤ i then a.getD (i - i₀) 0 else 0)
    {i j : ℕ} :
    (i, j) ∈ lam.cells \ μ.cells ↔ ∃ t < a.length, i = i₀ + t ∧
      μ.rowLen (i₀ + t) ≤ j ∧ j < μ.rowLen (i₀ + t) + a.getD t 0 := by
  rw [mem_cells_sdiff_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hi := hrow i
    by_cases hi₀ : i₀ ≤ i
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi₀
      rw [if_pos hi₀, Nat.add_sub_cancel_left] at hi
      exact ⟨t, (pos_getD_iff ha).1 (by omega), rfl, h1, by omega⟩
    · rw [if_neg hi₀] at hi
      omega
  · rintro ⟨t, ht, rfl, h1, h2⟩
    have hi := hrow (i₀ + t)
    rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hi
    have := (pos_getD_iff ha).2 ht
    omega

/-- A set of cells made of the nonempty row segments `[m_t, l_t)` in the consecutive rows
`i₀ + t` (`t < k`), each row starting directly above the last cell of the row below it, is a
border strip. -/
theorem isBorderStripCells_of_rows {S : Finset (ℕ × ℕ)} {i₀ k : ℕ} {m l : ℕ → ℕ}
    (hS : ∀ i j, (i, j) ∈ S ↔ ∃ t < k, i = i₀ + t ∧ m t ≤ j ∧ j < l t)
    (hne : ∀ t < k, m t < l t) (hov : ∀ t, t + 1 < k → l (t + 1) = m t + 1) :
    IsBorderStripCells S := by
  set R : ℕ × ℕ → ℕ × ℕ → Prop := fun a b => a ∈ S ∧ b ∈ S ∧ CellAdj a b with hR
  have hsymm : ∀ {x y}, ReflTransGen R x y → ReflTransGen R y x := by
    intro x y h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih =>
      refine ReflTransGen.head ⟨hbc.2.1, hbc.1, ?_⟩ ih
      have := hbc.2.2
      simp only [CellAdj] at this ⊢
      omega
  -- walking along row `i₀ + t` from its first cell
  have hwalk : ∀ t < k, ∀ j, m t ≤ j → j < l t → ReflTransGen R (i₀ + t, m t) (i₀ + t, j) := by
    intro t ht j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ReflTransGen.refl
    | succ j hj ih =>
      intro hjl
      refine (ih (by omega)).tail ⟨(hS _ _).2 ⟨t, ht, rfl, hj, by omega⟩,
        (hS _ _).2 ⟨t, ht, rfl, by omega, hjl⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  -- the first cells of all rows are joined to that of the top row
  have hchain : ∀ t < k, ReflTransGen R (i₀ + 0, m 0) (i₀ + t, m t) := by
    intro t
    induction t with
    | zero => exact fun _ => ReflTransGen.refl
    | succ t ih =>
      intro ht
      have h1 := hov t ht
      have h2 := hne (t + 1) ht
      refine ((ih (by omega)).tail ⟨(hS _ _).2 ⟨t, by omega, rfl, le_rfl, hne t (by omega)⟩,
        (hS _ _).2 ⟨t + 1, ht, rfl, by omega, by omega⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩).trans
        (hsymm (hwalk (t + 1) ht (m t) (by omega) (by omega)))
  refine ⟨?_, ?_⟩
  · rintro ⟨c1, c2⟩ hc ⟨d1, d2⟩ hd
    obtain ⟨t, ht, rfl, hc1, hc2⟩ := (hS _ _).1 hc
    obtain ⟨s, hs, rfl, hd1, hd2⟩ := (hS _ _).1 hd
    exact (hsymm ((hchain t ht).trans (hwalk t ht c2 hc1 hc2))).trans
      ((hchain s hs).trans (hwalk s hs d2 hd1 hd2))
  · rintro i j ⟨h1, -, -, h4⟩
    obtain ⟨t, ht, rfl, h1, -⟩ := (hS _ _).1 h1
    obtain ⟨s, hs, hst, -, h4⟩ := (hS _ _).1 h4
    obtain rfl : s = t + 1 := by omega
    have := hov t hs
    omega

/-! ### The construction -/

/-- The Young diagram with row lengths `f i`, for `f` weakly decreasing and vanishing at `N`. -/
def youngDiagramOfAntitone (f : ℕ → ℕ) (hf : ∀ i, f (i + 1) ≤ f i) (N : ℕ) (hN : f N = 0) :
    YoungDiagram where
  cells := (Finset.range N ×ˢ Finset.range (f 0)).filter fun c => c.2 < f c.1
  isLowerSet := by
    have hanti := antitone_nat_of_succ_le hf
    intro a b hba ha
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_ofPred_eq] at ha ⊢
    have h1 := hanti hba.1
    have h0 := hanti (Nat.zero_le b.1)
    have h2 := hba.2
    refine ⟨⟨?_, by omega⟩, by omega⟩
    by_contra hb
    have := hanti (not_lt.1 hb)
    omega

/-- The row lengths of `youngDiagramOfAntitone f` are the values of `f`. -/
theorem rowLen_youngDiagramOfAntitone (f : ℕ → ℕ) (hf : ∀ i, f (i + 1) ≤ f i) (N : ℕ)
    (hN : f N = 0) (i : ℕ) : (youngDiagramOfAntitone f hf N hN).rowLen i = f i := by
  have hanti := antitone_nat_of_succ_le hf
  have key : ∀ j, j < (youngDiagramOfAntitone f hf N hN).rowLen i ↔ j < f i := by
    intro j
    rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
    simp only [youngDiagramOfAntitone, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ?_⟩
    have h0 := hanti (Nat.zero_le i)
    refine ⟨⟨?_, by omega⟩, h⟩
    by_contra hi
    have := hanti (not_lt.1 hi)
    omega
  exact eq_of_forall_lt_iff key

/-- The first column of row `t` (counted from the top) of the border strip with row lengths
`a`: the sum of `a_s - 1` over the rows `s > t` below it. -/
def stripStart (a : List ℕ) (t : ℕ) : ℕ := ((a.drop (t + 1)).map (· - 1)).sum

/-- Each row of the strip starts `a_{t+1} - 1` columns to the right of the row below it. -/
theorem stripStart_eq (a : List ℕ) (t : ℕ) :
    stripStart a t = (a.getD (t + 1) 0 - 1) + stripStart a (t + 1) := by
  unfold stripStart
  by_cases h : t + 1 < a.length
  · rw [List.drop_eq_getElem_cons h, List.map_cons, List.sum_cons, List.getD_eq_getElem _ _ h]
  · rw [List.drop_eq_nil_of_le (not_lt.1 h), List.drop_eq_nil_of_le (by omega),
      List.getD_eq_default _ _ (not_lt.1 h)]
    simp

/-- The strip has no cell in the rows below its last one. -/
theorem stripStart_length (a : List ℕ) : stripStart a a.length = 0 := by
  simp [stripStart, List.drop_eq_nil_of_le]

/-- `λ_i` for the border strip with row lengths `a` in the rows starting at `i₀`: the rows
above `i₀` are full up to the end of row `i₀`. -/
def stripRowEnd (a : List ℕ) (i₀ i : ℕ) : ℕ :=
  if i < i₀ then stripStart a 0 + a.getD 0 0 else stripStart a (i - i₀) + a.getD (i - i₀) 0

/-- `μ_i` for the border strip with row lengths `a` in the rows starting at `i₀`. -/
def stripRowStart (a : List ℕ) (i₀ i : ℕ) : ℕ :=
  if i < i₀ then stripStart a 0 + a.getD 0 0 else stripStart a (i - i₀)

/-- Row `t + 1` of the strip ends no further right than row `t`. -/
theorem stripStart_add_getD_succ_le {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (t : ℕ) :
    stripStart a (t + 1) + a.getD (t + 1) 0 ≤ stripStart a t + a.getD t 0 := by
  have e := stripStart_eq a t
  rcases Nat.eq_zero_or_pos (a.getD (t + 1) 0) with h | h
  · omega
  · have := (pos_getD_iff ha).1 h
    have := (pos_getD_iff ha).2 (show t < a.length by omega)
    omega

/-- The rows `λ_i` of the strip decrease weakly. -/
theorem stripRowEnd_succ_le {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (i₀ i : ℕ) :
    stripRowEnd a i₀ (i + 1) ≤ stripRowEnd a i₀ i := by
  unfold stripRowEnd
  by_cases h1 : i + 1 < i₀
  · rw [if_pos h1, if_pos (by omega)]
  by_cases h2 : i < i₀
  · rw [if_neg h1, if_pos h2, show i + 1 - i₀ = 0 by omega]
  · rw [if_neg h1, if_neg h2, show i + 1 - i₀ = i - i₀ + 1 by omega]
    exact stripStart_add_getD_succ_le ha _

/-- The rows `μ_i` of the strip decrease weakly. -/
theorem stripRowStart_succ_le (a : List ℕ) (i₀ i : ℕ) :
    stripRowStart a i₀ (i + 1) ≤ stripRowStart a i₀ i := by
  unfold stripRowStart
  by_cases h1 : i + 1 < i₀
  · rw [if_pos h1, if_pos (by omega)]
  by_cases h2 : i < i₀
  · rw [if_neg h1, if_pos h2, show i + 1 - i₀ = 0 by omega]
    omega
  · rw [if_neg h1, if_neg h2, show i + 1 - i₀ = i - i₀ + 1 by omega]
    have := stripStart_eq a (i - i₀)
    omega

/-- The strip ends in row `i₀ + k - 1`. -/
theorem stripRowEnd_eq_zero (a : List ℕ) (i₀ : ℕ) : stripRowEnd a i₀ (i₀ + a.length) = 0 := by
  rw [stripRowEnd, if_neg (by omega), Nat.add_sub_cancel_left, stripStart_length,
    List.getD_eq_default _ _ le_rfl]

/-- `μ` vanishes from row `i₀ + k` on. -/
theorem stripRowStart_eq_zero (a : List ℕ) (i₀ : ℕ) :
    stripRowStart a i₀ (i₀ + a.length) = 0 := by
  rw [stripRowStart, if_neg (by omega), Nat.add_sub_cancel_left, stripStart_length]

/-- In a skew shape with row lengths `a` in the rows starting at `i₀`, row `i₀ + t` has
`a_t` cells. -/
theorem rowLen_eq_of_rowLen {lam μ : YoungDiagram} {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    {i₀ : ℕ} (hrow : ∀ i, lam.rowLen i - μ.rowLen i = if i₀ ≤ i then a.getD (i - i₀) 0 else 0)
    {t : ℕ} (ht : t < a.length) :
    lam.rowLen (i₀ + t) = μ.rowLen (i₀ + t) + a.getD t 0 := by
  have hi := hrow (i₀ + t)
  rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hi
  have := (pos_getD_iff ha).2 ht
  omega

/-- In a border strip with row lengths `a` in the rows starting at `i₀`, each row starts
`a_{t+1} - 1` columns to the right of the row below it. -/
theorem rowLen_add_one_eq {lam μ : YoungDiagram} {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) {i₀ : ℕ}
    (hB : IsBorderStrip lam μ)
    (hrow : ∀ i, lam.rowLen i - μ.rowLen i = if i₀ ≤ i then a.getD (i - i₀) 0 else 0)
    {t : ℕ} (ht : t + 1 < a.length) :
    μ.rowLen (i₀ + t) + 1 = μ.rowLen (i₀ + (t + 1)) + a.getD (t + 1) 0 := by
  have h0 := rowLen_eq_of_rowLen ha hrow (t := t) (by omega)
  have h1 := rowLen_eq_of_rowLen ha hrow ht
  have p0 := (pos_getD_iff ha).2 (by omega : t < a.length)
  have p1 := (pos_getD_iff ha).2 ht
  rw [← Nat.add_assoc] at h1 ⊢
  have := rowLen_succ_eq_of_isBorderStripCells hB.2 (i := i₀ + t) (by omega) (by omega)
  omega

/-- Given positive integers `a₁, …, a_k` (the list `a`) and a first row `i₀`, there is a border
strip `λ/μ` with `λ_i - μ_i = a_{i - i₀}` squares in row `i` for `i₀ ≤ i < i₀ + k` and no square
in any other row (p. 345; the book takes `i₀` to be its first row). -/
@[enumerative_combinatorics "lem_7_17_p345_borderStrip_exists"]
theorem exists_isBorderStrip_rowLen (a : List ℕ) (ha : ∀ x ∈ a, 0 < x) (i₀ : ℕ) :
    ∃ lam μ : YoungDiagram, IsBorderStrip lam μ ∧
      ∀ i, lam.rowLen i - μ.rowLen i = if i₀ ≤ i then a.getD (i - i₀) 0 else 0 := by
  set lam := youngDiagramOfAntitone (stripRowEnd a i₀) (stripRowEnd_succ_le ha i₀)
    (i₀ + a.length) (stripRowEnd_eq_zero a i₀)
  set μ := youngDiagramOfAntitone (stripRowStart a i₀) (stripRowStart_succ_le a i₀)
    (i₀ + a.length) (stripRowStart_eq_zero a i₀)
  have hlam (i : ℕ) : lam.rowLen i = stripRowEnd a i₀ i := rowLen_youngDiagramOfAntitone ..
  have hμ (i : ℕ) : μ.rowLen i = stripRowStart a i₀ i := rowLen_youngDiagramOfAntitone ..
  have hrow (i : ℕ) :
      lam.rowLen i - μ.rowLen i = if i₀ ≤ i then a.getD (i - i₀) 0 else 0 := by
    rw [hlam, hμ, stripRowEnd, stripRowStart]
    split_ifs <;> omega
  refine ⟨lam, μ, ⟨?_, isBorderStripCells_of_rows
    (fun i j => mem_cells_sdiff_iff_of_rowLen ha hrow) (fun t ht => ?_) (fun t ht => ?_)⟩, hrow⟩
  · rintro ⟨i, j⟩ hc
    rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
    rw [hμ, stripRowStart] at hc
    rw [hlam, stripRowEnd]
    split_ifs at hc ⊢ <;> omega
  · have := (pos_getD_iff ha).2 ht
    omega
  · rw [hμ, hμ, stripRowStart, stripRowStart, if_neg (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    have := stripStart_eq a t
    have := (pos_getD_iff ha).2 ht
    omega

/-- Uniqueness up to translation (p. 345): if `λ/μ` and `λ'/μ'` are border strips with the
same row lengths `a₁, …, a_k > 0`, in the consecutive rows starting at `i₀` and at `i₁`
respectively (and no square in any other row), then translating the cells of `λ/μ` by `i₁ - i₀`
rows and by some integer number `dj` of columns gives the cells of `λ'/μ'`. -/
@[enumerative_combinatorics "lem_7_17_p345_borderStrip_unique"]
theorem isBorderStrip_rowLen_unique (a : List ℕ) (ha : ∀ x ∈ a, 0 < x) (i₀ i₁ : ℕ)
    {lam μ lam' μ' : YoungDiagram} (hB : IsBorderStrip lam μ) (hB' : IsBorderStrip lam' μ')
    (hrow : ∀ i, lam.rowLen i - μ.rowLen i = if i₀ ≤ i then a.getD (i - i₀) 0 else 0)
    (hrow' : ∀ i, lam'.rowLen i - μ'.rowLen i = if i₁ ≤ i then a.getD (i - i₁) 0 else 0) :
    ∃ dj : ℤ,
      (lam.cells \ μ.cells).image (fun c => ((c.1 : ℤ) + ((i₁ : ℤ) - i₀), (c.2 : ℤ) + dj)) =
        (lam'.cells \ μ'.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) := by
  set dj : ℤ := (μ'.rowLen (i₁ + 0) : ℤ) - μ.rowLen (i₀ + 0)
  -- both strips start their rows at the same columns, up to the shift `dj`
  have hstart : ∀ t < a.length, (μ'.rowLen (i₁ + t) : ℤ) = μ.rowLen (i₀ + t) + dj := by
    intro t
    induction t with
    | zero => intro; omega
    | succ t ih =>
      intro ht
      have h := rowLen_add_one_eq ha hB hrow ht
      have h' := rowLen_add_one_eq ha hB' hrow' ht
      have := ih (by omega)
      omega
  refine ⟨dj, ?_⟩
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨i, j, hc, rfl, rfl⟩
    obtain ⟨t, ht, rfl, h1, h2⟩ := (mem_cells_sdiff_iff_of_rowLen ha hrow).1 hc
    have := hstart t ht
    refine ⟨i₁ + t, j + μ'.rowLen (i₁ + t) - μ.rowLen (i₀ + t),
      (mem_cells_sdiff_iff_of_rowLen ha hrow').2 ⟨t, ht, rfl, by omega, by omega⟩, ?_, ?_⟩ <;>
      omega
  · rintro ⟨i, j, hc, rfl, rfl⟩
    obtain ⟨t, ht, rfl, h1, h2⟩ := (mem_cells_sdiff_iff_of_rowLen ha hrow').1 hc
    have := hstart t ht
    refine ⟨i₀ + t, j + μ.rowLen (i₀ + t) - μ'.rowLen (i₁ + t),
      (mem_cells_sdiff_iff_of_rowLen ha hrow).2 ⟨t, ht, rfl, by omega, by omega⟩, ?_, ?_⟩ <;>
      omega

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- The row data of a nonempty border strip `λ/μ` in rows `a, …, b`, with `p = (μ_i)` and
`q = (λ_i)`: `λ_i = μ_i` outside `[a, b]`, `μ_a < λ_a`, and `λ_i = μ_{i-1} + 1` for `a < i ≤ b`. -/
def IsStripRows (p q : ℕ → ℕ) (a b : ℕ) : Prop :=
  a ≤ b ∧ p a < q a ∧ (∀ i, i < a ∨ b < i → q i = p i) ∧ ∀ i, a < i → i ≤ b → q i = p (i - 1) + 1

variable {p q : ℕ → ℕ} {a b : ℕ} {S : Finset (ℕ × ℕ)}

/-- Under the strip row data, every row `a ≤ i ≤ b` of `λ/μ` is nonempty. -/
theorem IsStripRows.lt_of_mem (hp : Antitone p) (h : IsStripRows p q a b) {i : ℕ} (hai : a ≤ i)
    (hib : i ≤ b) : p i < q i := by
  obtain ⟨-, ha, -, hin⟩ := h
  rcases hai.eq_or_lt with rfl | hai
  · exact ha
  · rw [hin i hai hib]
    have := hp (Nat.sub_le i 1)
    omega

/-- Under the strip row data, a row of `λ/μ` is nonempty exactly when it lies in `[a, b]`. -/
theorem IsStripRows.lt_iff (hp : Antitone p) (h : IsStripRows p q a b) (i : ℕ) :
    p i < q i ↔ a ≤ i ∧ i ≤ b := by
  refine ⟨fun hi => ?_, fun hi => h.lt_of_mem hp hi.1 hi.2⟩
  by_contra hc
  rw [h.2.2.1 i (by omega)] at hi
  exact lt_irrefl _ hi

/-- Under the strip row data, `μ_i ≤ λ_i` for every row. -/
theorem IsStripRows.le (hp : Antitone p) (h : IsStripRows p q a b) (i : ℕ) : p i ≤ q i := by
  by_cases hi : a ≤ i ∧ i ≤ b
  · exact (h.lt_of_mem hp hi.1 hi.2).le
  · rw [h.2.2.1 i (by omega)]

/-- Row `i` of `λ/μ` contains a cell exactly when `μ_i < λ_i`. -/
theorem mem_image_fst_iff (hS : ∀ x, x ∈ S ↔ p x.1 ≤ x.2 ∧ x.2 < q x.1) (i : ℕ) :
    i ∈ S.image Prod.fst ↔ p i < q i := by
  simp only [mem_image]
  refine ⟨?_, fun hi => ⟨(i, p i), (hS _).2 ⟨le_rfl, hi⟩, rfl⟩⟩
  rintro ⟨x, hx, rfl⟩
  have := (hS x).1 hx
  omega

/-- Under the strip row data, the rows of `λ/μ` are `a, …, b`. -/
theorem IsStripRows.image_fst (hp : Antitone p) (h : IsStripRows p q a b)
    (hS : ∀ x, x ∈ S ↔ p x.1 ≤ x.2 ∧ x.2 < q x.1) : S.image Prod.fst = Icc a b := by
  ext i
  rw [mem_image_fst_iff hS, h.lt_iff hp, mem_Icc]

/-- Under the strip row data, the height of `λ/μ` is `b - a`. -/
theorem IsStripRows.cellsHeight_eq (hp : Antitone p) (h : IsStripRows p q a b)
    (hS : ∀ x, x ∈ S ↔ p x.1 ≤ x.2 ∧ x.2 < q x.1) : cellsHeight S = b - a := by
  rw [cellsHeight, h.image_fst hp hS, Nat.card_Icc]
  omega

/-- The path relation of `IsConnectedCells`. -/
abbrev cellPath (S : Finset (ℕ × ℕ)) : ℕ × ℕ → ℕ × ℕ → Prop :=
  Relation.ReflTransGen fun c d => c ∈ S ∧ d ∈ S ∧ CellAdj c d

/-- Within row `i` of `λ/μ`, the cell `(i, μ_i)` is joined to every cell of that row. -/
theorem cellPath_row (hS : ∀ x, x ∈ S ↔ p x.1 ≤ x.2 ∧ x.2 < q x.1) (i t : ℕ)
    (ht : p i + t < q i) : cellPath S (i, p i) (i, p i + t) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    refine (ih (by omega)).tail ⟨(hS _).2 ⟨by simp, by simp; omega⟩,
      (hS _).2 ⟨by simp, by simpa using ht⟩, Or.inl ⟨rfl, Or.inl (by simp; omega)⟩⟩

/-- Edge adjacency is symmetric. -/
theorem cellAdj_symm {c d : ℕ × ℕ} (h : CellAdj c d) : CellAdj d c := by
  unfold CellAdj at *
  omega

/-- A path of adjacent cells of `S` can be reversed. -/
theorem cellPath_symm {c d : ℕ × ℕ} (h : cellPath S c d) : cellPath S d c := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    exact ih.head ⟨hst.2.1, hst.1, cellAdj_symm hst.2.2⟩

/-- A property of cells preserved by every adjacency step inside `S` holds along a path. -/
theorem cellPath_induction {P : ℕ × ℕ → Prop}
    (hP : ∀ e e', e ∈ S → e' ∈ S → CellAdj e e' → P e → P e') {c d : ℕ × ℕ}
    (h : cellPath S c d) (hc : P c) : P d := by
  induction h with
  | refl => exact hc
  | tail _ hst ih => exact hP _ _ hst.1 hst.2.1 hst.2.2 ih

/-- Adjacent cells lie in the same or in neighbouring rows. -/
theorem CellAdj.fst_le {c d : ℕ × ℕ} (h : CellAdj c d) : d.1 ≤ c.1 + 1 := by
  unfold CellAdj at h
  omega

/-- A path in `S` starting at a cell in a row `≤ k` and ending in a row `≥ k` meets row `k`. -/
theorem exists_mem_fst_eq_of_cellPath {c d : ℕ × ℕ} {k : ℕ} (hc : c ∈ S) (h : cellPath S c d)
    (hck : c.1 ≤ k) (hkd : k ≤ d.1) : ∃ x ∈ S, x.1 = k := by
  by_contra hk
  have hk' : ∀ x ∈ S, x.1 ≠ k := fun x hx hxk => hk ⟨x, hx, hxk⟩
  have := cellPath_induction (P := fun e => e.1 < k) (fun e e' _ he' hadj hlt => by
      have := hadj.fst_le
      have := hk' e' he'
      omega) h (lt_of_le_of_ne hck (hk' c hc))
  omega

/-- If `λ_i ≤ μ_{i-1}`, no path in `S` climbs from a row below `i` to row `i` or above. -/
theorem fst_lt_of_cellPath (hS : ∀ x, x ∈ S ↔ p x.1 ≤ x.2 ∧ x.2 < q x.1) {i : ℕ}
    (hi : q i ≤ p (i - 1)) {c d : ℕ × ℕ} (h : cellPath S c d) (hc : c.1 < i) : d.1 < i :=
  cellPath_induction (P := fun e => e.1 < i) (fun e e' he he' hadj hlt => by
    by_contra hge
    have h1 := (hS e).1 he
    have h2 := (hS e').1 he'
    have hle := hadj.fst_le
    have he1 : e.1 = i - 1 := by omega
    have he'1 : e'.1 = i := by omega
    have hcol : e.2 = e'.2 := by unfold CellAdj at hadj; omega
    rw [he1] at h1
    rw [he'1] at h2
    omega) h hc

/-- The strip row data make `λ/μ` a border strip. -/
theorem IsStripRows.isBorderStripCells (hp : Antitone p) (h : IsStripRows p q a b)
    (hS : ∀ x, x ∈ S ↔ p x.1 ≤ x.2 ∧ x.2 < q x.1) : IsBorderStripCells S := by
  have hrow := h.lt_iff hp
  have hin := h.2.2.2
  refine ⟨?_, ?_⟩
  · have rows : ∀ k, a + k ≤ b → cellPath S (a, p a) (a + k, p (a + k)) := by
      intro k
      induction k with
      | zero => exact fun _ => .refl
      | succ k ih =>
        intro hk
        have hq := hin (a + (k + 1)) (by omega) hk
        have hpk : p (a + (k + 1)) ≤ p (a + k) := hp (by omega)
        rw [show a + (k + 1) - 1 = a + k by omega] at hq
        have step : cellPath S (a + k, p (a + k)) (a + (k + 1), p (a + k)) :=
          Relation.ReflTransGen.single ⟨(hS _).2 ⟨le_rfl, hrow _ |>.2 ⟨by omega, by omega⟩⟩,
            (hS _).2 ⟨hpk, by simp; omega⟩, Or.inr ⟨rfl, Or.inl (by simp; omega)⟩⟩
        have back := cellPath_symm (cellPath_row hS (a + (k + 1)) (p (a + k) - p (a + (k + 1)))
          (by omega))
        rw [Nat.add_sub_cancel' hpk] at back
        exact (ih (by omega)).trans (step.trans back)
    have toBase : ∀ x ∈ S, cellPath S (a, p a) x := by
      intro x hx
      have hx' := (hS x).1 hx
      obtain ⟨hax, hxb⟩ := (hrow x.1).1 (by omega)
      have h1 := rows (x.1 - a) (by omega)
      rw [Nat.add_sub_cancel' hax] at h1
      have h2 := cellPath_row hS x.1 (x.2 - p x.1) (by omega)
      rw [Nat.add_sub_cancel' hx'.1] at h2
      exact h1.trans h2
    intro c hc d hd
    exact (cellPath_symm (toBase c hc)).trans (toBase d hd)
  · rintro i j ⟨h1, -, -, h4⟩
    rw [hS] at h1 h4
    simp only at h1 h4
    obtain ⟨-, hib⟩ := (hrow (i + 1)).1 (by omega)
    obtain ⟨hai, -⟩ := (hrow i).1 (by omega)
    have := hin (i + 1) (by omega) hib
    simp only [Nat.add_sub_cancel] at this
    omega

/-- A nonempty border strip `λ/μ` (with `μ ⊆ λ`) has the strip row data for its top and bottom
rows. -/
theorem exists_isStripRows (hp : Antitone p) (hq : Antitone q) (hpq : ∀ i, p i ≤ q i)
    (hS : ∀ x, x ∈ S ↔ p x.1 ≤ x.2 ∧ x.2 < q x.1) (hB : IsBorderStripCells S)
    (hne : S.Nonempty) : ∃ a b, IsStripRows p q a b := by
  have hT : (S.image Prod.fst).Nonempty := hne.image _
  have memT := mem_image_fst_iff hS
  set a := (S.image Prod.fst).min' hT
  set b := (S.image Prod.fst).max' hT
  have ha : p a < q a := (memT a).1 (min'_mem _ _)
  have hb : p b < q b := (memT b).1 (max'_mem _ _)
  have hamin : ∀ i, p i < q i → a ≤ i := fun i hi => min'_le _ _ ((memT i).2 hi)
  have hbmax : ∀ i, p i < q i → i ≤ b := fun i hi => le_max' _ _ ((memT i).2 hi)
  have haS : (a, p a) ∈ S := (hS _).2 ⟨le_rfl, ha⟩
  have hmid : ∀ k, a ≤ k → k ≤ b → p k < q k := fun k hak hkb => by
    obtain ⟨x, hx, rfl⟩ := exists_mem_fst_eq_of_cellPath haS
      (hB.1 _ haS _ ((hS (b, p b)).2 ⟨le_rfl, hb⟩)) hak hkb
    have := (hS x).1 hx
    omega
  refine ⟨a, b, min'_le _ _ (max'_mem _ _), ha, fun i hi => ?_, fun i hai hib => ?_⟩
  · have : ¬ p i < q i := fun h => by
      have := hamin i h
      have := hbmax i h
      omega
    exact le_antisymm (by omega) (hpq i)
  · have hi1 : p (i - 1) < q (i - 1) := hmid (i - 1) (by omega) (by omega)
    have hpi : p i ≤ p (i - 1) := hp (Nat.sub_le i 1)
    have hqi : q i ≤ q (i - 1) := hq (Nat.sub_le i 1)
    refine le_antisymm ?_ ?_
    · by_contra hc
      apply hB.2 (i - 1) (p (i - 1))
      rw [show i - 1 + 1 = i by omega, hS, hS, hS, hS]
      simp only
      omega
    · by_contra hc
      have := fst_lt_of_cellPath hS (i := i) (by omega) (hB.1 _ haS _
        ((hS (i, p i)).2 ⟨le_rfl, hmid i (by omega) hib⟩)) (by simp only; omega)
      simp at this

end EnumerativeCombinatorics
