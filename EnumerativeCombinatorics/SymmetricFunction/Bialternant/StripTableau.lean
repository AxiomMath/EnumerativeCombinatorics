/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Bialternant.VerticalStrip
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf

/-!
# Vertical-strip tableaux and (7.58) (Section 7.15)

Let `ν` and `λ` be Young diagrams with at most `n` rows. In a skew semistandard tableau `T` of
the transposed shape `λ'/ν'`, the entries `0` sit at the tops of some columns `j ∈ S` of
`λ'/ν'`, that is, in the cells `(ν_j, j)`; the diagram `ν + 1_S` is then a Young diagram, and
removing these cells and lowering every other entry by one gives a skew tableau of shape
`λ'/(ν + 1_S)'`. This is a bijection, which gives the recursion
`K_{λ'/ν', (k, k_2, …)} = ∑_S K_{λ'/(ν + 1_S)', (k_2, …)}`, the sum over the `k`-sets `S` of
rows for which `ν + δ + 1_S` is strictly decreasing (Stanley, *Enumerative Combinatorics*
Vol. 2, p. 337, the description of `K_{λ'/ν', μ}` after (7.58)).

In the variables `x_1, …, x_n`, for a partition `ν` with `ℓ(ν) ≤ n` and `μ ⊢ m`,
`a_{ν+δ} e_μ = ∑_λ K_{λ'/ν', μ} a_{λ+δ}`, the sum over the partitions `λ ⊢ |ν| + m` with
`ℓ(λ) ≤ n` (Stanley, *Enumerative Combinatorics* Vol. 2, p. 337, (7.58)).

Multiplying by the factors `e_{μ_1}, e_{μ_2}, …` one at a time expands `a_{ν+δ} e_μ` as a sum of
`a_γ` over the strict chains from `ν + δ` (`alternant_mul_prod_esymm`); every end of a chain is
`λ + δ` for a partition `λ ⊢ |ν| + m` with `ℓ(λ) ≤ n`, and the number of chains ending at `λ + δ`
is `K_{λ'/ν', μ}`: peeling the smallest entry off a tableau of shape `λ'/ν'` is the first step
of a chain (`skewKostkaList_cons`).

## Main definitions

* `EnumerativeCombinatorics.skewKostkaList`: the skew Kostka number `K_{λ/μ, α}` for a type
  `α` given as a list.
* `EnumerativeCombinatorics.stripSets`: the `k`-sets `S` of rows with `ν + δ + 1_S`
  strictly decreasing.

## Main results

* `EnumerativeCombinatorics.skewKostkaList_nil`: `K_{λ/μ, ∅} = [μ = λ]`.
* `EnumerativeCombinatorics.skewKostkaList_cons`: the recursion above.

* `EnumerativeCombinatorics.card_filter_strictChains`: the number of strict chains from
  `ν + δ` to `λ + δ` with step sizes `k_1, k_2, …` is `K_{λ'/ν', (k_1, k_2, …)}`.
* `EnumerativeCombinatorics.exists_chainEnd_eq_shiftedRows`: every end of a strict chain
  from `ν + δ` is `ρ + δ` for a diagram `ρ` with at most `n` rows and the right number of cells.

(7.58) itself, `alternant_shiftedRows_mul_esymmPart`, is in
`EnumerativeCombinatorics.SymmetricFunction.Bialternant`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The skew Kostka number `K_{λ/μ, α}` for a type `α = (α_0, α_1, …)` given as a list: the number
of skew semistandard tableaux of shape `λ/μ` with exactly `α_i` entries `i` for every `i`. -/
noncomputable def skewKostkaList (lam μ : YoungDiagram) (L : List ℕ) : ℕ :=
  Nat.card {T : SkewSemistandardYoungTableau lam μ // ∀ i, T.content i = L.getD i 0}

section Tableau

variable {lam μ : YoungDiagram}

/-- Two skew tableaux of the same shape are equal if they have the same entries. -/
theorem tableau_ext {T T' : SkewSemistandardYoungTableau lam μ} (h : ∀ i j, T i j = T' i j) :
    T = T' :=
  DFunLike.coe_injective (funext fun i => funext fun j => h i j)

/-- A skew tableau of shape `λ/μ` has entry `0` at every cell outside `λ/μ`. -/
theorem tableau_eq_zero (T : SkewSemistandardYoungTableau lam μ) {i j : ℕ}
    (h : (i, j) ∉ lam ∨ (i, j) ∈ μ) : T i j = 0 :=
  T.zeros' h

/-- A cell is among those counted by `T.content k` iff it lies in `λ/μ` and carries the
entry `k`. -/
theorem mem_content_filter {T : SkewSemistandardYoungTableau lam μ} {k : ℕ} {c : ℕ × ℕ} :
    c ∈ (lam.cells \ μ.cells).filter (fun c => T c.1 c.2 = k) ↔
      (c ∈ lam ∧ c ∉ μ) ∧ T c.1 c.2 = k := by
  simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells]

/-- The entry of a cell of `λ/μ` occurs at least once in the tableau. -/
theorem content_pos {T : SkewSemistandardYoungTableau lam μ} {i j : ℕ} (h1 : (i, j) ∈ lam)
    (h2 : (i, j) ∉ μ) : 0 < T.content (T i j) :=
  Finset.card_pos.2 ⟨(i, j), mem_content_filter.2 ⟨⟨h1, h2⟩, rfl⟩⟩

/-- There are finitely many skew tableaux of a given shape and type. -/
instance finite_tableaux (lam μ : YoungDiagram) (L : List ℕ) :
    Finite {T : SkewSemistandardYoungTableau lam μ // ∀ i, T.content i = L.getD i 0} := by
  have hbound : ∀ T : {T : SkewSemistandardYoungTableau lam μ // ∀ i, T.content i = L.getD i 0},
      ∀ i j, T.1 i j < L.length + 1 := by
    intro T i j
    by_cases h : (i, j) ∈ lam ∧ (i, j) ∉ μ
    · by_contra hlt
      have := content_pos h.1 h.2 (T := T.1)
      rw [T.2, List.getD_eq_default _ _ (by omega)] at this
      exact lt_irrefl _ this
    · rw [tableau_eq_zero T.1 (by tauto)]
      omega
  refine Finite.of_injective (β := lam.cells → Fin (L.length + 1))
    (fun T c => ⟨T.1 c.1.1 c.1.2, hbound T _ _⟩) fun T T' hTT' => ?_
  refine Subtype.ext (tableau_ext fun i j => ?_)
  by_cases h : (i, j) ∈ lam
  · simpa using congrArg Fin.val (congrFun hTT' ⟨(i, j), (YoungDiagram.mem_cells _).2 h⟩)
  · rw [tableau_eq_zero _ (Or.inl h), tableau_eq_zero _ (Or.inl h)]

open scoped Classical in
/-- `K_{λ/μ, ∅} = 1` if `μ = λ` and `0` otherwise. -/
theorem skewKostkaList_nil (lam μ : YoungDiagram) :
    skewKostkaList lam μ [] = if μ = lam then 1 else 0 := by
  unfold skewKostkaList
  split_ifs with h
  · subst h
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨le_rfl, fun _ _ => 0, fun _ _ _ => le_rfl,
      fun hi h1 h2 => absurd (μ.up_left_mem hi.le le_rfl h1) h2, fun _ => rfl⟩, fun i => ?_⟩,
      fun T => ?_⟩
    · simp [SkewSemistandardYoungTableau.content]
    · refine Subtype.ext (tableau_ext fun i j => ?_)
      rw [tableau_eq_zero T.1 (by by_cases hc : (i, j) ∈ μ <;> tauto)]
      rfl
  · rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun T => h ?_⟩
    refine le_antisymm T.1.inner_le (YoungDiagram.cells_subset_iff.1 fun c hc => ?_)
    by_contra hc'
    rw [YoungDiagram.mem_cells] at hc hc'
    have := content_pos (T := T.1) (i := c.1) (j := c.2) hc hc'
    rw [T.2] at this
    simp at this

end Tableau

section Peel

variable {n : ℕ} {ν lam : YoungDiagram}

/-- The cell `(r, c)` lies in `μ'` iff `r < μ_c`. -/
theorem mem_transpose_iff_lt_rowLen {μ : YoungDiagram} {r c : ℕ} :
    (r, c) ∈ μ.transpose ↔ r < μ.rowLen c := by
  rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, YoungDiagram.mem_iff_lt_rowLen]

/-- The cell `(μ_c, c)` just above column `c` of `μ'` does not lie in `μ'`. -/
theorem rowLen_notMem_transpose (μ : YoungDiagram) (c : ℕ) : (μ.rowLen c, c) ∉ μ.transpose :=
  fun h => lt_irrefl _ (mem_transpose_iff_lt_rowLen.1 h)

/-- If `λ` has at most `n` rows, every cell `(r, c)` of `λ'` has `c < n`. -/
theorem lt_of_mem_transpose (hlam : lam.colLen 0 ≤ n) {r c : ℕ} (h : (r, c) ∈ lam.transpose) :
    c < n :=
  lt_of_mem_of_colLen_le hlam (YoungDiagram.mem_transpose.1 h)

/-- `ν' ≤ (ν + 1_S)'`. -/
theorem le_transpose_addStrip (hν : ν.colLen 0 ≤ n) {S : Finset (Fin n)}
    {h : StrictAnti (shiftedRows n ν + indicatorVec S)} :
    ν.transpose ≤ (addStrip ν S h).transpose :=
  YoungDiagram.cells_subset_iff.1 fun x hx => by
    obtain ⟨r, c⟩ := x
    rw [YoungDiagram.mem_cells] at hx ⊢
    exact (mem_transpose_addStrip hν).2 (Or.inl hx)

/-- The embedding `j ↦ (ν_j, j)`: the top cell of column `j` of `λ'/ν'`. -/
def stripEmb (ν : YoungDiagram) : Fin n ↪ ℕ × ℕ :=
  ⟨fun j => (ν.rowLen j, j), fun _ _ h => Fin.ext (Prod.mk.inj h).2⟩

/-- In a tableau of shape `λ'/ν'`, an entry `0` lies at the top `(ν_c, c)` of its column. -/
theorem eq_rowLen_of_entry_eq_zero (T : SkewSemistandardYoungTableau lam.transpose ν.transpose)
    {r c : ℕ} (h1 : (r, c) ∈ lam.transpose) (h2 : (r, c) ∉ ν.transpose) (h0 : T r c = 0) :
    r = ν.rowLen c := by
  rw [mem_transpose_iff_lt_rowLen, not_lt] at h2
  by_contra hne
  have hlt : ν.rowLen c < r := lt_of_le_of_ne h2 (Ne.symm hne)
  have := T.col_strict' (i₁ := r - 1) (i₂ := r) (j := c) (by omega) h1
    (by rw [mem_transpose_iff_lt_rowLen]; omega)
  change _ < T r c at this
  omega

open scoped Classical in
/-- The columns `j` of `λ'/ν'` whose top cell `(ν_j, j)` carries the entry `0`. -/
noncomputable def zeroCols (T : SkewSemistandardYoungTableau lam.transpose ν.transpose) :
    Finset (Fin n) :=
  univ.filter fun j => (ν.rowLen j, (j : ℕ)) ∈ lam.transpose ∧ T (ν.rowLen j) j = 0

/-- `j ∈ zeroCols T` iff the cell `(ν_j, j)` lies in `λ'` and carries the entry `0`. -/
theorem mem_zeroCols {T : SkewSemistandardYoungTableau lam.transpose ν.transpose} {j : Fin n} :
    j ∈ zeroCols T ↔ (ν.rowLen j, (j : ℕ)) ∈ lam.transpose ∧ T (ν.rowLen j) j = 0 := by
  simp [zeroCols]

/-- The cells of `λ'/ν'` with entry `0` are the cells `(ν_j, j)`, `j ∈ zeroCols T`. -/
theorem filter_entry_eq_zero (hlam : lam.colLen 0 ≤ n)
    (T : SkewSemistandardYoungTableau lam.transpose ν.transpose) :
    (lam.transpose.cells \ ν.transpose.cells).filter (fun c => T c.1 c.2 = 0) =
      (zeroCols (n := n) T).map (stripEmb ν) := by
  ext ⟨r, c⟩
  rw [mem_content_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨h1, h2⟩, h0⟩
    obtain rfl := eq_rowLen_of_entry_eq_zero T h1 h2 h0
    exact ⟨⟨c, lt_of_mem_transpose hlam h1⟩, mem_zeroCols.2 ⟨h1, h0⟩, rfl⟩
  · rintro ⟨j, hj, hjc⟩
    obtain ⟨h1, h0⟩ := mem_zeroCols.1 hj
    simp only [stripEmb] at hjc
    obtain ⟨rfl, rfl⟩ := hjc
    exact ⟨⟨h1, rowLen_notMem_transpose _ _⟩, h0⟩

/-- The number of columns in `zeroCols T` is the number of entries `0` of `T`. -/
theorem card_zeroCols (hlam : lam.colLen 0 ≤ n)
    (T : SkewSemistandardYoungTableau lam.transpose ν.transpose) :
    (zeroCols (n := n) T).card = T.content 0 := by
  rw [SkewSemistandardYoungTableau.content, filter_entry_eq_zero hlam, Finset.card_map]

/-- The rows `ν_j + [j ∈ zeroCols T]` are weakly decreasing. -/
theorem antitone_zeroCols (T : SkewSemistandardYoungTableau lam.transpose ν.transpose) :
    Antitone fun i : Fin n => ν.rowLen i + indicatorVec (zeroCols T) i := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ m =>
    rw [Fin.antitone_iff_succ_le]
    intro i
    have hν := ν.rowLen_anti i (i + 1) (Nat.le_succ _)
    simp only [indicatorVec_apply, Fin.val_succ, Fin.val_castSucc]
    by_cases hs : i.succ ∈ zeroCols T
    · rw [if_pos hs]
      obtain ⟨h1, h0⟩ := mem_zeroCols.1 hs
      simp only [Fin.val_succ] at h1 h0
      by_cases heq : ν.rowLen i = ν.rowLen (i + 1)
      · have h1' : (ν.rowLen i, (i : ℕ) + 1) ∈ lam.transpose := heq ▸ h1
        have hmem : (ν.rowLen i, (i : ℕ)) ∈ lam.transpose :=
          lam.transpose.up_left_mem le_rfl (Nat.le_succ _) h1'
        have hnot := rowLen_notMem_transpose ν i
        have hle := T.row_weak' (i := ν.rowLen i) (j₁ := i) (j₂ := i + 1) (Nat.lt_succ_self _)
          h1' hnot
        change T _ _ ≤ T _ _ at hle
        rw [heq, h0] at hle
        have hc : i.castSucc ∈ zeroCols T := by
          refine mem_zeroCols.2 ⟨hmem, ?_⟩
          simp only [Fin.val_castSucc]
          rw [heq]
          omega
        rw [if_pos hc]
        omega
      · split_ifs <;> omega
    · rw [if_neg hs]
      split_ifs <;> omega

/-- `ν + δ + 1_S` is strictly decreasing for `S = zeroCols T`. -/
theorem strictAnti_zeroCols (T : SkewSemistandardYoungTableau lam.transpose ν.transpose) :
    StrictAnti (shiftedRows n ν + indicatorVec (zeroCols T)) :=
  strictAnti_shiftedRows_add_indicatorVec (antitone_zeroCols T)

/-- A cell of `λ'/ν'` lies in `(ν + 1_S)'`, `S = zeroCols T`, exactly when its entry is `0`. -/
theorem mem_transpose_addStrip_zeroCols_iff (hν : ν.colLen 0 ≤ n) (hlam : lam.colLen 0 ≤ n)
    (T : SkewSemistandardYoungTableau lam.transpose ν.transpose)
    {h : StrictAnti (shiftedRows n ν + indicatorVec (zeroCols T))} {r c : ℕ}
    (hs : (r, c) ∈ lam.transpose ∧ (r, c) ∉ ν.transpose) :
    (r, c) ∈ (addStrip ν (zeroCols T) h).transpose ↔ T r c = 0 := by
  rw [mem_transpose_addStrip hν, or_iff_right hs.2]
  constructor
  · rintro ⟨hc, hj, rfl⟩
    exact (mem_zeroCols.1 hj).2
  · intro h0
    obtain rfl := eq_rowLen_of_entry_eq_zero T hs.1 hs.2 h0
    exact ⟨lt_of_mem_transpose hlam hs.1, mem_zeroCols.2 ⟨hs.1, h0⟩, rfl⟩

open scoped Classical in
/-- Removing the entries `0` of a tableau `T` of shape `λ'/ν'` and lowering the others by one:
a tableau of shape `λ'/(ν + 1_S)'`, `S = zeroCols T`. -/
noncomputable def removeZeroStrip (hν : ν.colLen 0 ≤ n) (hlam : lam.colLen 0 ≤ n)
    (T : SkewSemistandardYoungTableau lam.transpose ν.transpose) (S : Finset (Fin n))
    (h : StrictAnti (shiftedRows n ν + indicatorVec S)) (hS : zeroCols T = S) :
    SkewSemistandardYoungTableau lam.transpose (addStrip ν S h).transpose where
  inner_le := YoungDiagram.cells_subset_iff.1 fun x hx => by
    subst hS
    obtain ⟨r, c⟩ := x
    rw [YoungDiagram.mem_cells] at hx ⊢
    rcases (mem_transpose_addStrip hν).1 hx with hx | ⟨hc, hj, rfl⟩
    · exact T.inner_le hx
    · exact (mem_zeroCols.1 hj).1
  entry r c := if (r, c) ∈ lam.transpose ∧ (r, c) ∉ (addStrip ν S h).transpose then
    T r c - 1 else 0
  row_weak' {i j₁ j₂} hj h2 h1 := by
    have h2' : (i, j₂) ∉ (addStrip ν S h).transpose := fun hh =>
      h1 ((addStrip ν S h).transpose.up_left_mem le_rfl hj.le hh)
    have h1' : (i, j₁) ∈ lam.transpose := lam.transpose.up_left_mem le_rfl hj.le h2
    have hν1 : (i, j₁) ∉ ν.transpose := fun hh => h1 (le_transpose_addStrip hν hh)
    rw [if_pos ⟨h1', h1⟩, if_pos ⟨h2, h2'⟩]
    exact Nat.sub_le_sub_right (T.row_weak' hj h2 hν1) 1
  col_strict' {i₁ i₂ j} hi h2 h1 := by
    have h2' : (i₂, j) ∉ (addStrip ν S h).transpose := fun hh =>
      h1 ((addStrip ν S h).transpose.up_left_mem hi.le le_rfl hh)
    have h1' : (i₁, j) ∈ lam.transpose := lam.transpose.up_left_mem hi.le le_rfl h2
    have hν1 : (i₁, j) ∉ ν.transpose := fun hh => h1 (le_transpose_addStrip hν hh)
    have hne : T i₁ j ≠ 0 := by
      subst hS
      exact fun h0 => h1 ((mem_transpose_addStrip_zeroCols_iff hν hlam T ⟨h1', hν1⟩).2 h0)
    rw [if_pos ⟨h1', h1⟩, if_pos ⟨h2, h2'⟩]
    have := T.col_strict' hi h2 hν1
    change T _ _ < T _ _ at this
    omega
  zeros' h := if_neg (by tauto)

/-- The entries of `removeZeroStrip`: `T r c - 1` on the cells of `λ'/(ν + 1_S)'`, and `0`
elsewhere. -/
theorem removeZeroStrip_apply (hν : ν.colLen 0 ≤ n) (hlam : lam.colLen 0 ≤ n)
    (T : SkewSemistandardYoungTableau lam.transpose ν.transpose) (S : Finset (Fin n))
    (h : StrictAnti (shiftedRows n ν + indicatorVec S)) (hS : zeroCols T = S) (r c : ℕ) :
    removeZeroStrip hν hlam T S h hS r c =
      if (r, c) ∈ lam.transpose ∧ (r, c) ∉ (addStrip ν S h).transpose then T r c - 1 else 0 :=
  rfl

open scoped Classical in
/-- The inverse of `removeZeroStrip`: entries `0` in the cells of `(ν + 1_S)'/ν'`, and the entries
of `T'` raised by one elsewhere. -/
noncomputable def addZeroStrip (hν : ν.colLen 0 ≤ n) (S : Finset (Fin n))
    (h : StrictAnti (shiftedRows n ν + indicatorVec S))
    (T' : SkewSemistandardYoungTableau lam.transpose (addStrip ν S h).transpose) :
    SkewSemistandardYoungTableau lam.transpose ν.transpose where
  inner_le := le_trans (le_transpose_addStrip hν) T'.inner_le
  entry r c := if (r, c) ∈ lam.transpose ∧ (r, c) ∉ ν.transpose then
    (if (r, c) ∈ (addStrip ν S h).transpose then 0 else T' r c + 1) else 0
  row_weak' {i j₁ j₂} hj h2 h1 := by
    have h2ν : (i, j₂) ∉ ν.transpose := fun hh => h1 (ν.transpose.up_left_mem le_rfl hj.le hh)
    have h1' : (i, j₁) ∈ lam.transpose := lam.transpose.up_left_mem le_rfl hj.le h2
    rw [if_pos (And.intro h1' h1), if_pos (And.intro h2 h2ν)]
    by_cases ha : (i, j₁) ∈ (addStrip ν S h).transpose
    · rw [if_pos ha]
      exact Nat.zero_le _
    · have hb : (i, j₂) ∉ (addStrip ν S h).transpose := fun hb =>
        ha ((addStrip ν S h).transpose.up_left_mem le_rfl hj.le hb)
      rw [if_neg ha, if_neg hb]
      exact Nat.succ_le_succ (T'.row_weak' hj h2 ha)
  col_strict' {i₁ i₂ j} hi h2 h1 := by
    have h2ν : (i₂, j) ∉ ν.transpose := fun hh => h1 (ν.transpose.up_left_mem hi.le le_rfl hh)
    have h1' : (i₁, j) ∈ lam.transpose := lam.transpose.up_left_mem hi.le le_rfl h2
    have h2ρ : (i₂, j) ∉ (addStrip ν S h).transpose := by
      intro hh
      rcases (mem_transpose_addStrip hν).1 hh with hh | ⟨_, _, rfl⟩
      · exact h2ν hh
      · rw [mem_transpose_iff_lt_rowLen, not_lt] at h1
        omega
    rw [if_pos (And.intro h1' h1), if_pos (And.intro h2 h2ν), if_neg h2ρ]
    split_ifs with ha
    · exact Nat.succ_pos _
    · exact Nat.succ_lt_succ (T'.col_strict' hi h2 ha)
  zeros' h := if_neg (by tauto)

/-- The entries of `addZeroStrip`: `0` on the cells of `(ν + 1_S)'/ν'`, `T' r c + 1` on the cells of
`λ'/(ν + 1_S)'`, and `0` outside `λ'/ν'`. -/
theorem addZeroStrip_apply (hν : ν.colLen 0 ≤ n) (S : Finset (Fin n))
    (h : StrictAnti (shiftedRows n ν + indicatorVec S))
    (T' : SkewSemistandardYoungTableau lam.transpose (addStrip ν S h).transpose) (r c : ℕ) :
    addZeroStrip hν S h T' r c = if (r, c) ∈ lam.transpose ∧ (r, c) ∉ ν.transpose then
      (if (r, c) ∈ (addStrip ν S h).transpose then 0 else T' r c + 1) else 0 :=
  rfl

open scoped Classical in
/-- The `k`-sets `S` of rows for which `ν + δ + 1_S` is strictly decreasing, i.e. for which
`ν + 1_S` is a Young diagram. -/
noncomputable def stripSets (ν : YoungDiagram) (k : ℕ) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun S => StrictAnti (shiftedRows n ν + indicatorVec S)

/-- `S ∈ stripSets ν k` iff `|S| = k` and `ν + δ + 1_S` is strictly decreasing. -/
theorem mem_stripSets {k : ℕ} {S : Finset (Fin n)} :
    S ∈ stripSets ν k ↔ S.card = k ∧ StrictAnti (shiftedRows n ν + indicatorVec S) := by
  simp [stripSets]

variable (hν : ν.colLen 0 ≤ n) (hlam : lam.colLen 0 ≤ n)

include hν hlam

/-- `addZeroStrip` is a left inverse of `removeZeroStrip`. -/
theorem addZeroStrip_removeZeroStrip (T : SkewSemistandardYoungTableau lam.transpose ν.transpose)
    (S : Finset (Fin n)) (h : StrictAnti (shiftedRows n ν + indicatorVec S))
    (hS : zeroCols T = S) : addZeroStrip hν S h (removeZeroStrip hν hlam T S h hS) = T := by
  subst hS
  refine tableau_ext fun r c => ?_
  rw [addZeroStrip_apply, removeZeroStrip_apply]
  by_cases hs : (r, c) ∈ lam.transpose ∧ (r, c) ∉ ν.transpose
  · have key := mem_transpose_addStrip_zeroCols_iff hν hlam T (h := h) hs
    rw [if_pos hs]
    by_cases hρ : (r, c) ∈ (addStrip ν (zeroCols T) h).transpose
    · rw [if_pos hρ]
      exact (key.1 hρ).symm
    · rw [if_neg hρ, if_pos ⟨hs.1, hρ⟩]
      have := mt key.2 hρ
      omega
  · rw [if_neg hs, tableau_eq_zero T (by tauto)]

/-- `removeZeroStrip` is a left inverse of `addZeroStrip`. -/
theorem removeZeroStrip_addZeroStrip (S : Finset (Fin n))
    (h : StrictAnti (shiftedRows n ν + indicatorVec S))
    (T' : SkewSemistandardYoungTableau lam.transpose (addStrip ν S h).transpose)
    (hS : zeroCols (addZeroStrip hν S h T') = S) :
    removeZeroStrip hν hlam (addZeroStrip hν S h T') S h hS = T' := by
  refine tableau_ext fun r c => ?_
  rw [removeZeroStrip_apply]
  split_ifs with hs
  · have hν' : (r, c) ∉ ν.transpose := fun hh => hs.2 (le_transpose_addStrip hν hh)
    rw [addZeroStrip_apply, if_pos ⟨hs.1, hν'⟩, if_neg hs.2]
    rfl
  · rw [tableau_eq_zero T' (by tauto)]

omit hlam in
/-- The columns whose top cell carries `0` in `addZeroStrip hν S h T'` are exactly those of `S`. -/
theorem zeroCols_addZeroStrip (S : Finset (Fin n))
    (h : StrictAnti (shiftedRows n ν + indicatorVec S))
    (T' : SkewSemistandardYoungTableau lam.transpose (addStrip ν S h).transpose) :
    zeroCols (addZeroStrip hν S h T') = S := by
  ext j
  rw [mem_zeroCols, addZeroStrip_apply]
  have hnot := rowLen_notMem_transpose ν j
  constructor
  · rintro ⟨h1, h0⟩
    rw [if_pos ⟨h1, hnot⟩] at h0
    split_ifs at h0 with hρ
    rcases (mem_transpose_addStrip hν).1 hρ with hh | ⟨_, hj, _⟩
    · exact absurd hh hnot
    · exact hj
  · intro hj
    have hρ : (ν.rowLen j, (j : ℕ)) ∈ (addStrip ν S h).transpose :=
      (mem_transpose_addStrip hν).2 (Or.inr ⟨j.isLt, hj, rfl⟩)
    have h1 := T'.inner_le hρ
    exact ⟨h1, by rw [if_pos ⟨h1, hnot⟩, if_pos hρ]⟩

/-- The number of entries `i` of `removeZeroStrip` is the number of entries `i + 1` of `T`. -/
theorem content_removeZeroStrip (T : SkewSemistandardYoungTableau lam.transpose ν.transpose)
    (S : Finset (Fin n)) (h : StrictAnti (shiftedRows n ν + indicatorVec S))
    (hS : zeroCols T = S) (i : ℕ) :
    (removeZeroStrip hν hlam T S h hS).content i = T.content (i + 1) := by
  subst hS
  unfold SkewSemistandardYoungTableau.content
  congr 1
  ext ⟨r, c⟩
  rw [mem_content_filter, mem_content_filter, removeZeroStrip_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, he⟩
    have hν' : (r, c) ∉ ν.transpose := fun hh => h2 (le_transpose_addStrip hν hh)
    have hne := mt (mem_transpose_addStrip_zeroCols_iff hν hlam T (h := h) ⟨h1, hν'⟩).2 h2
    rw [if_pos ⟨h1, h2⟩] at he
    simp only at he ⊢
    exact ⟨⟨h1, hν'⟩, by omega⟩
  · rintro ⟨⟨h1, h2⟩, he⟩
    have hρ : (r, c) ∉ (addStrip ν (zeroCols T) h).transpose := fun hh => by
      have := (mem_transpose_addStrip_zeroCols_iff hν hlam T (h := h) ⟨h1, h2⟩).1 hh
      simp only at he
      omega
    refine ⟨⟨h1, hρ⟩, ?_⟩
    rw [if_pos ⟨h1, hρ⟩]
    simp only at he ⊢
    omega

omit hlam in
/-- The number of entries `i + 1` of `addZeroStrip hν S h T'` is the number of entries `i` of
`T'`. -/
theorem content_addZeroStrip_succ (S : Finset (Fin n))
    (h : StrictAnti (shiftedRows n ν + indicatorVec S))
    (T' : SkewSemistandardYoungTableau lam.transpose (addStrip ν S h).transpose) (i : ℕ) :
    (addZeroStrip hν S h T').content (i + 1) = T'.content i := by
  unfold SkewSemistandardYoungTableau.content
  congr 1
  ext ⟨r, c⟩
  rw [mem_content_filter, mem_content_filter, addZeroStrip_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, he⟩
    rw [if_pos ⟨h1, h2⟩] at he
    split_ifs at he with hρ
    exact ⟨⟨h1, hρ⟩, by simp only at he ⊢; omega⟩
  · rintro ⟨⟨h1, h2⟩, he⟩
    have hν' : (r, c) ∉ ν.transpose := fun hh => h2 (le_transpose_addStrip hν hh)
    refine ⟨⟨h1, hν'⟩, ?_⟩
    rw [if_pos ⟨h1, hν'⟩, if_neg h2]
    simp only at he ⊢
    omega

/-- The number of entries `0` of `addZeroStrip hν S h T'` is `|S|`. -/
theorem content_addZeroStrip_zero (S : Finset (Fin n))
    (h : StrictAnti (shiftedRows n ν + indicatorVec S))
    (T' : SkewSemistandardYoungTableau lam.transpose (addStrip ν S h).transpose) :
    (addZeroStrip hν S h T').content 0 = S.card := by
  rw [← card_zeroCols hlam, zeroCols_addZeroStrip hν]

/-- The recursion `K_{λ'/ν', (k, k_2, …)} = ∑_S K_{λ'/(ν + 1_S)', (k_2, …)}`, the sum over the
`k`-sets `S` of rows for which `ν + 1_S` is a Young diagram. -/
theorem skewKostkaList_cons (k : ℕ) (L : List ℕ) :
    skewKostkaList lam.transpose ν.transpose (k :: L) =
      ∑ y : stripSets (n := n) ν k,
        skewKostkaList lam.transpose (addStrip ν y.1 (mem_stripSets.1 y.2).2).transpose L := by
  let f : {T : SkewSemistandardYoungTableau lam.transpose ν.transpose //
      ∀ i, T.content i = (k :: L).getD i 0} → stripSets (n := n) ν k := fun T =>
    ⟨zeroCols T.1, mem_stripSets.2 ⟨by rw [card_zeroCols hlam, T.2 0]; rfl,
      strictAnti_zeroCols T.1⟩⟩
  let e : ∀ y, {x // f x = y} ≃
      {T' : SkewSemistandardYoungTableau lam.transpose
        (addStrip ν y.1 (mem_stripSets.1 y.2).2).transpose // ∀ i, T'.content i = L.getD i 0} :=
    fun y =>
    { toFun := fun x => ⟨removeZeroStrip hν hlam x.1.1 y.1 _ (congrArg Subtype.val x.2), fun i => by
        rw [content_removeZeroStrip hν hlam, x.1.2 (i + 1)]
        rfl⟩
      invFun := fun T' => ⟨⟨addZeroStrip hν y.1 _ T'.1, fun i => by
        cases i with
        | zero => exact (content_addZeroStrip_zero hν hlam _ _ _).trans (mem_stripSets.1 y.2).1
        | succ i =>
          rw [content_addZeroStrip_succ hν, T'.2]
          rfl⟩, Subtype.ext (zeroCols_addZeroStrip hν _ _ _)⟩
      left_inv := fun x => Subtype.ext (Subtype.ext
        (addZeroStrip_removeZeroStrip hν hlam x.1.1 y.1 _ (congrArg Subtype.val x.2)))
      right_inv := fun T' => Subtype.ext
        (removeZeroStrip_addZeroStrip hν hlam y.1 _ T'.1 (zeroCols_addZeroStrip hν _ _ _)) }
  have : ∀ y, Finite {x // f x = y} := fun y => Finite.of_equiv _ (e y).symm
  unfold skewKostkaList
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  exact Finset.sum_congr rfl fun y _ => Nat.card_congr (e y)

end Peel

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPolynomial Finset

variable {n : ℕ}

open scoped Classical in
/-- The number of strict chains from `ν + δ` to `λ + δ` with step sizes `k_1, k_2, …` is the skew
Kostka number `K_{λ'/ν', (k_1, k_2, …)}`. -/
theorem card_filter_strictChains (L : List ℕ) {ν lam : YoungDiagram} (hν : ν.colLen 0 ≤ n)
    (hlam : lam.colLen 0 ≤ n) :
    ((strictChains (shiftedRows n ν) L).filter
        fun c => chainEnd (shiftedRows n ν) c = shiftedRows n lam).card =
      skewKostkaList lam.transpose ν.transpose L := by
  induction L generalizing ν with
  | nil =>
    rw [Finset.card_filter,
      sum_strictChains_nil (f := fun γ => if γ = shiftedRows n lam then 1 else 0),
      skewKostkaList_nil]
    by_cases h : ν = lam
    · subst h
      simp
    · rw [if_neg fun h' => h (shiftedRows_injective hν hlam h'), if_neg fun h' => h (by
        simpa using congrArg YoungDiagram.transpose h')]
  | cons k L ih =>
    rw [Finset.card_filter,
      sum_strictChains_cons (f := fun γ => if γ = shiftedRows n lam then 1 else 0),
      skewKostkaList_cons hν hlam]
    change ∑ S ∈ stripSets ν k, _ = _
    rw [← Finset.sum_coe_sort (stripSets ν k)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← ih colLen_addStrip_le, Finset.card_filter, shiftedRows_addStrip]

/-- Every end of a strict chain from `ν + δ` with step sizes `k_1, k_2, …` is `ρ + δ` for a
diagram `ρ` with at most `n` rows and `|ν| + k_1 + k_2 + ⋯` cells. -/
theorem exists_chainEnd_eq_shiftedRows (L : List ℕ) {ν : YoungDiagram} (hν : ν.colLen 0 ≤ n)
    {c : List (Finset (Fin n))} (hc : c ∈ strictChains (shiftedRows n ν) L) :
    ∃ ρ : YoungDiagram, ρ.colLen 0 ≤ n ∧ ρ.cells.card = ν.cells.card + L.sum ∧
      chainEnd (shiftedRows n ν) c = shiftedRows n ρ := by
  induction L generalizing ν c with
  | nil =>
    simp only [strictChains, Finset.mem_singleton] at hc
    subst hc
    exact ⟨ν, hν, by simp, by simp⟩
  | cons k L ih =>
    simp only [strictChains, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hc
    obtain ⟨S, ⟨hS, hstrict⟩, c', hc', rfl⟩ := hc
    rw [← shiftedRows_addStrip (h := hstrict)] at hc'
    obtain ⟨ρ, hρ, hcard, hend⟩ := ih colLen_addStrip_le hc'
    refine ⟨ρ, hρ, ?_, ?_⟩
    · rw [hcard, card_cells_addStrip hν, (Finset.mem_powersetCard.1 hS).2, List.sum_cons,
        add_assoc]
    · rw [chainEnd_cons, ← shiftedRows_addStrip (h := hstrict), hend]

/-- The skew Kostka number of type `μ` is the one of type the list of parts of `μ`. -/
theorem skewKostka_partitionExp {m : ℕ} (A B : YoungDiagram) (μ : m.Partition) :
    skewKostka A B (partitionExp μ) = skewKostkaList A B (μ.parts.sort (· ≥ ·)) :=
  rfl

end EnumerativeCombinatorics
