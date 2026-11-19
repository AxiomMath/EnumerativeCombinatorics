/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.RowInsertion
public import EnumerativeCombinatorics.Permutation.PatternAvoidance
public import EnumerativeCombinatorics.SymmetricFunction.SumSchurFun
public import EnumerativeCombinatorics.YoungTableau.RSK.Symmetry
public import EnumerativeCombinatorics.YoungTableau.DualRSK.Insertion
public import EnumerativeCombinatorics.PPartition.SkewSchurFundamental
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.YoungTableau.StandardTableauCount

/-!
# Descents of permutations and of their RSK tableaux

The descent sets of the two tableaux that RSK attaches to a permutation (Lemma 7.23.1) and the
resulting expansions of `∑_λ s_λ(x) s_λ(y)` and `∑_λ s_λ(x) s_{λ'}(y)` in fundamental
quasisymmetric functions (Theorem 7.23.2), from Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), Section 7.23, pp. 382-383. The second expansion is reached through the
transpose of a standard Young tableau, whose descent set is the complement of the original one.

## Conventions

* A permutation is `w : Equiv.Perm (Fin n)`, the word `w 0, …, w (n - 1)` with values
  `0, …, n - 1` (the book's `w_1 ⋯ w_n` with values `1, …, n`). Its RSK pair is
  `rsk (permNatMatrix w)`, as row lists; `P` holds the values, `Q` the positions.
* Descent sets are `1`-based, as in the book: `D(w)` is `descentSet ⇑w`, `D(w⁻¹)` is
  `invDescentSet w`, and `D(T)` of a standard tableau is `sytDescentSet T`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### The transpose of a standard Young tableau -/

section Transpose

variable {lam : YoungDiagram}

/-- The cells of `λᵗ` are the swapped cells of `λ`. -/
theorem _root_.YoungDiagram.cells_transpose_eq_map (lam : YoungDiagram) :
    lam.transpose.cells = lam.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext c
  simp [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap]

/-- The transpose `Tᵗ` of a standard Young tableau `T` of shape `λ`: the standard Young tableau
of the conjugate shape `λ'` with `Tᵗ(i, j) = T(j, i)`. -/
@[enumerative_combinatorics "def_7_23_p383_syt_transpose"]
def sytTranspose (T : StandardYoungTableau lam) : StandardYoungTableau lam.transpose :=
  ⟨⟨fun i j => T.1 j i,
    fun {i j₁ j₂} h hc => (T.1.col_strict h (YoungDiagram.mem_transpose.mp hc)).le,
    fun {i₁ i₂ j} h hc => by
      have hc' : (j, i₂) ∈ lam := YoungDiagram.mem_transpose.mp hc
      have hc₁ : (j, i₁) ∈ lam := lam.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, h.le⟩) hc'
      exact lt_of_le_of_ne (T.1.row_weak h hc')
        (mt (T.eq_of_entry_eq_of_mem_cells hc₁ hc') (by simp [h.ne])),
    fun {i j} hc => T.1.zeros fun h' => hc (YoungDiagram.mem_transpose.mpr h')⟩,
    fun k => by
      have hk := T.2 k
      unfold tabContent at hk ⊢
      rw [YoungDiagram.cells_transpose_eq_map, Finset.filter_map, Finset.card_map,
        Finset.card_map]
      exact hk⟩

end Transpose

/-! ### Bumping in one row -/

/-- Bumping `k` into the row `a :: r`: if `k < a` then `k` replaces `a`, which is bumped; otherwise
`a` stays and `k` is bumped into `r`. -/
theorem rowBump_cons (a : ℕ) (r : List ℕ) (k : ℕ) :
    rowBump (a :: r) k =
      if k < a then (k :: r, some a) else (a :: (rowBump r k).1, (rowBump r k).2) := by
  simp [rowBump, rowBumpBy, rskLt]

/-- An element bumped out of a row by inserting `k` is strictly greater than `k`. -/
theorem lt_of_rowBump_snd_eq_some {r : List ℕ} {k y : ℕ} (h : (rowBump r k).2 = some y) :
    k < y := by
  induction r with
  | nil => simp [rowBump] at h
  | cons a r ih =>
    rw [rowBump_cons] at h
    split_ifs at h with hka
    · simp_all
    · exact ih h

/-- Every entry of the row obtained by bumping `k` into `r` is an entry of `r` or equal to `k`. -/
theorem mem_rowBump_fst {r : List ℕ} {k x : ℕ} (h : x ∈ (rowBump r k).1) : x ∈ r ∨ x = k := by
  induction r with
  | nil => simp_all [rowBump]
  | cons a r ih =>
    rw [rowBump_cons] at h
    split_ifs at h with hka
    · simp only [List.mem_cons] at h ⊢
      tauto
    · simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases ih h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'

/-! ### The depth of a row insertion -/

/-- The depth of the insertion of `k` into `r :: rs`: `0` if `k` bumps nothing from `r`, and
otherwise one more than the depth of the insertion of the bumped element into `rs`. -/
theorem insDepth_cons (r : List ℕ) (rs : List (List ℕ)) (k : ℕ) :
    insDepth (r :: rs) k = match (rowBump r k).2 with
      | none => 0
      | some b => insDepth rs b + 1 := rfl

/-- Row insertion of `k` into `r :: rs` replaces `r` by the bumped row and, if an element is
bumped, inserts it into `rs`. -/
theorem rowInsert_cons_eq_match_snd (r : List ℕ) (rs : List (List ℕ)) (k : ℕ) :
    rowInsert (r :: rs) k = match (rowBump r k).2 with
      | none => (rowBump r k).1 :: rs
      | some b => (rowBump r k).1 :: rowInsert rs b := by
  change rowInsertBy rskLt (r :: rs) k = _
  simp only [rowInsertBy]
  change (match rowBump r k with
    | (r', none) => r' :: rs
    | (r', some b) => r' :: rowInsertBy rskLt rs b) = _
  rcases rowBump r k with ⟨r', _ | b⟩ <;> rfl

/-- The row of the cell added by the row insertion `P ← k` is `insDepth P k`. -/
theorem newCell_fst_eq_insDepth (P : List (List ℕ)) (k : ℕ) :
    (newCell P k).1 = insDepth P k := by
  suffices h : ∀ (P : List (List ℕ)) (i k : ℕ), ∃ c,
      (insertionPathFromBy rskLt i P k).getLast? = some c ∧ c.1 = i + insDepth P k by
    obtain ⟨c, hc, hc1⟩ := h P 0 k
    simp only [newCell, newCellBy, insertionPathBy, hc, Option.getD_some, hc1, zero_add]
  intro P
  induction P with
  | nil => intro i k; exact ⟨(i, 0), rfl, by simp [insDepth]⟩
  | cons r rs ih =>
    intro i k
    rw [insDepth_cons]
    simp only [insertionPathFromBy]
    change ∃ c, (match rowBump r k with
      | (_, none) => [(i, (r.takeWhile fun a => !rskLt k a).length)]
      | (_, some b) => (i, (r.takeWhile fun a => !rskLt k a).length) ::
          insertionPathFromBy rskLt (i + 1) rs b).getLast? = some c ∧ c.1 = i + _
    rcases rowBump r k with ⟨r', _ | b⟩
    · exact ⟨_, rfl, by simp⟩
    · obtain ⟨c, hc, hc1⟩ := ih (i + 1) b
      refine ⟨c, ?_, by simp only at hc1 ⊢; omega⟩
      rw [List.getLast?_cons, hc]
      rfl

/-- The cell added by a row insertion lies in a row of index at most the number of rows. -/
theorem insDepth_le_length (P : List (List ℕ)) (k : ℕ) : insDepth P k ≤ P.length := by
  induction P generalizing k with
  | nil => simp [insDepth]
  | cons r rs ih =>
    rw [insDepth_cons]
    rcases (rowBump r k).2 with _ | b
    · simp
    · simpa using ih b

/-- The number of rows of `P ← k` is the maximum of `P.length` and `insDepth P k + 1`. -/
theorem length_rowInsert (P : List (List ℕ)) (k : ℕ) :
    (rowInsert P k).length = max P.length (insDepth P k + 1) := by
  induction P generalizing k with
  | nil => simp [rowInsert_nil, insDepth]
  | cons r rs ih =>
    rw [rowInsert_cons_eq_match_snd, insDepth_cons]
    rcases (rowBump r k).2 with _ | b
    · simp
    · simp only [List.length_cons, ih b]
      omega

/-- Row insertion into a tableau with weakly increasing rows gives a tableau with weakly increasing
rows. -/
theorem sorted_rowInsert {P : List (List ℕ)} (hP : ∀ r ∈ P, r.Pairwise (· ≤ ·)) (k : ℕ) :
    ∀ r ∈ rowInsert P k, r.Pairwise (· ≤ ·) := by
  induction P generalizing k with
  | nil => simp [rowInsert_nil]
  | cons r rs ih =>
    have hr := hP r (List.mem_cons_self ..)
    have hrs : ∀ r ∈ rs, r.Pairwise (· ≤ ·) := fun r' h => hP r' (List.mem_cons_of_mem _ h)
    rw [rowInsert_cons_eq_match_snd]
    rcases (rowBump r k).2 with _ | b
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ pairwise_rowBumpBy_rskLt hr k
      · exact hrs x h
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ pairwise_rowBumpBy_rskLt hr k
      · exact ih hrs b x h

/-- **Row bumping lemma, `j ≤ k`** (Lemma 7.11.2(b)): the cell added by `(P ← j) ← k` is in a
row weakly above that of the cell added by `P ← j`. -/
theorem insDepth_rowInsert_le {P : List (List ℕ)} (hP : ∀ r ∈ P, r.Pairwise (· ≤ ·)) {j k : ℕ}
    (hjk : j ≤ k) : insDepth (rowInsert P j) k ≤ insDepth P j := by
  induction P generalizing j k with
  | nil =>
    simp only [rowInsert_nil, insDepth_cons, insDepth]
    rw [rowBump_cons, if_neg (by omega)]
    simp [rowBump]
  | cons r rs ih =>
    have hr := hP r (List.mem_cons_self ..)
    have hrs : ∀ r ∈ rs, r.Pairwise (· ≤ ·) := fun r' h => hP r' (List.mem_cons_of_mem _ h)
    obtain ⟨-, hA, hB⟩ := rowBump_rowBump_of_le hr hjk
    replace hA : (rowBump r j).2 = none → (rowBump (rowBump r j).1 k).2 = none := hA
    rw [rowInsert_cons_eq_match_snd, insDepth_cons r]
    rcases hb : (rowBump r j).2 with _ | y
    · simp only [insDepth_cons, hA hb]
      exact le_rfl
    · simp only [insDepth_cons]
      rcases hb' : (rowBump (rowBump r j).1 k).2 with _ | y'
      · simp
      · simpa using ih hrs (hB y y' hb hb')

/-- **Row bumping lemma, `k < j`**: the cell added by `(P ← j) ← k` is in a row strictly below
that of the cell added by `P ← j`. -/
theorem insDepth_lt_insDepth_rowInsert (P : List (List ℕ)) {j k : ℕ} (hkj : k < j) :
    insDepth P j < insDepth (rowInsert P j) k := by
  induction P generalizing j k with
  | nil =>
    simp only [rowInsert_nil, insDepth_cons, insDepth]
    rw [rowBump_cons, if_pos hkj]
    simp
  | cons r rs ih =>
    obtain ⟨y', hy', hy'j⟩ := rowBump_rowBump_of_lt (r := r) hkj
    replace hy' : (rowBump (rowBump r j).1 k).2 = some y' := hy'
    rw [rowInsert_cons_eq_match_snd, insDepth_cons r]
    rcases hb : (rowBump r j).2 with _ | y
    · simp only [insDepth_cons, hy']
      exact Nat.succ_pos _
    · simp only [insDepth_cons, hy']
      have := lt_of_rowBump_snd_eq_some hb
      exact Nat.succ_lt_succ (ih (j := y) (k := y') (by omega))

/-! ### RSK of a word with top line `0, 1, …, t - 1` -/

/-- RSK of the two-line array with columns `(0, f 0), …, (t - 1, f (t - 1))`. -/
def rskPrefix (f : ℕ → ℕ) (t : ℕ) : List (List ℕ) × List (List ℕ) :=
  rskList ((List.range t).map fun x => (x, f x))

/-- The row of `Q` receiving the entry `x`: that of the cell added by inserting `f x`. -/
def rskRowOf (f : ℕ → ℕ) (x : ℕ) : ℕ := insDepth (rskPrefix f x).1 (f x)

/-- RSK of the empty two-line array is the pair of empty tableaux. -/
theorem rskPrefix_zero (f : ℕ → ℕ) : rskPrefix f 0 = ([], []) := rfl

/-- The `(t + 1)`-st step of RSK: `P` becomes `P ← f t`, and `t` is appended to row `rskRowOf f t`
of `Q`. -/
theorem rskPrefix_succ (f : ℕ → ℕ) (t : ℕ) :
    rskPrefix f (t + 1) = (rowInsert (rskPrefix f t).1 (f t),
      appendAtRow (rskPrefix f t).2 (rskRowOf f t) t) := by
  rw [rskRowOf, ← newCell_fst_eq_insDepth]
  simp only [rskPrefix, rskList, rskListBy, List.range_succ, List.map_append, List.foldl_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rfl

/-- After `t` steps of RSK, the rows of `P` are weakly increasing, `P` and `Q` have the same number
of rows, and the `i`-th row of `Q` consists of the `x < t` with `rskRowOf f x = i`. -/
theorem rskPrefix_invariant (f : ℕ → ℕ) (t : ℕ) :
    (∀ r ∈ (rskPrefix f t).1, r.Pairwise (· ≤ ·)) ∧
      (rskPrefix f t).1.length = (rskPrefix f t).2.length ∧
      ∀ i x, x ∈ (rskPrefix f t).2.getD i [] ↔ x < t ∧ rskRowOf f x = i := by
  induction t with
  | zero => simp [rskPrefix_zero]
  | succ t ih =>
    obtain ⟨hs, hl, hm⟩ := ih
    have hle : rskRowOf f t ≤ (rskPrefix f t).2.length :=
      hl ▸ insDepth_le_length _ _
    rw [rskPrefix_succ]
    refine ⟨sorted_rowInsert hs _, ?_, fun i x => ?_⟩
    · have hd := insDepth_le_length (rskPrefix f t).1 (f t)
      rw [length_rowInsert, length_appendAtRow hle, ← hl]
      change _ = _ + if insDepth (rskPrefix f t).1 (f t) = _ then 1 else 0
      split_ifs <;> omega
    · rw [getD_appendAtRow _ _ _ hle]
      split_ifs with hi
      · rw [List.mem_append, hm, List.mem_singleton]
        grind
      · rw [hm]
        grind

/-- The entry `t + 1` of the recording tableau is in a lower row than the entry `t` if and only
if `f (t + 1) < f t`. -/
theorem rskRowOf_lt_rskRowOf_succ_iff (f : ℕ → ℕ) (t : ℕ) :
    rskRowOf f t < rskRowOf f (t + 1) ↔ f (t + 1) < f t := by
  have hs := (rskPrefix_invariant f t).1
  have h : rskRowOf f (t + 1) = insDepth (rowInsert (rskPrefix f t).1 (f t)) (f (t + 1)) := by
    rw [rskRowOf, rskPrefix_succ]
  rw [h]
  constructor
  · intro hlt
    by_contra hge
    exact absurd (insDepth_rowInsert_le hs (not_lt.mp hge)) (not_le.mpr hlt)
  · exact insDepth_lt_insDepth_rowInsert _

/-! ### Permutations -/

/-- A permutation of `Fin n` as a function `ℕ → ℕ` (`0` outside `[0, n)`). -/
def permFun {n : ℕ} (w : Equiv.Perm (Fin n)) (x : ℕ) : ℕ :=
  if h : x < n then (w ⟨x, h⟩ : ℕ) else 0

/-- On `i : Fin n`, `permFun w` takes the value `w i`. -/
theorem permFun_val {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : permFun w i = w i := by
  simp [permFun]

/-- The multiset of the permutation matrix of `w` is the multiset of the pairs `(x, w x)` with
`x < n`. -/
theorem toMultiset_permNatMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (permNatMatrix w).toMultiset = ↑((List.range n).map fun x => (x, permFun w x)) := by
  rw [permNatMatrix, Finsupp.toMultiset_sum]
  simp only [Finsupp.toMultiset_single, one_smul, ← permFun_val w]
  rw [Fin.sum_univ_eq_sum_range (fun x => ({(x, permFun w x)} : Multiset (ℕ × ℕ))),
    Finset.sum_eq_multiset_sum]
  have : (fun i => ({(i, permFun w i)} : Multiset (ℕ × ℕ))) =
      (fun p => ({p} : Multiset (ℕ × ℕ))) ∘ fun i => (i, permFun w i) := rfl
  rw [this, ← Multiset.map_map, Multiset.sum_map_singleton, Finset.range_val, Multiset.range,
    Multiset.map_coe]

/-- RSK of the permutation matrix of `w` is RSK of the two-line array with the columns `(x, w x)`,
`x < n`. -/
theorem rsk_permNatMatrix_eq_rskPrefix {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rsk (permNatMatrix w) = rskPrefix (permFun w) n := by
  have h : (List.range n).zip (List.ofFn fun k => (w k : ℕ)) =
      (List.range n).map fun x => (x, permFun w x) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.length_zip, List.length_range, List.length_ofFn, min_self] at h1
    simp [permFun, h1]
  rw [rsk, twoLineArray_permNatMatrix, h]
  rfl

/-! ### Row lists of tableaux -/

/-- `x` lies in the `i`-th row list of a semistandard tableau `T` if and only if `T i j = x` for
some cell `(i, j)` of its shape. -/
theorem mem_getD_ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i x : ℕ) :
    x ∈ (ssytRows T).getD i [] ↔ ∃ j, (i, j) ∈ μ ∧ T i j = x := by
  rw [ssytRows, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases hi : i < μ.rowLens.length
  · rw [List.getElem?_eq_getElem hi, YoungDiagram.get_rowLens]
    simp [YoungDiagram.mem_iff_lt_rowLen]
  · rw [List.getElem?_eq_none (not_lt.mp hi)]
    simp only [Option.map_none, Option.getD_none, List.not_mem_nil, false_iff, not_exists,
      not_and]
    intro j hj
    rw [YoungDiagram.length_rowLens] at hi
    exact absurd (YoungDiagram.mem_iff_lt_colLen.mp
      (μ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le j⟩) hj)) hi

/-! ### Lemma 7.23.1 -/

/-- Lemma 7.23.1, second assertion (p. 382): if `w ∈ 𝔖_n` and `w →RSK (P, Q)`, then the
recording tableau has the descent set of `w`, `D(Q) = D(w)`. -/
@[enumerative_combinatorics "lem_7_23_1b"]
theorem sytDescentSet_recording_eq_descentSet {n : ℕ} (w : Equiv.Perm (Fin n))
    {lam : YoungDiagram} (P Q : StandardYoungTableau lam)
    (h : rsk (permNatMatrix w) = (ssytRows P.1, ssytRows Q.1)) :
    sytDescentSet Q = descentSet ⇑w := by
  rw [rsk_permNatMatrix_eq_rskPrefix] at h
  have hm := (rskPrefix_invariant (permFun w) n).2.2
  rw [h] at hm
  simp only at hm
  have hrow : ∀ c ∈ lam, Q.1 c.1 c.2 < n ∧ rskRowOf (permFun w) (Q.1 c.1 c.2) = c.1 :=
    fun c hc => (hm c.1 _).mp ((mem_getD_ssytRows Q.1 c.1 _).mpr ⟨c.2, hc, rfl⟩)
  ext m
  simp only [sytDescentSet, descentSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨-, h1, c, hc, d, hd, hcm, hdm, hlt⟩
    obtain ⟨hcn, hcr⟩ := hrow c hc
    obtain ⟨hdn, hdr⟩ := hrow d hd
    set t := Q.1 c.1 c.2
    have hdt : Q.1 d.1 d.2 = t + 1 := by omega
    rw [hdt] at hdn hdr
    have hdes := (rskRowOf_lt_rskRowOf_succ_iff (permFun w) t).mp (by omega)
    refine ⟨⟨t, hcn⟩, ⟨⟨t + 1, hdn⟩, rfl, ?_⟩, by simp only; omega⟩
    rwa [Fin.lt_def, ← permFun_val, ← permFun_val]
  · rintro ⟨i, ⟨j, hj, hw⟩, rfl⟩
    have hdes : rskRowOf (permFun w) i < rskRowOf (permFun w) (i + 1) := by
      rwa [rskRowOf_lt_rskRowOf_succ_iff, ← hj, permFun_val, permFun_val]
    obtain ⟨a, ha, hQa⟩ := (mem_getD_ssytRows Q.1 _ _).mp
      ((hm (rskRowOf (permFun w) i) i).mpr ⟨i.2, rfl⟩)
    obtain ⟨b, hb, hQb⟩ := (mem_getD_ssytRows Q.1 _ _).mp
      ((hm (rskRowOf (permFun w) (i + 1)) (i + 1)).mpr ⟨by omega, rfl⟩)
    exact ⟨hQb ▸ StandardYoungTableau.entry_lt_card_cells Q hb, by omega, _, ha, _, hb,
      by simp only [hQa], hQb, hdes⟩

/-- Lemma 7.23.1, first assertion (p. 382): if `w ∈ 𝔖_n` and `w →RSK (P, Q)`, then the
insertion tableau has the descent set of `w⁻¹`, `D(P) = D(w⁻¹)`. -/
@[enumerative_combinatorics "lem_7_23_1a"]
theorem sytDescentSet_insertion_eq_invDescentSet {n : ℕ} (w : Equiv.Perm (Fin n))
    {lam : YoungDiagram} (P Q : StandardYoungTableau lam)
    (h : rsk (permNatMatrix w) = (ssytRows P.1, ssytRows Q.1)) :
    sytDescentSet P = invDescentSet w := by
  have h' : rsk (permNatMatrix w⁻¹) = (ssytRows Q.1, ssytRows P.1) := by
    rw [rsk_permNatMatrix_inv, h]
    rfl
  exact sytDescentSet_recording_eq_descentSet w⁻¹ Q P h'

/-! ### Theorem 7.23.2 -/

/-! ### Schur functions as sums over standard tableaux -/

section Schur

variable (R : Type*) [CommRing R]

/-- `L_{co(S)}` depends on the length only through its value. -/
theorem fundamentalQSym_compOfSet_congr {N n : ℕ} (h : N = n) (S : Finset ℕ) :
    fundamentalQSym R (compOfSet N S) = fundamentalQSym R (compOfSet n S) := by
  subst h
  rfl

/-- Theorem 7.19.7 for straight shapes with `n` cells: `s_λ = ∑_T L_{co(D(T))}`. -/
theorem schurFun_eq_sum_fundamentalQSym_sytDescentSet {n : ℕ} (lam : YoungDiagram)
    (hn : lam.cells.card = n) :
    schurFun R lam = ∑ T : SkewStandardYoungTableau lam ⊥,
      fundamentalQSym R (compOfSet n (sytDescentSet (skewStandardEquivOfBot lam T))) := by
  rw [← skewSchurFun_bot, skewSchurFun_eq_sum_fundamentalQSym R bot_le]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [skewSytDescentSet_eq_sytDescentSet]
  exact fundamentalQSym_compOfSet_congr R (by simpa [YoungDiagram.cells_bot] using hn) _

end Schur

/-! ### Pairs of standard tableaux and permutations -/

/-- RSK matches the pairs `(P, Q)` of standard tableaux of a common shape `λ ⊢ n` with the
permutations `w ∈ 𝔖_n`, with `D(P) = D(w⁻¹)` and `D(Q) = D(w)` (Lemma 7.23.1): any function of
the two descent sets has the same sum over both. -/
theorem sum_sytPairs_eq_sum_perm {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : Finset ℕ → Finset ℕ → M) :
    ∑ μ : n.Partition, ∑ P : SkewStandardYoungTableau (youngDiagramOf μ) ⊥,
      ∑ Q : SkewStandardYoungTableau (youngDiagramOf μ) ⊥,
        g (sytDescentSet (skewStandardEquivOfBot _ P))
          (sytDescentSet (skewStandardEquivOfBot _ Q)) =
      ∑ w : Equiv.Perm (Fin n), g (invDescentSet w) (descentSet ⇑w) := by
  have hcard : ∀ μ : n.Partition, (youngDiagramOf μ).cells.card = n := fun μ =>
    (bijOn_youngDiagramOf n).mapsTo (Set.mem_univ μ)
  have hex : ∀ x : Σ μ : n.Partition, SkewStandardYoungTableau (youngDiagramOf μ) ⊥ ×
      SkewStandardYoungTableau (youngDiagramOf μ) ⊥, ∃ w : Equiv.Perm (Fin n),
      rsk (permNatMatrix w) = (ssytRows (skewStandardEquivOfBot _ x.2.1).1,
        ssytRows (skewStandardEquivOfBot _ x.2.2).1) := fun x =>
    ((rsk_permNatMatrix n).2 _ _ _ (hcard x.1) (skewStandardEquivOfBot _ x.2.1).2
      (skewStandardEquivOfBot _ x.2.2).2).exists
  let f : (Σ μ : n.Partition, SkewStandardYoungTableau (youngDiagramOf μ) ⊥ ×
      SkewStandardYoungTableau (youngDiagramOf μ) ⊥) → Equiv.Perm (Fin n) :=
    fun x => (hex x).choose
  have hf : ∀ x, rsk (permNatMatrix (f x)) = (ssytRows (skewStandardEquivOfBot _ x.2.1).1,
      ssytRows (skewStandardEquivOfBot _ x.2.2).1) := fun x => (hex x).choose_spec
  refine Eq.trans ?_ (Fintype.sum_bijective f ⟨?_, ?_⟩
    (fun x => g (sytDescentSet (skewStandardEquivOfBot _ x.2.1))
      (sytDescentSet (skewStandardEquivOfBot _ x.2.2))) _ fun x => ?_)
  · rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
  · rintro ⟨μ, P, Q⟩ ⟨μ', P', Q'⟩ h
    have h1 := hf ⟨μ, P, Q⟩
    rw [h, hf ⟨μ', P', Q'⟩] at h1
    simp only [Prod.mk.injEq] at h1
    have hP := ssytRows_injective _ _ h1.1.symm
    have hQ := ssytRows_injective _ _ h1.2.symm
    have hμ : μ = μ' :=
      (bijOn_youngDiagramOf n).injOn (Set.mem_univ _) (Set.mem_univ _) (Sigma.mk.inj hP).1
    subst hμ
    have hP' := eq_of_heq (Sigma.mk.inj hP).2
    have hQ' := eq_of_heq (Sigma.mk.inj hQ).2
    have eP : P = P' := (skewStandardEquivOfBot _).injective (Subtype.ext hP')
    have eQ : Q = Q' := (skewStandardEquivOfBot _).injective (Subtype.ext hQ')
    rw [eP, eQ]
  · intro w
    obtain ⟨ν, P, Q, hν, hP, hQ, hw⟩ := (rsk_permNatMatrix n).1 w
    obtain ⟨μ, -, rfl⟩ := (bijOn_youngDiagramOf n).surjOn (show ν ∈ {ν : YoungDiagram |
      ν.cells.card = n} from hν)
    refine ⟨⟨μ, (skewStandardEquivOfBot _).symm ⟨P, hP⟩,
      (skewStandardEquivOfBot _).symm ⟨Q, hQ⟩⟩, ?_⟩
    have hu := (rsk_permNatMatrix n).2 _ P Q hν hP hQ
    refine hu.unique ?_ hw
    rw [hf]
    simp
  · rw [sytDescentSet_insertion_eq_invDescentSet (f x) _ _ (hf x),
      sytDescentSet_recording_eq_descentSet (f x) _ _ (hf x)]

/-- Theorem 7.23.2, (7.114) (p. 383): `∑_{λ ⊢ n} s_λ(x) s_λ(y) =
∑_{w ∈ 𝔖_n} L_{co(w⁻¹)}(x) L_{co(w)}(y)`. -/
@[enumerative_combinatorics "thm_7_23_2a"]
theorem sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym (R : Type*) [CommRing R] (n : ℕ) :
    ∑ μ : n.Partition, xVars R (schurFun R (youngDiagramOf μ)) *
        yVars R (schurFun R (youngDiagramOf μ)) =
      ∑ w : Equiv.Perm (Fin n), xVars R (fundamentalQSym R (descentComp w⁻¹)) *
        yVars R (fundamentalQSym R (descentComp w)) := by
  have hcard : ∀ μ : n.Partition, (youngDiagramOf μ).cells.card = n := fun μ =>
    (bijOn_youngDiagramOf n).mapsTo (Set.mem_univ μ)
  have h := sum_sytPairs_eq_sum_perm n fun S T =>
    xVars R (fundamentalQSym R (compOfSet n S)) * yVars R (fundamentalQSym R (compOfSet n T))
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [schurFun_eq_sum_fundamentalQSym_sytDescentSet R _ (hcard μ), map_sum, map_sum,
    Finset.sum_mul_sum]

/-! ### Standard tableaux -/

section Standard

variable {lam : YoungDiagram}

/-- In a standard Young tableau the entries strictly increase along the componentwise order of
the cells. -/
theorem StandardYoungTableau.entry_lt_of_le {T : StandardYoungTableau lam} {c d : ℕ × ℕ}
    (hd : d ∈ lam) (hcd : c ≤ d) (hne : c ≠ d) : T.1 c.1 c.2 < T.1 d.1 d.2 := by
  have hc : c ∈ lam := lam.isLowerSet hcd hd
  have hm : (c.1, d.2) ∈ lam := lam.isLowerSet (Prod.mk_le_mk.mpr ⟨hcd.1, le_rfl⟩) hd
  have h1 : T.1 c.1 c.2 ≤ T.1 c.1 d.2 := T.1.row_weak_of_le hcd.2 hm
  have h2 : T.1 c.1 d.2 ≤ T.1 d.1 d.2 := T.1.col_weak hcd.1 hd
  exact lt_of_le_of_ne (h1.trans h2) (mt (T.eq_of_entry_eq_of_mem_cells hc hd) hne)

/-- Every `k < |λ|` is an entry of a standard Young tableau of shape `λ`. -/
theorem StandardYoungTableau.exists_entry_eq (T : StandardYoungTableau lam) {k : ℕ}
    (hk : k < lam.cells.card) : ∃ c ∈ lam.cells, T.1 c.1 c.2 = k := by
  have h := T.2 k
  have hone : onesExp lam.cells.card k = 1 := by
    simp only [onesExp, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp [hk]
  rw [hone] at h
  unfold tabContent at h
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (lam.cells.filter fun c =>
    T.1 c.1 c.2 = k).card)
  exact ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩

/-- The Young diagram `λᵗ` has as many cells as `λ`. -/
theorem card_cells_youngDiagram_transpose (lam : YoungDiagram) :
    lam.transpose.cells.card = lam.cells.card := by
  rw [YoungDiagram.cells_transpose_eq_map, Finset.card_map]

end Standard

/-- A descent of `Tᵗ` lies in `[n - 1]` and is not a descent of `T`. -/
theorem mem_sdiff_of_mem_sytDescentSet_sytTranspose {lam : YoungDiagram}
    (T : StandardYoungTableau lam) {i : ℕ} (h : i ∈ sytDescentSet (sytTranspose T)) :
    i ∈ Icc 1 (lam.cells.card - 1) \ sytDescentSet T := by
  simp only [sytDescentSet, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff,
    Finset.mem_Icc, card_cells_youngDiagram_transpose] at h ⊢
  obtain ⟨hi, h1, c, hc, d, hd, hci, hdi, hcd⟩ := h
  refine ⟨⟨h1, by omega⟩, ?_⟩
  rintro ⟨-, -, c', hc', d', hd', hci', hdi', hcd'⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hc hd
  change T.1 c.2 c.1 + 1 = i at hci
  change T.1 d.2 d.1 = i at hdi
  rw [YoungDiagram.mem_cells] at hc' hd'
  have ec : c' = c.swap :=
    StandardYoungTableau.eq_of_entry_eq_of_mem_cells (T := T) hc' hc (by
      change T.1 c'.1 c'.2 = T.1 c.2 c.1
      omega)
  have ed : d' = d.swap :=
    StandardYoungTableau.eq_of_entry_eq_of_mem_cells (T := T) hd' hd (by
      change T.1 d'.1 d'.2 = T.1 d.2 d.1
      omega)
  subst ec ed
  simp only [Prod.fst_swap] at hcd'
  have hm : (c.2, d.1) ∈ lam := lam.isLowerSet (Prod.mk_le_mk.mpr ⟨hcd'.le, le_rfl⟩) hd
  have a1 := StandardYoungTableau.entry_lt_of_le (T := T) hm
    (c := (c.2, c.1)) (Prod.mk_le_mk.mpr ⟨le_rfl, hcd.le⟩)
    (fun h => hcd.ne (congrArg Prod.snd h))
  have a2 := StandardYoungTableau.entry_lt_of_le (T := T) hd
    (c := (c.2, d.1)) (Prod.mk_le_mk.mpr ⟨hcd'.le, le_rfl⟩)
    (fun h => hcd'.ne (congrArg Prod.fst h))
  simp only at a1 a2
  omega

/-- An element of `[n - 1]` that is not a descent of `T` is a descent of `Tᵗ`. -/
theorem mem_sytDescentSet_sytTranspose_of_mem_sdiff {lam : YoungDiagram}
    (T : StandardYoungTableau lam) {i : ℕ}
    (h : i ∈ Icc 1 (lam.cells.card - 1) \ sytDescentSet T) :
    i ∈ sytDescentSet (sytTranspose T) := by
  simp only [sytDescentSet, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff,
    Finset.mem_Icc, card_cells_youngDiagram_transpose] at h ⊢
  obtain ⟨⟨h1, hi⟩, hnot⟩ := h
  have hN : i < lam.cells.card := by omega
  obtain ⟨c, hc, hci⟩ := StandardYoungTableau.exists_entry_eq T (k := i - 1) (by omega)
  obtain ⟨d, hd, hdi⟩ := StandardYoungTableau.exists_entry_eq T hN
  have hcd1 : ¬ c.1 < d.1 := fun h => hnot ⟨hN, h1, c, hc, d, hd, by omega, hdi, h⟩
  refine ⟨hN, h1, c.swap, ?_, d.swap, ?_, ?_, ?_, ?_⟩
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
    exact hc
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
    exact hd
  · change T.1 c.1 c.2 + 1 = i
    omega
  · exact hdi
  · simp only [Prod.fst_swap]
    by_contra hcd2
    rw [YoungDiagram.mem_cells] at hd
    have hle : d ≤ c := Prod.mk_le_mk.mpr ⟨by omega, by omega⟩
    have hne : d ≠ c := by
      rintro rfl
      omega
    have := StandardYoungTableau.entry_lt_of_le (T := T)
      ((YoungDiagram.mem_cells _).mp hc) hle hne
    omega

/-- The descent set of the transpose of a standard Young tableau `T` with `n` cells is the
complement of `D(T)` in `[n - 1]`: `D(Tᵗ) = [n - 1] - D(T)` (used for (7.115), p. 383). -/
@[enumerative_combinatorics "lem_7_23_p383_sytDescentSet_transpose"]
theorem sytDescentSet_sytTranspose {lam : YoungDiagram} (T : StandardYoungTableau lam) :
    sytDescentSet (sytTranspose T) = Icc 1 (lam.cells.card - 1) \ sytDescentSet T := by
  ext i
  exact ⟨mem_sdiff_of_mem_sytDescentSet_sytTranspose T,
    mem_sytDescentSet_sytTranspose_of_mem_sdiff T⟩

/-! ### Transposition is a bijection of standard tableaux -/

/-- `T ↦ Tᵗ` is injective. -/
theorem sytTranspose_injective {lam : YoungDiagram} :
    Function.Injective (sytTranspose (lam := lam)) := by
  intro T T' h
  apply Subtype.ext
  apply DFunLike.coe_injective
  funext i j
  exact congrArg (fun S : StandardYoungTableau lam.transpose => S.1 j i) h

/-- `T ↦ Tᵗ` is a bijection from the standard tableaux of shape `λ` to those of shape `λᵗ`. -/
theorem sytTranspose_bijective (lam : YoungDiagram) :
    Function.Bijective (sytTranspose (lam := lam)) := by
  refine ⟨sytTranspose_injective, ?_⟩
  intro S
  have hS : (S.1 : ℕ → ℕ → ℕ) = (sytTranspose (sytTranspose S)).1 := rfl
  have key : ∀ {ν : YoungDiagram} (hν : ν = lam.transpose.transpose)
      (S' : StandardYoungTableau ν), (S'.1 : ℕ → ℕ → ℕ) = (fun i j => S.1 j i) →
      ∃ T : StandardYoungTableau lam, sytTranspose T = S := by
    intro ν hν S' hS'
    rw [YoungDiagram.transpose_transpose] at hν
    subst hν
    refine ⟨S', ?_⟩
    apply Subtype.ext
    apply DFunLike.coe_injective
    funext i j
    change S'.1 j i = S.1 i j
    rw [hS']
  exact key rfl (sytTranspose S) rfl

section Schur

variable (R : Type*) [CommRing R]

/-- `s_{λᵗ} = ∑_T L_{co([n - 1] - D(T))}`, `T` ranging over the standard tableaux of shape
`λ`, `n = |λ|`. -/
theorem schurFun_transpose_eq_sum_fundamentalQSym {n : ℕ} (lam : YoungDiagram)
    (hn : lam.cells.card = n) :
    schurFun R lam.transpose = ∑ T : SkewStandardYoungTableau lam ⊥,
      fundamentalQSym R
        (compOfSet n (Icc 1 (n - 1) \ sytDescentSet (skewStandardEquivOfBot lam T))) := by
  rw [schurFun_eq_sum_fundamentalQSym_sytDescentSet R lam.transpose
    ((card_cells_youngDiagram_transpose lam).trans hn)]
  let e : SkewStandardYoungTableau lam ⊥ ≃ SkewStandardYoungTableau lam.transpose ⊥ :=
    ((skewStandardEquivOfBot lam).trans (Equiv.ofBijective _ (sytTranspose_bijective lam))).trans
      (skewStandardEquivOfBot lam.transpose).symm
  refine (Fintype.sum_equiv e _ _ fun T => ?_).symm
  simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply,
    sytDescentSet_sytTranspose, hn]

end Schur

/-- Theorem 7.23.2, (7.115) (p. 383): `∑_{λ ⊢ n} s_λ(x) s_{λ'}(y) =
∑_{w ∈ 𝔖_n} L_{co(w⁻¹)}(x) L_{co'(w)}(y)`, where `co'(w) = co([n - 1] - D(w))`. -/
@[enumerative_combinatorics "thm_7_23_2b"]
theorem sum_schurFun_mul_schurFun_conjugate_eq_sum_fundamentalQSym (R : Type*) [CommRing R]
    (n : ℕ) :
    ∑ μ : n.Partition, xVars R (schurFun R (youngDiagramOf μ)) *
        yVars R (schurFun R (youngDiagramOf (partitionConjugate μ))) =
      ∑ w : Equiv.Perm (Fin n), xVars R (fundamentalQSym R (descentComp w⁻¹)) *
        yVars R (fundamentalQSym R (compOfSet n (Icc 1 (n - 1) \ descentSet ⇑w))) := by
  have hcard : ∀ μ : n.Partition, (youngDiagramOf μ).cells.card = n := fun μ =>
    (bijOn_youngDiagramOf n).mapsTo (Set.mem_univ μ)
  have h := sum_sytPairs_eq_sum_perm n fun S T =>
    xVars R (fundamentalQSym R (compOfSet n S)) *
      yVars R (fundamentalQSym R (compOfSet n (Icc 1 (n - 1) \ T)))
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [youngDiagramOf_partitionConjugate,
    schurFun_eq_sum_fundamentalQSym_sytDescentSet R _ (hcard μ),
    schurFun_transpose_eq_sum_fundamentalQSym R _ (hcard μ), map_sum, map_sum,
    Finset.sum_mul_sum]

end EnumerativeCombinatorics
