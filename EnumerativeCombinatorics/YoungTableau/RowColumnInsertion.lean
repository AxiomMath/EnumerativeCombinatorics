/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.GreeneTheorem
public import EnumerativeCombinatorics.YoungTableau.DistinctTableau

/-!
# Row and column insertion commute; RSK of the reversed word

Section 7.23 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), "Applications to
Permutation Enumeration", pp. 387-389: row insertion and column insertion into a tableau with
distinct entries commute (Lemma 7.23.14), so iterated row insertion of a word with distinct
letters equals iterated column insertion (Lemma 7.23.15), and reversing a permutation transposes
its insertion tableau (Theorem 7.23.16): `P(w^r) = P(w)ᵗ` and `sh(w) = sh(w^r)'`.

## Conventions

* Tableaux are row lists (top row first); `rowInsert T k` is `T ← k`, `colInsert k T` is
  `k → T`, and the transpose of a row list is `List.transpose`.
* A permutation `w : Equiv.Perm (Fin n)` is the word `w 0, …, w (n - 1)` with values
  `0, …, n - 1` (the book's `w_1 ⋯ w_n` with values `1, …, n`); its reversal `w^r = w_n ⋯ w_1`
  is `w * Fin.revPerm`.
* The book's standing assumption of p. 388 ("our tableaux have distinct entries, and this
  condition is maintained after inserting further elements") is made explicit: `T` satisfies
  `IsDistinctTableau T` and the inserted letters are not entries of `T`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### Insertion preserves tableaux with distinct entries (p. 388) -/

/-- The entries of `T ← k` are those of `T` together with `k` (p. 388). -/
@[enumerative_combinatorics "lem_7_23_p388_rowInsert_flatten"]
theorem perm_flatten_rowInsert (T : List (List ℕ)) (k : ℕ) :
    (rowInsert T k).flatten.Perm (k :: T.flatten) :=
  flatten_rowInsertBy_perm rskLt T k

/-- Row insertion of a new letter into a tableau with distinct entries gives a tableau with
distinct entries (the standing assumption of p. 388). -/
@[enumerative_combinatorics "lem_7_23_p388_rowInsert_isDistinctTableau"]
theorem isDistinctTableau_rowInsert {T : List (List ℕ)} (hT : IsDistinctTableau T) {k : ℕ}
    (hk : k ∉ T.flatten) : IsDistinctTableau (rowInsert T k) :=
  (isDistinctTableau_foldl_rowInsert [k] hT (List.nodup_cons.mpr ⟨hk, hT.1⟩)).1

/-- The transpose of a tableau with distinct entries is a tableau with distinct entries
(p. 388). -/
@[enumerative_combinatorics "lem_7_23_p388_transpose_isDistinctTableau"]
theorem isDistinctTableau_transpose {T : List (List ℕ)} (hT : IsDistinctTableau T) :
    IsDistinctTableau T.transpose := by
  obtain ⟨hnd, hrows, hlen, hcol⟩ := hT
  have hcell := getElem?_filterMap_getElem? hlen
  refine ⟨(flatten_transpose_perm T).nodup_iff.mpr hnd, ?_, pairwise_length_transpose T, ?_⟩
  · intro r hr
    refine ⟨ne_nil_of_mem_transpose hr, ?_⟩
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hr
    rw [getElem?_transpose] at hc
    split_ifs at hc with h
    simp only [Option.some.injEq] at hc
    subst hc
    rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
    intro i hi
    have h1 := hcell i c
    have h2 := hcell (i + 1) c
    rw [List.getElem?_eq_getElem (by omega)] at h1 h2
    have hc' : c < (T.getD (i + 1) []).length := (List.getElem?_eq_some_iff.mp h2.symm).1
    have := hcol i c hc'
    rwa [getD_eq_of_getElem?_eq_some h1.symm, getD_eq_of_getElem?_eq_some h2.symm] at this
  · intro c r hr
    simp only [getD_transpose] at hr ⊢
    have h2 := hcell r (c + 1)
    rw [List.getElem?_eq_getElem hr] at h2
    have hc1 : c + 1 < (T.getD r []).length := (List.getElem?_eq_some_iff.mp h2.symm).1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hcell, hcell,
      List.getElem?_eq_getElem hc1, List.getElem?_eq_getElem (by omega : c < (T.getD r []).length),
      Option.getD_some, Option.getD_some]
    have hp := (hrows _ (getD_mem_of_lt_length hc1)).2
    exact List.pairwise_iff_getElem.mp hp c (c + 1) (by omega) hc1 (by omega)

/-- Transposing a tableau with distinct entries twice gives it back (p. 388). -/
@[enumerative_combinatorics "lem_7_23_p388_transpose_transpose"]
theorem transpose_transpose_of_isDistinctTableau {T : List (List ℕ)}
    (hT : IsDistinctTableau T) : T.transpose.transpose = T :=
  transpose_transpose_of_pairwise (fun r hr => (hT.2.1 r hr).1) hT.2.2.1

/-- The transpose of a tableau with distinct entries has the same entries (p. 388). -/
@[enumerative_combinatorics "lem_7_23_p388_transpose_flatten"]
theorem perm_flatten_transpose {T : List (List ℕ)} (hT : IsDistinctTableau T) :
    T.transpose.flatten.Perm T.flatten :=
  perm_flatten_transpose_proof hT

/-- Column insertion of a new letter into a tableau with distinct entries gives a tableau with
distinct entries (p. 388). -/
@[enumerative_combinatorics "lem_7_23_p388_colInsert_isDistinctTableau"]
theorem isDistinctTableau_colInsert {T : List (List ℕ)} (hT : IsDistinctTableau T) {k : ℕ}
    (hk : k ∉ T.flatten) : IsDistinctTableau (colInsert k T) :=
  isDistinctTableau_transpose (isDistinctTableau_rowInsert
    (isDistinctTableau_transpose hT) (fun h => hk ((flatten_transpose_perm T).subset h)))

/-- The entries of `k → T` are those of `T` together with `k` (p. 388). -/
@[enumerative_combinatorics "lem_7_23_p388_colInsert_flatten"]
theorem perm_flatten_colInsert {T : List (List ℕ)} (hT : IsDistinctTableau T) {k : ℕ}
    (hk : k ∉ T.flatten) :
    (colInsert k T).flatten.Perm (k :: T.flatten) :=
  perm_flatten_colInsert_proof hT hk

/-! ### The columns of a tableau -/

/-- If the lengths of the members of `U` weakly decrease, every member of `U` is at most as long as
the first one. -/
theorem length_le_headD_of_pairwise {α : Type*} {U : List (List α)}
    (hU : (U.map List.length).Pairwise (· ≥ ·)) {t : List α} (ht : t ∈ U) :
    t.length ≤ (U.headD []).length := by
  cases U with
  | nil => simp at ht
  | cons r U =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hU
    rcases List.mem_cons.1 ht with rfl | ht
    · simp
    · simpa using hU.1 t ht

/-- The transpose of a list of rows of weakly decreasing lengths is the list of its columns, one
for each entry of its first row. -/
theorem transpose_eq_map_range (U : List (List ℕ))
    (hU : (U.map List.length).Pairwise (· ≥ ·)) :
    U.transpose = (List.range (U.headD []).length).map (fun k => U.filterMap (·[k]?)) := by
  apply List.ext_getElem?
  intro k
  rw [getElem?_transpose]
  by_cases hk : k < (U.headD []).length
  · have hne : U.filterMap (·[k]?) ≠ [] := by
      cases U with
      | nil => simp at hk
      | cons r U =>
        simp only [List.headD_cons] at hk
        simp [List.getElem?_eq_getElem hk]
    rw [if_neg hne, List.getElem?_map, List.getElem?_range hk]
    rfl
  · have hnil : U.filterMap (·[k]?) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro t ht
      have := length_le_headD_of_pairwise hU ht
      simp only [List.getElem?_eq_none_iff]
      omega
    simp only [hnil, if_true, List.getElem?_map]
    rw [List.getElem?_eq_none (by simpa using hk)]
    rfl

/-! ### Inserting a column read from bottom to top -/

/-- Bumping `c` into a row all of whose entries are smaller than `c` appends `c` and bumps nothing.
-/
theorem rowBump_of_forall_lt {v : List ℕ} {c : ℕ} (hv : ∀ x ∈ v, x < c) :
    rowBump v c = (v ++ [c], none) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have ha : ¬ c < a := (hv a (by simp)).asymm
    have ih' := ih fun x hx => hv x (by simp [hx])
    simp only [rowBump, rowBumpBy, rskLt, ha, decide_false, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
    rw [ih']
    rfl

/-- If every entry of `v` is smaller than `c` and `c < d`, bumping `c` into `v ++ [d]` replaces `d`
by `c` and bumps `d`. -/
theorem rowBump_append_of_lt {v : List ℕ} {c d : ℕ} (hv : ∀ x ∈ v, x < c) (hcd : c < d) :
    rowBump (v ++ [d]) c = (v ++ [c], some d) := by
  induction v with
  | nil => simp [rowBump, rowBumpBy, rskLt, hcd]
  | cons a v ih =>
    have ha : ¬ c < a := (hv a (by simp)).asymm
    have ih' := ih fun x hx => hv x (by simp [hx])
    simp only [rowBump, rowBumpBy, rskLt, ha, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.cons_append] at ih' ⊢
    rw [ih']

/-- Append the successive entries of `col` to the successive rows of `V` (as new rows once `V`
runs out). -/
def glueCol : List (List ℕ) → List ℕ → List (List ℕ)
  | V, [] => V
  | [], c :: col => [c] :: glueCol [] col
  | v :: V, c :: col => (v ++ [c]) :: glueCol V col

/-- The condition for inserting `col` bottom to top into `V`: every entry of row `s` of `V` is
smaller than every entry of `col` from position `s` on. -/
def GlueOK (V : List (List ℕ)) (col : List ℕ) : Prop :=
  ∀ s, ∀ x ∈ V.getD s [], ∀ y ∈ col.drop s, x < y

/-- `GlueOK V (c :: col)` implies `GlueOK V col`. -/
theorem GlueOK.tail_col {V : List (List ℕ)} {c : ℕ} {col : List ℕ} (h : GlueOK V (c :: col)) :
    GlueOK V col := by
  intro s x hx y hy
  apply h s x hx y
  cases s with
  | zero => simp_all
  | succ s =>
    simp only [List.drop_succ_cons]
    have hy' : y ∈ (col.drop s).drop 1 := by
      rw [List.drop_drop]
      simpa [Nat.add_comm] using hy
    exact List.mem_of_mem_drop hy'

/-- If `GlueOK (v :: V) (c :: col)`, then every entry of `v` is smaller than `c` and
`GlueOK V col`. -/
theorem GlueOK.cons_cons {v : List ℕ} {V : List (List ℕ)} {c : ℕ} {col : List ℕ}
    (h : GlueOK (v :: V) (c :: col)) : (∀ x ∈ v, x < c) ∧ GlueOK V col := by
  refine ⟨fun x hx => h 0 x (by simpa using hx) c (by simp), fun s x hx y hy => ?_⟩
  exact h (s + 1) x (by simpa using hx) y (by simpa using hy)

/-- Every column satisfies `GlueOK` with respect to the empty list of rows. -/
theorem GlueOK.nil_left (col : List ℕ) : GlueOK [] col := by
  intro s x hx
  simp at hx

/-- If `c :: col` is strictly increasing and `GlueOK V (c :: col)`, then row insertion of `c` into
`glueCol V col` gives `glueCol V (c :: col)`. -/
theorem rowInsert_glueCol (col : List ℕ) :
    ∀ (V : List (List ℕ)) (c : ℕ), (c :: col).Pairwise (· < ·) → GlueOK V (c :: col) →
      rowInsert (glueCol V col) c = glueCol V (c :: col) := by
  induction col with
  | nil =>
    intro V c _ hV
    cases V with
    | nil => rfl
    | cons v V =>
      have hv := (GlueOK.cons_cons hV).1
      simp only [glueCol, rowInsert, rowInsertBy]
      rw [show rowBumpBy rskLt v c = rowBump v c from rfl, rowBump_of_forall_lt hv]
  | cons d col ih =>
    intro V c hc hV
    have hcd : c < d := List.rel_of_pairwise_cons hc (by simp)
    have hd : (d :: col).Pairwise (· < ·) := hc.of_cons
    cases V with
    | nil =>
      simp only [glueCol, rowInsert, rowInsertBy]
      rw [show rowBumpBy rskLt [d] c = rowBump ([] ++ [d]) c from rfl,
        rowBump_append_of_lt (by simp) hcd]
      simp only [List.nil_append]
      rw [show rowInsertBy rskLt (glueCol [] col) d = rowInsert (glueCol [] col) d from rfl,
        ih [] d hd (GlueOK.nil_left _)]
      rfl
    | cons v V =>
      obtain ⟨hv, hV'⟩ := GlueOK.cons_cons hV
      simp only [glueCol, rowInsert, rowInsertBy]
      rw [show rowBumpBy rskLt (v ++ [d]) c = rowBump (v ++ [d]) c from rfl,
        rowBump_append_of_lt hv hcd]
      simp only
      rw [show rowInsertBy rskLt (glueCol V col) d = rowInsert (glueCol V col) d from rfl,
        ih V d hd hV']

/-- If `col` is strictly increasing and `GlueOK V col`, then row inserting the entries of `col`
into `V` from last to first gives `glueCol V col`. -/
theorem foldl_rowInsert_reverse (col : List ℕ) :
    ∀ V : List (List ℕ), col.Pairwise (· < ·) → GlueOK V col →
      col.reverse.foldl rowInsert V = glueCol V col := by
  induction col with
  | nil => exact fun _ _ _ => rfl
  | cons c col ih =>
    intro V hc hV
    rw [List.reverse_cons, List.foldl_append, ih V hc.of_cons hV.tail_col]
    exact rowInsert_glueCol col V c hc hV

/-! ### Facts about tableaux with distinct entries -/

/-- Removing the first row of a tableau with distinct entries gives a tableau with distinct
entries. -/
theorem IsDistinctTableau.tail {r : List ℕ} {U : List (List ℕ)}
    (hT : IsDistinctTableau (r :: U)) : IsDistinctTableau U := by
  obtain ⟨h1, h2, h3, h4⟩ := hT
  refine ⟨?_, fun t ht => h2 t (by simp [ht]), (List.pairwise_cons.1 h3).2, ?_⟩
  · simp only [List.flatten_cons] at h1
    exact (List.nodup_append.1 h1).2.1
  · intro i j hj
    simpa using h4 (i + 1) j (by simpa using hj)

/-- In a tableau with distinct entries, row `s'` is at most as long as row `s` when `s ≤ s'`. -/
theorem IsDistinctTableau.length_getD_le {T : List (List ℕ)} (hT : IsDistinctTableau T)
    {s s' : ℕ} (h : s ≤ s') : (T.getD s' []).length ≤ (T.getD s []).length := by
  rcases Nat.lt_or_ge s' T.length with hs' | hs'
  · rcases h.lt_or_eq with h | rfl
    · have := List.pairwise_iff_getElem.1 hT.2.2.1 s s' (by simp; omega) (by simpa using hs') h
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs',
        List.getElem?_eq_getElem (show s < T.length by omega)] using this
    · exact le_rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hs']

/-- In a tableau with distinct entries, columns strictly increase: for `s < s'`, the `j`-th entry
of row `s` is smaller than the `j`-th entry of row `s'`. -/
theorem IsDistinctTableau.getD_lt_getD {T : List (List ℕ)} (hT : IsDistinctTableau T)
    {s s' j : ℕ} (h : s < s') (hj : j < (T.getD s' []).length) :
    (T.getD s []).getD j 0 < (T.getD s' []).getD j 0 := by
  induction s', h using Nat.le_induction with
  | base => exact hT.2.2.2 s j hj
  | succ n hn ih =>
    have hj' : j < (T.getD n []).length :=
      lt_of_lt_of_le hj (hT.length_getD_le (Nat.le_succ n))
    exact lt_trans (ih hj') (hT.2.2.2 n j hj)

/-- In a tableau `r :: U` with distinct entries, the `j`-th entry of `r` is smaller than the `j`-th
entry of every row of `U` longer than `j`. -/
theorem IsDistinctTableau.lt_of_mem_tail {r : List ℕ} {U : List (List ℕ)}
    (hT : IsDistinctTableau (r :: U)) {t : List ℕ} (ht : t ∈ U) {j : ℕ} (hj : j < t.length) :
    r.getD j 0 < t.getD j 0 := by
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 ht
  have := hT.getD_lt_getD (s := 0) (s' := s + 1) (j := j) (Nat.succ_pos s)
    (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs] using hj)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs] using this

/-- In a tableau `r :: U` with distinct entries, every row of `U` is at most as long as `r`. -/
theorem IsDistinctTableau.length_le_of_mem_tail {r : List ℕ} {U : List (List ℕ)}
    (hT : IsDistinctTableau (r :: U)) {t : List ℕ} (ht : t ∈ U) : t.length ≤ r.length := by
  have h3 := hT.2.2.1
  simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h3
  exact h3.1 t ht

/-- Below a row of length at most `k`, the `k`-th column is empty. -/
theorem filterMap_getElem?_eq_nil {r : List ℕ} {U : List (List ℕ)}
    (hT : IsDistinctTableau (r :: U)) {k : ℕ} (hk : r.length ≤ k) :
    U.filterMap (·[k]?) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro t ht
  have := hT.length_le_of_mem_tail ht
  simp only [List.getElem?_eq_none_iff]
  omega

/-- The `k`-th column of a tableau with distinct entries is strictly increasing. -/
theorem pairwise_filterMap_getElem? (U : List (List ℕ)) (hU : IsDistinctTableau U) (k : ℕ) :
    (U.filterMap (·[k]?)).Pairwise (· < ·) := by
  induction U with
  | nil => simp
  | cons r U ih =>
    have ih' := ih hU.tail
    by_cases hk : k < r.length
    · rw [List.filterMap_cons, List.getElem?_eq_getElem hk]
      refine List.pairwise_cons.2 ⟨?_, ih'⟩
      intro y hy
      obtain ⟨t, ht, hty⟩ := List.mem_filterMap.1 hy
      obtain ⟨hkt, rfl⟩ := List.getElem?_eq_some_iff.1 hty
      have := hU.lt_of_mem_tail ht hkt
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem hkt] using this
    · rw [List.filterMap_cons, List.getElem?_eq_none (by omega)]
      exact ih'

/-- For a tableau with distinct entries, its `k`-th column satisfies `GlueOK` with respect to its
rows truncated to their first `k` entries. -/
theorem glueOK_map_take (U : List (List ℕ)) (hU : IsDistinctTableau U) (k : ℕ) :
    GlueOK (U.map (List.take k)) (U.filterMap (·[k]?)) := by
  induction U with
  | nil => intro s x hx; simp at hx
  | cons r U ih =>
    have ih' := ih hU.tail
    by_cases hk : k < r.length
    · rw [List.filterMap_cons, List.getElem?_eq_getElem hk]
      intro s x hx y hy
      cases s with
      | zero =>
        simp only [List.map_cons, List.getD_cons_zero, List.drop_zero] at hx hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
        simp only [List.length_take] at hj
        have hjk : j < k := by omega
        have hrow : r[j] < r[k] :=
          List.pairwise_iff_getElem.1 (hU.2.1 r (by simp)).2 j k (by omega) hk hjk
        rw [List.getElem_take]
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hrow
        · obtain ⟨t, ht, hty⟩ := List.mem_filterMap.1 hy
          obtain ⟨hkt, rfl⟩ := List.getElem?_eq_some_iff.1 hty
          have := hU.lt_of_mem_tail ht hkt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
            List.getElem?_eq_getElem hkt, Option.getD_some] at this
          omega
      | succ s =>
        exact ih' s x (by simpa using hx) y (by simpa using hy)
    · rw [List.filterMap_cons, List.getElem?_eq_none (by omega),
        filterMap_getElem?_eq_nil hU (by omega)]
      intro s x _ y hy
      simp at hy

/-- For a tableau with distinct entries, gluing its `k`-th column onto its rows truncated to their
first `k` entries gives its rows truncated to their first `k + 1` entries. -/
theorem glueCol_map_take (U : List (List ℕ)) (hU : IsDistinctTableau U) (k : ℕ) :
    glueCol (U.map (List.take k)) (U.filterMap (·[k]?)) = U.map (List.take (k + 1)) := by
  induction U with
  | nil => rfl
  | cons r U ih =>
    by_cases hk : k < r.length
    · rw [List.filterMap_cons, List.getElem?_eq_getElem hk, List.map_cons, glueCol,
        ih hU.tail, List.map_cons, List.take_add_one, List.getElem?_eq_getElem hk]
      rfl
    · rw [List.filterMap_cons, List.getElem?_eq_none (by omega),
        filterMap_getElem?_eq_nil hU (by omega), glueCol]
      apply List.map_congr_left
      intro t ht
      have : t.length ≤ k := by
        rcases List.mem_cons.1 ht with rfl | ht
        · omega
        · have := hU.length_le_of_mem_tail ht
          omega
      rw [List.take_of_length_le this, List.take_of_length_le (by omega)]

/-- If no member of `U` is empty, gluing the first column of `U` onto the empty list of rows gives
the members of `U` truncated to their first entries. -/
theorem glueCol_nil_filterMap_zero (U : List (List ℕ)) (hU : ∀ r ∈ U, r ≠ []) :
    glueCol [] (U.filterMap (·[0]?)) = U.map (List.take 1) := by
  induction U with
  | nil => rfl
  | cons r U ih =>
    obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil (hU r (by simp))
    simp only [List.filterMap_cons, List.getElem?_cons_zero, glueCol, List.map_cons,
      List.take_succ_cons, List.take_zero]
    rw [ih fun t ht => hU t (by simp [ht])]

/-- The reading word of `T` is a permutation of the entries of `T`. -/
theorem perm_readingWord (T : List (List ℕ)) : (readingWord T).Perm T.flatten := by
  induction T with
  | nil => simp [readingWord]
  | cons r T ih =>
    simp only [readingWord, List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil] at ih ⊢
    exact (ih.append_right r).trans List.perm_append_comm

/-- Inserting the columns of a tableau, left to right, each from bottom to top, rebuilds it. -/
theorem insertWord_reverse_readingWord_transpose (U : List (List ℕ)) (hU : IsDistinctTableau U) :
    insertWord (readingWord U.transpose).reverse = U := by
  have hshape : (U.map List.length).Pairwise (· ≥ ·) := hU.2.2.1
  have hcw : (readingWord U.transpose).reverse = (U.transpose.map List.reverse).flatten := by
    simp [readingWord, List.reverse_flatten, List.map_reverse]
  set F : List (List ℕ) → ℕ → List (List ℕ) :=
    fun V k => (U.filterMap (·[k]?)).reverse.foldl rowInsert V with hF
  have hstep : ∀ m, (List.range (m + 1)).foldl F [] = U.map (List.take (m + 1)) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, List.range_one, List.foldl_cons, List.foldl_nil, hF]
      rw [foldl_rowInsert_reverse _ [] (pairwise_filterMap_getElem? U hU 0)
        (GlueOK.nil_left _), glueCol_nil_filterMap_zero U fun r hr => (hU.2.1 r hr).1]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, hF]
      simp only
      rw [foldl_rowInsert_reverse _ _ (pairwise_filterMap_getElem? U hU (m + 1))
        (glueOK_map_take U hU (m + 1)), glueCol_map_take U hU (m + 1)]
  rw [hcw, insertWord, List.foldl_flatten, transpose_eq_map_range U hshape, List.map_map,
    List.foldl_map]
  rcases hn : (U.headD []).length with _ | m
  · cases U with
    | nil => rfl
    | cons r U =>
      exact absurd (List.eq_nil_of_length_eq_zero (by simpa using hn)) (hU.2.1 r (by simp)).1
  · have := hstep m
    simp only [Function.comp_def] at this ⊢
    rw [this]
    conv_rhs => rw [← List.map_id U]
    apply List.map_congr_left
    intro t ht
    have := length_le_headD_of_pairwise hshape ht
    exact List.take_of_length_le (by omega)

/-! ### Knuth equivalence under reversal and restriction -/

/-- Reversing both words of an elementary Knuth move gives an elementary Knuth move. -/
theorem KnuthMove.reverse {u v : List ℕ} (h : KnuthMove u v) :
    KnuthMove u.reverse v.reverse := by
  obtain ⟨x, y, a, b, c, hab, hbc, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
  · exact ⟨y.reverse, x.reverse, a, b, c, hab, hbc, Or.inr ⟨by simp, by simp⟩⟩
  · exact ⟨y.reverse, x.reverse, a, b, c, hab, hbc, Or.inl ⟨by simp, by simp⟩⟩

/-- The reversals of Knuth equivalent words are Knuth equivalent. -/
theorem KnuthEquiv.reverse {u v : List ℕ} (h : KnuthEquiv u v) :
    KnuthEquiv u.reverse v.reverse := by
  induction h with
  | rel u v h => exact Relation.EqvGen.rel _ _ h.reverse
  | refl u => exact Relation.EqvGen.refl _
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Deleting the letters `≥ n` from both words of an elementary Knuth move gives Knuth equivalent
words. -/
theorem KnuthMove.filter_lt {u v : List ℕ} (h : KnuthMove u v) (n : ℕ) :
    KnuthEquiv (u.filter (· < n)) (v.filter (· < n)) := by
  obtain ⟨x, y, a, b, c, hab, hbc, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
  · by_cases hc : c < n
    · refine Relation.EqvGen.rel _ _ ⟨x.filter (· < n), y.filter (· < n), a, b, c, hab, hbc,
        Or.inl ⟨?_, ?_⟩⟩ <;>
      simp [List.filter_append, hc, show a < n by omega,
        show b < n by omega]
    · have : (x ++ [b, c, a] ++ y).filter (· < n) = (x ++ [b, a, c] ++ y).filter (· < n) := by
        simp [List.filter_append, List.filter_cons, hc]
      rw [this]
      exact Relation.EqvGen.refl _
  · by_cases hc : c < n
    · refine Relation.EqvGen.rel _ _ ⟨x.filter (· < n), y.filter (· < n), a, b, c, hab, hbc,
        Or.inr ⟨?_, ?_⟩⟩ <;>
      simp [List.filter_append, hc, show a < n by omega,
        show b < n by omega]
    · have : (x ++ [a, c, b] ++ y).filter (· < n) = (x ++ [c, a, b] ++ y).filter (· < n) := by
        simp [List.filter_append, List.filter_cons, hc]
      rw [this]
      exact Relation.EqvGen.refl _

/-- Deleting the letters `≥ n` from Knuth equivalent words gives Knuth equivalent words. -/
theorem KnuthEquiv.filter_lt {u v : List ℕ} (h : KnuthEquiv u v) (n : ℕ) :
    KnuthEquiv (u.filter (· < n)) (v.filter (· < n)) := by
  induction h with
  | rel u v h => exact h.filter_lt n
  | refl u => exact Relation.EqvGen.refl _
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ### A tableau is determined by the Knuth class of its reading word -/

/-- In a strictly increasing list, the entries `< n` form its longest prefix of entries `< n`. -/
theorem filter_lt_eq_takeWhile {l : List ℕ} (hl : l.Pairwise (· < ·)) (n : ℕ) :
    l.filter (· < n) = l.takeWhile (· < n) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a < n
    · simp [ha, ih hl.of_cons]
    · have : l.filter (· < n) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := List.rel_of_pairwise_cons hl hx
        simp only [decide_eq_true_eq]
        omega
      simp [ha, this]

/-- An index `j` of `l.takeWhile p` is an index of `l` at whose entry `p` holds, and the two lists
have the same `j`-th entry. -/
theorem getD_takeWhile_of_lt {l : List ℕ} {p : ℕ → Bool} {j : ℕ}
    (hj : j < (l.takeWhile p).length) :
    j < l.length ∧ p (l.getD j 0) = true ∧ (l.takeWhile p).getD j 0 = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at hj ⊢
      cases j with
      | zero => simp [ha]
      | succ j =>
        obtain ⟨h1, h2, h3⟩ := ih (by simpa using hj)
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    · rw [List.takeWhile_cons_of_neg ha] at hj
      simp at hj

/-- If `l` has at least `c` entries and `p` holds at each of the first `c`, then `l.takeWhile p`
has length at least `c`. -/
theorem le_length_takeWhile {l : List ℕ} {p : ℕ → Bool} {c : ℕ}
    (h : ∀ j < c, j < l.length ∧ p (l.getD j 0) = true) : c ≤ (l.takeWhile p).length := by
  induction l generalizing c with
  | nil =>
    rcases c with _ | c
    · exact le_rfl
    · exact absurd (h 0 (Nat.succ_pos c)).1 (by simp)
  | cons a l ih =>
    rcases c with _ | c
    · exact Nat.zero_le _
    · have ha : p a = true := by simpa using (h 0 (Nat.succ_pos c)).2
      rw [List.takeWhile_cons_of_pos ha, List.length_cons]
      have := ih (c := c) fun j hj => by
        have := h (j + 1) (by omega)
        exact ⟨by simpa using this.1, by simpa using this.2⟩
      omega

/-- Every row of a tableau with distinct entries is strictly increasing. -/
theorem IsDistinctTableau.pairwise_getD {T : List (List ℕ)} (hT : IsDistinctTableau T) (s : ℕ) :
    (T.getD s []).Pairwise (· < ·) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : T[s]? with
  | none => simp
  | some t => exact (hT.2.1 t (List.mem_of_getElem? h)).2

/-- In a tableau with distinct entries, for `s ≤ s'` row `s'` has at most as many entries `< n` as
row `s`. -/
theorem IsDistinctTableau.length_filter_le {T : List (List ℕ)} (hT : IsDistinctTableau T)
    (n : ℕ) {s s' : ℕ} (h : s ≤ s') :
    ((T.getD s' []).filter (· < n)).length ≤ ((T.getD s []).filter (· < n)).length := by
  rcases h.lt_or_eq with h | rfl
  · rw [filter_lt_eq_takeWhile (hT.pairwise_getD s'), filter_lt_eq_takeWhile (hT.pairwise_getD s)]
    apply le_length_takeWhile
    intro j hj
    obtain ⟨h1, h2, -⟩ := getD_takeWhile_of_lt hj
    have hlt := hT.getD_lt_getD h h1
    have hlen := hT.length_getD_le h.le
    simp only [decide_eq_true_eq] at h2 ⊢
    exact ⟨by omega, by omega⟩
  · exact le_rfl

/-- In a tableau with distinct entries, the numbers of entries `< n` of the rows weakly decrease.
-/
theorem pairwise_map_length_filter {T : List (List ℕ)} (hT : IsDistinctTableau T) (n : ℕ) :
    ((T.map fun t => t.filter (· < n)).map List.length).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro s s' hs hs' h
  have := hT.length_filter_le n h.le
  simp only [List.length_map] at hs hs'
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
    List.getElem?_eq_getElem hs'] using this

/-- Cutting a list of lists of weakly decreasing lengths at its first empty member does not change
its `s`-th member, read with default `[]`. -/
theorem getD_takeWhile_ne_nil (L : List (List ℕ)) (hL : (L.map List.length).Pairwise (· ≥ ·))
    (s : ℕ) : (L.takeWhile fun r => !r.isEmpty).getD s [] = L.getD s [] := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    have hL' := (List.pairwise_cons.1 hL).2
    by_cases ha : a = []
    · subst ha
      have hall : ∀ t ∈ L, t = [] := fun t ht => by
        have := List.rel_of_pairwise_cons hL (List.mem_map_of_mem (f := List.length) ht)
        simpa using this
      cases s with
      | zero => simp
      | succ s =>
        simp only [List.takeWhile_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD]
        cases h : L[s]? with
        | none => simp [h]
        | some t => simp [h, hall t (List.mem_of_getElem? h)]
    · have : (!a.isEmpty) = true := by simpa using ha
      simp only [List.takeWhile_cons, this, ↓reduceIte]
      cases s with
      | zero => rfl
      | succ s => simpa using ih hL' s

/-- Cutting a list of rows of weakly decreasing lengths at its first empty row does not change its
reading word. -/
theorem readingWord_takeWhile_ne_nil (L : List (List ℕ))
    (hL : (L.map List.length).Pairwise (· ≥ ·)) :
    readingWord (L.takeWhile fun r => !r.isEmpty) = readingWord L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hL' := (List.pairwise_cons.1 hL).2
    by_cases ha : a = []
    · subst ha
      have hall : ∀ t ∈ L, t = [] := fun t ht => by
        have := List.rel_of_pairwise_cons hL (List.mem_map_of_mem (f := List.length) ht)
        simpa using this
      simp only [List.takeWhile_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, readingWord, List.reverse_nil, List.flatten_nil, List.reverse_cons,
        List.flatten_append, List.flatten_cons, List.append_nil]
      symm
      rw [List.flatten_eq_nil_iff]
      intro t ht
      exact hall t (List.mem_reverse.1 ht)
    · have : (!a.isEmpty) = true := by simpa using ha
      simp only [List.takeWhile_cons, this, ↓reduceIte]
      simp only [readingWord, List.reverse_cons, List.flatten_append] at ih ⊢
      rw [ih hL']

/-- For a tableau `T` with distinct entries, row `s` of `restrictRows n T` consists of the entries
`< n` of row `s` of `T`. -/
theorem getD_restrictRows {T : List (List ℕ)} (hT : IsDistinctTableau T) (n s : ℕ) :
    (restrictRows n T).getD s [] = (T.getD s []).filter (· < n) := by
  rw [restrictRows, getD_takeWhile_ne_nil _ (pairwise_map_length_filter hT n),
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[s]? <;> rfl

/-- For a tableau `T` with distinct entries, the reading word of `restrictRows n T` is the reading
word of `T` with the letters `≥ n` deleted. -/
theorem readingWord_restrictRows {T : List (List ℕ)} (hT : IsDistinctTableau T) (n : ℕ) :
    readingWord (restrictRows n T) = (readingWord T).filter (· < n) := by
  rw [restrictRows, readingWord_takeWhile_ne_nil _ (pairwise_map_length_filter hT n)]
  simp [readingWord, List.filter_flatten, List.map_reverse]

/-- The entries `< n` of a tableau with distinct entries form a tableau with distinct entries. -/
theorem isDistinctTableau_restrictRows {T : List (List ℕ)} (hT : IsDistinctTableau T)
    (n : ℕ) : IsDistinctTableau (restrictRows n T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (perm_readingWord _).nodup_iff.1 ?_
    rw [readingWord_restrictRows hT]
    exact ((perm_readingWord T).nodup_iff.2 hT.1).filter _
  · intro r hr
    refine ⟨by simpa using List.mem_takeWhile_imp hr, ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((List.takeWhile_sublist _).subset hr)
    exact (hT.2.1 t ht).2.filter _
  · exact (pairwise_map_length_filter hT n).sublist ((List.takeWhile_sublist _).map _)
  · intro i j hj
    simp only [getD_restrictRows hT] at hj ⊢
    have hle := hT.length_filter_le n (Nat.le_succ i)
    rw [filter_lt_eq_takeWhile (hT.pairwise_getD _)] at hj hle ⊢
    rw [filter_lt_eq_takeWhile (hT.pairwise_getD _)] at hle ⊢
    obtain ⟨h1, -, h3⟩ := getD_takeWhile_of_lt hj
    obtain ⟨-, -, h3'⟩ := getD_takeWhile_of_lt (lt_of_lt_of_le hj hle)
    rw [h3, h3']
    exact hT.2.2.2 i j h1

/-- The number of entries `≤ x` of `l` is the number of entries `< x` plus the multiplicity of `x`.
-/
theorem length_filter_le_eq (l : List ℕ) (x : ℕ) :
    (l.filter (· ≤ x)).length = (l.filter (· < x)).length + l.count x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.count_cons, beq_iff_eq]
    by_cases h1 : a < x
    · have h2 : a ≤ x := by omega
      have h3 : a ≠ x := by omega
      simp only [h1, h2, h3, decide_true, ↓reduceIte, List.length_cons, ih]
      omega
    · by_cases h3 : a = x
      · subst h3
        simp only [h1, le_refl, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, ih]
        omega
      · have h2 : ¬ a ≤ x := by omega
        simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
        omega

/-- Two strictly increasing lists with the same number of entries `< n` for every `n` are equal. -/
theorem eq_of_forall_length_filter_lt {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· < ·))
    (h₂ : l₂.Pairwise (· < ·))
    (h : ∀ n, (l₁.filter (· < n)).length = (l₂.filter (· < n)).length) : l₁ = l₂ := by
  have hperm : l₁.Perm l₂ := by
    rw [List.perm_iff_count]
    intro x
    have := length_filter_le_eq l₁ x
    have := length_filter_le_eq l₂ x
    have := h x
    have h' := h (x + 1)
    simp only [Nat.lt_add_one_iff] at h'
    omega
  exact hperm.eq_of_pairwise (fun a b _ _ hab hba => by omega) h₁ h₂

/-- Two tableaux with distinct entries whose reading words are Knuth equivalent are equal. -/
theorem eq_of_knuthEquiv_readingWord {T₁ T₂ : List (List ℕ)} (h₁ : IsDistinctTableau T₁)
    (h₂ : IsDistinctTableau T₂) (h : KnuthEquiv (readingWord T₁) (readingWord T₂)) :
    T₁ = T₂ := by
  have hsum : ∀ n k, ∑ r ∈ Finset.range k, ((T₁.getD r []).filter (· < n)).length =
      ∑ r ∈ Finset.range k, ((T₂.getD r []).filter (· < n)).length := by
    intro n k
    have e₁ := maxIncUnionLength_readingWord (isDistinctTableau_restrictRows h₁ n) k
    have e₂ := maxIncUnionLength_readingWord (isDistinctTableau_restrictRows h₂ n) k
    simp only [getD_restrictRows h₁, getD_restrictRows h₂] at e₁ e₂
    rw [← e₁, ← e₂, readingWord_restrictRows h₁, readingWord_restrictRows h₂,
      (h.filter_lt n).maxIncUnionLength_eq]
  have hrow : ∀ r, T₁.getD r [] = T₂.getD r [] := by
    intro r
    apply eq_of_forall_length_filter_lt (h₁.pairwise_getD r) (h₂.pairwise_getD r)
    intro n
    have a := hsum n (r + 1)
    have b := hsum n r
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at a
    omega
  apply List.ext_getElem?
  intro r
  have := hrow r
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
  cases e₁ : T₁[r]? with
  | none =>
    cases e₂ : T₂[r]? with
    | none => rfl
    | some t =>
      rw [e₁, e₂] at this
      exact absurd this.symm (h₂.2.1 t (List.mem_of_getElem? e₂)).1
  | some t =>
    cases e₂ : T₂[r]? with
    | none =>
      rw [e₁, e₂] at this
      exact absurd this (h₁.2.1 t (List.mem_of_getElem? e₁)).1
    | some t' =>
      rw [e₁, e₂] at this
      simpa using this

/-! ### Column insertion as Knuth moves -/

/-- Knuth equivalence is symmetric. -/
theorem KnuthEquiv.symm {u v : List ℕ} (h : KnuthEquiv u v) : KnuthEquiv v u :=
  Relation.EqvGen.symm _ _ h

/-- Knuth equivalence is transitive. -/
theorem KnuthEquiv.trans {u v w : List ℕ} (h₁ : KnuthEquiv u v) (h₂ : KnuthEquiv v w) :
    KnuthEquiv u w :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- The column word of a tableau (its columns from left to right, each read from bottom to top)
is Knuth equivalent to its reading word. -/
theorem knuthEquiv_reverse_readingWord_transpose (U : List (List ℕ)) (hU : IsDistinctTableau U) :
    KnuthEquiv (readingWord U.transpose).reverse (readingWord U) := by
  have hnd : (readingWord U.transpose).reverse.Nodup := by
    rw [List.nodup_reverse]
    exact (perm_readingWord _).nodup_iff.2 ((perm_flatten_transpose hU).nodup_iff.2 hU.1)
  have h := knuthEquiv_readingWord_insertWord hnd
  rwa [insertWord_reverse_readingWord_transpose U hU] at h

/-- Column insertion as Knuth moves: the reading word of `j → T` is Knuth equivalent to `j`
followed by the reading word of `T`. -/
theorem knuthEquiv_readingWord_colInsert {T : List (List ℕ)} (hT : IsDistinctTableau T) {j : ℕ}
    (hj : j ∉ T.flatten) : KnuthEquiv (readingWord (colInsert j T)) (j :: readingWord T) := by
  have hTt := isDistinctTableau_transpose hT
  have hjt : j ∉ T.transpose.flatten := fun h => hj ((perm_flatten_transpose hT).subset h)
  have hR := isDistinctTableau_rowInsert hTt hjt
  have h1 : readingWord (colInsert j T).transpose = readingWord (rowInsert T.transpose j) := by
    rw [colInsert, transpose_transpose_of_isDistinctTableau hR]
  have h2 : KnuthEquiv (readingWord (rowInsert T.transpose j)).reverse
      (j :: (readingWord T.transpose).reverse) := by
    simpa using (knuthEquiv_readingWord_rowInsert (T := T.transpose) (k := j)
      (fun r hr => (hTt.2.1 r hr).2) (List.nodup_cons.2 ⟨hjt, hTt.1⟩)).reverse.symm
  refine (knuthEquiv_reverse_readingWord_transpose _
    (isDistinctTableau_colInsert hT hj)).symm.trans ?_
  rw [h1]
  refine h2.trans ?_
  simpa using (knuthEquiv_reverse_readingWord_transpose T hT).append_append [j] []

/-! ### Lemmas 7.23.14 and 7.23.15 (p. 388) -/

/-- **Lemma 7.23.14** (p. 388): row insertion and column insertion commute: for a tableau `T`
with distinct entries and distinct letters `i ≠ j` not in `T`,
`j → (T ← i) = (j → T) ← i`. -/
@[enumerative_combinatorics "lem_7_23_14"]
theorem colInsert_rowInsert_comm (T : List (List ℕ)) (hT : IsDistinctTableau T) (i j : ℕ)
    (hi : i ∉ T.flatten) (hj : j ∉ T.flatten) (hij : i ≠ j) :
    colInsert j (rowInsert T i) = rowInsert (colInsert j T) i := by
  have hR := isDistinctTableau_rowInsert hT hi
  have hjR : j ∉ (rowInsert T i).flatten := fun h =>
    (List.mem_cons.1 ((perm_flatten_rowInsert T i).subset h)).elim (hij ∘ Eq.symm) hj
  have hC := isDistinctTableau_colInsert hT hj
  have hiC : i ∉ (colInsert j T).flatten := fun h =>
    (List.mem_cons.1 ((perm_flatten_colInsert hT hj).subset h)).elim hij hi
  apply eq_of_knuthEquiv_readingWord (isDistinctTableau_colInsert hR hjR)
    (isDistinctTableau_rowInsert hC hiC)
  have hA : KnuthEquiv (readingWord (colInsert j (rowInsert T i)))
      (j :: (readingWord T ++ [i])) := by
    refine (knuthEquiv_readingWord_colInsert hR hjR).trans ?_
    have := (knuthEquiv_readingWord_rowInsert (T := T) (k := i) (fun r hr => (hT.2.1 r hr).2)
      (List.nodup_cons.2 ⟨hi, hT.1⟩)).append_append [j] []
    simpa using this.symm
  have hB : KnuthEquiv (readingWord (rowInsert (colInsert j T) i))
      (j :: (readingWord T ++ [i])) := by
    refine (knuthEquiv_readingWord_rowInsert (fun r hr => (hC.2.1 r hr).2)
        (List.nodup_cons.2 ⟨hiC, hC.1⟩)).symm.trans ?_
    simpa using (knuthEquiv_readingWord_colInsert hT hj).append_append [] [i]
  exact hA.trans hB.symm

/-- Iterated column insertion of distinct letters gives a tableau with distinct entries whose
entries are the letters. -/
theorem isDistinctTableau_foldr_colInsert (l : List ℕ) (hl : l.Nodup) :
    IsDistinctTableau (l.foldr colInsert []) ∧ (l.foldr colInsert []).flatten.Perm l := by
  induction l with
  | nil => exact ⟨isDistinctTableau_nil, by simp⟩
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hT, hp⟩ := ih hl.2
    have ha : a ∉ (t.foldr colInsert []).flatten := fun h => hl.1 (hp.mem_iff.mp h)
    exact ⟨isDistinctTableau_colInsert hT ha, (perm_flatten_colInsert hT ha).trans (hp.cons a)⟩

/-- **Lemma 7.23.15** (p. 388): for distinct letters `i_1, …, i_n`,
`P(i_1, …, i_n) = ((i_1 ← i_2) ← ⋯) ← i_n` equals
`P̃(i_1, …, i_n) = i_1 → ⋯ → (i_{n-1} → i_n)`; here the one-cell tableau `i_1` is `∅ ← i_1`
and `i_n` is `i_n → ∅`. -/
@[enumerative_combinatorics "lem_7_23_15"]
theorem foldl_rowInsert_eq_foldr_colInsert (l : List ℕ) (hl : l.Nodup) :
    l.foldl rowInsert [] = l.foldr colInsert [] := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  obtain _ | ⟨a, t⟩ := l
  · rfl
  rcases List.eq_nil_or_concat t with rfl | ⟨m, b, rfl⟩
  · simp [rowInsert, rowInsertBy, colInsert, List.transpose, List.transpose.go,
      Array.mapM_eq_mapM_toList]
    rfl
  rw [List.concat_eq_append] at hl h ⊢
  obtain ⟨ha, hmb⟩ := List.nodup_cons.mp hl
  obtain ⟨hbm, hm⟩ : b ∉ m ∧ m.Nodup := List.nodup_cons.mp (List.nodup_append_comm.mp hmb)
  have ham : a ∉ m := fun h => ha (List.mem_append_left _ h)
  have hab : a ≠ b := by
    rintro rfl
    simp at ha
  subst h
  obtain ⟨hT, hp⟩ := isDistinctTableau_foldr_colInsert m hm
  calc (a :: (m ++ [b])).foldl rowInsert [] = rowInsert ((a :: m).foldl rowInsert []) b := by
        simp
    _ = rowInsert (colInsert a (m.foldr colInsert [])) b := by
        rw [ih _ (by simp) _ (List.nodup_cons.mpr ⟨ham, hm⟩) rfl, List.foldr_cons]
    _ = colInsert a (rowInsert (m.foldr colInsert []) b) :=
        (colInsert_rowInsert_comm _ hT b a (fun h => hbm (hp.mem_iff.mp h))
          (fun h => ham (hp.mem_iff.mp h)) (Ne.symm hab)).symm
    _ = colInsert a ((m ++ [b]).foldl rowInsert []) := by
        rw [← ih _ (by simp) _ hm rfl]
        simp
    _ = (a :: (m ++ [b])).foldr colInsert [] := by rw [ih _ (by simp) _ hmb rfl, List.foldr_cons]

/-! ### Theorem 7.23.16 (pp. 388-389) -/

/-- The length of row `i` of the transpose is the number of rows longer than `i`. -/
theorem length_getD_transpose (T : List (List ℕ)) (i : ℕ) :
    (T.transpose.getD i []).length = (T.map List.length).countP (i < ·) := by
  rw [getD_transpose, List.length_filterMap_eq_countP, List.countP_map]
  congr 1
  funext r
  by_cases h : i < r.length <;> simp [h]

/-- Membership in `diagramOfRowLens l` when `l` already weakly decreases. -/
theorem mem_diagramOfRowLens_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (c : ℕ × ℕ) :
    c ∈ diagramOfRowLens l ↔ c.2 < l.getD c.1 0 := by
  unfold diagramOfRowLens
  rw [YoungDiagram.mem_ofRowLens]
  simp only [Multiset.coe_sort, List.mergeSort_eq_self _ hl]
  constructor
  · rintro ⟨h, h'⟩
    rwa [List.getD_eq_getElem _ _ h]
  · intro h
    by_cases h' : c.1 < l.length
    · exact ⟨h', by rwa [List.getD_eq_getElem _ _ h'] at h⟩
    · rw [List.getD_eq_default _ _ (not_lt.mp h')] at h
      omega

/-- For a weakly decreasing list `l`, the `j`-th entry exceeds `i` exactly when more than `j`
entries exceed `i`. -/
theorem lt_countP_iff_lt_getD_of_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (i j : ℕ) :
    j < l.countP (i < ·) ↔ i < l.getD j 0 := by
  induction l generalizing j with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    have hzero : ¬ i < x → l.countP (i < ·) = 0 := fun hx => by
      rw [List.countP_eq_zero]
      intro y hy
      have := hl.1 y hy
      simp only [decide_eq_true_eq]
      omega
    have hget : ∀ j, l.getD j 0 ≤ x := fun j => by
      rw [List.getD_eq_getElem?_getD]
      cases h : l[j]? with
      | none => simp
      | some y => exact hl.1 y (List.mem_of_getElem? h)
    rw [List.countP_cons]
    by_cases hx : i < x
    · cases j with
      | zero => simp [hx]
      | succ j => simp [hx, ih hl.2]
    · have h1 := hzero hx
      cases j with
      | zero => simp [hx, h1]
      | succ j =>
        have := hget j
        simp only [hx, h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.getD_cons_succ]
        omega

/-- The shape of the transpose of a tableau with distinct entries is the transpose of its
shape (p. 389). -/
@[enumerative_combinatorics "lem_7_23_p389_diagram_transpose"]
theorem diagramOfRowLens_transpose {T : List (List ℕ)} (hT : IsDistinctTableau T) :
    diagramOfRowLens (T.transpose.map List.length) =
      (diagramOfRowLens (T.map List.length)).transpose := by
  have hL : (T.map List.length).Pairwise (· ≥ ·) := hT.2.2.1
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    mem_diagramOfRowLens_of_pairwise
    (pairwise_length_transpose T), mem_diagramOfRowLens_of_pairwise hL]
  simp only [Prod.swap_prod_mk]
  have h : (T.transpose.map List.length).getD i 0 = (T.transpose.getD i []).length := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases T.transpose[i]? <;> rfl
  rw [h, length_getD_transpose, lt_countP_iff_lt_getD_of_pairwise_ge hL]

/-- Iterated column insertion `k_n → ⋯ → (k_1 → Tᵗ)` of distinct new letters is the transpose
of the iterated row insertion `((T ← k_1) ← ⋯) ← k_n`. -/
theorem foldl_colInsert_transpose (l : List ℕ) (hl : l.Nodup) {T : List (List ℕ)}
    (hT : IsDistinctTableau T) (hlT : ∀ a ∈ l, a ∉ T.flatten) :
    l.foldl (fun S k => colInsert k S) T.transpose = (l.foldl rowInsert T).transpose := by
  induction l generalizing T with
  | nil => rfl
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have ha : a ∉ T.flatten := hlT a (by simp)
    have hp := perm_flatten_rowInsert T a
    have h : colInsert a T.transpose = (rowInsert T a).transpose := by
      rw [colInsert, transpose_transpose_of_isDistinctTableau hT]
    rw [List.foldl_cons, List.foldl_cons, h]
    exact ih hl.2 (isDistinctTableau_rowInsert hT ha) fun b hb h => by
      rcases List.mem_cons.mp (hp.mem_iff.mp h) with rfl | h
      · exact hl.1 hb
      · exact hlT b (by simp [hb]) h

/-- **Theorem 7.23.16** (pp. 388-389): if `w →RSK (P, Q)` and the reversed word
`w^r = w_n ⋯ w_1 →RSK (P*, Q*)`, then `P* = Pᵗ`. -/
@[enumerative_combinatorics "thm_7_23_16a"]
theorem rsk_permNatMatrix_mul_revPerm_fst {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (rsk (permNatMatrix (w * Fin.revPerm))).1 = (rsk (permNatMatrix w)).1.transpose := by
  set L : List ℕ := List.ofFn fun j => ((w j : Fin n) : ℕ) with hLdef
  have hL : L.Nodup := by
    rw [hLdef, List.nodup_ofFn]
    exact fun a b h => w.injective (Fin.ext h)
  have hrev : (List.ofFn fun j =>
      ((((w * Fin.revPerm : Equiv.Perm (Fin n)) j) : Fin n) : ℕ)) = L.reverse := by
    apply List.ext_getElem
    · simp [hLdef]
    · intro i h1 h2
      simp only [List.getElem_ofFn, Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply,
        List.getElem_reverse, hLdef]
      congr 3
      ext
      simp [Fin.val_rev]
      omega
  rw [rsk_permNatMatrix_fst, rsk_permNatMatrix_fst, hrev, insertWord, insertWord,
    foldl_rowInsert_eq_foldr_colInsert _ (List.nodup_reverse.mpr hL), List.foldr_reverse]
  exact foldl_colInsert_transpose L hL isDistinctTableau_nil (by simp)

/-- **Theorem 7.23.16**, "in particular" (p. 389): `sh(w) = sh(w^r)'`. -/
@[enumerative_combinatorics "thm_7_23_16b"]
theorem rskShape_eq_transpose_rskShape_mul_revPerm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rskShape w = (rskShape (w * Fin.revPerm)).transpose := by
  rw [rskShape, rskShape, rsk_permNatMatrix_mul_revPerm_fst,
    diagramOfRowLens_transpose (isDistinctTableau_rsk_permNatMatrix_fst w),
    YoungDiagram.transpose_transpose]

end EnumerativeCombinatorics
