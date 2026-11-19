/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.RowInsertion
public import EnumerativeCombinatorics.Permutation.PatternAvoidance

/-!
# Insertion preserves tableaux with distinct entries

Section 7.23 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 388: row
insertion, transposition and column insertion of tableaux with distinct entries (row lists)
give tableaux with distinct entries, with the expected entries.

## Definitions of Section 7.23

The objects of Section 7.23 "Applications to permutation enumeration" of Stanley,
*Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 382-390, that several of its results
state something about — the border strip `B_α` of a composition (p. 383), increasing
subsequences, `is(w)` and `r_i(w)` (p. 386), the shape `sh(w)` of a permutation and the longest
unions of increasing or decreasing subsequences (p. 387), column insertion and tableaux with
distinct entries (p. 388), and `ds(w)` (p. 389) — are in
`EnumerativeCombinatorics.Definitions`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### The entries of a row insertion -/

/-- Bumping `k` into the row `r` leaves the new row and the bumped entry, if any, a permutation
of `k :: r`. -/
theorem rowBumpBy_perm (lt : ℕ → ℕ → Bool) (r : List ℕ) (k : ℕ) :
    ((rowBumpBy lt r k).1 ++ (rowBumpBy lt r k).2.toList).Perm (k :: r) := by
  induction r with
  | nil => simp [rowBumpBy]
  | cons a r ih =>
    simp only [rowBumpBy]
    split_ifs
    · simp [List.perm_append_singleton a r]
    · simp only [List.cons_append]
      exact (ih.cons a).trans (List.Perm.swap k a r)

/-- The entries of the row insertion of `k` into `T` are a permutation of `k` together with the
entries of `T`. -/
theorem flatten_rowInsertBy_perm (lt : ℕ → ℕ → Bool) (T : List (List ℕ)) (k : ℕ) :
    (rowInsertBy lt T k).flatten.Perm (k :: T.flatten) := by
  induction T generalizing k with
  | nil => simp [rowInsertBy]
  | cons r rs ih =>
    have hp := rowBumpBy_perm lt r k
    rcases hb : rowBumpBy lt r k with ⟨r', _ | b⟩ <;> rw [hb] at hp <;>
      simp only [rowInsertBy, hb, List.flatten_cons]
    · simpa using hp.append_right rs.flatten
    · refine ((ih b).append_left r').trans ?_
      rw [show r' ++ b :: rs.flatten = (r' ++ [b]) ++ rs.flatten by simp]
      simpa using hp.append_right rs.flatten

/-! ### Row insertion preserves tableaux with distinct entries -/

/-- If row bumping `k` into `r` bumps nothing, then `k` is appended to `r` and every entry of `r`
is at most `k`. -/
theorem eq_append_of_rowBump_eq_none {r r' : List ℕ} {k : ℕ}
    (h : rowBumpBy rskLt r k = (r', none)) :
    r' = r ++ [k] ∧ ∀ a ∈ r, a ≤ k := by
  induction r generalizing r' with
  | nil =>
    simp only [rowBumpBy, Prod.mk.injEq] at h
    simp [← h.1]
  | cons a r ih =>
    simp only [rowBumpBy, rskLt, decide_eq_true_eq] at h
    split_ifs at h with hka
    · simp at h
    · rcases hb : rowBumpBy rskLt r k with ⟨r'', o⟩
      rw [hb] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, h2⟩ := ih hb
      exact ⟨rfl, List.forall_mem_cons.mpr ⟨by omega, h2⟩⟩

/-- If row bumping `k` into `r` bumps `b`, then `b` is the entry of `r` at some position `p`, it
is replaced there by `k < b`, and every entry of `r` before position `p` is at most `k`. -/
theorem exists_eq_set_of_rowBump_eq_some {r r' : List ℕ} {k b : ℕ}
    (h : rowBumpBy rskLt r k = (r', some b)) :
    ∃ p < r.length, r' = r.set p k ∧ r.getD p 0 = b ∧ k < b ∧ ∀ j < p, r.getD j 0 ≤ k := by
  induction r generalizing r' with
  | nil => simp [rowBumpBy] at h
  | cons a r ih =>
    simp only [rowBumpBy, rskLt, decide_eq_true_eq] at h
    split_ifs at h with hka
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, by simp, by simp, by simp, hka, by simp⟩
    · rcases hb : rowBumpBy rskLt r k with ⟨r'', o⟩
      rw [hb] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨p, hp, rfl, h2, h3, h4⟩ := ih hb
      refine ⟨p + 1, by simpa using hp, by simp, by simpa using h2, h3, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using Nat.le_of_not_lt hka
      | succ j => simpa using h4 j (by omega)

/-- In a strictly increasing list, entries at smaller positions are smaller. -/
theorem getD_lt_getD_of_pairwise {r : List ℕ} (hr : r.Pairwise (· < ·)) {i j : ℕ} (hij : i < j)
    (hj : j < r.length) : r.getD i 0 < r.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.mp hr i j (by omega) hj hij

/-- An entry of `r` at a position below its length is a member of `r`. -/
theorem getD_mem {r : List ℕ} {j : ℕ} (hj : j < r.length) : r.getD j 0 ∈ r := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

/-- Replacing the entry at position `p` of a strictly increasing row by a new letter `k` that is
smaller than it and at least every earlier entry keeps the row strictly increasing. -/
theorem pairwise_set_of_rowBump {r : List ℕ} (hr : r.Pairwise (· < ·)) {p k : ℕ}
    (hp : p < r.length) (hkp : k < r.getD p 0) (hle : ∀ j < p, r.getD j 0 ≤ k) (hk : k ∉ r) :
    (r.set p k).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_set] at hi hj
  have ei := getD_set_of_lt _ _ k i hp
  have ej := getD_set_of_lt _ _ k j hp
  rw [List.getD_eq_getElem _ _ (by simpa using hi)] at ei
  rw [List.getD_eq_getElem _ _ (by simpa using hj)] at ej
  rw [ei, ej]
  split_ifs with h1 h2 h2
  · omega
  · subst h1
    exact hkp.trans (getD_lt_getD_of_pairwise hr hij hj)
  · subst h2
    rcases (hle i hij).lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ getD_mem hi) hk
  · exact getD_lt_getD_of_pairwise hr hij hj

/-- Appending an entry to the upper row preserves `RowAbove`. -/
theorem rowAbove_append {r s : List ℕ} (h : RowAbove r s) (k : ℕ) : RowAbove (r ++ [k]) s := by
  refine ⟨by simpa using Nat.le_succ_of_le h.1, ?_⟩
  intro j hj
  rw [List.getD_append _ _ _ _ (hj.trans_le h.1)]
  exact h.2 j hj

/-- Replacing the entry `b` at position `p` of a strictly increasing row by `k < b` gives a row
that may sit above the singleton row `[b]`. -/
theorem rowAbove_set_singleton {r : List ℕ} (hr : r.Pairwise (· < ·)) {p k b : ℕ}
    (hp : p < r.length) (hpb : r.getD p 0 = b) (hkb : k < b) : RowAbove (r.set p k) [b] := by
  refine ⟨by simp; omega, ?_⟩
  intro j hj
  simp only [List.length_singleton, Nat.lt_one_iff] at hj
  subst hj
  rw [getD_set_of_lt _ _ _ _ hp]
  simp only [List.getD_cons_zero]
  split_ifs with h
  · exact hkb
  · exact hpb ▸ getD_lt_getD_of_pairwise hr (by omega) hp

/-- Replacing the entry `b` of `r` by `k < b`, and appending `b` to a row `s` below `r` whose
entries are at most `b`, preserves `RowAbove`. -/
theorem rowAbove_set_append {r s : List ℕ} (hr : r.Pairwise (· < ·)) {p k b : ℕ}
    (hp : p < r.length) (hpb : r.getD p 0 = b) (hkb : k < b) (h : RowAbove r s)
    (hs : ∀ c ∈ s, c ≤ b) : RowAbove (r.set p k) (s ++ [b]) := by
  have hps : s.length ≤ p := by
    by_contra hps
    have h1 := h.2 p (by omega)
    have h2 := hs _ (getD_mem (r := s) (j := p) (by omega))
    omega
  refine ⟨by simp; omega, ?_⟩
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rw [getD_set_of_lt _ _ _ _ hp]
  by_cases hjs : j < s.length
  · rw [List.getD_append _ _ _ _ hjs, if_neg (by omega)]
    exact h.2 j hjs
  · obtain rfl : j = s.length := by omega
    rw [show (s ++ [b]).getD s.length 0 = b by simp [List.getD_eq_getElem?_getD]]
    split_ifs with h3
    · exact hkb
    · exact hpb ▸ getD_lt_getD_of_pairwise hr (by omega) hp

/-- Replacing the entry `b` of `r` by `k < b`, and the entry at position `q` of a row `s` below
`r` by `b`, where the earlier entries of `s` are at most `b`, preserves `RowAbove`. -/
theorem rowAbove_set_set {r s : List ℕ} (hr : r.Pairwise (· < ·)) {p k b q : ℕ}
    (hp : p < r.length) (hpb : r.getD p 0 = b) (hkb : k < b) (h : RowAbove r s)
    (hq : q < s.length) (hle : ∀ j < q, s.getD j 0 ≤ b) :
    RowAbove (r.set p k) (s.set q b) := by
  have hqp : q ≤ p := by
    by_contra hqp
    have h1 := hle p (by omega)
    have h2 := h.2 p (by omega)
    omega
  refine ⟨by simpa using h.1, ?_⟩
  intro j hj
  simp only [List.length_set] at hj
  rw [getD_set_of_lt _ _ _ _ hp, getD_set_of_lt _ _ _ _ hq]
  split_ifs with h1 h2 h2
  · exact hkb
  · subst h1
    have := h.2 p hj
    omega
  · subst h2
    exact hpb ▸ getD_lt_getD_of_pairwise hr (by omega) hp
  · exact h.2 j hj

/-- The shape and column conditions of a tableau, as a chain condition on consecutive rows. -/
theorem pairwise_length_and_column_iff_isChain (T : List (List ℕ)) :
    ((T.map List.length).Pairwise (· ≥ ·) ∧
      ∀ i j, j < (T.getD (i + 1) []).length →
        (T.getD i []).getD j 0 < (T.getD (i + 1) []).getD j 0) ↔ T.IsChain RowAbove := by
  induction T with
  | nil => simp
  | cons r T ih =>
    cases T with
    | nil => simp
    | cons s L =>
      rw [List.isChain_cons_cons, ← ih]
      simp only [List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map,
        forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · rintro ⟨⟨⟨hrs, -⟩, hs, hL⟩, hcol⟩
        refine ⟨⟨hrs, fun j hj => hcol 0 j hj⟩, ⟨hs, hL⟩, fun i j hj => hcol (i + 1) j hj⟩
      · rintro ⟨⟨hrs, hcol0⟩, ⟨hs, hL⟩, hcol⟩
        refine ⟨⟨⟨hrs, fun x hx => (hs x hx).trans hrs⟩, hs, hL⟩, ?_⟩
        intro i j hj
        cases i with
        | zero => exact hcol0 j hj
        | succ i => exact hcol i j hj

/-- A list of lists is a tableau with distinct entries if and only if its entries are distinct,
its rows are nonempty and strictly increasing, and consecutive rows satisfy `RowAbove`. -/
theorem isDistinctTableau_iff_isChain (T : List (List ℕ)) :
    IsDistinctTableau T ↔
      T.flatten.Nodup ∧ (∀ r ∈ T, r ≠ [] ∧ r.Pairwise (· < ·)) ∧ T.IsChain RowAbove := by
  rw [← pairwise_length_and_column_iff_isChain]
  exact Iff.rfl

/-- Row insertion of `k` into `r :: rs` when bumping `k` into `r` bumps nothing. -/
theorem rowInsert_cons_of_none {r r' : List ℕ} {k : ℕ} (rs : List (List ℕ))
    (h : rowBumpBy rskLt r k = (r', none)) : rowInsert (r :: rs) k = r' :: rs := by
  simp only [rowInsert, rowInsertBy, h]

/-- Row insertion of `k` into `r :: rs` when bumping `k` into `r` bumps `b`: the bumped entry is
inserted into `rs`. -/
theorem rowInsert_cons_of_some {r r' : List ℕ} {k b : ℕ} (rs : List (List ℕ))
    (h : rowBumpBy rskLt r k = (r', some b)) :
    rowInsert (r :: rs) k = r' :: rowInsert rs b := by
  simp only [rowInsert, rowInsertBy, h]

/-- Appending `k` to a strictly increasing row whose entries are at most `k`, and which does not
contain `k`, keeps it strictly increasing. -/
theorem pairwise_append_singleton_of_le {r : List ℕ} (hr : r.Pairwise (· < ·)) {k : ℕ}
    (hle : ∀ a ∈ r, a ≤ k) (hk : k ∉ r) : (r ++ [k]).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨hr, List.pairwise_singleton _ _, fun a ha c hc => by
    rw [List.mem_singleton.mp hc]
    exact (hle a ha).lt_of_ne fun h => hk (h ▸ ha)⟩

/-- If bumping `k` into the strictly increasing row `r` leaves `r'` and bumps `b`, and `r` may sit
above the first of the rows `rs`, then `r'` may sit above the first row of `rs ← b`. -/
theorem rowAbove_head_rowInsert_of_rowBump_some {r r' : List ℕ} {k b : ℕ}
    (hr : r.Pairwise (· < ·)) (hb : rowBumpBy rskLt r k = (r', some b)) (rs : List (List ℕ))
    (hch : ∀ s ∈ rs.head?, RowAbove r s) : ∀ y ∈ (rowInsert rs b).head?, RowAbove r' y := by
  obtain ⟨p, hp, rfl, hpb, hkb, -⟩ := exists_eq_set_of_rowBump_eq_some hb
  intro y hy
  cases rs with
  | nil =>
    simp only [rowInsert, rowInsertBy, List.head?_cons, Option.mem_def,
      Option.some.injEq] at hy
    subst hy
    exact rowAbove_set_singleton hr hp hpb hkb
  | cons s L =>
    have hs := hch s rfl
    rcases hsb : rowBumpBy rskLt s b with ⟨s', _ | c⟩
    · rw [rowInsert_cons_of_none L hsb] at hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      obtain ⟨rfl, hsle⟩ := eq_append_of_rowBump_eq_none hsb
      exact rowAbove_set_append hr hp hpb hkb hs hsle
    · rw [rowInsert_cons_of_some L hsb] at hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      obtain ⟨q, hq, rfl, -, -, hqle⟩ := exists_eq_set_of_rowBump_eq_some hsb
      exact rowAbove_set_set hr hp hpb hkb hs hq hqle

/-- Row insertion of a new letter `k` into a list of nonempty strictly increasing rows satisfying
`RowAbove` consecutively gives a list of rows with the same properties. -/
theorem rows_and_isChain_rowInsert (T : List (List ℕ)) (k : ℕ) (hk : (k :: T.flatten).Nodup)
    (hrows : ∀ r ∈ T, r ≠ [] ∧ r.Pairwise (· < ·)) (hch : T.IsChain RowAbove) :
    (∀ r ∈ rowInsert T k, r ≠ [] ∧ r.Pairwise (· < ·)) ∧ (rowInsert T k).IsChain RowAbove := by
  induction T generalizing k with
  | nil =>
    refine ⟨?_, List.isChain_singleton _⟩
    intro r hr
    simp only [rowInsert, rowInsertBy, List.mem_singleton] at hr
    subst hr
    simp
  | cons r rs ih =>
    rw [List.isChain_cons] at hch
    have hr := hrows r List.mem_cons_self
    have hrs : ∀ s ∈ rs, s ≠ [] ∧ s.Pairwise (· < ·) := fun s hs =>
      hrows s (List.mem_cons_of_mem _ hs)
    simp only [List.flatten_cons, List.nodup_cons, List.mem_append, not_or] at hk
    obtain ⟨⟨hkr, hkrs⟩, hnd⟩ := hk
    rcases hb : rowBumpBy rskLt r k with ⟨r', _ | b⟩
    · obtain ⟨rfl, hle⟩ := eq_append_of_rowBump_eq_none hb
      rw [rowInsert_cons_of_none rs hb, List.isChain_cons]
      exact ⟨List.forall_mem_cons.mpr ⟨⟨by simp, pairwise_append_singleton_of_le hr.2 hle hkr⟩,
        hrs⟩, fun s hs => rowAbove_append (hch.1 s hs) k, hch.2⟩
    · have hhead := rowAbove_head_rowInsert_of_rowBump_some hr.2 hb rs hch.1
      obtain ⟨p, hp, rfl, hpb, hkb, hle⟩ := exists_eq_set_of_rowBump_eq_some hb
      rw [rowInsert_cons_of_some rs hb, List.isChain_cons]
      have hbr : b ∈ r := hpb ▸ getD_mem hp
      rw [List.nodup_append] at hnd
      obtain ⟨ih1, ih2⟩ :=
        ih b (List.nodup_cons.mpr ⟨fun h => hnd.2.2 b hbr b h rfl, hnd.2.1⟩) hrs hch.2
      exact ⟨List.forall_mem_cons.mpr ⟨⟨List.ne_nil_of_length_pos (by simpa using hp.pos),
        pairwise_set_of_rowBump hr.2 hp (hpb ▸ hkb) hle hkr⟩, ih1⟩, hhead, ih2⟩

/-! ### The transpose of a list of lists -/

/-- Prepend the entries of `l` to the lists `cs`, one each; the entries of `l` beyond the
length of `cs` become singleton lists. This is one step of `List.transpose`. -/
def zipCons : List ℕ → List (List ℕ) → List (List ℕ)
  | [], cs => cs
  | a :: l, [] => [a] :: zipCons l []
  | a :: l, c :: cs => (a :: c) :: zipCons l cs

/-- The lists `zipCons l cs` are the first `cs.length` of them followed by the singletons of the
entries of `l` beyond the length of `cs`. -/
theorem zipCons_eq_take_append (l : List ℕ) (cs : List (List ℕ)) :
    zipCons l cs = (zipCons l cs).take cs.length ++ (l.drop cs.length).map ([·]) := by
  induction l generalizing cs with
  | nil => simp [zipCons]
  | cons a l ih =>
    cases cs with
    | nil =>
      simp only [zipCons, List.length_nil, List.take_zero, List.drop_zero, List.nil_append,
        List.map_cons, List.cons.injEq, true_and]
      simpa using ih []
    | cons c cs =>
      simp only [zipCons, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append, List.cons.injEq, true_and]
      exact ih cs

/-- Running `List.transpose.pop` over `cs` with initial state `l` prepends the entries of `l` to
the lists `cs` and leaves the remaining entries of `l` as the final state. -/
theorem mapM_transposePop (cs : List (List ℕ)) (l : List ℕ) :
    (List.mapM (m := StateT (List ℕ) Id) List.transpose.pop cs) l =
      ((zipCons l cs).take cs.length, l.drop cs.length) := by
  induction cs generalizing l with
  | nil => simp; rfl
  | cons c cs ih =>
    cases l with
    | nil =>
      have h := ih []
      simp only [zipCons, List.take_length, List.drop_nil] at h ⊢
      rw [List.mapM_cons]
      change StateT.run (_ >>= _) [] = _
      rw [StateT.run_bind]
      change (StateT.run (List.cons c <$> List.mapM List.transpose.pop cs) []) = _
      rw [StateT.run_map]
      change (fun p : List (List ℕ) × List ℕ => (c :: p.1, p.2))
        (List.mapM (m := StateT (List ℕ) Id) List.transpose.pop cs []) = _
      rw [h]
    | cons a l =>
      have h := ih l
      rw [List.mapM_cons]
      change StateT.run (_ >>= _) (a :: l) = _
      rw [StateT.run_bind]
      change (StateT.run (List.cons (a :: c) <$> List.mapM List.transpose.pop cs) l) = _
      rw [StateT.run_map]
      change (fun p : List (List ℕ) × List ℕ => ((a :: c) :: p.1, p.2))
        (List.mapM (m := StateT (List ℕ) Id) List.transpose.pop cs l) = _
      rw [h]
      simp [zipCons]

/-- Pushing the singletons of the entries of `l` onto an array appends them to its list. -/
theorem foldl_push_toList (acc : Array (List ℕ)) (l : List ℕ) :
    (l.foldl (fun arr a => arr.push [a]) acc).toList = acc.toList ++ l.map ([·]) := by
  induction l generalizing acc <;> simp

/-- `List.transpose.go l acc` is `zipCons l` applied to the list of `acc`. -/
theorem transposeGo_toList (l : List ℕ) (acc : Array (List ℕ)) :
    (List.transpose.go l acc).toList = zipCons l acc.toList := by
  unfold List.transpose.go
  rw [Array.mapM_eq_mapM_toList]
  change (List.foldl _ (List.toArray
    (List.mapM (m := StateT (List ℕ) Id) List.transpose.pop acc.toList l).1)
    (List.mapM (m := StateT (List ℕ) Id) List.transpose.pop acc.toList l).2).toList = _
  rw [mapM_transposePop, foldl_push_toList, List.toList_toArray]
  exact (zipCons_eq_take_append _ _).symm

/-- The transpose of `l :: T` is `zipCons l` applied to the transpose of `T`. -/
theorem transpose_cons (l : List ℕ) (T : List (List ℕ)) :
    (l :: T).transpose = zipCons l T.transpose := by
  simp only [List.transpose, List.foldr_cons]
  exact transposeGo_toList _ _

/-- The transpose of the empty list of lists is empty. -/
@[simp]
theorem transpose_nil : ([] : List (List ℕ)).transpose = [] := rfl

/-- The `j`-th list of `zipCons l cs`: the `j`-th list of `cs` with the `j`-th entry of `l`
prepended, when `l` has one, and the `j`-th list of `cs` otherwise. -/
theorem getElem?_zipCons (l : List ℕ) (cs : List (List ℕ)) (j : ℕ) :
    (zipCons l cs)[j]? = match l[j]? with
      | some a => some (a :: cs.getD j [])
      | none => cs[j]? := by
  induction l generalizing cs j with
  | nil => simp [zipCons]
  | cons a l ih =>
    cases cs with
    | nil =>
      cases j with
      | zero => simp [zipCons]
      | succ j =>
        simp only [zipCons, List.getElem?_cons_succ, ih]
        cases l[j]? <;> simp
    | cons c cs =>
      cases j with
      | zero => simp [zipCons]
      | succ j =>
        simp only [zipCons, List.getElem?_cons_succ, ih, List.getD_cons_succ]

/-- The entries of `zipCons l cs` are a permutation of those of `l` followed by those of `cs`. -/
theorem flatten_zipCons_perm (l : List ℕ) (cs : List (List ℕ)) :
    (zipCons l cs).flatten.Perm (l ++ cs.flatten) := by
  induction l generalizing cs with
  | nil => simp [zipCons]
  | cons a l ih =>
    cases cs with
    | nil => simpa [zipCons] using ih []
    | cons c cs =>
      simp only [zipCons, List.flatten_cons, List.cons_append, List.perm_cons]
      refine ((ih cs).append_left c).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _

/-- The entries of the transpose of any list of lists are its entries. -/
theorem flatten_transpose_perm (T : List (List ℕ)) : T.transpose.flatten.Perm T.flatten := by
  induction T with
  | nil => simp [transpose_nil]
  | cons l T ih =>
    rw [transpose_cons, List.flatten_cons]
    exact (flatten_zipCons_perm _ _).trans (ih.append_left l)

/-- Column `j` of `T`, read downward, is row `j` of `T.transpose` (when nonempty). -/
theorem getElem?_transpose (T : List (List ℕ)) (j : ℕ) :
    T.transpose[j]? =
      if T.filterMap (·[j]?) = [] then none else some (T.filterMap (·[j]?)) := by
  induction T with
  | nil => simp [transpose_nil]
  | cons l T ih =>
    rw [transpose_cons, getElem?_zipCons, List.filterMap_cons]
    cases h : l[j]? with
    | none => simpa using ih
    | some a =>
      simp only [List.getD_eq_getElem?_getD, ih, reduceCtorEq, if_false]
      split_ifs with h' <;> simp [h']

/-- Row `j` of `T.transpose`, or `[]` beyond its length, is the list of the `j`-th entries of the
rows of `T`. -/
theorem getD_transpose (T : List (List ℕ)) (j : ℕ) :
    T.transpose.getD j [] = T.filterMap (·[j]?) := by
  rw [List.getD_eq_getElem?_getD, getElem?_transpose]
  split_ifs with h <;> simp [h]

/-- Row `j` of `T.transpose` is the list of the `j`-th entries of the rows of `T`. -/
theorem getElem_transpose (T : List (List ℕ)) {j : ℕ} (hj : j < T.transpose.length) :
    T.transpose[j] = T.filterMap (·[j]?) :=
  (List.getD_eq_getElem _ _ hj).symm.trans (getD_transpose T j)

/-- Every row of the transpose of a list of lists is nonempty. -/
theorem ne_nil_of_mem_transpose {T : List (List ℕ)} {r : List ℕ} (hr : r ∈ T.transpose) :
    r ≠ [] := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
  rw [getElem?_transpose] at hj
  split_ifs at hj with h
  simp only [Option.some.injEq] at hj
  exact hj ▸ h

/-- For `j ≤ j'`, no more rows of `T` have a `j'`-th entry than have a `j`-th entry. -/
theorem length_filterMap_getElem?_le (T : List (List ℕ)) {j j' : ℕ} (h : j ≤ j') :
    (T.filterMap (·[j']?)).length ≤ (T.filterMap (·[j]?)).length := by
  induction T with
  | nil => simp
  | cons l T ih =>
    simp only [List.filterMap_cons]
    cases h1 : l[j']? with
    | none => cases l[j]? <;> simp <;> omega
    | some a =>
      have hj' : j' < l.length := (List.getElem?_eq_some_iff.mp h1).1
      rw [List.getElem?_eq_getElem (by omega : j < l.length)]
      simp
      omega

/-- The rows of the transpose of any list of lists weakly decrease in length. -/
theorem pairwise_length_transpose (T : List (List ℕ)) :
    (T.transpose.map List.length).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro j j' hj hj' hlt
  simp only [List.length_map] at hj hj'
  simp only [List.getElem_map, getElem_transpose]
  exact length_filterMap_getElem?_le T hlt.le

/-- In a list of lists whose rows weakly decrease in length, the `i`-th entry of column `j` is
the `j`-th entry of row `i`. -/
theorem getElem?_filterMap_getElem? {T : List (List ℕ)}
    (hT : (T.map List.length).Pairwise (· ≥ ·)) (i j : ℕ) :
    (T.filterMap (·[j]?))[i]? = (T.getD i [])[j]? := by
  induction T generalizing i with
  | nil => simp
  | cons l T ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hT
    simp only [List.filterMap_cons]
    cases h : l[j]? with
    | some a =>
      cases i with
      | zero => simp [h]
      | succ i => simpa using ih hT.2 i
    | none =>
      have hl : l.length ≤ j := by simpa using h
      have hnil : T.filterMap (·[j]?) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro r hr
        have := hT.1 r hr
        simp only [List.getElem?_eq_none_iff]
        omega
      rw [hnil]
      cases i with
      | zero => simp [h]
      | succ i => simpa [hnil] using ih hT.2 i

/-- If the `i`-th entry of `l` is `a`, then `l.getD i d = a`. -/
theorem getD_eq_of_getElem?_eq_some {l : List ℕ} {i a : ℕ} (h : l[i]? = some a) (d : ℕ) :
    l.getD i d = a := by
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]

/-- If the `i`-th row of `T` (or `[]`) has an entry at position `j`, then it is a row of `T`. -/
theorem getD_mem_of_lt_length {T : List (List ℕ)} {i j : ℕ}
    (h : j < (T.getD i []).length) : T.getD i [] ∈ T := by
  have hi : i < T.length := by
    by_contra hi
    rw [List.getD_eq_default _ _ (by omega)] at h
    simp at h
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- A list of nonempty lists whose lengths weakly decrease is its own double transpose. -/
theorem transpose_transpose_of_pairwise {T : List (List ℕ)} (hne : ∀ r ∈ T, r ≠ [])
    (hlen : (T.map List.length).Pairwise (· ≥ ·)) : T.transpose.transpose = T := by
  apply List.ext_getElem?
  intro i
  have hG : T.transpose.filterMap (·[i]?) = T.getD i [] := by
    apply List.ext_getElem?
    intro j
    rw [getElem?_filterMap_getElem? (pairwise_length_transpose T), getD_transpose,
      getElem?_filterMap_getElem? hlen]
  rw [getElem?_transpose, hG]
  by_cases hi : i < T.length
  · rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi,
      if_neg (hne _ (List.getElem_mem hi))]
  · rw [List.getD_eq_default _ _ (by omega), List.getElem?_eq_none (by omega), if_pos rfl]

/-- The transpose of a tableau with distinct entries has the same entries (p. 388). -/
theorem perm_flatten_transpose_proof {T : List (List ℕ)} (_hT : IsDistinctTableau T) :
    T.transpose.flatten.Perm T.flatten :=
  flatten_transpose_perm T

/-- The entries of `k → T` are those of `T` together with `k` (p. 388). -/
theorem perm_flatten_colInsert_proof {T : List (List ℕ)} (_hT : IsDistinctTableau T) {k : ℕ}
    (_hk : k ∉ T.flatten) : (colInsert k T).flatten.Perm (k :: T.flatten) :=
  (flatten_transpose_perm _).trans
    ((flatten_rowInsertBy_perm rskLt _ k).trans ((flatten_transpose_perm T).cons k))

/-! ### Iterated row insertion of a word with distinct letters -/

/-- Row inserting the letters of `l` into a tableau with distinct entries, none of which is a
letter of `l`, gives a tableau with distinct entries whose entries are the letters of `l`
together with those of `T`. -/
theorem isDistinctTableau_foldl_rowInsert (l : List ℕ) {T : List (List ℕ)}
    (hT : IsDistinctTableau T) (hl : (l ++ T.flatten).Nodup) :
    IsDistinctTableau (l.foldl rowInsert T) ∧
      (l.foldl rowInsert T).flatten.Perm (l ++ T.flatten) := by
  induction l generalizing T with
  | nil => exact ⟨hT, List.Perm.refl _⟩
  | cons a l ih =>
    rw [List.cons_append, List.nodup_cons, List.mem_append, not_or] at hl
    have hp : (rowInsert T a).flatten.Perm (a :: T.flatten) := flatten_rowInsertBy_perm rskLt T a
    have hT' : IsDistinctTableau (rowInsert T a) := by
      rw [isDistinctTableau_iff_isChain] at hT ⊢
      obtain ⟨hnd, hrows, hch⟩ := hT
      have ha : (a :: T.flatten).Nodup := List.nodup_cons.mpr ⟨hl.1.2, hnd⟩
      exact ⟨hp.nodup_iff.mpr ha, rows_and_isChain_rowInsert T a ha hrows hch⟩
    have hperm : (l ++ (rowInsert T a).flatten).Perm (a :: l ++ T.flatten) :=
      (hp.append_left l).trans List.perm_middle
    obtain ⟨h1, h2⟩ := ih hT' (hperm.nodup_iff.mpr (List.nodup_cons.mpr
      ⟨by simpa using hl.1, hl.2⟩))
    exact ⟨h1, h2.trans hperm⟩

/-- The empty tableau is a tableau with distinct entries. -/
@[simp]
theorem isDistinctTableau_nil : IsDistinctTableau [] := by
  simp [IsDistinctTableau]

/-- Row inserting a word with distinct letters gives a tableau with distinct entries. -/
theorem isDistinctTableau_insertWord {l : List ℕ} (hl : l.Nodup) :
    IsDistinctTableau (insertWord l) :=
  (isDistinctTableau_foldl_rowInsert l isDistinctTableau_nil (by simpa using hl)).1

/-- The entries of the insertion tableau of a word with distinct letters are its letters. -/
theorem perm_flatten_insertWord {l : List ℕ} (hl : l.Nodup) : (insertWord l).flatten.Perm l := by
  simpa [insertWord] using
    (isDistinctTableau_foldl_rowInsert l isDistinctTableau_nil (by simpa using hl)).2

end EnumerativeCombinatorics
