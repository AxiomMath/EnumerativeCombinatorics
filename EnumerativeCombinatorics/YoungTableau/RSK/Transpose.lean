/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.RSK
public import EnumerativeCombinatorics.YoungTableau.RSK.TwoLineArray

/-!
# RSK and transposition of a two-line array

## Lemmas for RSK of a transposed matrix (Theorem 7.13.1)

Section 7.13 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 324, 330.
For a general `ℕ`-matrix `A`, standardizing the two-line arrays of `A` and `Aᵗ` gives the
two-line arrays of the permutation matrices of a permutation `σ` and of `σ⁻¹`, and the
relabellings of Lemma 7.11.6 for `Aᵗ` are those for `A` with `P` and `Q` exchanged. This file has
the facts about two-line arrays and RSK tableaux used for this.

### Main results

* `EnumerativeCombinatorics.twoLineArray_permNatMatrix`: the two-line array of the
  permutation matrix of `τ` is `(0, τ 0), (1, τ 1), …`.
* `EnumerativeCombinatorics.mem_flatten_rskList_fst`,
  `EnumerativeCombinatorics.mem_flatten_rskList_snd`: the entries of the tableaux
  produced by RSK are among the letters of the two-line array, which makes the relabellings of
  the standardized tableaux determined by their values on `0, …, n - 1`.

### References

* [Sta99] R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.

## Standardization and the transpose of a two-line array

Let `w_A = (u / v)` be the two-line array of an `ℕ`-matrix `A` of finite support, of length `n`.
The standardization `σ` of the bottom line `v` sends `k` to the rank of `(v_k, k)` among the pairs
`(v_l, l)` in the lexicographic order. Since `w_A` is sorted lexicographically, this is also the
rank of the swapped column `(v_k, u_k)` among the swapped columns, ties broken by position, so the
column of `w_{Aᵗ}` in position `σ k` is `(v_k, u_k)`; and the standardization of the bottom line of
`w_{Aᵗ}` is `σ⁻¹` (Stanley, *Enumerative Combinatorics* Vol. 2, p. 324).

### Main definitions

* `EnumerativeCombinatorics.keyRank`: the rank of an index of `f : Fin n → α` for the
  order comparing values of `f`, ties broken by index.
* `EnumerativeCombinatorics.keyRankPerm`: this rank, as a permutation of `Fin n`.

### Main results

* `EnumerativeCombinatorics.stdWord_ofFn`: the standardization of a word is the list of
  the ranks of its letters.
* `EnumerativeCombinatorics.twoLineArray_transposeMat_eq_ofFn`: the column of `w_{Aᵗ}`
  in position `σ k` is the `k`-th column of `w_A` turned upside down, `σ` ranking the bottom
  entries of `w_A`.
* `EnumerativeCombinatorics.toLex_fst_keyRankPerm_lt_iff`: the ranks of the swapped
  columns, from which the standardizations of the bottom lines of `w_A` and `w_{Aᵗ}` are inverse
  permutations.

### References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999], p. 324.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finsupp

/-! ### Entries of the RSK tableaux -/

/-- The entries of a row after bumping `k` into it, and the bumped entry, are entries of the row
or `k`. -/
theorem mem_or_eq_of_mem_rowBumpBy (lt : ℕ → ℕ → Bool) (r : List ℕ) (k x : ℕ)
    (hx : x ∈ (rowBumpBy lt r k).1 ∨ (rowBumpBy lt r k).2 = some x) : x ∈ r ∨ x = k :=
  hx.elim (fun h => (mem_of_mem_rowBumpBy_fst h).symm) fun h => .inl (mem_of_rowBumpBy_snd h)

/-- The entries of `P ← k` are entries of `P` or `k`. -/
theorem mem_flatten_rowInsertBy (lt : ℕ → ℕ → Bool) (P : List (List ℕ)) (k x : ℕ)
    (hx : x ∈ (rowInsertBy lt P k).flatten) : x ∈ P.flatten ∨ x = k := by
  induction P generalizing k with
  | nil => simp [rowInsertBy] at hx; simp [hx]
  | cons r rs ih =>
    rcases h : rowBumpBy lt r k with ⟨r', _ | b⟩
    · simp only [rowInsertBy, h, List.flatten_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · have := mem_or_eq_of_mem_rowBumpBy lt r k x (Or.inl (by rw [h]; exact hx))
        rcases this with h' | h' <;> simp [h']
      · simp [hx]
    · simp only [rowInsertBy, h, List.flatten_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · have := mem_or_eq_of_mem_rowBumpBy lt r k x (Or.inl (by rw [h]; exact hx))
        rcases this with h' | h' <;> simp [h']
      · rcases ih b hx with h' | h'
        · simp [h']
        · have := mem_or_eq_of_mem_rowBumpBy lt r k b (Or.inr (by rw [h]))
          subst h'
          rcases this with h' | h' <;> simp [h']

/-- The entries of `appendAtRow Q r i` are entries of `Q` or `i`. -/
theorem mem_flatten_appendAtRow (Q : List (List ℕ)) (r i x : ℕ)
    (hx : x ∈ (appendAtRow Q r i).flatten) : x ∈ Q.flatten ∨ x = i := by
  induction Q generalizing r with
  | nil => simp [appendAtRow] at hx; simp [hx]
  | cons q qs ih =>
    cases r with
    | zero =>
      simp only [appendAtRow, List.flatten_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx <;> simp [hx]
    | succ r =>
      simp only [appendAtRow, List.flatten_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · simp [hx]
      · rcases ih r hx with h' | h' <;> simp [h']

/-- Running RSK on a two-line array from a pair of tableaux only adds bottom-line letters to the
first tableau and top-line letters to the second. -/
theorem mem_flatten_foldl_rskStepBy (lt : ℕ → ℕ → Bool) (L : List (ℕ × ℕ)) :
    ∀ PQ : List (List ℕ) × List (List ℕ),
      (∀ x ∈ (L.foldl (rskStepBy lt) PQ).1.flatten, x ∈ PQ.1.flatten ∨ x ∈ L.map Prod.snd) ∧
        ∀ x ∈ (L.foldl (rskStepBy lt) PQ).2.flatten, x ∈ PQ.2.flatten ∨ x ∈ L.map Prod.fst := by
  induction L with
  | nil => intro PQ; simp
  | cons ij L ih =>
    intro PQ
    obtain ⟨ih₁, ih₂⟩ := ih (rskStepBy lt PQ ij)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases ih₁ x hx with h | h
      · rcases mem_flatten_rowInsertBy lt PQ.1 ij.2 x h with h' | h' <;> simp [h']
      · simp only [List.map_cons, List.mem_cons]
        exact Or.inr (Or.inr h)
    · rcases ih₂ x hx with h | h
      · rcases mem_flatten_appendAtRow PQ.2 _ ij.1 x h with h' | h' <;> simp [h']
      · simp only [List.map_cons, List.mem_cons]
        exact Or.inr (Or.inr h)

/-- The entries of the insertion tableau of `rskList L` are bottom-line letters of `L`. -/
theorem mem_flatten_rskList_fst (L : List (ℕ × ℕ)) {x : ℕ} (hx : x ∈ (rskList L).1.flatten) :
    x ∈ L.map Prod.snd := by
  rcases (mem_flatten_foldl_rskStepBy rskLt L ([], [])).1 x hx with h | h
  · simp at h
  · exact h

/-- The entries of the recording tableau of `rskList L` are top-line letters of `L`. -/
theorem mem_flatten_rskList_snd (L : List (ℕ × ℕ)) {x : ℕ} (hx : x ∈ (rskList L).2.flatten) :
    x ∈ L.map Prod.fst := by
  rcases (mem_flatten_foldl_rskStepBy rskLt L ([], [])).2 x hx with h | h
  · simp at h
  · exact h

/-! ### Two-line arrays of permutation matrices -/

/-- The two-line array of the permutation matrix of `τ ∈ 𝔖_m` lists the columns `(k, τ k)`,
`k = 0, …, m - 1`. -/
theorem twoLineArray_permNatMatrix {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    twoLineArray (permNatMatrix τ) = (List.range m).zip (List.ofFn fun k => (τ k : ℕ)) := by
  set L : List (ℕ × ℕ) := (List.finRange m).map fun i : Fin m => ((i : ℕ), (τ i : ℕ)) with hL
  have hmul : (permNatMatrix τ).toMultiset = (L : Multiset (ℕ × ℕ)) := by
    rw [permNatMatrix, map_sum]
    simp only [toMultiset_single, one_smul]
    rw [Finset.sum_eq_multiset_sum,
      show (fun x : Fin m => ({((x : ℕ), (τ x : ℕ))} : Multiset (ℕ × ℕ))) =
        (fun a => {a}) ∘ fun x : Fin m => ((x : ℕ), (τ x : ℕ)) from rfl,
      ← Multiset.map_map, Multiset.sum_map_singleton, Fin.univ_val_map, List.ofFn_eq_map]
  have hsorted : (L.map toLex).Pairwise (· ≤ ·) := by
    rw [hL, List.map_map, List.pairwise_map]
    refine (List.pairwise_lt_finRange m).imp fun {i j} hij => ?_
    exact Prod.Lex.toLex_le_toLex.2 (Or.inl hij)
  have hsort : ((permNatMatrix τ).toMultiset.map toLex).sort (· ≤ ·) = L.map toLex := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hab hba)
      (Multiset.pairwise_sort _ _) hsorted ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hmul, Multiset.map_coe]
  rw [twoLineArray, hsort, List.map_map]
  apply List.ext_getElem
  · simp [hL]
  · intro i h₁ h₂
    simp [hL]

/-- In the list of the values of a permutation `τ ∈ 𝔖_m`, the value `y` sits in position
`τ⁻¹ y`. -/
theorem idxOf_ofFn_perm {m : ℕ} (τ : Equiv.Perm (Fin m)) (y : Fin m) :
    (List.ofFn fun k => (τ k : ℕ)).idxOf (y : ℕ) = τ⁻¹ y := by
  have hnd : (List.ofFn fun k => (τ k : ℕ)).Nodup :=
    List.nodup_ofFn.2 fun a b h => τ.injective (Fin.ext h)
  have hlt : ((τ⁻¹ y : Fin m) : ℕ) < (List.ofFn fun k => (τ k : ℕ)).length := by simp
  have := hnd.idxOf_getElem _ hlt
  simpa using this

/-- The `i`-th top letter of a two-line array, with default `0`. -/
theorem getD_map_fst (l : List (ℕ × ℕ)) (i : ℕ) :
    (l.map Prod.fst).getD i 0 = (l.getD i (0, 0)).1 :=
  List.getD_map l (0, 0) Prod.fst

/-- The `i`-th bottom letter of a two-line array, with default `0`. -/
theorem getD_map_snd (l : List (ℕ × ℕ)) (i : ℕ) :
    (l.map Prod.snd).getD i 0 = (l.getD i (0, 0)).2 :=
  List.getD_map l (0, 0) Prod.snd

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-! ### Ranks for the order by values, ties broken by index -/

section keyRank

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The rank of `k` for the order on `Fin n` comparing the values of `f`, ties broken by index:
the number of `l` with `(f l, l) < (f k, k)` lexicographically. -/
def keyRank (f : Fin n → α) (k : Fin n) : ℕ :=
  #{l | toLex (f l, l) < toLex (f k, k)}

/-- The rank of `l` is less than the rank of `k` if and only if `(f l, l) < (f k, k)`
lexicographically. -/
theorem keyRank_lt_keyRank_iff (f : Fin n → α) {l k : Fin n} :
    keyRank f l < keyRank f k ↔ toLex (f l, l) < toLex (f k, k) := by
  refine ⟨fun h => ?_, fun h => card_lt_card ⟨fun m hm => ?_, fun hsub => ?_⟩⟩
  · by_contra! h'
    refine h.not_ge (card_le_card fun m hm => ?_)
    simp only [mem_filter, mem_univ, true_and] at hm ⊢
    exact hm.trans_le h'
  · simp only [mem_filter, mem_univ, true_and] at hm ⊢
    exact hm.trans h
  · simpa using hsub (show l ∈ ({m | toLex (f m, m) < toLex (f k, k)} : Finset (Fin n)) by simp [h])

/-- The rank of an index of `f : Fin n → α` is less than `n`. -/
theorem keyRank_lt (f : Fin n → α) (k : Fin n) : keyRank f k < n := by
  simpa [keyRank] using
    card_lt_univ_of_notMem (s := {l | toLex (f l, l) < toLex (f k, k)}) (x := k) (by simp)

/-- Distinct indices have distinct ranks. -/
theorem keyRank_injective (f : Fin n → α) : Function.Injective (keyRank f) := by
  intro l k h
  by_contra hne
  have hne' : toLex (f l, l) ≠ toLex (f k, k) := fun h' =>
    hne (by simpa using congrArg (fun x => (ofLex x).2) h')
  rcases hne'.lt_or_gt with h1 | h1 <;> have := (keyRank_lt_keyRank_iff f).2 h1 <;> omega

/-- `keyRank f`, as a permutation of `Fin n`. -/
noncomputable def keyRankPerm (f : Fin n → α) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun k => ⟨keyRank f k, keyRank_lt f k⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => keyRank_injective f (congrArg Fin.val h))

/-- The value of `keyRankPerm f k` is `keyRank f k`. -/
@[simp]
theorem keyRankPerm_apply_val (f : Fin n → α) (k : Fin n) :
    (keyRankPerm f k : ℕ) = keyRank f k :=
  rfl

/-- The rank of `k` is the number of `l` with `f l < f k` plus the number of `l < k` with
`f l = f k`. -/
theorem keyRank_eq_card_add_card (f : Fin n → α) (k : Fin n) :
    keyRank f k = #{l | f l < f k} + #{l : Fin n | (l : ℕ) < k ∧ f l = f k} := by
  unfold keyRank
  rw [← card_union_of_disjoint]
  · congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_union, Prod.Lex.toLex_lt_toLex,
      Fin.lt_def]
    tauto
  · rw [disjoint_filter]
    intro l _ h1 h2
    exact h1.ne h2.2

/-- Reindexing the rank along a permutation `e` of `Fin n`. -/
theorem keyRank_apply_perm (f : Fin n → α) (e : Equiv.Perm (Fin n)) (k : Fin n) :
    keyRank f (e k) = #{l | toLex (f (e l), e l) < toLex (f (e k), e k)} := by
  unfold keyRank
  refine card_nbij' e.symm e ?_ ?_ ?_ ?_ <;> intro l hl <;> simp_all

end keyRank

/-! ### The standardization of a word -/

/-- The number of letters satisfying `p` among the first `k` letters of `List.ofFn f` is the
number of `i < k` with `p (f i)`. -/
theorem countP_take_ofFn {β : Type*} (p : β → Bool) : ∀ {n : ℕ} (f : Fin n → β) (k : ℕ),
    ((List.ofFn f).take k).countP p = #{i : Fin n | (i : ℕ) < k ∧ p (f i) = true}
  | 0, f, k => by simp
  | n + 1, f, 0 => by simp
  | n + 1, f, k + 1 => by
    rw [List.ofFn_succ, List.take_succ_cons, List.countP_cons,
      countP_take_ofFn p (fun i => f i.succ) k, Fin.card_filter_univ_succ]
    by_cases h : p (f 0) <;> simp [h, Fin.val_succ]

/-- The number of letters of `List.ofFn f` satisfying `p` is the number of `i` with `p (f i)`. -/
theorem countP_ofFn_eq_card_filter_eq_true {β : Type*} (p : β → Bool) {n : ℕ} (f : Fin n → β) :
    (List.ofFn f).countP p = #{i : Fin n | p (f i) = true} := by
  simpa [List.take_of_length_le] using countP_take_ofFn p f n

/-- The standardization of a word is the list of the ranks of its letters, ties broken left to
right. -/
theorem stdWord_ofFn {n : ℕ} (f : Fin n → ℕ) :
    stdWord (List.ofFn f) = List.ofFn (fun k => keyRank f k) := by
  apply List.ext_getElem
  · simp [stdWord]
  · intro k h1 h2
    simp only [stdWord, List.getElem_mapIdx, List.getElem_ofFn, List.count_eq_countP]
    rw [countP_ofFn_eq_card_filter_eq_true, countP_take_ofFn, keyRank_eq_card_add_card]
    simp

/-! ### The two-line array of the transpose -/

/-- Two columns of a two-line array, in order, are in lexicographic order. -/
theorem toLex_getElem_twoLineArray_le (A : ℕ × ℕ →₀ ℕ) (i j : Fin (twoLineArray A).length)
    (hij : i < j) : toLex (twoLineArray A)[i] ≤ toLex (twoLineArray A)[j] :=
  List.pairwise_iff_getElem.mp (pairwise_twoLineArray A) i j i.isLt j.isLt hij

/-- The multiset of the transpose `Aᵗ` is the image of the multiset of `A` under `Prod.swap`. -/
theorem toMultiset_transposeMat (A : ℕ × ℕ →₀ ℕ) :
    (transposeMat A).toMultiset = A.toMultiset.map Prod.swap := by
  unfold transposeMat
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.toMultiset_map]
  rfl

/-- The columns of `w_{Aᵗ}` are a rearrangement of the swapped columns of `w_A`. -/
theorem perm_twoLineArray_transposeMat (A : ℕ × ℕ →₀ ℕ) :
    ((twoLineArray (transposeMat A)).map toLex).Perm
      ((twoLineArray A).map (fun p => toLex p.swap)) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe, coe_twoLineArray,
    coe_twoLineArray, toMultiset_transposeMat, Multiset.map_map]
  rfl

/-! ### Sorting the swapped columns of a sorted list of columns -/

section sorted

variable {n : ℕ} {g : Fin n → ℕ × ℕ}

/-- For a lexicographically sorted family of columns `g`, comparing swapped columns with ties
broken by index is comparing bottom entries with ties broken by index. -/
theorem toLex_swap_lt_iff (hg : ∀ i j, i < j → toLex (g i) ≤ toLex (g j)) (l k : Fin n) :
    toLex (toLex (g l).swap, l) < toLex (toLex (g k).swap, k) ↔
      toLex ((g l).2, l) < toLex ((g k).2, k) := by
  rcases eq_or_ne l k with rfl | hlk
  · simp
  have hlk' : (l : ℕ) ≠ k := Fin.val_ne_of_ne hlk
  have h1 := hg l k
  have h2 := hg k l
  simp only [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_le_toLex, Fin.lt_def,
    Prod.fst_swap, Prod.snd_swap, toLex_inj, Prod.ext_iff] at h1 h2 ⊢
  rw [imp_iff_not_or] at h1 h2
  omega

/-- For a lexicographically sorted family of columns `g`, ranking the swapped columns is ranking
the bottom entries. -/
theorem keyRank_swap_eq (hg : ∀ i j, i < j → toLex (g i) ≤ toLex (g j)) :
    keyRank (fun i => toLex (g i).swap) = keyRank (fun i => (g i).2) := by
  funext k
  unfold keyRank
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and]
  exact toLex_swap_lt_iff hg l k

/-- The ranks of the bottom entries of a sorted family of columns order the top entries, ties
broken by those ranks, as the indices. -/
theorem toLex_fst_keyRankPerm_lt_iff (hg : ∀ i j, i < j → toLex (g i) ≤ toLex (g j))
    (l k : Fin n) :
    toLex ((g l).1, keyRankPerm (fun i => (g i).2) l) <
        toLex ((g k).1, keyRankPerm (fun i => (g i).2) k) ↔ l < k := by
  rcases eq_or_ne l k with rfl | hlk
  · simp
  have hlk' : (l : ℕ) ≠ k := Fin.val_ne_of_ne hlk
  have h := keyRank_lt_keyRank_iff (fun i => (g i).2) (l := l) (k := k)
  have h1 := hg l k
  have h2 := hg k l
  simp only [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_le_toLex, Fin.lt_def,
    keyRankPerm_apply_val] at h h1 h2 ⊢
  rw [imp_iff_not_or] at h1 h2
  omega

/-- A lexicographically sorted rearrangement of the swapped columns of a sorted family `g` puts
the swapped column `k` in position `σ k`, where `σ` ranks the bottom entries. -/
theorem eq_ofFn_keyRankPerm_symm (hg : ∀ i j, i < j → toLex (g i) ≤ toLex (g j))
    (L : List (Lex (ℕ × ℕ))) (hL : L.Pairwise (· ≤ ·))
    (hp : L.Perm (List.ofFn fun i => toLex (g i).swap)) :
    L = List.ofFn fun j => toLex (g ((keyRankPerm fun i => (g i).2).symm j)).swap := by
  set σ := keyRankPerm fun i => (g i).2
  refine List.Perm.eq_of_pairwise' hL ?_ (hp.trans (Equiv.Perm.ofFn_comp_perm σ.symm _).symm)
  rw [List.pairwise_ofFn]
  intro i j hij
  obtain ⟨a, rfl⟩ := σ.surjective i
  obtain ⟨b, rfl⟩ := σ.surjective j
  simp only [Equiv.symm_apply_apply]
  rw [Fin.lt_def, keyRankPerm_apply_val, keyRankPerm_apply_val,
    ← keyRank_swap_eq hg, keyRank_lt_keyRank_iff, Prod.Lex.toLex_lt_toLex] at hij
  rcases hij with h | ⟨h, -⟩ <;> exact h.le

end sorted

/-- The two-line array of `Aᵗ`: its column in position `σ k` is the `k`-th column of `w_A`
turned upside down, where `σ` ranks the bottom entries of `w_A`, ties broken left to right. -/
theorem twoLineArray_transposeMat_eq_ofFn (A : ℕ × ℕ →₀ ℕ) :
    twoLineArray (transposeMat A) = List.ofFn fun j =>
      ((twoLineArray A)[(keyRankPerm
        fun i : Fin (twoLineArray A).length => ((twoLineArray A)[i]).2).symm j]).swap := by
  have hL : ((twoLineArray (transposeMat A)).map toLex).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact pairwise_twoLineArray _
  have hp := perm_twoLineArray_transposeMat A
  rw [← List.ofFn_getElem_eq_map (twoLineArray A) (fun p => toLex p.swap)] at hp
  have h' := congrArg (List.map ofLex)
    (eq_ofFn_keyRankPerm_symm (toLex_getElem_twoLineArray_le A) _ hL hp)
  rw [List.map_map, List.map_ofFn] at h'
  simpa [Function.comp_def] using h'

end EnumerativeCombinatorics
