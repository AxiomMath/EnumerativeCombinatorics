/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.RowInsertion
public import EnumerativeCombinatorics.Permutation.PatternAvoidance
public import EnumerativeCombinatorics.YoungTableau.DistinctTableau

/-!
# Greene's theorem

Greene's theorem (Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), Section 7.23,
Theorem 7.23.13, p. 387): if `sh(w) = (λ_1, λ_2, …)` then `λ_1 + ⋯ + λ_i` is the largest size of
a union of `i` increasing subsequences of `w`. The book proves it only in Appendix 1
(Theorem A1.1.1); here it is proved through Knuth equivalence.

## Main statements

* `knuthEquiv_readingWord_insertWord`: a word with distinct letters is Knuth equivalent to the
  reading word of its insertion tableau.
* `KnuthEquiv.maxIncUnionLength_eq`: Knuth equivalent words have the same Greene invariants.
* `maxIncUnionLength_readingWord`: the Greene invariants of the reading word of a tableau are
  the partial sums of its row lengths.
* `sum_rowLen_rskShape_eq_maxIncUnionLength`: Greene's theorem.

## Conventions

Words are lists of natural numbers; a word `u` is the function `u.get` on its positions
`0, …, u.length - 1`. Tableaux are row lists, top row first, as for the shared `rowInsert`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Reading words and Knuth equivalence -/

/-- An elementary Knuth move `u ↦ v` gives an elementary Knuth move `p u q ↦ p v q`. -/
theorem KnuthMove.append_append {u v : List ℕ} (h : KnuthMove u v) (p q : List ℕ) :
    KnuthMove (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨x, y, a, b, c, hab, hbc, h⟩ := h
  refine ⟨p ++ x, y ++ q, a, b, c, hab, hbc, ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨by simp, by simp⟩
  · exact Or.inr ⟨by simp, by simp⟩

/-- Knuth equivalence is a congruence: `u ≡ v` implies `p u q ≡ p v q`. -/
@[enumerative_combinatorics "lem_7_23_p387_knuth_equiv_append"]
theorem KnuthEquiv.append_append {u v : List ℕ} (h : KnuthEquiv u v) (p q : List ℕ) :
    KnuthEquiv (p ++ u ++ q) (p ++ v ++ q) := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (hxy.append_append p q)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Knuth equivalence `u ≡ v` implies `p u ≡ p v`. -/
theorem KnuthEquiv.append_left {u v : List ℕ} (h : KnuthEquiv u v) (p : List ℕ) :
    KnuthEquiv (p ++ u) (p ++ v) := by
  simpa using h.append_append p []

/-- Knuth equivalence `u ≡ v` implies `u q ≡ v q`. -/
theorem KnuthEquiv.append_right {u v : List ℕ} (h : KnuthEquiv u v) (q : List ℕ) :
    KnuthEquiv (u ++ q) (v ++ q) := by
  simpa using h.append_append [] q

/-- Knuth equivalence `u ≡ v` implies `x u ≡ x v`. -/
theorem KnuthEquiv.cons {u v : List ℕ} (h : KnuthEquiv u v) (x : ℕ) :
    KnuthEquiv (x :: u) (x :: v) :=
  KnuthEquiv.append_left h [x]

/-! ### Bumping a letter into a row -/

/-- The Knuth move `y c k ↦ y k c` for `k < y < c`. -/
theorem knuthEquiv_cons_cons_cons_swap {k y c : ℕ} (hky : k < y) (hyc : y < c) (w : List ℕ) :
    KnuthEquiv (y :: c :: k :: w) (y :: k :: c :: w) :=
  Relation.EqvGen.rel _ _ ⟨[], w, k, y, c, hky, hyc, Or.inl ⟨rfl, rfl⟩⟩

/-- The Knuth move `x a y ↦ a x y` for `x < y < a`. -/
theorem knuthEquiv_cons_cons_swap {x y a : ℕ} (hxy : x < y) (hya : y < a) (w : List ℕ) :
    KnuthEquiv (x :: a :: y :: w) (a :: x :: y :: w) :=
  Relation.EqvGen.rel _ _ ⟨[], w, x, y, a, hxy, hya, Or.inr ⟨rfl, rfl⟩⟩

/-- A letter `k` smaller than every letter of the increasing word `y l` moves left past `l`. -/
theorem knuthEquiv_cons_append_singleton (l : List ℕ) {y k : ℕ} (hky : k < y)
    (hl : (y :: l).Pairwise (· < ·)) : KnuthEquiv (y :: (l ++ [k])) (y :: k :: l) := by
  induction l generalizing y with
  | nil => exact Relation.EqvGen.refl _
  | cons c l ih =>
    have hyc : y < c := List.rel_of_pairwise_cons hl (by simp)
    exact Relation.EqvGen.trans _ _ _ (KnuthEquiv.cons (ih (hky.trans hyc) hl.of_cons) y)
      (knuthEquiv_cons_cons_cons_swap hky hyc l)

/-- A letter `a` larger than every letter of the increasing word `l y` moves left past `l`,
when followed by `y`. -/
theorem knuthEquiv_append_cons_cons (l : List ℕ) {a y : ℕ} (w : List ℕ)
    (hl : (l ++ [y]).Pairwise (· < ·)) (hya : y < a) :
    KnuthEquiv (l ++ a :: y :: w) (a :: (l ++ y :: w)) := by
  induction l with
  | nil => exact Relation.EqvGen.refl _
  | cons x l ih =>
    have hl' := List.pairwise_cons.1 hl
    refine Relation.EqvGen.trans _ _ _ (KnuthEquiv.cons (ih hl'.2) x) ?_
    cases l with
    | nil => exact knuthEquiv_cons_cons_swap (hl'.1 y (by simp)) hya w
    | cons z l =>
      have hxz : x < z := hl'.1 z (by simp)
      have hzy : z < y := (List.pairwise_cons.1 hl'.2).1 y (by simp)
      exact knuthEquiv_cons_cons_swap hxz (hzy.trans hya) _

/-- Bumping `k` out of an increasing row: the row is `r₁ a r₂` with `r₁ < k < a`, and the new
row is `r₁ k r₂`. -/
theorem exists_eq_of_rowBump_eq_some {r r' : List ℕ} {k a : ℕ} (hk : k ∉ r)
    (h : rowBump r k = (r', some a)) :
    ∃ r₁ r₂, r = r₁ ++ a :: r₂ ∧ r' = r₁ ++ k :: r₂ ∧ (∀ x ∈ r₁, x < k) ∧ k < a := by
  induction r generalizing r' with
  | nil => simp [rowBump, rowBumpBy] at h
  | cons b r ih =>
    simp only [rowBump, rowBumpBy, rskLt, decide_eq_true_eq] at h
    by_cases hkb : k < b
    · simp only [hkb, if_true, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], r, by simp, by simp, by simp, hkb⟩
    · simp only [hkb, if_false, Prod.mk.injEq] at h
      obtain ⟨rfl, h₂⟩ := h
      have hbk : b < k := lt_of_le_of_ne (not_lt.1 hkb) fun e => hk (by simp [e])
      obtain ⟨r₁, r₂, rfl, h₁, hr₁, hka⟩ :=
        ih (fun hm => hk (List.mem_cons_of_mem _ hm)) (Prod.ext rfl h₂)
      refine ⟨b :: r₁, r₂, rfl, by simp [← h₁, rowBump], ?_, hka⟩
      simpa [hbk] using hr₁

/-- Bumping `k` into a strictly increasing row `r` that does not contain it, with `a` bumped
out and `r'` the new row: the word `r k` is Knuth equivalent to `a r'`. -/
@[enumerative_combinatorics "lem_7_23_p387_row_bump_knuth"]
theorem knuthEquiv_append_rowBump {r r' : List ℕ} {k a : ℕ} (hr : r.Pairwise (· < ·))
    (hk : k ∉ r) (h : rowBump r k = (r', some a)) : KnuthEquiv (r ++ [k]) (a :: r') := by
  obtain ⟨r₁, r₂, rfl, rfl, hr₁, hka⟩ := exists_eq_of_rowBump_eq_some hk h
  rw [List.pairwise_append] at hr
  have h₁ : KnuthEquiv (r₁ ++ a :: r₂ ++ [k]) (r₁ ++ a :: k :: r₂) := by
    simpa using KnuthEquiv.append_left (knuthEquiv_cons_append_singleton r₂ hka hr.2.1) r₁
  have h₂ : (r₁ ++ [k]).Pairwise (· < ·) :=
    List.pairwise_append.2 ⟨hr.1, by simp, by simpa using hr₁⟩
  exact Relation.EqvGen.trans _ _ _ h₁ (knuthEquiv_append_cons_cons r₁ r₂ h₂ hka)

/-! ### Row insertion into a tableau -/

/-- The reading word of `r :: T` is the reading word of `T` followed by the row `r`. -/
theorem readingWord_cons (r : List ℕ) (T : List (List ℕ)) :
    readingWord (r :: T) = readingWord T ++ r := by
  simp [readingWord]

/-- Inserting `k` into `r :: T` bumps `k` into the first row `r`, and inserts the bumped letter,
if any, into the remaining rows `T`. -/
theorem rowInsert_cons (r : List ℕ) (T : List (List ℕ)) (k : ℕ) :
    rowInsert (r :: T) k = match rowBump r k with
      | (r', none) => r' :: T
      | (r', some b) => r' :: rowInsert T b :=
  rfl

/-- If every row of `T` is strictly increasing and `k` together with the entries of `T` are
distinct, then every row of `rowInsert T k` is strictly increasing. -/
theorem pairwise_of_mem_rowInsert {T : List (List ℕ)} {k : ℕ}
    (hT : ∀ r ∈ T, r.Pairwise (· < ·)) (hk : (k :: T.flatten).Nodup) :
    ∀ r ∈ rowInsert T k, r.Pairwise (· < ·) := by
  induction T generalizing k with
  | nil => simp [rowInsert, rowInsertBy]
  | cons r rs ih =>
    have hr := hT r (by simp)
    simp only [List.flatten_cons, List.nodup_cons, List.mem_append, not_or,
      List.nodup_append] at hk
    rw [rowInsert_cons]
    rcases h : rowBump r k with ⟨r', _ | b⟩
    · obtain ⟨rfl, hle⟩ := eq_append_of_rowBump_eq_none h
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact pairwise_append_singleton_of_le hr hle hk.1.1
      · exact hT s (by simp [hs])
    · obtain ⟨r₁, r₂, rfl, rfl, hr₁, hkb⟩ := exists_eq_of_rowBump_eq_some hk.1.1 h
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · rw [List.pairwise_append, List.pairwise_cons] at hr ⊢
        refine ⟨hr.1, ⟨fun y hy => hkb.trans (hr.2.1.1 y hy), hr.2.1.2⟩, ?_⟩
        intro x hx y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hr₁ x hx
        · exact hr.2.2 x hx y (by simp [hy])
      · refine ih (fun s hs => hT s (by simp [hs])) ?_ s hs
        refine List.nodup_cons.2 ⟨fun hb => ?_, hk.2.2.1⟩
        exact hk.2.2.2 b (by simp) b hb rfl

/-- Row insertion as Knuth moves: for a tableau `T` with strictly increasing rows and `k`
distinct from the entries of `T` (themselves distinct), the reading word of `T` followed by `k`
is Knuth equivalent to the reading word of `T ← k`. -/
@[enumerative_combinatorics "lem_7_23_p387_row_insert_knuth"]
theorem knuthEquiv_readingWord_rowInsert {T : List (List ℕ)} {k : ℕ}
    (hT : ∀ r ∈ T, r.Pairwise (· < ·)) (hk : (k :: T.flatten).Nodup) :
    KnuthEquiv (readingWord T ++ [k]) (readingWord (rowInsert T k)) := by
  induction T generalizing k with
  | nil => exact Relation.EqvGen.refl _
  | cons r rs ih =>
    have hr := hT r (by simp)
    simp only [List.flatten_cons, List.nodup_cons, List.mem_append, not_or,
      List.nodup_append] at hk
    rw [rowInsert_cons]
    rcases h : rowBump r k with ⟨r', _ | b⟩
    · obtain ⟨rfl, -⟩ := eq_append_of_rowBump_eq_none h
      simp only [readingWord_cons, List.append_assoc]
      exact Relation.EqvGen.refl _
    · have hbr : b ∈ r := by
        obtain ⟨r₁, r₂, rfl, -⟩ := exists_eq_of_rowBump_eq_some hk.1.1 h
        simp
      have hb : (b :: rs.flatten).Nodup :=
        List.nodup_cons.2 ⟨fun hb => hk.2.2.2 b hbr b hb rfl, hk.2.2.1⟩
      have h₁ := KnuthEquiv.append_left (knuthEquiv_append_rowBump hr hk.1.1 h)
        (readingWord rs)
      have h₂ := KnuthEquiv.append_right (ih (fun s hs => hT s (by simp [hs])) hb) r'
      simp only [readingWord_cons, List.append_assoc, List.singleton_append] at h₁ h₂ ⊢
      exact Relation.EqvGen.trans _ _ _ h₁ h₂

/-! ### Iterated row insertion -/

/-- If the rows of `T` are strictly increasing and the letters of `u` and the entries of `T` are
distinct, then the reading word of `T` followed by `u` is Knuth equivalent to the reading word of
the tableau obtained by row inserting the letters of `u` into `T` in turn. -/
theorem knuthEquiv_readingWord_foldl_rowInsert (u : List ℕ) {T : List (List ℕ)}
    (hT : ∀ r ∈ T, r.Pairwise (· < ·)) (hu : (u ++ T.flatten).Nodup) :
    KnuthEquiv (readingWord T ++ u) (readingWord (u.foldl rowInsert T)) := by
  induction u generalizing T with
  | nil =>
    simp only [List.append_nil, List.foldl_nil]
    exact Relation.EqvGen.refl _
  | cons k u ih =>
    have hk' : (k :: T.flatten).Nodup := List.nodup_cons.2 ⟨fun hm =>
      (List.nodup_append.1 hu).2.2 k (by simp) k hm rfl, (List.nodup_append.1 hu).2.1⟩
    have h₁ := KnuthEquiv.append_right (knuthEquiv_readingWord_rowInsert hT hk') u
    have hu' : (u ++ (rowInsert T k).flatten).Nodup := by
      refine (List.Perm.nodup_iff ?_).2 hu
      exact ((flatten_rowInsertBy_perm rskLt T k).append_left u).trans List.perm_middle
    have h₂ := ih (pairwise_of_mem_rowInsert hT hk') hu'
    simp only [List.append_assoc, List.singleton_append] at h₁
    exact Relation.EqvGen.trans _ _ _ h₁ h₂

/-- A word with distinct letters is Knuth equivalent to the reading word of its insertion
tableau `((∅ ← u₁) ← u₂) ← ⋯`. -/
@[enumerative_combinatorics "lem_7_23_p387_insertWord_knuth"]
theorem knuthEquiv_readingWord_insertWord {u : List ℕ} (hu : u.Nodup) :
    KnuthEquiv u (readingWord (insertWord u)) := by
  simpa [readingWord, insertWord] using knuthEquiv_readingWord_foldl_rowInsert u (T := []) (by simp)
    (by simpa using hu)

/-! ### Greene invariants -/

section Characterization

variable {α : Type*} [LinearOrder α] {m : ℕ}

/-- Any union of `k` increasing sets of positions has size at most `maxIncUnionLength w k`. -/
theorem card_biUnion_le_maxIncUnionLength (w : Fin m → α) {k : ℕ}
    (f : Fin k → Finset (Fin m)) (hf : ∀ j, StrictMonoOn w (f j : Set (Fin m))) :
    #(univ.biUnion f) ≤ maxIncUnionLength w k := by
  classical
  unfold maxIncUnionLength
  have hmem : univ.biUnion f ∈ (univ : Finset (Finset (Fin m))).filter fun s =>
      ∃ g : Fin k → Finset (Fin m), (∀ j, StrictMonoOn w (g j : Set (Fin m))) ∧
        s = univ.biUnion g :=
    mem_filter.2 ⟨mem_univ _, f, hf, rfl⟩
  convert Finset.le_sup (f := card) hmem

/-- `maxIncUnionLength w k` is at most any bound on the unions of `k` increasing sets. -/
theorem maxIncUnionLength_le_of_forall {w : Fin m → α} {k N : ℕ}
    (h : ∀ f : Fin k → Finset (Fin m), (∀ j, StrictMonoOn w (f j : Set (Fin m))) →
      #(univ.biUnion f) ≤ N) : maxIncUnionLength w k ≤ N := by
  classical
  unfold maxIncUnionLength
  refine Finset.sup_le fun s hs => ?_
  obtain ⟨f, hf, rfl⟩ := (mem_filter.1 hs).2
  exact h f hf

/-- The largest union of `k` increasing sets of positions is attained. -/
theorem exists_card_biUnion_eq_maxIncUnionLength (w : Fin m → α) (k : ℕ) :
    ∃ f : Fin k → Finset (Fin m), (∀ j, StrictMonoOn w (f j : Set (Fin m))) ∧
      #(univ.biUnion f) = maxIncUnionLength w k := by
  classical
  unfold maxIncUnionLength
  obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_sup
    ((univ : Finset (Finset (Fin m))).filter fun s =>
      ∃ f : Fin k → Finset (Fin m), (∀ j, StrictMonoOn w (f j : Set (Fin m))) ∧
        s = univ.biUnion f)
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun _ => ∅,
      fun _ => by simp [StrictMonoOn],
      by ext; simp⟩⟩ card
  obtain ⟨f, hf, rfl⟩ := (mem_filter.1 hs).2
  exact ⟨f, hf, by convert hseq.symm⟩

/-- `maxIncUnionLength` does not see a reindexing of the positions along an equality of
lengths. -/
theorem maxIncUnionLength_comp_cast {m' : ℕ} (h : m = m') (v : Fin m' → α) (k : ℕ) :
    maxIncUnionLength (v ∘ Fin.cast h) k = maxIncUnionLength v k := by
  subst h
  rfl

/-- The largest union of `k` increasing subsequences of a word is attained by `k` pairwise
disjoint increasing subsequences. -/
@[enumerative_combinatorics "lem_7_23_p387_union_length_disjoint"]
theorem exists_pairwiseDisjoint_sum_card_eq_maxIncUnionLength {α : Type*} [LinearOrder α]
    {m : ℕ} (w : Fin m → α) (k : ℕ) :
    ∃ f : Fin k → Finset (Fin m), (∀ j, StrictMonoOn w (f j : Set (Fin m))) ∧
      (Set.univ : Set (Fin k)).PairwiseDisjoint f ∧ ∑ j, #(f j) = maxIncUnionLength w k := by
  classical
  obtain ⟨f, hf, hcard⟩ := exists_card_biUnion_eq_maxIncUnionLength w k
  let g : Fin k → Finset (Fin m) := fun j => f j \ (univ.filter (· < j)).biUnion f
  have hgf : ∀ j, g j ⊆ f j := fun j => sdiff_subset
  have hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint g := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact disjoint_left.2 fun z hzi hzj =>
        (mem_sdiff.1 hzj).2 (mem_biUnion.2 ⟨i, by simpa using h, hgf i hzi⟩)
    · exact disjoint_left.2 fun z hzi hzj =>
        (mem_sdiff.1 hzi).2 (mem_biUnion.2 ⟨j, by simpa using h, hgf j hzj⟩)
  have hunion : univ.biUnion f ⊆ univ.biUnion g := by
    intro z hz
    obtain ⟨l, -, hl⟩ := mem_biUnion.1 hz
    have hne : (univ.filter fun i => z ∈ f i).Nonempty := ⟨l, by simp [hl]⟩
    have hl0 : z ∈ f ((univ.filter fun i => z ∈ f i).min' hne) := (mem_filter.1 (min'_mem _ hne)).2
    refine mem_biUnion.2 ⟨_, mem_univ _, mem_sdiff.2 ⟨hl0, fun h => ?_⟩⟩
    obtain ⟨i, hi, hzi⟩ := mem_biUnion.1 h
    exact absurd (mem_filter.1 hi).2 (not_lt.2 (min'_le _ i (mem_filter.2 ⟨mem_univ _, hzi⟩)))
  have hg : ∀ j, StrictMonoOn w (g j : Set (Fin m)) := fun j => (hf j).mono (coe_subset.2 (hgf j))
  refine ⟨g, hg, hdisj, le_antisymm ?_ ?_⟩
  · rw [← card_biUnion fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij]
    exact card_biUnion_le_maxIncUnionLength w g hg
  · rw [← card_biUnion fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij, ← hcard]
    exact card_le_card hunion

/-- The swap of two adjacent positions `p`, `q = p + 1` reflects the order of any two positions
other than `q`, `p` in this order. -/
theorem lt_of_swap_lt_swap {p q s t : Fin m} (hpq : (q : ℕ) = p + 1)
    (hts : ¬(s = q ∧ t = p)) (h : Equiv.swap p q s < Equiv.swap p q t) : s < t := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h
  simp only [Fin.lt_def, Fin.ext_iff, not_and] at h hts ⊢
  split_ifs at h <;> omega

/-- Swapping two adjacent positions `p`, `q = p + 1`: if `v` is `u` with the letters at `p` and
`q` exchanged, then a set of positions on which `u` increases and which does not contain both
`p` and `q` is carried by the swap to a set of positions on which `v` increases. -/
@[enumerative_combinatorics "lem_7_23_p387_swap_strictMonoOn"]
theorem strictMonoOn_map_swap {α : Type*} [LinearOrder α] {m : ℕ} {u v : Fin m → α}
    {p q : Fin m} (hpq : (q : ℕ) = p + 1) (huv : ∀ t, v (Equiv.swap p q t) = u t)
    {P : Finset (Fin m)} (hP : StrictMonoOn u (P : Set (Fin m))) (hnot : ¬(p ∈ P ∧ q ∈ P)) :
    StrictMonoOn v (P.map (Equiv.swap p q).toEmbedding : Set (Fin m)) := by
  intro x hx y hy hxy
  simp only [coe_map, Equiv.coe_toEmbedding, Set.mem_image, mem_coe] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  rw [huv, huv]
  refine hP hs ht (lt_of_swap_lt_swap hpq ?_ hxy)
  rintro ⟨rfl, rfl⟩
  exact hnot ⟨ht, hs⟩

/-- A family of increasing sets of positions of `u`, none containing both of two adjacent
positions `p`, `q`, gives through the swap a family of increasing sets of `v` with a union of
the same size. -/
theorem card_biUnion_le_maxIncUnionLength_of_swap {u v : Fin m → α} {p q : Fin m}
    (hpq : (q : ℕ) = p + 1) (huv : ∀ t, v (Equiv.swap p q t) = u t) {k : ℕ}
    (g : Fin k → Finset (Fin m)) (hg : ∀ j, StrictMonoOn u (g j : Set (Fin m)))
    (hnot : ∀ j, ¬(p ∈ g j ∧ q ∈ g j)) :
    #(univ.biUnion g) ≤ maxIncUnionLength v k := by
  classical
  have := card_biUnion_le_maxIncUnionLength v (fun j => (g j).map (Equiv.swap p q).toEmbedding)
    fun j => strictMonoOn_map_swap hpq huv (hg j) (hnot j)
  have hmap : (univ.biUnion fun j => (g j).map (Equiv.swap p q).toEmbedding) =
      (univ.biUnion g).map (Equiv.swap p q).toEmbedding := by
    ext z
    simp
  rwa [hmap, card_map] at this

/-- Gluing two increasing sets of positions, the first lying entirely before and below the
second. -/
theorem strictMonoOn_union_of_forall {u : Fin m → α} {A B : Finset (Fin m)}
    (hA : StrictMonoOn u (A : Set (Fin m))) (hB : StrictMonoOn u (B : Set (Fin m)))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b ∧ u a < u b) :
    StrictMonoOn u ((A ∪ B : Finset (Fin m)) : Set (Fin m)) := by
  intro x hx y hy hxy
  simp only [coe_union, Set.mem_union, mem_coe] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hA hx hy hxy
  · exact (hAB x hx y hy).2
  · exact absurd hxy (not_lt.2 (hAB y hy x hx).1.le)
  · exact hB hx hy hxy

/-- Replacing, in one set of a family, a position `p` by a position `r` lying in none of the
sets does not shrink the union. -/
theorem card_biUnion_le_card_biUnion_update_insert_erase {k : ℕ} (f : Fin k → Finset (Fin m))
    (j : Fin k) {p r : Fin m} (hp : p ∈ f j) (hr : ∀ i, r ∉ f i) :
    #(univ.biUnion f) ≤ #(univ.biUnion (Function.update f j (insert r ((f j).erase p)))) := by
  classical
  have hpU : p ∈ univ.biUnion f := mem_biUnion.2 ⟨j, mem_univ _, hp⟩
  have hrU : r ∉ (univ.biUnion f).erase p := fun h => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (mem_of_mem_erase h)
    exact hr i hi
  have hsub : insert r ((univ.biUnion f).erase p) ⊆
      univ.biUnion (Function.update f j (insert r ((f j).erase p))) := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_biUnion.2 ⟨j, mem_univ _, by simp⟩
    · obtain ⟨hzp, hz⟩ := mem_erase.1 hz
      obtain ⟨l, -, hl⟩ := mem_biUnion.1 hz
      refine mem_biUnion.2 ⟨l, mem_univ _, ?_⟩
      by_cases hlj : l = j
      · subst hlj
        simp [hzp, hl]
      · rwa [Function.update_of_ne hlj]
  calc #(univ.biUnion f) = #(insert r ((univ.biUnion f).erase p)) := by
        rw [card_insert_of_notMem hrU, card_erase_add_one hpU]
    _ ≤ _ := card_le_card hsub

end Characterization

section Knuth

variable {α : Type*} [LinearOrder α] {m : ℕ}

/-- A property holding at `j` for `S`, at `i` for `T` and elsewhere for `f` holds everywhere
for `f` updated to `S` at `j` and then to `T` at `i`. -/
theorem forall_update_update {ι β : Type*} [DecidableEq ι] {P : ι → β → Prop} (f : ι → β)
    {i j : ι} (hij : i ≠ j) {S T : β} (hS : P j S) (hT : P i T)
    (hf : ∀ l, l ≠ i → l ≠ j → P l (f l)) :
    ∀ l, P l (Function.update (Function.update f j S) i T l) := by
  intro l
  by_cases hli : l = i
  · subst hli
    simpa using hT
  by_cases hlj : l = j
  · subst hlj
    simpa [Function.update_of_ne hli] using hS
  simpa [Function.update_of_ne hli, Function.update_of_ne hlj] using hf l hli hlj

/-- Overwriting `f j` by `S` and then `f i` by `T` keeps the union, as long as `S ∪ T` covers
`f i ∪ f j`. -/
theorem biUnion_subset_biUnion_update_update {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (f : ι → Finset β) {i j : ι} (hij : i ≠ j) {S T : Finset β}
    (h : f i ∪ f j ⊆ S ∪ T) :
    univ.biUnion f ⊆ univ.biUnion (Function.update (Function.update f j S) i T) := by
  intro z hz
  obtain ⟨l, -, hl⟩ := mem_biUnion.1 hz
  simp only [mem_biUnion, mem_univ, true_and]
  by_cases hli : l = i
  · subst hli
    rcases mem_union.1 (h (mem_union_left _ hl)) with hS | hT
    · exact ⟨j, by simpa [Function.update_of_ne hij.symm] using hS⟩
    · exact ⟨l, by simpa using hT⟩
  by_cases hlj : l = j
  · subst hlj
    rcases mem_union.1 (h (mem_union_right _ hl)) with hS | hT
    · exact ⟨l, by simpa [Function.update_of_ne hli] using hS⟩
    · exact ⟨i, by simpa using hT⟩
  exact ⟨l, by simpa [Function.update_of_ne hli, Function.update_of_ne hlj] using hl⟩

/-- Reduction for a Knuth relation exchanging two adjacent positions `p`, `q = p + 1`: it
suffices to rearrange every family of pairwise disjoint increasing sets of positions of `u` into
one with at least as large a union, no set of which contains both `p` and `q`. -/
theorem maxIncUnionLength_le_of_swap_of_forall {u v : Fin m → α} {p q : Fin m}
    (hpq : (q : ℕ) = p + 1) (huv : ∀ t, v (Equiv.swap p q t) = u t) (k : ℕ)
    (H : ∀ f : Fin k → Finset (Fin m), (∀ j, StrictMonoOn u (f j : Set (Fin m))) →
      (∀ i j, i ≠ j → Disjoint (f i) (f j)) →
      ∃ g : Fin k → Finset (Fin m), (∀ j, StrictMonoOn u (g j : Set (Fin m))) ∧
        (∀ j, ¬(p ∈ g j ∧ q ∈ g j)) ∧ #(univ.biUnion f) ≤ #(univ.biUnion g)) :
    maxIncUnionLength u k ≤ maxIncUnionLength v k := by
  classical
  obtain ⟨f, hf, hdisj, hsum⟩ := exists_pairwiseDisjoint_sum_card_eq_maxIncUnionLength u k
  have hdisj' : ∀ i j, i ≠ j → Disjoint (f i) (f j) := fun i j hij =>
    hdisj (Set.mem_univ i) (Set.mem_univ j) hij
  rw [← hsum, ← card_biUnion fun i _ j _ hij => hdisj' i j hij]
  obtain ⟨g, hg, hnot, hle⟩ := H f hf hdisj'
  exact hle.trans (card_biUnion_le_maxIncUnionLength_of_swap hpq huv g hg hnot)

/-- The first Knuth relation, `b a c` with `a < b < c` at `p₀, p₁, p₂`, when `p₀` lies in a set
`f i` and `p₁`, `p₂` in another set `f j`: exchanging the tails of `f i` and `f j` separates
`p₁` from `p₂` without shrinking the union. -/
theorem exists_update_update_of_bac {u : Fin m → α} {p0 p1 p2 : Fin m}
    (h01 : (p1 : ℕ) = p0 + 1) (h12 : (p2 : ℕ) = p1 + 1) (hab : u p1 < u p0) (hbc : u p0 < u p2)
    {k : ℕ} {f : Fin k → Finset (Fin m)} (hf : ∀ j, StrictMonoOn u (f j : Set (Fin m)))
    {i j : Fin k} (hi0 : p0 ∈ f i) (hj1 : p1 ∈ f j) (hj2 : p2 ∈ f j)
    (hp1 : ∀ l, l ≠ j → p1 ∉ f l) (hp2 : ∀ l, l ≠ j → p2 ∉ f l) :
    ∃ g : Fin k → Finset (Fin m), (∀ j, StrictMonoOn u (g j : Set (Fin m))) ∧
      (∀ j, ¬(p1 ∈ g j ∧ p2 ∈ g j)) ∧ #(univ.biUnion f) ≤ #(univ.biUnion g) := by
  classical
  have h01' : p0 < p1 := Fin.lt_def.2 (by omega)
  have h12' : p1 < p2 := Fin.lt_def.2 (by omega)
  have hij : i ≠ j := by
    rintro rfl
    exact lt_asymm hab (hf i hi0 hj1 h01')
  let S' := (f j).filter (· ≤ p1) ∪ (f i).filter (p2 < ·)
  let T' := (f i).filter (· ≤ p0) ∪ (f j).filter (p1 < ·)
  have hS' : StrictMonoOn u (S' : Set (Fin m)) := by
    refine strictMonoOn_union_of_forall ((hf j).mono (coe_subset.2 (filter_subset _ _)))
      ((hf i).mono (coe_subset.2 (filter_subset _ _))) fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    exact ⟨ha.2.trans_lt (h12'.trans hb.2), ((hf j).monotoneOn ha.1 hj1 ha.2).trans_lt
      (hab.trans (hf i hi0 hb.1 (h01'.trans (h12'.trans hb.2))))⟩
  have hT' : StrictMonoOn u (T' : Set (Fin m)) := by
    refine strictMonoOn_union_of_forall ((hf i).mono (coe_subset.2 (filter_subset _ _)))
      ((hf j).mono (coe_subset.2 (filter_subset _ _))) fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    have hb2 : p2 ≤ b := Fin.le_def.2 (by have := Fin.lt_def.1 hb.2; omega)
    exact ⟨ha.2.trans_lt (h01'.trans hb.2), ((hf i).monotoneOn ha.1 hi0 ha.2).trans_lt
      (hbc.trans_le ((hf j).monotoneOn hj2 hb.1 hb2))⟩
  refine ⟨Function.update (Function.update f j S') i T',
    forall_update_update (P := fun _ (s : Finset (Fin m)) => StrictMonoOn u (s : Set _))
    f hij hS' hT' fun l _ _ => hf l, ?_,
    card_le_card (biUnion_subset_biUnion_update_update f hij fun z hz => ?_)⟩
  · refine forall_update_update (P := fun _ (s : Finset (Fin m)) => ¬(p1 ∈ s ∧ p2 ∈ s)) f hij
      ?_ ?_ fun l _ hlj h => hp1 l hlj h.1
    · rintro ⟨-, h⟩
      simp only [S', mem_union, mem_filter] at h
      exact h.elim (fun h => absurd h.2 (not_le.2 h12')) fun h => lt_irrefl _ h.2
    · rintro ⟨h, -⟩
      simp only [T', mem_union, mem_filter, lt_irrefl, and_false, or_false] at h
      exact absurd h.2 (not_le.2 h01')
  · rcases mem_union.1 hz with hl | hl
    · have hz1 : z ≠ p1 := fun h => hp1 i hij (h ▸ hl)
      have hz2 : z ≠ p2 := fun h => hp2 i hij (h ▸ hl)
      by_cases hz0 : z ≤ p0
      · exact mem_union_right _ (by simp [T', hl, hz0])
      · have : p2 < z := by
          simp only [Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff, not_le] at hz0 hz1 hz2 ⊢
          omega
        exact mem_union_left _ (by simp [S', hl, this])
    · by_cases hz1 : z ≤ p1
      · exact mem_union_left _ (by simp [S', hl, hz1])
      · exact mem_union_right _ (by simp [T', hl, not_le.1 hz1])

/-- The first Knuth relation, `b a c` with `a < b < c` at `p₀, p₁, p₂`, when `p₀` lies in no set
of the family and `p₁`, `p₂` lie in `f j`: replacing `p₁` by `p₀` in `f j` separates `p₁` from
`p₂` without shrinking the union. -/
theorem exists_update_insert_erase_of_bac {u : Fin m → α} {p0 p1 p2 : Fin m}
    (h01 : (p1 : ℕ) = p0 + 1) (h12 : (p2 : ℕ) = p1 + 1) (hab : u p1 < u p0) (hbc : u p0 < u p2)
    {k : ℕ} {f : Fin k → Finset (Fin m)} (hf : ∀ j, StrictMonoOn u (f j : Set (Fin m)))
    {j : Fin k} (hj1 : p1 ∈ f j) (hj2 : p2 ∈ f j) (hp1 : ∀ l, l ≠ j → p1 ∉ f l)
    (hp0 : ∀ i, p0 ∉ f i) :
    ∃ g : Fin k → Finset (Fin m), (∀ j, StrictMonoOn u (g j : Set (Fin m))) ∧
      (∀ j, ¬(p1 ∈ g j ∧ p2 ∈ g j)) ∧ #(univ.biUnion f) ≤ #(univ.biUnion g) := by
  classical
  have h01' : p0 < p1 := Fin.lt_def.2 (by omega)
  refine ⟨Function.update f j (insert p0 ((f j).erase p1)), fun l => ?_, fun l => ?_,
    card_biUnion_le_card_biUnion_update_insert_erase f j hj1 hp0⟩
  · by_cases hlj : l = j
    · rw [hlj, Function.update_self]
      intro x hx y hy hxy
      simp only [coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_sdiff, mem_coe,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | ⟨hx, hx1⟩ <;> rcases hy with rfl | ⟨hy, hy1⟩
      · exact absurd hxy (lt_irrefl _)
      · have : p2 ≤ y := Fin.le_def.2 (by
          simp only [Fin.lt_def, Fin.ext_iff] at hxy hy1
          omega)
        exact hbc.trans_le ((hf j).monotoneOn hj2 hy this)
      · exact (hf j hx hj1 (hxy.trans h01')).trans hab
      · exact hf j hx hy hxy
    · rw [Function.update_of_ne hlj]
      exact hf l
  · by_cases hlj : l = j
    · rw [hlj, Function.update_self]
      rintro ⟨h, -⟩
      simp only [mem_insert, mem_erase, ne_eq, not_true_eq_false, false_and, or_false] at h
      exact absurd h (ne_of_gt h01')
    · rw [Function.update_of_ne hlj]
      exact fun h => hp1 l hlj h.1

/-- The first Knuth relation, hard direction, on positions: if at three consecutive positions
`p₀, p₁, p₂` the word `u` reads `b a c` with `a < b < c`, and `v` is `u` with the letters at `p₁`
and `p₂` exchanged, then `maxIncUnionLength u k ≤ maxIncUnionLength v k`. -/
theorem maxIncUnionLength_le_of_bac {u v : Fin m → α} {p0 p1 p2 : Fin m}
    (h01 : (p1 : ℕ) = p0 + 1) (h12 : (p2 : ℕ) = p1 + 1) (hab : u p1 < u p0) (hbc : u p0 < u p2)
    (huv : ∀ t, v (Equiv.swap p1 p2 t) = u t) (k : ℕ) :
    maxIncUnionLength u k ≤ maxIncUnionLength v k := by
  refine maxIncUnionLength_le_of_swap_of_forall h12 huv k fun f hf hdisj => ?_
  by_cases hboth : ∃ j, p1 ∈ f j ∧ p2 ∈ f j
  swap
  · exact ⟨f, hf, fun j h => hboth ⟨j, h⟩, le_rfl⟩
  obtain ⟨j, hj1, hj2⟩ := hboth
  have hp1 : ∀ l, l ≠ j → p1 ∉ f l := fun l hl h => disjoint_left.1 (hdisj l j hl) h hj1
  have hp2 : ∀ l, l ≠ j → p2 ∉ f l := fun l hl h => disjoint_left.1 (hdisj l j hl) h hj2
  by_cases hpiv : ∃ i, p0 ∈ f i
  · obtain ⟨i, hi0⟩ := hpiv
    exact exists_update_update_of_bac h01 h12 hab hbc hf hi0 hj1 hj2 hp1 hp2
  · push Not at hpiv
    exact exists_update_insert_erase_of_bac h01 h12 hab hbc hf hj1 hj2 hp1 hpiv

/-- The second Knuth relation, `a c b` with `a < b < c` at `p₀, p₁, p₂`, when `p₂` lies in a set
`f i` and `p₀`, `p₁` in another set `f j`: exchanging the tails of `f i` and `f j` separates
`p₀` from `p₁` without shrinking the union. -/
theorem exists_update_update_of_acb {u : Fin m → α} {p0 p1 p2 : Fin m}
    (h01 : (p1 : ℕ) = p0 + 1) (h12 : (p2 : ℕ) = p1 + 1) (hab : u p0 < u p2) (hbc : u p2 < u p1)
    {k : ℕ} {f : Fin k → Finset (Fin m)} (hf : ∀ j, StrictMonoOn u (f j : Set (Fin m)))
    {i j : Fin k} (hi2 : p2 ∈ f i) (hj0 : p0 ∈ f j) (hj1 : p1 ∈ f j)
    (hp0 : ∀ l, l ≠ j → p0 ∉ f l) (hp1 : ∀ l, l ≠ j → p1 ∉ f l) :
    ∃ g : Fin k → Finset (Fin m), (∀ j, StrictMonoOn u (g j : Set (Fin m))) ∧
      (∀ j, ¬(p0 ∈ g j ∧ p1 ∈ g j)) ∧ #(univ.biUnion f) ≤ #(univ.biUnion g) := by
  classical
  have h01' : p0 < p1 := Fin.lt_def.2 (by omega)
  have h12' : p1 < p2 := Fin.lt_def.2 (by omega)
  have hij : i ≠ j := by
    rintro rfl
    exact lt_asymm hbc (hf i hj1 hi2 h12')
  let S' := (f j).filter (· ≤ p0) ∪ (f i).filter (p1 < ·)
  let T' := (f i).filter (· < p0) ∪ (f j).filter (p0 < ·)
  have hS' : StrictMonoOn u (S' : Set (Fin m)) := by
    refine strictMonoOn_union_of_forall ((hf j).mono (coe_subset.2 (filter_subset _ _)))
      ((hf i).mono (coe_subset.2 (filter_subset _ _))) fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    have hb2 : p2 ≤ b := Fin.le_def.2 (by have := Fin.lt_def.1 hb.2; omega)
    exact ⟨ha.2.trans_lt (h01'.trans hb.2), ((hf j).monotoneOn ha.1 hj0 ha.2).trans_lt
      (hab.trans_le ((hf i).monotoneOn hi2 hb.1 hb2))⟩
  have hT' : StrictMonoOn u (T' : Set (Fin m)) := by
    refine strictMonoOn_union_of_forall ((hf i).mono (coe_subset.2 (filter_subset _ _)))
      ((hf j).mono (coe_subset.2 (filter_subset _ _))) fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    have hb1 : p1 ≤ b := Fin.le_def.2 (by have := Fin.lt_def.1 hb.2; omega)
    exact ⟨ha.2.trans hb.2, (hf i ha.1 hi2 (ha.2.trans (h01'.trans h12'))).trans
      (hbc.trans_le ((hf j).monotoneOn hj1 hb.1 hb1))⟩
  refine ⟨Function.update (Function.update f j S') i T',
    forall_update_update (P := fun _ (s : Finset (Fin m)) => StrictMonoOn u (s : Set _))
    f hij hS' hT' fun l _ _ => hf l, ?_,
    card_le_card (biUnion_subset_biUnion_update_update f hij fun z hz => ?_)⟩
  · refine forall_update_update (P := fun _ (s : Finset (Fin m)) => ¬(p0 ∈ s ∧ p1 ∈ s)) f hij
      ?_ ?_ fun l _ hlj h => hp0 l hlj h.1
    · rintro ⟨-, h⟩
      simp only [S', mem_union, mem_filter, lt_irrefl, and_false, or_false] at h
      exact absurd h.2 (not_le.2 h01')
    · rintro ⟨h, -⟩
      simp only [T', mem_union, mem_filter, lt_irrefl, and_false, or_false] at h
  · rcases mem_union.1 hz with hl | hl
    · have hz0 : z ≠ p0 := fun h => hp0 i hij (h ▸ hl)
      have hz1 : z ≠ p1 := fun h => hp1 i hij (h ▸ hl)
      by_cases hz : z < p0
      · exact mem_union_right _ (by simp [T', hl, hz])
      · have : p1 < z := by
          simp only [Fin.lt_def, ne_eq, Fin.ext_iff, not_lt] at hz hz0 hz1 ⊢
          omega
        exact mem_union_left _ (by simp [S', hl, this])
    · by_cases hz0 : z ≤ p0
      · exact mem_union_left _ (by simp [S', hl, hz0])
      · exact mem_union_right _ (by simp [T', hl, not_le.1 hz0])

/-- The second Knuth relation, `a c b` with `a < b < c` at `p₀, p₁, p₂`, when `p₂` lies in no set
of the family and `p₀`, `p₁` lie in `f j`: replacing `p₁` by `p₂` in `f j` separates `p₀` from
`p₁` without shrinking the union. -/
theorem exists_update_insert_erase_of_acb {u : Fin m → α} {p0 p1 p2 : Fin m}
    (h01 : (p1 : ℕ) = p0 + 1) (h12 : (p2 : ℕ) = p1 + 1) (hab : u p0 < u p2) (hbc : u p2 < u p1)
    {k : ℕ} {f : Fin k → Finset (Fin m)} (hf : ∀ j, StrictMonoOn u (f j : Set (Fin m)))
    {j : Fin k} (hj0 : p0 ∈ f j) (hj1 : p1 ∈ f j) (hp1 : ∀ l, l ≠ j → p1 ∉ f l)
    (hp2 : ∀ i, p2 ∉ f i) :
    ∃ g : Fin k → Finset (Fin m), (∀ j, StrictMonoOn u (g j : Set (Fin m))) ∧
      (∀ j, ¬(p0 ∈ g j ∧ p1 ∈ g j)) ∧ #(univ.biUnion f) ≤ #(univ.biUnion g) := by
  classical
  have h12' : p1 < p2 := Fin.lt_def.2 (by omega)
  refine ⟨Function.update f j (insert p2 ((f j).erase p1)), fun l => ?_, fun l => ?_,
    card_biUnion_le_card_biUnion_update_insert_erase f j hj1 hp2⟩
  · by_cases hlj : l = j
    · rw [hlj, Function.update_self]
      intro x hx y hy hxy
      simp only [coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_sdiff, mem_coe,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | ⟨hx, hx1⟩ <;> rcases hy with rfl | ⟨hy, hy1⟩
      · exact absurd hxy (lt_irrefl _)
      · exact hbc.trans (hf j hj1 hy (h12'.trans hxy))
      · have : x ≤ p0 := Fin.le_def.2 (by
          simp only [Fin.lt_def, Fin.ext_iff] at hxy hx1
          omega)
        exact ((hf j).monotoneOn hx hj0 this).trans_lt hab
      · exact hf j hx hy hxy
    · rw [Function.update_of_ne hlj]
      exact hf l
  · by_cases hlj : l = j
    · rw [hlj, Function.update_self]
      rintro ⟨-, h⟩
      simp only [mem_insert, mem_erase, ne_eq, not_true_eq_false, false_and, or_false] at h
      exact absurd h (ne_of_lt h12')
    · rw [Function.update_of_ne hlj]
      exact fun h => hp1 l hlj h.2

/-- The second Knuth relation, hard direction, on positions: if at three consecutive positions
`p₀, p₁, p₂` the word `u` reads `a c b` with `a < b < c`, and `v` is `u` with the letters at `p₀`
and `p₁` exchanged, then `maxIncUnionLength u k ≤ maxIncUnionLength v k`. -/
theorem maxIncUnionLength_le_of_acb {u v : Fin m → α} {p0 p1 p2 : Fin m}
    (h01 : (p1 : ℕ) = p0 + 1) (h12 : (p2 : ℕ) = p1 + 1) (hab : u p0 < u p2) (hbc : u p2 < u p1)
    (huv : ∀ t, v (Equiv.swap p0 p1 t) = u t) (k : ℕ) :
    maxIncUnionLength u k ≤ maxIncUnionLength v k := by
  refine maxIncUnionLength_le_of_swap_of_forall h01 huv k fun f hf hdisj => ?_
  by_cases hboth : ∃ j, p0 ∈ f j ∧ p1 ∈ f j
  swap
  · exact ⟨f, hf, fun j h => hboth ⟨j, h⟩, le_rfl⟩
  obtain ⟨j, hj0, hj1⟩ := hboth
  have hp0 : ∀ l, l ≠ j → p0 ∉ f l := fun l hl h => disjoint_left.1 (hdisj l j hl) h hj0
  have hp1 : ∀ l, l ≠ j → p1 ∉ f l := fun l hl h => disjoint_left.1 (hdisj l j hl) h hj1
  by_cases hpiv : ∃ i, p2 ∈ f i
  · obtain ⟨i, hi2⟩ := hpiv
    exact exists_update_update_of_acb h01 h12 hab hbc hf hi2 hj0 hj1 hp0 hp1
  · push Not at hpiv
    exact exists_update_insert_erase_of_acb h01 h12 hab hbc hf hj0 hj1 hp1 hpiv

end Knuth

section Lists

/-- Two words `x M y` and `x M' y` with `M`, `M'` of the same length agree at every position
whose letter does not come from `M` or `M'`, or where `M` and `M'` agree. -/
theorem getElem_append_append_eq_of_forall (x M M' y : List ℕ) (hM : M.length = M'.length)
    (i : ℕ) (h1 : i < (x ++ M ++ y).length) (h2 : i < (x ++ M' ++ y).length)
    (hmid : ∀ j (hj : j < M.length) (hj' : j < M'.length), x.length + j = i → M[j] = M'[j]) :
    (x ++ M ++ y)[i] = (x ++ M' ++ y)[i] := by
  simp only [List.append_assoc, List.getElem_append]
  by_cases hi : i < x.length
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    by_cases hi' : i - x.length < M.length
    · have hi'' : i - x.length < M'.length := hM ▸ hi'
      simp only [hi', hi'', ↓reduceDIte]
      exact hmid _ hi' hi'' (by omega)
    · have hi'' : ¬i - x.length < M'.length := hM ▸ hi'
      simp only [hi'', ↓reduceDIte, hM]

/-- The letter of `x M y` at position `|x| + j` is the letter of `M` at position `j`. -/
theorem getElem_append_append_length_add (x M y : List ℕ) (j : ℕ) (hj : j < M.length)
    (h : x.length + j < (x ++ M ++ y).length) : (x ++ M ++ y)[x.length + j] = M[j] := by
  simp [List.append_assoc, hj]

/-- A word `L'` obtained from `L` by exchanging the letters at two positions `p`, `q`, read on the
positions of `L`, composed with the transposition of `p` and `q`, is `L`. -/
theorem get_cast_swap_eq {L L' : List ℕ} (hlen : L.length = L'.length) (p q : Fin L.length)
    (hp : ∀ h, L'[(p : ℕ)]'h = L[(q : ℕ)]) (hq : ∀ h, L'[(q : ℕ)]'h = L[(p : ℕ)])
    (hrest : ∀ i (h1 : i < L.length) (h2 : i < L'.length), i ≠ p → i ≠ q → L[i] = L'[i])
    (t : Fin L.length) : (L'.get ∘ Fin.cast hlen) (Equiv.swap p q t) = L.get t := by
  simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_cast]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    exact hq _
  · subst h2
    exact hp _
  · exact (hrest _ _ _ (fun h => h1 (Fin.ext h)) fun h => h2 (Fin.ext h)).symm

/-- Turning an adjacent descent `c a` (`a < c`) of a word into the ascent `a c` does not
decrease the largest size of a union of `k` increasing subsequences. -/
@[enumerative_combinatorics "lem_7_23_p387_union_length_swap_le"]
theorem maxIncUnionLength_le_of_swap (x y : List ℕ) {a c : ℕ} (hac : a < c) (k : ℕ) :
    maxIncUnionLength (x ++ [c, a] ++ y).get k ≤ maxIncUnionLength (x ++ [a, c] ++ y).get k := by
  classical
  have hlen : (x ++ [c, a] ++ y).length = (x ++ [a, c] ++ y).length := by simp
  rw [← maxIncUnionLength_comp_cast hlen]
  obtain ⟨f, hf, hcard⟩ := exists_card_biUnion_eq_maxIncUnionLength (x ++ [c, a] ++ y).get k
  rw [← hcard]
  have hp : x.length < (x ++ [c, a] ++ y).length := by simp
  have hq : x.length + 1 < (x ++ [c, a] ++ y).length := by simp
  refine card_biUnion_le_maxIncUnionLength_of_swap (p := ⟨x.length, hp⟩)
    (q := ⟨x.length + 1, hq⟩) rfl (get_cast_swap_eq hlen _ _ ?_ ?_ ?_) f hf ?_
  · intro h
    simp
  · intro h
    simp
  · intro i h1 h2 hi1 hi2
    refine getElem_append_append_eq_of_forall x [c, a] [a, c] y rfl i h1 h2 fun j hj _ hji => ?_
    simp only [List.length_cons, List.length_nil] at hj
    simp only [ne_eq] at hi1 hi2
    omega
  · rintro j ⟨hjp, hjq⟩
    have := hf j hjp hjq (Fin.lt_def.2 (by simp))
    have e0 : (x ++ [c, a] ++ y)[x.length] = c := by simp
    have e1 : (x ++ [c, a] ++ y)[x.length + 1] = a :=
      getElem_append_append_length_add x [c, a] y 1 (by simp) hq
    simp only [List.get_eq_getElem, e0, e1] at this
    omega

/-- The first Knuth relation, hard direction: for `a < b < c`, replacing the factor `b a c` by
`b c a` does not decrease the largest size of a union of `k` increasing subsequences. -/
@[enumerative_combinatorics "lem_7_23_p387_union_length_knuth_bac_le"]
theorem maxIncUnionLength_knuth_bac_le (x y : List ℕ) {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (k : ℕ) :
    maxIncUnionLength (x ++ [b, a, c] ++ y).get k ≤
      maxIncUnionLength (x ++ [b, c, a] ++ y).get k := by
  have hlen : (x ++ [b, a, c] ++ y).length = (x ++ [b, c, a] ++ y).length := by simp
  rw [← maxIncUnionLength_comp_cast hlen]
  have h0 : x.length < (x ++ [b, a, c] ++ y).length := by simp
  have h1 : x.length + 1 < (x ++ [b, a, c] ++ y).length := by simp
  have h2 : x.length + 2 < (x ++ [b, a, c] ++ y).length := by simp
  have e0 : (x ++ [b, a, c] ++ y)[x.length] = b := by simp
  have e1 : (x ++ [b, a, c] ++ y)[x.length + 1] = a :=
    getElem_append_append_length_add x [b, a, c] y 1 (by simp) h1
  have e2 : (x ++ [b, a, c] ++ y)[x.length + 2] = c :=
    getElem_append_append_length_add x [b, a, c] y 2 (by simp) h2
  refine maxIncUnionLength_le_of_bac (p0 := ⟨x.length, h0⟩) (p1 := ⟨x.length + 1, h1⟩)
    (p2 := ⟨x.length + 2, h2⟩) rfl rfl ?_ ?_ (get_cast_swap_eq hlen _ _ ?_ ?_ ?_) k
  · simpa only [List.get_eq_getElem, e0, e1] using hab
  · simpa only [List.get_eq_getElem, e0, e2] using hbc
  · intro h
    exact (getElem_append_append_length_add x [b, c, a] y 1 (by simp) h).trans e2.symm
  · intro h
    exact (getElem_append_append_length_add x [b, c, a] y 2 (by simp) h).trans e1.symm
  · intro i hi1 hi2 hne1 hne2
    refine getElem_append_append_eq_of_forall x [b, a, c] [b, c, a] y rfl i hi1 hi2
      fun j hj _ hji => ?_
    simp only [List.length_cons, List.length_nil] at hj
    simp only [ne_eq] at hne1 hne2
    obtain rfl : j = 0 := by omega
    rfl

/-- The second Knuth relation, hard direction: for `a < b < c`, replacing the factor `a c b` by
`c a b` does not decrease the largest size of a union of `k` increasing subsequences. -/
@[enumerative_combinatorics "lem_7_23_p387_union_length_knuth_acb_le"]
theorem maxIncUnionLength_knuth_acb_le (x y : List ℕ) {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (k : ℕ) :
    maxIncUnionLength (x ++ [a, c, b] ++ y).get k ≤
      maxIncUnionLength (x ++ [c, a, b] ++ y).get k := by
  have hlen : (x ++ [a, c, b] ++ y).length = (x ++ [c, a, b] ++ y).length := by simp
  rw [← maxIncUnionLength_comp_cast hlen]
  have h0 : x.length < (x ++ [a, c, b] ++ y).length := by simp
  have h1 : x.length + 1 < (x ++ [a, c, b] ++ y).length := by simp
  have h2 : x.length + 2 < (x ++ [a, c, b] ++ y).length := by simp
  have e0 : (x ++ [a, c, b] ++ y)[x.length] = a := by simp
  have e1 : (x ++ [a, c, b] ++ y)[x.length + 1] = c :=
    getElem_append_append_length_add x [a, c, b] y 1 (by simp) h1
  have e2 : (x ++ [a, c, b] ++ y)[x.length + 2] = b :=
    getElem_append_append_length_add x [a, c, b] y 2 (by simp) h2
  refine maxIncUnionLength_le_of_acb (p0 := ⟨x.length, h0⟩) (p1 := ⟨x.length + 1, h1⟩)
    (p2 := ⟨x.length + 2, h2⟩) rfl rfl ?_ ?_ (get_cast_swap_eq hlen _ _ ?_ ?_ ?_) k
  · simpa only [List.get_eq_getElem, e0, e2] using hab
  · simpa only [List.get_eq_getElem, e1, e2] using hbc
  · intro h
    refine Eq.trans ?_ e1.symm
    simp
  · intro h
    exact (getElem_append_append_length_add x [c, a, b] y 1 (by simp) h).trans e0.symm
  · intro i hi1 hi2 hne1 hne2
    refine getElem_append_append_eq_of_forall x [a, c, b] [c, a, b] y rfl i hi1 hi2
      fun j hj _ hji => ?_
    simp only [List.length_cons, List.length_nil] at hj
    simp only [ne_eq] at hne1 hne2
    obtain rfl : j = 2 := by omega
    rfl

/-- Knuth equivalent words have the same Greene invariants: the same largest size of a union of
`k` increasing subsequences, for every `k`. -/
@[enumerative_combinatorics "lem_7_23_p387_knuth_equiv_union_length"]
theorem KnuthEquiv.maxIncUnionLength_eq {u v : List ℕ} (h : KnuthEquiv u v) (k : ℕ) :
    maxIncUnionLength u.get k = maxIncUnionLength v.get k := by
  unfold KnuthEquiv at h
  induction h with
  | rel u v huv =>
    obtain ⟨x, y, a, b, c, hab, hbc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv
    · refine le_antisymm ?_ (maxIncUnionLength_knuth_bac_le x y hab hbc k)
      rw [show x ++ [b, c, a] ++ y = x ++ [b] ++ [c, a] ++ y by simp,
        show x ++ [b, a, c] ++ y = x ++ [b] ++ [a, c] ++ y by simp]
      exact maxIncUnionLength_le_of_swap (x ++ [b]) y (hab.trans hbc) k
    · refine le_antisymm (maxIncUnionLength_knuth_acb_le x y hab hbc k) ?_
      rw [show x ++ [c, a, b] ++ y = x ++ [c, a] ++ b :: y by simp,
        show x ++ [a, c, b] ++ y = x ++ [a, c] ++ b :: y by simp]
      exact maxIncUnionLength_le_of_swap x (b :: y) (hab.trans hbc) k
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end Lists

/-! ### The Greene invariants of a reading word -/

/-- Mapping `l.getD · d` over `List.range l.length` gives back `l`. -/
theorem map_getD_range_length {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (l.getD · d) = l := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₂]

/-- The cells `(r, c)` of a tableau in reading order: the rows from the bottom row to the top
row, each from left to right. -/
def readingCells (T : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range T.length).reverse.flatMap fun r =>
    (List.range (T.getD r []).length).map fun c => (r, c)

/-- The reading word is the list of the entries in the cells in reading order. -/
theorem readingWord_eq_map_readingCells (T : List (List ℕ)) :
    readingWord T = (readingCells T).map fun x => (T.getD x.1 []).getD x.2 0 := by
  rw [readingCells, List.map_flatMap, readingWord]
  conv_lhs => rw [← map_getD_range_length T []]
  rw [← List.map_reverse, List.flatMap_def]
  congr 2
  funext r
  rw [List.map_map]
  exact (map_getD_range_length _ 0).symm

/-- A tableau has row `r` as soon as that row has an entry in column `c`. -/
theorem lt_length_of_lt_length_getD {T : List (List ℕ)} {r c : ℕ}
    (h : c < (T.getD r []).length) : r < T.length := by
  by_contra hr
  rw [List.getD_eq_default _ _ (by omega)] at h
  simp at h

/-- A pair `(r, c)` is a reading cell of `T` exactly when `c` is less than the length of row
`r` of `T`. -/
@[simp]
theorem mem_readingCells {T : List (List ℕ)} {x : ℕ × ℕ} :
    x ∈ readingCells T ↔ x.2 < (T.getD x.1 []).length := by
  obtain ⟨r, c⟩ := x
  simp only [readingCells, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r', -, c', hc', rfl, rfl⟩
    exact hc'
  · intro hc
    exact ⟨r, lt_length_of_lt_length_getD hc, c, hc, rfl, rfl⟩

/-- The reading cells of a tableau are pairwise distinct. -/
theorem nodup_readingCells (T : List (List ℕ)) : (readingCells T).Nodup := by
  rw [readingCells, List.nodup_flatMap]
  refine ⟨fun r _ => (List.nodup_range).map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine List.pairwise_reverse.2 (List.pairwise_lt_range.imp fun {r r'} hrr' => ?_)
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
  rintro x ⟨c, -, rfl⟩ ⟨c', -, hx⟩
  exact hrr'.ne (Prod.mk.inj hx).1

/-- The cells in reading order: a later cell lies in a higher row, or in the same row further
right. -/
theorem pairwise_readingCells (T : List (List ℕ)) :
    (readingCells T).Pairwise fun x y => y.1 < x.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := by
  rw [readingCells, List.pairwise_flatMap]
  constructor
  · intro r _
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => Or.inr ⟨rfl, h⟩
  · refine (List.pairwise_reverse.2 List.pairwise_lt_range).imp ?_
    intro r r' h x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨c, -, rfl⟩ := hx
    obtain ⟨c', -, rfl⟩ := hy
    exact Or.inl h

section DistinctTableau

variable {T : List (List ℕ)}

/-- The row lengths of a distinct tableau are weakly decreasing. -/
theorem IsDistinctTableau.length_getD_antitone (hT : IsDistinctTableau T) {r r' : ℕ}
    (h : r ≤ r') : (T.getD r' []).length ≤ (T.getD r []).length := by
  rcases lt_or_ge r' T.length with hr' | hr'
  · rcases h.lt_or_eq with h | rfl
    · have := List.pairwise_iff_getElem.1 hT.2.2.1 r r' (by simp; omega) (by simpa using hr') h
      rw [List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ (h.trans hr')]
      simpa using this
    · exact le_rfl
  · rw [List.getD_eq_default _ _ hr']
    exact Nat.zero_le _

/-- The entries along a row of a distinct tableau are strictly increasing. -/
theorem IsDistinctTableau.getD_lt_getD_of_lt (hT : IsDistinctTableau T) {r c c' : ℕ}
    (h : c < c') (hc' : c' < (T.getD r []).length) :
    (T.getD r []).getD c 0 < (T.getD r []).getD c' 0 := by
  have hr := lt_length_of_lt_length_getD hc'
  have hrow := (hT.2.1 (T.getD r []) (by
    rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr)).2
  rw [List.getD_eq_getElem _ _ (h.trans hc'), List.getD_eq_getElem _ _ hc']
  exact List.pairwise_iff_getElem.1 hrow c c' (h.trans hc') hc' h

/-- The entries down a column of a distinct tableau are strictly increasing. -/
theorem IsDistinctTableau.getD_lt_getD_of_row_lt (hT : IsDistinctTableau T) {r r' c : ℕ}
    (h : r < r') (hc : c < (T.getD r' []).length) :
    (T.getD r []).getD c 0 < (T.getD r' []).getD c 0 := by
  induction r', h using Nat.le_induction with
  | base => exact hT.2.2.2 r c hc
  | succ r' hrr' ih =>
    exact (ih ((hT.length_getD_antitone (Nat.le_succ r')).trans_lt' hc)).trans
      (hT.2.2.2 r' c hc)

/-- The reading word of a tableau has one letter per reading cell. -/
theorem length_readingWord_eq_length_readingCells (T : List (List ℕ)) :
    (readingWord T).length = (readingCells T).length := by
  rw [readingWord_eq_map_readingCells, List.length_map]

/-- The cell of a tableau read at a position of its reading word. -/
def readingCell (T : List (List ℕ)) (p : Fin (readingWord T).length) : ℕ × ℕ :=
  (readingCells T)[p.1]'(p.2.trans_eq (length_readingWord_eq_length_readingCells T))

/-- The letter at position `p` of the reading word is the entry of `T` in the cell
`readingCell T p`. -/
theorem readingWord_get (p : Fin (readingWord T).length) :
    (readingWord T).get p = (T.getD (readingCell T p).1 []).getD (readingCell T p).2 0 := by
  rw [List.get_eq_getElem, List.getElem_of_eq (readingWord_eq_map_readingCells T),
    List.getElem_map]
  rfl

/-- For positions `p < q` of the reading word, the cell read at `q` lies in a higher row than the
cell read at `p`, or in the same row further right. -/
theorem readingCell_rel {p q : Fin (readingWord T).length} (hpq : p < q) :
    (readingCell T q).1 < (readingCell T p).1 ∨
      ((readingCell T p).1 = (readingCell T q).1 ∧ (readingCell T p).2 < (readingCell T q).2) :=
  List.pairwise_iff_getElem.1 (pairwise_readingCells T) _ _ _ _ hpq

/-- Distinct positions of the reading word are read from distinct cells. -/
theorem readingCell_injective : Function.Injective (readingCell T) :=
  fun _ _ h => Fin.ext ((nodup_readingCells T).getElem_inj_iff.1 h)

/-- The cell read at any position of the reading word lies within its row of `T`. -/
theorem readingCell_snd_lt (p : Fin (readingWord T).length) :
    (readingCell T p).2 < (T.getD (readingCell T p).1 []).length :=
  mem_readingCells.1 (List.getElem_mem _)

/-- The columns of a tableau are read in decreasing order: two positions of the reading word in
the same column carry decreasing letters. -/
theorem IsDistinctTableau.readingWord_get_lt_of_snd_eq (hT : IsDistinctTableau T)
    {p q : Fin (readingWord T).length} (hpq : p < q)
    (hc : (readingCell T p).2 = (readingCell T q).2) :
    (readingWord T).get q < (readingWord T).get p := by
  rcases readingCell_rel hpq with h | ⟨-, h⟩
  · rw [readingWord_get, readingWord_get, ← hc]
    exact hT.getD_lt_getD_of_row_lt h (readingCell_snd_lt p)
  · omega

/-- An increasing subsequence of the reading word meets each column at most once. -/
theorem IsDistinctTableau.card_filter_readingCell_snd_eq_le_one (hT : IsDistinctTableau T)
    {s : Finset (Fin (readingWord T).length)}
    (hs : StrictMonoOn (readingWord T).get (s : Set (Fin (readingWord T).length))) (c : ℕ) :
    #(s.filter fun p => (readingCell T p).2 = c) ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_filter] at ha hb
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact (hs ha.1 hb.1 h).not_gt (hT.readingWord_get_lt_of_snd_eq h (ha.2.trans hb.2.symm))
  · exact (hs hb.1 ha.1 h).not_gt (hT.readingWord_get_lt_of_snd_eq h (hb.2.trans ha.2.symm))

/-- Counting the cells of the top `k` rows column by column. -/
theorem IsDistinctTableau.sum_card_filter_lt_length_getD (hT : IsDistinctTableau T) (k : ℕ) :
    ∑ c ∈ range (T.getD 0 []).length, #((range k).filter fun r => c < (T.getD r []).length) =
      ∑ r ∈ range k, (T.getD r []).length := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← card_filter]
  have hle := hT.length_getD_antitone (r := 0) (r' := r) (Nat.zero_le _)
  have : (range (T.getD 0 []).length).filter (fun c => c < (T.getD r []).length) =
      range (T.getD r []).length := by
    ext c
    simp only [mem_filter, mem_range]
    omega
  rw [this, card_range]

/-- A union of `k` increasing subsequences of the reading word has at most as many positions as
the top `k` rows have cells: each meets a column at most once. -/
theorem IsDistinctTableau.card_biUnion_le_sum_length (hT : IsDistinctTableau T) {k : ℕ}
    (f : Fin k → Finset (Fin (readingWord T).length))
    (hf : ∀ j, StrictMonoOn (readingWord T).get (f j : Set (Fin (readingWord T).length))) :
    #(univ.biUnion f) ≤ ∑ r ∈ range k, (T.getD r []).length := by
  classical
  have hB : ∀ p ∈ univ.biUnion f, (readingCell T p).2 ∈ range (T.getD 0 []).length :=
    fun p _ => mem_range.2 ((readingCell_snd_lt p).trans_le
      (hT.length_getD_antitone (Nat.zero_le _)))
  rw [card_eq_sum_card_fiberwise hB]
  calc ∑ c ∈ range (T.getD 0 []).length,
        #((univ.biUnion f).filter fun p => (readingCell T p).2 = c)
      ≤ ∑ c ∈ range (T.getD 0 []).length,
          #((range k).filter fun r => c < (T.getD r []).length) := by
        refine sum_le_sum fun c _ => ?_
        by_cases hall : ∀ r < k, c < (T.getD r []).length
        · rw [filter_true_of_mem fun r hr => hall r (mem_range.1 hr), card_range,
            filter_biUnion]
          refine Finset.card_biUnion_le.trans ?_
          calc ∑ j, #((f j).filter fun p => (readingCell T p).2 = c)
              ≤ ∑ _j : Fin k, 1 :=
                sum_le_sum fun j _ => hT.card_filter_readingCell_snd_eq_le_one (hf j) c
            _ = k := by simp
        · push Not at hall
          obtain ⟨r₀, hr₀, hc₀⟩ := hall
          refine card_le_card_of_injOn (fun p => (readingCell T p).1) ?_ ?_
          · intro p hp
            simp only [coe_filter, Set.mem_ofPred_eq] at hp
            simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
            have hm := readingCell_snd_lt p
            rw [hp.2] at hm
            refine ⟨?_, hm⟩
            by_contra hge
            have := hT.length_getD_antitone (r := r₀) (r' := (readingCell T p).1) (by omega)
            omega
          · intro p hp q hq hpq
            simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
            exact readingCell_injective (Prod.ext hpq (hp.2.trans hq.2.symm))
    _ = ∑ r ∈ range k, (T.getD r []).length := hT.sum_card_filter_lt_length_getD k

/-- The top `k` rows of a tableau give `k` increasing subsequences of its reading word. -/
theorem IsDistinctTableau.le_maxIncUnionLength_readingWord (hT : IsDistinctTableau T) (k : ℕ) :
    ∑ r ∈ range k, (T.getD r []).length ≤ maxIncUnionLength (readingWord T).get k := by
  classical
  let f : Fin k → Finset (Fin (readingWord T).length) := fun j =>
    univ.filter fun p => (readingCell T p).1 = j
  have hmono : ∀ j, StrictMonoOn (readingWord T).get (f j : Set (Fin (readingWord T).length)) := by
    intro j p hp q hq hpq
    simp only [f, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    have hrow : (readingCell T q).1 = (readingCell T p).1 := hq.trans hp.symm
    rcases readingCell_rel hpq with h | ⟨-, h⟩
    · omega
    · rw [readingWord_get, readingWord_get, hrow]
      exact hT.getD_lt_getD_of_lt h (hrow ▸ readingCell_snd_lt q)
  have hcard : ∀ r : ℕ, #(univ.filter fun p : Fin (readingWord T).length =>
      (readingCell T p).1 = r) = (T.getD r []).length := by
    intro r
    refine (card_bij (fun p _ => (readingCell T p).2) ?_ ?_ ?_).trans (card_range _)
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      rw [mem_range, ← hp]
      exact readingCell_snd_lt p
    · intro p hp q hq h
      simp only [mem_filter, mem_univ, true_and] at hp hq
      exact readingCell_injective (Prod.ext (hp.trans hq.symm) h)
    · intro c hc
      rw [mem_range] at hc
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem ((mem_readingCells (T := T) (x := (r, c))).2 hc)
      refine ⟨⟨i, hi.trans_eq (length_readingWord_eq_length_readingCells T).symm⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact congrArg Prod.fst hieq
      · exact congrArg Prod.snd hieq
  refine le_trans ?_ (card_biUnion_le_maxIncUnionLength _ f hmono)
  rw [card_biUnion]
  · simp only [f, hcard]
    rw [Fin.sum_univ_eq_sum_range (fun r => (T.getD r []).length)]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_filter]
    intro p _ h₁ h₂
    exact hij (Fin.ext (h₁.symm.trans h₂))

end DistinctTableau

/-- The Greene invariants of the reading word of a tableau with distinct entries: the largest
size of a union of `k` increasing subsequences is the number of cells in the top `k` rows. -/
@[enumerative_combinatorics "lem_7_23_p387_reading_word_union_length"]
theorem maxIncUnionLength_readingWord {T : List (List ℕ)} (hT : IsDistinctTableau T) (k : ℕ) :
    maxIncUnionLength (readingWord T).get k = ∑ r ∈ range k, (T.getD r []).length :=
  le_antisymm (maxIncUnionLength_le_of_forall hT.card_biUnion_le_sum_length)
    (hT.le_maxIncUnionLength_readingWord k)

/-! ### The insertion tableau of a permutation -/

/-- The first component of RSK on a list of pairs only sees the bottom line. -/
theorem foldl_rskStep_fst (l : List (ℕ × ℕ)) (PQ : List (List ℕ) × List (List ℕ)) :
    (l.foldl rskStep PQ).1 = (l.map Prod.snd).foldl rowInsert PQ.1 := by
  induction l generalizing PQ with
  | nil => rfl
  | cons a l ih => exact ih _

/-- The insertion tableau of RSK of a two-line array is the insertion tableau of its bottom
line. -/
theorem rskList_fst (l : List (ℕ × ℕ)) : (rskList l).1 = insertWord (l.map Prod.snd) :=
  foldl_rskStep_fst l ([], [])

/-- The two-line array of a permutation matrix: the columns `(i, w i)` in the order of `i`. -/
theorem twoLineArray_permNatMatrix_eq_ofFn {n : ℕ} (w : Equiv.Perm (Fin n)) :
    twoLineArray (permNatMatrix w) = List.ofFn fun i => ((i : ℕ), ((w i : Fin n) : ℕ)) := by
  have hms : (permNatMatrix w).toMultiset =
      ((List.ofFn fun i => ((i : ℕ), ((w i : Fin n) : ℕ))) : Multiset (ℕ × ℕ)) := by
    rw [permNatMatrix, Finsupp.toMultiset_sum, ← Fin.univ_val_map]
    simp only [Finsupp.toMultiset_single, one_nsmul, Finset.sum_eq_multiset_sum]
    rw [show (fun i : Fin n => ({((i : ℕ), ((w i : Fin n) : ℕ))} : Multiset (ℕ × ℕ))) =
      (fun a => {a}) ∘ fun i : Fin n => ((i : ℕ), ((w i : Fin n) : ℕ)) from rfl,
      ← Multiset.map_map, Multiset.sum_map_singleton]
  have hsort : (List.ofFn (⇑toLex ∘ fun i : Fin n => ((i : ℕ), ((w i : Fin n) : ℕ)))).Pairwise
      (· ≤ ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact le_of_lt (Prod.Lex.lt_iff.2 (Or.inl (by simpa using hij)))
  rw [twoLineArray, hms, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
  rw [List.mergeSort_eq_self _ hsort, List.map_ofFn]
  rfl

/-- The insertion tableau of `w ∈ 𝔖_n` is obtained by row inserting `w 0, w 1, …, w (n - 1)`
into the empty tableau. -/
@[enumerative_combinatorics "lem_7_23_p387_rsk_perm_fst"]
theorem rsk_permNatMatrix_fst {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (rsk (permNatMatrix w)).1 = insertWord (List.ofFn fun j => ((w j : Fin n) : ℕ)) := by
  rw [rsk, rskList_fst, twoLineArray_permNatMatrix_eq_ofFn, List.map_ofFn]
  rfl

/-- The one-line word of a permutation has distinct letters. -/
theorem nodup_ofFn_perm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (List.ofFn fun j => ((w j : Fin n) : ℕ)).Nodup :=
  List.nodup_ofFn.2 (Fin.val_injective.comp w.injective)

/-- The insertion tableau of a permutation is a tableau with distinct entries. -/
@[enumerative_combinatorics "lem_7_23_p387_rsk_perm_distinct_tableau"]
theorem isDistinctTableau_rsk_permNatMatrix_fst {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsDistinctTableau (rsk (permNatMatrix w)).1 := by
  rw [rsk_permNatMatrix_fst]
  exact isDistinctTableau_insertWord (nodup_ofFn_perm w)

/-! ### Transporting Greene invariants -/

/-- If an embedding of positions carries the increasing sets of `u` to increasing sets of `v`,
then the Greene invariants of `u` are at most those of `v`. -/
theorem maxIncUnionLength_le_of_embedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    {m n : ℕ} {u : Fin m → α} {v : Fin n → β} (e : Fin m ↪ Fin n)
    (h : ∀ s : Finset (Fin m), StrictMonoOn u (s : Set (Fin m)) →
      StrictMonoOn v (s.map e : Set (Fin n))) (k : ℕ) :
    maxIncUnionLength u k ≤ maxIncUnionLength v k := by
  classical
  refine maxIncUnionLength_le_of_forall fun f hf => ?_
  have := card_biUnion_le_maxIncUnionLength v (fun j => (f j).map e) fun j => h _ (hf j)
  have hmap : (univ.biUnion fun j => (f j).map e) = (univ.biUnion f).map e := by
    ext x
    simp only [mem_map, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨j, a, hj, hx⟩ => ⟨a, ⟨j, hj⟩, hx⟩, fun ⟨a, ⟨j, hj⟩, hx⟩ => ⟨j, a, hj, hx⟩⟩
  rwa [hmap, card_map] at this

/-- The Greene invariants of the one-line word of a permutation, as a list, are those of the
permutation. -/
theorem maxIncUnionLength_get_ofFn_perm {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    maxIncUnionLength (List.ofFn fun j => ((w j : Fin n) : ℕ)).get k =
      maxIncUnionLength ⇑w k := by
  have hlen : (List.ofFn fun j => ((w j : Fin n) : ℕ)).length = n := List.length_ofFn
  apply le_antisymm
  · refine maxIncUnionLength_le_of_embedding (finCongr hlen).toEmbedding ?_ k
    intro s hs a ha b hb hab
    simp only [coe_map, Equiv.coe_toEmbedding, Set.mem_image, mem_coe] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    have := hs ha hb hab
    rw [List.get_ofFn, List.get_ofFn] at this
    exact this
  · refine maxIncUnionLength_le_of_embedding (finCongr hlen).symm.toEmbedding ?_ k
    intro s hs a ha b hb hab
    simp only [coe_map, Equiv.coe_toEmbedding, Set.mem_image, mem_coe] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    have := hs ha hb hab
    rw [List.get_ofFn, List.get_ofFn]
    exact this

/-! ### The shape of a permutation -/

/-- The row lengths of `diagramOfRowLens l` for a weakly decreasing list `l`. -/
theorem rowLen_diagramOfRowLens {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (r : ℕ) :
    (diagramOfRowLens l).rowLen r = l.getD r 0 := by
  have hs : ((l : Multiset ℕ).sort (· ≥ ·)) = l := by
    rw [Multiset.coe_sort, List.mergeSort_eq_self _ hl]
  suffices H : ∀ l' (hp : l'.SortedGE), l = l' →
      (YoungDiagram.ofRowLens l' hp).rowLen r = l.getD r 0 from H _ _ hs.symm
  rintro l' hp rfl
  by_cases hr : r < l.length
  · rw [List.getD_eq_getElem _ _ hr]
    exact YoungDiagram.rowLen_ofRowLens ⟨r, hr⟩
  · rw [List.getD_eq_default _ _ (by omega)]
    by_contra hne
    have hmem := (YoungDiagram.mem_iff_lt_rowLen (μ := YoungDiagram.ofRowLens l hp)
      (i := r) (j := 0)).2 (Nat.pos_of_ne_zero hne)
    rw [YoungDiagram.mem_ofRowLens] at hmem
    exact hr hmem.1

/-! ### Greene's theorem -/

/-- **Greene's theorem** (Theorem 7.23.13, p. 387): if `sh(w) = (λ_1, λ_2, …)`, then for every
`i ≥ 1`, `λ_1 + ⋯ + λ_i` is the length of the longest subsequence of `w` that is a union of `i`
increasing subsequences. -/
@[enumerative_combinatorics "thm_7_23_13"]
theorem sum_rowLen_rskShape_eq_maxIncUnionLength {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : 1 ≤ i) :
    ∑ r ∈ Finset.range i, (rskShape w).rowLen r = maxIncUnionLength ⇑w i := by
  -- the argument below proves the identity for every `i`, `i = 0` included
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hT := isDistinctTableau_rsk_permNatMatrix_fst w
  have hrow : ∀ r, (rskShape w).rowLen r = ((rsk (permNatMatrix w)).1.getD r []).length := by
    intro r
    rw [rskShape, rowLen_diagramOfRowLens hT.2.2.1, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (rsk (permNatMatrix w)).1[r]? <;> rfl
  simp_rw [hrow]
  rw [← maxIncUnionLength_readingWord hT, rsk_permNatMatrix_fst,
    ← KnuthEquiv.maxIncUnionLength_eq (knuthEquiv_readingWord_insertWord (nodup_ofFn_perm w)),
    maxIncUnionLength_get_ofFn_perm]

end EnumerativeCombinatorics
