/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.RowInsertion

/-!
# The inversion poset of a two-line array (Lemma 7.13.4)

## The inversion poset of a two-line array (Lemmas 7.13.3 and 7.13.4)

Section 7.13 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 325, with the
proof of Lemma 7.13.4 on pp. 325-326:

* the inversion poset `I(A)` of an `ℕ`-matrix `A` whose two-line array `w_A = (u / v)` has
  distinct `u_i`'s and distinct `v_j`'s: its vertices are the columns `ab` of `w_A`, and
  `ab < cd` if `a < c` and `b < d`;
* Lemma 7.13.3: `ab ↦ ba` is an isomorphism of posets `I(A) ≅ I(Aᵗ)`;
* the antichains `I₁, I₂, …` (`I₁` the minimal elements of `I`, `I₂` those of `I - I₁`, …), their
  number `d`, and the labelling (7.48) of each `Iᵢ` by increasing `u`, for which (7.49) the `v`'s
  decrease;
* Lemma 7.13.4: the first rows of the RSK tableaux `P` and `Q` of `A` are `v_{1n₁} ⋯ v_{dn_d}` and
  `u_{11} ⋯ u_{d1}`, and an element `v_k` with `(u_k, v_k) ∈ Iᵢ` is inserted into the `i`-th
  column of the first row of `P(k - 1)`.

Matrix entries, the entries of the two-line array and the tableau entries are `0`-based (the book's
`a_{ij}` is `A (i - 1, j - 1)`, its letter `k` is `k - 1`), and so are the layer index and the
column index: `invLayer S i` is the book's `I_{i+1}`, and its column is the book's `(i+1)`-th.

## The layers of the inversion poset

Section 7.13 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 325. For a finite
set `S ⊆ ℕ × ℕ` ordered by `ab < cd` iff `a < c` and `b < d`, the layers `I₁, I₂, …` are obtained
by repeatedly removing the minimal elements. This file proves two facts used for them:

* transposition `ab ↦ ba` maps the positions of the nonzero entries of a matrix onto those of its
  transpose (for Lemma 7.13.3);
* the minimal elements of the restriction to a down-set are the minimal elements restricted to it,
  for any strict relation (for restricting the layers to `{ab | a < m}`).

### Main results

* `EnumerativeCombinatorics.mem_support_transposeMat_iff`
* `EnumerativeCombinatorics.filter_minimals_of_downward`

### References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finsupp Finset

/-- A point lies in the support of the transpose iff its swap lies in the support. -/
theorem mem_support_transposeMat_iff (A : ℕ × ℕ →₀ ℕ) (p : ℕ × ℕ) :
    p ∈ (transposeMat A).support ↔ p.swap ∈ A.support := by
  simp only [transposeMat, Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply]
  rfl

section Layers

variable {lt : ℕ × ℕ → ℕ × ℕ → Prop} [DecidableRel lt]

/-- The minimal elements of a set that is a down-set of a larger set `T`, restricted to a predicate
closed downwards, are the minimal elements of `T` satisfying the predicate. -/
theorem filter_minimals_of_downward (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hP : ∀ p q, lt q p → P p → P q) (T : Finset (ℕ × ℕ)) :
    ((T.filter P).filter fun p => ∀ q ∈ T.filter P, ¬ lt q p) =
      (T.filter fun p => ∀ q ∈ T, ¬ lt q p).filter P := by
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hpT, hpP⟩, h⟩
    exact ⟨⟨hpT, fun q hq hqp => h q ⟨hq, hP p q hqp hpP⟩ hqp⟩, hpP⟩
  · rintro ⟨⟨hpT, h⟩, hpP⟩
    exact ⟨⟨hpT, hpP⟩, fun q hq => h q hq.1⟩

end Layers

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-! ## The proof of Lemma 7.13.4

The proof is by induction on the number of columns. Adding a last column `x = (u, v)` (with `u`
larger than every earlier top entry) to a set `S` of columns puts `x` into the antichain whose
index is the number of entries `< v` of the first row of `P`, and leaves every other antichain
unchanged; this is exactly where row insertion puts `v` in the first row. The invariant of the
induction is `RowInv`; it runs over an arbitrary list of columns with strictly increasing
top entries and distinct bottom entries, of which the two-line array of a matrix with distinct
`u`'s and `v`'s is an instance. -/

section

/-! ### Basic properties of the antichains -/

/-- An element `p` is a minimal element of `T` exactly when `p ∈ T` and no element of `T` is
below `p` in the inversion order. -/
theorem mem_invMinimals {T : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ invMinimals T ↔ p ∈ T ∧ ∀ q ∈ T, ¬ InvLT q p :=
  mem_filter

/-- The minimal elements of `T` form a subset of `T`. -/
theorem invMinimals_subset (T : Finset (ℕ × ℕ)) : invMinimals T ⊆ T :=
  filter_subset _ _

/-- The set remaining after `i + 1` antichains is the set remaining after `i` antichains with
the `i`-th antichain removed. -/
theorem invRemaining_succ (S : Finset (ℕ × ℕ)) (i : ℕ) :
    invRemaining S (i + 1) = invRemaining S i \ invLayer S i :=
  rfl

/-- The remaining sets `invRemaining S i` decrease as `i` increases. -/
theorem invRemaining_antitone (S : Finset (ℕ × ℕ)) : Antitone (invRemaining S) :=
  antitone_nat_of_succ_le fun _ => sdiff_subset

/-- Every remaining set `invRemaining S i` is a subset of `S`. -/
theorem invRemaining_subset (S : Finset (ℕ × ℕ)) (i : ℕ) : invRemaining S i ⊆ S :=
  invRemaining_antitone S (Nat.zero_le i)

/-- The `i`-th antichain is contained in the set remaining after `i` antichains. -/
theorem invLayer_subset_invRemaining (S : Finset (ℕ × ℕ)) (i : ℕ) :
    invLayer S i ⊆ invRemaining S i :=
  invMinimals_subset _

/-- Every antichain `invLayer S i` is a subset of `S`. -/
theorem invLayer_subset (S : Finset (ℕ × ℕ)) (i : ℕ) : invLayer S i ⊆ S :=
  (invLayer_subset_invRemaining S i).trans (invRemaining_subset S i)

/-- Distinct antichains are disjoint. -/
theorem disjoint_invLayer (S : Finset (ℕ × ℕ)) {i j : ℕ} (h : i < j) :
    Disjoint (invLayer S i) (invLayer S j) := by
  have hj : invLayer S j ⊆ invRemaining S (i + 1) :=
    (invLayer_subset_invRemaining S j).trans (invRemaining_antitone S h)
  rw [invRemaining_succ] at hj
  exact disjoint_sdiff_self_right.mono_right hj

/-- An element lies in at most one antichain: if `x ∈ invLayer S i` and `x ∈ invLayer S j`, then
`i = j`. -/
theorem eq_of_mem_invLayer (S : Finset (ℕ × ℕ)) {i j : ℕ} {x : ℕ × ℕ} (hi : x ∈ invLayer S i)
    (hj : x ∈ invLayer S j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Finset.disjoint_left.mp (disjoint_invLayer S h) hi hj
  · exact Finset.disjoint_left.mp (disjoint_invLayer S h) hj hi

/-- The list `invLayerList S i` has the same elements as the antichain `invLayer S i`. -/
theorem mem_invLayerList {S : Finset (ℕ × ℕ)} {i : ℕ} {p : ℕ × ℕ} :
    p ∈ invLayerList S i ↔ p ∈ invLayer S i := by
  simp [invLayerList, Finset.mem_sort]

/-- Adding an element `x` which is below nothing and above some element of `R` does not change
the minimal elements. -/
theorem invMinimals_insert_of_exists {R : Finset (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx : ∀ y ∈ R, ¬ InvLT x y) (h : ∃ y ∈ R, InvLT y x) :
    invMinimals (insert x R) = invMinimals R := by
  ext p
  simp only [mem_invMinimals, mem_insert, forall_eq_or_imp]
  constructor
  · rintro ⟨rfl | hp, -, hR⟩
    · obtain ⟨y, hy, hyx⟩ := h
      exact absurd hyx (hR y hy)
    · exact ⟨hp, hR⟩
  · rintro ⟨hp, hR⟩
    exact ⟨Or.inr hp, hx p hp, hR⟩

/-- Adding an element `x` which is comparable with no element of `R` adds it to the minimal
elements. -/
theorem invMinimals_insert_of_forall {R : Finset (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx : ∀ y ∈ R, ¬ InvLT x y) (h : ∀ y ∈ R, ¬ InvLT y x) :
    invMinimals (insert x R) = insert x (invMinimals R) := by
  ext p
  simp only [mem_invMinimals, mem_insert, forall_eq_or_imp]
  constructor
  · rintro ⟨rfl | hp, -, hR⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hp, hR⟩
  · rintro (rfl | ⟨hp, hR⟩)
    · exact ⟨Or.inl rfl, fun h' => lt_irrefl _ h'.1, h⟩
    · exact ⟨Or.inr hp, hx p hp, hR⟩

/-- Adding an element `x ∉ S` which is below nothing, above some element of each of the first `c`
remaining sets and above nothing of the `c`-th one, adds `x` to the first `c + 1` remaining
sets. -/
theorem invRemaining_insert {S : Finset (ℕ × ℕ)} {x : ℕ × ℕ} {c : ℕ} (hxS : x ∉ S)
    (hxy : ∀ y ∈ S, ¬ InvLT x y) (hex : ∀ j < c, ∃ y ∈ invRemaining S j, InvLT y x)
    (hall : ∀ y ∈ invRemaining S c, ¬ InvLT y x) (j : ℕ) :
    invRemaining (insert x S) j =
      if j ≤ c then insert x (invRemaining S j) else invRemaining S j := by
  have hxR : ∀ y ∈ invRemaining S c, ¬ InvLT x y := fun y hy =>
    hxy y (invRemaining_subset S c hy)
  induction j with
  | zero => simp [invRemaining]
  | succ j ih =>
    have hrec : invRemaining (insert x S) (j + 1) =
        invRemaining (insert x S) j \ invMinimals (invRemaining (insert x S) j) := rfl
    rw [hrec, ih]
    rcases lt_trichotomy j c with hj | rfl | hj
    · rw [if_pos hj.le, if_pos (show j + 1 ≤ c by omega),
        invMinimals_insert_of_exists (fun y hy => hxy y (invRemaining_subset S j hy)) (hex j hj),
        Finset.insert_sdiff_of_notMem _ (fun hx => hxS (invRemaining_subset S j
          (invMinimals_subset _ hx)))]
      rfl
    · rw [if_pos le_rfl, if_neg (by omega), invMinimals_insert_of_forall hxR hall,
        Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem
          (fun hx => hxS (invRemaining_subset S j hx))]
      rfl
    · rw [if_neg (by omega), if_neg (by omega)]
      rfl

/-- Under the hypotheses of `invRemaining_insert`, adding `x` to `S` adds it to the `c`-th
antichain and changes no other antichain. -/
theorem invLayer_insert {S : Finset (ℕ × ℕ)} {x : ℕ × ℕ} {c : ℕ} (hxS : x ∉ S)
    (hxy : ∀ y ∈ S, ¬ InvLT x y) (hex : ∀ j < c, ∃ y ∈ invRemaining S j, InvLT y x)
    (hall : ∀ y ∈ invRemaining S c, ¬ InvLT y x) (j : ℕ) :
    invLayer (insert x S) j = if j = c then insert x (invLayer S j) else invLayer S j := by
  have hxR : ∀ y ∈ invRemaining S c, ¬ InvLT x y := fun y hy =>
    hxy y (invRemaining_subset S c hy)
  simp only [invLayer]
  rw [invRemaining_insert hxS hxy hex hall j]
  rcases lt_trichotomy j c with hj | rfl | hj
  · rw [if_pos hj.le, if_neg hj.ne,
      invMinimals_insert_of_exists (fun y hy => hxy y (invRemaining_subset S j hy)) (hex j hj)]
  · rw [if_pos le_rfl, if_pos rfl, invMinimals_insert_of_forall hxR hall]
  · rw [if_neg (by omega), if_neg hj.ne']

/-! ### Row insertion into the first row -/

/-- The length `c` of the longest initial segment of `L` on which `p` holds is at most the length
of `L`, every entry of `L` before position `c` satisfies `p`, and the entry at position `c`, if
any, does not. -/
theorem takeWhile_length_spec (p : ℕ → Bool) (L : List ℕ) :
    (L.takeWhile p).length ≤ L.length ∧
      (∀ j a, j < (L.takeWhile p).length → L[j]? = some a → p a = true) ∧
      ∀ a, L[(L.takeWhile p).length]? = some a → p a = false := by
  induction L with
  | nil => simp
  | cons b L ih =>
    by_cases hb : p b = true
    · simp only [List.takeWhile_cons, hb, if_true, List.length_cons]
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by omega, ?_, by simpa using h3⟩
      rintro (_ | j) a hj ha
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        exact ha ▸ hb
      · exact h2 j a (by omega) (by simpa using ha)
    · simp only [List.takeWhile_cons, hb, Bool.false_eq_true, if_false, List.length_nil,
        List.length_cons]
      refine ⟨by omega, fun j a hj => absurd hj (Nat.not_lt_zero _), ?_⟩
      intro a ha
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      simpa [← ha] using hb

/-- Bumping `k` into the row `L` places `k` at the position `c` of the first entry of `L` that
`k` bumps (the end of `L` if there is none) and leaves every other entry of `L` in place. -/
theorem rowBumpBy_fst_getElem? (lt : ℕ → ℕ → Bool) (L : List ℕ) (k j : ℕ) :
    (rowBumpBy lt L k).1[j]? =
      if j = (L.takeWhile fun a => !lt k a).length then some k else L[j]? := by
  induction L generalizing j with
  | nil => rcases j with _ | j <;> simp [rowBumpBy]
  | cons b L ih =>
    by_cases hb : lt k b = true
    · rcases j with _ | j <;> simp [rowBumpBy, hb]
    · rcases j with _ | j
      · simp [rowBumpBy, hb]
      · simp [rowBumpBy, hb, ih j]

/-- Bumping `k` into the row `L` keeps its length if `k` bumps an entry of `L`, and increases it
by one otherwise. -/
theorem rowBumpBy_fst_length (lt : ℕ → ℕ → Bool) (L : List ℕ) (k : ℕ) :
    (rowBumpBy lt L k).1.length =
      if (L.takeWhile fun a => !lt k a).length < L.length then L.length else L.length + 1 := by
  induction L with
  | nil => simp [rowBumpBy]
  | cons b L ih =>
    by_cases hb : lt k b = true
    · simp [rowBumpBy, hb]
    · simp only [rowBumpBy, hb, Bool.false_eq_true, if_false, List.length_cons, ih,
        List.takeWhile_cons, Bool.not_false, if_true]
      split_ifs <;> omega

/-- The entry bumped out of the row `L` by `k` is the entry of `L` at the position where `k` is
placed, and nothing if that position is the end of `L`. -/
theorem rowBumpBy_snd (lt : ℕ → ℕ → Bool) (L : List ℕ) (k : ℕ) :
    (rowBumpBy lt L k).2 = L[(L.takeWhile fun a => !lt k a).length]? := by
  induction L with
  | nil => simp [rowBumpBy]
  | cons b L ih =>
    by_cases hb : lt k b = true
    · simp [rowBumpBy, hb]
    · simp [rowBumpBy, hb, ih]

/-- The first row of `P ← k` is the first row of `P` with `k` bumped into it. -/
theorem headD_rowInsertBy (lt : ℕ → ℕ → Bool) (P : List (List ℕ)) (k : ℕ) :
    (rowInsertBy lt P k).headD [] = (rowBumpBy lt (P.headD []) k).1 := by
  rcases P with _ | ⟨r, rs⟩
  · simp [rowInsertBy, rowBumpBy]
  · rcases h : rowBumpBy lt r k with ⟨r', _ | b⟩ <;> simp [rowInsertBy, h]

/-- The insertion path of `P ← k` starts in row `0`, at the column where `k` is placed in the
first row of `P`. -/
theorem head?_insertionPathBy (lt : ℕ → ℕ → Bool) (P : List (List ℕ)) (k : ℕ) :
    (insertionPathBy lt P k).head? =
      some (0, ((P.headD []).takeWhile fun a => !lt k a).length) := by
  rcases P with _ | ⟨r, rs⟩
  · simp [insertionPathBy, insertionPathFromBy]
  · rcases h : rowBumpBy lt r k with ⟨r', _ | b⟩ <;>
      simp [insertionPathBy, insertionPathFromBy, h]

/-- The insertion path with rows numbered from `i` is nonempty, and its last position lies in a
row with index at least `i`. -/
theorem exists_getLast?_insertionPathFromBy (lt : ℕ → ℕ → Bool) (i : ℕ) (P : List (List ℕ))
    (k : ℕ) : ∃ p, (insertionPathFromBy lt i P k).getLast? = some p ∧ i ≤ p.1 := by
  induction P generalizing i k with
  | nil => simp [insertionPathFromBy]
  | cons r rs ih =>
    rcases h : rowBumpBy lt r k with ⟨r', _ | b⟩
    · simp [insertionPathFromBy, h]
    · obtain ⟨p, hp, hip⟩ := ih (i + 1) b
      refine ⟨p, ?_, by omega⟩
      simp [insertionPathFromBy, h, List.getLast?_cons, hp]

/-- The cell added by `P ← k` is in the first row exactly when `k` bumps nothing there. -/
theorem newCellBy_fst_eq_zero_iff (lt : ℕ → ℕ → Bool) (P : List (List ℕ)) (k : ℕ) :
    (newCellBy lt P k).1 = 0 ↔ (rowBumpBy lt (P.headD []) k).2 = none := by
  rcases P with _ | ⟨r, rs⟩
  · simp [newCellBy, insertionPathBy, insertionPathFromBy, rowBumpBy]
  · rcases h : rowBumpBy lt r k with ⟨r', _ | b⟩
    · simp [newCellBy, insertionPathBy, insertionPathFromBy, h]
    · obtain ⟨p, hp, hip⟩ := exists_getLast?_insertionPathFromBy lt 1 rs b
      simp only [newCellBy, insertionPathBy, insertionPathFromBy, h, List.getLast?_cons, hp,
        Option.getD_some, List.headD_cons, reduceCtorEq, iff_false]
      omega

/-- If `Q` is nonempty or `r = 0`, appending `u` at the end of row `r` of `Q` appends it to the
first row when `r = 0` and leaves the first row unchanged otherwise. -/
theorem headD_appendAtRow (Q : List (List ℕ)) (r u : ℕ) (h : Q ≠ [] ∨ r = 0) :
    (appendAtRow Q r u).headD [] = if r = 0 then Q.headD [] ++ [u] else Q.headD [] := by
  rcases Q with _ | ⟨q, qs⟩
  · rcases h with h | rfl
    · exact absurd rfl h
    · simp [appendAtRow]
  · rcases r with _ | r <;> simp [appendAtRow]

/-- Appending an entry at the end of a row always gives a tableau with at least one row. -/
theorem appendAtRow_ne_nil (Q : List (List ℕ)) (r u : ℕ) : appendAtRow Q r u ≠ [] := by
  rcases Q with _ | ⟨q, qs⟩
  · simp [appendAtRow]
  · rcases r with _ | r <;> simp [appendAtRow]

/-- RSK applied to `w ++ [x]` inserts `x.2` into the `P`-tableau of `w` and appends `x.1` to the
`Q`-tableau of `w` in the row of the new cell. -/
theorem rskList_append_singleton (w : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    rskList (w ++ [x]) =
      (rowInsert (rskList w).1 x.2,
        appendAtRow (rskList w).2 (newCell (rskList w).1 x.2).1 x.1) := by
  simp [rskList, rskListBy, List.foldl_append, rskStepBy, rowInsert, newCell]

/-! ### The invariant: the first rows of `P` and `Q` through the antichains -/

/-- The first row `L` of `P` and the first row `M` of `Q` are described by the antichains of
`S` as in Lemma 7.13.4: the `j`-th entry of `L` is the smallest second coordinate of an element
of `invLayer S j` (and of `invRemaining S j`), the `j`-th entry of `M` is the smallest first
coordinate of an element of `invLayer S j`, and there are no further antichains. -/
structure RowInv (S : Finset (ℕ × ℕ)) (L M : List ℕ) : Prop where
  length_eq : M.length = L.length
  snd_mem : ∀ j a, L[j]? = some a → ∃ y ∈ invLayer S j, y.2 = a
  le_snd : ∀ j a, L[j]? = some a → ∀ y ∈ invRemaining S j, a ≤ y.2
  fst_mem : ∀ j b, M[j]? = some b → ∃ y ∈ invLayer S j, y.1 = b
  le_fst : ∀ j b, M[j]? = some b → ∀ y ∈ invLayer S j, b ≤ y.1
  remaining_eq : invRemaining S L.length = ∅

/-- The empty set of columns and the empty first rows satisfy `RowInv`. -/
theorem rowInv_empty : RowInv ∅ [] [] where
  length_eq := rfl
  snd_mem := by simp
  le_snd := by simp
  fst_mem := by simp
  le_fst := by simp
  remaining_eq := rfl

/-- The first row of `P` is strictly increasing. -/
theorem RowInv.lt_of_lt {S : Finset (ℕ × ℕ)} {L M : List ℕ} (h : RowInv S L M)
    (hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ))) {i j a b : ℕ} (hij : i < j)
    (ha : L[i]? = some a) (hb : L[j]? = some b) : a < b := by
  obtain ⟨y, hy, rfl⟩ := h.snd_mem j b hb
  obtain ⟨z, hz, rfl⟩ := h.snd_mem i a ha
  have hyR : y ∈ invRemaining S (i + 1) :=
    invRemaining_antitone S hij (invLayer_subset_invRemaining S j hy)
  rw [invRemaining_succ, mem_sdiff] at hyR
  have hle := h.le_snd i z.2 ha y hyR.1
  have hne : z.2 ≠ y.2 := fun he =>
    hyR.2 (hinj (invLayer_subset S i hz) (invLayer_subset S j hy) he ▸ hz)
  omega

/-- The antichains with index at least the length of the first row of `P` are empty. -/
theorem RowInv.invLayer_eq_empty {S : Finset (ℕ × ℕ)} {L M : List ℕ} (h : RowInv S L M) {j : ℕ}
    (hj : L.length ≤ j) : invLayer S j = ∅ :=
  Finset.subset_empty.mp <| (invLayer_subset_invRemaining S j).trans <|
    (invRemaining_antitone S hj).trans h.remaining_eq.le

/-- The entries of the first row of `P` before the column `c` at which `x.2` is placed are
smaller than `x.2`. -/
theorem RowInv.lt_of_lt_takeWhile {S : Finset (ℕ × ℕ)} {L M : List ℕ} (h : RowInv S L M)
    {x : ℕ × ℕ} (hsnd : ∀ y ∈ S, y.2 ≠ x.2) {c : ℕ}
    (hc : (L.takeWhile fun a => !rskLt x.2 a).length = c) {j a : ℕ} (hj : j < c)
    (ha : L[j]? = some a) : a < x.2 := by
  obtain ⟨-, hbefore, -⟩ := takeWhile_length_spec (fun a => !rskLt x.2 a) L
  rw [hc] at hbefore
  have h1 := hbefore j a hj ha
  obtain ⟨y, hy, rfl⟩ := h.snd_mem j a ha
  have h2 := hsnd y (invLayer_subset S j hy)
  simp only [rskLt, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h1
  omega

/-- The entries of the first row of `P` from the column `c` at which `x.2` is placed on are
larger than `x.2`. -/
theorem RowInv.lt_of_takeWhile_le {S : Finset (ℕ × ℕ)} {L M : List ℕ} (h : RowInv S L M)
    (hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ))) {x : ℕ × ℕ} {c : ℕ}
    (hc : (L.takeWhile fun a => !rskLt x.2 a).length = c) {j a : ℕ} (hj : c ≤ j)
    (ha : L[j]? = some a) : x.2 < a := by
  obtain ⟨-, -, hat⟩ := takeWhile_length_spec (fun a => !rskLt x.2 a) L
  rw [hc] at hat
  have hcL : c < L.length := by
    have := (List.getElem?_eq_some_iff.mp ha).1
    omega
  obtain ⟨b, hb⟩ : ∃ b, L[c]? = some b := ⟨L[c], List.getElem?_eq_getElem hcL⟩
  have h1 := hat b hb
  simp only [rskLt, Bool.not_eq_false', decide_eq_true_eq] at h1
  rcases hj.lt_or_eq with hj | rfl
  · exact h1.trans (h.lt_of_lt hinj hj hb ha)
  · rw [hb] at ha
    exact (Option.some.inj ha) ▸ h1

/-- The `le_snd` field of `RowInv` after placing `x.2` at the column `c` of the first row of
`P`. -/
theorem RowInv.le_snd_step {S : Finset (ℕ × ℕ)} {L L' M : List ℕ} (h : RowInv S L M)
    {x : ℕ × ℕ} {c : ℕ} (hcle : c ≤ L.length) (hlt : ∀ j a, j < c → L[j]? = some a → a < x.2)
    (hgt : ∀ j a, c ≤ j → L[j]? = some a → x.2 < a)
    (hR : ∀ j, invRemaining (insert x S) j =
      if j ≤ c then insert x (invRemaining S j) else invRemaining S j)
    (hL' : ∀ j, L'[j]? = if j = c then some x.2 else L[j]?) (j a : ℕ) (ha : L'[j]? = some a) :
    ∀ y ∈ invRemaining (insert x S) j, a ≤ y.2 := by
  intro y hy
  rw [hL'] at ha
  rw [hR] at hy
  split_ifs at ha hy with hj hj'
  · subst hj
    cases Option.some.inj ha
    rcases mem_insert.mp hy with rfl | hy
    · exact le_rfl
    · rcases hcle.lt_or_eq with hcL | hcL
      · have hc' := List.getElem?_eq_getElem hcL
        exact (hgt j _ le_rfl hc').le.trans (h.le_snd j _ hc' y hy)
      · rw [hcL, h.remaining_eq] at hy
        simp at hy
  · omega
  · rcases mem_insert.mp hy with rfl | hy
    · exact (hlt j a (by omega) ha).le
    · exact h.le_snd j a ha y hy
  · exact h.le_snd j a ha y hy

/-- The `fst_mem` field of `RowInv` after adding `x` to the `c`-th antichain. -/
theorem RowInv.fst_mem_step {S : Finset (ℕ × ℕ)} {L M : List ℕ} (h : RowInv S L M)
    {x : ℕ × ℕ} {c : ℕ}
    (hI : ∀ j, invLayer (insert x S) j = if j = c then insert x (invLayer S j) else invLayer S j)
    (hcle : c ≤ L.length) (j b : ℕ)
    (hb : (if c < L.length then M else M ++ [x.1])[j]? = some b) :
    ∃ y ∈ invLayer (insert x S) j, y.1 = b := by
  rw [hI]
  by_cases hcL : c < L.length
  · rw [if_pos hcL] at hb
    obtain ⟨y, hy, hy1⟩ := h.fst_mem j b hb
    split_ifs
    · exact ⟨y, mem_insert_of_mem hy, hy1⟩
    · exact ⟨y, hy, hy1⟩
  · rw [if_neg hcL, List.getElem?_append, h.length_eq] at hb
    by_cases hj : j = c
    · rw [if_pos hj]
      refine ⟨x, mem_insert_self _ _, ?_⟩
      rw [if_neg (by omega), show j - L.length = 0 by omega] at hb
      simpa using hb
    · rw [if_neg hj]
      split_ifs at hb with hjM
      · exact h.fst_mem j b hb
      · have : j - L.length ≠ 0 := by omega
        simp [this] at hb

/-- The `le_fst` field of `RowInv` after adding `x` to the `c`-th antichain. -/
theorem RowInv.le_fst_step {S : Finset (ℕ × ℕ)} {L M : List ℕ} (h : RowInv S L M)
    {x : ℕ × ℕ} (hfst : ∀ y ∈ S, y.1 < x.1) {c : ℕ}
    (hI : ∀ j, invLayer (insert x S) j = if j = c then insert x (invLayer S j) else invLayer S j)
    (hcle : c ≤ L.length) (j b : ℕ)
    (hb : (if c < L.length then M else M ++ [x.1])[j]? = some b) :
    ∀ y ∈ invLayer (insert x S) j, b ≤ y.1 := by
  intro y hy
  rw [hI] at hy
  by_cases hcL : c < L.length
  · rw [if_pos hcL] at hb
    split_ifs at hy
    · rcases mem_insert.mp hy with rfl | hy
      · obtain ⟨z, hz, rfl⟩ := h.fst_mem j b hb
        exact (hfst z (invLayer_subset S j hz)).le
      · exact h.le_fst j b hb y hy
    · exact h.le_fst j b hb y hy
  · rw [if_neg hcL, List.getElem?_append, h.length_eq] at hb
    by_cases hj : j = c
    · rw [if_pos hj, h.invLayer_eq_empty (by omega)] at hy
      rw [if_neg (by omega), show j - L.length = 0 by omega] at hb
      simp only [insert_empty, mem_singleton] at hy
      subst hy
      simp at hb
      omega
    · rw [if_neg hj] at hy
      split_ifs at hb with hjM
      · exact h.le_fst j b hb y hy
      · have : j - L.length ≠ 0 := by omega
        simp [this] at hb

/-- The induction step of Lemma 7.13.4: adding a column `x` whose top entry exceeds all others
puts `x` into the antichain whose index is the column `c` at which row insertion places `x.2` in
the first row of `P`, and the invariant is preserved by the insertion. -/
theorem RowInv.step {S : Finset (ℕ × ℕ)} {L M : List ℕ} (h : RowInv S L M) {x : ℕ × ℕ}
    (hfst : ∀ y ∈ S, y.1 < x.1) (hsnd : ∀ y ∈ S, y.2 ≠ x.2)
    (hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ))) {c : ℕ}
    (hc : (L.takeWhile fun a => !rskLt x.2 a).length = c) :
    (∀ j, invLayer (insert x S) j = if j = c then insert x (invLayer S j) else invLayer S j) ∧
      RowInv (insert x S) (rowBump L x.2).1 (if c < L.length then M else M ++ [x.1]) := by
  obtain ⟨hcle, -, -⟩ := takeWhile_length_spec (fun a => !rskLt x.2 a) L
  rw [hc] at hcle
  have hxS : x ∉ S := fun hx => lt_irrefl _ (hfst x hx)
  have hxy : ∀ y ∈ S, ¬ InvLT x y := fun y hy hl => lt_asymm (hfst y hy) hl.1
  have hlt : ∀ j a, j < c → L[j]? = some a → a < x.2 := fun _ _ hj ha =>
    h.lt_of_lt_takeWhile hsnd hc hj ha
  have hgt : ∀ j a, c ≤ j → L[j]? = some a → x.2 < a := fun _ _ hj ha =>
    h.lt_of_takeWhile_le hinj hc hj ha
  have hex : ∀ j < c, ∃ y ∈ invRemaining S j, InvLT y x := by
    intro j hj
    obtain ⟨y, hy, hy2⟩ := h.snd_mem j L[j] (List.getElem?_eq_getElem (by omega))
    exact ⟨y, invLayer_subset_invRemaining S j hy, hfst y (invLayer_subset S j hy),
      hy2 ▸ hlt j _ hj (List.getElem?_eq_getElem (by omega))⟩
  have hall : ∀ y ∈ invRemaining S c, ¬ InvLT y x := by
    intro y hy hyx
    rcases hcle.lt_or_eq with hcL | hcL
    · have hc' := List.getElem?_eq_getElem hcL
      have := h.le_snd c _ hc' y hy
      have := hgt c _ le_rfl hc'
      exact absurd hyx.2 (by omega)
    · rw [hcL, h.remaining_eq] at hy
      simp at hy
  have hR := invRemaining_insert hxS hxy hex hall
  have hI := invLayer_insert hxS hxy hex hall
  have hL' : ∀ j, (rowBump L x.2).1[j]? = if j = c then some x.2 else L[j]? := by
    intro j
    rw [← hc]
    exact rowBumpBy_fst_getElem? _ L x.2 j
  have hlen' : (rowBump L x.2).1.length = if c < L.length then L.length else L.length + 1 := by
    rw [← hc]
    exact rowBumpBy_fst_length _ L x.2
  refine ⟨hI, ?_, ?_, h.le_snd_step hcle hlt hgt hR hL', h.fst_mem_step hI hcle,
    h.le_fst_step hfst hI hcle, ?_⟩
  · split_ifs with hcL
    · rw [hlen', if_pos hcL, h.length_eq]
    · rw [hlen', if_neg hcL, List.length_append, h.length_eq, List.length_singleton]
  · intro j a ha
    rw [hL'] at ha
    rw [hI]
    split_ifs at ha ⊢ with hj
    · exact ⟨x, mem_insert_self _ _, Option.some.inj ha⟩
    · exact h.snd_mem j a ha
  · have hgt' : c < (rowBump L x.2).1.length := by
      rw [hlen']
      split_ifs <;> omega
    have hge : L.length ≤ (rowBump L x.2).1.length := by
      rw [hlen']
      split_ifs <;> omega
    rw [hR, if_neg (by omega)]
    exact Finset.subset_empty.mp ((invRemaining_antitone S hge).trans h.remaining_eq.le)

/-- The number of nonempty antichains is the length of the first row. -/
theorem RowInv.numInvLayers_eq {S : Finset (ℕ × ℕ)} {L M : List ℕ} (h : RowInv S L M)
    (hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ))) : numInvLayers S = L.length := by
  have hsorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact h.lt_of_lt hinj hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  have hsub : L.toFinset ⊆ S.image Prod.snd := by
    intro a ha
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp ha)
    obtain ⟨y, hy, rfl⟩ := h.snd_mem i a hi
    exact mem_image_of_mem _ (invLayer_subset S i hy)
  have hle : L.length ≤ S.card := by
    rw [← List.toFinset_card_of_nodup hsorted.nodup]
    exact (card_le_card hsub).trans card_image_le
  have hfilter : ((Finset.range (S.card + 1)).filter fun i => (invLayer S i).Nonempty) =
      Finset.range L.length := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, hne⟩
      by_contra hi
      rw [h.invLayer_eq_empty (by omega)] at hne
      simp at hne
    · intro hi
      obtain ⟨y, hy, -⟩ := h.snd_mem i L[i] (List.getElem?_eq_getElem hi)
      exact ⟨by omega, y, hy⟩
  rw [numInvLayers, hfilter, card_range]

/-- If `l` is `R`-pairwise and nonempty, every element `z` of `l` is the last element of `l` or
is related by `R` to it. -/
theorem eq_getLast_or_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α} (hl : l.Pairwise R)
    (hne : l ≠ []) {z : α} (hz : z ∈ l) : z = l.getLast hne ∨ R z (l.getLast hne) := by
  have hl' := List.dropLast_append_getLast hne
  rw [← hl'] at hz hl
  rcases List.mem_append.mp hz with h | h
  · exact Or.inr ((List.pairwise_append.mp hl).2.2 z h _ (List.mem_singleton_self _))
  · exact Or.inl (List.mem_singleton.mp h)

/-- The `j`-th entry of the first row of `P` is the last second coordinate of the labelling of the
`j`-th antichain. -/
theorem RowInv.getLastD_invLayerList_snd {S : Finset (ℕ × ℕ)} {L M : List ℕ} (h : RowInv S L M)
    {j a : ℕ} (hpair : (invLayerList S j).Pairwise fun p q => p.1 < q.1 ∧ q.2 < p.2)
    (ha : L[j]? = some a) : ((invLayerList S j).getLastD (0, 0)).2 = a := by
  obtain ⟨z, hz, rfl⟩ := h.snd_mem j a ha
  have hzl : z ∈ invLayerList S j := mem_invLayerList.mpr hz
  have hne : invLayerList S j ≠ [] := List.ne_nil_of_mem hzl
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  have hlast : (invLayerList S j).getLast hne ∈ invLayer S j :=
    mem_invLayerList.mp (List.getLast_mem hne)
  have h1 := h.le_snd j z.2 ha _ (invLayer_subset_invRemaining S j hlast)
  rcases eq_getLast_or_of_pairwise hpair hne hzl with h2 | h2
  · rw [← h2]
  · omega

/-- The `j`-th entry of the first row of `Q` is the first first coordinate of the labelling of
the `j`-th antichain. -/
theorem RowInv.headD_invLayerList_fst {S : Finset (ℕ × ℕ)} {L M : List ℕ} (h : RowInv S L M)
    {j b : ℕ} (hpair : (invLayerList S j).Pairwise fun p q => p.1 < q.1 ∧ q.2 < p.2)
    (hb : M[j]? = some b) : ((invLayerList S j).headD (0, 0)).1 = b := by
  obtain ⟨z, hz, rfl⟩ := h.fst_mem j b hb
  have hzl : z ∈ invLayerList S j := mem_invLayerList.mpr hz
  rcases hl : invLayerList S j with _ | ⟨p, t⟩
  · simp [hl] at hzl
  · rw [hl] at hzl hpair
    have hp : p ∈ invLayer S j := mem_invLayerList.mp (hl ▸ List.mem_cons_self)
    have h1 := h.le_fst j z.1 hb p hp
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hzl with rfl | hzt
    · rfl
    · have := (List.pairwise_cons.mp hpair).1 z hzt
      omega

/-! ### The induction on the number of columns -/

/-- The set of columns of `w ++ [x]` is that of `w` with `x` inserted. -/
theorem toFinset_append_singleton (w : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    (w ++ [x]).toFinset = insert x w.toFinset := by
  ext p
  simp

/-- The induction of Lemma 7.13.4: for a list of columns with strictly increasing top entries and
distinct bottom entries, the first rows of the RSK tableaux are described by the antichains. -/
theorem rowInv_rskList {w : List (ℕ × ℕ)} (hw : w.Pairwise fun p q => p.1 < q.1)
    (hw' : (w.map Prod.snd).Nodup) :
    RowInv w.toFinset ((rskList w).1.headD []) ((rskList w).2.headD []) ∧
      (w ≠ [] → (rskList w).2 ≠ []) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rowInv_empty, fun h => absurd rfl h⟩
  | append_singleton w x ih =>
    rw [List.pairwise_append] at hw
    rw [List.map_append, List.nodup_append] at hw'
    obtain ⟨ih, hQ⟩ := ih hw.1 hw'.1
    have hfst : ∀ y ∈ w.toFinset, y.1 < x.1 := fun y hy =>
      hw.2.2 y (List.mem_toFinset.mp hy) x (List.mem_singleton_self _)
    have hsnd : ∀ y ∈ w.toFinset, y.2 ≠ x.2 := fun y hy =>
      hw'.2.2 y.2 (List.mem_map_of_mem (List.mem_toFinset.mp hy)) x.2 (by simp)
    have hinj : Set.InjOn Prod.snd (w.toFinset : Set (ℕ × ℕ)) := fun y hy z hz =>
      List.inj_on_of_nodup_map hw'.1 (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hz)
    obtain ⟨-, hstep⟩ := ih.step hfst hsnd hinj rfl
    rw [rskList_append_singleton, toFinset_append_singleton]
    refine ⟨?_, fun _ => appendAtRow_ne_nil _ _ _⟩
    have hr : (rskList w).2 ≠ [] ∨ (newCell (rskList w).1 x.2).1 = 0 := by
      rcases eq_or_ne w [] with rfl | hw0
      · exact Or.inr rfl
      · exact Or.inl (hQ hw0)
    rw [headD_appendAtRow _ _ _ hr]
    have hP : (rowInsert (rskList w).1 x.2).headD [] = (rowBump ((rskList w).1.headD []) x.2).1 :=
      headD_rowInsertBy _ _ _
    rw [hP]
    have hiff : (newCell (rskList w).1 x.2).1 = 0 ↔
        ¬ ((((rskList w).1.headD []).takeWhile fun a => !rskLt x.2 a).length <
          ((rskList w).1.headD []).length) := by
      rw [newCell, newCellBy_fst_eq_zero_iff, rowBumpBy_snd, List.getElem?_eq_none_iff, not_lt]
    by_cases hc : (newCell (rskList w).1 x.2).1 = 0
    · rw [if_pos hc]
      rwa [if_neg (hiff.mp hc)] at hstep
    · rw [if_neg hc]
      rwa [if_pos (not_not.mp (mt hiff.mpr hc))] at hstep

/-- Adding a last column `x` puts it into the antichain whose index is the column at which `x.2`
is inserted into the first row of `P`, and changes no other antichain. -/
theorem invLayer_append_singleton {w : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hw : (w ++ [x]).Pairwise fun p q => p.1 < q.1) (hw' : ((w ++ [x]).map Prod.snd).Nodup)
    (j : ℕ) : invLayer (w ++ [x]).toFinset j =
      if j = (((rskList w).1.headD []).takeWhile fun a => !rskLt x.2 a).length then
        insert x (invLayer w.toFinset j) else invLayer w.toFinset j := by
  rw [List.pairwise_append] at hw
  rw [List.map_append, List.nodup_append] at hw'
  have hfst : ∀ y ∈ w.toFinset, y.1 < x.1 := fun y hy =>
    hw.2.2 y (List.mem_toFinset.mp hy) x (List.mem_singleton_self _)
  have hsnd : ∀ y ∈ w.toFinset, y.2 ≠ x.2 := fun y hy =>
    hw'.2.2 y.2 (List.mem_map_of_mem (List.mem_toFinset.mp hy)) x.2 (by simp)
  have hinj : Set.InjOn Prod.snd (w.toFinset : Set (ℕ × ℕ)) := fun y hy z hz =>
    List.inj_on_of_nodup_map hw'.1 (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hz)
  rw [toFinset_append_singleton]
  exact ((rowInv_rskList hw.1 hw'.1).1.step hfst hsnd hinj rfl).1 j

/-- Adding columns at the end only enlarges the antichains. -/
theorem invLayer_subset_append {w₁ w₂ : List (ℕ × ℕ)}
    (hw : (w₁ ++ w₂).Pairwise fun p q => p.1 < q.1) (hw' : ((w₁ ++ w₂).map Prod.snd).Nodup)
    (j : ℕ) : invLayer w₁.toFinset j ⊆ invLayer (w₁ ++ w₂).toFinset j := by
  induction w₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton w₂ y ih =>
    rw [← List.append_assoc] at hw hw' ⊢
    have hsub : (w₁ ++ w₂).Sublist (w₁ ++ w₂ ++ [y]) := List.sublist_append_left _ _
    refine (ih (hw.sublist hsub) (hw'.sublist (hsub.map _))).trans ?_
    rw [invLayer_append_singleton hw hw']
    split_ifs
    · exact subset_insert _ _
    · exact le_rfl

/-- The column `T[k]` is inserted into the first row of the tableau built from the earlier
columns at the index of its antichain. -/
theorem head?_insertionPath_rskList_take {T : List (ℕ × ℕ)}
    (hT : T.Pairwise fun p q => p.1 < q.1) (hT' : (T.map Prod.snd).Nodup) {k i : ℕ}
    (hk : k < T.length) (hi : T[k] ∈ invLayer T.toFinset i) :
    (insertionPath (rskList (T.take k)).1 T[k].2).head? = some (0, i) := by
  have hsplit : (T.take k ++ [T[k]]) ++ T.drop (k + 1) = T := by
    conv_rhs => rw [← List.take_append_drop (k + 1) T]
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  have hT2 : ((T.take k ++ [T[k]]) ++ T.drop (k + 1)).Pairwise fun p q => p.1 < q.1 := by
    rwa [hsplit]
  have hT2' : (((T.take k ++ [T[k]]) ++ T.drop (k + 1)).map Prod.snd).Nodup := by
    rwa [hsplit]
  have hsub : (T.take k ++ [T[k]]).Sublist ((T.take k ++ [T[k]]) ++ T.drop (k + 1)) :=
    List.sublist_append_left _ _
  have hmem := (invLayer_append_singleton (hT2.sublist hsub) (hT2'.sublist (hsub.map _))
    (((rskList (T.take k)).1.headD []).takeWhile fun a => !rskLt T[k].2 a).length)
  rw [if_pos rfl] at hmem
  have hmem' := invLayer_subset_append hT2 hT2' _ (hmem ▸ mem_insert_self _ _)
  rw [hsplit] at hmem'
  rw [insertionPath, head?_insertionPathBy, eq_of_mem_invLayer _ hmem' hi]

/-! ### The two-line array of a matrix with distinct `u`'s and `v`'s -/

/-- The set of columns of the two-line array `w_A` is the support of `A`. -/
theorem toFinset_twoLineArray (A : ℕ × ℕ →₀ ℕ) : (twoLineArray A).toFinset = A.support := by
  ext p
  simp only [twoLineArray, List.mem_toFinset, List.mem_map, Multiset.mem_sort,
    Multiset.mem_map, Finsupp.mem_toMultiset]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact hq
  · intro hp
    exact ⟨toLex p, ⟨p, hp, rfl⟩, rfl⟩

/-- If `w_A` has distinct `u`'s and `v`'s, its top entries are strictly increasing. -/
theorem pairwise_fst_lt_twoLineArray {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A) :
    (twoLineArray A).Pairwise fun p q => p.1 < q.1 := by
  have h1 : (twoLineArray A).Pairwise fun p q => toLex p ≤ toLex q := by
    unfold twoLineArray
    rw [List.pairwise_map]
    exact Multiset.pairwise_sort (A.toMultiset.map toLex) (· ≤ ·)
  have h2 : (twoLineArray A).Pairwise fun p q => p.1 ≠ q.1 :=
    List.pairwise_map.mp hA.1
  refine (h1.and h2).imp ?_
  rintro p q ⟨hle, hne⟩
  rcases Prod.Lex.toLex_le_toLex.mp hle with h | ⟨h, -⟩
  · exact h
  · exact absurd h hne

/-- If `w_A` has distinct `u`'s and `v`'s, distinct elements of the support of `A` have distinct
second coordinates. -/
theorem injOn_snd_support {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A) :
    Set.InjOn Prod.snd (A.support : Set (ℕ × ℕ)) := by
  intro y hy z hz
  rw [← toFinset_twoLineArray, Finset.mem_coe, List.mem_toFinset] at hy hz
  exact List.inj_on_of_nodup_map hA.2 hy hz

/-- If `w_A` has distinct `u`'s and `v`'s and `A →RSK (P, Q)`, the first rows of `P` and `Q`
are described by the antichains of the support of `A` as in `RowInv`. -/
theorem rowInv_rsk {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A) :
    RowInv A.support ((rsk A).1.headD []) ((rsk A).2.headD []) := by
  have h := (rowInv_rskList (pairwise_fst_lt_twoLineArray hA) hA.2).1
  rwa [toFinset_twoLineArray] at h

end

/-! ### Lemma 7.13.3 and Lemma 7.13.4 -/

/-- Lemma 7.13.3 (p. 325): the map `φ : I(A) → I(Aᵗ)`, `φ(ab) = ba`, is an isomorphism of posets.
(The book states it when `w_A` has distinct `u`'s and `v`'s; it holds for every `A`.) -/
@[enumerative_combinatorics "lem_7_13_3"]
theorem exists_orderIso_inversionPoset_transposeMat (A : ℕ × ℕ →₀ ℕ) :
    ∃ φ : InversionPoset A ≃o InversionPoset (transposeMat A),
      ∀ p : InversionPoset A, (φ p).1 = p.1.swap := by
  let e : InversionPoset A ≃ InversionPoset (transposeMat A) :=
    { toFun := fun p => ⟨p.1.swap, (mem_support_transposeMat_iff A _).2 (by simp [p.2])⟩
      invFun := fun q => ⟨q.1.swap, (mem_support_transposeMat_iff A _).1 q.2⟩
      left_inv := fun p => Subtype.ext p.1.swap_swap
      right_inv := fun q => Subtype.ext q.1.swap_swap }
  refine ⟨⟨e, ?_⟩, fun p => rfl⟩
  intro p q
  change (e p = e q ∨ InvLT (e p).1 (e q).1) ↔ (p = q ∨ InvLT p.1 q.1)
  rw [e.injective.eq_iff]
  exact or_congr_right and_comm

/-- Since each `Iᵢ` is an antichain of `I(A)`, its elements can be labelled as in (7.48) so that
(7.49) `u_{i1} < ⋯ < u_{in_i}` and `v_{i1} > ⋯ > v_{in_i}` (p. 325): if `w_A` has distinct `u`'s
and `v`'s, the list `invLayerList A.support i` has strictly increasing first and strictly
decreasing second coordinates. -/
@[enumerative_combinatorics "lem_7_13_p325_eq7_49"]
theorem pairwise_invLayerList {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A) (i : ℕ) :
    (invLayerList A.support i).Pairwise fun p q => p.1 < q.1 ∧ q.2 < p.2 := by
  have hmemTwo : ∀ p, p ∈ twoLineArray A ↔ p ∈ A.support := by
    intro p
    simp only [twoLineArray, List.mem_map, Multiset.mem_sort, Multiset.mem_map,
      Finsupp.mem_toMultiset]
    exact ⟨fun ⟨_, ⟨_, hq, rfl⟩, rfl⟩ => hq, fun hp => ⟨toLex p, ⟨p, hp, rfl⟩, rfl⟩⟩
  have hremSub : ∀ j, invRemaining A.support j ⊆ A.support := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact Finset.sdiff_subset.trans ih
  have hsub : invLayer A.support i ⊆ A.support :=
    (Finset.filter_subset _ _).trans (hremSub i)
  have hanti : ∀ p ∈ invLayer A.support i, ∀ q ∈ invLayer A.support i, ¬ InvLT p q := by
    intro p hp q hq
    rw [invLayer, invMinimals, Finset.mem_filter] at hp hq
    exact hq.2 p hp.1
  rw [invLayerList]
  set L := ((invLayer A.support i).map toLex.toEmbedding).sort (· ≤ ·) with hL
  have hpw : L.Pairwise fun a b => a ≤ b ∧ a ≠ b :=
    (Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)
  have hmemL : ∀ a ∈ L, ofLex a ∈ invLayer A.support i := by
    intro a ha
    rw [hL, Finset.mem_sort, Finset.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    simpa using hb
  rw [List.pairwise_map]
  refine hpw.imp_of_mem fun {a b} ha hb ⟨hab, hne⟩ => ?_
  have hpa := hmemL a ha
  have hpb := hmemL b hb
  have hneq : ofLex a ≠ ofLex b := fun h => hne (by simpa using congrArg toLex h)
  have h1 : (ofLex a).1 ≠ (ofLex b).1 := fun h =>
    hneq (List.inj_on_of_nodup_map hA.1 ((hmemTwo _).2 (hsub hpa)) ((hmemTwo _).2 (hsub hpb)) h)
  have h2 : (ofLex a).2 ≠ (ofLex b).2 := fun h =>
    hneq (List.inj_on_of_nodup_map hA.2 ((hmemTwo _).2 (hsub hpa)) ((hmemTwo _).2 (hsub hpb)) h)
  have hlt1 : (ofLex a).1 < (ofLex b).1 :=
    (Prod.Lex.le_iff.1 hab).resolve_right fun h => h1 h.1
  exact ⟨hlt1, not_le.1 fun hcon => hanti _ hpa _ hpb ⟨hlt1, hcon.lt_of_ne h2⟩⟩

/-- The antichains of an initial part of the inversion poset (proof of Lemma 7.13.4, pp. 325-326):
keeping only the vertices `ab` with `a < m`, the `i`-th antichain is the `i`-th antichain of the
whole poset with the vertices `ab`, `a ≥ m`, removed. In particular deleting the last columns of a
two-line array deletes them from their antichains and changes no other antichain. -/
@[enumerative_combinatorics "lem_7_13_p325_layer_prefix"]
theorem invLayer_filter_fst_lt (S : Finset (ℕ × ℕ)) (m i : ℕ) :
    invLayer (S.filter fun p => p.1 < m) i = (invLayer S i).filter fun p => p.1 < m := by
  have hP : ∀ p q, InvLT q p → p.1 < m → q.1 < m := fun p q h hp => h.1.trans hp
  have hmin : ∀ T, invMinimals (T.filter fun p => p.1 < m) =
      (invMinimals T).filter fun p => p.1 < m :=
    fun T => filter_minimals_of_downward (fun p => p.1 < m) hP T
  have hrem : ∀ j, invRemaining (S.filter fun p => p.1 < m) j =
      (invRemaining S j).filter fun p => p.1 < m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [invRemaining, invRemaining, ih, hmin]
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
  rw [invLayer, invLayer, hrem, hmin]

/-- Lemma 7.13.4, first row of `P` (p. 325): if `w_A` has distinct `u`'s and `v`'s, the antichains
`I₁, …, I_d` are labelled as in (7.49) and `A →RSK (P, Q)`, then the first row of `P` is
`v_{1n₁} v_{2n₂} ⋯ v_{dn_d}`, the last (smallest) `v` of each antichain. -/
@[enumerative_combinatorics "lem_7_13_4a"]
theorem rsk_fst_head_eq_invLayerList {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A) :
    (rsk A).1.headD [] = (List.range (numInvLayers A.support)).map
      fun i => ((invLayerList A.support i).getLastD (0, 0)).2 := by
  have h := rowInv_rsk hA
  have hlen := h.numInvLayers_eq (injOn_snd_support hA)
  apply List.ext_getElem (by simp [hlen])
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact (h.getLastD_invLayerList_snd (pairwise_invLayerList hA n)
    (List.getElem?_eq_getElem h1)).symm

/-- Lemma 7.13.4, first row of `Q` (p. 325): if `w_A` has distinct `u`'s and `v`'s, the antichains
`I₁, …, I_d` are labelled as in (7.49) and `A →RSK (P, Q)`, then the first row of `Q` is
`u_{11} u_{21} ⋯ u_{d1}`, the first (smallest) `u` of each antichain. -/
@[enumerative_combinatorics "lem_7_13_4b"]
theorem rsk_snd_head_eq_invLayerList {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A) :
    (rsk A).2.headD [] = (List.range (numInvLayers A.support)).map
      fun i => ((invLayerList A.support i).headD (0, 0)).1 := by
  have h := rowInv_rsk hA
  have hlen := h.numInvLayers_eq (injOn_snd_support hA)
  apply List.ext_getElem (by rw [List.length_map, List.length_range, hlen, h.length_eq])
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact (h.headD_invLayerList_fst (pairwise_invLayerList hA n)
    (List.getElem?_eq_getElem h1)).symm

/-- Lemma 7.13.4, "Moreover" (p. 325): if `w_A` has distinct `u`'s and `v`'s and its column
`(u_k, v_k)` lies in the antichain `Iᵢ`, then in the RSK algorithm `v_k` is inserted into the
`i`-th column of the first row of `P(k - 1)`: the insertion path of `v_k` into the tableau built
from the earlier columns starts in row `0`, column `i`. Here the column of `w_A` has the `0`-based
index `k`, the antichain is `invLayer A.support i` (the book's `I_{i+1}`) and the column of the
first row is `0`-based. -/
@[enumerative_combinatorics "lem_7_13_4c"]
theorem insertionPath_head_eq_of_mem_invLayer {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A)
    {k i : ℕ} (hk : k < (twoLineArray A).length)
    (hi : (twoLineArray A)[k] ∈ invLayer A.support i) :
    (insertionPath (rskList ((twoLineArray A).take k)).1 (twoLineArray A)[k].2).head? =
      some (0, i) := by
  rw [← toFinset_twoLineArray] at hi
  exact head?_insertionPath_rskList_take (pairwise_fst_lt_twoLineArray hA) hA.2
    hk hi

end EnumerativeCombinatorics
