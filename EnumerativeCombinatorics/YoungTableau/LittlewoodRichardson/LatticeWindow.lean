/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.ReadingOrder
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Rectify
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideTableau
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideReverse
public import EnumerativeCombinatorics.YoungTableau.Knuth.TwoRowExchange
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideKnuth
public import EnumerativeCombinatorics.YoungTableau.Evacuation.DeltaOperator
public import EnumerativeCombinatorics.YoungTableau.Evacuation.PosetEvacuation
public import EnumerativeCombinatorics.YoungTableau.Evacuation.PermSharp
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.RestrictEntries
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Relabel
public import EnumerativeCombinatorics.YoungTableau.Evacuation.PermSharpRSK
public import EnumerativeCombinatorics.YoungTableau.RowColumnInsertion
public import EnumerativeCombinatorics.YoungTableau.PartitionYoungDiagram
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.HorizontalStrip
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.Standardization

/-!
# The window lemma for the Littlewood-Richardson rule

The step of the proof of Lemma A1.3.6 in Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 434, that "the standardization map translates [the lattice condition] into
(A1.150)": for a semistandard tableau `L` of type `ν` and every `i`, the partial tableaux of
`st(L)` and of `P_ν` formed by the entries `N_i ≤ x < N_{i+2}` are jeu de taquin equivalent if and
only if every initial factor of the reverse reading word of `L` has at least as many letters `i`
as letters `i + 1`.

Both partial tableaux are tableaux with distinct entries, and two such tableaux are jeu de taquin
equivalent exactly when their reading words are Knuth equivalent (through their rectifications).
The reading word of the window of `P_ν` is the run `N_{i+1}, …, N_{i+2} - 1` followed by the run
`N_i, …, N_{i+1} - 1`; the reading word `u` of the window of `st(L)` is a shuffle of the same two
increasing runs. Such a shuffle is Knuth equivalent to the two runs, large one first, if and only
if every final factor of `u` has at most as many large letters as small ones: in one direction by
explicit Knuth moves, in the other because a longest increasing subsequence of the two runs has
length `N_{i+1} - N_i`, while a final factor with more large than small letters gives a longer
increasing subsequence of `u`. Reading `u` backwards turns this into the lattice condition.

## Main results

* `jdtEquiv_restrictEntries_standardization_iff`: the window lemma.
* `jdtEquiv_iff_knuthEquiv_readingWord`: tableaux with distinct entries are jeu de
  taquin equivalent if and only if their reading words are Knuth equivalent.
* `knuthEquiv_filter_append_filter`, `countP_drop_le_of_knuthEquiv`: the
  Knuth class of a shuffle of two increasing words.
* `readingWord_restrictEntries`: the reading word of a partial tableau is a subword of
  the reading word.

## Implementation notes

Cells are `0`-indexed `(row, column)` pairs, row `0` on top, and entries `0, 1, …` stand for the
book's `1, 2, …`, so the book's window `N_{i-1} + 1, …, N_{i+1}` is `N_i ≤ x < N_{i+2}` here. 

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][Stanley1999], Appendix 1, Section A1.3.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### Words that shuffle a small and a large increasing word -/

/-- A word `A L S'` with `A S'` increasing, `L` increasing, every letter of `A S'` below every
letter of `L` and `|L| ≤ |S'|` is Knuth equivalent to `L A S'`. -/
theorem knuthEquiv_append_append_swap {A L S : List ℕ} (hAS : (A ++ S).Pairwise (· < ·))
    (hL : L.Pairwise (· < ·)) (hlt : ∀ a ∈ A ++ S, ∀ b ∈ L, a < b)
    (hlen : L.length ≤ S.length) : KnuthEquiv (A ++ L ++ S) (L ++ A ++ S) := by
  induction L generalizing A S with
  | nil =>
    simp only [List.append_nil, List.nil_append]
    exact Relation.EqvGen.refl _
  | cons l L ih =>
    obtain ⟨t, S, rfl⟩ : ∃ t S', S = t :: S' := by
      cases S with
      | nil => simp at hlen
      | cons t S' => exact ⟨t, S', rfl⟩
    have htl : t < l := hlt t (by simp) l (by simp)
    have h₁ : KnuthEquiv (A ++ (l :: (L ++ [t])) ++ S) (A ++ (l :: t :: L) ++ S) :=
      KnuthEquiv.append_append (knuthEquiv_cons_append_singleton L htl hL) A S
    have hAt : (A ++ [t]).Pairwise (· < ·) :=
      List.pairwise_append.2 ⟨(List.pairwise_append.1 hAS).1, by simp, fun a ha b hb => by
        simp only [List.mem_singleton] at hb
        subst hb
        exact (List.pairwise_append.1 hAS).2.2 a ha b (by simp)⟩
    have h₂ : KnuthEquiv (A ++ l :: t :: (L ++ S)) (l :: (A ++ t :: (L ++ S))) :=
      knuthEquiv_append_cons_cons A (L ++ S) hAt htl
    have h₃ : KnuthEquiv (A ++ [t] ++ L ++ S) (L ++ (A ++ [t]) ++ S) :=
      ih (A := A ++ [t]) (S := S) (by simpa using hAS) (List.pairwise_cons.1 hL).2
        (fun a ha b hb => hlt a (by simpa using ha) b (by simp [hb]))
        (by simpa using hlen)
    have h₃' := KnuthEquiv.cons h₃ l
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ h₃' ⊢
    exact Relation.EqvGen.trans _ _ _ h₁ (Relation.EqvGen.trans _ _ _ h₂ h₃')

/-- A word whose letters `< m` increase and whose letters `≥ m` increase, and whose every final
factor has at most as many letters `≥ m` as letters `< m`, is Knuth equivalent to its letters
`≥ m` followed by its letters `< m`. -/
theorem knuthEquiv_filter_append_filter {m : ℕ} {u : List ℕ}
    (hS : (u.filter (· < m)).Pairwise (· < ·)) (hL : (u.filter (m ≤ ·)).Pairwise (· < ·))
    (hb : ∀ j, (u.drop j).countP (m ≤ ·) ≤ (u.drop j).countP (· < m)) :
    KnuthEquiv u (u.filter (m ≤ ·) ++ u.filter (· < m)) := by
  induction u with
  | nil => exact Relation.EqvGen.refl _
  | cons c u ih =>
    have hS' : (u.filter (· < m)).Pairwise (· < ·) :=
      hS.sublist ((List.sublist_cons_self c u).filter _)
    have hL' : (u.filter (m ≤ ·)).Pairwise (· < ·) :=
      hL.sublist ((List.sublist_cons_self c u).filter _)
    have ih := (ih hS' hL' fun j => by simpa using hb (j + 1)).cons c
    by_cases hc : c < m
    · have hlen : (u.filter (m ≤ ·)).length ≤ (u.filter (· < m)).length := by
        simpa [List.countP_eq_length_filter] using hb 1
      have hsw := knuthEquiv_append_append_swap (A := [c]) (L := u.filter (m ≤ ·))
        (S := u.filter (· < m)) (by simpa [List.filter_cons, hc] using hS) hL'
        (fun x hx y hy => by
          simp only [List.singleton_append, List.mem_cons, List.mem_filter,
            decide_eq_true_eq] at hx hy
          rcases hx with rfl | hx
          · exact hc.trans_le hy.2
          · exact hx.2.trans_le hy.2) hlen
      simp only [List.filter_cons, hc, decide_true, not_le.2 hc, decide_false,
        if_true, Bool.false_eq_true, if_false]
      simp only [List.append_assoc, List.cons_append] at hsw
      exact Relation.EqvGen.trans _ _ _ ih hsw
    · simp only [List.filter_cons, hc, decide_false, not_lt.1 hc, decide_true,
        if_true, Bool.false_eq_true, if_false, List.cons_append]
      exact ih

/-- An increasing sublist of a word is no longer than its longest increasing subsequence. -/
theorem length_le_maxIncUnionLength_of_sublist {l u : List ℕ} (h : l.Sublist u)
    (hl : l.Pairwise (· < ·)) : l.length ≤ maxIncUnionLength u.get 1 := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 h
  have key := card_biUnion_le_maxIncUnionLength u.get
    (fun _ : Fin 1 => univ.map f.toEmbedding) fun _ => by
      intro a ha b hb hab
      simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨i', rfl⟩ := hb
      simp only [RelEmbedding.coe_toEmbedding] at hab ⊢
      rw [← hf, ← hf]
      exact List.pairwise_iff_get.1 hl i i' (f.lt_iff_lt.1 hab)
  simpa using key

/-- The two-row filling of the letters `< m` of a word above its letters `≥ m` is a tableau with
distinct entries, if both increase, the second is nonempty and no longer than the first. -/
theorem isDistinctTableau_filter_lt_filter_le {m : ℕ} {u : List ℕ}
    (hS : (u.filter (· < m)).Pairwise (· < ·)) (hL : (u.filter (m ≤ ·)).Pairwise (· < ·))
    (hlen : (u.filter (m ≤ ·)).length ≤ (u.filter (· < m)).length)
    (hLne : u.filter (m ≤ ·) ≠ []) : IsDistinctTableau [u.filter (· < m), u.filter (m ≤ ·)] := by
  have hSne : u.filter (· < m) ≠ [] := by
    intro he
    rw [he] at hlen
    exact hLne (List.eq_nil_of_length_eq_zero (by simpa using hlen))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    refine List.nodup_append.2 ⟨hS.imp ne_of_lt, hL.imp ne_of_lt, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact (ha.2.trans_le hb.2).ne
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hSne, hS⟩
    · exact ⟨hLne, hL⟩
  · simpa using hlen
  · intro i k hk
    rcases i with _ | i
    · simp only [List.getD_cons_succ, List.getD_cons_zero] at hk ⊢
      have h₁ := getD_mem (hk.trans_le hlen)
      have h₂ := getD_mem hk
      simp only [List.mem_filter, decide_eq_true_eq] at h₁ h₂
      exact h₁.2.trans_le h₂.2
    · simp at hk

/-- Conversely, if such a word, with no more letters `≥ m` than letters `< m`, is Knuth
equivalent to its letters `≥ m` followed by its letters `< m`, then every final factor has at
most as many letters `≥ m` as letters `< m`: otherwise its longest increasing subsequence would be
longer than that of the two-row word. -/
theorem countP_drop_le_of_knuthEquiv {m : ℕ} {u : List ℕ}
    (hS : (u.filter (· < m)).Pairwise (· < ·)) (hL : (u.filter (m ≤ ·)).Pairwise (· < ·))
    (hlen : (u.filter (m ≤ ·)).length ≤ (u.filter (· < m)).length)
    (h : KnuthEquiv u (u.filter (m ≤ ·) ++ u.filter (· < m))) (j : ℕ) :
    (u.drop j).countP (m ≤ ·) ≤ (u.drop j).countP (· < m) := by
  by_contra! hlt
  have htd := List.take_append_drop j u
  have hsplit : ∀ p : ℕ → Bool, (u.filter p).length =
      ((u.take j).filter p).length + ((u.drop j).filter p).length := fun p => by
    conv_lhs => rw [← htd]
    rw [List.filter_append, List.length_append]
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hlt
  have hLne : u.filter (m ≤ ·) ≠ [] := by
    intro he
    have := hsplit (m ≤ ·)
    rw [he] at this
    simp only [List.length_nil] at this
    omega
  have hLIS :=
    maxIncUnionLength_readingWord (isDistinctTableau_filter_lt_filter_le hS hL hlen hLne) 1
  have hrw : readingWord [u.filter (· < m), u.filter (m ≤ ·)] =
      u.filter (m ≤ ·) ++ u.filter (· < m) := by
    simp [readingWord]
  rw [hrw, ← h.maxIncUnionLength_eq 1] at hLIS
  simp only [range_one, sum_singleton, List.getD_cons_zero] at hLIS
  have hsub : ((u.take j).filter (· < m) ++ (u.drop j).filter (m ≤ ·)).Sublist u := by
    have := (List.filter_sublist (l := u.take j) (p := (· < m))).append
      (List.filter_sublist (l := u.drop j) (p := (m ≤ ·)))
    rwa [htd] at this
  have hpw : ((u.take j).filter (· < m) ++ (u.drop j).filter (m ≤ ·)).Pairwise (· < ·) := by
    refine List.pairwise_append.2 ⟨hS.sublist ((List.take_sublist j u).filter _),
      hL.sublist ((List.drop_sublist j u).filter _), fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact ha.2.trans_le hb.2
  have hle := length_le_maxIncUnionLength_of_sublist hsub hpw
  rw [hLIS, List.length_append] at hle
  have := hsplit (· < m)
  omega

/-! ### Initial factors of the reverse, final factors of the word -/

/-- A count inequality holds in every initial factor of the reverse of a word if and only if it
holds in every final factor of the word. -/
theorem forall_count_take_reverse_iff (l : List ℕ) (a b : ℕ) :
    (∀ j, (l.reverse.take j).count a ≤ (l.reverse.take j).count b) ↔
      ∀ j, (l.drop j).count a ≤ (l.drop j).count b := by
  refine ⟨fun h j => ?_, fun h j => ?_⟩
  · by_cases hj : j ≤ l.length
    · have := h (l.length - j)
      rwa [List.take_reverse, List.count_reverse, List.count_reverse,
        Nat.sub_sub_self hj] at this
    · simp [List.drop_eq_nil_of_le (not_le.1 hj).le]
  · rw [List.take_reverse, List.count_reverse, List.count_reverse]
    exact h _

/-- A count inequality between the letters `a` and `b` holds in every final factor of a word if
and only if it holds in every final factor of its subword of the letters satisfying `p`, if `a`
and `b` satisfy `p`. -/
theorem forall_count_drop_filter_iff (l : List ℕ) {a b : ℕ} {p : ℕ → Bool} (ha : p a)
    (hb : p b) :
    (∀ j, ((l.filter p).drop j).count a ≤ ((l.filter p).drop j).count b) ↔
      ∀ j, (l.drop j).count a ≤ (l.drop j).count b := by
  have hcnt : ∀ t : List ℕ, (t.filter p).count a = t.count a ∧ (t.filter p).count b = t.count b :=
    fun t => ⟨by rw [List.count_filter ha], by rw [List.count_filter hb]⟩
  have key : ∀ t : List ℕ, (∀ j, (t.drop j).count a ≤ (t.drop j).count b) ↔
      t.count a ≤ t.count b ∧ ∀ j, ((t.drop 1).drop j).count a ≤ ((t.drop 1).drop j).count b :=
    fun t => ⟨fun h => ⟨h 0, fun j => by simpa [List.drop_drop, Nat.add_comm] using h (j + 1)⟩,
      fun h j => by
        rcases j with _ | j
        · exact h.1
        · simpa [List.drop_drop, Nat.add_comm] using h.2 j⟩
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [key (c :: l), List.drop_one, List.tail_cons]
    by_cases hc : p c
    · have hf : (c :: l).filter p = c :: l.filter p := by rw [List.filter_cons, if_pos hc]
      rw [hf, key, List.drop_one, List.tail_cons, ← hf, (hcnt (c :: l)).1, (hcnt (c :: l)).2]
      exact and_congr Iff.rfl ih
    · have hf : (c :: l).filter p = l.filter p := by rw [List.filter_cons, if_neg hc]
      rw [hf]
      refine ⟨fun h => ⟨?_, ih.1 h⟩, fun h => ih.2 h.2⟩
      have h0 := h 0
      rw [List.drop_zero, (hcnt l).1, (hcnt l).2] at h0
      rw [List.count_cons, List.count_cons]
      have hca : (c == a) = false := beq_eq_false_iff_ne.2 fun h => hc (h ▸ ha)
      have hcb : (c == b) = false := beq_eq_false_iff_ne.2 fun h => hc (h ▸ hb)
      simpa [hca, hcb] using h0

/-! ### Jeu de taquin equivalence of tableaux through reading words -/

/-- Two tableaux with distinct entries are jeu de taquin equivalent if and only if their reading
words are Knuth equivalent (Corollary A1.2.5, for tableaux that need not be standard): both
directions go through the rectifications. -/
theorem jdtEquiv_iff_knuthEquiv_readingWord {F G : SkewFilling} (hF : F.IsTableau)
    (hG : G.IsTableau) : JdtEquiv F G ↔ KnuthEquiv F.readingWord G.readingWord := by
  refine ⟨fun h => (knuthEquiv_readingWord_of_jdtEquiv hF h).symm, fun h => ?_⟩
  obtain ⟨hFt, hFs, hFj, -⟩ := rectify_spec hF
  obtain ⟨hGt, hGs, hGj, -⟩ := rectify_spec hG
  have hk : KnuthEquiv (rectify F).readingWord (rectify G).readingWord :=
    (knuthEquiv_readingWord_rectify hF).trans (h.trans (knuthEquiv_readingWord_rectify hG).symm)
  rw [SkewFilling.eq_of_isStraight_of_knuthEquiv hFt hFs hGt hGs hk] at hFj
  exact hFj.trans (JdtEquiv.symm hG hGj)

/-! ### Reading words as lists of cells -/

/-- The cells of `S` in the reading order of Definition A1.1.5, with rows below `R` and columns
below `C`: the rows from `R - 1` up to `0`, each row from left to right. -/
def cellReadingOrder (R C : ℕ) (S : Finset (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range R).reverse.flatMap fun i =>
    ((List.range C).filter fun j => decide ((i, j) ∈ S)).map fun j => (i, j)

/-- The reading order lists cells of `S` only. -/
theorem mem_of_mem_cellReadingOrder {R C : ℕ} {S : Finset (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx : x ∈ cellReadingOrder R C S) : x ∈ S := by
  simp only [cellReadingOrder, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hx
  obtain ⟨i, -, j, ⟨-, hj⟩, rfl⟩ := hx
  exact hj

/-- The reading word is the list of entries along the reading order of the cells. -/
theorem readingWord_eq_map_cellReadingOrder (F : SkewFilling) :
    F.readingWord =
      (cellReadingOrder (F.cells.sup Prod.fst + 1) (F.cells.sup Prod.snd + 1) F.cells).map
        F.entry := by
  simp only [SkewFilling.readingWord, cellReadingOrder, List.map_flatMap, List.map_map]
  rfl

/-- Rows beyond the cells add nothing to the reading order. -/
theorem cellReadingOrder_add_rows {R C : ℕ} {S : Finset (ℕ × ℕ)} (hR : ∀ c ∈ S, c.1 < R)
    (k : ℕ) : cellReadingOrder (R + k) C S = cellReadingOrder R C S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, cellReadingOrder, cellReadingOrder, ← Nat.add_assoc, List.range_succ,
      List.reverse_append, List.flatMap_append]
    convert List.nil_append _
    simp only [List.reverse_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
    exact fun j _ hj => absurd (hR _ hj) (by simp)

/-- Columns beyond the cells add nothing to the reading order. -/
theorem cellReadingOrder_add_cols {R C : ℕ} {S : Finset (ℕ × ℕ)} (hC : ∀ c ∈ S, c.2 < C)
    (k : ℕ) : cellReadingOrder R (C + k) S = cellReadingOrder R C S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, cellReadingOrder, cellReadingOrder, ← Nat.add_assoc]
    refine List.flatMap_congr fun i _ => ?_
    have hnil : List.filter (fun j => decide ((i, j) ∈ S)) [C + k] = [] := by
      simp only [List.filter_eq_nil_iff, List.mem_singleton, decide_eq_true_eq]
      rintro j rfl hj
      exact absurd (hC _ hj) (by simp)
    rw [List.range_succ, List.filter_append, hnil, List.append_nil]

/-- The reading order does not depend on the bounds, as long as they bound the cells. -/
theorem cellReadingOrder_eq {R C R' C' : ℕ} {S : Finset (ℕ × ℕ)} (hR : ∀ c ∈ S, c.1 < R)
    (hC : ∀ c ∈ S, c.2 < C) (hR' : ∀ c ∈ S, c.1 < R') (hC' : ∀ c ∈ S, c.2 < C') :
    cellReadingOrder R C S = cellReadingOrder R' C' S := by
  have h₁ : ∀ {R R'}, (∀ c ∈ S, c.1 < R) → R ≤ R' → ∀ C,
      cellReadingOrder R' C S = cellReadingOrder R C S := fun hR hle C => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact cellReadingOrder_add_rows hR k
  have h₂ : ∀ {C C'}, (∀ c ∈ S, c.2 < C) → C ≤ C' → ∀ R,
      cellReadingOrder R C' S = cellReadingOrder R C S := fun hC hle R => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact cellReadingOrder_add_cols hC k
  rw [← h₁ hR (le_max_left R R') C, ← h₁ hR' (le_max_right R R') C',
    ← h₂ hC (le_max_left C C'), ← h₂ hC' (le_max_right C C')]

/-- The reading order of a subset is the subsequence of the reading order. -/
theorem cellReadingOrder_filter (R C : ℕ) (S : Finset (ℕ × ℕ)) (q : ℕ × ℕ → Prop)
    [DecidablePred q] :
    cellReadingOrder R C (S.filter q) = (cellReadingOrder R C S).filter fun c => decide (q c) := by
  rw [cellReadingOrder, cellReadingOrder, List.filter_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.filter_map, List.filter_filter]
  congr 1
  refine List.filter_congr fun j _ => ?_
  simp [and_comm]

/-- The rows of the cells of `S` are below `sup + 1`. -/
theorem fst_lt_sup_add_one {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ S) :
    c.1 < S.sup Prod.fst + 1 :=
  Nat.lt_succ_of_le (le_sup (f := Prod.fst) hc)

/-- The columns of the cells of `S` are below `sup + 1`. -/
theorem snd_lt_sup_add_one {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ S) :
    c.2 < S.sup Prod.snd + 1 :=
  Nat.lt_succ_of_le (le_sup (f := Prod.snd) hc)

/-- The reading word along any bounds of the cells. -/
theorem readingWord_eq_map_cellReadingOrder_of_bounds (F : SkewFilling) {R C : ℕ}
    (hR : ∀ c ∈ F.cells, c.1 < R) (hC : ∀ c ∈ F.cells, c.2 < C) :
    F.readingWord = (cellReadingOrder R C F.cells).map F.entry := by
  rw [readingWord_eq_map_cellReadingOrder,
    cellReadingOrder_eq (fun _ => fst_lt_sup_add_one) (fun _ => snd_lt_sup_add_one) hR hC]

/-! ### The tableau `P_ν` as a filling -/

variable {lam mu : YoungDiagram}

/-- The entry of `P_ν` on a cell of `ν`. -/
theorem rowFilling_entry_of_mem (nu : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ nu.cells) :
    (rowFilling nu).entry c = lexRank nu.cells c := by
  change (if c ∈ nu.cells then (if (c.1, c.2) ∈ nu then lexRank nu.cells (c.1, c.2) else 0)
    else 0) = _
  rw [if_pos hc, if_pos (by simpa using hc)]

/-- The tableau `P_ν`, as a filling, is a tableau with distinct entries. -/
theorem isTableau_rowFilling (nu : YoungDiagram) : (rowFilling nu).IsTableau := by
  have hcells : (rowFilling nu).cells = nu.cells := rfl
  refine ⟨⟨nu, ⊥, bot_le, by simp [hcells]⟩, fun r j j' hj hj' hjj' => ?_,
    fun r r' j hr hr' hrr' => ?_, fun c hc d hd hcd => ?_⟩
  · rw [rowFilling_entry_of_mem nu hj, rowFilling_entry_of_mem nu hj']
    exact lexRank_lt_lexRank hj (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hjj'⟩))
  · rw [rowFilling_entry_of_mem nu hr, rowFilling_entry_of_mem nu hr']
    exact lexRank_lt_lexRank hr (Prod.Lex.toLex_lt_toLex.2 (Or.inl hrr'))
  · rw [mem_coe] at hc hd
    rw [rowFilling_entry_of_mem nu hc, rowFilling_entry_of_mem nu hd] at hcd
    exact lexRank_injOn _ hc hd hcd

/-! ### The partial sums `N_i` -/

/-- An entry in the block `N_v ≤ s < N_{v+1}` is below `N_k` if and only if `v < k`. -/
theorem lt_rowStart_iff {nu : YoungDiagram} {v s : ℕ} (h₁ : rowStart nu v ≤ s)
    (h₂ : s < rowStart nu (v + 1)) (k : ℕ) : s < rowStart nu k ↔ v < k :=
  ⟨fun h => not_le.1 fun hk => not_le.2 h ((rowStart_mono nu hk).trans h₁),
    fun h => h₂.trans_le (rowStart_mono nu h)⟩

/-! ### The reading word of a window of `P_ν` -/

/-- The reading word of `P_ν`: the rows `range' N_r ν_r` from the bottom row up. -/
theorem readingWord_rowFilling (nu : YoungDiagram) (k : ℕ) :
    (rowFilling nu).readingWord = (List.range (nu.colLen 0 + k)).reverse.flatMap fun r =>
      List.range' (rowStart nu r) (nu.rowLen r) := by
  have hrow : ∀ r, ((List.range (nu.rowLen r)).map fun j => (rowFilling nu).entry (r, j)) =
      List.range' (rowStart nu r) (nu.rowLen r) := fun r => by
    rw [List.range'_eq_map_range]
    refine List.map_congr_left fun j hj => ?_
    have hmem : (r, j) ∈ nu := YoungDiagram.mem_iff_lt_rowLen.2 (List.mem_range.1 hj)
    change (if (r, j) ∈ nu.cells then rowReadingTableau nu r j else 0) = _
    rw [if_pos (by simpa using hmem), rowReadingTableau_apply_eq_rowStart_add nu hmem]
  have hext : ((List.range k).map (nu.colLen 0 + ·)).reverse.flatMap
      (fun r => List.range' (rowStart nu r) (nu.rowLen r)) = [] :=
    List.flatMap_eq_nil_iff.2 fun r hr => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hr)
      have : nu.rowLen (nu.colLen 0 + t) = 0 := by
        by_contra h
        have := YoungDiagram.mem_iff_lt_colLen.1
          (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
        omega
      rw [this, List.range'_zero]
  rw [readingWord_eq_of_cells_eq (lam := nu) rfl, EnumerativeCombinatorics.readingWord,
    ← List.map_reverse, ← List.flatMap_def, List.range_add, List.reverse_append,
    List.flatMap_append, hext, List.nil_append]
  exact List.flatMap_congr fun r _ => hrow r

/-- The reading word of the window `N_i ≤ x < N_{i+2}` of `P_ν`: row `i + 1` of `P_ν` followed
by row `i`. -/
theorem readingWord_rowFilling_restrictEntries (nu : YoungDiagram) (i : ℕ) :
    ((rowFilling nu).restrictEntries (rowStart nu i) (rowStart nu (i + 2))).readingWord =
      List.range' (rowStart nu (i + 1)) (nu.rowLen (i + 1)) ++
        List.range' (rowStart nu i) (nu.rowLen i) := by
  rw [readingWord_restrictEntries,
    readingWord_rowFilling nu (i + 2),
    List.filter_flatMap]
  have hrow : ∀ r, (List.range' (rowStart nu r) (nu.rowLen r)).filter
      (fun x => decide (rowStart nu i ≤ x ∧ x < rowStart nu (i + 2))) =
      if r = i ∨ r = i + 1 then List.range' (rowStart nu r) (nu.rowLen r) else [] := by
    intro r
    split_ifs with hr
    · refine List.filter_eq_self.2 fun x hx => ?_
      rw [List.mem_range'_1, ← rowStart_succ] at hx
      have h₁ := rowStart_mono nu (show i ≤ r by omega)
      have h₂ := rowStart_mono nu (show r + 1 ≤ i + 2 by omega)
      simp only [decide_eq_true_eq]
      omega
    · refine List.filter_eq_nil_iff.2 fun x hx => ?_
      rw [List.mem_range'_1, ← rowStart_succ] at hx
      simp only [decide_eq_true_eq, not_and, not_lt]
      intro hix
      rcases lt_or_gt_of_ne (show r ≠ i by omega) with hri | hri
      · have := rowStart_mono nu (show r + 1 ≤ i by omega)
        omega
      · have := rowStart_mono nu (show i + 2 ≤ r by omega)
        omega
  rw [List.flatMap_congr fun r _ => hrow r, Nat.add_comm (nu.colLen 0), List.range_add,
    List.range_succ, List.range_succ, List.reverse_append, List.flatMap_append]
  have hnil : ((List.map (fun x => i + 2 + x) (List.range (nu.colLen 0))).reverse.flatMap
      fun r => if r = i ∨ r = i + 1 then List.range' (rowStart nu r) (nu.rowLen r) else []) =
      [] := by
    refine List.flatMap_eq_nil_iff.2 fun r hr => ?_
    simp only [List.mem_reverse, List.mem_map] at hr
    obtain ⟨x, -, rfl⟩ := hr
    rw [if_neg (by omega)]
  have hnil' : ((List.range i).reverse.flatMap
      fun r => if r = i ∨ r = i + 1 then List.range' (rowStart nu r) (nu.rowLen r) else []) =
      [] := by
    refine List.flatMap_eq_nil_iff.2 fun r hr => ?_
    simp only [List.mem_reverse, List.mem_range] at hr
    rw [if_neg (by omega)]
  simp only [List.reverse_append, List.reverse_singleton, List.flatMap_append, hnil, hnil',
    List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil]
  simp

/-! ### The window lemma -/

/-- The letters `i`, `i + 1` of the reading word of `L` are the reading word of the window
`N_i ≤ x < N_{i+2}` of `st(L)`, with the entries below `N_{i+1}` sent to `i` and the others to
`i + 1`. -/
theorem filter_map_readingCells_eq_map_readingWord_restrictEntries
    {n : ℕ} (nu : n.Partition) (L : SkewSemistandardYoungTableau lam mu)
    (hL : ∀ k, L.content k = partitionPart nu k) (i : ℕ) :
    ((cellsInReadingOrder (lam.cells \ mu.cells)).map fun c => L c.1 c.2).filter
        (fun x => decide (x = i ∨ x = i + 1)) =
      ((SkewFilling.ofSkewSSYT L.standardization).restrictEntries
          (rowStart (youngDiagramOf nu) i) (rowStart (youngDiagramOf nu) (i + 2))).readingWord.map
        fun x => if x < rowStart (youngDiagramOf nu) (i + 1) then i else i + 1 := by
  set N := rowStart (youngDiagramOf nu)
  rw [readingWord_restrictEntries, readingWord_ofSkewSSYT, List.filter_map,
    List.filter_map, List.map_map]
  have hblock : ∀ c ∈ cellsInReadingOrder (lam.cells \ mu.cells), ∀ k,
      L.standardization c.1 c.2 < N k ↔ L c.1 c.2 < k := fun c hc k =>
    lt_rowStart_iff (rowStart_le_standardization_and_lt nu L hL
      (mem_cellsInReadingOrder.1 hc)).1
      (rowStart_le_standardization_and_lt nu L hL (mem_cellsInReadingOrder.1 hc)).2 k
  have hfilt := List.filter_congr (p := (fun x => decide (x = i ∨ x = i + 1)) ∘
      fun c : ℕ × ℕ => L c.1 c.2)
    (q := (fun x => decide (N i ≤ x ∧ x < N (i + 2))) ∘
      fun c : ℕ × ℕ => L.standardization c.1 c.2)
    fun c hc => by
      have h₁ := hblock c hc i
      have h₂ := hblock c hc (i + 2)
      simp only [Function.comp_apply, decide_eq_decide]
      omega
  rw [hfilt]
  refine List.map_congr_left fun c hc => ?_
  have hc' := List.mem_filter.1 hc
  have h₁ := hblock c hc'.1 i
  have h₂ := hblock c hc'.1 (i + 2)
  have h₃ := hblock c hc'.1 (i + 1)
  have hw := hc'.2
  simp only [Function.comp_apply, decide_eq_true_eq] at hw
  simp only [Function.comp_apply]
  split_ifs <;> omega

/-- The lattice condition on the letters `i`, `i + 1` of the reverse reading word of `L` says that
every final factor of the reading word of the window `N_i ≤ x < N_{i+2}` of `st(L)` has at most as
many letters `≥ N_{i+1}` as letters `< N_{i+1}`. -/
theorem forall_count_take_revReadingWord_iff
    {n : ℕ} (nu : n.Partition) (L : SkewSemistandardYoungTableau lam mu)
    (hL : ∀ k, L.content k = partitionPart nu k) (i : ℕ) :
    (∀ j, ((revReadingWord L).take j).count (i + 1) ≤ ((revReadingWord L).take j).count i) ↔
      ∀ j, (((SkewFilling.ofSkewSSYT L.standardization).restrictEntries
          (rowStart (youngDiagramOf nu) i) (rowStart (youngDiagramOf nu) (i + 2))).readingWord.drop
            j).countP
          (rowStart (youngDiagramOf nu) (i + 1) ≤ ·) ≤
        (((SkewFilling.ofSkewSSYT L.standardization).restrictEntries
          (rowStart (youngDiagramOf nu) i) (rowStart (youngDiagramOf nu) (i + 2))).readingWord.drop
            j).countP
          (· < rowStart (youngDiagramOf nu) (i + 1)) := by
  set N := rowStart (youngDiagramOf nu)
  set u := ((SkewFilling.ofSkewSSYT L.standardization).restrictEntries (N i)
    (N (i + 2))).readingWord
  set g : ℕ → ℕ := fun x => if x < N (i + 1) then i else i + 1 with hg
  have hmap : ((cellsInReadingOrder (lam.cells \ mu.cells)).map
      fun c => L c.1 c.2).filter (fun x => decide (x = i ∨ x = i + 1)) = u.map g :=
    filter_map_readingCells_eq_map_readingWord_restrictEntries nu L hL i
  have hcnt : ∀ t : List ℕ, (t.map g).count i = t.countP (· < N (i + 1)) ∧
      (t.map g).count (i + 1) = t.countP (N (i + 1) ≤ ·) := fun t => by
    constructor <;>
    · simp only [List.count, List.countP_map]
      congr 1
      funext x
      rcases lt_or_ge x (N (i + 1)) with hx | hx
      · simp [hg, hx, not_le.2 hx]
      · simp [hg, hx, not_lt.2 hx]
  rw [revReadingWord, readingWord_ofSkewSSYT, forall_count_take_reverse_iff,
    ← forall_count_drop_filter_iff _ (p := fun x => decide (x = i ∨ x = i + 1)) (by simp)
      (by simp), hmap]
  refine forall_congr' fun j => ?_
  rw [← List.map_drop, (hcnt _).1, (hcnt _).2]

/-- The lattice condition on two consecutive letters as a jeu de taquin condition (proof of
Lemma A1.3.6, p. 434: "the standardization map translates this condition into (A1.150)"): for
`L` of type `ν` and every `i`, the partial tableaux of `st(L)` and of `P_ν` formed by the entries
`N_i ≤ x < N_{i+2}` (the book's `N_{i-1} + 1, …, N_{i+1}` for its `i + 1`) are jeu de taquin
equivalent if and only if every initial factor of the reverse reading word of `L` has at least as
many letters `i` as letters `i + 1` (the book's `i + 1` and `i + 2`). -/
@[enumerative_combinatorics "lem_7A1_3_p434_window_lattice"]
theorem jdtEquiv_restrictEntries_standardization_iff {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau lam mu) (hL : ∀ k, L.content k = partitionPart nu k)
    (i : ℕ) :
    JdtEquiv
        ((SkewFilling.ofSkewSSYT L.standardization).restrictEntries
          (rowStart (youngDiagramOf nu) i) (rowStart (youngDiagramOf nu) (i + 2)))
        ((rowFilling (youngDiagramOf nu)).restrictEntries (rowStart (youngDiagramOf nu) i)
          (rowStart (youngDiagramOf nu) (i + 2))) ↔
      ∀ j, ((revReadingWord L).take j).count (i + 1) ≤ ((revReadingWord L).take j).count i := by
  set N := rowStart (youngDiagramOf nu) with hN
  set F := SkewFilling.ofSkewSSYT L.standardization with hF
  set u := (F.restrictEntries (N i) (N (i + 2))).readingWord with hu
  have hW : (F.restrictEntries (N i) (N (i + 2))).IsTableau :=
    (isTableau_ofSkewSSYT ⟨_, isSkewStandardTableau_standardization L⟩).restrictEntries _ _
  have hW' := (isTableau_rowFilling (youngDiagramOf nu)).restrictEntries (N i) (N (i + 2))
  rw [jdtEquiv_iff_knuthEquiv_readingWord hW hW',
    readingWord_rowFilling_restrictEntries, ← hu,
    rowLen_youngDiagramOf, rowLen_youngDiagramOf]
  have hrun : ∀ k, i ≤ k → k + 1 ≤ i + 2 →
      u.filter (fun x => decide (N k ≤ x ∧ x < N (k + 1))) =
        List.range' (N k) (partitionPart nu k) := by
    intro k hk₁ hk₂
    rw [← (restrictEntries_standardization_cells_and_readingWord nu L hL k).2,
      readingWord_restrictEntries, hu, readingWord_restrictEntries,
      List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    have h₁ : N i ≤ N k := rowStart_mono _ hk₁
    have h₂ : N (k + 1) ≤ N (i + 2) := rowStart_mono _ hk₂
    have e₁ : rowStart (youngDiagramOf nu) k = N k := rfl
    have e₂ : rowStart (youngDiagramOf nu) (k + 1) = N (k + 1) := rfl
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hS : u.filter (· < N (i + 1)) = List.range' (N i) (partitionPart nu i) := by
    rw [← hrun i le_rfl (by omega), hu, readingWord_restrictEntries, List.filter_filter,
      List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    have : N (i + 1) ≤ N (i + 2) := rowStart_mono _ (by omega)
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hLg : u.filter (N (i + 1) ≤ ·) = List.range' (N (i + 1)) (partitionPart nu (i + 1)) := by
    rw [← hrun (i + 1) (by omega) le_rfl, hu, readingWord_restrictEntries,
      List.filter_filter, List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    have : N i ≤ N (i + 1) := rowStart_mono _ (by omega)
    have e : N (i + 1 + 1) = N (i + 2) := rfl
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hSp : (u.filter (· < N (i + 1))).Pairwise (· < ·) := hS ▸ List.pairwise_lt_range'
  have hLp : (u.filter (N (i + 1) ≤ ·)).Pairwise (· < ·) := hLg ▸ List.pairwise_lt_range'
  have hlen : (u.filter (N (i + 1) ≤ ·)).length ≤ (u.filter (· < N (i + 1))).length := by
    rw [hS, hLg, List.length_range', List.length_range', ← rowLen_youngDiagramOf,
      ← rowLen_youngDiagramOf]
    exact (youngDiagramOf nu).rowLen_anti _ _ (Nat.le_succ i)
  have hiff : (∀ j, ((revReadingWord L).take j).count (i + 1) ≤
      ((revReadingWord L).take j).count i) ↔
      ∀ j, (u.drop j).countP (N (i + 1) ≤ ·) ≤ (u.drop j).countP (· < N (i + 1)) :=
    forall_count_take_revReadingWord_iff nu L hL i
  rw [hiff, ← hS, ← hLg]
  exact ⟨countP_drop_le_of_knuthEquiv hSp hLp hlen, knuthEquiv_filter_append_filter hSp hLp⟩

end

end EnumerativeCombinatorics
