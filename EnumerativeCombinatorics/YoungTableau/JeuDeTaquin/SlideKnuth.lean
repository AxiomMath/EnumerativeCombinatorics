/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.GreeneTheorem
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideReverse
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideTableau
public import EnumerativeCombinatorics.YoungTableau.Knuth.TwoRowExchange

/-!
# A jeu de taquin slide preserves the Knuth class of the reading word

Lemma A1.2.3 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2: if `T`
is a tableau and `b` a box marked `•` or `∘` for it, then
`reading(jdt_b(T)) ~K reading(T)`.

The reading word is read row by row (`readingWord_eq`). During an inner slide the
hole moves one step at a time; a horizontal move leaves the reading word unchanged
(`readingWord_slide_right`), and a vertical move changes the words of the two rows
involved by the two-row exchange `U k V X Y ~K U V X k Y`
(`knuthEquiv_readingWord_slide_down`). An outer slide is reversed by an inner slide
into the box it vacates.

## Main results

* `knuthEquiv_readingWord_jdtSlide_of_isInnerBox`: the inner case.
* `knuthEquiv_readingWord_jdtSlide`: Lemma A1.2.3.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-- The word of row `i` of a filling, read from left to right, over the columns `0, …, C`. -/
def rowWordUpTo (F : SkewFilling) (C i : ℕ) : List ℕ :=
  ((List.range (C + 1)).filter fun j => decide ((i, j) ∈ F.cells)).map fun j => F.entry (i, j)

/-- Filtering `List.range (n + k)` by a predicate that is false from `n` on gives the same list as
filtering `List.range n`. -/
theorem filter_range_add (p : ℕ → Bool) (n k : ℕ) (h : ∀ x, n ≤ x → p x = false) :
    (List.range (n + k)).filter p = (List.range n).filter p := by
  have : ((List.range k).map (n + ·)).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    simp [h (n + y) (by omega)]
  rw [List.range_add, List.filter_append, this, List.append_nil]

/-- The word of a row does not depend on the column bound `C`, once `C` bounds the columns of all
cells. -/
theorem rowWordUpTo_eq (F : SkewFilling) {C C' : ℕ} (hC : ∀ x ∈ F.cells, x.2 ≤ C)
    (hC' : C ≤ C') (i : ℕ) : rowWordUpTo F C' i = rowWordUpTo F C i := by
  unfold rowWordUpTo
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hC'
  rw [show C + k + 1 = (C + 1) + k by omega, filter_range_add]
  intro x hx
  simpa using fun h => absurd (hC _ h) (by simp; omega)

/-- The reading word of a filling, row by row, over any bounds `R`, `C` on its row and column
indices. -/
theorem readingWord_eq (F : SkewFilling) {R C : ℕ} (hR : ∀ x ∈ F.cells, x.1 ≤ R)
    (hC : ∀ x ∈ F.cells, x.2 ≤ C) :
    F.readingWord = (List.range (R + 1)).reverse.flatMap (rowWordUpTo F C) := by
  have hR0 : F.cells.sup Prod.fst ≤ R := Finset.sup_le hR
  have hC0 : F.cells.sup Prod.snd ≤ C := Finset.sup_le hC
  have hrow : ∀ i, rowWordUpTo F C i = rowWordUpTo F (F.cells.sup Prod.snd) i := fun i =>
    rowWordUpTo_eq F (fun x hx => Finset.le_sup (f := Prod.snd) hx) hC0 i
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hR0
  rw [hk, show F.cells.sup Prod.fst + k + 1 = (F.cells.sup Prod.fst + 1) + k by omega,
    List.range_add, List.reverse_append, List.flatMap_append]
  rw [List.flatMap_eq_nil_iff.2, List.nil_append]
  · unfold SkewFilling.readingWord
    refine List.flatMap_congr fun i _ => ?_
    rw [hrow]
    rfl
  · intro i hi
    rw [List.mem_reverse, List.mem_map] at hi
    obtain ⟨y, -, rfl⟩ := hi
    unfold rowWordUpTo
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro x _ hx
    have := Finset.le_sup (f := Prod.fst) (of_decide_eq_true hx)
    dsimp only at this
    omega

/-- The word of row `i` of the filling of `P` by `g`, when the columns of row `i` of `P`, in
increasing order, are the list `L`. -/
theorem rowWordUpTo_mk' {P : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {C i : ℕ} {L : List ℕ}
    (hC : ∀ x ∈ P, x.2 ≤ C) (hL : L.Pairwise (· < ·)) (hmem : ∀ l, l ∈ L ↔ (i, l) ∈ P) :
    rowWordUpTo (SkewFilling.mk' P g) C i = L.map fun l => g (i, l) := by
  have hcols : (List.range (C + 1)).filter (fun j => decide ((i, j) ∈ P)) = L := by
    refine List.Pairwise.eq_of_mem_iff ((List.pairwise_lt_range).filter _) hL fun l => ?_
    rw [List.mem_filter, List.mem_range, decide_eq_true_iff, hmem]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (hC _ h), h⟩⟩
  unfold rowWordUpTo
  change ((List.range (C + 1)).filter fun j => decide ((i, j) ∈ P)).map _ = _
  rw [hcols]
  refine List.map_congr_left fun l hl => ?_
  simp [SkewFilling.mk', (hmem l).1 hl]

/-- Two words, concatenated over the rows `R, …, 0` in decreasing order, that differ only in
the rows `i + 1` and `i`, where the two-row words are Knuth equivalent, are Knuth equivalent. -/
theorem knuthEquiv_flatMap_of_two_rows {F₁ F₂ : ℕ → List ℕ} {R i : ℕ} (hi : i + 1 ≤ R)
    (h : ∀ i', i' ≠ i → i' ≠ i + 1 → F₁ i' = F₂ i')
    (hk : KnuthEquiv (F₁ (i + 1) ++ F₁ i) (F₂ (i + 1) ++ F₂ i)) :
    KnuthEquiv ((List.range (R + 1)).reverse.flatMap F₁)
      ((List.range (R + 1)).reverse.flatMap F₂) := by
  have hr : List.range (R + 1) =
      List.range i ++ [i, i + 1] ++ (List.range (R - i - 1)).map (i + 2 + ·) := by
    rw [show R + 1 = (i + 2) + (R - i - 1) by omega, List.range_add, List.range_succ,
      List.range_succ]
    simp
  have hA : ((List.range (R - i - 1)).map (i + 2 + ·)).reverse.flatMap F₁ =
      ((List.range (R - i - 1)).map (i + 2 + ·)).reverse.flatMap F₂ := by
    refine List.flatMap_congr fun x hx => h x ?_ ?_ <;>
    · simp only [List.mem_reverse, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      omega
  have hB : (List.range i).reverse.flatMap F₁ = (List.range i).reverse.flatMap F₂ := by
    refine List.flatMap_congr fun x hx => h x ?_ ?_ <;>
    · simp only [List.mem_reverse, List.mem_range] at hx
      omega
  have := hk.append_append (((List.range (R - i - 1)).map (i + 2 + ·)).reverse.flatMap F₁)
    ((List.range i).reverse.flatMap F₁)
  rw [hr]
  simp only [List.reverse_append, List.flatMap_append, List.append_assoc] at this ⊢
  rw [← hA, ← hB]
  simpa using this

/-- Closes the strict sortedness of a concatenation of lists `List.range' a n`, the arithmetic
being linear. -/
local macro "pairwise_range_tac" : tactic => `(tactic| (
  try simp only [List.pairwise_append, List.mem_append, List.mem_range'_1, List.mem_singleton,
    List.pairwise_singleton, true_and]
  and_intros
  all_goals first | exact List.pairwise_lt_range' | (intros; omega)))

/-- The cells of a skew shape `λ/μ` in row `i` are the columns `μ_i ≤ l < λ_i`. -/
theorem mem_iff_of_eq_sdiff {Q : Finset (ℕ × ℕ)} {lam mu : YoungDiagram}
    (hQ : Q = lam.cells \ mu.cells) (i l : ℕ) :
    (i, l) ∈ Q ↔ mu.rowLen i ≤ l ∧ l < lam.rowLen i := by
  rw [hQ, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt, and_comm]

/-- Removing one of two cells `c`, `d` of `Q` outside row `i'`, and changing the entries only
outside row `i'`, does not change the word of row `i'`. -/
theorem rowWordUpTo_mk'_erase_eq {Q : Finset (ℕ × ℕ)} {c d : ℕ × ℕ} {g g' : ℕ × ℕ → ℕ} {C i' : ℕ}
    (hC : ∀ x ∈ Q, x.2 ≤ C) (hc : c.1 ≠ i') (hd : d.1 ≠ i') (hg : ∀ l, g' (i', l) = g (i', l)) :
    rowWordUpTo (SkewFilling.mk' (Q.erase d) g') C i' =
      rowWordUpTo (SkewFilling.mk' (Q.erase c) g) C i' := by
  have hL : ((List.range (C + 1)).filter fun l => decide ((i', l) ∈ Q)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hmemL : ∀ l, l ∈ (List.range (C + 1)).filter (fun l => decide ((i', l) ∈ Q)) ↔
      (i', l) ∈ Q := fun l => by
    rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (hC _ h), h⟩⟩
  rw [rowWordUpTo_mk' (fun x hx => hC x (Finset.mem_of_mem_erase hx)) hL fun l => ?_,
    rowWordUpTo_mk' (fun x hx => hC x (Finset.mem_of_mem_erase hx)) hL fun l => ?_]
  · exact List.map_congr_left fun l _ => hg l
  · rw [hmemL, Finset.mem_erase]
    exact ⟨fun h => ⟨fun h' => hc (by rw [← h']), h⟩, fun h => h.2⟩
  · rw [hmemL, Finset.mem_erase]
    exact ⟨fun h => ⟨fun h' => hd (by rw [← h']), h⟩, fun h => h.2⟩

/-- Updating `g` at a cell `c` different from every `(i', l)` with `l ∈ L` does not change the
values of `g` at those cells. -/
theorem map_update_row {L : List ℕ} {i' : ℕ} {c : ℕ × ℕ} {v : ℕ} {g : ℕ × ℕ → ℕ}
    (h : ∀ l ∈ L, (i', l) ≠ c) :
    (L.map fun l => Function.update g c v (i', l)) = L.map fun l => g (i', l) :=
  List.map_congr_left fun l hl => Function.update_of_ne (h l hl) _ _

/-- A horizontal move of an inner slide: moving the entry of `(i, j + 1)` left into the hole
`(i, j)` does not change the reading word. -/
theorem readingWord_slide_right {Q : Finset (ℕ × ℕ)} (hQ : IsSkewShape Q) {i j : ℕ}
    (hc : (i, j) ∈ Q) (hd : (i, j + 1) ∈ Q) (g : ℕ × ℕ → ℕ) :
    (SkewFilling.mk' (Q.erase (i, j + 1))
        (Function.update g (i, j) (g (i, j + 1)))).readingWord =
      (SkewFilling.mk' (Q.erase (i, j)) g).readingWord := by
  obtain ⟨lam, mu, -, hQe⟩ := hQ
  have hmem := mem_iff_of_eq_sdiff hQe
  have hc' := (hmem _ _).1 hc
  have hd' := (hmem _ _).1 hd
  have hC : ∀ x ∈ Q, x.2 ≤ Q.sup Prod.snd := fun x hx => Finset.le_sup (f := Prod.snd) hx
  have hR : ∀ x ∈ Q, x.1 ≤ Q.sup Prod.fst := fun x hx => Finset.le_sup (f := Prod.fst) hx
  have hCe : ∀ x, ∀ y ∈ Q.erase x, y.2 ≤ Q.sup Prod.snd := fun x y hy =>
    hC y (Finset.mem_of_mem_erase hy)
  have hRe : ∀ x, ∀ y ∈ Q.erase x, y.1 ≤ Q.sup Prod.fst := fun x y hy =>
    hR y (Finset.mem_of_mem_erase hy)
  rw [readingWord_eq _ (hRe _) (hCe _), readingWord_eq _ (hRe _) (hCe _)]
  refine List.flatMap_congr fun i' _ => ?_
  by_cases hi : i' = i
  · subst hi
    rw [rowWordUpTo_mk' (hCe _) (L := List.range' (mu.rowLen i') (j - mu.rowLen i') ++
        List.range' j 1 ++ List.range' (j + 2) (lam.rowLen i' - j - 2))
        (by pairwise_range_tac) fun l => ?_,
      rowWordUpTo_mk' (hCe _) (L := List.range' (mu.rowLen i') (j - mu.rowLen i') ++
        List.range' (j + 1) 1 ++ List.range' (j + 2) (lam.rowLen i' - j - 2))
        (by pairwise_range_tac) fun l => ?_]
    · simp only [List.map_append]
      rw [map_update_row (L := List.range' (mu.rowLen i') _),
        map_update_row (L := List.range' (j + 2) _)]
      · simp
      · intro l hl
        rw [List.mem_range'_1] at hl
        simp only [ne_eq, Prod.mk.injEq, true_and]
        omega
      · intro l hl
        rw [List.mem_range'_1] at hl
        simp only [ne_eq, Prod.mk.injEq, true_and]
        omega
    · simp only [List.mem_append, List.mem_range'_1, Finset.mem_erase, ne_eq, Prod.mk.injEq,
        hmem, true_and]
      omega
    · simp only [List.mem_append, List.mem_range'_1, Finset.mem_erase, ne_eq, Prod.mk.injEq,
        hmem, true_and]
      omega
  · exact rowWordUpTo_mk'_erase_eq hC (Ne.symm hi) (Ne.symm hi) fun l =>
      Function.update_of_ne (fun h => hi (congrArg Prod.fst h)) _ _

/-- If every `l ∈ L` has `i' ≠ i` or `l ≠ j`, then no cell `(i', l)` with `l ∈ L` is `(i, j)`. -/
theorem prod_ne_of_forall_or_ne {i' i j : ℕ} {L : List ℕ} (h : ∀ l ∈ L, i' ≠ i ∨ l ≠ j) :
    ∀ l ∈ L, (i', l) ≠ (i, j) := fun l hl he =>
  (h l hl).elim (· (congrArg Prod.fst he)) (· (congrArg Prod.snd he))

/-- The letters `U k V X Y` of a vertical move, read off two rows of a filling injective on `S`,
are distinct. -/
theorem nodup_two_rows {S : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {i j A E A' E' : ℕ}
    (hinj : Set.InjOn g (S : Set (ℕ × ℕ)))
    (hei : ∀ l, (i, l) ∈ S ↔ l ≠ j ∧ A ≤ l ∧ l < E)
    (hei' : ∀ l, (i + 1, l) ∈ S ↔ A' ≤ l ∧ l < E') (hA : A' ≤ A) (hE : E' ≤ E)
    (hc : A ≤ j ∧ j < E) (hd : A' ≤ j ∧ j < E') :
    (List.map (fun l => g (i + 1, l)) (List.range' A (j - A)) ++ [g (i + 1, j)] ++
          List.map (fun l => g (i + 1, l)) (List.range' (j + 1) (E' - j - 1)) ++
        List.map (fun l => g (i, l)) (List.range' A (j - A)) ++
      List.map (fun l => g (i, l)) (List.range' (j + 1) (E' - j - 1))).Nodup := by
  have hW : ∀ x ∈ ((List.range' A (j - A) ++ [j] ++ List.range' (j + 1) (E' - j - 1)).map
      fun l => (i + 1, l)) ++ ((List.range' A (j - A) ++ List.range' (j + 1) (E' - j - 1)).map
      fun l => (i, l)), x ∈ S := by
    intro x hx
    simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_range'_1] at hx
    rcases hx with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · rw [hei']
      omega
    · rw [hei]
      omega
  have hnd := List.Nodup.map_on (fun x hx y hy h => hinj (hW x hx) (hW y hy) h)
    (List.nodup_append.2 ⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
        (List.Pairwise.nodup (by pairwise_range_tac)),
      List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
        (List.Pairwise.nodup (by pairwise_range_tac)),
      by simp only [List.mem_map, List.mem_append, List.mem_singleton, List.mem_range'_1]
         rintro _ ⟨l, -, rfl⟩ _ ⟨l', -, rfl⟩ he
         exact absurd (congrArg Prod.fst he) (by simp)⟩)
  simpa [List.map_map, Function.comp_def] using hnd

/-- The two-row exchange of a vertical move, on the words of rows `i + 1` and `i` of a filling
increasing and injective on `S`, whose rows `i` and `i + 1` are the columns `A ≤ l < E` (without
the hole `j`) and `A' ≤ l < E'`. -/
theorem knuthEquiv_two_rows_slide_down
    {S : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {i j A E A' E' : ℕ}
    (hmono : ∀ x ∈ S, ∀ y ∈ S, x < y → g x < g y) (hinj : Set.InjOn g (S : Set (ℕ × ℕ)))
    (hei : ∀ l, (i, l) ∈ S ↔ l ≠ j ∧ A ≤ l ∧ l < E)
    (hei' : ∀ l, (i + 1, l) ∈ S ↔ A' ≤ l ∧ l < E') (hA : A' ≤ A) (hE : E' ≤ E)
    (hc : A ≤ j ∧ j < E) (hd : A' ≤ j ∧ j < E')
    (hright : j + 1 < E → g (i + 1, j) < g (i, j + 1)) :
    KnuthEquiv
      (List.map (fun l => g (i + 1, l)) (List.range' A' (A - A')) ++
          List.map (fun l => g (i + 1, l)) (List.range' A (j - A)) ++
          List.map (fun l => g (i + 1, l)) (List.range' (j + 1) (E' - j - 1)) ++
        (List.map (fun l => g (i, l)) (List.range' A (j - A)) ++ [g (i + 1, j)] ++
          List.map (fun l => g (i, l)) (List.range' (j + 1) (E' - j - 1)) ++
          List.map (fun l => g (i, l)) (List.range' E' (E - E'))))
      (List.map (fun l => g (i + 1, l)) (List.range' A' (A - A')) ++
          List.map (fun l => g (i + 1, l)) (List.range' A (j - A)) ++ [g (i + 1, j)] ++
          List.map (fun l => g (i + 1, l)) (List.range' (j + 1) (E' - j - 1)) ++
        (List.map (fun l => g (i, l)) (List.range' A (j - A)) ++
          List.map (fun l => g (i, l)) (List.range' (j + 1) (E' - j - 1)) ++
          List.map (fun l => g (i, l)) (List.range' E' (E - E')))) := by
  have hmono' : ∀ a b l l', (a, l) ∈ S → (b, l') ∈ S → a ≤ b → l ≤ l' → (a, l) ≠ (b, l') →
      g (a, l) < g (b, l') := fun a b l l' h₁ h₂ hab hll' hne =>
    hmono _ h₁ _ h₂ (lt_of_le_of_ne (Prod.mk_le_mk.2 ⟨hab, hll'⟩) hne)
  have hpw : ∀ (a : ℕ) (L : List ℕ), L.Pairwise (· < ·) → (∀ l ∈ L, (a, l) ∈ S) →
      (L.map fun l => g (a, l)).Pairwise (· < ·) := fun a L hL hLQ =>
    List.pairwise_map.2 (hL.imp_of_mem fun ha hb hab =>
      hmono' a a _ _ (hLQ _ ha) (hLQ _ hb) le_rfl hab.le (by simp [hab.ne]))
  have hU := hpw (i + 1) (List.range' A (j - A) ++ List.range' j 1 ++
    List.range' (j + 1) (E' - j - 1)) (by pairwise_range_tac) fun l hl =>
      (hei' l).2 (by simp only [List.mem_append, List.mem_range'_1] at hl; omega)
  have hk := knuthEquiv_two_row_exchange (nodup_two_rows hinj hei hei' hA hE hc hd)
    (hpw i _ List.pairwise_lt_range' fun l hl =>
      (hei l).2 (by rw [List.mem_range'_1] at hl; omega))
    (hpw i _ List.pairwise_lt_range' fun l hl =>
      (hei l).2 (by rw [List.mem_range'_1] at hl; omega))
    (by simpa using hU) ?_ ?_ ?_ ?_
  · simpa only [List.append_assoc, List.singleton_append] using
      KnuthEquiv.append_append (Relation.EqvGen.symm _ _ hk)
        ((List.range' A' (A - A')).map fun l => g (i + 1, l))
        ((List.range' E' (E - E')).map fun l => g (i, l))
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro l hl
    rw [List.mem_range'_1] at hl
    exact hmono' i (i + 1) l l (by rw [hei]; omega) (by rw [hei']; omega) (by omega) le_rfl
      (by simp)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro l hl
    rw [List.mem_range'_1] at hl
    exact hmono' i (i + 1) l l (by rw [hei]; omega) (by rw [hei']; omega) (by omega) le_rfl
      (by simp)
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range'_1] at hl
    exact hmono' i (i + 1) l j (by rw [hei]; omega) (by rw [hei']; omega) (by omega) (by omega)
      (by simp)
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_range'_1] at hl
    rcases eq_or_lt_of_le hl.1 with h | h
    · rw [← h]
      exact hright (by omega)
    · exact (hright (by omega)).trans (hmono' i i (j + 1) l (by rw [hei]; omega)
        (by rw [hei]; omega) le_rfl (by omega) (by simp; omega))

/-- The words of rows `i + 1` and `i` change by a two-row exchange in a vertical move, when rows
`i` and `i + 1` of `Q` are the columns `A ≤ l < E` and `A' ≤ l < E'`. -/
theorem knuthEquiv_rowWordUpTo_slide_down
    {Q : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {i j A E A' E' C : ℕ} (hC : ∀ x ∈ Q, x.2 ≤ C)
    (hri : ∀ l, (i, l) ∈ Q ↔ A ≤ l ∧ l < E) (hri' : ∀ l, (i + 1, l) ∈ Q ↔ A' ≤ l ∧ l < E')
    (hA : A' ≤ A) (hE : E' ≤ E) (hc : A ≤ j ∧ j < E) (hd : A' ≤ j ∧ j < E')
    (hmono : ∀ x ∈ Q.erase (i, j), ∀ y ∈ Q.erase (i, j), x < y → g x < g y)
    (hinj : Set.InjOn g (Q.erase (i, j) : Set (ℕ × ℕ)))
    (hright : (i, j + 1) ∈ Q → g (i + 1, j) < g (i, j + 1)) :
    KnuthEquiv
      (rowWordUpTo (SkewFilling.mk' (Q.erase (i + 1, j))
          (Function.update g (i, j) (g (i + 1, j)))) C (i + 1) ++
        rowWordUpTo (SkewFilling.mk' (Q.erase (i + 1, j))
          (Function.update g (i, j) (g (i + 1, j)))) C i)
      (rowWordUpTo (SkewFilling.mk' (Q.erase (i, j)) g) C (i + 1) ++
        rowWordUpTo (SkewFilling.mk' (Q.erase (i, j)) g) C i) := by
  have hCe : ∀ x, ∀ y ∈ Q.erase x, y.2 ≤ C := fun x y hy => hC y (Finset.mem_of_mem_erase hy)
  have hei : ∀ l, (i, l) ∈ Q.erase (i, j) ↔ l ≠ j ∧ A ≤ l ∧ l < E := fun l => by
    rw [Finset.mem_erase, hri, ne_eq, Prod.mk.injEq]
    simp
  have hei' : ∀ l, (i + 1, l) ∈ Q.erase (i, j) ↔ A' ≤ l ∧ l < E' := fun l => by
    rw [Finset.mem_erase, hri', ne_eq, Prod.mk.injEq]
    simp
  have hdi : ∀ l, (i, l) ∈ Q.erase (i + 1, j) ↔ A ≤ l ∧ l < E := fun l => by
    rw [Finset.mem_erase, hri, ne_eq, Prod.mk.injEq]
    simp
  have hdi' : ∀ l, (i + 1, l) ∈ Q.erase (i + 1, j) ↔ l ≠ j ∧ A' ≤ l ∧ l < E' := fun l => by
    rw [Finset.mem_erase, hri', ne_eq, Prod.mk.injEq]
    simp
  rw [rowWordUpTo_mk' (hCe _) (L := List.range' A' (A - A') ++ List.range' A (j - A) ++
        List.range' (j + 1) (E' - j - 1)) (by pairwise_range_tac)
      fun l => by rw [hdi', List.mem_append, List.mem_append, List.mem_range'_1,
        List.mem_range'_1, List.mem_range'_1]; omega,
    rowWordUpTo_mk' (hCe _) (L := List.range' A (j - A) ++ List.range' j 1 ++
        List.range' (j + 1) (E' - j - 1) ++ List.range' E' (E - E')) (by pairwise_range_tac)
      fun l => by simp only [hdi, List.mem_append, List.mem_range'_1]; omega,
    rowWordUpTo_mk' (hCe _) (L := List.range' A' (A - A') ++ List.range' A (j - A) ++
        List.range' j 1 ++ List.range' (j + 1) (E' - j - 1)) (by pairwise_range_tac)
      fun l => by simp only [hei', List.mem_append, List.mem_range'_1]; omega,
    rowWordUpTo_mk' (hCe _) (L := List.range' A (j - A) ++ List.range' (j + 1) (E' - j - 1) ++
        List.range' E' (E - E')) (by pairwise_range_tac)
      fun l => by simp only [hei, List.mem_append, List.mem_range'_1]; omega,
    map_update_row (prod_ne_of_forall_or_ne fun _ _ => Or.inl (by omega))]
  simp only [List.map_append]
  rw [map_update_row (L := List.range' A (j - A)) (prod_ne_of_forall_or_ne fun l hl =>
      Or.inr (by rw [List.mem_range'_1] at hl; omega)),
    map_update_row (L := List.range' (j + 1) (E' - j - 1)) (prod_ne_of_forall_or_ne fun l hl =>
      Or.inr (by rw [List.mem_range'_1] at hl; omega)),
    map_update_row (L := List.range' E' (E - E')) (prod_ne_of_forall_or_ne fun l hl =>
      Or.inr (by rw [List.mem_range'_1] at hl; omega))]
  simp only [List.range'_one, List.map_cons, List.map_nil, Function.update_self]
  exact knuthEquiv_two_rows_slide_down hmono hinj hei hei' hA hE hc hd
    fun h => hright ((hri _).2 (by omega))

/-- A vertical move of an inner slide (p. 421): let `Q` be a skew shape with cells `(i, j)` and
`(i + 1, j)`, and `g` increasing and injective on `Q \ {(i, j)}`, with
`g (i + 1, j) < g (i, j + 1)` when `(i, j + 1) ∈ Q`. Moving the entry of `(i + 1, j)` up into
the hole `(i, j)` gives a Knuth-equivalent reading word. -/
theorem knuthEquiv_readingWord_slide_down
    {Q : Finset (ℕ × ℕ)} (hQ : IsSkewShape Q) {i j : ℕ} (hc : (i, j) ∈ Q)
    (hd : (i + 1, j) ∈ Q) {g : ℕ × ℕ → ℕ}
    (hmono : ∀ x ∈ Q.erase (i, j), ∀ y ∈ Q.erase (i, j), x < y → g x < g y)
    (hinj : Set.InjOn g (Q.erase (i, j) : Set (ℕ × ℕ)))
    (hright : (i, j + 1) ∈ Q → g (i + 1, j) < g (i, j + 1)) :
    KnuthEquiv (SkewFilling.mk' (Q.erase (i + 1, j))
        (Function.update g (i, j) (g (i + 1, j)))).readingWord
      (SkewFilling.mk' (Q.erase (i, j)) g).readingWord := by
  obtain ⟨lam, mu, -, hQe⟩ := hQ
  have hmem := mem_iff_of_eq_sdiff hQe
  have hC : ∀ x ∈ Q, x.2 ≤ Q.sup Prod.snd := fun x hx => Finset.le_sup (f := Prod.snd) hx
  have hR : ∀ x ∈ Q, x.1 ≤ Q.sup Prod.fst := fun x hx => Finset.le_sup (f := Prod.fst) hx
  have hCe : ∀ x, ∀ y ∈ Q.erase x, y.2 ≤ Q.sup Prod.snd := fun x y hy =>
    hC y (Finset.mem_of_mem_erase hy)
  have hRe : ∀ x, ∀ y ∈ Q.erase x, y.1 ≤ Q.sup Prod.fst := fun x y hy =>
    hR y (Finset.mem_of_mem_erase hy)
  rw [readingWord_eq _ (hRe _) (hCe _), readingWord_eq _ (hRe _) (hCe _)]
  refine knuthEquiv_flatMap_of_two_rows (hR _ hd) (fun i' h₁ h₂ =>
    rowWordUpTo_mk'_erase_eq hC (Ne.symm h₁) (Ne.symm h₂) fun l =>
      Function.update_of_ne (fun h => h₁ (congrArg Prod.fst h)) _ _) ?_
  exact knuthEquiv_rowWordUpTo_slide_down hC (hmem i) (hmem (i + 1))
    (mu.rowLen_anti _ _ (Nat.le_succ i)) (lam.rowLen_anti _ _ (Nat.le_succ i))
    ((hmem _ _).1 hc) ((hmem _ _).1 hd) hmono hinj hright

/-! ### One step of the inner sliding process -/

/-- If neither the right nor the lower neighbour of the hole `c` is a box of `S`, the sliding
process leaves the hole and the entries unchanged. -/
theorem innerSlideAux_of_notMem' {S : Finset (ℕ × ℕ)} {k : ℕ} {c : ℕ × ℕ} {f : ℕ × ℕ → ℕ}
    (h₁ : (c.1, c.2 + 1) ∉ S) (h₂ : (c.1 + 1, c.2) ∉ S) : innerSlideAux S k c f = (c, f) := by
  cases k <;> simp [innerSlideAux, h₁, h₂]

/-- The sliding process after `k + 1` moves is `k` moves after one move. -/
theorem innerSlideAux_succ_eq_innerSlideAux_one (S : Finset (ℕ × ℕ)) (k : ℕ) (c : ℕ × ℕ)
    (f : ℕ × ℕ → ℕ) :
    innerSlideAux S (k + 1) c f =
      innerSlideAux S k (innerSlideAux S 1 c f).1 (innerSlideAux S 1 c f).2 := by
  simp only [innerSlideAux]
  split_ifs with h₁ h₂ h₃
  · rfl
  · rfl
  · rfl
  · exact (innerSlideAux_of_notMem' h₁ h₃).symm

/-- The sliding process after `k + 1` moves is one more move after `k` moves. -/
theorem innerSlideAux_succ (S : Finset (ℕ × ℕ)) (k : ℕ) (c : ℕ × ℕ) (f : ℕ × ℕ → ℕ) :
    innerSlideAux S (k + 1) c f =
      innerSlideAux S 1 (innerSlideAux S k c f).1 (innerSlideAux S k c f).2 := by
  induction k generalizing c f with
  | zero => rfl
  | succ k ih =>
    rw [innerSlideAux_succ_eq_innerSlideAux_one S (k + 1), ih,
      ← innerSlideAux_succ_eq_innerSlideAux_one]

/-- One move of the inner sliding process: either nothing moves, or the hole moves to its right
neighbour `d`, or to its lower neighbour `d` (whose entry is then smaller than that of the right
neighbour, if that is a box of `S`), and the entry of `d` moves into the old hole. -/
theorem innerSlideAux_one (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ) (f : ℕ × ℕ → ℕ) :
    innerSlideAux S 1 c f = (c, f) ∨ ∃ d ∈ S, (d = (c.1, c.2 + 1) ∨
      (d = (c.1 + 1, c.2) ∧ ((c.1, c.2 + 1) ∈ S → f d < f (c.1, c.2 + 1)))) ∧
      innerSlideAux S 1 c f = (d, Function.update f c (f d)) := by
  simp only [innerSlideAux]
  split_ifs with h₁ h₂ h₃
  · exact Or.inr ⟨_, h₂.1, Or.inr ⟨rfl, fun _ => h₂.2⟩, rfl⟩
  · exact Or.inr ⟨_, h₁, Or.inl rfl, rfl⟩
  · exact Or.inr ⟨_, h₃, Or.inr ⟨rfl, fun h => absurd h h₁⟩, rfl⟩
  · exact Or.inl rfl

/-- Moving the entry of `d` into the hole `c` keeps the entries injective on the cells. -/
theorem injOn_update_erase {Q : Finset (ℕ × ℕ)} {c d : ℕ × ℕ} {g : ℕ × ℕ → ℕ}
    (hg : Set.InjOn g (Q.erase c : Set (ℕ × ℕ))) (hd : d ∈ Q) (hcd : c ≠ d) :
    Set.InjOn (Function.update g c (g d)) (Q.erase d : Set (ℕ × ℕ)) := by
  have hd' : d ∈ (Q.erase c : Set (ℕ × ℕ)) := by simpa [Finset.mem_erase] using ⟨hd, hcd.symm⟩
  intro x hx y hy hxy
  simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx hy
  have mem : ∀ z, z ∈ Q ∧ z ≠ d → z ≠ c → z ∈ (Q.erase c : Set (ℕ × ℕ)) := fun z hz hzc => by
    simpa [Finset.mem_erase] using ⟨hz.1, hzc⟩
  by_cases hxc : x = c <;> by_cases hyc : y = c
  · rw [hxc, hyc]
  · rw [hxc, Function.update_self, Function.update_of_ne hyc] at hxy
    exact absurd (hg hd' (mem y hy hyc) hxy).symm hy.2
  · rw [hyc, Function.update_self, Function.update_of_ne hxc] at hxy
    exact absurd (hg (mem x hx hxc) hd' hxy) hx.2
  · rw [Function.update_of_ne hxc, Function.update_of_ne hyc] at hxy
    exact hg (mem x hx hxc) (mem y hy hyc) hxy

/-- Rebuilding a filling from its own cells and entries gives the same filling. -/
theorem mk'_cells_entry (F : SkewFilling) : SkewFilling.mk' F.cells F.entry = F := by
  ext x
  · rfl
  · change (if x ∈ F.cells then F.entry x else 0) = F.entry x
    split_ifs with hx
    · rfl
    · exact (F.entry_eq_zero x hx).symm

/-- One move of the inner sliding process along its path `h`: the hole moves right or down
(down only when the lower entry is the smaller one), and the entry of the new hole moves into the
old one. -/
theorem innerSlideAux_succ_of_path {S : Finset (ℕ × ℕ)} {b : ℕ × ℕ} {f : ℕ × ℕ → ℕ} {m : ℕ}
    {h : ℕ → ℕ × ℕ} (hhole : ∀ t ≤ m, (innerSlideAux S t b f).1 = h t)
    (hlt : ∀ s t, s < t → t ≤ m → h s < h t) {t : ℕ} (ht : t < m) :
    (h (t + 1) = ((h t).1, (h t).2 + 1) ∨ (h (t + 1) = ((h t).1 + 1, (h t).2) ∧
      (((h t).1, (h t).2 + 1) ∈ S → (innerSlideAux S t b f).2 (h (t + 1)) <
        (innerSlideAux S t b f).2 ((h t).1, (h t).2 + 1)))) ∧
      (innerSlideAux S (t + 1) b f).2 =
        Function.update (innerSlideAux S t b f).2 (h t)
          ((innerSlideAux S t b f).2 (h (t + 1))) := by
  have e := innerSlideAux_succ S t b f
  rw [hhole t ht.le] at e
  rcases innerSlideAux_one S (h t) (innerSlideAux S t b f).2 with e₁ | ⟨d, -, hd, e₁⟩
  · have := congrArg Prod.fst (e.trans e₁)
    rw [hhole (t + 1) ht] at this
    exact absurd this (hlt t (t + 1) (Nat.lt_succ_self t) ht).ne'
  · obtain rfl : d = h (t + 1) := by
      have := congrArg Prod.fst (e.trans e₁)
      rw [hhole (t + 1) ht] at this
      exact this.symm
    exact ⟨hd, congrArg Prod.snd (e.trans e₁)⟩

/-- One move of an inner slide, moving the entry of `d` into the hole `c`, where `d` is the right
or (with the smaller entry) the lower neighbour of `c`, gives a Knuth-equivalent reading word. -/
theorem knuthEquiv_readingWord_move
    {Q : Finset (ℕ × ℕ)} (hQ : IsSkewShape Q) {c d : ℕ × ℕ} (hc : c ∈ Q) (hd' : d ∈ Q)
    {g : ℕ × ℕ → ℕ} (hmono : ∀ x ∈ Q.erase c, ∀ y ∈ Q.erase c, x < y → g x < g y)
    (hinj : Set.InjOn g (Q.erase c : Set (ℕ × ℕ)))
    (hd : d = (c.1, c.2 + 1) ∨
      (d = (c.1 + 1, c.2) ∧ ((c.1, c.2 + 1) ∈ Q → g d < g (c.1, c.2 + 1)))) :
    KnuthEquiv (SkewFilling.mk' (Q.erase d) (Function.update g c (g d))).readingWord
      (SkewFilling.mk' (Q.erase c) g).readingWord := by
  obtain ⟨i, j⟩ := c
  rcases hd with rfl | ⟨rfl, hright⟩
  · rw [readingWord_slide_right hQ hc hd' g]
    exact Relation.EqvGen.refl _
  · exact knuthEquiv_readingWord_slide_down hQ hc hd' hmono hinj
      hright

/-! ### Lemma A1.2.3 -/

/-- Lemma A1.2.3 for an inner slide: if `F` is a tableau and `b` a box marked `•` for it, then
`reading(jdt_b(F)) ~K reading(F)`. Each move of the hole changes the reading word by nothing (a
horizontal move) or by a two-row exchange (a vertical move). -/
theorem knuthEquiv_readingWord_jdtSlide_of_isInnerBox
    {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ} (hb : IsInnerBox F.cells b) :
    KnuthEquiv (jdtSlide F b).readingWord F.readingWord := by
  obtain ⟨-, m, -, -, h, h0, hrun, hhole, hmemS, -, hlt, -⟩ := innerSlideAux_path hF hb
  have hQ : IsSkewShape (insert b F.cells) := hb.2.2
  have hhQ : ∀ t ≤ m, h t ∈ insert b F.cells := fun t ht => by
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact h0 ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hmemS t ht0 ht)
  have hble : ∀ t ≤ m, b ≤ h t := fun t ht => by
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact h0.ge
    · exact h0.ge.trans (hlt 0 t ht0 ht).le
  have hinj : ∀ t ≤ m, Set.InjOn (innerSlideAux F.cells t b F.entry).2
      ((insert b F.cells).erase (h t) : Set (ℕ × ℕ)) := by
    intro t ht
    induction t with
    | zero =>
      rw [h0, Finset.erase_insert hb.1]
      exact hF.injOn
    | succ t ih =>
      rw [(innerSlideAux_succ_of_path hhole hlt ht).2]
      exact injOn_update_erase (ih (Nat.le_of_succ_le ht)) (hhQ (t + 1) ht)
        (hlt t (t + 1) (Nat.lt_succ_self t) ht).ne
  have key : ∀ t ≤ m, KnuthEquiv (SkewFilling.mk' ((insert b F.cells).erase (h t))
      (innerSlideAux F.cells t b F.entry).2).readingWord F.readingWord := by
    intro t ht
    induction t with
    | zero =>
      rw [h0, Finset.erase_insert hb.1]
      change KnuthEquiv (SkewFilling.mk' F.cells F.entry).readingWord F.readingWord
      rw [mk'_cells_entry]
      exact Relation.EqvGen.refl _
    | succ t ih =>
      have ht' := Nat.le_of_succ_le ht
      refine Relation.EqvGen.trans _ _ _ ?_ (ih ht')
      obtain ⟨hd, hf⟩ := innerSlideAux_succ_of_path hhole hlt ht
      have hmono := innerSlideAux_entry_lt hF hb t
      rw [hhole t ht'] at hmono
      rw [hf]
      refine knuthEquiv_readingWord_move hQ (hhQ t ht')
        (hhQ (t + 1) ht) hmono (hinj t ht') (hd.imp_right (And.imp_right fun hright hr =>
          hright ?_))
      rcases Finset.mem_insert.1 hr with hr | hr
      · have := (Prod.le_def.1 (hr ▸ hble t ht' : ((h t).1, (h t).2 + 1) ≤ h t)).2
        simp at this
      · exact hr
  have hT : jdtSlide F b = SkewFilling.mk' ((insert b F.cells).erase (h m))
      (innerSlideAux F.cells m b F.entry).2 := by
    unfold jdtSlide slideHole
    rw [hrun, hhole m le_rfl]
  exact hT ▸ key m le_rfl

/-- Lemma A1.2.3 (p. 420): each jeu de taquin slide converts the reading word of a tableau into a
Knuth-equivalent one, `reading(jdt_b(T)) ~K reading(T)`. Here `F` is a tableau with distinct
entries and `b` a box marked `•` or `∘` for it. -/
@[enumerative_combinatorics "lem_7A1_2_3"]
theorem knuthEquiv_readingWord_jdtSlide {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b ∨ IsOuterBox F.cells b) :
    KnuthEquiv (jdtSlide F b).readingWord F.readingWord := by
  rcases hb with hb | hb
  · exact knuthEquiv_readingWord_jdtSlide_of_isInnerBox hF hb
  · obtain ⟨-, hinner, hrev⟩ := jdtSlide_slideHole hF (Or.inr hb)
    have h := knuthEquiv_readingWord_jdtSlide_of_isInnerBox
      (SkewFilling.IsTableau.jdtSlide hF (Or.inr hb)).1 (hinner hb)
    rw [hrev] at h
    exact Relation.EqvGen.symm _ _ h

end

end EnumerativeCombinatorics

