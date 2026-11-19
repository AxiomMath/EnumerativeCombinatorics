/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.DescentSet
public import EnumerativeCombinatorics.Permutation.CDIndex.PsiOperator
public import EnumerativeCombinatorics.Poset.Eulerian.CDWeight

/-!
# The `cd`-words of `M`-equivalence classes

Section 1.6.3 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 59-60): the child patterns
of `M(w)` and the tokens they give, the substitution `c = a + b`, `d = ab + ba` on monomials,
Fact 3 (`∑_{v ∈ [w]} u_{D(v)}` is the image of `Φ_w`), Fact 4 (each class holds exactly one
alternating and one reverse alternating permutation), the number `E_n` of classes, and
equation (1.63) `Ψ_n = ∑_S β_n(S) u_S`. Noncommutative polynomials are elements of
`FreeAlgebra ℤ ABLetter` and `FreeAlgebra ℤ CDLetter`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

section CDIndex

/-- Whether a binary tree is nonempty. -/
def isNonemptyTree {β : Type*} : BinaryTree β → Bool
  | .nil => false
  | .node .. => true

/-- The child patterns (has a left successor, has a right successor) of the vertices of a binary
tree, read in symmetric order. -/
def childPatterns {β : Type*} : BinaryTree β → List (Bool × Bool)
  | .nil => []
  | .node _ l r => childPatterns l ++ (isNonemptyTree l, isNonemptyTree r) :: childPatterns r

/-- A binary tree is empty, as detected by `isNonemptyTree`, iff its symmetric-order reading is
empty. -/
theorem isNonemptyTree_eq_false_iff {β : Type*} (t : BinaryTree β) :
    isNonemptyTree t = false ↔ symmOrder t = [] := by
  cases t <;> simp [isNonemptyTree, symmOrder]

/-- `childPatterns t` has one entry for each vertex of `t`. -/
theorem length_childPatterns {β : Type*} (t : BinaryTree β) :
    (childPatterns t).length = (symmOrder t).length := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr => simp [childPatterns, symmOrder, ihl, ihr]

/-- Relabelling the vertices of a tree does not change whether it is nonempty. -/
theorem isNonemptyTree_map {β γ : Type*} (f : β → γ) (t : BinaryTree β) :
    isNonemptyTree (t.map f) = isNonemptyTree t := by
  cases t <;> rfl

/-- Relabelling the vertices of a tree does not change its child-pattern sequence. -/
theorem childPatterns_map {β γ : Type*} (f : β → γ) (t : BinaryTree β) :
    childPatterns (t.map f) = childPatterns t := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr => simp [childPatterns, BinaryTree.map, ihl, ihr, isNonemptyTree_map]

/-- In a tree with distinct labels, the child pattern of the `i`-th label in symmetric order is the
`i`-th entry of `childPatterns`. -/
theorem childPattern_getElem {t : BinaryTree ℕ} (hnd : (symmOrder t).Nodup) (i : ℕ)
    (hi : i < (symmOrder t).length) : childPattern (symmOrder t)[i] t = (childPatterns t)[i]? := by
  induction t generalizing i with
  | nil => simp [symmOrder] at hi
  | node b l r ihl ihr =>
    simp only [symmOrder] at hnd hi ⊢
    have hnd' := List.nodup_append.1 hnd
    have hbr := List.nodup_cons.1 hnd'.2.1
    simp only [childPatterns]
    rcases lt_trichotomy i (symmOrder l).length with h | h | h
    · rw [List.getElem_append_left h, List.getElem?_append_left (by rwa [length_childPatterns])]
      have hx : (symmOrder l)[i] ≠ b := fun hx =>
        hnd'.2.2 _ (List.getElem_mem h) _ (List.mem_cons_self) hx
      simp [childPattern, Ne.symm hx, ihl hnd'.1 i h,
        List.getElem?_eq_getElem (show i < (childPatterns l).length by rwa [length_childPatterns])]
    · subst h
      cases l <;> cases r <;>
        simp [List.getElem_append_right, childPattern, length_childPatterns, isNonemptyTree]
    · have h' : i - (symmOrder l).length - 1 < (symmOrder r).length := by
        simp only [List.length_append, List.length_cons] at hi
        omega
      have hget : (symmOrder l ++ b :: symmOrder r)[i] =
          (symmOrder r)[i - (symmOrder l).length - 1] := by
        rw [List.getElem_append_right (by omega)]
        rw [List.getElem_cons]
        simp only [show i - (symmOrder l).length ≠ 0 by omega, ↓reduceDIte]
      rw [hget, List.getElem?_append_right (by rw [length_childPatterns]; omega),
        length_childPatterns, List.getElem?_cons, if_neg (by omega)]
      have hmem := List.getElem_mem h'
      have hx : (symmOrder r)[i - (symmOrder l).length - 1] ≠ b := fun hx => hbr.1 (hx ▸ hmem)
      have hxl : (symmOrder r)[i - (symmOrder l).length - 1] ∉ symmOrder l := fun hxl =>
        hnd'.2.2 _ hxl _ (List.mem_cons_of_mem _ hmem) rfl
      simp only [childPattern, Ne.symm hx, if_false, childPattern_eq_none hxl, Option.none_or]
      rw [ihr hbr.2 _ h']

/-- The number of internal vertices of a binary tree is the number of its vertices with at least
one successor. -/
theorem numInternal_eq_countP {β : Type*} (t : BinaryTree β) :
    numInternal t = (childPatterns t).countP (· ≠ (false, false)) := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [numInternal, childPatterns, List.countP_append, List.countP_cons, ihl, ihr]
    cases l <;> cases r <;> simp [isNonemptyTree] <;> omega

/-- The child-pattern sequences of min-max trees: a word in the tokens `(false, true)` and
`(false, false) (true, true)`, followed by a final `(false, false)`. -/
inductive IsMinMaxPatterns : List (Bool × Bool) → Prop
  | last : IsMinMaxPatterns [(false, false)]
  | c {P} : IsMinMaxPatterns P → IsMinMaxPatterns ((false, true) :: P)
  | ed {P} : IsMinMaxPatterns P → IsMinMaxPatterns ((false, false) :: (true, true) :: P)

/-- A good pattern sequence is nonempty. -/
theorem IsMinMaxPatterns.ne_nil {P : List (Bool × Bool)} (h : IsMinMaxPatterns P) : P ≠ [] := by
  cases h <;> simp

/-- Two good pattern sequences joined by an entry `(true, true)` form a good pattern sequence. -/
theorem IsMinMaxPatterns.append {A B : List (Bool × Bool)} (hA : IsMinMaxPatterns A)
    (hB : IsMinMaxPatterns B) :
    IsMinMaxPatterns (A ++ (true, true) :: B) := by
  induction hA with
  | last => exact .ed hB
  | c _ ih => exact .c ih
  | ed _ ih => exact .ed ih

/-- No entry of a good pattern sequence is `(true, false)`. -/
theorem IsMinMaxPatterns.ne_true_false {P : List (Bool × Bool)} (h : IsMinMaxPatterns P) :
    ∀ x ∈ P, x ≠ (true, false) := by
  induction h with
  | last => simp
  | c _ ih => simpa using ih
  | ed _ ih => simpa using ih

/-- In a good pattern sequence, an entry `(false, false)` other than the last is followed by
`(true, true)`. -/
theorem IsMinMaxPatterns.succ_of_endpoint {P : List (Bool × Bool)} (h : IsMinMaxPatterns P) :
    ∀ i, P[i]? = some (false, false) → i + 1 < P.length → P[i + 1]? = some (true, true) := by
  induction h with
  | last => simp
  | c _ ih =>
    rintro (_ | i) hi hl
    · simp at hi
    · simpa using ih i (by simpa using hi) (by simpa using hl)
  | ed _ ih =>
    rintro (_ | _ | i) hi hl
    · simp
    · simp at hi
    · simpa using ih i (by simpa using hi) (by simpa using hl)

/-- In a good pattern sequence, an entry `(true, true)` is neither the first nor the last. -/
theorem IsMinMaxPatterns.bounds_of_two {P : List (Bool × Bool)} (h : IsMinMaxPatterns P) :
    ∀ i, P[i]? = some (true, true) → 1 ≤ i ∧ i + 1 < P.length := by
  induction h with
  | last => rintro (_ | i) hi <;> simp at hi
  | c _ ih =>
    rintro (_ | i) hi
    · simp at hi
    · have := ih i (by simpa using hi)
      simp
      omega
  | @ed P hP ih =>
    rintro (_ | _ | i) hi
    · simp at hi
    · have := List.length_pos_iff.2 hP.ne_nil
      simp only [Nat.reduceAdd, List.length_cons, le_refl, true_and]
      omega
    · have := ih i (by simpa using hi)
      simp
      omega

/-- The cd-letter of a child pattern: `c` for only a right successor, `d` for two. -/
def patternCDLetter : Bool × Bool → Option CDLetter
  | (true, true) => some .d
  | (false, true) => some .c
  | (true, false) => none
  | (false, false) => none

/-- The cd-word of a pattern sequence. -/
def patternCDWord (P : List (Bool × Bool)) : List CDLetter := P.filterMap patternCDLetter

/-- The `cd`-word of a good pattern sequence has one letter for each entry other than
`(false, false)`. -/
theorem IsMinMaxPatterns.length_patternCDWord {P : List (Bool × Bool)} (h : IsMinMaxPatterns P) :
    (patternCDWord P).length = P.countP (· ≠ (false, false)) := by
  induction h with
  | last => rfl
  | c _ ih =>
    simp [patternCDWord, patternCDLetter] at ih ⊢
    omega
  | ed _ ih =>
    simp only [patternCDWord] at ih ⊢
    rw [List.filterMap_cons, List.filterMap_cons]
    simp [patternCDLetter, ih]

end CDIndex

section CDIndex

/-- A binary tree whose symmetric-order reading is empty is empty. -/
theorem eq_nil_of_symmOrder_eq_nil {β : Type*} {t : BinaryTree β} (h : symmOrder t = []) :
    t = .nil := by
  cases t with
  | nil => rfl
  | node a l r => simp [symmOrder] at h

/-- If neither the minimum nor the maximum of `l` is its first entry, then the earlier of the two
is not its last entry. -/
theorem min_idxOf_add_one_lt_length {l : List ℕ} {mn mx : ℕ} (hmn : l.min? = some mn)
    (hmx : l.max? = some mx) (h0 : min (l.idxOf mn) (l.idxOf mx) ≠ 0) :
    min (l.idxOf mn) (l.idxOf mx) + 1 < l.length := by
  have hmn' := List.min?_eq_some_iff.1 hmn
  have hmx' := List.max?_eq_some_iff.1 hmx
  have ha : l.idxOf mn < l.length := List.idxOf_lt_length_of_mem hmn'.1
  have hb : l.idxOf mx < l.length := List.idxOf_lt_length_of_mem hmx'.1
  by_cases hab : l.idxOf mn = l.idxOf mx
  · exfalso
    have e1 := List.getElem_idxOf ha
    have e2 := List.getElem_idxOf hb
    simp only [hab] at e1
    have hmm : mn = mx := e1.symm.trans e2
    cases l with
    | nil => simp at hmn
    | cons x t =>
      obtain rfl : x = mn := le_antisymm (hmm ▸ hmx'.2 x (by simp)) (hmn'.2 x (by simp))
      simp [List.idxOf_cons_self] at h0
  · omega

/-- `M(l)` reads back `l` in symmetric order, and its pattern sequence is good. -/
theorem minMaxTreeAux_spec : ∀ (fuel : ℕ) (l : List ℕ), l.length ≤ fuel →
    symmOrder (minMaxTreeAux fuel l) = l ∧
      (l ≠ [] → IsMinMaxPatterns (childPatterns (minMaxTreeAux fuel l)))
  | 0, l, h => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [minMaxTreeAux, symmOrder]
  | fuel + 1, l, h => by
    rcases eq_or_ne l [] with rfl | hl
    · simp [minMaxTreeAux, symmOrder]
    obtain ⟨mn, hmn⟩ := Option.ne_none_iff_exists'.1 (mt List.min?_eq_none_iff.1 hl)
    obtain ⟨mx, hmx⟩ := Option.ne_none_iff_exists'.1 (mt List.max?_eq_none_iff.1 hl)
    have heq : minMaxTreeAux (fuel + 1) l =
        .node (l.getD (min (l.idxOf mn) (l.idxOf mx)) 0)
          (minMaxTreeAux fuel (l.take (min (l.idxOf mn) (l.idxOf mx))))
          (minMaxTreeAux fuel (l.drop (min (l.idxOf mn) (l.idxOf mx) + 1))) := by
      simp only [minMaxTreeAux, hmn, hmx]
    have ha : l.idxOf mn < l.length :=
      List.idxOf_lt_length_of_mem (List.min?_eq_some_iff.1 hmn).1
    rw [heq]
    generalize hj : min (l.idxOf mn) (l.idxOf mx) = j
    have hjl : j < l.length := by omega
    obtain ⟨ihL1, ihL2⟩ := minMaxTreeAux_spec fuel (l.take j) (by simp; omega)
    obtain ⟨ihR1, ihR2⟩ := minMaxTreeAux_spec fuel (l.drop (j + 1)) (by simp; omega)
    refine ⟨?_, fun _ => ?_⟩
    · simp only [symmOrder, ihL1, ihR1, List.getD_eq_getElem _ _ hjl, List.getElem_cons_drop,
        List.take_append_drop]
    have hR : j ≠ 0 → l.drop (j + 1) ≠ [] := fun hj0 => by
      have := min_idxOf_add_one_lt_length hmn hmx (by omega)
      rw [ne_eq, List.drop_eq_nil_iff]
      omega
    simp only [childPatterns]
    by_cases hj0 : j = 0
    · have hTL : minMaxTreeAux fuel (l.take j) = .nil :=
        eq_nil_of_symmOrder_eq_nil (by rw [ihL1, hj0, List.take_zero])
      rw [hTL]
      by_cases hR0 : l.drop (j + 1) = []
      · have hTR : minMaxTreeAux fuel (l.drop (j + 1)) = .nil :=
          eq_nil_of_symmOrder_eq_nil (by rw [ihR1, hR0])
        rw [hTR]
        exact .last
      · have hTR : isNonemptyTree (minMaxTreeAux fuel (l.drop (j + 1))) = true := by
          rwa [← Bool.not_eq_false, isNonemptyTree_eq_false_iff, ihR1]
        rw [hTR]
        exact .c (ihR2 hR0)
    · have hL0 : l.take j ≠ [] := by simp [hl]; omega
      have hTL : isNonemptyTree (minMaxTreeAux fuel (l.take j)) = true := by
        rwa [← Bool.not_eq_false, isNonemptyTree_eq_false_iff, ihL1]
      have hTR : isNonemptyTree (minMaxTreeAux fuel (l.drop (j + 1))) = true := by
        rw [← Bool.not_eq_false, isNonemptyTree_eq_false_iff, ihR1]
        exact hR hj0
      rw [hTL, hTR]
      exact (ihL2 hL0).append (ihR2 (hR hj0))

/-- The min-max tree `M(l)` of any word `l` (no distinctness hypothesis) reads back `l` in
symmetric order. -/
theorem symmOrder_minMaxTree_eq_self (l : List ℕ) : symmOrder (minMaxTree l) = l :=
  (minMaxTreeAux_spec _ l le_rfl).1

/-- The pattern sequence of the min-max tree of a nonempty list is good. -/
theorem isMinMaxPatterns_childPatterns_minMaxTree {l : List ℕ} (hl : l ≠ []) :
    IsMinMaxPatterns (childPatterns (minMaxTree l)) :=
  (minMaxTreeAux_spec _ l le_rfl).2 hl

end CDIndex

section CDIndex

open FreeAlgebra

/-- The `ab`-words occurring in `θ(m)` for a `cd`-word `m`: each `c` becomes `a` or `b`, each `d`
becomes `ab` or `ba`. -/
noncomputable def cdSubstSupport : List CDLetter → Finset (List ABLetter)
  | [] => {[]}
  | .c :: m => (cdSubstSupport m).image (.a :: ·) ∪ (cdSubstSupport m).image (.b :: ·)
  | .d :: m =>
    (cdSubstSupport m).image (fun W => .a :: .b :: W) ∪
      (cdSubstSupport m).image (fun W => .b :: .a :: W)

/-- The monomial of an `ab`-word. -/
noncomputable def abMonomial (W : List ABLetter) : FreeAlgebra ℤ ABLetter := (W.map (ι ℤ)).prod

/-- Substituting `c = a + b`, `d = ab + ba` into the monomial of a `cd`-word `m` gives the sum of
the monomials of the `ab`-words in `cdSubstSupport m`. -/
theorem cdSubst_prod (m : List CDLetter) :
    cdSubst (m.map (ι ℤ)).prod = ∑ W ∈ cdSubstSupport m, abMonomial W := by
  induction m with
  | nil => simp [cdSubstSupport, abMonomial]
  | cons x m ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih]
    cases x
    · rw [cdSubstSupport, sum_union, sum_image (fun _ _ _ _ h => List.cons_injective h),
        sum_image (fun _ _ _ _ h => List.cons_injective h)]
      · simp [cdSubst, abMonomial, add_mul, mul_sum, sum_add_distrib]
      · rw [disjoint_left]; simp
    · rw [cdSubstSupport, sum_union, sum_image (fun _ _ _ _ h => by simpa using h),
        sum_image (fun _ _ _ _ h => by simpa using h)]
      · simp [cdSubst, abMonomial, add_mul, mul_sum, mul_assoc, sum_add_distrib]
      · rw [disjoint_left]; simp

/-- A `cd`-word `m` gives `2 ^ m.length` distinct `ab`-words. -/
theorem card_cdSubstSupport (m : List CDLetter) : (cdSubstSupport m).card = 2 ^ m.length := by
  induction m with
  | nil => simp [cdSubstSupport]
  | cons x m ih =>
    cases x
    · rw [cdSubstSupport, card_union_of_disjoint (by rw [disjoint_left]; simp),
        card_image_of_injective _ List.cons_injective,
        card_image_of_injective _ List.cons_injective, ih, List.length_cons, pow_succ]
      ring
    · rw [cdSubstSupport, card_union_of_disjoint (by rw [disjoint_left]; simp),
        card_image_of_injective _ (fun _ _ h => by simpa using h),
        card_image_of_injective _ (fun _ _ h => by simpa using h), ih, List.length_cons, pow_succ]
      ring

/-- Every `ab`-word in `cdSubstSupport m` has length the degree of `m`. -/
theorem length_of_mem_cdSubstSupport {m : List CDLetter} {W : List ABLetter}
    (h : W ∈ cdSubstSupport m) :
    W.length = cdWeight m := by
  induction m generalizing W with
  | nil =>
    obtain rfl : W = [] := by simpa [cdSubstSupport] using h
    rfl
  | cons x m ih =>
    cases x <;> simp only [cdSubstSupport, mem_union, mem_image] at h <;>
      rcases h with ⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩ <;> simp [cdWeight, ih hV] <;> omega

/-- The degree of the `cd`-word of a good pattern sequence is one less than its length. -/
theorem IsMinMaxPatterns.cdWeight_patternCDWord {P : List (Bool × Bool)} (h : IsMinMaxPatterns P) :
    cdWeight (patternCDWord P) + 1 = P.length := by
  induction h with
  | last => rfl
  | c _ ih =>
    simp [patternCDWord, patternCDLetter, cdWeight] at ih ⊢
    omega
  | ed _ ih =>
    simp only [patternCDWord] at ih ⊢
    rw [List.filterMap_cons, List.filterMap_cons]
    simp [patternCDLetter, cdWeight] at ih ⊢
    omega

/-- The word `e_k e_{k+1} ⋯ e_{k+m-1}` with `e_i = b` if `i ∈ S` and `e_i = a` otherwise. -/
def abWordOfSet (k m : ℕ) (S : Finset ℕ) : List ABLetter :=
  (List.range' k m).map fun i => if i ∈ S then .b else .a

/-- The monomial `u_S` is the monomial of the `ab`-word `abWordOfSet 1 (n - 1) S`. -/
theorem charMonomial_eq_abMonomial (S : Finset ℕ) :
    charMonomial n S = abMonomial (abWordOfSet 1 (n - 1) S) := by
  simp only [charMonomial, abMonomial, abWordOfSet, List.map_map]
  congr 1

/-- `abWordOfSet k (m + 1) S` is the letter at position `k` followed by
`abWordOfSet (k + 1) m S`. -/
theorem abWordOfSet_succ (k m : ℕ) (S : Finset ℕ) :
    abWordOfSet k (m + 1) S = (if k ∈ S then .b else .a) :: abWordOfSet (k + 1) m S := by
  simp [abWordOfSet, List.range'_succ]

/-- A word starting with any letter lies in `cdSubstSupport (c :: m)` iff its tail lies in
`cdSubstSupport m`. -/
theorem cons_mem_cdSubstSupport_c_iff (x : ABLetter) (V : List ABLetter) (m : List CDLetter) :
    x :: V ∈ cdSubstSupport (.c :: m) ↔ V ∈ cdSubstSupport m := by
  cases x <;> simp [cdSubstSupport]

/-- A word `x y V` lies in `cdSubstSupport (d :: m)` iff `x ≠ y` and `V` lies in
`cdSubstSupport m`. -/
theorem cons_cons_mem_cdSubstSupport_d_iff (x y : ABLetter) (V : List ABLetter)
    (m : List CDLetter) :
    x :: y :: V ∈ cdSubstSupport (.d :: m) ↔ x ≠ y ∧ V ∈ cdSubstSupport m := by
  cases x <;> cases y <;> simp [cdSubstSupport]

/-- The letters of `abWordOfSet` at positions `i` and `j` differ iff exactly one of them is in
`S`. -/
theorem ite_mem_ne_ite_mem_iff (S : Finset ℕ) (i j : ℕ) :
    ((if i ∈ S then ABLetter.b else .a) ≠ if j ∈ S then .b else .a) ↔ (i ∈ S ↔ j ∉ S) := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- Membership of `abWordOfSet` in `cdSubstSupport` of a good pattern sequence: the condition is
that exactly one of the two positions of each `d` is in `S`. -/
theorem IsMinMaxPatterns.abWordOfSet_mem_cdSubstSupport_iff {P : List (Bool × Bool)}
    (h : IsMinMaxPatterns P) (k : ℕ) (S : Finset ℕ) :
    abWordOfSet k (P.length - 1) S ∈ cdSubstSupport (patternCDWord P) ↔
      ∀ i, P[i]? = some (true, true) → (k + i - 1 ∈ S ↔ k + i ∉ S) := by
  induction h generalizing k with
  | last =>
    simp only [List.length_singleton, Nat.sub_self, abWordOfSet, List.range'_zero, List.map_nil,
      patternCDWord, List.filterMap_cons, patternCDLetter, List.filterMap_nil, cdSubstSupport,
      mem_singleton, true_iff]
    rintro (_ | i) hi <;> simp at hi
  | @c P hP ih =>
    have hlen : P.length = (P.length - 1) + 1 := by
      have := List.length_pos_iff.2 hP.ne_nil
      omega
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [hlen, abWordOfSet_succ]
    simp only [patternCDWord, List.filterMap_cons, patternCDLetter] at ih ⊢
    rw [cons_mem_cdSubstSupport_c_iff, ih (k + 1)]
    constructor
    · rintro H (_ | i) hi
      · simp at hi
      · have := H i (by simpa using hi)
        rwa [show k + (i + 1) = k + 1 + i by omega]
    · intro H i hi
      have := H (i + 1) (by simpa using hi)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
  | @ed P hP ih =>
    have hlen : P.length + 1 = (P.length - 1) + 1 + 1 := by
      have := List.length_pos_iff.2 hP.ne_nil
      omega
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [hlen, abWordOfSet_succ, abWordOfSet_succ, show k + 1 + 1 = k + 2 from rfl]
    simp only [patternCDWord, List.filterMap_cons, patternCDLetter] at ih ⊢
    rw [cons_cons_mem_cdSubstSupport_d_iff, ih (k + 2), ite_mem_ne_ite_mem_iff]
    constructor
    · rintro ⟨hxy, H⟩ (_ | _ | i) hi
      · simp at hi
      · simpa using hxy
      · have := H i (by simpa using hi)
        rwa [show k + (i + 2) = k + 2 + i by omega]
    · intro H
      refine ⟨by simpa using H 1 (by simp), fun i hi => ?_⟩
      have := H (i + 2) (by simpa using hi)
      rwa [show k + (i + 2) = k + 2 + i by omega] at this

end CDIndex

section CDIndex

open FreeAlgebra

/-- The child-pattern sequence of `M(w)`, in the order of the positions of `w`. -/
def minMaxPatterns (w : Equiv.Perm (Fin n)) : List (Bool × Bool) :=
  childPatterns (minMaxTree (permWord w))

/-- The pattern sequence of `M(w)` has length `n`. -/
theorem length_minMaxPatterns (w : Equiv.Perm (Fin n)) : (minMaxPatterns w).length = n := by
  rw [minMaxPatterns, length_childPatterns, symmOrder_minMaxTree_eq_self, permWord,
    List.length_ofFn]

/-- The child pattern in `M(w)` of the entry `w i + 1` is the `i`-th entry of `minMaxPatterns w`. -/
theorem childPattern_eq_minMaxPatterns (w : Equiv.Perm (Fin n)) (i : Fin n) :
    childPattern ((w i).val + 1) (minMaxTree (permWord w)) = (minMaxPatterns w)[i.val]? := by
  have h := childPattern_getElem (t := minMaxTree (permWord w))
    (by rw [symmOrder_minMaxTree_eq_self]; exact nodup_permWord w) i.val
    (by simp [symmOrder_minMaxTree_eq_self, permWord])
  rw [minMaxPatterns, ← h]
  congr 1
  simp [symmOrder_minMaxTree_eq_self, permWord]

/-- `v ∈ [w]` iff `v` is reached from `w` by a finite sequence of operators `ψ_i`. -/
theorem mem_mClass_iff {w v : Equiv.Perm (Fin n)} :
    v ∈ mClass w ↔ Relation.ReflTransGen (fun x y => ∃ i, y = psi x i) w v := by
  simp [mClass]

/-- Every permutation lies in its own class. -/
theorem mem_mClass_self (w : Equiv.Perm (Fin n)) : w ∈ mClass w :=
  mem_mClass_iff.2 Relation.ReflTransGen.refl

/-- The class `[w]` is closed under each operator `ψ_i`. -/
theorem psi_mem_mClass {w v : Equiv.Perm (Fin n)} (h : v ∈ mClass w) (i : Fin n) :
    psi v i ∈ mClass w :=
  mem_mClass_iff.2 ((mem_mClass_iff.1 h).tail ⟨i, rfl⟩)

/-- All elements of a class `[w]` have the same pattern sequence. -/
theorem minMaxPatterns_eq_of_mem_mClass {w v : Equiv.Perm (Fin n)} (h : v ∈ mClass w) :
    minMaxPatterns v = minMaxPatterns w := by
  rw [mem_mClass_iff] at h
  induction h with
  | refl => rfl
  | tail _ hyz ih =>
    obtain ⟨i, rfl⟩ := hyz
    rw [← ih, minMaxPatterns, minMaxPatterns, ← childPatterns_map (fun _ => ()),
      minMaxTree_psi_shape, childPatterns_map]

/-- For `n ≠ 0`, the pattern sequence of `M(w)` is good. -/
theorem isMinMaxPatterns_minMaxPatterns (hn : n ≠ 0) (w : Equiv.Perm (Fin n)) :
    IsMinMaxPatterns (minMaxPatterns w) :=
  isMinMaxPatterns_childPatterns_minMaxTree (by simp [permWord, hn])

/-- The letter `f_i` of `Φ_w` given the child pattern of `a_i`. -/
noncomputable def cdLetterOf : Option (Bool × Bool) → FreeAlgebra ℤ CDLetter
  | some (true, true) => ι ℤ CDLetter.d
  | some (false, true) => ι ℤ CDLetter.c
  | _ => 1

/-- `Φ_w` is the product over the positions `i` of the letters given by the child pattern of
`w i + 1` in `M(w)`. -/
theorem cdWord_eq_prod_cdLetterOf (w : Equiv.Perm (Fin n)) :
    cdWord w = ((List.finRange n).map fun i =>
      cdLetterOf (childPattern ((w i).val + 1) (minMaxTree (permWord w)))).prod := by
  unfold cdWord cdLetterOf
  rfl

/-- The product of the letters of a pattern sequence is the monomial of its `cd`-word. -/
theorem prod_map_cdLetterOf (P : List (Bool × Bool)) :
    (P.map fun p => cdLetterOf (some p)).prod = ((patternCDWord P).map (ι ℤ)).prod := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rcases p with ⟨_ | _, _ | _⟩ <;>
      simp [patternCDWord, patternCDLetter, cdLetterOf, ih] at ih ⊢ <;> rfl

/-- `Φ_w` is the monomial of the `cd`-word of the pattern sequence of `M(w)`. -/
theorem cdWord_eq_prod_patternCDWord (w : Equiv.Perm (Fin n)) :
    cdWord w = ((patternCDWord (minMaxPatterns w)).map (ι ℤ)).prod := by
  rw [cdWord_eq_prod_cdLetterOf, ← prod_map_cdLetterOf]
  simp only [childPattern_eq_minMaxPatterns]
  congr 1
  apply List.ext_getElem
  · simp [length_minMaxPatterns]
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    rw [List.getElem?_eq_getElem (by simpa [length_minMaxPatterns] using h1)]
    rfl

/-- For `n ≠ 0`, the number of internal vertices of `M(w)` is the length of the `cd`-word of its
pattern sequence. -/
theorem numInternal_eq_length_patternCDWord (hn : n ≠ 0) (w : Equiv.Perm (Fin n)) :
    numInternal (minMaxTree (permWord w)) = (patternCDWord (minMaxPatterns w)).length := by
  rw [numInternal_eq_countP, (isMinMaxPatterns_minMaxPatterns hn w).length_patternCDWord,
    minMaxPatterns]

/-- A permutation is alternating iff its descent set is the set of odd elements of `[n - 1]`. -/
theorem isAlternating_iff_descentSet (v : Equiv.Perm (Fin n)) :
    IsAlternating ⇑v ↔ descentSet ⇑v = (Icc 1 (n - 1)).filter Odd := by
  constructor
  · intro h
    ext x
    simp only [mem_filter, mem_Icc]
    constructor
    · intro hx
      have hI := mem_Icc.1 (descentSet_subset_Icc _ hx)
      obtain ⟨i, j, hij, hlt, rfl⟩ := (mem_descentSet_iff _).1 hx
      exact ⟨hI, (h i j hij).2 hlt |>.add_one⟩
    · rintro ⟨⟨h1, h2⟩, hodd⟩
      have hi : x - 1 < n := by omega
      have hj : x < n := by omega
      have := (h ⟨x - 1, hi⟩ ⟨x, hj⟩ (by simp; omega)).1
        (by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by simp; omega⟩)
      have hx := (succ_mem_descentSet_iff (⇑v) (i := ⟨x - 1, hi⟩) (j := ⟨x, hj⟩)
        (by simp; omega)).2 this
      simpa [show x - 1 + 1 = x by omega] using hx
  · intro h i j hij
    rw [← succ_mem_descentSet_iff _ hij, h]
    simp only [mem_filter, mem_Icc, Nat.odd_add_one, Nat.not_odd_iff_even]
    have := j.isLt
    exact ⟨fun he => ⟨⟨by omega, by omega⟩, he⟩, And.right⟩

/-- A permutation is reverse alternating iff its descent set is the set of even elements of
`[n - 1]`. -/
theorem isReverseAlternating_iff_descentSet (v : Equiv.Perm (Fin n)) :
    IsReverseAlternating ⇑v ↔ descentSet ⇑v = (Icc 1 (n - 1)).filter Even := by
  have key : ∀ i j : Fin n, j.val = i.val + 1 → (v i < v j ↔ i.val + 1 ∉ descentSet ⇑v) := by
    intro i j hij
    rw [succ_mem_descentSet_iff _ hij, not_lt]
    have hne : v i ≠ v j := fun h => by
      have := congrArg Fin.val (v.injective h)
      omega
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩
  constructor
  · intro h
    ext x
    simp only [mem_filter, mem_Icc]
    constructor
    · intro hx
      have hI := mem_Icc.1 (descentSet_subset_Icc _ hx)
      obtain ⟨i, j, hij, hlt, rfl⟩ := (mem_descentSet_iff _).1 hx
      exact ⟨hI, Nat.even_add_one.2 (mt (h i j hij).1 (not_lt.2 hlt.le))⟩
    · rintro ⟨⟨h1, h2⟩, hev⟩
      have hi : x - 1 < n := by omega
      have hj : x < n := by omega
      have hne : ¬ Even (x - 1) := by
        rwa [← Nat.even_add_one, show x - 1 + 1 = x by omega]
      have := mt (key ⟨x - 1, hi⟩ ⟨x, hj⟩ (by simp; omega)).2
        (mt (h ⟨x - 1, hi⟩ ⟨x, hj⟩ (by simp; omega)).2 hne)
      simpa [show x - 1 + 1 = x by omega] using this
  · intro h i j hij
    rw [key i j hij, h]
    simp only [mem_filter, mem_Icc, Nat.even_add_one, not_and, not_not]
    have := j.isLt
    exact ⟨fun he _ => he, fun hh => hh ⟨by omega, by omega⟩⟩

end CDIndex

section CDIndex

/-- The sets `X ⊆ [n - 1]` containing exactly one of `i, i + 1` for each position `i` whose vertex
has two successors in `M(w)`: the descent sets of the class `[w]`. -/
def descentClassSets (w : Equiv.Perm (Fin n)) : Finset (Finset ℕ) :=
  (Icc 1 (n - 1)).powerset.filter fun X =>
    ∀ i < n, (minMaxPatterns w)[i]? = some (true, true) → (i ∈ X ↔ i + 1 ∉ X)

/-- A condition at the positions of `(true, true)` in `minMaxPatterns w` holds at those below `n`
iff it holds at all of them. -/
theorem forall_minMaxPatterns_iff (w : Equiv.Perm (Fin n)) (Q : ℕ → Prop) :
    (∀ i < n, (minMaxPatterns w)[i]? = some (true, true) → Q i) ↔
      (∀ i, (minMaxPatterns w)[i]? = some (true, true) → Q i) := by
  refine ⟨fun h i hi => h i ?_ hi, fun h i _ hi => h i hi⟩
  have := (List.getElem?_eq_some_iff.1 hi).1
  rwa [length_minMaxPatterns] at this

/-- The descent set of each element of `[w]` lies in `descentClassSets w`. -/
theorem descentSet_mem_descentClassSets {w v : Equiv.Perm (Fin n)} (h : v ∈ mClass w) :
    descentSet ⇑v ∈ descentClassSets w := by
  refine mem_filter.2 ⟨mem_powerset.2 (descentSet_subset_Icc _), fun i hin hi => ?_⟩
  exact xor_mem_descentSet v ⟨i, hin⟩
    (by rw [childPattern_eq_minMaxPatterns, minMaxPatterns_eq_of_mem_mClass h]; exact hi)

/-- For each `q ≤ n - 1`, some element of `[w]` has a descent set agreeing with a given set of
`descentClassSets w` up to `q`. -/
theorem exists_mem_mClass_descentSet_agree (hn : n ≠ 0) (w : Equiv.Perm (Fin n)) {X : Finset ℕ}
    (hX : X ∈ descentClassSets w) :
    ∀ q ≤ n - 1, ∃ v ∈ mClass w, ∀ j ≤ q, (j ∈ descentSet ⇑v ↔ j ∈ X) := by
  obtain ⟨hXsub, hXxor⟩ := mem_filter.1 hX
  have hgood := isMinMaxPatterns_minMaxPatterns hn w
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨w, mem_mClass_self w, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact ⟨fun h => by simpa using descentSet_subset_Icc _ h,
      fun h => by simpa using mem_powerset.1 hXsub h⟩
  | succ q ih =>
    intro hq
    obtain ⟨v, hv, hagree⟩ := ih (by omega)
    by_cases hq1 : (q + 1 ∈ descentSet ⇑v ↔ q + 1 ∈ X)
    · exact ⟨v, hv, fun j hj =>
        (Nat.lt_or_eq_of_le hj).elim (fun hj => hagree j (by omega)) fun h => h ▸ hq1⟩
    have hqn : q < n := by omega
    have hpv : ∀ k (hk : k < n), childPattern ((v ⟨k, hk⟩).val + 1) (minMaxTree (permWord v)) =
        (minMaxPatterns w)[k]? := fun k hk => by
      rw [childPattern_eq_minMaxPatterns, minMaxPatterns_eq_of_mem_mClass hv]
    obtain ⟨p, hp⟩ : ∃ p, (minMaxPatterns w)[q]? = some p :=
      Option.ne_none_iff_exists'.1 (by simp [length_minMaxPatterns, hqn])
    rcases p with ⟨_ | _, _ | _⟩
    · have hq2 : q + 1 < n := by omega
      have hD := hgood.succ_of_endpoint q hp (by rw [length_minMaxPatterns]; exact hq2)
      refine ⟨psi v ⟨q + 1, hq2⟩, psi_mem_mClass hv _, fun j hj => ?_⟩
      rw [descentSet_psi_of_two v ⟨q + 1, hq2⟩ (by rw [hpv]; exact hD), mem_symmDiff]
      simp only [mem_insert, mem_singleton]
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · have := hagree j (by omega)
        grind
      · tauto
    · refine ⟨psi v ⟨q, hqn⟩, psi_mem_mClass hv _, fun j hj => ?_⟩
      rw [descentSet_psi_of_right v ⟨q, hqn⟩ (by rw [hpv]; exact hp), mem_symmDiff]
      simp only [mem_singleton]
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · have := hagree j (by omega)
        grind
      · tauto
    · exact absurd rfl (hgood.ne_true_false _ (List.mem_of_getElem? hp))
    · have h1 := xor_mem_descentSet v ⟨q, hqn⟩ (by rw [hpv]; exact hp)
      have h2 := hXxor q hqn hp
      have h3 := hagree q le_rfl
      exact (hq1 (by simp only at h1; tauto)).elim

/-- Every set of `descentClassSets w` is the descent set of an element of `[w]`. -/
theorem exists_mem_mClass_descentSet_eq (hn : n ≠ 0) (w : Equiv.Perm (Fin n)) {X : Finset ℕ}
    (hX : X ∈ descentClassSets w) : ∃ v ∈ mClass w, descentSet ⇑v = X := by
  have hXsub' := mem_powerset.1 (mem_filter.1 hX).1
  obtain ⟨v, hv, hagree⟩ := exists_mem_mClass_descentSet_agree hn w hX (n - 1) le_rfl
  refine ⟨v, hv, ?_⟩
  ext j
  by_cases hj : j ≤ n - 1
  · exact hagree j hj
  · exact ⟨fun h => absurd (mem_Icc.1 (descentSet_subset_Icc _ h)).2 hj,
      fun h => absurd (mem_Icc.1 (hXsub' h)).2 hj⟩

/-- On subsets of `[n - 1]`, `abWordOfSet 1 (n - 1)` is injective. -/
theorem injOn_abWordOfSet :
    Set.InjOn (abWordOfSet 1 (n - 1)) ((Icc 1 (n - 1)).powerset : Set (Finset ℕ)) := by
  intro X hX Y hY h
  have hX' := mem_powerset.1 hX
  have hY' := mem_powerset.1 hY
  ext x
  by_cases hx : x ∈ Icc 1 (n - 1)
  · have hx' := mem_Icc.1 hx
    have := congrArg (·[x - 1]?) h
    simp only [abWordOfSet, List.getElem?_map, List.getElem?_range', show x - 1 < n - 1 by omega,
      Option.map_some, Option.some.injEq] at this
    by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;> simp_all
  · exact ⟨fun h => absurd (hX' h) hx, fun h => absurd (hY' h) hx⟩

/-- For `n ≠ 0`, the `ab`-words of the sets in `descentClassSets w` are those of `cdSubstSupport`
of the `cd`-word of `minMaxPatterns w`. -/
theorem image_abWordOfSet_descentClassSets (hn : n ≠ 0) (w : Equiv.Perm (Fin n)) :
    (descentClassSets w).image (abWordOfSet 1 (n - 1)) =
      cdSubstSupport (patternCDWord (minMaxPatterns w)) := by
  have hgood := isMinMaxPatterns_minMaxPatterns hn w
  have hchar := fun X => hgood.abWordOfSet_mem_cdSubstSupport_iff 1 X
  simp only [length_minMaxPatterns, add_comm 1, Nat.add_sub_cancel, ← forall_minMaxPatterns_iff]
    at hchar
  ext W
  simp only [mem_image]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (hchar X).2 (mem_filter.1 hX).2
  · intro hW
    have hlen : W.length = n - 1 := by
      rw [length_of_mem_cdSubstSupport hW]
      have := hgood.cdWeight_patternCDWord
      rw [length_minMaxPatterns] at this
      omega
    set X := (Icc 1 (n - 1)).filter fun i => W[i - 1]? = some ABLetter.b
    have hWX : abWordOfSet 1 (n - 1) X = W := by
      apply List.ext_getElem
      · simp [abWordOfSet, hlen]
      · intro k h1 h2
        simp only [abWordOfSet, List.getElem_map, List.getElem_range', X, mem_filter, mem_Icc]
        simp only [one_mul, show 1 + k - 1 = k by omega, List.getElem?_eq_getElem h2,
          show 1 ≤ 1 + k by omega, show 1 + k ≤ n - 1 by omega, true_and]
        rcases hk : W[k] with _ | _ <;> simp
    exact ⟨X, mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), (hchar X).1 (hWX ▸ hW)⟩, hWX⟩

/-- For `n ≠ 0`, `descentClassSets w` has `2 ^ k` elements, where `k` is the number of internal
vertices of `M(w)`. -/
theorem card_descentClassSets (hn : n ≠ 0) (w : Equiv.Perm (Fin n)) :
    (descentClassSets w).card = 2 ^ numInternal (minMaxTree (permWord w)) := by
  rw [numInternal_eq_length_patternCDWord hn, ← card_cdSubstSupport,
    ← image_abWordOfSet_descentClassSets hn,
    card_image_of_injOn (injOn_abWordOfSet.mono (by intro X hX; exact (mem_filter.1 hX).1))]

/-- For `n ≠ 0`, distinct elements of `[w]` have distinct descent sets. -/
theorem injOn_descentSet_mClass (hn : n ≠ 0) (w : Equiv.Perm (Fin n)) :
    Set.InjOn (fun v : Equiv.Perm (Fin n) => descentSet ⇑v) (mClass w : Set _) := by
  intro v hv v' hv' h
  exact Finset.inj_on_of_surj_on_of_card_le (s := mClass w) (t := descentClassSets w)
    (fun v _ => descentSet ⇑v) (fun v hv => descentSet_mem_descentClassSets hv)
    (fun X hX => by
      obtain ⟨u, hu, rfl⟩ := exists_mem_mClass_descentSet_eq hn w hX
      exact ⟨u, hu, rfl⟩)
    (by rw [card_mClass, card_descentClassSets hn]) hv hv' h

/-- For `n = 0`, the class of `w` is `{w}`. -/
theorem mClass_eq_singleton_of_eq_zero (hn : n = 0) (w : Equiv.Perm (Fin n)) :
    mClass w = {w} := by
  subst hn
  ext v
  simpa [Subsingleton.elim v w] using mem_mClass_self w

end CDIndex

/-- Fact 3, equation (1.62): `Φ_w(a + b, ab + ba) = ∑_{v ∈ [w]} u_{D(v)}`. -/
@[enumerative_combinatorics "lem_1_6_p59_fact3"]
theorem cdSubst_cdWord (w : Equiv.Perm (Fin n)) :
    cdSubst (cdWord w) = ∑ v ∈ mClass w, charMonomial n (descentSet ⇑v) := by
  rcases eq_or_ne n 0 with hn | hn
  · rw [mClass_eq_singleton_of_eq_zero hn, sum_singleton]
    subst hn
    simp [cdWord, charMonomial]
  rw [cdWord_eq_prod_patternCDWord, cdSubst_prod, ← image_abWordOfSet_descentClassSets hn,
    sum_image (s := descentClassSets w) (fun X hX Y hY h =>
      injOn_abWordOfSet (mem_filter.1 hX).1 (mem_filter.1 hY).1 h)]
  exact (sum_nbij (fun v : Equiv.Perm (Fin n) => descentSet ⇑v)
    (fun _ hv => descentSet_mem_descentClassSets hv) (injOn_descentSet_mClass hn w)
    (fun _ hX => exists_mem_mClass_descentSet_eq hn w hX)
    (fun _ _ => charMonomial_eq_abMonomial _)).symm

section CDIndex

/-- For `n ≠ 0`, each set of `descentClassSets w` is the descent set of exactly one element of
`[w]`. -/
theorem existsUnique_mem_mClass_descentSet_eq (hn : n ≠ 0) (w : Equiv.Perm (Fin n))
    {X : Finset ℕ} (hX : X ∈ descentClassSets w) :
    ∃! v, v ∈ mClass w ∧ descentSet ⇑v = X := by
  obtain ⟨v, hv, hD⟩ := exists_mem_mClass_descentSet_eq hn w hX
  exact ⟨v, ⟨hv, hD⟩, fun u ⟨hu, hDu⟩ => injOn_descentSet_mClass hn w hu hv (hDu.trans hD.symm)⟩

/-- The set of elements of `[n - 1]` with a property alternating between consecutive integers
(the odd or the even ones) lies in every `descentClassSets w`. -/
theorem filter_mem_descentClassSets (hn : n ≠ 0) (w : Equiv.Perm (Fin n)) (p : ℕ → Prop)
    [DecidablePred p] (hp : ∀ i, p (i + 1) ↔ ¬ p i) :
    (Icc 1 (n - 1)).filter p ∈ descentClassSets w := by
  refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), fun i _ hD => ?_⟩
  have := (isMinMaxPatterns_minMaxPatterns hn w).bounds_of_two i hD
  rw [length_minMaxPatterns] at this
  simp only [mem_filter, mem_Icc, show 1 ≤ i by omega, show i ≤ n - 1 by omega,
    show 1 ≤ i + 1 by omega, show i + 1 ≤ n - 1 by omega, true_and, hp, not_not]

/-- `M`-equivalence is symmetric. -/
theorem mem_mClass_comm {w v : Equiv.Perm (Fin n)} (h : v ∈ mClass w) : w ∈ mClass v := by
  rw [mem_mClass_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hyz ih =>
    obtain ⟨i, rfl⟩ := hyz
    exact .head ⟨i, (psi_psi _ i).symm⟩ ih

/-- `M`-equivalent permutations have the same class. -/
theorem mClass_eq_of_mem {w v : Equiv.Perm (Fin n)} (h : v ∈ mClass w) : mClass v = mClass w := by
  ext u
  simp only [mem_mClass_iff] at h ⊢
  exact ⟨h.trans, (mem_mClass_iff.1 (mem_mClass_comm (mem_mClass_iff.2 h))).trans⟩

/-- For `n = 0`, any property holding at `w` holds at exactly one element of `[w]`. -/
theorem existsUnique_mem_mClass_of_eq_zero (hn : n = 0) (w : Equiv.Perm (Fin n))
    {P : Equiv.Perm (Fin n) → Prop} (hP : P w) : ∃! v, v ∈ mClass w ∧ P v :=
  ⟨w, ⟨mem_mClass_self w, hP⟩, fun v hv => by
    rw [mClass_eq_singleton_of_eq_zero hn] at hv
    exact mem_singleton.1 hv.1⟩

end CDIndex

/-- Fact 4: each class `[w]` contains exactly one alternating permutation. -/
@[enumerative_combinatorics "lem_1_6_p60_fact4"]
theorem existsUnique_isAlternating_mem_mClass (w : Equiv.Perm (Fin n)) :
    ∃! v, v ∈ mClass w ∧ IsAlternating ⇑v := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact existsUnique_mem_mClass_of_eq_zero rfl w fun i => i.elim0
  simp only [isAlternating_iff_descentSet]
  exact existsUnique_mem_mClass_descentSet_eq hn w
    (filter_mem_descentClassSets hn w Odd fun i => Nat.odd_add_one)

/-- Each class `[w]` contains exactly one reverse alternating permutation. -/
@[enumerative_combinatorics "lem_1_6_p60_fact4_reverse"]
theorem existsUnique_isReverseAlternating_mem_mClass (w : Equiv.Perm (Fin n)) :
    ∃! v, v ∈ mClass w ∧ IsReverseAlternating ⇑v := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact existsUnique_mem_mClass_of_eq_zero rfl w fun i => i.elim0
  simp only [isReverseAlternating_iff_descentSet]
  exact existsUnique_mem_mClass_descentSet_eq hn w
    (filter_mem_descentClassSets hn w Even fun i => Nat.even_add_one)

/-- There are `E_n` classes of `M`-equivalence in `S_n`. -/
@[enumerative_combinatorics "lem_1_6_p60_num_classes"]
theorem card_image_mClass (n : ℕ) :
    ((univ : Finset (Equiv.Perm (Fin n))).image mClass).card = eulerNumber n := by
  have himg : (univ : Finset (Equiv.Perm (Fin n))).image mClass =
      (univ.filter fun w : Equiv.Perm (Fin n) => IsAlternating ⇑w).image mClass := by
    ext C
    simp only [mem_image, mem_univ, true_and, mem_filter]
    refine ⟨?_, fun ⟨w, _, hw⟩ => ⟨w, hw⟩⟩
    rintro ⟨v, rfl⟩
    obtain ⟨w, ⟨hw, halt⟩, -⟩ := existsUnique_isAlternating_mem_mClass v
    exact ⟨w, halt, mClass_eq_of_mem hw⟩
  rw [himg, card_image_of_injOn, eulerNumber]
  intro w hw w' hw' h
  obtain ⟨u, -, hu⟩ := existsUnique_isAlternating_mem_mClass w
  exact (hu w ⟨mem_mClass_self w, (mem_filter.1 hw).2⟩).trans
    (hu w' ⟨h ▸ mem_mClass_self w', (mem_filter.1 hw').2⟩).symm

/-- Equation (1.63): `Ψ_n = ∑_{S ⊆ [n-1]} β_n(S) u_S`. -/
@[enumerative_combinatorics "lem_1_6_p60_ab_index_beta"]
theorem abIndex_eq_sum_betaDes (n : ℕ) :
    abIndex n = ∑ S ∈ (Icc 1 (n - 1)).powerset, (betaDes n S : ℤ) • charMonomial n S := by
  rw [abIndex, ← Finset.sum_fiberwise_of_maps_to (t := (Icc 1 (n - 1)).powerset)
    (g := fun w : Equiv.Perm (Fin n) => descentSet ⇑w)
    (fun w _ => mem_powerset.2 (descentSet_subset_Icc _))]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_congr rfl (fun w hw => by rw [(mem_filter.1 hw).2]), sum_const, betaDes, natCast_zsmul]

end EnumerativeCombinatorics
