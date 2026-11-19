/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PlanePartition.HookContent

/-!
# Plane partitions in a box (Section 7.21)

Section 7.21 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 372-378:

* a plane partition lies in the box `B(r, c, t)` iff it has at most `r` rows, at most `c` columns
  and largest part at most `t` (p. 372);
* `b(⟨c^r⟩)`, the hook lengths and the contents of the rectangle `⟨c^r⟩` (p. 378);
* Theorem 7.21.7 (MacMahon's box formula, (7.107)).

## Implementation notes

The proof of Theorem 7.21.7 follows the book. Adding `r - 1 - i` to row `i` (`0`-based) of a
plane partition in the box `B(r, c, t)` gives a reverse SSYT of shape `⟨c^r⟩` with entries
`< t + r`, and this is a bijection that raises the size by `b(⟨c^r⟩)`. Hence
`q^{b(⟨c^r⟩)} ∑_{π ⊆ B(r,c,t)} q^{|π|}` is `s_{⟨c^r⟩}(1, q, …, q^{t+r-1})`, which the
hook-content formula evaluates; the contents of `⟨c^r⟩` are its hook lengths minus `r`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

noncomputable section

/-- A plane partition lies in the box (p. 372): `π ⊆ B(r, c, t)`, that is `D(π) ⊆ B(r, c, t)`,
if and only if `ℓ₁(π) ≤ r`, `ℓ₂(π) ≤ c` and `max(π) ≤ t`. The book takes `r, c, t ∈ ℙ`; the
statement holds for all `r, c, t ∈ ℕ`. Coordinates are `0`-based (see `box` and
`PlanePartition.diagram`). -/
@[enumerative_combinatorics "lem_7_21_p372_subset_box_iff"]
theorem PlanePartition.diagram_subset_box_iff (π : PlanePartition) (r c t : ℕ) :
    π.diagram ⊆ box r c t ↔ π.numRows ≤ r ∧ π.numCols ≤ c ∧ π.maxPart ≤ t := by
  have hmem : ∀ i j, (i, j) ∈ π.shape ↔ π.toFinsupp (i, j) ≠ 0 := fun i j => by
    rw [← YoungDiagram.mem_cells]
    simp [PlanePartition.shape]
  unfold PlanePartition.numRows PlanePartition.numCols PlanePartition.maxPart
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, ?_⟩
  · by_contra hlt
    have := (hmem r 0).1 (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
    exact lt_irrefl _ (@h (r, 0, 0) (show 0 < π.toFinsupp (r, 0) by omega)).1
  · by_contra hlt
    have := (hmem 0 c).1 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
    exact lt_irrefl _ (@h (0, c, 0) (show 0 < π.toFinsupp (0, c) by omega)).2.1
  · by_contra hlt
    exact lt_irrefl _ (@h (0, 0, t) (show t < π.toFinsupp (0, 0) by omega)).2.2
  rintro ⟨hr, hc, ht⟩ ⟨i, j, k⟩ (hk : k < π.toFinsupp (i, j))
  have hij : (i, j) ∈ π.shape := (hmem i j).2 (by omega)
  have h₁ := YoungDiagram.mem_iff_lt_colLen.1 hij
  have h₂ := YoungDiagram.mem_iff_lt_rowLen.1 hij
  have h₃ := π.shape.colLen_anti 0 j (Nat.zero_le _)
  have h₄ := π.shape.rowLen_anti 0 i (Nat.zero_le _)
  have h₅ : π.toFinsupp (i, j) ≤ π.toFinsupp (0, 0) := π.antitone' (by simp)
  change i < r ∧ j < c ∧ k < t
  omega

/-- `b(⟨c^r⟩) = C(r, 2) c` (p. 378, in the proof of Theorem 7.21.7): the rectangle with `r` rows
of length `c` has `b = ∑ (i - 1) λ_i = (0 + 1 + ⋯ + (r - 1)) c`. -/
@[enumerative_combinatorics "lem_7_21_p378_rect_b"]
theorem rowIndexSum_rectangle (r c : ℕ) : rowIndexSum (rectangle r c) = r.choose 2 * c := by
  simp only [rowIndexSum, rectangle, sum_product, sum_const, card_range, smul_eq_mul]
  rw [← mul_sum, sum_range_id, Nat.choose_two_right, mul_comm]

/-- Each of the first `r` rows of `⟨c^r⟩` has length `c`. -/
theorem rowLen_rectangle_of_lt (r c i : ℕ) (hi : i < r) : (rectangle r c).rowLen i = c :=
  eq_of_forall_lt_iff fun j => by
    rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
    simp [rectangle, hi]

/-- Each of the first `c` columns of `⟨c^r⟩` has length `r`. -/
theorem colLen_rectangle_of_lt (r c j : ℕ) (hj : j < c) : (rectangle r c).colLen j = r :=
  eq_of_forall_lt_iff fun i => by
    rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_cells]
    simp [rectangle, hj]

/-- The hook length of the cell `(i, j)` of `⟨c^r⟩` is `(c - j) + (r - i) - 1`. -/
theorem hookLength_rectangle (r c : ℕ) {u : ℕ × ℕ} (hu : u ∈ (rectangle r c).cells) :
    hookLength (rectangle r c) u = c - u.2 + (r - u.1) - 1 := by
  simp only [rectangle, mem_product, mem_range] at hu
  simp [hookLength, rowLen_rectangle_of_lt r c u.1 hu.1, colLen_rectangle_of_lt r c u.2 hu.2]

/-- The multiset of hook lengths of `⟨c^r⟩` (p. 378, in the proof of Theorem 7.21.7): for
`r ≤ c` it is `{1, 2², 3³, …, r^r, (r+1)^r, …, c^r, (c+1)^{r-1}, (c+2)^{r-2}, …, c+r-1}`, that is,
the hook length `m` occurs `min(m, r, c + r - m)` times for `1 ≤ m ≤ c + r - 1`, and no other
value occurs. -/
@[enumerative_combinatorics "lem_7_21_p378_rect_hooks"]
theorem card_filter_hookLength_rectangle (r c : ℕ) (hrc : r ≤ c) (m : ℕ) :
    #{u ∈ (rectangle r c).cells | hookLength (rectangle r c) u = m} =
      if 1 ≤ m ∧ m ≤ c + r - 1 then min m (min r (c + r - m)) else 0 := by
  have himage : ({u ∈ (rectangle r c).cells | hookLength (rectangle r c) u = m}).image Prod.fst =
      Ico (r - m) (min r (c + r - m)) := by
    ext i
    simp only [mem_image, mem_filter, mem_Ico, lt_min_iff]
    constructor
    · rintro ⟨u, ⟨hu, hm⟩, rfl⟩
      rw [hookLength_rectangle r c hu] at hm
      simp only [rectangle, mem_product, mem_range] at hu
      omega
    · intro hi
      have hu : (i, c + r - 1 - m - i) ∈ (rectangle r c).cells := by
        simp only [rectangle, mem_product, mem_range]
        omega
      refine ⟨_, ⟨hu, ?_⟩, rfl⟩
      rw [hookLength_rectangle r c hu]
      omega
  rw [← card_image_of_injOn (f := Prod.fst), himage, Nat.card_Ico]
  · split_ifs <;> omega
  · rintro ⟨i, j⟩ hu ⟨i', j'⟩ hu' (h : i = i')
    simp only [coe_filter, Set.mem_ofPred_eq] at hu hu'
    rw [hookLength_rectangle r c hu.1] at hu
    rw [hookLength_rectangle r c hu'.1] at hu'
    simp only [rectangle, mem_product, mem_range] at hu hu'
    simp only [Prod.mk.injEq]
    omega

/-- The multiset of contents of `⟨c^r⟩` is obtained by subtracting `r` from the hook lengths
(p. 378, in the proof of Theorem 7.21.7): `{c(u) : u ∈ ⟨c^r⟩} = {h(u) - r : u ∈ ⟨c^r⟩}` as
multisets of integers. The book states it for `r ≤ c`; it holds for all `r, c`. -/
@[enumerative_combinatorics "lem_7_21_p378_rect_contents"]
theorem map_cellContent_rectangle (r c : ℕ) :
    (rectangle r c).cells.val.map cellContent =
      (rectangle r c).cells.val.map (fun u => (hookLength (rectangle r c) u : ℤ) - r) := by
  set σ : ℕ × ℕ → ℕ × ℕ := fun u => (u.1, c - 1 - u.2)
  have hinj : Set.InjOn σ (rectangle r c).cells := by
    rintro ⟨i, j⟩ hu ⟨i', j'⟩ hu' h
    simp only [σ, coe_product, rectangle, coe_range, Set.mem_prod, Set.mem_Iio, Prod.mk.injEq]
      at hu hu' h ⊢
    omega
  have himage : (rectangle r c).cells.image σ = (rectangle r c).cells := by
    ext ⟨i, j⟩
    simp only [σ, mem_image, rectangle, mem_product, mem_range, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
      omega
    · rintro ⟨hi, hj⟩
      exact ⟨i, c - 1 - j, ⟨hi, by omega⟩, rfl, by omega⟩
  conv_lhs => rw [← himage, image_val_of_injOn hinj, Multiset.map_map]
  refine Multiset.map_congr rfl fun u hu => ?_
  rw [Finset.mem_val] at hu
  simp only [Function.comp, cellContent, σ, hookLength_rectangle r c hu]
  simp only [rectangle, mem_product, mem_range] at hu
  omega

/-- The cells of `⟨c^r⟩` are the pairs `(i, j)` with `i < r` and `j < c`. -/
theorem mem_rectangle {r c : ℕ} {u : ℕ × ℕ} : u ∈ rectangle r c ↔ u.1 < r ∧ u.2 < c := by
  change u ∈ range r ×ˢ range c ↔ _
  simp [mem_product]

/-- A plane partition lies in `B(r, c, t)` iff its nonzero entries lie in the first `r` rows and
`c` columns and are at most `t`. -/
theorem PlanePartition.diagram_subset_box_iff_forall_pos (π : PlanePartition) (r c t : ℕ) :
    π.diagram ⊆ box r c t ↔
      ∀ i j, 0 < π.toFinsupp (i, j) → i < r ∧ j < c ∧ π.toFinsupp (i, j) ≤ t := by
  constructor
  · intro h i j hp
    have := h (show (i, j, π.toFinsupp (i, j) - 1) ∈ π.diagram by
      simp only [PlanePartition.diagram, Set.mem_ofPred_eq]; omega)
    simp only [box, Set.mem_ofPred_eq] at this
    omega
  · rintro h ⟨i, j, k⟩ hk
    simp only [PlanePartition.diagram, Set.mem_ofPred_eq] at hk
    have := h i j (by omega)
    simp only [box, Set.mem_ofPred_eq]
    omega

/-- Entries of a reverse SSYT of shape `⟨c^r⟩` decrease by at least `i' - i` from row `i` to row
`i'` (and weakly along rows). -/
private lemma entry_add_le {r c : ℕ} (T : SkewReverseTableau (rectangle r c) ⊥) {i i' j j' : ℕ}
    (hi : i ≤ i') (hj : j ≤ j') (hi' : i' < r) (hj' : j' < c) :
    T.entry i' j' + (i' - i) ≤ T.entry i j := by
  have hrow : T.entry i' j' ≤ T.entry i' j := by
    rcases hj.lt_or_eq with hj | rfl
    · exact T.row_weak' hj (mem_rectangle.2 ⟨hi', hj'⟩) (YoungDiagram.notMem_bot _)
    · exact le_rfl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  suffices ∀ d, i + d < r → T.entry (i + d) j + d ≤ T.entry i j by
    have := this d hi'
    omega
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := T.col_strict' (i₁ := i + d) (i₂ := i + (d + 1)) (j := j) (by omega)
      (mem_rectangle.2 ⟨hd, by omega⟩) (YoungDiagram.notMem_bot _)
    omega

/-- Add `r - 1 - i` to row `i` of a plane partition, restricted to `⟨c^r⟩`. -/
private def toTab (r c : ℕ) (π : PlanePartition) : SkewReverseTableau (rectangle r c) ⊥ where
  inner_le := bot_le
  entry i j := if i < r ∧ j < c then π.toFinsupp (i, j) + (r - 1 - i) else 0
  row_weak' := by
    intro i j₁ j₂ hj h₂ _
    rw [mem_rectangle] at h₂
    have := π.antitone' (Prod.mk_le_mk.2 ⟨le_rfl, hj.le⟩ : (i, j₁) ≤ (i, j₂))
    rw [if_pos (show i < r ∧ j₁ < c from ⟨h₂.1, by omega⟩),
      if_pos (show i < r ∧ j₂ < c from h₂)]
    omega
  col_strict' := by
    intro i₁ i₂ j hi h₂ _
    rw [mem_rectangle] at h₂
    have := π.antitone' (Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩ : (i₁, j) ≤ (i₂, j))
    rw [if_pos (show i₁ < r ∧ j < c from ⟨by omega, h₂.2⟩),
      if_pos (show i₂ < r ∧ j < c from h₂)]
    omega
  zeros' := by
    rintro i j (h | h)
    · rw [mem_rectangle] at h
      exact if_neg h
    · exact absurd h (YoungDiagram.notMem_bot _)

/-- Subtract `r - 1 - i` from row `i` of a reverse SSYT of shape `⟨c^r⟩`. -/
private def ofTab (r c : ℕ) (T : SkewReverseTableau (rectangle r c) ⊥) : PlanePartition where
  toFinsupp := Finsupp.onFinset (range r ×ˢ range c)
    (fun u => if u.1 < r ∧ u.2 < c then T.entry u.1 u.2 - (r - 1 - u.1) else 0)
    (by
      intro u hu
      rw [mem_product, mem_range, mem_range]
      by_contra h
      exact hu (if_neg h))
  antitone' := by
    intro a b hab
    simp only [Finsupp.onFinset_apply]
    by_cases hb : b.1 < r ∧ b.2 < c
    · rw [if_pos hb, if_pos ⟨lt_of_le_of_lt hab.1 hb.1, lt_of_le_of_lt hab.2 hb.2⟩]
      have h1 := entry_add_le T hab.1 hab.2 hb.1 hb.2
      have h2 := entry_add_le T (show b.1 ≤ r - 1 by omega) le_rfl (by omega) hb.2
      omega
    · rw [if_neg hb]
      exact Nat.zero_le _

/-- The entries of `ofTab r c T`. -/
private lemma ofTab_apply {r c : ℕ} (T : SkewReverseTableau (rectangle r c) ⊥) (i j : ℕ) :
    (ofTab r c T).toFinsupp (i, j) = if i < r ∧ j < c then T.entry i j - (r - 1 - i) else 0 :=
  rfl

/-- Plane partitions in `B(r, c, t)` correspond to reverse SSYT of shape `⟨c^r⟩` with entries
`< t + r`. -/
private def boxEquiv (r c t : ℕ) :
    {T : SkewReverseTableau (rectangle r c) ⊥ //
        ∀ u ∈ (rectangle r c).cells, T.entry u.1 u.2 < t + r} ≃
      {π : PlanePartition // π.diagram ⊆ box r c t} where
  toFun T := ⟨ofTab r c T.1, by
    rw [PlanePartition.diagram_subset_box_iff_forall_pos]
    intro i j hp
    rw [ofTab_apply] at hp ⊢
    split_ifs at hp ⊢ with h
    · have h1 := T.2 (0, j) (mem_rectangle.2 ⟨by omega, h.2⟩)
      have h2 := entry_add_le T.1 (Nat.zero_le i) le_rfl h.1 h.2
      exact ⟨h.1, h.2, by simp only at h1; omega⟩
    · exact absurd hp (lt_irrefl 0)⟩
  invFun π := ⟨toTab r c π.1, by
    intro u hu
    have hπ := (PlanePartition.diagram_subset_box_iff_forall_pos π.1 r c t).1 π.2 u.1 u.2
    change (if u.1 < r ∧ u.2 < c then _ else 0) < t + r
    have hu' := mem_rectangle.1 hu
    rw [if_pos hu']
    rcases Nat.eq_zero_or_pos (π.1.toFinsupp (u.1, u.2)) with h | h
    · omega
    · have := hπ h
      omega⟩
  left_inv T := by
    refine Subtype.ext (SkewReverseTableau.ext (funext fun i => funext fun j => ?_))
    change (if i < r ∧ j < c then (ofTab r c T.1).toFinsupp (i, j) + (r - 1 - i) else 0) =
      T.1.entry i j
    rw [ofTab_apply]
    split_ifs with h
    · have := entry_add_le T.1 (show i ≤ r - 1 by omega) le_rfl (by omega) h.2
      omega
    · exact (T.1.zeros' (Or.inl (by rw [mem_rectangle]; exact h))).symm
  right_inv π := by
    -- a plane partition is determined by its entries
    have hext {π₁ π₂ : PlanePartition} (h : π₁.toFinsupp = π₂.toFinsupp) : π₁ = π₂ := by
      cases π₁
      cases π₂
      cases h
      rfl
    have hbox := (PlanePartition.diagram_subset_box_iff_forall_pos _ r c t).1 π.2
    refine Subtype.ext (hext (Finsupp.ext fun x => ?_))
    obtain ⟨i, j⟩ := x
    change (ofTab r c (toTab r c π.1)).toFinsupp (i, j) = π.1.toFinsupp (i, j)
    rw [ofTab_apply]
    change (if i < r ∧ j < c then
      (if i < r ∧ j < c then π.1.toFinsupp (i, j) + (r - 1 - i) else 0) - (r - 1 - i) else 0) =
        π.1.toFinsupp (i, j)
    split_ifs with h
    · omega
    · rcases Nat.eq_zero_or_pos (π.1.toFinsupp (i, j)) with h' | h'
      · exact h'.symm
      · exact absurd (hbox i j h') (fun h'' => h ⟨h''.1, h''.2.1⟩)

/-- The bijection raises the size by `b(⟨c^r⟩)`. -/
private lemma sum_entry_toTab {r c t : ℕ} (π : PlanePartition) (hπ : π.diagram ⊆ box r c t) :
    ∑ u ∈ (rectangle r c).cells, (toTab r c π).entry u.1 u.2 =
      π.size + rowIndexSum (rectangle r c) := by
  have hbox := (PlanePartition.diagram_subset_box_iff_forall_pos π r c t).1 hπ
  have hsupp : π.toFinsupp.support ⊆ (rectangle r c).cells := by
    intro u hu
    rw [Finsupp.mem_support_iff] at hu
    have := hbox u.1 u.2 (Nat.pos_of_ne_zero hu)
    exact mem_rectangle.2 ⟨this.1, this.2.1⟩
  rw [PlanePartition.size, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl),
    rowIndexSum]
  rw [← sum_add_distrib]
  have hcells : (rectangle r c).cells = range r ×ˢ range c := rfl
  rw [sum_congr rfl (g := fun u => π.toFinsupp u + (r - 1 - u.1)) (fun u hu => by
    change (if u.1 < r ∧ u.2 < c then _ else 0) = _
    rw [if_pos (mem_rectangle.1 hu)]), sum_add_distrib, sum_add_distrib]
  congr 1
  rw [hcells, sum_product, sum_product]
  simp only [sum_const, card_range, smul_eq_mul]
  exact sum_range_reflect (fun i => c * i) r

/-- Counting by entry sum: reverse SSYT of shape `⟨c^r⟩` with entries `< t + r` and entry sum `k`
against plane partitions in `B(r, c, t)` of size `k - b(⟨c^r⟩)`. -/
private lemma card_reverseTableau_rectangle (r c t k : ℕ) :
    Nat.card {T : SkewReverseTableau (rectangle r c) ⊥ //
        (∀ u ∈ (rectangle r c).cells, T.entry u.1 u.2 < t + r) ∧
          ∑ u ∈ (rectangle r c).cells, T.entry u.1 u.2 = k} =
      if rowIndexSum (rectangle r c) ≤ k then
        Nat.card {π : PlanePartition //
          π.diagram ⊆ box r c t ∧ π.size = k - rowIndexSum (rectangle r c)}
      else 0 := by
  set b := rowIndexSum (rectangle r c)
  have e : {T : SkewReverseTableau (rectangle r c) ⊥ //
        (∀ u ∈ (rectangle r c).cells, T.entry u.1 u.2 < t + r) ∧
          ∑ u ∈ (rectangle r c).cells, T.entry u.1 u.2 = k} ≃
      {π : PlanePartition // π.diagram ⊆ box r c t ∧ π.size + b = k} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
      ((Equiv.subtypeEquiv
        (p := fun T => ∑ u ∈ (rectangle r c).cells, T.1.entry u.1 u.2 = k)
        (q := fun π => π.1.size + b = k) (boxEquiv r c t) (fun T => by
          rw [← sum_entry_toTab _ ((boxEquiv r c t) T).2,
            show toTab r c ((boxEquiv r c t) T).1 = T.1 from
              congrArg Subtype.val ((boxEquiv r c t).symm_apply_apply T)])).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun π : PlanePartition => π.size + b = k)))
  rw [Nat.card_congr e]
  split_ifs with h
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun π => and_congr_right fun _ => by omega)
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun π => by have := π.2.2; omega⟩)

/-- A product over the cells of `⟨c^r⟩` of a function of the hook length, grouped by the value
of the hook length. -/
private lemma prod_hookLength_rectangle {M : Type*} [CommMonoid M] {r c : ℕ} (hrc : r ≤ c)
    (f : ℕ → M) :
    ∏ u ∈ (rectangle r c).cells, f (hookLength (rectangle r c) u) =
      ∏ k ∈ range (c + r - 1), f (k + 1) ^ min (k + 1) (min r (c + r - (k + 1))) := by
  have hbd : ∀ u ∈ (rectangle r c).cells, 1 ≤ hookLength (rectangle r c) u ∧
      hookLength (rectangle r c) u ≤ c + r - 1 := by
    intro u hu
    have hpos : 0 < #{v ∈ (rectangle r c).cells |
        hookLength (rectangle r c) v = hookLength (rectangle r c) u} :=
      card_pos.2 ⟨u, mem_filter.2 ⟨hu, rfl⟩⟩
    rw [card_filter_hookLength_rectangle r c hrc] at hpos
    split_ifs at hpos with hh
    · exact hh
    · exact absurd hpos (lt_irrefl 0)
  rw [← prod_fiberwise_of_maps_to (g := fun u => hookLength (rectangle r c) u - 1)
    (t := range (c + r - 1)) (fun u hu => by have := hbd u hu; rw [mem_range]; omega)]
  refine prod_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [prod_congr rfl (g := fun _ => f (k + 1)) (fun u hu => by
      rw [mem_filter] at hu
      have := hbd u hu.1
      congr 1
      omega), prod_const]
  congr 1
  rw [filter_congr (q := fun u => hookLength (rectangle r c) u = k + 1) (fun u hu => by
    have := hbd u hu
    omega), card_filter_hookLength_rectangle r c hrc, if_pos ⟨by omega, by omega⟩]

/-- **MacMahon's box formula** (Theorem 7.21.7, (7.107), p. 377). For `r, c, t ∈ ℙ` with
`r ≤ c`, writing `[i] = 1 - q^i`,
`∑_{π ⊆ B(r,c,t)} q^{|π|} = [t+1][t+2]²⋯[t+r]^r[t+r+1]^r⋯[t+c]^r[t+c+1]^{r-1}⋯[t+c+r-1]`
`/ ([1][2]²⋯[r]^r[r+1]^r⋯[c]^r[c+1]^{r-1}⋯[c+r-1])`.

The book prints the sum over `π ∈ B(r,c,t)`; the notation defined on p. 372 is `π ⊆ B(r,c,t)`,
i.e. `π.diagram ⊆ box r c t`. The left side is the generating function of the finitely many
plane partitions in the box, by size. The dotted products are read with exponent
`min(k, r, c + r - k)` on `[t + k]` and on `[k]`, `1 ≤ k ≤ c + r - 1`; in the Lean statement
the index `k ∈ range (c + r - 1)` is the book's `k + 1`. -/
@[enumerative_combinatorics "thm_7_21_7"]
theorem sum_size_subset_box (r c t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) (hrc : r ≤ c) :
    PowerSeries.mk (fun k =>
        (Nat.card {π : PlanePartition // π.diagram ⊆ box r c t ∧ π.size = k} : ℚ)) =
      (∏ k ∈ range (c + r - 1),
          (1 - PowerSeries.X ^ (t + k + 1)) ^ min (k + 1) (min r (c + r - (k + 1)))) *
        (∏ k ∈ range (c + r - 1),
          (1 - PowerSeries.X ^ (k + 1)) ^ min (k + 1) (min r (c + r - (k + 1))))⁻¹ := by
  set F := PowerSeries.mk (fun k =>
    (Nat.card {π : PlanePartition // π.diagram ⊆ box r c t ∧ π.size = k} : ℚ))
  set b := rowIndexSum (rectangle r c)
  set L := HahnSeries.ofPowerSeries ℤ ℚ
  -- `s_{⟨c^r⟩}(1, q, …, q^{t+r-1}) = q^b F`.
  have hps : ((principalSpecializationFin ℚ (t + r) (schurFun ℚ (rectangle r c)) :
      Polynomial ℚ) : PowerSeries ℚ) = PowerSeries.X ^ b * F := by
    ext k
    rw [Polynomial.coeff_coe, coeff_principalSpecializationFin_schurFun,
      PowerSeries.coeff_X_pow_mul', card_reverseTableau_rectangle]
    split_ifs <;> simp [F, b]
  -- The hook-content formula, with `q^b` cancelled.
  have hF : L F = ∏ u ∈ (rectangle r c).cells,
      (1 - HahnSeries.single (((t + r : ℕ) : ℤ) + cellContent u) (1 : ℚ)) /
        (1 - HahnSeries.single (hookLength (rectangle r c) u : ℤ) (1 : ℚ)) := by
    have h := principalSpecializationFin_schurFun_eq_prod_hook_content (rectangle r c) (t + r)
      (by omega)
    rw [hps, map_mul, HahnSeries.ofPowerSeries_X_pow] at h
    exact mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) h
  -- The numerator: `t + r + c(u)` runs over `t + h(u)`.
  have hnum : ∏ u ∈ (rectangle r c).cells,
      (1 - HahnSeries.single (((t + r : ℕ) : ℤ) + cellContent u) (1 : ℚ)) =
        L (∏ k ∈ range (c + r - 1),
          (1 - PowerSeries.X ^ (t + k + 1)) ^ min (k + 1) (min r (c + r - (k + 1)))) := by
    set φ : ℤ → LaurentSeries ℚ := fun z => 1 - HahnSeries.single (((t + r : ℕ) : ℤ) + z) 1
    have h1 : ∏ u ∈ (rectangle r c).cells, φ (cellContent u) =
        (((rectangle r c).cells.val.map cellContent).map φ).prod := by
      rw [Multiset.map_map]; rfl
    have h2 : (((rectangle r c).cells.val.map
        (fun u => (hookLength (rectangle r c) u : ℤ) - r)).map φ).prod =
        ∏ u ∈ (rectangle r c).cells,
          (fun m : ℕ => 1 - HahnSeries.single ((t + m : ℕ) : ℤ) (1 : ℚ))
            (hookLength (rectangle r c) u) := by
      rw [Multiset.map_map, prod_eq_multiset_prod]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun u _ => ?_)
      simp only [Function.comp_apply, φ]
      rw [show ((t + r : ℕ) : ℤ) + ((hookLength (rectangle r c) u : ℤ) - r) =
        ((t + hookLength (rectangle r c) u : ℕ) : ℤ) by push_cast; ring]
    change ∏ u ∈ (rectangle r c).cells, φ (cellContent u) = _
    rw [h1, map_cellContent_rectangle, h2, prod_hookLength_rectangle hrc
      (fun m : ℕ => 1 - HahnSeries.single ((t + m : ℕ) : ℤ) (1 : ℚ)), map_prod]
    refine prod_congr rfl fun k _ => ?_
    rw [map_pow, map_sub, L.map_one, HahnSeries.ofPowerSeries_X_pow]
    rfl
  have hden : ∏ u ∈ (rectangle r c).cells,
      (1 - HahnSeries.single (hookLength (rectangle r c) u : ℤ) (1 : ℚ)) =
        L (∏ k ∈ range (c + r - 1),
          (1 - PowerSeries.X ^ (k + 1)) ^ min (k + 1) (min r (c + r - (k + 1)))) := by
    rw [prod_hookLength_rectangle hrc (fun m => 1 - HahnSeries.single (m : ℤ) (1 : ℚ)),
      map_prod]
    refine prod_congr rfl fun k _ => ?_
    rw [map_pow, map_sub, L.map_one, HahnSeries.ofPowerSeries_X_pow]
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  set D := ∏ k ∈ range (c + r - 1),
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1)) ^ min (k + 1) (min r (c + r - (k + 1)))
  have hD : PowerSeries.constantCoeff D ≠ 0 := by
    simp [D, map_prod]
  have hinv : L D⁻¹ = (L D)⁻¹ := ofPowerSeries_inv_of_constantCoeff_ne_zero hD
  change L F = _
  rw [map_mul, hinv, hF, prod_div_distrib, hnum, hden, div_eq_mul_inv]

end

end EnumerativeCombinatorics
