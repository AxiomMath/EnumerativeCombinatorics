/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.IncreasingTree

/-!
# Min-max trees and cyclic shifts of blocks

Section 1.6.3 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 57-58): the min-max tree
`M(w)` of a sequence of distinct integers, the number `ι(w)` of its internal vertices, the
operator `ψ_i` on `S_n`, and the structure of `M(w)` used to study `ψ_i`: subtrees, relabelling
a word by a monotone map, the action of permutations of `[n]` on the letters `1, …, n`, and the
cyclic shifts of a set of letters by which `ψ_i` acts.

The book's vertex `a_i` of `M(w)` is the vertex labelled `w i + 1` (labels are the `1`-based
values), and the book's `1`-based position `i` is `i.val + 1` for `i : Fin n`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}


/-- `M(w)` built with a recursion budget of `fuel` steps; `fuel = w.length` always suffices. -/
def minMaxTreeAux : ℕ → List ℕ → BinaryTree ℕ
  | 0, _ => .nil
  | fuel + 1, l =>
    match l.min?, l.max? with
    | some mn, some mx =>
      let j := min (l.idxOf mn) (l.idxOf mx)
      .node (l.getD j 0) (minMaxTreeAux fuel (l.take j)) (minMaxTreeAux fuel (l.drop (j + 1)))
    | _, _ => .nil

/-- The min-max tree `M(w)` of a sequence `a₁ ⋯ aₙ` of distinct integers: its root is `a_j` for
the least `j` with `a_j` the minimum or the maximum of the sequence, its left subtree is
`M(a₁ ⋯ a_{j-1})` and its right subtree `M(a_{j+1} ⋯ aₙ)`. -/
@[enumerative_combinatorics "def_1_6_p57_minmax_tree"]
def minMaxTree (l : List ℕ) : BinaryTree ℕ := minMaxTreeAux l.length l

/-- The number `ι(w)` of internal vertices (vertices with a successor) of a binary tree. -/
@[enumerative_combinatorics "def_1_6_p58_num_internal"]
def numInternal {β : Type*} : BinaryTree β → ℕ
  | .nil => 0
  | .node _ l r =>
    (match l, r with | .nil, .nil => 0 | _, _ => 1) + numInternal l + numInternal r

/-- The subtree rooted at the vertex labelled `a` (empty if no vertex is labelled `a`). -/
def subtreeAt (a : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node b l r =>
    if b = a then .node b l r
    else match subtreeAt a l with
      | .nil => subtreeAt a r
      | .node c l' r' => .node c l' r'

/-- The operator `ψ_i` on `w ∈ S_n`: let `M_{a_i}` be the vertex `a_i` of `M(w)` with its right
subtree and `V` its set of labels. If `a_i = min V`, then `a_i` becomes `max V` and the other
labels of `M_{a_i}` are replaced by the rest of `V` in the same relative order; if `a_i = max V`,
symmetrically with `min V`. As a permutation of values this is a cyclic shift of the sorted `V`. -/
@[enumerative_combinatorics "def_1_6_p58_psi"]
def psi (w : Equiv.Perm (Fin n)) (i : Fin n) : Equiv.Perm (Fin n) :=
  match subtreeAt ((w i).val + 1) (minMaxTree (permWord w)) with
  | .nil => w
  | .node a _ r =>
    let V : Finset (Fin n) := univ.filter fun v => v.val + 1 ∈ a :: symmOrder r
    let c := (V.sort (· ≤ ·)).formPerm
    if ∀ v ∈ V, w i ≤ v then c⁻¹ * w else c * w

/-! ### The structure of min-max trees -/

/-- `u` is the least or the greatest of the letters of `l`. -/
def IsExtremeIn (l : List ℕ) (u : ℕ) : Prop := (∀ v ∈ l, u ≤ v) ∨ (∀ v ∈ l, v ≤ u)

/-- Being extreme in a list depends only on the set of its letters. -/
theorem isExtremeIn_congr {l l' : List ℕ} (h : ∀ v, v ∈ l ↔ v ∈ l') (u : ℕ) :
    IsExtremeIn l u ↔ IsExtremeIn l' u := by
  simp only [IsExtremeIn, h]

/-- A nonempty list of naturals has a least letter. -/
theorem exists_min_mem {l : List ℕ} (hl : l ≠ []) : ∃ m ∈ l, ∀ b ∈ l, m ≤ b := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (mt List.min?_eq_none_iff.1 hl)
  exact ⟨m, (List.min?_eq_some_iff.1 hm).1, (List.min?_eq_some_iff.1 hm).2⟩

/-- A nonempty list of naturals has a greatest letter. -/
theorem exists_max_mem {l : List ℕ} (hl : l ≠ []) : ∃ m ∈ l, ∀ b ∈ l, b ≤ m := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (mt List.max?_eq_none_iff.1 hl)
  exact ⟨m, (List.max?_eq_some_iff.1 hm).1, (List.max?_eq_some_iff.1 hm).2⟩

/-- If no letter of `L₁` is extreme in `L₁ ++ L`, the extremes of `L` are extremes of
`L₁ ++ L`. -/
theorem isExtremeIn_append_of_isExtremeIn {L₁ L : List ℕ}
    (h₁ : ∀ u ∈ L₁, ¬ IsExtremeIn (L₁ ++ L) u) {z : ℕ} (hz : IsExtremeIn L z) :
    IsExtremeIn (L₁ ++ L) z := by
  by_cases hne : L₁ ++ L = []
  · simp [IsExtremeIn, hne]
  obtain ⟨m, hm, hmin⟩ := exists_min_mem hne
  obtain ⟨M, hM, hmax⟩ := exists_max_mem hne
  have hmL : m ∈ L := by
    rcases List.mem_append.1 hm with h | h
    · exact absurd (Or.inl hmin) (h₁ m h)
    · exact h
  have hML : M ∈ L := by
    rcases List.mem_append.1 hM with h | h
    · exact absurd (Or.inr hmax) (h₁ M h)
    · exact h
  rcases hz with hz | hz
  · exact Or.inl fun v hv => (hz m hmL).trans (hmin v hv)
  · exact Or.inr fun v hv => (hmax v hv).trans (hz M hML)

/-- The min-max tree of the empty word is empty, for every budget. -/
theorem minMaxTreeAux_nil (f : ℕ) : minMaxTreeAux f [] = .nil := by
  cases f <;> simp [minMaxTreeAux]

/-- `minMaxTreeAux f l` does not depend on the budget `f` once `f` is at least the length
of `l`. -/
theorem minMaxTreeAux_eq_of_le {f g : ℕ} {l : List ℕ} (hf : l.length ≤ f) (hg : l.length ≤ g) :
    minMaxTreeAux f l = minMaxTreeAux g l := by
  induction f generalizing g l with
  | zero =>
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [minMaxTreeAux_nil]
  | succ f ih =>
    cases g with
    | zero =>
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [minMaxTreeAux_nil]
    | succ g =>
      simp only [minMaxTreeAux]
      rcases h1 : l.min? with _ | mn <;> rcases h2 : l.max? with _ | mx
      · rfl
      · rfl
      · rfl
      · have hj : min (l.idxOf mn) (l.idxOf mx) < l.length :=
          lt_of_le_of_lt (min_le_left _ _)
            (List.idxOf_lt_length_iff.2 (List.min?_eq_some_iff.1 h1).1)
        simp only
        rw [ih (g := g) (by simp; omega) (by simp; omega),
          ih (g := g) (by simp; omega) (by simp; omega)]

/-- The min-max tree of the empty word is empty. -/
theorem minMaxTree_nil : minMaxTree [] = .nil := minMaxTreeAux_nil 0

/-- The root of `M(l)` is the first letter that is extreme in `l`. -/
theorem minMaxTree_eq_node_of_getElem {l : List ℕ} (hl : l.Nodup) {k : ℕ} (hk : k < l.length)
    (hext : IsExtremeIn l l[k]) (hfirst : ∀ q (hq : q < k), ¬ IsExtremeIn l (l[q]'(by omega))) :
    minMaxTree l = .node l[k] (minMaxTree (l.take k)) (minMaxTree (l.drop (k + 1))) := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨mn, hmn⟩ := Option.ne_none_iff_exists'.1 (mt List.min?_eq_none_iff.1 hne)
  obtain ⟨mx, hmx⟩ := Option.ne_none_iff_exists'.1 (mt List.max?_eq_none_iff.1 hne)
  have hmn' := List.min?_eq_some_iff.1 hmn
  have hmx' := List.max?_eq_some_iff.1 hmx
  have hp1 : l.idxOf mn < l.length := List.idxOf_lt_length_iff.2 hmn'.1
  have hp2 : l.idxOf mx < l.length := List.idxOf_lt_length_iff.2 hmx'.1
  have e1 : l[l.idxOf mn] = mn := List.getElem_idxOf hp1
  have e2 : l[l.idxOf mx] = mx := List.getElem_idxOf hp2
  have g1 : k ≤ l.idxOf mn := by
    by_contra h
    exact hfirst (l.idxOf mn) (by omega) (by rw [e1]; exact Or.inl hmn'.2)
  have g2 : k ≤ l.idxOf mx := by
    by_contra h
    exact hfirst (l.idxOf mx) (by omega) (by rw [e2]; exact Or.inr hmx'.2)
  have hj : min (l.idxOf mn) (l.idxOf mx) = k := by
    rcases hext with h | h
    · have : l[k] = mn := le_antisymm (h mn hmn'.1) (hmn'.2 _ (List.getElem_mem _))
      have : l.idxOf mn = k := (hl.getElem_inj_iff).1 (e1.trans this.symm)
      omega
    · have : l[k] = mx := le_antisymm (hmx'.2 _ (List.getElem_mem _)) (h mx hmx'.1)
      have : l.idxOf mx = k := (hl.getElem_inj_iff).1 (e2.trans this.symm)
      omega
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by omega⟩
  unfold minMaxTree
  rw [hm]
  simp only [minMaxTreeAux, hmn, hmx, hj, List.getD_eq_getElem _ _ hk]
  rw [minMaxTreeAux_eq_of_le (g := (l.take k).length) (by simp; omega) le_rfl,
    minMaxTreeAux_eq_of_le (g := (l.drop (k + 1)).length) (by simp; omega) le_rfl]

/-- If `y` is extreme in `L₁ y L₂` and no letter of `L₁` is, then `M(L₁ y L₂)` has root `y`,
left subtree `M(L₁)` and right subtree `M(L₂)`. -/
theorem minMaxTree_eq_node {L₁ L₂ : List ℕ} {y : ℕ} (hl : (L₁ ++ y :: L₂).Nodup)
    (hext : IsExtremeIn (L₁ ++ y :: L₂) y) (hfirst : ∀ u ∈ L₁, ¬ IsExtremeIn (L₁ ++ y :: L₂) u) :
    minMaxTree (L₁ ++ y :: L₂) = .node y (minMaxTree L₁) (minMaxTree L₂) := by
  have hk : L₁.length < (L₁ ++ y :: L₂).length := by simp
  have hy : (L₁ ++ y :: L₂)[L₁.length] = y := by simp
  rw [minMaxTree_eq_node_of_getElem hl hk (by rwa [hy]) fun q hq => by
    rw [List.getElem_append_left hq]
    exact hfirst _ (List.getElem_mem _)]
  simp

/-- Every nonempty word decomposes as `L₁ y L₂` with `y` the root of its min-max tree. -/
theorem exists_minMaxTree_eq_node {l : List ℕ} (hl : l.Nodup) (hne : l ≠ []) :
    ∃ L₁ y L₂, l = L₁ ++ y :: L₂ ∧ IsExtremeIn l y ∧ (∀ u ∈ L₁, ¬ IsExtremeIn l u) ∧
      minMaxTree l = .node y (minMaxTree L₁) (minMaxTree L₂) := by
  classical
  have hex : ∃ k, ∃ hk : k < l.length, IsExtremeIn l l[k] := by
    obtain ⟨m, hm, hmin⟩ := exists_min_mem hne
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hm
    exact ⟨k, hk, Or.inl hmin⟩
  obtain ⟨hk, hext⟩ := Nat.find_spec hex
  have hfirst : ∀ q (hq : q < Nat.find hex), ¬ IsExtremeIn l (l[q]'(by omega)) :=
    fun q hq h => Nat.find_min hex hq ⟨_, h⟩
  refine ⟨l.take (Nat.find hex), l[Nat.find hex], l.drop (Nat.find hex + 1), ?_, hext, ?_,
    minMaxTree_eq_node_of_getElem hl hk hext hfirst⟩
  · rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  · intro u hu
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hu
    rw [List.getElem_take]
    exact hfirst q (lt_of_lt_of_le hq (List.length_take_le _ _))

/-- Reading `M(l)` in symmetric order recovers the word `l` of distinct letters. -/
theorem symmOrder_minMaxTree {l : List ℕ} (hl : l.Nodup) : symmOrder (minMaxTree l) = l := by
  suffices ∀ N (l : List ℕ), l.length = N → l.Nodup → symmOrder (minMaxTree l) = l from
    this _ l rfl hl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro l hN hl
    rcases eq_or_ne l [] with rfl | hne
    · simp [minMaxTree_nil, symmOrder]
    obtain ⟨L₁, y, L₂, rfl, -, -, h⟩ := exists_minMaxTree_eq_node hl hne
    have h1 : L₁.Nodup := hl.sublist (List.sublist_append_left _ _)
    have h2 : L₂.Nodup := (hl.sublist (List.sublist_append_right _ _)).of_cons
    rw [h, symmOrder, ih _ (by simp at hN; omega) _ rfl h1, ih _ (by simp at hN; omega) _ rfl h2]

/-- The min-max tree of a word of distinct letters is empty iff the word is empty. -/
theorem minMaxTree_eq_nil_iff {l : List ℕ} (hl : l.Nodup) : minMaxTree l = .nil ↔ l = [] := by
  refine ⟨fun h => ?_, by rintro rfl; exact minMaxTree_nil⟩
  have := symmOrder_minMaxTree hl
  rw [h] at this
  exact this.symm

/-! ### Subtrees and relabelling -/

/-- Relabelling a tree by `f` relabels its symmetric order by `f`. -/
theorem symmOrder_map_eq_map_symmOrder {β γ : Type*} (f : β → γ) (t : BinaryTree β) :
    symmOrder (t.map f) = (symmOrder t).map f := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr => simp [BinaryTree.map, symmOrder, ihl, ihr]

/-- Relabelling a binary tree by `f` and then by `g` is relabelling it by `g ∘ f`. -/
theorem map_map_binaryTree {β γ δ : Type*} (f : β → γ) (g : γ → δ) (t : BinaryTree β) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr => simp [BinaryTree.map, ihl, ihr]

/-- Relabelling a tree by a map fixing all of its labels leaves it unchanged. -/
theorem map_eq_self_of_forall {f : ℕ → ℕ} {t : BinaryTree ℕ} (h : ∀ a ∈ symmOrder t, f a = a) :
    t.map f = t := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [symmOrder, List.mem_append, List.mem_cons] at h
    simp only [BinaryTree.map, ihl (fun b hb => h b (Or.inl hb)),
      ihr (fun b hb => h b (Or.inr (Or.inr hb))), h a (Or.inr (Or.inl rfl))]

/-- The subtree at a label not occurring in `t` is empty. -/
theorem subtreeAt_eq_nil {a : ℕ} {t : BinaryTree ℕ} (h : a ∉ symmOrder t) :
    subtreeAt a t = .nil := by
  induction t with
  | nil => rfl
  | node b l r ihl ihr =>
    simp only [symmOrder, List.mem_append, List.mem_cons, not_or] at h
    have hb : b ≠ a := fun e => h.2.1 e.symm
    simp [subtreeAt, hb, ihl h.1, ihr h.2.2]

/-- The subtree at a label `a` of `t` has root `a`, and its symmetric order is a factor of that
of `t`. -/
theorem exists_subtreeAt_eq {a : ℕ} {t : BinaryTree ℕ} (h : a ∈ symmOrder t) :
    ∃ l r, subtreeAt a t = .node a l r ∧ symmOrder (.node a l r) <:+: symmOrder t := by
  induction t with
  | nil => simp [symmOrder] at h
  | node b l r ihl ihr =>
    by_cases hb : b = a
    · subst hb
      exact ⟨l, r, by simp [subtreeAt], List.infix_refl _⟩
    by_cases hl : a ∈ symmOrder l
    · obtain ⟨l', r', h1, h2⟩ := ihl hl
      refine ⟨l', r', by simp [subtreeAt, hb, h1], h2.trans ?_⟩
      simp only [symmOrder]
      exact (List.prefix_append _ _).isInfix
    · have hr : a ∈ symmOrder r := by
        simp only [symmOrder, List.mem_append, List.mem_cons] at h
        rcases h with h | h | h
        · exact absurd h hl
        · exact absurd h.symm hb
        · exact h
      obtain ⟨l', r', h1, h2⟩ := ihr hr
      refine ⟨l', r', by simp [subtreeAt, hb, subtreeAt_eq_nil hl, h1], h2.trans ?_⟩
      simp only [symmOrder]
      exact ((List.suffix_cons _ _).trans (List.suffix_append _ _)).isInfix

/-- A nonempty subtree at `a` has root `a`, and its symmetric order is a factor of that of the
whole tree. -/
theorem subtreeAt_eq_node {a c : ℕ} {t l r : BinaryTree ℕ} (h : subtreeAt a t = .node c l r) :
    c = a ∧ symmOrder (.node c l r) <:+: symmOrder t := by
  by_cases ha : a ∈ symmOrder t
  · obtain ⟨l', r', h1, h2⟩ := exists_subtreeAt_eq ha
    rw [h] at h1
    simp only [BinaryTree.node.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact ⟨rfl, h2⟩
  · rw [subtreeAt_eq_nil ha] at h
    cases h

/-- The subtree at a label of the left subtree, other than the root, is taken in the left
subtree. -/
theorem subtreeAt_node_left {a b : ℕ} {l r : BinaryTree ℕ} (hb : b ≠ a) (ha : a ∈ symmOrder l) :
    subtreeAt a (.node b l r) = subtreeAt a l := by
  obtain ⟨l', r', h1, -⟩ := exists_subtreeAt_eq ha
  simp [subtreeAt, hb, h1]

/-- The subtree at a label that is neither the root nor in the left subtree is taken in the right
subtree. -/
theorem subtreeAt_node_right {a b : ℕ} {l r : BinaryTree ℕ} (hb : b ≠ a) (ha : a ∉ symmOrder l) :
    subtreeAt a (.node b l r) = subtreeAt a r := by
  simp [subtreeAt, hb, subtreeAt_eq_nil ha]

/-- Under an injective relabelling `f`, the subtree at `f a` is the relabelled subtree at `a`. -/
theorem subtreeAt_map {f : ℕ → ℕ} (hf : f.Injective) (a : ℕ) (t : BinaryTree ℕ) :
    subtreeAt (f a) (t.map f) = (subtreeAt a t).map f := by
  induction t with
  | nil => rfl
  | node b l r ihl ihr =>
    by_cases hb : b = a
    · subst hb
      simp [subtreeAt, BinaryTree.map]
    · have hfb : f b ≠ f a := hf.ne hb
      simp only [BinaryTree.map, subtreeAt, hfb, hb, if_false, ihl]
      cases subtreeAt a l <;> simp [BinaryTree.map, ihr]

/-- A label of the subtree rooted at `x` has the same subtree in `t` as in that subtree. -/
theorem subtreeAt_of_mem_subtreeAt {x y : ℕ} {t : BinaryTree ℕ} (hnd : (symmOrder t).Nodup)
    (hy : y ∈ symmOrder (subtreeAt x t)) : subtreeAt y t = subtreeAt y (subtreeAt x t) := by
  induction t with
  | nil => simp [subtreeAt, symmOrder] at hy
  | node b l r ihl ihr =>
    simp only [symmOrder, List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
    obtain ⟨hl, ⟨hbr, hr⟩, hdisj⟩ := hnd
    by_cases hb : b = x
    · subst hb
      simp [subtreeAt]
    by_cases hxl : x ∈ symmOrder l
    · rw [subtreeAt_node_left hb hxl] at hy ⊢
      have hyl : y ∈ symmOrder l := by
        obtain ⟨c, l', r', h⟩ : ∃ c l' r', subtreeAt x l = .node c l' r' := by
          obtain ⟨l', r', h, -⟩ := exists_subtreeAt_eq hxl
          exact ⟨x, l', r', h⟩
        rw [h] at hy
        exact (subtreeAt_eq_node h).2.subset hy
      have hby : b ≠ y := fun e => hdisj y hyl b (Or.inl rfl) e.symm
      rw [subtreeAt_node_left hby hyl, ihl hl hy]
    · rw [subtreeAt_node_right hb hxl] at hy ⊢
      have hyr : y ∈ symmOrder r := by
        by_cases hxr : x ∈ symmOrder r
        · obtain ⟨l', r', h, -⟩ := exists_subtreeAt_eq hxr
          rw [h] at hy
          exact (subtreeAt_eq_node h).2.subset hy
        · rw [subtreeAt_eq_nil hxr] at hy
          simp [symmOrder] at hy
      have hby : b ≠ y := fun e => hbr (e ▸ hyr)
      have hyl : y ∉ symmOrder l := fun h => hdisj y h y (Or.inr hyr) rfl
      rw [subtreeAt_node_right hby hyl, ihr hr hy]

/-- Two subtrees of a tree with distinct labels are disjoint or one contains the root of the
other. -/
theorem subtreeAt_disjoint_or_mem {x y : ℕ} {t : BinaryTree ℕ} (hnd : (symmOrder t).Nodup)
    (hx : x ∈ symmOrder t) (hy : y ∈ symmOrder t) :
    (∀ u ∈ symmOrder (subtreeAt x t), u ∉ symmOrder (subtreeAt y t)) ∨
      y ∈ symmOrder (subtreeAt x t) ∨ x ∈ symmOrder (subtreeAt y t) := by
  induction t with
  | nil => simp [symmOrder] at hx
  | node b l r ihl ihr =>
    have hnd' := hnd
    simp only [symmOrder, List.nodup_append, List.nodup_cons, List.mem_cons] at hnd'
    obtain ⟨hl, ⟨hbr, hr⟩, hdisj⟩ := hnd'
    by_cases hbx : b = x
    · subst hbx
      exact Or.inr (Or.inl (by simpa [subtreeAt] using hy))
    by_cases hby : b = y
    · subst hby
      exact Or.inr (Or.inr (by simpa [subtreeAt] using hx))
    have hsub : ∀ z, z ≠ b → z ∈ symmOrder (.node b l r) →
        (z ∈ symmOrder l ∧ subtreeAt z (.node b l r) = subtreeAt z l ∧
          symmOrder (subtreeAt z l) ⊆ symmOrder l) ∨
        (z ∈ symmOrder r ∧ subtreeAt z (.node b l r) = subtreeAt z r ∧
          symmOrder (subtreeAt z r) ⊆ symmOrder r) := by
      intro z hzb hz
      simp only [symmOrder, List.mem_append, List.mem_cons] at hz
      by_cases hzl : z ∈ symmOrder l
      · obtain ⟨l', r', h, h'⟩ := exists_subtreeAt_eq hzl
        refine Or.inl ⟨hzl, subtreeAt_node_left (Ne.symm hzb) hzl, ?_⟩
        rw [h]
        exact h'.subset
      · have hzr : z ∈ symmOrder r := by tauto
        obtain ⟨l', r', h, h'⟩ := exists_subtreeAt_eq hzr
        refine Or.inr ⟨hzr, subtreeAt_node_right (Ne.symm hzb) hzl, ?_⟩
        rw [h]
        exact h'.subset
    rcases hsub x (Ne.symm hbx) hx with ⟨hxl, ex, sx⟩ | ⟨hxr, ex, sx⟩ <;>
      rcases hsub y (Ne.symm hby) hy with ⟨hyl, ey, sy⟩ | ⟨hyr, ey, sy⟩ <;> rw [ex, ey]
    · exact ihl hl hxl hyl
    · exact Or.inl fun u hu hu' => hdisj u (sx hu) u (Or.inr (sy hu')) rfl
    · exact Or.inl fun u hu hu' => hdisj u (sy hu') u (Or.inr (sx hu)) rfl
    · exact ihr hr hxr hyr

/-- The labels of the vertex `x` and of its right subtree (empty if `x` is not a label). -/
def rightLabels (x : ℕ) (t : BinaryTree ℕ) : List ℕ :=
  match subtreeAt x t with
  | .nil => []
  | .node a _ r => a :: symmOrder r

/-- If the subtree at `x` is `.node x lt rt`, the labels of `x` and its right subtree are
`x :: symmOrder rt`. -/
theorem rightLabels_of_subtreeAt {x : ℕ} {t lt rt : BinaryTree ℕ}
    (h : subtreeAt x t = .node x lt rt) : rightLabels x t = x :: symmOrder rt := by
  simp [rightLabels, h]

/-- Under an injective relabelling `f`, `rightLabels (f x)` is the image of `rightLabels x`. -/
theorem rightLabels_map {f : ℕ → ℕ} (hf : f.Injective) (x : ℕ) (t : BinaryTree ℕ) :
    rightLabels (f x) (t.map f) = (rightLabels x t).map f := by
  unfold rightLabels
  rw [subtreeAt_map hf]
  cases subtreeAt x t <;> simp [BinaryTree.map, symmOrder_map_eq_map_symmOrder]

/-- If `y ≠ x` lies in the subtree at `x`, then `R_x`, `R_y` are disjoint or `R_y` lies in the
right subtree of `x`. -/
theorem rightLabels_of_mem_subtreeAt {x y : ℕ} {t : BinaryTree ℕ} (hnd : (symmOrder t).Nodup)
    (hx : x ∈ symmOrder t) (hy : y ∈ symmOrder t) (hxy : x ≠ y)
    (h : y ∈ symmOrder (subtreeAt x t)) :
    (∀ u ∈ rightLabels x t, u ∉ rightLabels y t) ∨
      (∀ u ∈ rightLabels y t, u ∈ rightLabels x t ∧ u ≠ x) := by
  obtain ⟨lx, rx, hsx, hix⟩ := exists_subtreeAt_eq hx
  obtain ⟨ly, ry, hsy, -⟩ := exists_subtreeAt_eq hy
  have ndx : (symmOrder (.node x lx rx)).Nodup := hnd.sublist hix.sublist
  rw [rightLabels_of_subtreeAt hsx, rightLabels_of_subtreeAt hsy]
  have hRy : ∀ u ∈ y :: symmOrder ry, u ∈ symmOrder (BinaryTree.node y ly ry) := by
    intro u hu
    simp only [symmOrder, List.mem_append]
    exact Or.inr hu
  simp only [symmOrder, List.nodup_append, List.nodup_cons, List.mem_cons] at ndx
  have e := subtreeAt_of_mem_subtreeAt hnd h
  rw [hsx] at h e
  rw [hsy] at e
  simp only [symmOrder, List.mem_append, List.mem_cons] at h
  rcases h with h | h | h
  · rw [subtreeAt_node_left hxy h] at e
    have hs := (subtreeAt_eq_node e.symm).2.subset
    refine Or.inl fun u hu hu' => ?_
    have hul : u ∈ symmOrder lx := hs (hRy u hu')
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ndx.2.2 _ hul _ (Or.inl rfl) rfl
    · exact ndx.2.2 u hul u (Or.inr hu) rfl
  · exact absurd h.symm hxy
  · have hyl : y ∉ symmOrder lx := fun h' => ndx.2.2 y h' y (Or.inr h) rfl
    rw [subtreeAt_node_right hxy hyl] at e
    have hs := (subtreeAt_eq_node e.symm).2.subset
    refine Or.inr fun u hu => ?_
    have hur : u ∈ symmOrder rx := hs (hRy u hu)
    exact ⟨List.mem_cons_of_mem _ hur, fun e => ndx.2.1.1 (e ▸ hur)⟩

/-- Laminarity: for distinct labels `x`, `y`, the sets `R_x`, `R_y` are disjoint or one lies in
the right subtree of the other. -/
theorem rightLabels_laminar {x y : ℕ} {t : BinaryTree ℕ} (hnd : (symmOrder t).Nodup)
    (hx : x ∈ symmOrder t) (hy : y ∈ symmOrder t) (hxy : x ≠ y) :
    (∀ u ∈ rightLabels x t, u ∉ rightLabels y t) ∨
      (∀ u ∈ rightLabels y t, u ∈ rightLabels x t ∧ u ≠ x) ∨
      (∀ u ∈ rightLabels x t, u ∈ rightLabels y t ∧ u ≠ y) := by
  rcases subtreeAt_disjoint_or_mem hnd hx hy with h | h | h
  · obtain ⟨lx, rx, hsx, -⟩ := exists_subtreeAt_eq hx
    obtain ⟨ly, ry, hsy, -⟩ := exists_subtreeAt_eq hy
    rw [rightLabels_of_subtreeAt hsx, rightLabels_of_subtreeAt hsy]
    rw [hsx, hsy] at h
    refine Or.inl fun u hu hu' => h u ?_ ?_
    · simp only [symmOrder, List.mem_append]
      exact Or.inr hu
    · simp only [symmOrder, List.mem_append]
      exact Or.inr hu'
  · exact (rightLabels_of_mem_subtreeAt hnd hx hy hxy h).imp_right Or.inl
  · exact (rightLabels_of_mem_subtreeAt hnd hy hx hxy.symm h).elim
      (fun h' => Or.inl fun u hu hu' => h' u hu' hu) (fun h' => Or.inr (Or.inr h'))

/-- The vertex pattern (has a left successor, has a right successor) of the root of a tree. -/
def rootPattern {β : Type*} : BinaryTree β → Option (Bool × Bool)
  | .nil => none
  | .node _ l r => some ((match l with | .nil => false | .node .. => true),
      (match r with | .nil => false | .node .. => true))

/-- The successor pattern of the vertex `a` is the pattern of the root of the subtree at `a`. -/
theorem childPattern_eq_rootPattern (a : ℕ) (t : BinaryTree ℕ) :
    childPattern a t = rootPattern (subtreeAt a t) := by
  induction t with
  | nil => rfl
  | node b l r ihl ihr =>
    by_cases hb : b = a
    · subst hb
      simp only [childPattern, subtreeAt, if_true, rootPattern]
      cases l <;> cases r <;> rfl
    · simp only [childPattern, subtreeAt, hb, if_false, ihl, ihr]
      cases subtreeAt a l <;> simp [rootPattern]

/-! ### Relabelling a word and its min-max tree -/

/-- Mapping a list by a function fixing each of its letters leaves it unchanged. -/
theorem map_eq_self_of_forall_mem {f : ℕ → ℕ} {l : List ℕ} (h : ∀ u ∈ l, f u = u) :
    l.map f = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, h a (by simp), ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

/-- Relabelling a word by a map increasing on its letters relabels its min-max tree. -/
theorem minMaxTree_map_of_strictMonoOn {f : ℕ → ℕ} {l : List ℕ} (hl : l.Nodup)
    (hf : StrictMonoOn f {u | u ∈ l}) : minMaxTree (l.map f) = (minMaxTree l).map f := by
  suffices ∀ N (l : List ℕ), l.length = N → l.Nodup → StrictMonoOn f {u | u ∈ l} →
      minMaxTree (l.map f) = (minMaxTree l).map f from this _ l rfl hl hf
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro l hN hl hf
    rcases eq_or_ne l [] with rfl | hne
    · simp [minMaxTree_nil, BinaryTree.map]
    obtain ⟨L₁, y, L₂, rfl, hext, hfirst, h⟩ := exists_minMaxTree_eq_node hl hne
    have h1 : L₁.Nodup := hl.sublist (List.sublist_append_left _ _)
    have h2 : L₂.Nodup := (hl.sublist (List.sublist_append_right _ _)).of_cons
    have e : (L₁ ++ y :: L₂).map f = L₁.map f ++ f y :: L₂.map f := by simp
    have key : ∀ u ∈ L₁ ++ y :: L₂,
        IsExtremeIn (L₁.map f ++ f y :: L₂.map f) (f u) ↔ IsExtremeIn (L₁ ++ y :: L₂) u := by
      intro u hu
      rw [← e]
      simp only [IsExtremeIn, List.forall_mem_map]
      exact or_congr (forall₂_congr fun v hv => hf.le_iff_le hu hv)
        (forall₂_congr fun v hv => hf.le_iff_le hv hu)
    have hnd : (L₁.map f ++ f y :: L₂.map f).Nodup := by
      rw [← e]
      exact hl.map_on fun a ha b hb hab => hf.injOn ha hb hab
    rw [e, minMaxTree_eq_node hnd ((key y (by simp)).2 hext) ?_, h]
    · simp only [BinaryTree.map]
      rw [ih _ (by simp at hN; omega) L₁ rfl h1 (hf.mono fun u hu => List.mem_append_left _ hu),
        ih _ (by simp at hN; omega) L₂ rfl h2
          (hf.mono fun u hu => List.mem_append_right _ (List.mem_cons_of_mem _ hu))]
    · intro u hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      rw [key u' (List.mem_append_left _ hu')]
      exact hfirst u' hu'

/-- A permutation fixing everything outside `R ⊆ S` permutes the letters of `S`. -/
theorem mem_map_iff_of_fix {R S : List ℕ} {κ : Equiv.Perm ℕ} (hfix : ∀ u ∉ R, κ u = u)
    (hRS : ∀ u ∈ R, u ∈ S) (v : ℕ) : v ∈ S.map κ ↔ v ∈ S := by
  have hR : ∀ u ∈ R, κ u ∈ R := by
    intro u hu
    by_contra h
    have e : κ u = u := κ.injective (hfix _ h)
    exact h (by rwa [e])
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    by_cases h : u ∈ R
    · exact hRS _ (hR u h)
    · rwa [hfix u h]
  · intro hv
    refine List.mem_map.2 ⟨κ.symm v, ?_, by simp⟩
    by_cases h : κ.symm v ∈ R
    · exact hRS _ h
    · have e := hfix _ h
      rw [Equiv.apply_symm_apply] at e
      rwa [← e]

/-- The label `x` and the labels of its right subtree in `M(l)` are letters of `l`. -/
theorem mem_of_subtreeAt_minMaxTree {l : List ℕ} (hl : l.Nodup) {x : ℕ} {lt rt : BinaryTree ℕ}
    (hsub : subtreeAt x (minMaxTree l) = .node x lt rt) : ∀ u ∈ x :: symmOrder rt, u ∈ l := by
  intro u hu
  have h := (subtreeAt_eq_node hsub).2
  rw [symmOrder_minMaxTree hl] at h
  exact h.subset (by simp only [symmOrder, List.mem_append]; exact Or.inr hu)

/-- If `y` is the root of `M(L₁ y L₂)` and `κ` fixes everything outside `y L₂`, is increasing on
`L₂` and sends `y` to an extreme of `y L₂`, then `M(κ ∘ (L₁ y L₂)) = κ ∘ M(L₁ y L₂)`. -/
theorem minMaxTree_map_of_shift_root {L₁ L₂ : List ℕ} {y : ℕ} (hl : (L₁ ++ y :: L₂).Nodup)
    (hyext : IsExtremeIn (L₁ ++ y :: L₂) y) (hfirst : ∀ u ∈ L₁, ¬ IsExtremeIn (L₁ ++ y :: L₂) u)
    {κ : Equiv.Perm ℕ} (hfix : ∀ u ∉ y :: L₂, κ u = u) (hmono : StrictMonoOn κ {u | u ∈ L₂})
    (hext : IsExtremeIn (y :: L₂) (κ y)) :
    minMaxTree ((L₁ ++ y :: L₂).map κ) = (minMaxTree (L₁ ++ y :: L₂)).map κ := by
  have hnd := hl
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
  obtain ⟨h1, ⟨-, h2⟩, hdisj⟩ := hnd
  have hcong := isExtremeIn_congr
    (mem_map_iff_of_fix hfix fun u hu => List.mem_append_right L₁ hu)
  have hndm : ((L₁ ++ y :: L₂).map κ).Nodup := hl.map κ.injective
  have hfix1 : ∀ u ∈ L₁, κ u = u := fun u hu => hfix u (by
    simp only [List.mem_cons, not_or]
    exact ⟨fun e => hdisj u hu u (Or.inl e) rfl, fun h => hdisj u hu u (Or.inr h) rfl⟩)
  have e : (L₁ ++ y :: L₂).map κ = L₁ ++ κ y :: L₂.map κ := by
    rw [List.map_append, List.map_cons, map_eq_self_of_forall_mem hfix1]
  rw [e] at hndm hcong
  rw [e, minMaxTree_eq_node hndm ((hcong _).2 (isExtremeIn_append_of_isExtremeIn hfirst hext))
    (fun u hu => by rw [hcong]; exact hfirst u hu), minMaxTree_eq_node hl hyext hfirst]
  simp only [BinaryTree.map]
  rw [map_eq_self_of_forall (by rw [symmOrder_minMaxTree h1]; exact hfix1),
    minMaxTree_map_of_strictMonoOn h2 hmono]

/-- Let `x` be a letter of `l` and `R` the set of `x` and the labels of its right subtree in
`M(l)`. A permutation `κ` fixing everything outside `R`, increasing on `R ∖ {x}` and sending `x`
to an extreme of `R` relabels the min-max tree: `M(κ ∘ l) = κ ∘ M(l)`. -/
theorem minMaxTree_map_of_shift {l : List ℕ} (hl : l.Nodup) {x : ℕ} {lt rt : BinaryTree ℕ}
    (hsub : subtreeAt x (minMaxTree l) = .node x lt rt) {κ : Equiv.Perm ℕ}
    (hfix : ∀ u ∉ x :: symmOrder rt, κ u = u) (hmono : StrictMonoOn κ {u | u ∈ symmOrder rt})
    (hext : IsExtremeIn (x :: symmOrder rt) (κ x)) :
    minMaxTree (l.map κ) = (minMaxTree l).map κ := by
  induction hN : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
  have hRl := mem_of_subtreeAt_minMaxTree hl hsub
  have hne : l ≠ [] := List.ne_nil_of_mem (hRl x (by simp))
  obtain ⟨L₁, y, L₂, rfl, hyext, hfirst, hroot⟩ := exists_minMaxTree_eq_node hl hne
  have hnd := hl
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
  obtain ⟨h1, ⟨hy2, h2⟩, hdisj⟩ := hnd
  have hcong := isExtremeIn_congr (mem_map_iff_of_fix hfix hRl)
  have hndm : ((L₁ ++ y :: L₂).map κ).Nodup := hl.map κ.injective
  have hN1 : L₁.length < N := by simp at hN; omega
  have hN2 : L₂.length < N := by simp at hN; omega
  rw [hroot] at hsub
  by_cases hyx : y = x
  · subst hyx
    simp only [subtreeAt, if_true, BinaryTree.node.injEq, true_and] at hsub
    obtain ⟨rfl, rfl⟩ := hsub
    rw [symmOrder_minMaxTree h2] at hfix hmono hext
    exact minMaxTree_map_of_shift_root hl hyext hfirst hfix hmono hext
  · by_cases hx1 : x ∈ L₁
    · rw [subtreeAt_node_left hyx (by rwa [symmOrder_minMaxTree h1])] at hsub
      have hR1 := mem_of_subtreeAt_minMaxTree h1 hsub
      have hfix2 : ∀ u ∈ y :: L₂, κ u = u := fun u hu =>
        hfix u fun h => hdisj u (hR1 u h) u (List.mem_cons.1 hu) rfl
      have e : (L₁ ++ y :: L₂).map κ = L₁.map κ ++ y :: L₂ := by
        rw [List.map_append, List.map_cons, hfix2 y (by simp),
          map_eq_self_of_forall_mem (fun u hu => hfix2 u (List.mem_cons_of_mem _ hu))]
      rw [e] at hndm hcong
      have hm1 := mem_map_iff_of_fix hfix hR1
      rw [e, minMaxTree_eq_node hndm ((hcong y).2 hyext)
        (fun u hu => by rw [hcong]; exact hfirst u ((hm1 u).1 hu)), hroot]
      simp only [BinaryTree.map]
      rw [ih _ hN1 h1 hsub rfl, map_eq_self_of_forall (t := minMaxTree L₂) (by
        rw [symmOrder_minMaxTree h2]; exact fun u hu => hfix2 u (List.mem_cons_of_mem _ hu)),
        hfix2 y (by simp)]
    · rw [subtreeAt_node_right hyx (by rwa [symmOrder_minMaxTree h1])] at hsub
      have hR2 := mem_of_subtreeAt_minMaxTree h2 hsub
      have hfix1 : ∀ u ∈ L₁, κ u = u := fun u hu =>
        hfix u fun h => hdisj u hu u (Or.inr (hR2 u h)) rfl
      have hfy : κ y = y := hfix y fun h => hy2 (hR2 y h)
      have e : (L₁ ++ y :: L₂).map κ = L₁ ++ y :: L₂.map κ := by
        rw [List.map_append, List.map_cons, hfy, map_eq_self_of_forall_mem hfix1]
      rw [e] at hndm hcong
      rw [e, minMaxTree_eq_node hndm ((hcong y).2 hyext)
        (fun u hu => by rw [hcong]; exact hfirst u hu), hroot]
      simp only [BinaryTree.map]
      rw [ih _ hN2 h2 hsub rfl,
        map_eq_self_of_forall (t := minMaxTree L₁) (by rw [symmOrder_minMaxTree h1]; exact hfix1),
        hfy]

/-- Letters of `L` other than an extreme letter `y` lie all above or all below `y`. -/
theorem IsExtremeIn.lt_or_gt_of_subset {L B : List ℕ} {y : ℕ} (hy : IsExtremeIn L y)
    (hB : ∀ u ∈ B, u ∈ L) (hyB : y ∉ B) : (∀ u ∈ B, u < y) ∨ (∀ u ∈ B, y < u) := by
  rcases hy with h | h
  · exact Or.inr fun u hu => lt_of_le_of_ne (h u (hB u hu)) (fun e => hyB (e ▸ hu))
  · exact Or.inl fun u hu => lt_of_le_of_ne (h u (hB u hu)) (fun e => hyB (e ▸ hu))

/-- The block decomposition: the subtree of `M(l)` rooted at a letter `x` is `M(P x Q)` for a
factor `P x Q` of `l = A P x Q C`, where `x` is extreme in `P x Q` and no letter of `P` is; the
letters next to the factor are larger than all or smaller than all of its letters. -/
theorem exists_block {l : List ℕ} (hl : l.Nodup) {x : ℕ} (hx : x ∈ l) :
    ∃ A P Q C, l = A ++ P ++ x :: Q ++ C ∧
      subtreeAt x (minMaxTree l) = .node x (minMaxTree P) (minMaxTree Q) ∧
      IsExtremeIn (P ++ x :: Q) x ∧ (∀ u ∈ P, ¬ IsExtremeIn (P ++ x :: Q) u) ∧
      (∀ a ∈ A.getLast?, (∀ u ∈ P ++ x :: Q, u < a) ∨ (∀ u ∈ P ++ x :: Q, a < u)) ∧
      (∀ c ∈ C.head?, (∀ u ∈ P ++ x :: Q, u < c) ∨ (∀ u ∈ P ++ x :: Q, c < u)) := by
  induction hN : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
    have hne : l ≠ [] := List.ne_nil_of_mem hx
    obtain ⟨L₁, y, L₂, rfl, hyext, hfirst, hroot⟩ := exists_minMaxTree_eq_node hl hne
    have hnd := hl
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
    obtain ⟨h1, ⟨hy2, h2⟩, hdisj⟩ := hnd
    rw [hroot]
    by_cases hyx : y = x
    · subst hyx
      exact ⟨[], L₁, L₂, [], by simp, by simp [subtreeAt], hyext, hfirst, by simp, by simp⟩
    by_cases hx1 : x ∈ L₁
    · obtain ⟨A, P, Q, C, hL, hs, he, hf, hA, hC⟩ :=
        ih L₁.length (by simp at hN; omega) h1 hx1 rfl
      have hB1 : ∀ u ∈ P ++ x :: Q, u ∈ L₁ := fun u hu => by
        simp only [hL, List.mem_append, List.mem_cons] at hu ⊢
        tauto
      refine ⟨A, P, Q, C ++ y :: L₂, by rw [hL]; simp,
        by rw [subtreeAt_node_left hyx (by rwa [symmOrder_minMaxTree h1]), hs], he, hf, hA, ?_⟩
      intro c hc
      rcases C with _ | ⟨c', C'⟩
      · obtain rfl : y = c := by simpa using hc
        exact hyext.lt_or_gt_of_subset (fun u hu => List.mem_append_left _ (hB1 u hu))
          (fun h => hdisj y (hB1 y h) y (Or.inl rfl) rfl)
      · obtain rfl : c' = c := by simpa using hc
        exact hC c' (by simp)
    · have hx2 : x ∈ L₂ :=
        (List.mem_cons.1 ((List.mem_append.1 hx).resolve_left hx1)).resolve_left fun e => hyx e.symm
      obtain ⟨A, P, Q, C, hL, hs, he, hf, hA, hC⟩ :=
        ih L₂.length (by simp at hN; omega) h2 hx2 rfl
      have hB2 : ∀ u ∈ P ++ x :: Q, u ∈ L₂ := fun u hu => by
        simp only [hL, List.mem_append, List.mem_cons] at hu ⊢
        tauto
      refine ⟨L₁ ++ y :: A, P, Q, C, by rw [hL]; simp,
        by rw [subtreeAt_node_right hyx (by rwa [symmOrder_minMaxTree h1]), hs], he, hf, ?_, hC⟩
      intro a ha
      rcases List.eq_nil_or_concat A with rfl | ⟨A', z, rfl⟩
      · obtain rfl : y = a := by simpa using ha
        exact hyext.lt_or_gt_of_subset
          (fun u hu => List.mem_append_right _ (List.mem_cons_of_mem _ (hB2 u hu)))
          (fun h => hy2 (hB2 y h))
      · rw [List.concat_eq_append] at ha hA
        rw [show L₁ ++ y :: (A' ++ [z]) = (L₁ ++ y :: A') ++ [z] by simp, List.getLast?_concat,
          Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact hA _ (by simp)

/-! ### Permutations of `[n]` acting on the letters `1, …, n` -/

/-- `Fin n` as the letters `1, …, n`. -/
def letterEquiv (n : ℕ) : Fin n ≃ {m : ℕ // 0 < m ∧ m ≤ n} where
  toFun i := ⟨i.val + 1, Nat.succ_pos _, i.isLt⟩
  invFun m := ⟨m.val - 1, by have := m.2; omega⟩
  left_inv i := by ext; simp
  right_inv m := by
    ext
    have := m.2
    simp
    omega

/-- A permutation of `[n]` acting on the letters `1, …, n`, fixing the other naturals. -/
def liftPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ := σ.extendDomain (letterEquiv n)

/-- `liftPerm σ` sends the letter `v + 1` to `σ v + 1`. -/
theorem liftPerm_apply_succ (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    liftPerm σ (v.val + 1) = (σ v).val + 1 := by
  simpa [liftPerm, letterEquiv] using Equiv.Perm.extendDomain_apply_image σ (letterEquiv n) v

/-- `liftPerm σ` fixes every natural outside `1, …, n`. -/
theorem liftPerm_apply_of_not {σ : Equiv.Perm (Fin n)} {m : ℕ} (hm : ¬ (0 < m ∧ m ≤ n)) :
    liftPerm σ m = m :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ hm

/-- `liftPerm` is multiplicative. -/
theorem liftPerm_mul (σ τ : Equiv.Perm (Fin n)) :
    liftPerm (σ * τ) = liftPerm σ * liftPerm τ :=
  (Equiv.Perm.extendDomain_mul _ _ _).symm

/-- `liftPerm` sends the identity to the identity. -/
theorem liftPerm_one : liftPerm (1 : Equiv.Perm (Fin n)) = 1 :=
  Equiv.Perm.extendDomain_one _

/-- The word of `σ * w` is the word of `w` with each letter relabelled by `liftPerm σ`. -/
theorem permWord_mul (σ w : Equiv.Perm (Fin n)) :
    permWord (σ * w) = (permWord w).map (liftPerm σ) := by
  simp [permWord, List.map_ofFn, Function.comp_def, liftPerm_apply_succ]

/-- The word of a permutation has distinct letters. -/
theorem permWord_nodup (w : Equiv.Perm (Fin n)) : (permWord w).Nodup := by
  rw [permWord, List.nodup_ofFn]
  intro i j h
  exact w.injective (Fin.ext (by simpa using h))

/-- Every letter of `permWord w` is `v + 1` for some `v : Fin n`. -/
theorem exists_eq_succ_of_mem_permWord {w : Equiv.Perm (Fin n)} {m : ℕ} (hm : m ∈ permWord w) :
    ∃ v : Fin n, m = v.val + 1 := by
  simp only [permWord, List.mem_ofFn] at hm
  obtain ⟨i, rfl⟩ := hm
  exact ⟨w i, rfl⟩

/-- Every letter `v + 1` with `v : Fin n` occurs in `permWord w`. -/
theorem succ_mem_permWord (w : Equiv.Perm (Fin n)) (v : Fin n) : v.val + 1 ∈ permWord w := by
  simp only [permWord, List.mem_ofFn]
  exact ⟨w.symm v, by simp⟩

/-- The letter of `permWord w` at position `q` is `w q + 1`. -/
theorem getElem_permWord (w : Equiv.Perm (Fin n)) (q : Fin n) :
    (permWord w)[q.val]'(by simp [permWord]) = (w q).val + 1 := by
  simp [permWord]

/-! ### Cyclic shifts of a set of letters -/

/-- The cycle of the list `l` relabelled by `τ` is the conjugate of the cycle of `l` by `τ`. -/
theorem formPerm_map_perm {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) :
    ∀ l : List α, (l.map τ).formPerm = τ * l.formPerm * τ⁻¹
  | [] => by simp
  | [x] => by simp
  | x :: y :: t => by
    rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, ← List.map_cons,
      formPerm_map_perm τ (y :: t), List.formPerm_cons_cons, Equiv.swap_apply_apply]
    group

/-- The cyclic shift `s₁ ↦ s₂ ↦ ⋯ ↦ s_m ↦ s₁` of the elements `s₁ < ⋯ < s_m` of `V`. -/
def blockCycle (V : Finset (Fin n)) : Equiv.Perm (Fin n) := (V.sort (· ≤ ·)).formPerm

/-- The permutation `κ` of the definition of `ψ_i`: the cyclic shift of `V` lowering each element
if `a` is the least element of `V`, and raising each element otherwise. -/
def blockShift (V : Finset (Fin n)) (a : Fin n) : Equiv.Perm (Fin n) :=
  if ∀ v ∈ V, a ≤ v then (blockCycle V)⁻¹ else blockCycle V

section blockShift

variable {V : Finset (Fin n)} {a : Fin n}

/-- The elements of the sorted list of `V` are in strictly increasing order of position. -/
theorem sort_getElem_lt_iff (V : Finset (Fin n)) {i j : ℕ} (hi : i < (V.sort (· ≤ ·)).length)
    (hj : j < (V.sort (· ≤ ·)).length) :
    (V.sort (· ≤ ·))[i] < (V.sort (· ≤ ·))[j] ↔ i < j := by
  have hp := List.pairwise_iff_getElem.1 (Finset.sortedLT_sort V).pairwise
  refine ⟨fun h => ?_, hp _ _ hi hj⟩
  by_contra! h'
  rcases h'.lt_or_eq with h'' | rfl
  · exact lt_asymm h (hp _ _ hj hi h'')
  · exact lt_irrefl _ h

/-- `blockCycle V` sends each non-final element `s_k` of `V` to the next one `s_{k+1}`. -/
theorem blockCycle_apply_getElem (V : Finset (Fin n)) {k : ℕ}
    (hk : k + 1 < (V.sort (· ≤ ·)).length) :
    blockCycle V (V.sort (· ≤ ·))[k] = (V.sort (· ≤ ·))[k + 1] := by
  have hk' : k + 1 < V.card := by simpa using hk
  rw [blockCycle, List.formPerm_apply_getElem _ (Finset.sort_nodup _ _)]
  simp [Nat.mod_eq_of_lt hk']

/-- `blockCycle V` sends the greatest element of `V` to the least one. -/
theorem blockCycle_apply_getElem_last (V : Finset (Fin n)) {k : ℕ}
    (hk : k + 1 = (V.sort (· ≤ ·)).length) :
    blockCycle V (V.sort (· ≤ ·))[k] = (V.sort (· ≤ ·))[0] := by
  rw [blockCycle, List.formPerm_apply_getElem _ (Finset.sort_nodup _ _)]
  simp [hk]

/-- `blockCycle V` fixes every element outside `V`. -/
theorem blockCycle_apply_of_notMem {v : Fin n} (hv : v ∉ V) : blockCycle V v = v :=
  List.formPerm_apply_of_notMem (by simpa using hv)

/-- The cyclic shift of a set with at most one element is the identity. -/
theorem blockCycle_eq_one_of_card_le_one (h : V.card ≤ 1) : blockCycle V = 1 :=
  (List.formPerm_eq_one_iff _ (Finset.sort_nodup _ _)).2 (by simpa using h)

/-- `blockShift V a` fixes every element outside `V`. -/
theorem blockShift_apply_of_notMem {v : Fin n} (hv : v ∉ V) : blockShift V a v = v := by
  unfold blockShift
  split_ifs
  · rw [Equiv.Perm.inv_eq_iff_eq, blockCycle_apply_of_notMem hv]
  · exact blockCycle_apply_of_notMem hv

/-- `blockShift V a` is the identity when `V` has at most one element. -/
theorem blockShift_eq_one_of_card_le_one (h : V.card ≤ 1) : blockShift V a = 1 := by
  unfold blockShift
  rw [blockCycle_eq_one_of_card_le_one h]
  simp

/-- `a ∈ V` is the least element of `V` or the greatest. -/
def IsExtremeFin (V : Finset (Fin n)) (a : Fin n) : Prop :=
  (∀ v ∈ V, a ≤ v) ∨ (∀ v ∈ V, v ≤ a)

/-- Every element of `V` occurs at some position of the sorted list of `V`. -/
theorem exists_getElem_of_mem {v : Fin n} (hv : v ∈ V) :
    ∃ k, ∃ hk : k < (V.sort (· ≤ ·)).length, (V.sort (· ≤ ·))[k] = v :=
  List.mem_iff_getElem.1 ((Finset.mem_sort _).2 hv)

/-- Every entry of the sorted list of `V` is an element of `V`. -/
theorem getElem_sort_mem {k : ℕ} (hk : k < (V.sort (· ≤ ·)).length) :
    (V.sort (· ≤ ·))[k] ∈ V :=
  (Finset.mem_sort _).1 (List.getElem_mem _)

/-- The least element of `V` is the first one of the sorted list. -/
theorem eq_getElem_zero_of_forall_le (ha : a ∈ V) (h : ∀ v ∈ V, a ≤ v) :
    ∃ hk : 0 < (V.sort (· ≤ ·)).length, (V.sort (· ≤ ·))[0] = a := by
  obtain ⟨k, hk, rfl⟩ := exists_getElem_of_mem ha
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rfl
  · exact absurd (h _ (getElem_sort_mem (k := 0) (by omega)))
      (not_le.2 ((sort_getElem_lt_iff V (by omega) hk).2 hpos))

/-- The greatest element of `V` is the last one of the sorted list. -/
theorem eq_getElem_last_of_forall_le (ha : a ∈ V) (h : ∀ v ∈ V, v ≤ a) :
    ∃ hk : (V.sort (· ≤ ·)).length - 1 < (V.sort (· ≤ ·)).length,
      (V.sort (· ≤ ·))[(V.sort (· ≤ ·)).length - 1] = a := by
  obtain ⟨k, hk, rfl⟩ := exists_getElem_of_mem ha
  refine ⟨by omega, ?_⟩
  by_cases hkl : k = (V.sort (· ≤ ·)).length - 1
  · simp [hkl]
  · exact absurd (h _ (getElem_sort_mem (k := (V.sort (· ≤ ·)).length - 1) (by omega)))
      (not_le.2 ((sort_getElem_lt_iff V hk (by omega)).2 (by omega)))

/-- When `a` is the least element of `V`, `blockShift V a` is the inverse of `blockCycle V`. -/
theorem blockShift_of_min (h : ∀ v ∈ V, a ≤ v) : blockShift V a = (blockCycle V)⁻¹ := by
  rw [blockShift, if_pos h]

/-- When `a` is not a lower bound of `V`, `blockShift V a` is `blockCycle V`. -/
theorem blockShift_of_not_min (h : ¬ ∀ v ∈ V, a ≤ v) : blockShift V a = blockCycle V := by
  rw [blockShift, if_neg h]

/-- `κ` is increasing on `V ∖ {a}`. -/
theorem strictMonoOn_blockShift (ha : a ∈ V) (hext : IsExtremeFin V a) :
    StrictMonoOn (blockShift V a) ↑(V.erase a) := by
  intro v hv v' hv' hlt
  simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hv hv'
  obtain ⟨k, hk, rfl⟩ := exists_getElem_of_mem hv.1
  obtain ⟨k', hk', rfl⟩ := exists_getElem_of_mem hv'.1
  have hkk : k < k' := (sort_getElem_lt_iff V hk hk').1 hlt
  by_cases hmin : ∀ v ∈ V, a ≤ v
  · obtain ⟨h0, e0⟩ := eq_getElem_zero_of_forall_le ha hmin
    have hk0 : k ≠ 0 := by rintro rfl; exact hv.2 e0
    rw [blockShift_of_min hmin]
    have e1 : (blockCycle V)⁻¹ (V.sort (· ≤ ·))[k] = (V.sort (· ≤ ·))[k - 1] := by
      rw [Equiv.Perm.inv_eq_iff_eq, blockCycle_apply_getElem V (k := k - 1) (by omega)]
      congr 1
      omega
    have e2 : (blockCycle V)⁻¹ (V.sort (· ≤ ·))[k'] = (V.sort (· ≤ ·))[k' - 1] := by
      rw [Equiv.Perm.inv_eq_iff_eq, blockCycle_apply_getElem V (k := k' - 1) (by omega)]
      congr 1
      omega
    rw [e1, e2, sort_getElem_lt_iff]
    omega
  · have hmax : ∀ v ∈ V, v ≤ a := hext.resolve_left hmin
    obtain ⟨hl, el⟩ := eq_getElem_last_of_forall_le ha hmax
    have hkl : k' ≠ (V.sort (· ≤ ·)).length - 1 := by
      intro e
      apply hv'.2
      rw [← el]
      simp [e]
    rw [blockShift_of_not_min hmin, blockCycle_apply_getElem V (k := k) (by omega),
      blockCycle_apply_getElem V (k := k') (by omega), sort_getElem_lt_iff]
    omega

/-- `κ` sends `a` to the other extreme of `V`. -/
theorem blockShift_apply_self (ha : a ∈ V) (hext : IsExtremeFin V a) :
    ((∀ v ∈ V, a ≤ v) → ∀ v ∈ V, v ≤ blockShift V a a) ∧
      ((¬ ∀ v ∈ V, a ≤ v) → ∀ v ∈ V, blockShift V a a ≤ v) := by
  constructor
  · intro hmin v hv
    obtain ⟨h0, e0⟩ := eq_getElem_zero_of_forall_le ha hmin
    rw [blockShift_of_min hmin]
    have : (blockCycle V)⁻¹ a = (V.sort (· ≤ ·))[(V.sort (· ≤ ·)).length - 1] := by
      rw [Equiv.Perm.inv_eq_iff_eq, blockCycle_apply_getElem_last V (by omega), e0]
    rw [this]
    obtain ⟨k, hk, rfl⟩ := exists_getElem_of_mem hv
    by_cases e : k = (V.sort (· ≤ ·)).length - 1
    · simp [e]
    · exact le_of_lt ((sort_getElem_lt_iff V hk (by omega)).2 (by omega))
  · intro hmin v hv
    obtain ⟨hl, el⟩ := eq_getElem_last_of_forall_le ha (hext.resolve_left hmin)
    rw [blockShift_of_not_min hmin, ← el, blockCycle_apply_getElem_last V (by omega)]
    obtain ⟨k, hk, rfl⟩ := exists_getElem_of_mem hv
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact le_rfl
    · exact le_of_lt ((sort_getElem_lt_iff V (by omega) hk).2 hpos)

/-- `κ` sends an extreme element `a` of `V` to an extreme element of `V`. -/
theorem isExtremeFin_blockShift_apply_self (ha : a ∈ V) (hext : IsExtremeFin V a) :
    IsExtremeFin V (blockShift V a a) := by
  by_cases hmin : ∀ v ∈ V, a ≤ v
  · exact Or.inr ((blockShift_apply_self ha hext).1 hmin)
  · exact Or.inl ((blockShift_apply_self ha hext).2 hmin)

/-- `blockCycle V` maps `V` to itself and its complement to itself. -/
theorem blockCycle_mem_iff {v : Fin n} : blockCycle V v ∈ V ↔ v ∈ V := by
  unfold blockCycle
  exact ⟨fun h => (Finset.mem_sort _).1 (List.formPerm_mem_iff_mem.1 ((Finset.mem_sort _).2 h)),
    fun h => (Finset.mem_sort _).1 (List.formPerm_mem_iff_mem.2 ((Finset.mem_sort _).2 h))⟩

/-- `blockShift V a` maps `V` into itself. -/
theorem blockShift_mem {v : Fin n} (hv : v ∈ V) : blockShift V a v ∈ V := by
  unfold blockShift
  split_ifs
  · rw [← blockCycle_mem_iff]
    simpa using hv
  · exact blockCycle_mem_iff.2 hv

/-- If `V` has at least two elements, `κ` moves the extreme element `a`. -/
theorem blockShift_apply_self_ne (ha : a ∈ V) (hext : IsExtremeFin V a) (hcard : 2 ≤ V.card) :
    blockShift V a a ≠ a := by
  intro e
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < V.card) a
  have hs := blockShift_apply_self ha hext
  rw [e] at hs
  by_cases hmin : ∀ v ∈ V, a ≤ v
  · exact hba (le_antisymm (hs.1 hmin b hb) (hmin b hb))
  · exact hba (le_antisymm (hext.resolve_left hmin b hb) (hs.2 hmin b hb))

/-- `κ_{i, ψ_i w} = κ_{i, w}⁻¹`. -/
theorem blockShift_blockShift_apply_self (ha : a ∈ V) (hext : IsExtremeFin V a) :
    blockShift V (blockShift V a a) = (blockShift V a)⁻¹ := by
  by_cases hcard : V.card ≤ 1
  · simp [blockShift_eq_one_of_card_le_one hcard]
  have hne := blockShift_apply_self_ne ha hext (by omega)
  have hs := blockShift_apply_self ha hext
  by_cases hmin : ∀ v ∈ V, a ≤ v
  · have hnot : ¬ ∀ v ∈ V, blockShift V a a ≤ v := fun h =>
      hne (le_antisymm (h a ha) (hs.1 hmin a ha))
    rw [blockShift_of_not_min hnot, blockShift_of_min hmin, inv_inv]
  · rw [blockShift_of_min (hs.2 hmin), blockShift_of_not_min hmin]

/-- Conjugating `κ` by a permutation increasing on `V`. -/
theorem blockShift_image (τ : Equiv.Perm (Fin n)) (hτ : StrictMonoOn τ ↑V) (ha : a ∈ V) :
    blockShift (V.image τ) (τ a) = τ * blockShift V a * τ⁻¹ := by
  have hsort : (V.image τ).sort (· ≤ ·) = (V.sort (· ≤ ·)).map τ := by
    simpa [Finset.map_eq_image] using (StrictMonoOn.map_finsetSort τ.toEmbedding V hτ).symm
  have hcyc : blockCycle (V.image τ) = τ * blockCycle V * τ⁻¹ := by
    rw [blockCycle, hsort, formPerm_map_perm, blockCycle]
  have hcond : (∀ v ∈ V.image τ, τ a ≤ v) ↔ ∀ v ∈ V, a ≤ v := by
    simp only [Finset.forall_mem_image]
    exact forall₂_congr fun v hv => hτ.le_iff_le ha hv
  unfold blockShift
  rw [hcyc]
  by_cases h : ∀ v ∈ V, a ≤ v
  · rw [if_pos (hcond.2 h), if_pos h]
    group
  · rw [if_neg (mt hcond.1 h), if_neg h]

end blockShift

/-- A permutation mapping a finite set `S` into itself maps it onto itself. -/
theorem image_eq_of_mapsTo {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : ∀ v ∈ S, σ v ∈ S) : S.image σ = S :=
  Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 h)
    (by rw [Finset.card_image_of_injective _ σ.injective])

/-- `blockShift V a` maps `V` onto itself. -/
theorem image_blockShift {V : Finset (Fin n)} {a : Fin n} : V.image (blockShift V a) = V :=
  image_eq_of_mapsTo fun _ hv => blockShift_mem hv

end EnumerativeCombinatorics
