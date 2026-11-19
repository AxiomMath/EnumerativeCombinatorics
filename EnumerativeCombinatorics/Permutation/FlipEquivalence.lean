/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.EulerNumber
public import EnumerativeCombinatorics.Permutation.UnorderedBinaryTree

/-!
# Flip equivalence of increasing binary trees

Section 1.6.2 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 56-57): the increasing
`(1,2)`-trees on `[n]` and the flip-equivalence classes of increasing binary trees on `[n]` are
both counted by the Euler number `E_n` (Proposition 1.6.2).

An increasing `(1,2)`-tree on `[n]` (root `1`) is recorded, after lowering every label by one, as
an unordered increasing tree on `{0, …, n - 1}` (`increasingTrees (n - 1)`) in which every vertex
has at most two successors.

## Main definitions

* `EnumerativeCombinatorics.oneTwoTrees`: the increasing `(1,2)`-trees on `[n]`.
* `EnumerativeCombinatorics.parentEdges`: the edge set of a parent function.
* `EnumerativeCombinatorics.parentLabel`: the parent of a vertex in an edge set.
* `EnumerativeCombinatorics.FlipRel`: the flip relation, the reflexive-transitive closure of
  single flips.
* `EnumerativeCombinatorics.parentFun`: the parent function of a binary tree on `[n]`.

## Main results

* `EnumerativeCombinatorics.two_mul_card_oneTwoTrees_succ`: the recurrence for `f(n)`.
* `EnumerativeCombinatorics.card_oneTwoTrees`: `f(n) = E_n`.
* `EnumerativeCombinatorics.natCard_flipClasses`: the flip classes correspond to the
  `(1,2)`-trees.
* `EnumerativeCombinatorics.natCard_flipClasses_eq_eulerNumber`: Proposition 1.6.2.

## Implementation notes

Forgetting left and right, an increasing binary tree on `[n]` becomes the increasing
`(1,2)`-tree given by its parent function `parentFun`. Flips do not change the parent-child
pairs (`treeEdges_flipAt`), every tree is flip equivalent to its canonical form `canonTree`
(`flipRel_canonTree`), and a canonical tree is determined by its parent function
(`eq_of_parentFun_eq`); every `(1,2)`-tree arises (`exists_isIncreasingBinaryTree`, attaching
the vertices one at a time). The recurrence for `f(n)` is the recurrence for the number of
canonical increasing trees (`two_mul_numCanonicalTrees_succ`), which split at the root.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012], Section 1.6.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The increasing `(1,2)`-trees on `[n]`: increasing trees in which every vertex has at most two
successors, with labels lowered by one (vertex `i + 2` has parent `p i + 1`). -/
@[enumerative_combinatorics "def_1_6_p56_one_two_tree"]
def oneTwoTrees (n : ℕ) : Finset (Fin (n - 1) → ℕ) :=
  (increasingTrees (n - 1)).filter fun p => ∀ v < n, (univ.filter fun i => p i = v).card ≤ 2

/-! ### Parent functions of increasing binary trees -/

/-- The edges `(p(i) + 1, i + 2)` of the increasing tree with parent function `p`, with labels
raised by one. -/
def parentEdges {m : ℕ} (p : Fin m → ℕ) : Finset (ℕ × ℕ) :=
  univ.image fun i => (p i + 1, i.val + 2)

/-- The edges of `parentEdges p` are the pairs `(p(i) + 1, i + 2)`. -/
lemma mem_parentEdges {m : ℕ} {p : Fin m → ℕ} {e : ℕ × ℕ} :
    e ∈ parentEdges p ↔ ∃ i : Fin m, (p i + 1, i.val + 2) = e := by
  simp [parentEdges]

/-- The parent of `y` in a set of edges (the sum of the first coordinates of the edges into
`y`, which is the parent when there is exactly one). -/
def parentLabel (E : Finset (ℕ × ℕ)) (y : ℕ) : ℕ := ∑ e ∈ E.filter (·.2 = y), e.1

/-- If `x` is the only vertex with an edge `(x, y)` in `E`, then `x` is the parent of `y`. -/
lemma parentLabel_eq {E : Finset (ℕ × ℕ)} {x y : ℕ} (h : ∀ x', (x', y) ∈ E ↔ x' = x) :
    parentLabel E y = x := by
  have : E.filter (·.2 = y) = {(x, y)} := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨(h a).mp h1, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨(h a).mpr rfl, rfl⟩
  simp [parentLabel, this]

/-- The parent function of a binary tree on `[n]`, in the format of `oneTwoTrees n`: the parent
of the vertex `i + 2`, lowered by one. -/
def parentFun (n : ℕ) (t : BinaryTree ℕ) : Fin (n - 1) → ℕ :=
  fun i => parentLabel (treeEdges t) (i.val + 2) - 1

/-- A binary tree whose parent-child pairs are the edges of `p` has parent function `p`. -/
lemma parentFun_eq_of_treeEdges_eq {n : ℕ} {t : BinaryTree ℕ} {p : Fin (n - 1) → ℕ}
    (h : treeEdges t = parentEdges p) : parentFun n t = p := by
  funext i
  simp only [parentFun, h]
  rw [parentLabel_eq (x := p i + 1)]
  · simp
  intro x'
  rw [mem_parentEdges]
  refine ⟨fun ⟨j, hj⟩ => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at hj
    obtain rfl : j = i := Fin.ext (by omega)
    omega
  · rintro rfl
    exact ⟨i, rfl⟩

/-- A binary tree is an increasing binary tree on `[n]` if and only if it is increasing and its
labels are distinct and are exactly `1, …, n`. -/
lemma isIncreasingBinaryTree_iff {n : ℕ} {t : BinaryTree ℕ} :
    IsIncreasingBinaryTree n t ↔
      IsIncreasing t ∧ (symmOrder t).Nodup ∧ ∀ x, x ∈ symmOrder t ↔ 1 ≤ x ∧ x ≤ n := by
  have hr : ∀ x, x ∈ List.range' 1 n ↔ 1 ≤ x ∧ x ≤ n := fun x => by
    rw [List.mem_range'_1]
    omega
  unfold IsIncreasingBinaryTree
  constructor
  · rintro ⟨hp, hi⟩
    exact ⟨hi, hp.nodup_iff.mpr List.nodup_range', fun x => by rw [hp.mem_iff, hr]⟩
  · rintro ⟨hi, hd, hm⟩
    exact ⟨(List.perm_ext_iff_of_nodup hd List.nodup_range').mpr fun x => by rw [hm, hr], hi⟩

/-- The labels of an increasing binary tree on `[n]` are distinct. -/
lemma nodup_of_isIncreasingBinaryTree {n : ℕ} {t : BinaryTree ℕ}
    (h : IsIncreasingBinaryTree n t) : (symmOrder t).Nodup :=
  h.1.nodup_iff.mpr List.nodup_range'

/-- An increasing binary tree on `[n]` has `n` vertices. -/
lemma length_symmOrder_of_isIncreasingBinaryTree {n : ℕ} {t : BinaryTree ℕ}
    (h : IsIncreasingBinaryTree n t) : (symmOrder t).length = n := by
  rw [h.1.length_eq, List.length_range']

/-- For `n ≥ 1`, an increasing binary tree on `[n]` is nonempty with root `1`. -/
lemma rootLabel_eq_one {n : ℕ} (hn : 1 ≤ n) {t : BinaryTree ℕ} (h : IsIncreasingBinaryTree n t) :
    t ≠ .nil ∧ rootLabel t = 1 := by
  obtain ⟨hinc, -, hmem⟩ := isIncreasingBinaryTree_iff.mp h
  have h1 : 1 ∈ symmOrder t := (hmem 1).mpr ⟨le_rfl, hn⟩
  have hne : t ≠ .nil := by
    rintro rfl
    simp [symmOrder] at h1
  exact ⟨hne, le_antisymm (rootLabel_le hinc h1) ((hmem _).mp (rootLabel_mem hne)).1⟩

/-- An increasing binary tree on `[n]` has the edges of its parent function. -/
lemma treeEdges_eq_parentEdges {n : ℕ} (hn : 1 ≤ n) {t : BinaryTree ℕ}
    (h : IsIncreasingBinaryTree n t) : treeEdges t = parentEdges (parentFun n t) := by
  obtain ⟨-, hnd, hmem⟩ := isIncreasingBinaryTree_iff.mp h
  have hroot := (rootLabel_eq_one hn h).2
  have key : ∀ x y, (x, y) ∈ treeEdges t → parentLabel (treeEdges t) y = x :=
    fun x y hxy => parentLabel_eq fun x' =>
      ⟨fun h' => eq_of_mem_treeEdges hnd h' hxy, by rintro rfl; exact hxy⟩
  ext ⟨x, y⟩
  rw [mem_parentEdges]
  constructor
  · intro hxy
    have hy := (hmem y).mp (mem_of_mem_treeEdges hxy).2
    have hx := (hmem x).mp (mem_of_mem_treeEdges hxy).1
    have hy1 : y ≠ 1 := hroot ▸ snd_ne_rootLabel hnd hxy
    refine ⟨⟨y - 2, by omega⟩, ?_⟩
    simp only [parentFun, Prod.mk.injEq]
    rw [show y - 2 + 2 = y by omega, key x y hxy]
    omega
  · rintro ⟨i, hi⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
    have hy : i.val + 2 ∈ symmOrder t := (hmem _).mpr ⟨by omega, by omega⟩
    obtain ⟨x, hx⟩ := exists_mem_treeEdges hnd hy (by rw [hroot]; omega)
    have hx1 := ((hmem x).mp (mem_of_mem_treeEdges hx).1).1
    rwa [parentFun, key x _ hx, Nat.sub_add_cancel hx1]

/-- `p` is an increasing `(1,2)`-tree on `[m + 1]` if and only if `p i ≤ i` for every `i` and
every vertex `v ≤ m` has at most two successors. -/
lemma mem_oneTwoTrees_succ {m : ℕ} {p : Fin m → ℕ} :
    p ∈ oneTwoTrees (m + 1) ↔
      (∀ i, p i ≤ i) ∧ ∀ v < m + 1, (univ.filter fun i => p i = v).card ≤ 2 := by
  simp [oneTwoTrees, increasingTrees, Fintype.mem_piFinset]

/-- The parent function of an increasing binary tree on `[n]` is an increasing `(1,2)`-tree. -/
lemma parentFun_mem_oneTwoTrees {n : ℕ} (hn : 1 ≤ n) {t : BinaryTree ℕ}
    (h : IsIncreasingBinaryTree n t) : parentFun n t ∈ oneTwoTrees n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hE := treeEdges_eq_parentEdges hn h
  have hedge : ∀ i, (parentFun (m + 1) t i + 1, i.val + 2) ∈ treeEdges t :=
    fun i => hE ▸ mem_parentEdges.mpr ⟨i, rfl⟩
  obtain ⟨hinc, hnd, -⟩ := isIncreasingBinaryTree_iff.mp h
  rw [mem_oneTwoTrees_succ]
  refine ⟨fun i => ?_, fun v _ => ?_⟩
  · have := lt_of_mem_treeEdges hinc (hedge i)
    simp only at this
    omega
  · calc (univ.filter fun i => parentFun (m + 1) t i = v).card
        ≤ (children (treeEdges t) (v + 1)).card := by
          refine card_le_card_of_injOn (fun i => i.val + 2) (fun i hi => ?_) ?_
          · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
            simp only [mem_coe, mem_children]
            rw [← hi]
            exact hedge i
          · intro i _ j _ hij
            exact Fin.ext (by simpa using hij)
      _ ≤ 2 := card_children_le_two hnd _

/-- The number of `i : Fin (k + 1)` with `p i = c` is the number of such `i < k`, plus one if
`p k = c`. -/
lemma card_filter_castSucc {k : ℕ} (p : Fin (k + 1) → ℕ) (c : ℕ) :
    (univ.filter fun i => p i = c).card =
      (univ.filter fun i : Fin k => p i.castSucc = c).card +
        if p (Fin.last k) = c then 1 else 0 := by
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]

/-- Every increasing `(1,2)`-tree on `[m + 1]` is the parent function of an increasing binary
tree on `[m + 1]`. -/
lemma exists_isIncreasingBinaryTree {m : ℕ} {p : Fin m → ℕ} (hp : p ∈ oneTwoTrees (m + 1)) :
    ∃ t, IsIncreasingBinaryTree (m + 1) t ∧ treeEdges t = parentEdges p := by
  induction m with
  | zero =>
    refine ⟨.node 1 .nil .nil, ⟨by simp [symmOrder],
      ⟨by simp [symmOrder], by simp [symmOrder], trivial, trivial⟩⟩, ?_⟩
    ext e
    simp [mem_parentEdges, treeEdges, edgeTo]
  | succ k ih =>
    obtain ⟨hle, hcard⟩ := mem_oneTwoTrees_succ.mp hp
    set p' : Fin k → ℕ := fun i => p i.castSucc with hp'
    have hp'mem : p' ∈ oneTwoTrees (k + 1) := by
      rw [mem_oneTwoTrees_succ]
      refine ⟨fun i => hle i.castSucc, fun v hv => ?_⟩
      simp only [hp']
      have := card_filter_castSucc p v
      have := hcard v (by omega)
      omega
    obtain ⟨t', ht', hE'⟩ := ih hp'mem
    obtain ⟨hinc, hnd, hmem⟩ := isIncreasingBinaryTree_iff.mp ht'
    set v := p (Fin.last k) + 1 with hv
    have hlast : p (Fin.last k) ≤ k := by simpa using hle (Fin.last k)
    have hvmem : v ∈ symmOrder t' := (hmem v).mpr ⟨by omega, by omega⟩
    have hch : (children (treeEdges t') v).card ≤ 1 := by
      have hsub : children (treeEdges t') v ⊆
          (univ.filter fun i : Fin k => p i.castSucc = p (Fin.last k)).image (·.val + 2) := by
        intro w hw
        rw [mem_children, hE', mem_parentEdges] at hw
        obtain ⟨i, hi⟩ := hw
        simp only [Prod.mk.injEq] at hi
        have hi1 : p i.castSucc + 1 = v := hi.1
        exact mem_image.mpr ⟨i, by simp only [mem_filter, mem_univ, true_and]; omega, hi.2⟩
      have h1 := card_filter_castSucc p (p (Fin.last k))
      have h2 := hcard (p (Fin.last k)) (by omega)
      have h3 := card_image_le (s := univ.filter fun i : Fin k => p i.castSucc = p (Fin.last k))
        (f := (·.val + 2))
      have h4 := card_le_card hsub
      simp only [if_true] at h1
      omega
    obtain ⟨hperm, hedges⟩ := addLeaf_spec (b := k + 2) hnd hvmem hch
    refine ⟨addLeaf v (k + 2) t', isIncreasingBinaryTree_iff.mpr ⟨?_, ?_, fun x => ?_⟩, ?_⟩
    · exact isIncreasing_addLeaf hinc fun y hy => by have := (hmem y).mp hy; omega
    · refine hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => ?_, hnd⟩)
      have := (hmem _).mp h
      omega
    · rw [hperm.mem_iff, List.mem_cons, hmem]
      omega
    · rw [hedges, hE']
      ext e
      rw [mem_insert, mem_parentEdges, mem_parentEdges, Fin.exists_fin_succ']
      simp only [hp', Fin.val_castSucc, Fin.val_last]
      rw [or_comm, eq_comm]

/-- Two canonical increasing binary trees on `[n]` with the same parent function are equal. -/
lemma eq_of_parentFun_eq {n : ℕ} (hn : 1 ≤ n) {s t : BinaryTree ℕ}
    (hs : IsIncreasingBinaryTree n s) (ht : IsIncreasingBinaryTree n t)
    (hcs : IsCanonical s) (hct : IsCanonical t) (h : parentFun n s = parentFun n t) : s = t := by
  have hs' := rootLabel_eq_one hn hs
  have ht' := rootLabel_eq_one hn ht
  calc s = buildTree (treeEdges s) n (rootLabel s) :=
        (buildTree_treeEdges (nodup_of_isIncreasingBinaryTree hs) hcs hs'.1
          (length_symmOrder_of_isIncreasingBinaryTree hs).le).symm
    _ = buildTree (treeEdges t) n (rootLabel t) := by
        rw [treeEdges_eq_parentEdges hn hs, treeEdges_eq_parentEdges hn ht, h, hs'.2, ht'.2]
    _ = t := buildTree_treeEdges (nodup_of_isIncreasingBinaryTree ht) hct ht'.1
        (length_symmOrder_of_isIncreasingBinaryTree ht).le

/-- The canonical form of an increasing binary tree on `[n]` is an increasing binary tree on
`[n]`. -/
lemma isIncreasingBinaryTree_canonTree {n : ℕ} {t : BinaryTree ℕ}
    (h : IsIncreasingBinaryTree n t) : IsIncreasingBinaryTree n (canonTree t) :=
  ⟨(perm_symmOrder_canonTree t).trans h.1, isIncreasing_canonTree h.2⟩

/-- A canonical increasing tree on `Icc 1 n` is the same as a canonical increasing binary tree on
`[n]`. -/
lemma isCanonicalTreeOn_Icc_iff {n : ℕ} {t : BinaryTree ℕ} :
    IsCanonicalTreeOn (Icc 1 n) t ↔ IsIncreasingBinaryTree n t ∧ IsCanonical t := by
  rw [isIncreasingBinaryTree_iff]
  constructor
  · rintro ⟨hi, hc, hd, hf⟩
    refine ⟨⟨hi, hd, fun x => ?_⟩, hc⟩
    rw [← List.mem_toFinset, hf, mem_Icc]
  · rintro ⟨⟨hi, hd, hm⟩, hc⟩
    refine ⟨hi, hc, hd, ?_⟩
    ext x
    rw [List.mem_toFinset, hm, mem_Icc]

/-- The increasing `(1,2)`-trees on `[n]` correspond to the canonical increasing binary trees on
`[n]`. -/
lemma card_oneTwoTrees_eq_numCanonicalTrees {n : ℕ} (hn : 1 ≤ n) :
    (oneTwoTrees n).card = numCanonicalTrees n := by
  symm
  refine card_bij (fun t _ => parentFun n t) (fun t ht => ?_) (fun s hs t ht hst => ?_)
    (fun p hp => ?_)
  · exact parentFun_mem_oneTwoTrees hn (isCanonicalTreeOn_Icc_iff.mp
      (mem_canonicalTrees.mp ht)).1
  · have hs' := isCanonicalTreeOn_Icc_iff.mp (mem_canonicalTrees.mp hs)
    have ht' := isCanonicalTreeOn_Icc_iff.mp (mem_canonicalTrees.mp ht)
    exact eq_of_parentFun_eq hn hs'.1 ht'.1 hs'.2 ht'.2 hst
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, ht, hE⟩ := exists_isIncreasingBinaryTree hp
    refine ⟨canonTree t, mem_canonicalTrees.mpr (isCanonicalTreeOn_Icc_iff.mpr
      ⟨isIncreasingBinaryTree_canonTree ht,
        isCanonical_canonTree (nodup_of_isIncreasingBinaryTree ht)⟩), ?_⟩
    exact parentFun_eq_of_treeEdges_eq ((treeEdges_canonTree t).trans hE)

/-- `2 f(n + 1) = 2 f(n) + ∑_{k=1}^{n-1} (n choose k) f(k) f(n - k)` for
`n ≥ 1`, where `f(n)` counts the increasing `(1,2)`-trees on `[n]`. -/
@[enumerative_combinatorics "lem_1_6_p57_one_two_recurrence"]
theorem two_mul_card_oneTwoTrees_succ {n : ℕ} (hn : 1 ≤ n) :
    2 * (oneTwoTrees (n + 1)).card = 2 * (oneTwoTrees n).card +
      ∑ k ∈ Ioo 0 n, n.choose k * (oneTwoTrees k).card * (oneTwoTrees (n - k)).card := by
  rw [card_oneTwoTrees_eq_numCanonicalTrees (n := n + 1) (by omega),
    card_oneTwoTrees_eq_numCanonicalTrees hn, two_mul_numCanonicalTrees_succ hn]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_Ioo] at hk
  rw [card_oneTwoTrees_eq_numCanonicalTrees (n := k) (by omega),
    card_oneTwoTrees_eq_numCanonicalTrees (n := n - k) (by omega)]

/-- Equation (1.55) with the terms `k = 0` and `k = n` separated:
`2 E_{n+1} = 2 E_n + ∑_{k=1}^{n-1} (n choose k) E_k E_{n-k}` for `n ≥ 1`. -/
lemma two_mul_eulerNumber_succ_eq_sum_Ioo {n : ℕ} (hn : 1 ≤ n) :
    2 * eulerNumber (n + 1) = 2 * eulerNumber n +
      ∑ k ∈ Ioo 0 n, n.choose k * eulerNumber k * eulerNumber (n - k) := by
  rw [two_mul_eulerNumber_succ hn]
  have hr : range (n + 1) = insert 0 (insert n (Ioo 0 n)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioo]
    omega
  rw [hr, sum_insert (by simp only [mem_insert, mem_Ioo]; omega),
    sum_insert (by simp only [mem_Ioo]; omega)]
  simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, Nat.sub_self, eulerNumber_zero]
  ring

/-- The increasing `(1,2)`-trees on `[n]` are counted by the Euler number `E_n`. -/
@[enumerative_combinatorics "lem_1_6_p57_one_two_euler"]
theorem card_oneTwoTrees {n : ℕ} (hn : 1 ≤ n) : (oneTwoTrees n).card = eulerNumber n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h2
    · rw [eulerNumber_one]
      decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 1 ≤ m := by omega
      have h := two_mul_card_oneTwoTrees_succ hm
      have hsum : ∑ k ∈ Ioo 0 m, m.choose k * (oneTwoTrees k).card * (oneTwoTrees (m - k)).card =
          ∑ k ∈ Ioo 0 m, m.choose k * eulerNumber k * eulerNumber (m - k) :=
        sum_congr rfl fun k hk => by
          simp only [mem_Ioo] at hk
          rw [ih k (by omega) (by omega), ih (m - k) (by omega) (by omega)]
      have h' := two_mul_eulerNumber_succ_eq_sum_Ioo hm
      have hm' := ih m (by omega) hm
      omega

/-! ### Flips -/

/-- Flipping a node at `a` swaps its subtrees if its label is `a`, and otherwise flips both
subtrees at `a`. -/
lemma flipAt_node (a b : ℕ) (l r : BinaryTree ℕ) :
    flipAt a (.node b l r) = if b = a then .node b r l else .node b (flipAt a l) (flipAt a r) :=
  rfl

/-- A flip does not change the edge from `b` to the root of a tree. -/
lemma edgeTo_flipAt (a b : ℕ) (t : BinaryTree ℕ) : edgeTo b (flipAt a t) = edgeTo b t := by
  cases t with
  | nil => rfl
  | node c l r =>
    rw [flipAt_node]
    split_ifs <;> rfl

/-- A flip does not change the parent-child pairs. -/
lemma treeEdges_flipAt (a : ℕ) (t : BinaryTree ℕ) : treeEdges (flipAt a t) = treeEdges t := by
  induction t with
  | nil => rfl
  | node b l r ihl ihr =>
    rw [flipAt_node]
    split_ifs
    · rw [treeEdges_node, treeEdges_node]
      ext e
      simp only [mem_union]
      tauto
    · rw [treeEdges_node, treeEdges_node, ihl, ihr, edgeTo_flipAt, edgeTo_flipAt]

/-- A flip permutes the labels of a tree. -/
lemma perm_symmOrder_flipAt (a : ℕ) (t : BinaryTree ℕ) :
    (symmOrder (flipAt a t)).Perm (symmOrder t) := by
  induction t with
  | nil => exact List.Perm.refl _
  | node b l r ihl ihr =>
    rw [flipAt_node]
    split_ifs
    · simp only [symmOrder]
      exact List.perm_middle.trans
        ((List.perm_append_comm.cons b).trans List.perm_middle.symm)
    · exact ihl.append (ihr.cons b)

/-- Flipping at a label that does not occur in a tree leaves the tree unchanged. -/
lemma flipAt_of_notMem {a : ℕ} {t : BinaryTree ℕ} (ha : a ∉ symmOrder t) : flipAt a t = t := by
  induction t with
  | nil => rfl
  | node b l r ihl ihr =>
    simp only [symmOrder, List.mem_append, List.mem_cons, not_or] at ha
    rw [flipAt_node, if_neg (Ne.symm ha.2.1), ihl ha.1, ihr ha.2.2]

/-- A flip of an increasing tree is increasing. -/
lemma isIncreasing_flipAt (a : ℕ) {t : BinaryTree ℕ} (ht : IsIncreasing t) :
    IsIncreasing (flipAt a t) := by
  induction t with
  | nil => trivial
  | node b l r ihl ihr =>
    obtain ⟨hbl, hbr, hl, hr⟩ := ht
    rw [flipAt_node]
    split_ifs
    · exact ⟨hbr, hbl, hr, hl⟩
    · exact ⟨fun x hx => hbl x ((perm_symmOrder_flipAt a l).mem_iff.mp hx),
        fun x hx => hbr x ((perm_symmOrder_flipAt a r).mem_iff.mp hx), ihl hl, ihr hr⟩

/-- A flip of an increasing binary tree on `[n]` is an increasing binary tree on `[n]`. -/
lemma isIncreasingBinaryTree_flipAt (a : ℕ) {n : ℕ} {t : BinaryTree ℕ}
    (ht : IsIncreasingBinaryTree n t) : IsIncreasingBinaryTree n (flipAt a t) :=
  ⟨(perm_symmOrder_flipAt a t).trans ht.1, isIncreasing_flipAt a ht.2⟩

/-- Two binary trees are flip related if a sequence of flips takes the first to the second. -/
def FlipRel : BinaryTree ℕ → BinaryTree ℕ → Prop :=
  Relation.ReflTransGen fun s t => ∃ a, t = flipAt a s

/-- Flip related trees have the same labels, up to permutation. -/
lemma FlipRel.perm {s t : BinaryTree ℕ} (h : FlipRel s t) : (symmOrder t).Perm (symmOrder s) := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ hcd ih =>
    obtain ⟨a, rfl⟩ := hcd
    exact (perm_symmOrder_flipAt a _).trans ih

/-- Flips inside the left subtree are flips of the whole tree. -/
lemma FlipRel.node_left {a : ℕ} {s s' u : BinaryTree ℕ} (h : FlipRel s s')
    (ha : a ∉ symmOrder s) (hu : ∀ x ∈ symmOrder s, x ∉ symmOrder u) :
    FlipRel (.node a s u) (.node a s' u) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d hsc hcd ih =>
    obtain ⟨b, rfl⟩ := hcd
    have hc := FlipRel.perm hsc
    by_cases hb : b ∈ symmOrder c
    · refine ih.tail ⟨b, ?_⟩
      have hba : b ≠ a := fun h => ha (hc.mem_iff.mp (h ▸ hb))
      have hbu : b ∉ symmOrder u := hu b (hc.mem_iff.mp hb)
      rw [flipAt_node, if_neg (Ne.symm hba), flipAt_of_notMem hbu]
    · rwa [flipAt_of_notMem hb]

/-- Flips inside the right subtree are flips of the whole tree. -/
lemma FlipRel.node_right {a : ℕ} {s s' u : BinaryTree ℕ} (h : FlipRel s s')
    (ha : a ∉ symmOrder s) (hu : ∀ x ∈ symmOrder s, x ∉ symmOrder u) :
    FlipRel (.node a u s) (.node a u s') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d hsc hcd ih =>
    obtain ⟨b, rfl⟩ := hcd
    have hc := FlipRel.perm hsc
    by_cases hb : b ∈ symmOrder c
    · refine ih.tail ⟨b, ?_⟩
      have hba : b ≠ a := fun h => ha (hc.mem_iff.mp (h ▸ hb))
      have hbu : b ∉ symmOrder u := hu b (hc.mem_iff.mp hb)
      rw [flipAt_node, if_neg (Ne.symm hba), flipAt_of_notMem hbu]
    · rwa [flipAt_of_notMem hb]

/-- A binary tree with distinct labels is flip related to its canonical form. -/
lemma flipRel_canonTree {t : BinaryTree ℕ} (hd : (symmOrder t).Nodup) :
    FlipRel t (canonTree t) := by
  induction t with
  | nil => exact Relation.ReflTransGen.refl
  | node a l r ihl ihr =>
    obtain ⟨hdl, hdr, hal, har, hlr⟩ := nodup_node_iff.mp hd
    have h1 : FlipRel (.node a l r) (.node a (canonTree l) r) := (ihl hdl).node_left hal hlr
    have h2 : FlipRel (.node a (canonTree l) r) (.node a (canonTree l) (canonTree r)) :=
      (ihr hdr).node_right har fun x hx hx' => hlr x (mem_symmOrder_canonTree.mp hx') hx
    simp only [canonTree]
    split_ifs
    · exact h1.trans h2
    · exact (h1.trans h2).tail ⟨a, by rw [flipAt_node, if_pos rfl]⟩

/-- Flip related increasing binary trees lie in the same flip class. -/
lemma exists_quot_mk_eq_of_flipRel {n : ℕ} (s : {t : BinaryTree ℕ // IsIncreasingBinaryTree n t})
    {t : BinaryTree ℕ} (h : FlipRel s.1 t) :
    ∃ ht : IsIncreasingBinaryTree n t, (Quot.mk _ s : FlipClasses n) = Quot.mk _ ⟨t, ht⟩ := by
  induction h with
  | refl => exact ⟨s.2, rfl⟩
  | tail _ hcd ih =>
    obtain ⟨b, rfl⟩ := hcd
    obtain ⟨hc, heq⟩ := ih
    exact ⟨isIncreasingBinaryTree_flipAt b hc, heq.trans (Quot.sound ⟨b, rfl⟩)⟩

/-- A tree and its canonical form have the same parent function. -/
lemma parentFun_canonTree (n : ℕ) (t : BinaryTree ℕ) :
    parentFun n (canonTree t) = parentFun n t := by
  unfold parentFun
  rw [treeEdges_canonTree]

/-- A flip does not change the parent function. -/
lemma parentFun_flipAt (n a : ℕ) (t : BinaryTree ℕ) :
    parentFun n (flipAt a t) = parentFun n t := by
  unfold parentFun
  rw [treeEdges_flipAt]

/-- Increasing binary trees on `[n]` with the same parent function are flip equivalent. -/
lemma quot_mk_eq_of_parentFun_eq {n : ℕ} (hn : 1 ≤ n)
    {s t : {t : BinaryTree ℕ // IsIncreasingBinaryTree n t}}
    (h : parentFun n s.1 = parentFun n t.1) : (Quot.mk _ s : FlipClasses n) = Quot.mk _ t := by
  have hds := nodup_of_isIncreasingBinaryTree s.2
  have hdt := nodup_of_isIncreasingBinaryTree t.2
  have heq : canonTree s.1 = canonTree t.1 :=
    eq_of_parentFun_eq hn (isIncreasingBinaryTree_canonTree s.2)
      (isIncreasingBinaryTree_canonTree t.2) (isCanonical_canonTree hds)
      (isCanonical_canonTree hdt) (by rw [parentFun_canonTree, parentFun_canonTree, h])
  obtain ⟨_, h1⟩ := exists_quot_mk_eq_of_flipRel s (flipRel_canonTree hds)
  obtain ⟨_, h2⟩ := exists_quot_mk_eq_of_flipRel t (flipRel_canonTree hdt)
  exact h1.trans ((congrArg (Quot.mk _) (Subtype.ext heq)).trans h2.symm)

/-- There are as many flip-equivalence classes of increasing binary trees on `[n]` as increasing
`(1,2)`-trees on `[n]`. -/
@[enumerative_combinatorics "lem_1_6_p56_flip_classes_card"]
theorem natCard_flipClasses {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (FlipClasses n) = (oneTwoTrees n).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let Φ : FlipClasses (m + 1) → oneTwoTrees (m + 1) :=
    Quot.lift (fun s => ⟨parentFun (m + 1) s.1, parentFun_mem_oneTwoTrees hn s.2⟩)
      (fun s t ⟨a, h⟩ => Subtype.ext (show parentFun (m + 1) s.1 = parentFun (m + 1) t.1 by
        rw [h, parentFun_flipAt]))
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun x y hxy => ?_, fun ⟨p, hp⟩ => ?_⟩
    · induction x using Quot.ind
      induction y using Quot.ind
      exact quot_mk_eq_of_parentFun_eq hn (congrArg Subtype.val hxy)
    · obtain ⟨t, ht, hE⟩ := exists_isIncreasingBinaryTree hp
      exact ⟨Quot.mk _ ⟨t, ht⟩, Subtype.ext (parentFun_eq_of_treeEdges_eq hE)⟩
  rw [Nat.card_eq_of_bijective Φ hΦ, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Proposition 1.6.2: the flip-equivalence classes of increasing binary trees on `[n]` are counted
by the Euler number `E_n`. -/
@[enumerative_combinatorics "prop_1_6_2"]
theorem natCard_flipClasses_eq_eulerNumber {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (FlipClasses n) = eulerNumber n := by
  rw [natCard_flipClasses hn, card_oneTwoTrees hn]

end EnumerativeCombinatorics
