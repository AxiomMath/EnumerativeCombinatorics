/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic
public import EnumerativeCombinatorics.Tree.SBracketing
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# Catalan numbers (p. 172 and Corollary 6.2.3(i)-(v))

Results of Section 6.2 of Stanley, *Enumerative Combinatorics* Vol. 2 (pp. 172-173). The Catalan
number `C_n` is Mathlib's `catalan n`.

* Plane binary trees: Mathlib's binary trees `BinaryTree Unit` with `n` internal nodes become
  plane `{2}`-trees with `2n + 1` vertices and `n + 1` endpoints by giving every leaf a vertex of
  its own (`treeToPlaneTree`), and this map is a bijection onto the plane `{2}`-trees.
* Ballot sequences, Dyck paths and paths below the diagonal: each class is the image of Mathlib's
  Dyck words of semilength `n` under the letter-by-letter substitution `U ↦ a`, `D ↦ b` for
  suitable distinct steps `a ≠ b` (`bijOn_map_dyckWord`).
* Binary bracketings: a binary tree `t` is sent to `x` if it is a leaf and to `(W₁ W₂)` if it has
  subtrees with bracketings `W₁, W₂` (`binaryTreeToBracketing`); this is a bijection from the
  binary trees with `n` internal nodes onto the `{2}`-bracketings with `n + 1` letters `x`, and
  the former are counted by `BinaryTree.treesOfNumNodesEq_card_eq_catalan`.

## Main results

* `ncard_setOf_isSTree_two`, `sTrees_two_eq`: there are `C_n` plane `{2}`-trees with `2n + 1`
  vertices, and every such tree has `n + 1` endpoints;
* `catalan_eq_choose_div`: `C_n = C(2n + 1, n)/(2n + 1) = C(2n, n)/(n + 1)`;
* `numSTrees_two_catalan`: Corollary 6.2.3(i), plane binary trees;
* `ncard_ballotSeqs`: Corollary 6.2.3(ii), ballot sequences;
* `ncard_binaryBracketings`: Corollary 6.2.3(iii), parenthesizations;
* `exists_bijOn_dyckWord_dyckPaths`: Mathlib's Dyck words are the Dyck paths;
* `ncard_dyckPaths`: Corollary 6.2.3(iv), Dyck paths;
* `ncard_lowerDiagPaths`: Corollary 6.2.3(v), paths below the diagonal.

## Implementation notes

Corollary 6.2.3(i) is proved by the bijection with `BinaryTree Unit` and Mathlib's
`BinaryTree.treesOfNumNodesEq_card_eq_catalan`, rather than by Proposition 6.2.2 with `k = 2`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Section 6.2
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- The plane tree of a binary tree: a leaf `nil` is an endpoint, and `node () l r` is a vertex
with the two subtrees of `l` and `r`. -/
def treeToPlaneTree : BinaryTree Unit → PlaneTree
  | .nil => .node []
  | .node _ l r => .node [treeToPlaneTree l, treeToPlaneTree r]

/-- The binary tree of a plane tree, inverse to `treeToPlaneTree` on plane `{2}`-trees: a vertex
with exactly two subtrees is an internal node, and every other vertex is a leaf. -/
def planeTreeToTree : PlaneTree → BinaryTree Unit
  | .node [a, b] => .node () (planeTreeToTree a) (planeTreeToTree b)
  | .node _ => .nil

/-- The plane tree of a binary tree with `n` internal nodes has `2n + 1` vertices. -/
theorem numVertices_treeToPlaneTree (t : BinaryTree Unit) :
    (treeToPlaneTree t).numVertices = 2 * t.numNodes + 1 := by
  induction t with
  | nil => simp [treeToPlaneTree, PlaneTree.numVertices, PlaneTree.forestNumVertices]
  | node _ l r ihl ihr =>
    simp only [treeToPlaneTree, PlaneTree.numVertices, PlaneTree.forestNumVertices,
      BinaryTree.numNodes] at ihl ihr ⊢
    omega

/-- The plane tree of a binary tree with `n` internal nodes has `n + 1` vertices with no
subtrees, `n` vertices with two subtrees, and no other vertices. -/
theorem typeCount_treeToPlaneTree (t : BinaryTree Unit) (i : ℕ) :
    (treeToPlaneTree t).typeCount i =
      if i = 0 then t.numNodes + 1 else if i = 2 then t.numNodes else 0 := by
  induction t with
  | nil =>
    simp only [treeToPlaneTree, PlaneTree.typeCount, PlaneTree.forestTypeCount, List.length_nil,
      BinaryTree.numNodes]
    split_ifs <;> omega
  | node _ l r ihl ihr =>
    simp only [treeToPlaneTree, PlaneTree.typeCount, PlaneTree.forestTypeCount,
      List.length_cons, List.length_nil, BinaryTree.numNodes] at ihl ihr ⊢
    rw [ihl, ihr]
    split_ifs <;> omega

/-- The plane tree of a binary tree is a plane `{2}`-tree. -/
theorem isSTree_treeToPlaneTree (t : BinaryTree Unit) : IsSTree {2} (treeToPlaneTree t) := by
  intro i hi hi2
  rw [typeCount_treeToPlaneTree]
  simp only [Set.mem_singleton_iff] at hi2
  simp [hi2, show i ≠ 0 by omega]

/-- `planeTreeToTree` is a left inverse of `treeToPlaneTree`. -/
theorem planeTreeToTree_treeToPlaneTree (t : BinaryTree Unit) :
    planeTreeToTree (treeToPlaneTree t) = t := by
  induction t with
  | nil => simp [treeToPlaneTree, planeTreeToTree]
  | node _ l r ihl ihr => simp [treeToPlaneTree, planeTreeToTree, ihl, ihr]

/-- `treeToPlaneTree` is injective. -/
theorem treeToPlaneTree_injective : Function.Injective treeToPlaneTree :=
  Function.LeftInverse.injective planeTreeToTree_treeToPlaneTree

/-- A subtree `τ` of `node ts` has at most as many vertices with `i` subtrees as `node ts`. -/
theorem typeCount_le_of_mem {ts : List PlaneTree} {τ : PlaneTree} (h : τ ∈ ts) (i : ℕ) :
    τ.typeCount i ≤ (PlaneTree.node ts).typeCount i := by
  have key : ∀ ts : List PlaneTree, τ ∈ ts → τ.typeCount i ≤ PlaneTree.forestTypeCount i ts := by
    intro ts h
    induction ts with
    | nil => simp at h
    | cons t ts ih =>
      simp only [PlaneTree.forestTypeCount]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega
  simp only [PlaneTree.typeCount]
  have := key ts h
  omega

/-- Each subtree of the root of a plane `S`-tree is a plane `S`-tree. -/
theorem isSTree_of_mem {S : Set ℕ} {ts : List PlaneTree} {τ : PlaneTree} (h : τ ∈ ts)
    (hS : IsSTree S (.node ts)) : IsSTree S τ := fun i hi hiS =>
  Nat.eq_zero_of_le_zero ((typeCount_le_of_mem h i).trans (hS i hi hiS).le)

/-- A plane `{2}`-tree has no vertex with a number of subtrees other than `0` and `2`. -/
theorem length_eq_zero_or_two {ts : List PlaneTree} (h : IsSTree {2} (.node ts)) :
    ts.length = 0 ∨ ts.length = 2 := by
  by_contra hne
  push Not at hne
  have h1 := h ts.length (Nat.one_le_iff_ne_zero.mpr hne.1) (by simpa using hne.2)
  simp [PlaneTree.typeCount] at h1

/-- `treeToPlaneTree` is a left inverse of `planeTreeToTree` on plane `{2}`-trees. -/
theorem treeToPlaneTree_planeTreeToTree :
    ∀ τ : PlaneTree, IsSTree {2} τ → treeToPlaneTree (planeTreeToTree τ) = τ
  | .node [], _ => by simp [planeTreeToTree, treeToPlaneTree]
  | .node [_], h => by simpa using length_eq_zero_or_two h
  | .node [a, b], h => by
    have ha := treeToPlaneTree_planeTreeToTree a (isSTree_of_mem (by simp) h)
    have hb := treeToPlaneTree_planeTreeToTree b (isSTree_of_mem (by simp) h)
    simp [planeTreeToTree, treeToPlaneTree, ha, hb]
  | .node (_ :: _ :: _ :: _), h => by simpa using length_eq_zero_or_two h

/-- The plane `{2}`-trees with `2n + 1` vertices are the images of the binary trees with `n`
internal nodes. -/
theorem setOf_isSTree_two_eq_image (n : ℕ) :
    {τ : PlaneTree | IsSTree {2} τ ∧ τ.numVertices = 2 * n + 1} =
      treeToPlaneTree '' (BinaryTree.treesOfNumNodesEq n : Set (BinaryTree Unit)) := by
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
    BinaryTree.mem_treesOfNumNodesEq]
  constructor
  · rintro ⟨hS, hn⟩
    refine ⟨planeTreeToTree τ, ?_, treeToPlaneTree_planeTreeToTree τ hS⟩
    have := numVertices_treeToPlaneTree (planeTreeToTree τ)
    rw [treeToPlaneTree_planeTreeToTree τ hS] at this
    omega
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨isSTree_treeToPlaneTree t, numVertices_treeToPlaneTree t⟩

/-- There are `C_n` plane `{2}`-trees with `2n + 1` vertices. -/
theorem ncard_setOf_isSTree_two (n : ℕ) :
    {τ : PlaneTree | IsSTree {2} τ ∧ τ.numVertices = 2 * n + 1}.ncard = catalan n := by
  rw [setOf_isSTree_two_eq_image, Set.ncard_image_of_injective _ treeToPlaneTree_injective,
    Set.ncard_coe_finset, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- Every plane `{2}`-tree with `2n + 1` vertices has `n + 1` endpoints. -/
theorem sTrees_two_eq (n : ℕ) :
    sTrees {2} (2 * n + 1) (n + 1) =
      {τ : PlaneTree | IsSTree {2} τ ∧ τ.numVertices = 2 * n + 1} := by
  ext τ
  simp only [sTrees, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hS, hn, -⟩
    exact ⟨hS, hn⟩
  · rintro ⟨hS, hn⟩
    refine ⟨hS, hn, ?_⟩
    rw [← treeToPlaneTree_planeTreeToTree τ hS] at hn ⊢
    rw [numVertices_treeToPlaneTree] at hn
    rw [typeCount_treeToPlaneTree, if_pos rfl]
    omega

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open DyckStep

/-- The sum of a word over `{U, D}` after the substitution `g`, by the letter counts. -/
theorem sum_map_dyckStep {M : Type*} [AddCommMonoid M] (g : DyckStep → M) (l : List DyckStep) :
    (l.map g).sum = l.count U • g U + l.count D • g D := by
  induction l with
  | nil => simp
  | cons s l ih =>
    cases s <;> simp [ih, add_smul] <;> abel

/-- A word over `{U, D}` has length `#U + #D`. -/
theorem length_eq_count_U_add_count_D (l : List DyckStep) :
    l.length = l.count U + l.count D := by
  induction l with
  | nil => simp
  | cons s l ih => cases s <;> simp [ih] <;> omega

/-- The substitution `U ↦ a`, `D ↦ b` (`a ≠ b`) is a bijection from the Dyck words of semilength
`n` onto a set `T` of words over `{a, b}` whose members `l.map g` are characterized by the Dyck
conditions on `l`. -/
theorem bijOn_map_dyckWord {β : Type*} (g : DyckStep → β) (hg : g U ≠ g D) (n : ℕ)
    (T : Set (List β)) (hT : ∀ l ∈ T, ∀ x ∈ l, x = g U ∨ x = g D)
    (hmem : ∀ l : List DyckStep, l.map g ∈ T ↔
      (l.count U = l.count D ∧ (∀ i, (l.take i).count D ≤ (l.take i).count U) ∧
        l.count U = n)) :
    Set.BijOn (fun w : DyckWord => (w : List DyckStep).map g) {w | w.semilength = n} T := by
  have ginj : Function.Injective g := by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h hg | exact absurd h.symm hg
  refine ⟨fun w hw => (hmem _).2 ⟨w.count_U_eq_count_D, w.count_D_le_count_U, hw⟩,
    fun w _ w' _ h => DyckWord.ext (List.map_injective_iff.2 ginj h), fun l hl => ?_⟩
  classical
  set l' := l.map fun x => if x = g U then U else D
  have hl' : l'.map g = l := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun x hx => ?_
    rcases hT l hl x hx with rfl | rfl
    · simp
    · simp [hg.symm]
  obtain ⟨h1, h2, h3⟩ := (hmem l').1 (hl'.symm ▸ hl)
  exact ⟨⟨l', h1, h2⟩, h3, hl'⟩

/-- The Dyck words of semilength `n` number `C_n`. -/
theorem ncard_semilength_eq (n : ℕ) : {w : DyckWord | w.semilength = n}.ncard = catalan n := by
  rw [← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_eq_fintype_card,
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-- The substitution `U ↦ 1`, `D ↦ -1`. -/
def stepSign : DyckStep → ℤ
  | U => 1
  | D => -1

/-- The signed sum of a word over `{U, D}` is `#U - #D`. -/
theorem sum_map_stepSign (l : List DyckStep) :
    (l.map stepSign).sum = (l.count U : ℤ) - l.count D := by
  rw [sum_map_dyckStep]
  simp [stepSign, sub_eq_add_neg]

/-- The image of `l` under `U ↦ 1`, `D ↦ -1` is a ballot sequence of length `2n` iff `l` has
equally many `U`s and `D`s, `n` of each, and no prefix has more `D`s than `U`s. -/
theorem map_stepSign_mem_ballotSeqs (n : ℕ) (l : List DyckStep) :
    l.map stepSign ∈ ballotSeqs n ↔
      (l.count U = l.count D ∧ (∀ i, (l.take i).count D ≤ (l.take i).count U) ∧
        l.count U = n) := by
  simp only [ballotSeqs, Set.mem_ofPred_eq, List.length_map, ← List.map_take, sum_map_stepSign,
    List.mem_map]
  have hlen := length_eq_count_U_add_count_D l
  have hstep : ∀ i ∈ l.map stepSign, i = 1 ∨ i = -1 := by
    intro i hi
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hi
    cases s <;> simp [stepSign]
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    refine ⟨by omega, fun i => ?_, by omega⟩
    have := h3 i
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, fun i hi => hstep i (List.mem_map.2 hi), fun i => ?_, by omega⟩
    have := h2 i
    omega

/-- The substitution `U ↦ (1, 1)`, `D ↦ (1, -1)`. -/
def dyckStepVec (s : DyckStep) : ℤ × ℤ := (1, stepSign s)

/-- The image of `l` under `U ↦ (1, 1)`, `D ↦ (1, -1)` is a Dyck path from `(0, 0)` to `(2n, 0)`
iff `l` has equally many `U`s and `D`s, `n` of each, and no prefix has more `D`s than `U`s. -/
theorem map_dyckStepVec_mem_dyckPaths (n : ℕ) (l : List DyckStep) :
    l.map dyckStepVec ∈ dyckPaths n ↔
      (l.count U = l.count D ∧ (∀ i, (l.take i).count D ≤ (l.take i).count U) ∧
        l.count U = n) := by
  have hsum : ∀ l' : List DyckStep, (l'.map dyckStepVec).sum =
      ((l'.count U : ℤ) + l'.count D, (l'.count U : ℤ) - l'.count D) := by
    intro l'
    rw [sum_map_dyckStep]
    ext <;> simp [dyckStepVec, stepSign, sub_eq_add_neg]
  simp only [dyckPaths, Set.mem_ofPred_eq, ← List.map_take, hsum, Prod.mk.injEq]
  have hstep : ∀ s ∈ l.map dyckStepVec, s = (1, 1) ∨ s = (1, -1) := by
    intro s hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    cases t <;> simp [dyckStepVec, stepSign]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3⟩
    refine ⟨by omega, fun i => ?_, by omega⟩
    have := h3 i
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hstep, ⟨by omega, by omega⟩, fun i => ?_⟩
    have := h2 i
    omega

/-- The substitution `U ↦ (1, 0)`, `D ↦ (0, 1)`. -/
def lowerDiagStep : DyckStep → ℤ × ℤ
  | U => (1, 0)
  | D => (0, 1)

/-- The image of `l` under `U ↦ (1, 0)`, `D ↦ (0, 1)` is a lattice path from `(0, 0)` to
`(n, n)` never passing above `y = x` iff `l` has equally many `U`s and `D`s, `n` of each, and no
prefix has more `D`s than `U`s. -/
theorem map_lowerDiagStep_mem (n : ℕ) (l : List DyckStep) :
    l.map lowerDiagStep ∈ {p : List (ℤ × ℤ) | (∀ s ∈ p, s = (1, 0) ∨ s = (0, 1)) ∧
      p.sum = ((n : ℤ), (n : ℤ)) ∧ ∀ j, (p.take j).sum.2 ≤ (p.take j).sum.1} ↔
      (l.count U = l.count D ∧ (∀ i, (l.take i).count D ≤ (l.take i).count U) ∧
        l.count U = n) := by
  have hsum : ∀ l' : List DyckStep, (l'.map lowerDiagStep).sum =
      ((l'.count U : ℤ), (l'.count D : ℤ)) := by
    intro l'
    rw [sum_map_dyckStep]
    ext <;> simp [lowerDiagStep]
  simp only [Set.mem_ofPred_eq, ← List.map_take, hsum, Prod.mk.injEq]
  have hstep : ∀ s ∈ l.map lowerDiagStep, s = (1, 0) ∨ s = (0, 1) := by
    intro s hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    cases t <;> simp [lowerDiagStep]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3⟩
    refine ⟨by omega, fun i => ?_, by omega⟩
    have := h3 i
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hstep, ⟨by omega, by omega⟩, fun i => ?_⟩
    have := h2 i
    omega

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- The bracketing of a binary tree: `x` for a leaf, `(W₁ W₂)` for a node with subtrees of
bracketings `W₁, W₂`. -/
def binaryTreeToBracketing : BinaryTree Unit → List BracketLetter
  | .nil => [.x]
  | .node _ l r => .lp :: (binaryTreeToBracketing l ++ binaryTreeToBracketing r) ++ [.rp]

/-- The bracketing of a binary tree is a `{2}`-bracketing. -/
theorem isSBracketing_binaryTreeToBracketing (t : BinaryTree Unit) :
    IsSBracketing {2} (binaryTreeToBracketing t) := by
  induction t with
  | nil => exact .letter
  | node _ l r ihl ihr =>
    simpa [binaryTreeToBracketing] using
      IsSBracketing.op (S := {2}) [binaryTreeToBracketing l, binaryTreeToBracketing r]
        (by simp) (by simp [ihl, ihr])

/-- The bracketing of a binary tree with `n` internal nodes has `n + 1` letters `x`. -/
theorem count_x_binaryTreeToBracketing (t : BinaryTree Unit) :
    (binaryTreeToBracketing t).count .x = t.numNodes + 1 := by
  induction t with
  | nil => simp [binaryTreeToBracketing]
  | node _ l r ihl ihr =>
    simp [binaryTreeToBracketing, BinaryTree.numNodes, ihl, ihr]
    omega

/-- Distinct binary trees have distinct bracketings. -/
theorem binaryTreeToBracketing_injective : Function.Injective binaryTreeToBracketing := by
  intro t
  induction t with
  | nil =>
    intro t' h
    cases t' with
    | nil => rfl
    | node _ _ _ => simp [binaryTreeToBracketing] at h
  | node _ l r ihl ihr =>
    intro t' h
    cases t' with
    | nil => simp [binaryTreeToBracketing] at h
    | node _ l' r' =>
      simp only [binaryTreeToBracketing, List.cons_append, List.cons.injEq,
        List.append_cancel_right_eq, true_and] at h
      have h' := IsSBracketing.eq_of_flatten_eq (S := {2})
        (ws := [binaryTreeToBracketing l, binaryTreeToBracketing r])
        (ws' := [binaryTreeToBracketing l', binaryTreeToBracketing r'])
        (by simp [isSBracketing_binaryTreeToBracketing])
        (by simp [isSBracketing_binaryTreeToBracketing]) (by simpa using h)
      simp only [List.cons.injEq, and_true] at h'
      rw [ihl h'.1, ihr h'.2]

/-- Every `{2}`-bracketing is the bracketing of some binary tree. -/
theorem exists_binaryTreeToBracketing_eq {w : List BracketLetter} (hw : IsSBracketing {2} w) :
    ∃ t, binaryTreeToBracketing t = w := by
  induction hw with
  | letter => exact ⟨.nil, rfl⟩
  | op ws hlen _ ih =>
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (Set.mem_singleton_iff.1 hlen)
    obtain ⟨ta, rfl⟩ := ih a (by simp)
    obtain ⟨tb, rfl⟩ := ih b (by simp)
    exact ⟨.node () ta tb, by simp [binaryTreeToBracketing]⟩

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- The Catalan numbers (p. 172): `C_n = (1/(2n + 1)) C(2n + 1, n) = (1/(n + 1)) C(2n, n)`. -/
@[enumerative_combinatorics "lem_6_2_p172_catalan_formula"]
theorem catalan_eq_choose_div (n : ℕ) :
    (catalan n : ℚ) = ((2 * n + 1).choose n : ℚ) / (2 * n + 1) ∧
      (catalan n : ℚ) = ((2 * n).choose n : ℚ) / (n + 1) := by
  have h1 : ((n + 1 : ℕ) : ℚ) * catalan n = (2 * n).choose n :=
    mod_cast succ_mul_catalan_eq_centralBinom n
  have h2 : ((2 * n + 1 : ℕ) : ℚ) * (2 * n).choose n = (2 * n + 1).choose n * (n + 1 : ℕ) := by
    have := Nat.add_one_mul_choose_eq (2 * n) n
    rw [Nat.choose_symm_half] at this
    exact_mod_cast this
  push_cast at h1 h2
  constructor
  · rw [eq_div_iff (by positivity)]
    apply mul_left_cancel₀ (show (n + 1 : ℚ) ≠ 0 by positivity)
    linear_combination (2 * (n : ℚ) + 1) * h1 + h2
  · rw [eq_div_iff (by positivity)]
    linear_combination h1

/-- Corollary 6.2.3(i): `C_n` counts the plane binary trees with `n + 1` endpoints, and also the
plane binary trees with `2n + 1` vertices. -/
@[enumerative_combinatorics "cor_6_2_3a"]
theorem numSTrees_two_catalan (n : ℕ) :
    numSTrees {2} (n + 1) (2 * n + 1) = catalan n ∧
      numSTreesOfVertices {2} (2 * n + 1) = catalan n :=
  ⟨by rw [numSTrees, sTrees_two_eq, ncard_setOf_isSTree_two],
    ncard_setOf_isSTree_two n⟩

/-- Corollary 6.2.3(ii): `C_n` counts the ballot sequences of length `2n`. -/
@[enumerative_combinatorics "cor_6_2_3b"]
theorem ncard_ballotSeqs (n : ℕ) : (ballotSeqs n).ncard = catalan n := by
  rw [← (bijOn_map_dyckWord stepSign (by decide) n (ballotSeqs n)
    (fun l hl => hl.2.1) (map_stepSign_mem_ballotSeqs n)).ncard_eq,
    ncard_semilength_eq]

/-- Corollary 6.2.3(iii): `C_n` counts the ways to parenthesize a string of length `n + 1` subject
to a nonassociative binary operation. -/
@[enumerative_combinatorics "cor_6_2_3c"]
theorem ncard_binaryBracketings (n : ℕ) :
    {w | IsSBracketing {2} w ∧ w.count .x = n + 1}.ncard = catalan n := by
  have hset : {w | IsSBracketing {2} w ∧ w.count .x = n + 1} =
      binaryTreeToBracketing ''
        (BinaryTree.treesOfNumNodesEq n : Set (BinaryTree Unit)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, BinaryTree.mem_treesOfNumNodesEq]
    constructor
    · rintro ⟨hw, hx⟩
      obtain ⟨t, rfl⟩ := exists_binaryTreeToBracketing_eq hw
      exact ⟨t, by simpa [count_x_binaryTreeToBracketing] using hx, rfl⟩
    · rintro ⟨t, rfl, rfl⟩
      exact ⟨isSBracketing_binaryTreeToBracketing t,
        count_x_binaryTreeToBracketing t⟩
  rw [hset, Set.ncard_image_of_injective _ binaryTreeToBracketing_injective,
    Set.ncard_coe_finset, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- Mathlib's Dyck words of semilength `n` are the Dyck paths from `(0, 0)` to `(2n, 0)`
(`U ↦ (1, 1)`, `D ↦ (1, -1)`). -/
@[enumerative_combinatorics "lem_6_2_p173_dyckPaths_dyckWord"]
theorem exists_bijOn_dyckWord_dyckPaths (n : ℕ) :
    ∃ f : DyckWord → List (ℤ × ℤ), Set.BijOn f {p | p.semilength = n} (dyckPaths n) :=
  ⟨_, bijOn_map_dyckWord dyckStepVec (by decide) n (dyckPaths n)
    (fun l hl => hl.1) (map_dyckStepVec_mem_dyckPaths n)⟩

/-- Corollary 6.2.3(iv): `C_n` counts the Dyck paths from `(0, 0)` to `(2n, 0)`. -/
@[enumerative_combinatorics "cor_6_2_3d"]
theorem ncard_dyckPaths (n : ℕ) : (dyckPaths n).ncard = catalan n := by
  obtain ⟨f, hf⟩ := exists_bijOn_dyckWord_dyckPaths n
  rw [← hf.ncard_eq, ncard_semilength_eq]

/-- Corollary 6.2.3(v): `C_n` counts the lattice paths from `(0, 0)` to `(n, n)` with steps
`(1, 0)` and `(0, 1)` that never pass above the line `y = x`. -/
@[enumerative_combinatorics "cor_6_2_3e"]
theorem ncard_lowerDiagPaths (n : ℕ) :
    {p : List (ℤ × ℤ) | (∀ s ∈ p, s = (1, 0) ∨ s = (0, 1)) ∧ p.sum = ((n : ℤ), (n : ℤ)) ∧
      ∀ j, (p.take j).sum.2 ≤ (p.take j).sum.1}.ncard = catalan n := by
  rw [← (bijOn_map_dyckWord lowerDiagStep (by decide) n _
    (fun l hl => hl.1) (map_lowerDiagStep_mem n)).ncard_eq,
    ncard_semilength_eq]

end EnumerativeCombinatorics
