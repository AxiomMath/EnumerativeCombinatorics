/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.StirlingFirst
public import EnumerativeCombinatorics.Permutation.EulerianNumber

/-!
# Increasing trees

Section 1.5 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 51-53): the increasing binary
tree `T(w)` of a permutation (Proposition 1.5.3) and the unordered increasing tree `T'(w)`
(Proposition 1.5.5).

Binary trees are Mathlib's `BinaryTree ℕ`, labelled by the book's `1`-based values. An
unordered increasing tree on `{0, 1, …, n}` with root `0` is recorded by its parent function
`p : Fin n → ℕ`, where `p i ≤ i` is the parent of the vertex `i + 1`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

/-- The word `w₁ ⋯ wₙ` of a permutation of `[n]`, with the book's `1`-based values. -/
def permWord (w : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (w i).val + 1

/-- `permWord w` is the one-line word `oneLineWord w` with every value shifted up by one. -/
theorem permWord_eq_map_oneLineWord (w : Equiv.Perm (Fin n)) :
    permWord w = (oneLineWord w).map (· + 1) :=
  List.map_ofFn.symm

/-- `T(w)` built with a recursion budget of `fuel` steps; `fuel = w.length` always suffices. -/
def minTreeAux : ℕ → List ℕ → BinaryTree ℕ
  | 0, _ => .nil
  | fuel + 1, w =>
    match w.min? with
    | none => .nil
    | some m =>
      let j := w.idxOf m
      .node m (minTreeAux fuel (w.take j)) (minTreeAux fuel (w.drop (j + 1)))

/-- The binary tree `T(w)` of a word with distinct letters: if `w = u i v` with `i` its least
letter, the root is `i` with left subtree `T(u)` and right subtree `T(v)`. -/
@[enumerative_combinatorics "def_1_5_p51_binary_tree"]
def minTree (w : List ℕ) : BinaryTree ℕ := minTreeAux w.length w

/-! ### Properties of `T(w)` for words with distinct letters -/

/-- `minTreeAux` sends the empty word to the empty tree, for any budget. -/
theorem minTreeAux_nil (f : ℕ) : minTreeAux f [] = .nil := by
  cases f <;> rfl

/-- The recursion budget of `minTreeAux` is irrelevant once it is at least the length. -/
theorem minTreeAux_congr {f g : ℕ} {l : List ℕ} (hf : l.length ≤ f) (hg : l.length ≤ g) :
    minTreeAux f l = minTreeAux g l := by
  induction f generalizing g l with
  | zero => rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hf), minTreeAux_nil, minTreeAux_nil]
  | succ f ih =>
    cases g with
    | zero => rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hg), minTreeAux_nil, minTreeAux_nil]
    | succ g =>
      simp only [minTreeAux]
      cases hm : l.min? with
      | none => rfl
      | some m =>
        have hj : l.idxOf m < l.length := List.idxOf_lt_length_of_mem (List.min?_mem hm)
        simp only
        rw [ih (g := g) (by simp; omega) (by simp; omega),
          ih (g := g) (by simp; omega) (by simp; omega)]

/-- The defining recursion of `T(w)`: if `m` is the least letter of `u m v` and does not occur in
`u`, then `T(u m v) = ⟨T(u), m, T(v)⟩`. -/
theorem minTree_append_cons {u v : List ℕ} {m : ℕ} (hu : ∀ x ∈ u, m < x)
    (hv : ∀ x ∈ v, m ≤ x) : minTree (u ++ m :: v) = .node m (minTree u) (minTree v) := by
  have hmin : (u ++ m :: v).min? = some m := by
    rw [List.min?_eq_some_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    exacts [(hu b hb).le, le_rfl, hv b hb]
  have hidx : (u ++ m :: v).idxOf m = u.length := by
    rw [List.idxOf_append_of_notMem (fun h => lt_irrefl _ (hu m h))]
    simp
  unfold minTree
  rw [show (u ++ m :: v).length = (u.length + v.length) + 1 by simp; omega]
  simp only [minTreeAux, hmin, hidx]
  simp only [List.take_left']
  have hd : (u ++ m :: v).drop (u.length + 1) = v := by
    rw [← List.drop_drop, List.drop_left]
    rfl
  rw [hd, minTreeAux_congr (g := u.length) (by simp) le_rfl,
    minTreeAux_congr (g := v.length) (by simp) le_rfl]

/-- A nonempty word with distinct letters factors as `u ++ m :: v` with `m` smaller than every
letter of `u` and of `v`. -/
theorem exists_append_cons_of_ne_nil {l : List ℕ} (hl : l.Nodup) (hne : l ≠ []) :
    ∃ u m v, l = u ++ m :: v ∧ (∀ x ∈ u, m < x) ∧ (∀ x ∈ v, m < x) := by
  obtain ⟨m, hm⟩ : ∃ m, l.min? = some m :=
    Option.ne_none_iff_exists'.mp (fun h => hne (List.min?_eq_none_iff.mp h))
  have hle := (List.min?_eq_some_iff.mp hm).2
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp (List.min?_mem hm)
  have hnd := List.nodup_append.mp hl
  refine ⟨u, m, v, rfl, fun x hx => ?_, fun x hx => ?_⟩
  · exact lt_of_le_of_ne (hle x (by simp [hx])) (fun h => hnd.2.2 x hx m (by simp) h.symm)
  · exact lt_of_le_of_ne (hle x (by simp [hx])) fun h => (List.nodup_cons.mp hnd.2.1).1 (h ▸ hx)

/-- Induction on words with distinct letters along the factorization `w = u m v` at the least
letter `m`. -/
theorem nodup_induction (P : List ℕ → Prop) (nil : P [])
    (step : ∀ u m v, (u ++ m :: v).Nodup → (∀ x ∈ u, m < x) → (∀ x ∈ v, m < x) → P u → P v →
      P (u ++ m :: v)) :
    ∀ l : List ℕ, l.Nodup → P l := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hl
  rcases eq_or_ne l [] with rfl | hne
  · exact nil
  obtain ⟨u, m, v, rfl, hu, hv⟩ := exists_append_cons_of_ne_nil hl hne
  simp only [List.length_append, List.length_cons] at hlen
  exact step u m v hl hu hv (ih _ (by omega) u rfl hl.of_append_left)
    (ih _ (by omega) v rfl hl.of_append_right.of_cons)

/-- For a word `w` with distinct letters, the symmetric order of `T(w)` is `w`. -/
theorem symmOrder_minTree {l : List ℕ} (hl : l.Nodup) : symmOrder (minTree l) = l := by
  refine nodup_induction (fun l => symmOrder (minTree l) = l) rfl ?_ l hl
  intro u m v _ hu hv ihu ihv
  rw [minTree_append_cons hu (fun x hx => (hv x hx).le), symmOrder, ihu, ihv]

/-- For a word `w` with distinct letters, `T(w)` is increasing. -/
theorem isIncreasing_minTree {l : List ℕ} (hl : l.Nodup) : IsIncreasing (minTree l) := by
  refine nodup_induction (fun l => IsIncreasing (minTree l)) trivial ?_ l hl
  intro u m v hnd hu hv ihu ihv
  rw [minTree_append_cons hu (fun x hx => (hv x hx).le)]
  refine ⟨?_, ?_, ihu, ihv⟩
  · rwa [symmOrder_minTree hnd.of_append_left]
  · rwa [symmOrder_minTree hnd.of_append_right.of_cons]

/-- `T(σ(T)) = T` for an increasing tree `T`, where `σ(T)` is its symmetric order. -/
theorem minTree_symmOrder : ∀ {t : BinaryTree ℕ}, IsIncreasing t → minTree (symmOrder t) = t
  | .nil, _ => rfl
  | .node a l r, ⟨hl, hr, il, ir⟩ => by
    rw [symmOrder, minTree_append_cons hl (fun x hx => (hr x hx).le), minTree_symmOrder il,
      minTree_symmOrder ir]

/-- A permutation is determined by its word. -/
theorem permWord_injective : Function.Injective (permWord (n := n)) := fun w w' h =>
  Equiv.ext fun i => Fin.ext (by simpa using congrFun (List.ofFn_inj.mp h) i)

/-- The word of a permutation has distinct letters. -/
theorem nodup_permWord (w : Equiv.Perm (Fin n)) : (permWord w).Nodup :=
  List.nodup_ofFn.mpr fun _ _ h => w.injective (Fin.ext (by simpa using h))

/-- The word of a permutation of `[n]` is a rearrangement of `1, …, n`. -/
theorem permWord_perm (w : Equiv.Perm (Fin n)) : (permWord w).Perm (List.range' 1 n) := by
  rw [List.perm_ext_iff_of_nodup (nodup_permWord w) List.nodup_range']
  intro a
  simp only [permWord, List.mem_ofFn, List.mem_range'_1]
  constructor
  · rintro ⟨i, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨w.symm ⟨a - 1, by omega⟩, by simp; omega⟩

/-- Every rearrangement of `1, …, n` is the word of a permutation of `[n]`. -/
theorem exists_permWord_eq {l : List ℕ} (hl : l.Perm (List.range' 1 n)) :
    ∃ w : Equiv.Perm (Fin n), permWord w = l := by
  have hlen : l.length = n := by simpa using hl.length_eq
  have hnd : l.Nodup := hl.nodup_iff.mpr List.nodup_range'
  have hlt : ∀ i : Fin n, i.val < l.length := fun i => hlen ▸ i.isLt
  have hmem : ∀ i : Fin n, 1 ≤ l[i.val]'(hlt i) ∧ l[i.val]'(hlt i) < 1 + n := fun i =>
    List.mem_range'_1.mp (hl.subset (List.getElem_mem _))
  let f : Fin n → Fin n := fun i => ⟨l[i.val]'(hlt i) - 1, by have := hmem i; omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have h' : l[i.val]'(hlt i) = l[j.val]'(hlt j) := by
      have h1 := congrArg Fin.val h
      have := hmem i
      have := hmem j
      simp only [f] at h1
      omega
    exact Fin.ext ((hnd.getElem_inj_iff).mp h')
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  refine List.ext_getElem (by simp [permWord, hlen]) fun i h1 h2 => ?_
  have := hmem ⟨i, by simpa [permWord] using h1⟩
  simp only [permWord, List.getElem_ofFn, Equiv.ofBijective_apply, f]
  exact Nat.sub_add_cancel this.1

/-- `w ↦ T(w)` is a bijection from `S_n` onto the increasing binary trees on `[n]`. -/
@[enumerative_combinatorics "lem_1_5_p51_T_bijection"]
theorem bijOn_minTree :
    Set.BijOn (fun w : Equiv.Perm (Fin n) => minTree (permWord w)) Set.univ
      {t | IsIncreasingBinaryTree n t} := by
  refine ⟨fun w _ => ⟨?_, isIncreasing_minTree (nodup_permWord w)⟩, fun w _ w' _ h => ?_,
    fun t ht => ?_⟩
  · rw [symmOrder_minTree (nodup_permWord w)]
    exact permWord_perm w
  · exact permWord_injective
      (by simpa only [symmOrder_minTree (nodup_permWord _)] using congrArg symmOrder h)
  · obtain ⟨hperm, hinc⟩ := ht
    obtain ⟨w, hw⟩ := exists_permWord_eq hperm
    exact ⟨w, trivial, by simp only [hw, minTree_symmOrder hinc]⟩

/-- Counting increasing binary trees with a property `P` amounts to counting the permutations `w`
with `P (T(w))`. -/
theorem ncard_increasingBinaryTree_and (P : BinaryTree ℕ → Prop) [DecidablePred P] :
    {t | IsIncreasingBinaryTree n t ∧ P t}.ncard =
      (univ.filter fun w : Equiv.Perm (Fin n) => P (minTree (permWord w))).card := by
  have : {t | IsIncreasingBinaryTree n t ∧ P t} =
      (fun w : Equiv.Perm (Fin n) => minTree (permWord w)) ''
        ↑(univ.filter fun w : Equiv.Perm (Fin n) => P (minTree (permWord w))) := by
    ext t
    simp only [Set.mem_ofPred_eq, coe_filter, mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨ht, hP⟩
      obtain ⟨w, -, rfl⟩ := bijOn_minTree.surjOn ht
      exact ⟨w, hP, rfl⟩
    · rintro ⟨w, hP, rfl⟩
      exact ⟨bijOn_minTree.mapsTo (Set.mem_univ w), hP⟩
  rw [this, (bijOn_minTree.injOn.mono (Set.subset_univ _)).ncard_image,
    Set.ncard_coe_finset]

/-- The four kinds of element of a permutation (with `w₀ = w_{n+1} = 0`). -/
inductive ElementType
  | doubleRise
  | doubleFall
  | peak
  | valley
  deriving DecidableEq

/-- The type of the element `w_i` (position `i`) of `w`, comparing it with its neighbours, where
`w₀ = w_{n+1} = 0`: a double rise `w_{i-1} < w_i < w_{i+1}`, a double fall
`w_{i-1} > w_i > w_{i+1}`, a peak `w_{i-1} < w_i > w_{i+1}` or a valley
`w_{i-1} > w_i < w_{i+1}`. -/
@[enumerative_combinatorics "def_1_5_p52_peaks"]
def elementType (w : Equiv.Perm (Fin n)) (i : Fin n) : ElementType :=
  let v : ℕ → ℕ := fun j => if h : j < n then (w ⟨j, h⟩).val + 1 else 0
  let left := if i.val = 0 then 0 else v (i.val - 1)
  let right := v (i.val + 1)
  if left < v i.val then
    (if v i.val < right then .doubleRise else .peak)
  else
    (if v i.val < right then .valley else .doubleFall)

/-- The child pattern of the vertex labelled `a`: whether it has a left successor and whether it
has a right successor (`none` if no vertex is labelled `a`). -/
@[enumerative_combinatorics "def_1_5_p52_child_pattern"]
def childPattern (a : ℕ) : BinaryTree ℕ → Option (Bool × Bool)
  | .nil => none
  | .node b l r =>
    if b = a then
      some ((match l with | .nil => false | .node .. => true),
        (match r with | .nil => false | .node .. => true))
    else (childPattern a l).or (childPattern a r)

/-- At a root labelled `b ≠ a`, the child pattern of `a` is the first one found in the left, then
the right subtree. -/
theorem childPattern_node_of_ne {a b : ℕ} {l r : BinaryTree ℕ} (h : b ≠ a) :
    childPattern a (.node b l r) = (childPattern a l).or (childPattern a r) := by
  rw [childPattern.eq_def]
  simp only [if_neg h]

/-- The child pattern of the root label records whether each subtree is nonempty. -/
theorem childPattern_node_self (a : ℕ) (l r : BinaryTree ℕ) :
    childPattern a (.node a l r) = some ((match l with | .nil => false | .node .. => true),
      (match r with | .nil => false | .node .. => true)) := by
  rw [childPattern.eq_def]
  exact if_pos rfl

/-- The child pattern of a label not occurring in the tree is `none`. -/
theorem childPattern_eq_none {a : ℕ} :
    ∀ {t : BinaryTree ℕ}, a ∉ symmOrder t → childPattern a t = none
  | .nil, _ => rfl
  | .node b l r, h => by
    simp only [symmOrder, List.mem_append, List.mem_cons, not_or] at h
    rw [childPattern_node_of_ne (Ne.symm h.2.1), childPattern_eq_none h.1,
      childPattern_eq_none h.2.2]
    rfl

/-- For a word `w` with distinct letters, `T(w)` is empty iff `w` is. -/
theorem minTree_eq_nil_iff {l : List ℕ} (hl : l.Nodup) : minTree l = .nil ↔ l = [] := by
  constructor
  · intro h
    rw [← symmOrder_minTree hl, h]
    rfl
  · rintro rfl
    rfl

/-- For a nonempty word `w` with distinct letters, `T(w)` is a node. -/
theorem exists_minTree_eq_node {l : List ℕ} (hl : l.Nodup) (hne : l ≠ []) :
    ∃ a t₁ t₂, minTree l = .node a t₁ t₂ := by
  cases h : minTree l with
  | nil => exact absurd ((minTree_eq_nil_iff hl).mp h) hne
  | node a t₁ t₂ => exact ⟨a, t₁, t₂, rfl⟩

/-- In `T(u m v)`, the root `m` has a left successor iff the letter before it exceeds `m`, and a
right successor iff the letter after it does. -/
theorem childPattern_node_minTree {u v : List ℕ} {m : ℕ} (hndu : u.Nodup) (hndv : v.Nodup)
    (hu : ∀ x ∈ u, m < x) (hv : ∀ x ∈ v, m < x) :
    childPattern m (.node m (minTree u) (minTree v)) =
      some (decide (m < (u ++ m :: v).getD (u.length - 1) 0), decide (m < v.getD 0 0)) := by
  rw [childPattern_node_self]
  congr 2
  · rcases eq_or_ne u [] with rfl | hne
    · simp [show minTree [] = .nil from rfl]
    · obtain ⟨a, t₁, t₂, ht⟩ := exists_minTree_eq_node hndu hne
      have hlt : u.length - 1 < u.length := by
        have := List.length_pos_iff.mpr hne
        omega
      have hmem : u.getD (u.length - 1) 0 ∈ u :=
        List.getD_eq_getElem _ _ hlt ▸ List.getElem_mem hlt
      rw [ht, List.getD_append _ _ _ _ hlt, decide_eq_true (hu _ hmem)]
  · rcases eq_or_ne v [] with rfl | hne
    · simp [show minTree [] = .nil from rfl]
    · obtain ⟨a, t₁, t₂, ht⟩ := exists_minTree_eq_node hndv hne
      have hlt : 0 < v.length := List.length_pos_iff.mpr hne
      have hmem : v.getD 0 0 ∈ v := List.getD_eq_getElem _ _ hlt ▸ List.getElem_mem hlt
      rw [ht, decide_eq_true (hv _ hmem)]

/-- For a word `w` with distinct positive letters (`getD` reading `0` outside `w`, and at position
`-1` the letter itself): the letter `w_i` has a left successor in `T(w)` iff `w_{i-1} > w_i`, and a
right successor iff `w_{i+1} > w_i`. -/
theorem childPattern_minTree_getD {l : List ℕ} (hl : l.Nodup) :
    ∀ i < l.length, childPattern (l.getD i 0) (minTree l) =
      some (decide (l.getD i 0 < l.getD (i - 1) 0), decide (l.getD i 0 < l.getD (i + 1) 0)) := by
  refine nodup_induction (fun l => ∀ i < l.length, childPattern (l.getD i 0) (minTree l) =
      some (decide (l.getD i 0 < l.getD (i - 1) 0), decide (l.getD i 0 < l.getD (i + 1) 0)))
    (fun i hi => absurd hi (Nat.not_lt_zero _)) ?_ l hl
  intro u m v hnd hu hv ihu ihv i hi
  have hndu : u.Nodup := hnd.of_append_left
  have hndv : v.Nodup := hnd.of_append_right.of_cons
  have hmu : m ∉ u := fun h => lt_irrefl _ (hu m h)
  rw [minTree_append_cons hu (fun x hx => (hv x hx).le)]
  simp only [List.length_append, List.length_cons] at hi
  rcases lt_trichotomy i u.length with h | rfl | h
  · have hx : (u ++ m :: v).getD i 0 = u.getD i 0 := List.getD_append _ _ _ _ h
    have hxu : u.getD i 0 ∈ u := List.getD_eq_getElem _ _ h ▸ List.getElem_mem h
    have hmx := hu _ hxu
    rw [hx, childPattern_node_of_ne (ne_of_lt hmx), ihu i h, Option.some_or,
      List.getD_append _ _ _ _ (by omega)]
    congr 3
    rcases Nat.lt_or_ge (i + 1) u.length with h' | h'
    · rw [List.getD_append _ _ _ _ h']
    · rw [List.getD_eq_default _ _ h', List.getD_append_right _ _ _ _ h',
        show i + 1 - u.length = 0 by omega, List.getD_cons_zero]
      apply propext
      constructor <;> intro <;> omega
  · have hm : (u ++ m :: v).getD u.length 0 = m := by
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    have hr : (u ++ m :: v).getD (u.length + 1) 0 = v.getD 0 0 := by
      rw [List.getD_append_right _ _ _ _ (by omega), show u.length + 1 - u.length = 0 + 1 by omega,
        List.getD_cons_succ]
    rw [hm, hr, childPattern_node_minTree hndu hndv hu hv]
  · obtain ⟨k, rfl⟩ : ∃ k, i = u.length + (k + 1) := ⟨i - u.length - 1, by omega⟩
    have hk : k < v.length := by omega
    have hget : ∀ j, (u ++ m :: v).getD (u.length + (j + 1)) 0 = v.getD j 0 := fun j => by
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_cons_succ]
    have hxv : v.getD k 0 ∈ v := List.getD_eq_getElem _ _ hk ▸ List.getElem_mem hk
    have hxu : v.getD k 0 ∉ u := fun h =>
      List.disjoint_of_nodup_append hnd h (List.mem_cons_of_mem _ hxv)
    have hmx := hv _ hxv
    rw [hget, childPattern_node_of_ne (ne_of_lt hmx),
      childPattern_eq_none (by rwa [symmOrder_minTree hndu]), Option.none_or, ihv k hk,
      show u.length + (k + 1) + 1 = u.length + (k + 1 + 1) by omega, hget]
    congr 3
    rcases k with _ | k
    · rw [show u.length + (0 + 1) - 1 = u.length by omega, List.getD_append_right _ _ _ _ le_rfl,
        Nat.sub_self, List.getD_cons_zero, Nat.zero_sub]
      apply propext
      constructor <;> intro <;> omega
    · rw [show u.length + (k + 1 + 1) - 1 = u.length + (k + 1) by omega, hget]
      rfl

/-- The letter at position `j` of the word of `w` is `w j + 1`, read as `0` for `j ≥ n`. -/
theorem getD_permWord (w : Equiv.Perm (Fin n)) (j : ℕ) :
    (permWord w).getD j 0 = if h : j < n then (w ⟨j, h⟩).val + 1 else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa [permWord] using h)]
    simp [permWord]
  · rw [List.getD_eq_default _ _ (by simpa [permWord] using h)]

/-- For a permutation `w`, the vertex `w_i` of `T(w)` has a left successor iff `w_{i-1} > w_i`,
and a right successor iff `w_{i+1} > w_i`, reading `0` after the word. -/
theorem childPattern_minTree_permWord (w : Equiv.Perm (Fin n)) (i : Fin n) :
    childPattern ((w i).val + 1) (minTree (permWord w)) =
      some (decide ((w i).val + 1 < (permWord w).getD (i.val - 1) 0),
        decide ((w i).val + 1 < (permWord w).getD (i.val + 1) 0)) := by
  have ha : (permWord w).getD i 0 = (w i).val + 1 := by rw [getD_permWord, dif_pos i.isLt]
  rw [← ha]
  exact childPattern_minTree_getD (nodup_permWord w) i (by simp [permWord])

/-- The table of p. 52: in `T(w)` the vertex `w_i` has only a right successor, only a left one,
both, or neither according as `w_i` is a double rise, a double fall, a valley or a peak. -/
@[enumerative_combinatorics "lem_1_5_p52_peak_successors"]
theorem childPattern_minTree (w : Equiv.Perm (Fin n)) (i : Fin n) :
    childPattern ((w i).val + 1) (minTree (permWord w)) =
      some (match elementType w i with
        | .doubleRise => (false, true)
        | .doubleFall => (true, false)
        | .valley => (true, true)
        | .peak => (false, false)) := by
  have ha : (permWord w).getD i 0 = (w i).val + 1 := by rw [getD_permWord, dif_pos i.isLt]
  have hL : i.val = 0 → (permWord w).getD (i - 1) 0 = (w i).val + 1 := fun h => by
    rw [h, ← ha, h]
  have hL' : i.val ≠ 0 → (permWord w).getD (i - 1) 0 ≠ (w i).val + 1 := fun h e => by
    rw [getD_permWord, dif_pos (by omega)] at e
    have := congrArg Fin.val (w.injective (Fin.ext (Nat.succ_injective e)))
    simp only at this
    omega
  rw [childPattern_minTree_permWord]
  unfold elementType
  simp only [← getD_permWord, ha]
  split_ifs
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases h0' : i.val = 0
    · have := hL h0'
      omega
    · have := hL' h0'
      omega

/-- Proposition 1.5.3(a): there are `n!` increasing binary trees on `[n]`. -/
@[enumerative_combinatorics "prop_1_5_3a"]
theorem ncard_increasingBinaryTree (n : ℕ) :
    {t | IsIncreasingBinaryTree n t}.ncard = n.factorial := by
  rw [← (bijOn_minTree (n := n)).image_eq, bijOn_minTree.injOn.ncard_image,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Every label occurring in the tree has a child pattern. -/
theorem childPattern_isSome {a : ℕ} :
    ∀ {t : BinaryTree ℕ}, a ∈ symmOrder t → (childPattern a t).isSome
  | .nil, h => absurd h List.not_mem_nil
  | .node b l r, h => by
    by_cases hb : b = a
    · subst hb
      rw [childPattern_node_self]
      rfl
    · rw [childPattern_node_of_ne hb, Option.isSome_or]
      simp only [symmOrder, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · simp [childPattern_isSome h]
      · exact absurd h.symm hb
      · simp [childPattern_isSome h]

/-- In a tree with distinct labels, the child pattern of a label of the left subtree is its child
pattern in that subtree. -/
theorem childPattern_node_of_mem_left {a b : ℕ} {l r : BinaryTree ℕ}
    (hnd : (symmOrder (.node b l r)).Nodup) (ha : a ∈ symmOrder l) :
    childPattern a (.node b l r) = childPattern a l := by
  rw [symmOrder] at hnd
  have hb : b ≠ a := ((List.nodup_append.mp hnd).2.2 a ha b (by simp)).symm
  rw [childPattern_node_of_ne hb, Option.or_of_isSome (childPattern_isSome ha)]

/-- In a tree with distinct labels, the child pattern of a label of the right subtree is its child
pattern in that subtree. -/
theorem childPattern_node_of_mem_right {a b : ℕ} {l r : BinaryTree ℕ}
    (hnd : (symmOrder (.node b l r)).Nodup) (ha : a ∈ symmOrder r) :
    childPattern a (.node b l r) = childPattern a r := by
  rw [symmOrder] at hnd
  have hb : b ≠ a := fun h =>
    (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (h ▸ ha)
  have hal : a ∉ symmOrder l := fun h =>
    List.disjoint_of_nodup_append hnd h (List.mem_cons_of_mem _ ha)
  rw [childPattern_node_of_ne hb, childPattern_eq_none hal, Option.none_or]

/-- For a tree with distinct labels, `numWithLeft` counts the labels whose child pattern has a
left successor. -/
theorem numWithLeft_eq_countP : ∀ {t : BinaryTree ℕ}, (symmOrder t).Nodup →
    numWithLeft t = (symmOrder t).countP fun a => (childPattern a t).any Prod.fst
  | .nil, _ => rfl
  | .node b l r, hnd => by
    have h' := hnd
    rw [symmOrder] at h'
    have hl : (symmOrder l).Nodup := h'.of_append_left
    have hr : (symmOrder r).Nodup := h'.of_append_right.of_cons
    have e1 : (symmOrder l).countP (fun a => (childPattern a (.node b l r)).any Prod.fst) =
        (symmOrder l).countP (fun a => (childPattern a l).any Prod.fst) :=
      List.countP_congr fun x hx => by rw [childPattern_node_of_mem_left hnd hx]
    have e2 : (symmOrder r).countP (fun a => (childPattern a (.node b l r)).any Prod.fst) =
        (symmOrder r).countP (fun a => (childPattern a r).any Prod.fst) :=
      List.countP_congr fun x hx => by rw [childPattern_node_of_mem_right hnd hx]
    simp only [numWithLeft]
    rw [numWithLeft_eq_countP hl, numWithLeft_eq_countP hr, symmOrder, List.countP_append,
      List.countP_cons, e1, e2, childPattern_node_self]
    cases l <;> simp
    omega

/-- The number of entries of `List.ofFn f` satisfying `p` is the number of indices `i` with
`p (f i)`. -/
theorem countP_ofFn_bool {α : Type*} (p : α → Bool) :
    ∀ {n : ℕ} (f : Fin n → α), (List.ofFn f).countP p = (univ.filter fun i => p (f i) = true).card
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn_bool p (fun i => f i.succ),
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, add_comm]

/-- The symmetric order of `T(w)` has distinct letters. -/
theorem nodup_symmOrder_minTree_permWord (w : Equiv.Perm (Fin n)) :
    (symmOrder (minTree (permWord w))).Nodup := by
  rw [symmOrder_minTree (nodup_permWord w)]
  exact nodup_permWord w

/-- The number of vertices of `T(w)` with a left successor is the number of positions `i ≥ 2` with
`w_{i-1} > w_i`. -/
theorem numWithLeft_minTree_permWord (w : Equiv.Perm (Fin n)) :
    numWithLeft (minTree (permWord w)) =
      (univ.filter fun i : Fin n => (w i).val + 1 < (permWord w).getD (i.val - 1) 0).card := by
  rw [numWithLeft_eq_countP (nodup_symmOrder_minTree_permWord w),
    symmOrder_minTree (nodup_permWord w),
    show (permWord w).countP _ = _ from countP_ofFn_bool _ _]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [childPattern_minTree_permWord]
  simp

/-- `des(w)` counts the positions `i ≥ 2` with `w_{i-1} > w_i`. -/
theorem des_eq_card_filter_permWord (w : Equiv.Perm (Fin n)) :
    des ⇑w =
      (univ.filter fun i : Fin n => (w i).val + 1 < (permWord w).getD (i.val - 1) 0).card := by
  have : descentSet ⇑w =
      (univ.filter fun i : Fin n => (w i).val + 1 < (permWord w).getD (i.val - 1) 0).image
        Fin.val := by
    ext k
    simp only [descentSet, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨j, hj, hlt⟩, rfl⟩
      refine ⟨j, ?_, hj⟩
      rw [getD_permWord, dif_pos (by omega)]
      have : (⟨j.val - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp only; omega)
      rw [this]
      exact Nat.succ_lt_succ hlt
    · rintro ⟨j, hlt, rfl⟩
      have hj0 : j.val ≠ 0 := by
        intro h0
        rw [h0, Nat.zero_sub, getD_permWord, dif_pos (by omega)] at hlt
        have : (⟨0, by omega⟩ : Fin n) = j := Fin.ext h0.symm
        rw [this] at hlt
        exact lt_irrefl _ hlt
      rw [getD_permWord, dif_pos (by omega)] at hlt
      refine ⟨⟨j.val - 1, by omega⟩, ⟨j, by simp only; omega, Nat.succ_lt_succ_iff.mp hlt⟩, ?_⟩
      simp only
      omega
  rw [des, this, card_image_of_injective _ Fin.val_injective]

/-- Proposition 1.5.3(b): the increasing binary trees on `[n]` with exactly `k` vertices having a
left successor are counted by the Eulerian number `A(n, k + 1)`. -/
@[enumerative_combinatorics "prop_1_5_3b"]
theorem ncard_increasingBinaryTree_numWithLeft {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    {t | IsIncreasingBinaryTree n t ∧ numWithLeft t = k}.ncard = eulerian n (k + 1) := by
  rw [ncard_increasingBinaryTree_and (fun t => numWithLeft t = k), eulerian_succ_eq_card n k hn]
  refine congrArg card (Finset.filter_congr fun w _ => ?_)
  rw [numWithLeft_minTree_permWord, des_eq_card_filter_permWord]

/-- For a tree with distinct labels, completeness says that every label has two successors or
none. -/
theorem isComplete_iff : ∀ {t : BinaryTree ℕ}, (symmOrder t).Nodup →
    (IsComplete t ↔ ∀ a ∈ symmOrder t, ∃ c, childPattern a t = some (c, c))
  | .nil, _ => by simp [IsComplete, symmOrder]
  | .node b l r, hnd => by
    have h' := hnd
    rw [symmOrder] at h'
    have hl : (symmOrder l).Nodup := h'.of_append_left
    have hr : (symmOrder r).Nodup := h'.of_append_right.of_cons
    have e1 : (∀ a ∈ symmOrder l, ∃ c, childPattern a (.node b l r) = some (c, c)) ↔
        (∀ a ∈ symmOrder l, ∃ c, childPattern a l = some (c, c)) :=
      forall₂_congr fun a ha => by rw [childPattern_node_of_mem_left hnd ha]
    have e2 : (∀ a ∈ symmOrder r, ∃ c, childPattern a (.node b l r) = some (c, c)) ↔
        (∀ a ∈ symmOrder r, ∃ c, childPattern a r = some (c, c)) :=
      forall₂_congr fun a ha => by rw [childPattern_node_of_mem_right hnd ha]
    simp only [IsComplete]
    rw [symmOrder, List.forall_mem_append, List.forall_mem_cons, e1, e2, ← isComplete_iff hl,
      ← isComplete_iff hr, childPattern_node_self]
    cases l <;> cases r <;> simp [BinaryTree.numNodes]

/-- `T(w)` is complete iff every `w_i` is a peak or a valley, phrased with `getD`. -/
theorem isComplete_minTree_permWord (w : Equiv.Perm (Fin n)) :
    IsComplete (minTree (permWord w)) ↔ ∀ i : Fin n,
      ((w i).val + 1 < (permWord w).getD (i.val - 1) 0 ↔
        (w i).val + 1 < (permWord w).getD (i.val + 1) 0) := by
  rw [isComplete_iff (nodup_symmOrder_minTree_permWord w),
    symmOrder_minTree (nodup_permWord w)]
  unfold permWord
  rw [List.forall_mem_ofFn_iff]
  refine forall_congr' fun i => ?_
  rw [← permWord, childPattern_minTree_permWord]
  simp only [Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨c, h1, h2⟩
    rw [← decide_eq_decide, h1, h2]
  · intro h
    exact ⟨_, rfl, (decide_eq_decide.mpr h).symm⟩

/-- For a word `v 0, …, v (n - 1)` of distinct positive letters, with `n` odd and `v n = 0`, every
letter is a peak or a valley iff the word is alternating. -/
theorem forall_peak_or_valley_iff (v : ℕ → ℕ) {n : ℕ} (hn : Odd n) (hpos : ∀ j < n, 0 < v j)
    (hzero : v n = 0) (hinj : ∀ j k, j < n → k < n → v j = v k → j = k) :
    (∀ i < n, (v i < v (i - 1) ↔ v i < v (i + 1))) ↔
      ∀ i, i + 1 < n → (Even i ↔ v (i + 1) < v i) := by
  have hR : ∀ i < n, (v i < v (i + 1) ↔ ¬ v (i + 1) < v i) := by
    intro i hi
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · exact ⟨fun _ _ => by omega, fun h1 => lt_of_le_of_ne (not_lt.1 h1) fun he => by
        have := hinj i (i + 1) hi h he
        omega⟩
    · rw [show i + 1 = n by omega, hzero]
      have := hpos i hi
      omega
  constructor
  · intro hC
    have key : ∀ i < n, (v (i + 1) < v i ↔ Even i) := by
      intro i
      induction i with
      | zero =>
        intro h0
        have h1 := hC 0 h0
        rw [hR 0 h0] at h1
        simp only [Nat.zero_sub, lt_self_iff_false, false_iff, not_not] at h1
        simp [h1]
      | succ i ih =>
        intro hi
        have h1 := hC (i + 1) hi
        rw [Nat.add_sub_cancel, hR (i + 1) hi] at h1
        rw [Nat.even_add_one, ← ih (by omega)]
        tauto
    intro i hi
    exact (key i (by omega)).symm
  · intro hA i hi
    have key : ∀ i < n, (v (i + 1) < v i ↔ Even i) := by
      intro i hi
      rcases Nat.lt_or_ge (i + 1) n with h | h
      · exact (hA i h).symm
      · rw [show i + 1 = n by omega, hzero]
        obtain ⟨k, hk⟩ := hn
        simp only [hpos i hi, true_iff]
        exact ⟨k, by omega⟩
    rw [hR i hi, key i hi]
    rcases i with _ | i
    · simp
    · rw [Nat.add_sub_cancel, key i (by omega), Nat.even_add_one]
      tauto

/-- For `n` odd, `T(w)` is complete iff `w` is alternating. -/
theorem isComplete_minTree_permWord_iff (w : Equiv.Perm (Fin n)) (hn : Odd n) :
    IsComplete (minTree (permWord w)) ↔ IsAlternating ⇑w := by
  have hv : ∀ i : Fin n, (permWord w).getD i.val 0 = (w i).val + 1 := fun i => by
    rw [getD_permWord, dif_pos i.isLt]
  rw [isComplete_minTree_permWord]
  have e1 : (∀ i : Fin n, ((w i).val + 1 < (permWord w).getD (i.val - 1) 0 ↔
        (w i).val + 1 < (permWord w).getD (i.val + 1) 0)) ↔
      ∀ i < n, ((permWord w).getD i 0 < (permWord w).getD (i - 1) 0 ↔
        (permWord w).getD i 0 < (permWord w).getD (i + 1) 0) :=
    ⟨fun h i hi => by simpa only [hv ⟨i, hi⟩] using h ⟨i, hi⟩,
      fun h i => by simpa only [hv i] using h i.val i.isLt⟩
  rw [e1, forall_peak_or_valley_iff (fun j => (permWord w).getD j 0) hn]
  · constructor
    · intro h i j hij
      have := h i.val (by omega)
      rw [show i.val + 1 = j.val by omega, hv i, hv j] at this
      rw [this]
      simp only [Nat.add_lt_add_iff_right, Fin.val_fin_lt]
    · intro h i hi
      have := h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
      rw [this, hv ⟨i, by omega⟩, hv ⟨i + 1, hi⟩]
      simp only [Nat.add_lt_add_iff_right, Fin.val_fin_lt]
  · intro j hj
    rw [hv ⟨j, hj⟩]
    omega
  · rw [getD_permWord, dif_neg (lt_irrefl n)]
  · intro j k hj hk h
    rw [hv ⟨j, hj⟩, hv ⟨k, hk⟩] at h
    simpa using congrArg Fin.val (w.injective (Fin.ext (Nat.succ_injective h)))

/-- Proposition 1.5.3(c): the complete increasing binary trees on `[2n + 1]` are counted by the
Euler number `E_{2n+1}`. -/
@[enumerative_combinatorics "prop_1_5_3c"]
theorem ncard_complete_increasingBinaryTree (n : ℕ) :
    {t | IsIncreasingBinaryTree (2 * n + 1) t ∧ IsComplete t}.ncard = eulerNumber (2 * n + 1) := by
  classical
  rw [ncard_increasingBinaryTree_and IsComplete, eulerNumber]
  exact congrArg card (Finset.filter_congr fun w _ =>
    isComplete_minTree_permWord_iff w (odd_two_mul_add_one n))

/-- The unordered increasing tree `T'(w)`: the parent of the vertex `i + 1` is the rightmost
element `j` of `w` that precedes `i + 1` in `w` and is smaller than it, or the root `0` if there is
none. -/
@[enumerative_combinatorics "def_1_5_p53_unordered_tree"]
def unorderedTree (w : Equiv.Perm (Fin n)) : Fin n → ℕ := fun i =>
  let s := univ.filter fun q : Fin n => q < w.symm i ∧ w q < i
  if h : s.Nonempty then (w (s.max' h)).val + 1 else 0

/-- The left-to-right minima of a word: the positions whose letter is smaller than every earlier
one. -/
@[enumerative_combinatorics "def_1_5_p53_ltr_minima"]
def ltrMinima {α : Type*} [LinearOrder α] (w : Fin n → α) : Finset (Fin n) :=
  univ.filter fun i => ∀ j, j < i → w i < w j

/-- Proposition 1.5.5(a): there are `n!` unordered increasing trees on `{0, …, n}`. -/
@[enumerative_combinatorics "prop_1_5_5a"]
theorem card_increasingTrees (n : ℕ) : (increasingTrees n).card = n.factorial := by
  rw [increasingTrees, Fintype.card_piFinset]
  simp [Fin.prod_univ_eq_prod_range (fun i => i + 1), Finset.prod_range_add_one_eq_factorial]

/-- The root `0` is the parent of the vertex `m + 1` in `T'(w)` exactly when every letter before
`m` in `w` is larger than `m`. -/
theorem unorderedTree_eq_zero_iff (w : Equiv.Perm (Fin n)) (m : Fin n) :
    unorderedTree w m = 0 ↔ ∀ q, q < w.symm m → m < w q := by
  simp only [unorderedTree]
  split_ifs with h
  · simp only [false_iff, not_forall, not_lt]
    obtain ⟨q, hq⟩ := h
    simp only [mem_filter, mem_univ, true_and] at hq
    exact ⟨q, hq.1, hq.2.le⟩
  · simp only [true_iff]
    intro q hq
    by_contra hle
    refine h ⟨q, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hq, lt_of_le_of_ne (not_lt.1 hle) ?_⟩
    rintro rfl
    simp at hq

/-- If the parent of the vertex `m + 1` in `T'(w)` is `j + 1`, then `j < m` precedes `m` in `w`,
and a letter `a < m` precedes `m` exactly when it is `j` or precedes `j`. -/
theorem exists_of_unorderedTree_eq_succ (w : Equiv.Perm (Fin n)) (m : Fin n) {j : ℕ}
    (hj : unorderedTree w m = j + 1) :
    ∃ jj : Fin n, jj.val = j ∧ jj < m ∧ w.symm jj < w.symm m ∧
      ∀ a, a < m → (w.symm a < w.symm m ↔ a = jj ∨ w.symm a < w.symm jj) := by
  simp only [unorderedTree] at hj
  split_ifs at hj with h
  have hmem := (univ.filter fun q : Fin n => q < w.symm m ∧ w q < m).max'_mem h
  simp only [mem_filter, mem_univ, true_and] at hmem
  refine ⟨w (Finset.max' _ h), by omega, hmem.2, by simpa using hmem.1, fun a ha => ?_⟩
  simp only [Equiv.symm_apply_apply]
  constructor
  · intro hlt
    have hin : w.symm a ∈ univ.filter fun q : Fin n => q < w.symm m ∧ w q < m := by
      simp [hlt, ha]
    rcases (Finset.le_max' _ _ hin).lt_or_eq with hl | he
    · exact Or.inr hl
    · exact Or.inl (by rw [← he]; simp)
  · rintro (rfl | hl)
    · simpa using hmem.1
    · exact hl.trans hmem.1

/-- Swapping the two letters of a comparison of positions. -/
theorem symm_lt_symm_iff_not (w : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    w.symm a < w.symm b ↔ ¬ w.symm b < w.symm a := by
  rw [not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (fun he => hab (w.symm.injective he))⟩

/-- Two permutations with the same tree `T'` order every pair of letters the same way. -/
theorem symm_lt_symm_iff_of_unorderedTree_eq {w v : Equiv.Perm (Fin n)}
    (h : unorderedTree w = unorderedTree v) (a b : Fin n) :
    (w.symm a < w.symm b ↔ v.symm a < v.symm b) := by
  have hpair : ∀ a b : Fin n, (a < b → (w.symm a < w.symm b ↔ v.symm a < v.symm b)) →
      (b < a → (w.symm b < w.symm a ↔ v.symm b < v.symm a)) →
      (w.symm a < w.symm b ↔ v.symm a < v.symm b) := by
    intro a b h1 h2
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact h1 hab
    · simp
    · rw [symm_lt_symm_iff_not w hab.ne', symm_lt_symm_iff_not v hab.ne', h2 hab]
  suffices H : ∀ m : Fin n, ∀ a, a < m → (w.symm a < w.symm m ↔ v.symm a < v.symm m) from
    hpair a b (H b a) (H a b)
  intro m
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    intro a ham
    rcases hT : unorderedTree w m with _ | j
    · have hv : unorderedTree v m = 0 := h ▸ hT
      rw [unorderedTree_eq_zero_iff] at hT hv
      exact ⟨fun hl => absurd (by simpa using hT _ hl) ham.not_gt,
        fun hl => absurd (by simpa using hv _ hl) ham.not_gt⟩
    · have hv : unorderedTree v m = j + 1 := h ▸ hT
      obtain ⟨jj, hjj, hjm, -, hw⟩ := exists_of_unorderedTree_eq_succ w m hT
      obtain ⟨jj', hjj', -, -, hv'⟩ := exists_of_unorderedTree_eq_succ v m hv
      have he : jj' = jj := Fin.ext (hjj'.trans hjj.symm)
      rw [he] at hv'
      rw [hw a ham, hv' a ham,
        hpair a jj (fun haj => ih jj hjm a haj) (fun hja => ih a ham jj hja)]

/-- A permutation of `Fin n` that is strictly monotone is the identity. -/
theorem eq_one_of_strictMono (σ : Equiv.Perm (Fin n)) (h : StrictMono σ) : σ = 1 := by
  have : (StrictMono.orderIsoOfSurjective σ h σ.surjective) = OrderIso.refl _ :=
    Subsingleton.elim _ _
  ext x
  exact congrArg Fin.val (DFunLike.congr_fun this x)

/-- `T'` is injective. -/
theorem unorderedTree_injective : Function.Injective (unorderedTree (n := n)) := by
  intro w v h
  have hσ : v.symm * w = 1 := by
    refine eq_one_of_strictMono _ fun x y hxy => ?_
    simpa using (symm_lt_symm_iff_of_unorderedTree_eq h (w x) (w y)).1 (by simpa using hxy)
  refine Equiv.ext fun x => (Equiv.symm_apply_eq v).1 ?_
  simpa using DFunLike.congr_fun hσ x

/-- In `T'(w)` the parent `p i` of the vertex `i + 1` is at most `i`. -/
theorem unorderedTree_mem_increasingTrees (w : Equiv.Perm (Fin n)) :
    unorderedTree w ∈ increasingTrees n := by
  simp only [increasingTrees, Fintype.mem_piFinset, mem_range]
  intro i
  simp only [unorderedTree]
  split_ifs with h
  · have hmem := (univ.filter fun q : Fin n => q < w.symm i ∧ w q < i).max'_mem h
    rw [mem_filter] at hmem
    have := hmem.2.2
    rw [Fin.lt_def] at this
    omega
  · omega

/-- `w ↦ T'(w)` is a bijection from `S_n` onto the increasing trees on `{0, …, n}`. -/
@[enumerative_combinatorics "lem_1_5_p53_Tprime_bijection"]
theorem bijOn_unorderedTree :
    Set.BijOn (unorderedTree (n := n)) Set.univ (increasingTrees n : Set (Fin n → ℕ)) := by
  have himg : univ.image (unorderedTree (n := n)) = increasingTrees n := by
    refine eq_of_subset_of_card_le (fun p hp => ?_) ?_
    · obtain ⟨w, -, rfl⟩ := mem_image.1 hp
      exact unorderedTree_mem_increasingTrees w
    · rw [card_image_of_injective _ unorderedTree_injective, card_univ, Fintype.card_perm,
        Fintype.card_fin, card_increasingTrees]
  refine ⟨fun w _ => unorderedTree_mem_increasingTrees w,
    unorderedTree_injective.injOn, fun p hp => ?_⟩
  rw [Finset.mem_coe, ← himg, mem_image] at hp
  obtain ⟨w, -, rfl⟩ := hp
  exact ⟨w, Set.mem_univ _, rfl⟩

/-- The successors of the root `0` of `T'(w)` are the left-to-right minima of `w`. -/
@[enumerative_combinatorics "lem_1_5_p53_root_successors"]
theorem unorderedTree_eq_zero (w : Equiv.Perm (Fin n)) :
    univ.filter (fun i => unorderedTree w i = 0) = (ltrMinima ⇑w).image ⇑w := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_image, ltrMinima, unorderedTree_eq_zero_iff]
  constructor
  · intro h
    exact ⟨w.symm i, fun j hj => by simpa using h j hj, by simp⟩
  · rintro ⟨q, hq, rfl⟩ j hj
    simpa using hq j (by simpa using hj)

/-- If `w q < w (q + 1)`, then the parent of `w (q + 1)` in `T'(w)` is `w q`. -/
theorem unorderedTree_apply_succ_of_lt (w : Equiv.Perm (Fin n)) {q : Fin n} (hq : q.val + 1 < n)
    (hlt : w q < w ⟨q.val + 1, hq⟩) : unorderedTree w (w ⟨q.val + 1, hq⟩) = (w q).val + 1 := by
  set r : Fin n := ⟨q.val + 1, hq⟩
  simp only [unorderedTree]
  have hmem : q ∈ univ.filter fun x : Fin n => x < w.symm (w r) ∧ w x < w r := by
    simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    exact ⟨Fin.lt_def.2 (Nat.lt_succ_self _), hlt⟩
  have hmax : Finset.max' _ ⟨q, hmem⟩ = q := by
    refine le_antisymm ?_ (Finset.le_max' _ _ hmem)
    have hm := Finset.max'_mem _ ⟨q, hmem⟩
    rw [mem_filter] at hm
    exact Fin.le_def.2
      (Nat.lt_succ_iff.1 (Fin.lt_def.1 (lt_of_lt_of_eq hm.2.1 (w.symm_apply_apply r))))
  rw [dif_pos ⟨q, hmem⟩, hmax]

/-- The endpoints of `T'(w)` are the elements `w_i` with `i ∈ D(w)` or `i = n`. -/
@[enumerative_combinatorics "lem_1_5_p53_endpoints"]
theorem endpoints_unorderedTree (w : Equiv.Perm (Fin n)) :
    univ.filter (fun i : Fin n => ∀ j, unorderedTree w j ≠ i.val + 1) =
      (univ.filter fun q : Fin n => q.val + 1 ∈ descentSet ⇑w ∨ q.val + 1 = n).image ⇑w := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    obtain ⟨q, rfl⟩ := w.surjective i
    refine ⟨q, ?_, rfl⟩
    by_contra hc
    obtain ⟨hd, hn⟩ := not_or.mp hc
    have hlt : q.val + 1 < n := by
      have := q.isLt
      omega
    refine h _ (unorderedTree_apply_succ_of_lt w hlt (lt_of_not_ge fun hle => hd ?_))
    simp only [descentSet, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨q, ⟨⟨q.val + 1, hlt⟩, rfl, lt_of_le_of_ne hle fun he => ?_⟩, rfl⟩
    have := congrArg Fin.val (w.injective he)
    simp at this
  · rintro ⟨q, hq, rfl⟩ j hj
    obtain ⟨jj, hjj, hjm, hpos, hiff⟩ := exists_of_unorderedTree_eq_succ w j hj
    have hjjq : jj = w q := Fin.ext hjj
    rw [hjjq] at hjm hpos hiff
    simp only [Equiv.symm_apply_apply] at hpos hiff
    rcases hq with hd | hn
    · simp only [descentSet, mem_image, mem_filter, mem_univ, true_and] at hd
      obtain ⟨q', ⟨r, hr, hwr⟩, hq'⟩ := hd
      have hq'q : q' = q := Fin.ext (by omega)
      subst hq'q
      have hrj : r ≤ w.symm j := by
        rw [Fin.lt_def] at hpos
        rw [Fin.le_def]
        omega
      rcases hrj.lt_or_eq with hl | he
      · have := (hiff (w r) (hwr.trans hjm)).1 (by simpa using hl)
        simp only [Equiv.symm_apply_apply] at this
        rcases this with he' | hl'
        · have := congrArg Fin.val (w.injective he')
          omega
        · rw [Fin.lt_def] at hl'
          omega
      · rw [he] at hwr
        simp only [Equiv.apply_symm_apply] at hwr
        exact absurd (hwr.trans hjm) (lt_irrefl _)
    · rw [Fin.lt_def] at hpos
      have := (w.symm j).isLt
      omega

/-- Reversing the positions of a sequence does not change how many of its entries vanish. -/
theorem card_filter_rev_eq_zero (f : Fin n → ℕ) :
    (univ.filter fun i : Fin n => f i.rev = 0).card = (univ.filter fun i => f i = 0).card := by
  refine Finset.card_nbij' Fin.rev Fin.rev ?_ ?_ ?_ ?_ <;> intro i <;> simp

/-- Proposition 1.5.5(b): the increasing trees on `{0, …, n}` whose root has exactly `k`
successors are counted by the signless Stirling number `c(n, k)`. -/
@[enumerative_combinatorics "prop_1_5_5b"]
theorem card_increasingTrees_root (n k : ℕ) :
    ((increasingTrees n).filter fun p => (univ.filter fun i => p i = 0).card = k).card =
      Nat.stirlingFirst n k := by
  rw [← card_filter_card_eq_zero_eq_stirlingFirst n k]
  refine Finset.card_nbij' (fun p i => p i.rev) (fun a i => a i.rev) ?_ ?_ (fun _ _ => by simp)
    (fun _ _ => by simp)
  all_goals
    intro p hp
    simp only [coe_filter, increasingTrees, Fintype.mem_piFinset, mem_range,
      Set.mem_ofPred_eq] at hp ⊢
    refine ⟨fun i => ?_, by rw [card_filter_rev_eq_zero p, hp.2]⟩
    have := hp.1 i.rev
    rw [Fin.val_rev] at this
    omega

/-- Counting increasing trees by a property is counting permutations `w` by that property of
`T'(w)`. -/
theorem card_filter_increasingTrees (P : (Fin n → ℕ) → Prop) [DecidablePred P] :
    ((increasingTrees n).filter P).card =
      (univ.filter fun w : Equiv.Perm (Fin n) => P (unorderedTree w)).card := by
  symm
  refine Finset.card_nbij unorderedTree ?_ ?_ ?_
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact ⟨unorderedTree_mem_increasingTrees w, hw⟩
  · exact fun w _ v _ h => unorderedTree_injective h
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq] at hp
    obtain ⟨w, -, rfl⟩ := bijOn_unorderedTree.2.2 (Finset.mem_coe.2 hp.1)
    exact ⟨w, by simpa using hp.2, rfl⟩

/-- For `n ≥ 1`, the tree `T'(w)` has `des(w) + 1` endpoints. -/
theorem card_endpoints_unorderedTree (hn : 1 ≤ n) (w : Equiv.Perm (Fin n)) :
    (univ.filter fun i : Fin n => ∀ j, unorderedTree w j ≠ i.val + 1).card = des ⇑w + 1 := by
  rw [endpoints_unorderedTree, card_image_of_injective _ w.injective, des]
  have hinj : Function.Injective fun q : Fin n => q.val + 1 := fun a b h =>
    Fin.ext (by simpa using h)
  have himg : (univ.filter fun q : Fin n => q.val + 1 ∈ descentSet ⇑w ∨ q.val + 1 = n).image
      (fun q : Fin n => q.val + 1) = insert n (descentSet ⇑w) := by
    ext m
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq.symm
    · rintro (rfl | hm)
      · exact ⟨⟨m - 1, by omega⟩, Or.inr (by simp; omega), by simp; omega⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hm
        exact ⟨i, Or.inl hm, rfl⟩
  have hnD : n ∉ descentSet ⇑w := by
    intro h
    simp only [descentSet, mem_image, mem_filter, mem_univ, true_and] at h
    obtain ⟨i, ⟨j, hj, -⟩, hi⟩ := h
    have := j.isLt
    omega
  rw [← card_image_of_injective _ hinj, himg, card_insert_of_notMem hnD]

/-- Proposition 1.5.5(c): the increasing trees on `{0, …, n}` with exactly `k` endpoints are
counted by the Eulerian number `A(n, k)`. -/
@[enumerative_combinatorics "prop_1_5_5c"]
theorem card_increasingTrees_endpoints (n k : ℕ) :
    ((increasingTrees n).filter fun p =>
        (univ.filter fun i : Fin n => ∀ j, p j ≠ i.val + 1).card = k).card = eulerian n k := by
  rw [card_filter_increasingTrees]
  rcases n with _ | d
  · rcases k with _ | k <;> simp [eulerian, eulerianPoly, Polynomial.coeff_one]
  · rw [eulerian, eulerianPoly, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    refine Finset.filter_congr fun w _ => ?_
    rw [card_endpoints_unorderedTree (by omega)]
    omega

end EnumerativeCombinatorics
