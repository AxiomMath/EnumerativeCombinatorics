/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic

/-!
# `S`-bracketings and plane `S`-trees

Unique readability of `S`-bracketings and the bijection (i)↔(iii) of Proposition 6.2.1 between
plane `S`-trees and `S`-bracketings (Stanley, *Enumerative Combinatorics* Vol. 2, pp. 169-170).

A plane tree is sent to the bracketing `x` if it is a single vertex, and to `(W₁ ⋯ W_k)` if its
root has subtrees `τ₁, …, τ_k` with bracketings `W₁, …, W_k`.

## Main definitions

* `toBracketing`: the bracketing of a plane tree.

## Main results

* `IsSBracketing.eq_of_flatten_eq`: a word is a concatenation of `S`-bracketings in
  at most one way.
* `exists_bijOn_sTrees_sBracketings`: Proposition 6.2.1, (i)↔(iii).

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {S : Set ℕ} {n m : ℕ}

/-! ### Unique readability -/

/-- An `S`-bracketing is nonempty and does not begin with a right parenthesis. -/
theorem IsSBracketing.exists_cons {w : List BracketLetter} (hw : IsSBracketing S w) :
    ∃ c r, w = c :: r ∧ c ≠ .rp := by
  cases hw with
  | letter => exact ⟨_, _, rfl, by decide⟩
  | op ws _ _ => exact ⟨_, _, rfl, by decide⟩

/-- The forest step of unique readability: if two sequences of `S`-bracketings, each followed by
a right parenthesis, begin the same word, then they agree, given that unique readability holds
for the members of the first sequence. -/
theorem flatten_append_rp_eq {ws ws' : List (List BracketLetter)} {r r' : List BracketLetter}
    (hws : ∀ w ∈ ws, IsSBracketing S w)
    (H : ∀ w ∈ ws, ∀ v r r' : List BracketLetter, IsSBracketing S v → w ++ r = v ++ r' →
      w = v ∧ r = r')
    (hws' : ∀ w ∈ ws', IsSBracketing S w)
    (h : ws.flatten ++ .rp :: r = ws'.flatten ++ .rp :: r') : ws = ws' ∧ r = r' := by
  induction ws generalizing ws' with
  | nil =>
    cases ws' with
    | nil => simpa using h
    | cons w' ws'' =>
      obtain ⟨c, s, rfl, hc⟩ := IsSBracketing.exists_cons (hws' w' (by simp))
      simp only [List.flatten_nil, List.nil_append, List.flatten_cons, List.cons_append,
        List.append_assoc, List.cons.injEq] at h
      exact absurd h.1.symm hc
  | cons w ws ih =>
    cases ws' with
    | nil =>
      obtain ⟨c, s, rfl, hc⟩ := IsSBracketing.exists_cons (hws w (by simp))
      simp only [List.flatten_nil, List.nil_append, List.flatten_cons, List.cons_append,
        List.append_assoc, List.cons.injEq] at h
      exact absurd h.1 hc
    | cons w' ws'' =>
      simp only [List.flatten_cons, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := H w (by simp) _ _ _ (hws' w' (by simp)) h
      obtain ⟨rfl, rfl⟩ := ih (fun v hv => hws v (by simp [hv]))
        (fun v hv => H v (by simp [hv])) (fun v hv => hws' v (by simp [hv])) h'
      exact ⟨rfl, rfl⟩

/-- An `S`-bracketing is not a proper prefix of another: if `u r = v r'` for `S`-bracketings
`u, v`, then `u = v` and `r = r'`. -/
theorem IsSBracketing.eq_of_append_eq {u : List BracketLetter} (hu : IsSBracketing S u) :
    ∀ v r r' : List BracketLetter, IsSBracketing S v → u ++ r = v ++ r' → u = v ∧ r = r' := by
  induction hu with
  | letter =>
    intro v r r' hv h
    cases hv with
    | letter => simpa using h
    | op ws' _ _ => simp at h
  | op ws _ hws ih =>
    intro v r r' hv h
    cases hv with
    | letter => simp at h
    | op ws' _ hws' =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := flatten_append_rp_eq hws ih hws' h
      exact ⟨rfl, rfl⟩

/-- Unique readability of `S`-bracketings (proof of Proposition 6.2.1, p. 170): a word is the
concatenation of a sequence of `S`-bracketings in at most one way. -/
@[enumerative_combinatorics "lem_6_2_p170_bracketing_unique_readability"]
theorem IsSBracketing.eq_of_flatten_eq {ws ws' : List (List BracketLetter)}
    (hws : ∀ w ∈ ws, IsSBracketing S w) (hws' : ∀ w ∈ ws', IsSBracketing S w)
    (h : ws.flatten = ws'.flatten) : ws = ws' :=
  (flatten_append_rp_eq (r := []) (r' := []) hws
    (fun w hw => IsSBracketing.eq_of_append_eq (hws w hw)) hws' (by rw [h])).1

/-! ### The bracketing of a plane tree -/

mutual

/-- The bracketing of a plane tree: `x` for a single vertex, `(W₁ ⋯ W_k)` for a root with
subtrees of bracketings `W₁, …, W_k`. -/
def toBracketing : PlaneTree → List BracketLetter
  | .node [] => [.x]
  | .node (t :: ts) => .lp :: forestToBracketing (t :: ts) ++ [.rp]

/-- The concatenated bracketings of the components of a plane forest. -/
def forestToBracketing : PlaneForest → List BracketLetter
  | [] => []
  | t :: ts => toBracketing t ++ forestToBracketing ts

end

/-- The bracketing of a plane forest is the concatenation of the bracketings of its trees. -/
theorem forestToBracketing_eq (σ : PlaneForest) :
    forestToBracketing σ = (σ.map toBracketing).flatten := by
  induction σ with
  | nil => simp [forestToBracketing]
  | cons t ts ih => simp [forestToBracketing, ih]

/-- The bracketing of a plane tree whose root has subtrees `ts ≠ []` is `(` followed by the
concatenated bracketings of `ts`, followed by `)`. -/
theorem toBracketing_node {ts : List PlaneTree} (h : ts ≠ []) :
    toBracketing (.node ts) = .lp :: (ts.map toBracketing).flatten ++ [.rp] := by
  obtain ⟨t, ts, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [toBracketing, forestToBracketing_eq]

mutual

/-- The number of letters `x` in the bracketing of a plane tree is its number of endpoints. -/
theorem count_x_toBracketing : ∀ t : PlaneTree, (toBracketing t).count .x = t.typeCount 0
  | .node [] => by simp [toBracketing, PlaneTree.typeCount, PlaneTree.forestTypeCount]
  | .node (t :: ts) => by
    rw [toBracketing, PlaneTree.typeCount]
    simp [count_x_forestToBracketing (t :: ts)]

/-- The number of letters `x` in the bracketing of a plane forest is its number of endpoints. -/
theorem count_x_forestToBracketing :
    ∀ σ : PlaneForest, (forestToBracketing σ).count .x = PlaneTree.forestTypeCount 0 σ
  | [] => by simp [forestToBracketing, PlaneTree.forestTypeCount]
  | t :: ts => by
    rw [forestToBracketing, PlaneTree.forestTypeCount, List.count_append, count_x_toBracketing t,
      count_x_forestToBracketing ts]

end

mutual

/-- The number of left parentheses in the bracketing of a plane tree, plus its number of endpoints,
is its number of vertices. -/
theorem count_lp_toBracketing_add :
    ∀ t : PlaneTree, (toBracketing t).count .lp + t.typeCount 0 = t.numVertices
  | .node [] => by
    simp [toBracketing, PlaneTree.typeCount, PlaneTree.forestTypeCount, PlaneTree.numVertices,
      PlaneTree.forestNumVertices]
  | .node (t :: ts) => by
    have := count_lp_forestToBracketing_add (t :: ts)
    rw [toBracketing, PlaneTree.typeCount, PlaneTree.numVertices]
    simp
    omega

/-- The number of left parentheses in the bracketing of a plane forest, plus its number of
endpoints, is its number of vertices. -/
theorem count_lp_forestToBracketing_add :
    ∀ σ : PlaneForest, (forestToBracketing σ).count .lp + PlaneTree.forestTypeCount 0 σ =
      PlaneTree.forestNumVertices σ
  | [] => by simp [forestToBracketing, PlaneTree.forestTypeCount, PlaneTree.forestNumVertices]
  | t :: ts => by
    have := count_lp_toBracketing_add t
    have := count_lp_forestToBracketing_add ts
    rw [forestToBracketing, PlaneTree.forestTypeCount, PlaneTree.forestNumVertices,
      List.count_append]
    omega

end

/-! ### Plane `S`-trees -/

/-- A plane forest has no vertex of degree `i` iff none of its trees has one. -/
theorem forestTypeCount_eq_zero_iff (i : ℕ) (σ : PlaneForest) :
    PlaneTree.forestTypeCount i σ = 0 ↔ ∀ t ∈ σ, t.typeCount i = 0 := by
  induction σ with
  | nil => simp [PlaneTree.forestTypeCount]
  | cons t ts ih => simp [PlaneTree.forestTypeCount, ih]

/-- A plane tree is an `S`-tree iff its root has degree `0` or a degree in `S`, and its subtrees
are `S`-trees. -/
theorem isSTree_node_iff (ts : List PlaneTree) :
    IsSTree S (.node ts) ↔ (ts = [] ∨ ts.length ∈ S) ∧ ∀ t ∈ ts, IsSTree S t := by
  simp only [IsSTree, PlaneTree.typeCount, Nat.add_eq_zero_iff, ite_eq_right_iff,
    one_ne_zero, imp_false, forestTypeCount_eq_zero_iff]
  grind [List.length_pos_iff]

mutual

/-- The bracketing of a plane `S`-tree is an `S`-bracketing. -/
theorem isSBracketing_toBracketing : ∀ t : PlaneTree, IsSTree S t →
    IsSBracketing S (toBracketing t)
  | .node [], _ => .letter
  | .node (t :: ts), h => by
    rw [isSTree_node_iff] at h
    rw [toBracketing, forestToBracketing_eq]
    refine .op _ ?_ (isSBracketing_forestToBracketing (t :: ts) h.2)
    rw [List.length_map]
    exact h.1.resolve_left (List.cons_ne_nil _ _)

/-- The bracketings of the trees of a plane forest of `S`-trees are `S`-bracketings. -/
theorem isSBracketing_forestToBracketing : ∀ σ : PlaneForest, (∀ t ∈ σ, IsSTree S t) →
    ∀ w ∈ σ.map toBracketing, IsSBracketing S w
  | [], _ => by simp
  | t :: ts, h => by
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨isSBracketing_toBracketing t (h t (by simp)),
      isSBracketing_forestToBracketing ts (fun s hs => h s (by simp [hs]))⟩

end

/-- Every plane tree has a bracketing, with arbitrary arities. -/
theorem isSBracketing_univ_toBracketing (t : PlaneTree) :
    IsSBracketing Set.univ (toBracketing t) :=
  isSBracketing_toBracketing t (fun _ _ h => absurd (Set.mem_univ _) h)

mutual

/-- Distinct plane trees have distinct bracketings. -/
theorem toBracketing_injective : ∀ t t' : PlaneTree, toBracketing t = toBracketing t' → t = t'
  | .node [], .node [], _ => rfl
  | .node [], .node (_ :: _), h => by simp [toBracketing] at h
  | .node (_ :: _), .node [], h => by simp [toBracketing] at h
  | .node (t :: ts), .node (s :: ss), h => by
    rw [toBracketing, toBracketing, forestToBracketing_eq, forestToBracketing_eq] at h
    simp only [List.cons_append, List.cons.injEq, List.append_cancel_right_eq, true_and] at h
    rw [forestToBracketing_injective (t :: ts) (s :: ss) (IsSBracketing.eq_of_flatten_eq
      (List.forall_mem_map.2 fun u _ => isSBracketing_univ_toBracketing u)
      (List.forall_mem_map.2 fun u _ => isSBracketing_univ_toBracketing u) h)]

/-- Plane forests with the same lists of tree bracketings are equal. -/
theorem forestToBracketing_injective : ∀ σ σ' : PlaneForest,
    σ.map toBracketing = σ'.map toBracketing → σ = σ'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | t :: ts, s :: ss, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [toBracketing_injective t s h.1, forestToBracketing_injective ts ss h.2]

end

/-- If every element of `l` is `f b` for some `b` satisfying `p`, then `l = l'.map f` for a list
`l'` all of whose elements satisfy `p`. -/
theorem exists_list_of_forall_mem {α β : Type*} {p : β → Prop} {f : β → α} :
    ∀ l : List α, (∀ a ∈ l, ∃ b, p b ∧ f b = a) → ∃ l' : List β, (∀ b ∈ l', p b) ∧ l'.map f = l
  | [], _ => ⟨[], by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb, rfl⟩ := h a (by simp)
    obtain ⟨l', hl', rfl⟩ := exists_list_of_forall_mem l (fun c hc => h c (by simp [hc]))
    exact ⟨b :: l', List.forall_mem_cons.2 ⟨hb, hl'⟩, rfl⟩

/-- Every `S`-bracketing is the bracketing of a plane `S`-tree, for `0 ∉ S`. -/
theorem exists_isSTree_toBracketing_eq (hS : 0 ∉ S) {w : List BracketLetter}
    (hw : IsSBracketing S w) : ∃ t, IsSTree S t ∧ toBracketing t = w := by
  induction hw with
  | letter => exact ⟨.node [], (isSTree_node_iff _).2 ⟨Or.inl rfl, by simp⟩, rfl⟩
  | op ws hlen _ ih =>
    obtain ⟨ts, hts, rfl⟩ := exists_list_of_forall_mem ws ih
    rw [List.length_map] at hlen
    have hne : ts ≠ [] := by
      rintro rfl
      exact hS hlen
    exact ⟨.node ts, (isSTree_node_iff _).2 ⟨Or.inr hlen, hts⟩, toBracketing_node hne⟩

-- The tagged statement names this hypothesis; the proof does not need it.
set_option linter.unusedVariables false in
/-- Proposition 6.2.1, (i)↔(iii): for `S ⊆ ℙ` and `n, m ∈ ℙ` there is a bijection from the plane
`S`-trees with `n` vertices and `m` endpoints onto the bracketings of a word of length `m` subject
to `n - m` operations of arities in `S`. -/
@[enumerative_combinatorics "prop_6_2_1b"]
theorem exists_bijOn_sTrees_sBracketings (hS : 0 ∉ S) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ f : PlaneTree → List BracketLetter, Set.BijOn f (sTrees S n m) (sBracketings S n m) := by
  refine ⟨toBracketing, ?_, fun t _ t' _ h => toBracketing_injective t t' h, ?_⟩
  · rintro t ⟨hT, hN, hM⟩
    have := count_lp_toBracketing_add t
    exact ⟨isSBracketing_toBracketing t hT, by rw [count_x_toBracketing, hM], by omega⟩
  · rintro w ⟨hw, hx, hlp⟩
    obtain ⟨t, hT, rfl⟩ := exists_isSTree_toBracketing_eq hS hw
    have hadd := count_lp_toBracketing_add t
    rw [count_x_toBracketing] at hx
    have hmn : m ≤ n := by
      by_contra hc
      have h0 : (toBracketing t).count .lp = 0 := by omega
      obtain ⟨ts⟩ := t
      cases ts with
      | nil =>
        simp [PlaneTree.typeCount, PlaneTree.forestTypeCount] at hx
        omega
      | cons _ _ => simp [toBracketing] at h0
    exact ⟨t, ⟨hT, by omega, hx⟩, rfl⟩

end EnumerativeCombinatorics
