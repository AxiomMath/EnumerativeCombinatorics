/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.Dissection.TreeInvariants

/-!
# Gluing dissections (proof of Proposition 6.2.1(vi), p. 170)

Translation invariance of visibility and of the tree of a dissection, gluing dissections along
a root region, and surjectivity of the tree map onto plane `S`-trees.

## Main results

* `mem_visibleVertices_shift_iff`: visibility is invariant under translation.
* `dissectionTree_shift`: the tree of a chord is invariant under translation.
* `visibleVertices_glue`: the vertices visible from `(0, m)` in a glued dissection are
  the vertices of the root region.
* `not_crosses_glue`: a glued dissection of noncrossing blocks is noncrossing.
* `exists_glue_of_blocks`: the dissections of the subtrees of a root glue to a
  dissection of the whole tree, from which every plane `S`-tree is the tree of a dissection
  (`exists_dissectionTree_eq`, in `EnumerativeCombinatorics.Tree.Dissection.Bijection`).

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- Visibility is local and invariant under translation (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_visible_shift"]
theorem mem_visibleVertices_shift_iff {D D' : Finset (ℕ × ℕ)} {a b : ℕ} (h : ℕ) (hab : a ≤ b)
    (hDD' : ∀ d : ℕ × ℕ, a ≤ d.1 → d.1 < d.2 → d.2 ≤ b → d ≠ (a, b) →
      (d ∈ D ↔ (d.1 + h, d.2 + h) ∈ D')) (v : ℕ) :
    v ∈ visibleVertices D (a, b) ↔ v + h ∈ visibleVertices D' (a + h, b + h) := by
  have _hab := hab
  simp only [visibleVertices, Finset.mem_filter, Finset.mem_Icc, not_exists, not_and]
  constructor
  · rintro ⟨⟨hav, hvb⟩, hv⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rintro ⟨p', q'⟩ hd' hne hp hq hpv hvq
    simp only at hp hq hpv hvq
    have hmem := (hDD' (p' - h, q' - h) (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp only [ne_eq, Prod.mk.injEq] at hne ⊢; omega)).2
      (by simpa [show p' - h + h = p' by omega, show q' - h + h = q' by omega] using hd')
    exact hv _ hmem (by simp only [ne_eq, Prod.mk.injEq] at hne ⊢; omega) (by simp; omega)
      (by simp; omega) (by simp; omega) (by simp; omega)
  · rintro ⟨⟨hav, hvb⟩, hv⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rintro ⟨p, q⟩ hd hne hp hq hpv hvq
    simp only at hp hq hpv hvq
    have hmem := (hDD' (p, q) hp (by simp; omega) hq hne).1 hd
    exact hv _ hmem (by simp only [ne_eq, Prod.mk.injEq] at hne ⊢; omega) (by simp; omega)
      (by simp; omega) (by simp; omega) (by simp; omega)

/-- The vertices visible from a translated chord are the translated visible vertices. -/
theorem visibleVertices_shift_eq_map {D D' : Finset (ℕ × ℕ)} {a b : ℕ} (h : ℕ) (hab : a ≤ b)
    (hDD' : ∀ d : ℕ × ℕ, a ≤ d.1 → d.1 < d.2 → d.2 ≤ b → d ≠ (a, b) →
      (d ∈ D ↔ (d.1 + h, d.2 + h) ∈ D')) :
    visibleVertices D' (a + h, b + h) = (visibleVertices D (a, b)).map (addRightEmbedding h) := by
  ext w
  simp only [Finset.mem_map, addRightEmbedding_apply]
  constructor
  · intro hw
    have hw' : a + h ≤ w := (Finset.mem_Icc.1 (Finset.mem_filter.1 hw).1).1
    refine ⟨w - h, ?_, by omega⟩
    rw [mem_visibleVertices_shift_iff h hab hDD', show w - h + h = w by omega]
    exact hw
  · rintro ⟨v, hv, rfl⟩
    exact (mem_visibleVertices_shift_iff h hab hDD' v).1 hv

/-- Consecutive entries of a list pairwise related by `R` are related by `R`. -/
theorem rel_of_mem_zip_tail {α : Type*} {R : α → α → Prop} {l : List α} (hl : l.Pairwise R)
    {p : α × α} (hp : p ∈ l.zip l.tail) : R p.1 p.2 := by
  induction l with
  | nil => simp at hp
  | cons x t ih =>
    cases t with
    | nil => simp at hp
    | cons y t =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact List.rel_of_pairwise_cons hl (by simp)
      · exact ih (List.Pairwise.of_cons hl) (by simpa using hp)

/-- The entries of `l.zip l.tail` are pairs of entries of `l`. -/
theorem mem_of_mem_zip_tail {α : Type*} {l : List α} {p : α × α} (hp : p ∈ l.zip l.tail) :
    p.1 ∈ l ∧ p.2 ∈ l :=
  ⟨List.of_mem_zip hp |>.1, List.mem_of_mem_tail (List.of_mem_zip hp).2⟩

/-- The tree of a dissection is local and invariant under translation (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_tree_shift"]
theorem dissectionTree_shift {D D' : Finset (ℕ × ℕ)} {μ μ' : ℕ × ℕ →₀ ℕ} {a b : ℕ} (h : ℕ)
    (hab : a < b)
    (hDD' : ∀ d : ℕ × ℕ, a ≤ d.1 → d.1 < d.2 → d.2 ≤ b → d ≠ (a, b) →
      (d ∈ D ↔ (d.1 + h, d.2 + h) ∈ D'))
    (hμμ' : ∀ d : ℕ × ℕ, a ≤ d.1 → d.1 < d.2 → d.2 ≤ b → μ d = μ' (d.1 + h, d.2 + h)) :
    dissectionTree D μ (a, b) = dissectionTree D' μ' (a + h, b + h) := by
  induction hn : b - a using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  have hvis := visibleVertices_shift_eq_map h hab.le hDD'
  have hsort : (visibleVertices D' (a + h, b + h)).sort (· ≤ ·) =
      ((visibleVertices D (a, b)).sort (· ≤ ·)).map (· + h) := by
    rw [hvis, ← Finset.map_sort (addRightEmbedding h) _ (· ≤ ·) (· ≤ ·)]
    · rfl
    · intro x _ y _
      simp
  rw [dissectionTree.eq_def D μ (a, b), dissectionTree.eq_def D' μ' (a + h, b + h)]
  simp only
  rw [hsort, ← hμμ' (a, b) le_rfl hab le_rfl, List.length_map]
  congr 1
  split_ifs with hlen
  · rfl
  congr 1
  rw [← List.map_tail, List.zip_map, List.map_map]
  apply List.map_congr_left
  intro p hp
  have hlt := rel_of_mem_zip_tail (List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort _)) hp
  obtain ⟨hp1, hp2⟩ := mem_of_mem_zip_tail hp
  rw [Finset.mem_sort] at hp1 hp2
  have hp1' := Finset.mem_Icc.1 (Finset.mem_filter.1 hp1).1
  have hp2' := Finset.mem_Icc.1 (Finset.mem_filter.1 hp2).1
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Nat.add_sub_add_right]
  split_ifs with hguard
  · refine ih (p.2 - p.1) (by omega) hlt ?_ ?_ rfl
    · intro d hd1 hd12 hd2 hne
      refine hDD' d (by omega) hd12 (by omega) ?_
      rintro rfl
      simp only at hd1 hd2
      omega
    · intro d hd1 hd12 hd2
      exact hμμ' d (by omega) hd12 (by omega)
  · rfl

/-- If `v 0 = 0`, `x < v k` and `x` is none of `v 0, …, v k`, then `x` lies strictly between two
consecutive values `v i < x < v (i + 1)`. -/
theorem exists_lt_lt_of_forall_ne {k x : ℕ} {v : ℕ → ℕ} (hv0 : v 0 = 0) (hx : x < v k)
    (hne : ∀ i < k + 1, v i ≠ x) : ∃ i < k, v i < x ∧ x < v (i + 1) := by
  classical
  have hP : ∃ j, j ≤ k ∧ x < v j := ⟨k, le_rfl, hx⟩
  obtain ⟨hjk, hxj⟩ := Nat.find_spec hP
  have hj0 : Nat.find hP ≠ 0 := fun h0 => by
    rw [h0, hv0] at hxj
    omega
  have hmin := Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega)
  push Not at hmin
  refine ⟨Nat.find hP - 1, by omega, lt_of_le_of_ne (hmin (by omega)) (hne _ (by omega)), ?_⟩
  rwa [show Nat.find hP - 1 + 1 = Nat.find hP by omega]

/-- The vertices visible from the root edge of a dissection glued from blocks
`[v i, v (i + 1)]` are the `v i` (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_glue_visible"]
theorem visibleVertices_glue {k m : ℕ} {v : ℕ → ℕ} {D : Finset (ℕ × ℕ)} (hk : 2 ≤ k)
    (hv0 : v 0 = 0) (hvk : v k = m) (hv : ∀ i < k, v i < v (i + 1))
    (hblock : ∀ d ∈ D, ∃ i < k, v i ≤ d.1 ∧ d.1 < d.2 ∧ d.2 ≤ v (i + 1))
    (hlong : ∀ i < k, v i + 2 ≤ v (i + 1) → (v i, v (i + 1)) ∈ D) :
    visibleVertices D (0, m) = (Finset.range (k + 1)).image v := by
  have hmono : StrictMonoOn v (Set.Iic k) := strictMonoOn_Iic_of_lt_succ hv
  have hle : ∀ i ≤ k, ∀ j ≤ k, v i ≤ v j ↔ i ≤ j := fun i hi j hj =>
    hmono.le_iff_le (Set.mem_Iic.2 hi) (Set.mem_Iic.2 hj)
  have hlt : ∀ i ≤ k, ∀ j ≤ k, v i < v j ↔ i < j := fun i hi j hj =>
    hmono.lt_iff_lt (Set.mem_Iic.2 hi) (Set.mem_Iic.2 hj)
  ext x
  simp only [visibleVertices, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_range, not_exists, not_and]
  constructor
  · rintro ⟨⟨-, hxm⟩, hx⟩
    by_contra hne
    push Not at hne
    have hxk : x < v k := lt_of_le_of_ne (hvk ▸ hxm) (hne k (by omega)).symm
    obtain ⟨i, hik, hix, hxi⟩ := exists_lt_lt_of_forall_ne hv0 hxk hne
    refine hx (v i, v (i + 1)) (hlong i hik (by omega)) ?_ (Nat.zero_le _) ?_ hix hxi
    · intro heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have hi0 : i = 0 := by
        rw [← hv0] at h1
        exact le_antisymm ((hle i (by omega) 0 (by omega)).1 h1.le) (Nat.zero_le _)
      subst hi0
      rw [← hvk] at h2
      have := (hle k le_rfl 1 (by omega)).1 h2.symm.le
      omega
    · simp only
      rw [← hvk]
      exact (hle _ (by omega) _ le_rfl).2 (by omega)
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨Nat.zero_le _, ?_⟩, ?_⟩
    · rw [← hvk]
      exact (hle _ (by omega) _ le_rfl).2 (by omega)
    · intro d hd _ _ _ hd1 hd2
      obtain ⟨i, hik, hi1, -, hi2⟩ := hblock d hd
      have h1 : v i < v j := lt_of_le_of_lt hi1 hd1
      have h2 : v j < v (i + 1) := lt_of_lt_of_le hd2 hi2
      rw [hlt _ (by omega) _ (by omega)] at h1 h2
      omega

/-- A set of chords each lying in a block `[v i, v (i + 1)]`, noncrossing within each block, is
noncrossing (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_glue_noncrossing"]
theorem not_crosses_glue {k : ℕ} {v : ℕ → ℕ} {D : Finset (ℕ × ℕ)}
    (hv : ∀ i < k, v i < v (i + 1))
    (hblock : ∀ d ∈ D, ∃ i < k, v i ≤ d.1 ∧ d.1 < d.2 ∧ d.2 ≤ v (i + 1))
    (hloc : ∀ i < k, ∀ d ∈ D, ∀ e ∈ D, v i ≤ d.1 → d.1 < d.2 → d.2 ≤ v (i + 1) →
      v i ≤ e.1 → e.1 < e.2 → e.2 ≤ v (i + 1) → ¬ Crosses d e) :
    ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e := by
  have hmono : ∀ i j, i ≤ j → j ≤ k → v i ≤ v j := fun i j hij hjk =>
    (strictMonoOn_Iic_of_lt_succ hv).monotoneOn (Set.mem_Iic.2 (hij.trans hjk))
      (Set.mem_Iic.2 hjk) hij
  intro d hd e he hde
  obtain ⟨i, hik, hi1, hi12, hi2⟩ := hblock d hd
  obtain ⟨j, hjk, hj1, hj12, hj2⟩ := hblock e he
  obtain ⟨h1, h2, h3⟩ := hde
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := hmono (i + 1) j hij (by omega)
    omega
  · exact hloc i hik d hd e he hi1 hi12 hi2 hj1 hj12 hj2 ⟨h1, h2, h3⟩
  · have := hmono (j + 1) i hij (by omega)
    omega

/-! ### Surjectivity of the tree map -/

/-- The number of sides of the region below `c` is the number of vertices visible from `c`. -/
theorem regionSides_eq_card_visibleVertices (D : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    regionSides D c = (visibleVertices D c).card := rfl

/-- Every plane tree is `⟨ω⟩^[r]` for a tree `ω` whose root does not have degree `1`. -/
theorem exists_eq_iterate_node (τ : PlaneTree) :
    ∃ (r : ℕ) (σs : List PlaneTree), σs.length ≠ 1 ∧
      τ = (fun t => PlaneTree.node [t])^[r] (PlaneTree.node σs) := by
  induction hn : τ.numVertices using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
  obtain ⟨ts⟩ := τ
  by_cases h1 : ts.length = 1
  · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 h1
    obtain ⟨r, σs, hσ, rfl⟩ := ih t.numVertices
      (by rw [← hn]; simp [PlaneTree.numVertices, PlaneTree.forestNumVertices]) t rfl
    exact ⟨r + 1, σs, hσ, by rw [Function.iterate_succ_apply']⟩
  · exact ⟨0, ts, h1, rfl⟩

/-- The number of vertices of degree `i` in a forest is the sum of those in its trees. -/
theorem forestTypeCount_eq_sum (i : ℕ) (ts : List PlaneTree) :
    PlaneTree.forestTypeCount i ts =
      ∑ j ∈ range ts.length, (ts.getD j (.node [])).typeCount i := by
  induction ts with
  | nil => simp [PlaneTree.forestTypeCount]
  | cons t ts ih =>
    rw [PlaneTree.forestTypeCount, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-- The number of vertices of a forest is the sum of the numbers of vertices of its trees. -/
theorem forestNumVertices_eq_sum (ts : List PlaneTree) :
    PlaneTree.forestNumVertices ts =
      ∑ j ∈ range ts.length, (ts.getD j (.node [])).numVertices := by
  induction ts with
  | nil => simp [PlaneTree.forestNumVertices]
  | cons t ts ih =>
    rw [PlaneTree.forestNumVertices, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-- Mapping `j ↦ l.getD j x` over `[0, l.length)` recovers `l`. -/
theorem map_getD_range {α : Type*} (l : List α) (x : α) :
    (List.range l.length).map (fun j => l.getD j x) = l := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp [List.getElem?_eq_getElem h2]

/-- The consecutive pairs of `f 0, …, f k` are `(f j, f (j + 1))` for `j < k`. -/
theorem zip_tail_map_range {α : Type*} (f : ℕ → α) (k : ℕ) :
    ((List.range (k + 1)).map f).zip ((List.range (k + 1)).map f).tail =
      (List.range k).map fun j => (f j, f (j + 1)) := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp [List.getElem_zip, List.getElem_tail]

/-- A plane `S`-tree `σ` with `ℓ = r₀(σ)` endpoints is the tree of a dissection of the
`(ℓ + 1)`-gon satisfying the `sDissections` conditions, where the root chord is counted only
when `2 ≤ ℓ`. -/
theorem exists_dissectionTree_eq_of_isSTree {S : Set ℕ} {σ : PlaneTree} (hσ : IsSTree S σ)
    (ih : 2 ≤ σ.typeCount 0 → ∃ p ∈ sDissections S σ.numVertices (σ.typeCount 0),
      dissectionTree p.1 p.2 (0, σ.typeCount 0) = σ) :
    ∃ p : Finset (ℕ × ℕ) × (ℕ × ℕ →₀ ℕ),
      (∀ d ∈ p.1, IsPolygonDiagonal (σ.typeCount 0) d) ∧ (∀ d ∈ p.1, ∀ e ∈ p.1, ¬ Crosses d e) ∧
      (∀ c ∈ p.2.support, c ∈ p.1 ∨ IsPolygonEdge (σ.typeCount 0) c) ∧
      (2 ≤ σ.typeCount 0 → ∀ c ∈ insert (0, σ.typeCount 0) p.1, regionSides p.1 c - 1 ∈ S) ∧
      (p.2 ≠ 0 → 1 ∈ S) ∧
      p.1.card + (if 2 ≤ σ.typeCount 0 then 1 else 0) + p.2.sum (fun _ x => x) +
        σ.typeCount 0 = σ.numVertices ∧
      dissectionTree p.1 p.2 (0, σ.typeCount 0) = σ := by
  have h1 := PlaneTree.one_le_typeCount_zero σ
  rcases (show σ.typeCount 0 = 1 ∨ 2 ≤ σ.typeCount 0 by omega) with hℓ | hℓ
  · have hpath := PlaneTree.eq_iterate_of_typeCount_zero_eq_one hℓ
    have hN : 1 ≤ σ.numVertices := by
      obtain ⟨ts⟩ := σ
      simp [PlaneTree.numVertices]
    refine ⟨(∅, Finsupp.single (0, 1) (σ.numVertices - 1)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro c hc
      right
      rw [Finsupp.mem_support_iff] at hc
      have : c = (0, 1) := by
        by_contra hne
        exact hc (Finsupp.single_eq_of_ne hne)
      subst this
      left
      simp [hℓ]
    · intro h2
      omega
    · intro hne
      by_contra h1S
      have hne' : σ.numVertices - 1 ≠ 0 := by
        intro h0
        apply hne
        simp [h0]
      have := hσ 1 le_rfl h1S
      rw [hpath, typeCount_iterate_node] at this
      simp at this
      omega
    · simp only [hℓ, Finsupp.sum_single_index, Finset.card_empty]
      simp
      omega
    · simp only [hℓ]
      rw [dissectionTree.eq_def]
      have hvis : visibleVertices ∅ (0, 1) = {0, 1} := by
        ext x
        simp only [visibleVertices, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
          false_and, exists_false, not_false_eq_true, and_true, Finset.mem_insert,
          Finset.mem_singleton]
        omega
      simp only [hvis]
      rw [if_pos (by simp), Finsupp.single_eq_same]
      exact hpath.symm
  · obtain ⟨p, hp, htree⟩ := ih hℓ
    obtain ⟨ha, hb, hc, hd, he, hf⟩ := hp
    refine ⟨p, ha, hb, hc, fun _ => hd, he, ?_, htree⟩
    rw [if_pos hℓ]
    omega

/-! ### Gluing dissections along a root region -/

/-- The translation `(a, b) ↦ (a + s, b + s)` of chords. -/
def chordShift (s : ℕ) : ℕ × ℕ ↪ ℕ × ℕ where
  toFun e := (e.1 + s, e.2 + s)
  inj' x y hxy := by
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (by omega)

/-- `chordShift s` translates both endpoints of a chord by `s`. -/
@[simp]
theorem chordShift_apply (s : ℕ) (e : ℕ × ℕ) : chordShift s e = (e.1 + s, e.2 + s) := rfl

/-- The vertex `ℓ 0 + ⋯ + ℓ (j - 1)` at which the `j`-th block of a gluing starts. -/
def glueVertex (ℓ : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, ℓ i

/-- The chords of the `j`-th block of a gluing: the translate of `E j`, together with the root
chord of the block when the block has at least three vertices. -/
def glueBlock (ℓ : ℕ → ℕ) (E : ℕ → Finset (ℕ × ℕ)) (j : ℕ) : Finset (ℕ × ℕ) :=
  (E j).map (chordShift (glueVertex ℓ j)) ∪
    if 2 ≤ ℓ j then {(glueVertex ℓ j, glueVertex ℓ (j + 1))} else ∅

/-- The chords of the dissection glued from the blocks `0, …, k - 1`. -/
def glueChords (ℓ : ℕ → ℕ) (E : ℕ → Finset (ℕ × ℕ)) (k : ℕ) : Finset (ℕ × ℕ) :=
  (range k).biUnion (glueBlock ℓ E)

/-- The multiplicities of the glued dissection: `r` on the root chord and the translates of the
multiplicities `ν j` of the blocks. -/
noncomputable def glueMult (ℓ : ℕ → ℕ) (ν : ℕ → (ℕ × ℕ →₀ ℕ)) (k r : ℕ) : ℕ × ℕ →₀ ℕ :=
  Finsupp.single (0, glueVertex ℓ k) r +
    ∑ j ∈ range k, (ν j).mapDomain (chordShift (glueVertex ℓ j))

section Glue

variable {S : Set ℕ} {ℓ : ℕ → ℕ} {E : ℕ → Finset (ℕ × ℕ)} {ν : ℕ → (ℕ × ℕ →₀ ℕ)} {k r : ℕ}

/-- The `0`-th block of a gluing starts at vertex `0`. -/
@[simp]
theorem glueVertex_zero (ℓ : ℕ → ℕ) : glueVertex ℓ 0 = 0 := by
  simp [glueVertex]

/-- The `(j + 1)`-th block of a gluing starts `ℓ j` vertices after the `j`-th. -/
theorem glueVertex_succ (ℓ : ℕ → ℕ) (j : ℕ) : glueVertex ℓ (j + 1) = glueVertex ℓ j + ℓ j :=
  sum_range_succ _ _

/-- If every block length is positive, then the starting vertices of the blocks are strictly
increasing. -/
theorem glueVertex_strictMono (hℓ : ∀ j, 1 ≤ ℓ j) : StrictMono (glueVertex ℓ) :=
  strictMono_nat_of_lt_succ fun j => by
    have := hℓ j
    rw [glueVertex_succ]
    omega

/-- A translated chord of the `j`-th block lies in the interval of that block. -/
theorem glueInterval_shift {j : ℕ} {e : ℕ × ℕ} (he1 : e.1 < e.2) (he2 : e.2 ≤ ℓ j) :
    glueVertex ℓ j ≤ e.1 + glueVertex ℓ j ∧ e.1 + glueVertex ℓ j < e.2 + glueVertex ℓ j ∧
      e.2 + glueVertex ℓ j ≤ glueVertex ℓ (j + 1) := by
  rw [glueVertex_succ]
  omega

/-- A chord lies in the `j`-th block if and only if it is a translate of a chord of `E j`, or
it is the root chord of the block and the block has at least three vertices. -/
theorem mem_glueBlock {j : ℕ} {d : ℕ × ℕ} : d ∈ glueBlock ℓ E j ↔
    (∃ e ∈ E j, d = (e.1 + glueVertex ℓ j, e.2 + glueVertex ℓ j)) ∨
      (2 ≤ ℓ j ∧ d = (glueVertex ℓ j, glueVertex ℓ (j + 1))) := by
  rw [glueBlock, Finset.mem_union, Finset.mem_map]
  simp only [chordShift_apply]
  split_ifs with h <;> simp [h, eq_comm]

/-- A chord lies in the glued dissection if and only if it lies in one of the blocks
`0, …, k - 1`. -/
theorem mem_glueChords {d : ℕ × ℕ} : d ∈ glueChords ℓ E k ↔ ∃ j < k, d ∈ glueBlock ℓ E j := by
  simp [glueChords]

/-- Every chord of the `j`-th block is a non-edge chord in the interval of that block. -/
theorem bounds_of_mem_glueBlock {j : ℕ} (hB1 : ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    {d : ℕ × ℕ} (hd : d ∈ glueBlock ℓ E j) :
    (glueVertex ℓ j ≤ d.1 ∧ d.1 < d.2 ∧ d.2 ≤ glueVertex ℓ (j + 1)) ∧ d.1 + 1 < d.2 := by
  rcases mem_glueBlock.1 hd with ⟨e, he, rfl⟩ | ⟨h2, rfl⟩
  · obtain ⟨h1, h2, -⟩ := hB1 e he
    rw [glueVertex_succ]
    simp only
    omega
  · rw [glueVertex_succ]
    simp only
    omega

/-- A chord lies in the interval of at most one block. -/
theorem eq_of_glueInterval (hℓ : ∀ j, 1 ≤ ℓ j) {i j : ℕ} {d : ℕ × ℕ}
    (hi : glueVertex ℓ i ≤ d.1 ∧ d.1 < d.2 ∧ d.2 ≤ glueVertex ℓ (i + 1))
    (hj : glueVertex ℓ j ≤ d.1 ∧ d.1 < d.2 ∧ d.2 ≤ glueVertex ℓ (j + 1)) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := (glueVertex_strictMono hℓ).monotone (show i + 1 ≤ j from h)
    omega
  · have := (glueVertex_strictMono hℓ).monotone (show j + 1 ≤ i from h)
    omega

/-- When there are at least two blocks, the root chord lies in the interval of no block. -/
theorem not_glueInterval_root (hℓ : ∀ j, 1 ≤ ℓ j) (hk : 2 ≤ k) {j : ℕ} (hj : j < k) :
    ¬ (glueVertex ℓ j ≤ 0 ∧ 0 < glueVertex ℓ k ∧ glueVertex ℓ k ≤ glueVertex ℓ (j + 1)) := by
  rintro ⟨h1, -, h2⟩
  have hv := glueVertex_strictMono hℓ
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have := hv (show 1 < k by omega)
    simp only [zero_add] at h2
    omega
  · have := hv hjpos
    rw [glueVertex_zero] at this
    omega

/-- Every chord of the glued dissection lies in the interval of some block. -/
theorem exists_glueInterval_of_mem_glueChords
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d) :
    ∀ d ∈ glueChords ℓ E k, ∃ i < k,
      glueVertex ℓ i ≤ d.1 ∧ d.1 < d.2 ∧ d.2 ≤ glueVertex ℓ (i + 1) := by
  intro d hd
  obtain ⟨j, hj, hdj⟩ := mem_glueChords.1 hd
  exact ⟨j, hj, (bounds_of_mem_glueBlock (hB1 j hj) hdj).1⟩

/-- Below the root chord of the `j`-th block, the glued dissection is the translate of `E j`. -/
theorem mem_iff_add_mem_glueChords (hℓ : ∀ j, 1 ≤ ℓ j)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d) {j : ℕ} (hj : j < k) {e : ℕ × ℕ}
    (he1 : e.1 < e.2) (he2 : e.2 ≤ ℓ j) (hne : e ≠ (0, ℓ j)) :
    e ∈ E j ↔ (e.1 + glueVertex ℓ j, e.2 + glueVertex ℓ j) ∈ glueChords ℓ E k := by
  refine ⟨fun he => mem_glueChords.2 ⟨j, hj, mem_glueBlock.2 (Or.inl ⟨e, he, rfl⟩)⟩,
    fun hd => ?_⟩
  obtain ⟨i, hi, hd⟩ := mem_glueChords.1 hd
  obtain rfl := eq_of_glueInterval hℓ (bounds_of_mem_glueBlock (hB1 i hi) hd).1
    (glueInterval_shift he1 he2)
  rcases mem_glueBlock.1 hd with ⟨e', he', heq⟩ | ⟨_, heq⟩
  · simp only [Prod.mk.injEq] at heq
    obtain rfl : e = e' := Prod.ext (by omega) (by omega)
    exact he'
  · simp only [Prod.mk.injEq] at heq
    rw [glueVertex_succ] at heq
    exact absurd (Prod.ext (by simp only; omega) (by simp only; omega)) hne

/-- The chords carrying a nonzero multiplicity in a block lie in that block. -/
theorem lt_and_le_of_apply_ne_zero {j : ℕ} (hℓ : 1 ≤ ℓ j)
    (hB1 : ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    (hB3 : ∀ c ∈ (ν j).support, c ∈ E j ∨ IsPolygonEdge (ℓ j) c) {c : ℕ × ℕ}
    (hc : ν j c ≠ 0) : c.1 < c.2 ∧ c.2 ≤ ℓ j := by
  rcases hB3 c (Finsupp.mem_support_iff.2 hc) with h | ⟨h1, h2⟩ | rfl
  · obtain ⟨h1, h2, -⟩ := hB1 c h
    omega
  · omega
  · simp only
    omega

/-- A chord in the support of the translate of `μ` by `s` is the translate of a chord in the
support of `μ`. -/
theorem exists_of_mapDomain_chordShift_ne_zero {μ : ℕ × ℕ →₀ ℕ} {s : ℕ} {d : ℕ × ℕ}
    (hd : μ.mapDomain (chordShift s) d ≠ 0) : ∃ e, μ e ≠ 0 ∧ d = (e.1 + s, e.2 + s) := by
  by_cases hr : d ∈ Set.range (chordShift s)
  · obtain ⟨e, rfl⟩ := hr
    rw [Finsupp.mapDomain_apply (chordShift s).injective] at hd
    exact ⟨e, hd, rfl⟩
  · exact absurd (Finsupp.mapDomain_of_notMem_range _ _ hr) hd

/-- A chord carrying a nonzero translated multiplicity of the `j`-th block lies in the interval
of that block. -/
theorem glueInterval_of_mapDomain_ne_zero {j : ℕ} (hℓ : 1 ≤ ℓ j)
    (hB1 : ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    (hB3 : ∀ c ∈ (ν j).support, c ∈ E j ∨ IsPolygonEdge (ℓ j) c) {d : ℕ × ℕ}
    (hd : (ν j).mapDomain (chordShift (glueVertex ℓ j)) d ≠ 0) :
    glueVertex ℓ j ≤ d.1 ∧ d.1 < d.2 ∧ d.2 ≤ glueVertex ℓ (j + 1) := by
  obtain ⟨e, he, rfl⟩ := exists_of_mapDomain_chordShift_ne_zero hd
  have := lt_and_le_of_apply_ne_zero hℓ hB1 hB3 he
  exact glueInterval_shift this.1 this.2

/-- The glued multiplicity of a chord is `r` if it is the root chord, plus the sum of the
translated multiplicities of the blocks. -/
theorem glueMult_apply (d : ℕ × ℕ) :
    glueMult ℓ ν k r d = (if d = (0, glueVertex ℓ k) then r else 0) +
      ∑ j ∈ range k, (ν j).mapDomain (chordShift (glueVertex ℓ j)) d := by
  rw [glueMult, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  congr 1
  exact if_congr eq_comm rfl rfl

/-- Below the root chord of the `j`-th block, the glued multiplicities are the translates of
`ν j`. -/
theorem glueMult_apply_add (hℓ : ∀ j, 1 ≤ ℓ j) (hk : 2 ≤ k)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    (hB3 : ∀ j < k, ∀ c ∈ (ν j).support, c ∈ E j ∨ IsPolygonEdge (ℓ j) c) {j : ℕ} (hj : j < k)
    {e : ℕ × ℕ} (he1 : e.1 < e.2) (he2 : e.2 ≤ ℓ j) :
    glueMult ℓ ν k r (e.1 + glueVertex ℓ j, e.2 + glueVertex ℓ j) = ν j e := by
  have hI := glueInterval_shift (ℓ := ℓ) he1 he2
  have hne : (e.1 + glueVertex ℓ j, e.2 + glueVertex ℓ j) ≠ (0, glueVertex ℓ k) := by
    intro h
    simp only [Prod.mk.injEq] at h
    exact not_glueInterval_root hℓ hk hj (by omega)
  rw [glueMult_apply, if_neg hne, zero_add, Finset.sum_eq_single j]
  · rw [← chordShift_apply, Finsupp.mapDomain_apply (chordShift _).injective]
  · intro i hi hij
    by_contra hne'
    rw [Finset.mem_range] at hi
    exact hij (eq_of_glueInterval hℓ
      (glueInterval_of_mapDomain_ne_zero (hℓ i) (hB1 i hi) (hB3 i hi) hne') hI)
  · exact fun hj' => absurd (Finset.mem_range.2 hj) hj'

/-- When there are at least two blocks, the glued multiplicity of the root chord is `r`. -/
theorem glueMult_root (hℓ : ∀ j, 1 ≤ ℓ j) (hk : 2 ≤ k)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    (hB3 : ∀ j < k, ∀ c ∈ (ν j).support, c ∈ E j ∨ IsPolygonEdge (ℓ j) c) :
    glueMult ℓ ν k r (0, glueVertex ℓ k) = r := by
  rw [glueMult_apply, if_pos rfl, Finset.sum_eq_zero, add_zero]
  intro i hi
  by_contra hne
  rw [Finset.mem_range] at hi
  exact not_glueInterval_root hℓ hk hi
    (glueInterval_of_mapDomain_ne_zero (hℓ i) (hB1 i hi) (hB3 i hi) hne)

/-- The vertices visible from the root chord of the glued dissection are the block vertices. -/
theorem visibleVertices_glueChords (hℓ : ∀ j, 1 ≤ ℓ j) (hk : 2 ≤ k)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d) :
    visibleVertices (glueChords ℓ E k) (0, glueVertex ℓ k) =
      (range (k + 1)).image (glueVertex ℓ) := by
  refine visibleVertices_glue hk (glueVertex_zero ℓ) rfl
    (fun i _ => glueVertex_strictMono hℓ (Nat.lt_add_one i))
    (exists_glueInterval_of_mem_glueChords hB1) fun i hi h => ?_
  rw [glueVertex_succ] at h
  exact mem_glueChords.2 ⟨i, hi, mem_glueBlock.2 (Or.inr ⟨by omega, rfl⟩)⟩

/-- The regions of the glued dissection inside the `j`-th block are those of `E j`. -/
theorem regionSides_glueChords_add (hℓ : ∀ j, 1 ≤ ℓ j)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d) {j : ℕ} (hj : j < k) {a b : ℕ}
    (hab : a < b) (hb : b ≤ ℓ j) :
    regionSides (glueChords ℓ E k) (a + glueVertex ℓ j, b + glueVertex ℓ j) =
      regionSides (E j) (a, b) := by
  rw [regionSides_eq_card_visibleVertices, regionSides_eq_card_visibleVertices,
    visibleVertices_shift_eq_map (glueVertex ℓ j) hab.le, Finset.card_map]
  intro d hd1 hd12 hd2 hne
  refine mem_iff_add_mem_glueChords hℓ hB1 hj hd12 (by omega) ?_
  rintro rfl
  apply hne
  simp only at hd1 hd2
  exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- When there are at least two blocks, every chord of the glued dissection is a diagonal of the
polygon on the vertices `0, …, glueVertex ℓ k`. -/
theorem isPolygonDiagonal_of_mem_glueChords (hℓ : ∀ j, 1 ≤ ℓ j) (hk : 2 ≤ k)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d) :
    ∀ d ∈ glueChords ℓ E k, IsPolygonDiagonal (glueVertex ℓ k) d := by
  intro d hd
  obtain ⟨j, hj, hdj⟩ := mem_glueChords.1 hd
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := bounds_of_mem_glueBlock (hB1 j hj) hdj
  have := (glueVertex_strictMono hℓ).monotone (show j + 1 ≤ k by omega)
  refine ⟨h4, by omega, ?_⟩
  rintro rfl
  have h0 := glueVertex_strictMono hℓ (show 0 < k by omega)
  rw [glueVertex_zero] at h0
  exact not_glueInterval_root hℓ hk hj ⟨h1, h0, h3⟩

/-- If the chords of each block are pairwise non-crossing, then so are the chords of the glued
dissection. -/
theorem not_crosses_glueChords (hℓ : ∀ j, 1 ≤ ℓ j)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    (hB2 : ∀ j < k, ∀ d ∈ E j, ∀ e ∈ E j, ¬ Crosses d e) :
    ∀ d ∈ glueChords ℓ E k, ∀ e ∈ glueChords ℓ E k, ¬ Crosses d e := by
  refine not_crosses_glue (fun i _ => glueVertex_strictMono hℓ (Nat.lt_add_one i))
    (exists_glueInterval_of_mem_glueChords hB1) ?_
  intro i hi d hd e he hd1 hd12 hd2 he1 he12 he2
  obtain ⟨jd, hjd, hdjd⟩ := mem_glueChords.1 hd
  obtain ⟨je, hje, heje⟩ := mem_glueChords.1 he
  obtain rfl := eq_of_glueInterval hℓ (bounds_of_mem_glueBlock (hB1 jd hjd) hdjd).1
    ⟨hd1, hd12, hd2⟩
  obtain rfl := eq_of_glueInterval hℓ (bounds_of_mem_glueBlock (hB1 je hje) heje).1
    ⟨he1, he12, he2⟩
  rintro ⟨h1, h2, h3⟩
  rcases mem_glueBlock.1 hdjd with ⟨x, hx, rfl⟩ | ⟨_, rfl⟩
  · rcases mem_glueBlock.1 heje with ⟨y, hy, rfl⟩ | ⟨_, rfl⟩
    · simp only at h1 h2 h3
      exact hB2 je hje x hx y hy ⟨by omega, by omega, by omega⟩
    · simp only at h1 h2 h3 hd1
      omega
  · simp only at h1 h2 h3 he2
    omega

/-- If the multiplicities of each block are supported on its chords and polygon edges, then the
glued multiplicities are supported on the glued chords and the edges of the glued polygon. -/
theorem mem_glueChords_or_isPolygonEdge (hℓ : ∀ j, 1 ≤ ℓ j)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    (hB3 : ∀ j < k, ∀ c ∈ (ν j).support, c ∈ E j ∨ IsPolygonEdge (ℓ j) c) :
    ∀ c ∈ (glueMult ℓ ν k r).support,
      c ∈ glueChords ℓ E k ∨ IsPolygonEdge (glueVertex ℓ k) c := by
  intro c hc
  rw [Finsupp.mem_support_iff] at hc
  by_cases hc0 : c = (0, glueVertex ℓ k)
  · exact Or.inr (Or.inr hc0)
  rw [glueMult_apply, if_neg hc0, zero_add] at hc
  obtain ⟨j, hj, hjc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [Finset.mem_range] at hj
  obtain ⟨e, he, rfl⟩ := exists_of_mapDomain_chordShift_ne_zero hjc
  have hv1 := (glueVertex_strictMono hℓ).monotone (show j + 1 ≤ k by omega)
  have hℓj := hℓ j
  rw [glueVertex_succ] at hv1
  rcases hB3 j hj e (Finsupp.mem_support_iff.2 he) with h | ⟨h1, h2⟩ | rfl
  · have hν := lt_and_le_of_apply_ne_zero hℓj (hB1 j hj) (hB3 j hj) he
    exact Or.inl ((mem_iff_add_mem_glueChords hℓ hB1 hj hν.1 hν.2 (hB1 j hj e h).2.2).1 h)
  · refine Or.inr (Or.inl ?_)
    simp only
    omega
  · simp only [zero_add]
    by_cases h2 : 2 ≤ ℓ j
    · refine Or.inl (mem_glueChords.2 ⟨j, hj, mem_glueBlock.2 (Or.inr ⟨h2, ?_⟩)⟩)
      rw [glueVertex_succ, add_comm]
    · refine Or.inr (Or.inl ?_)
      simp only
      omega

/-- If `k ∈ S` and, for every block with at least three vertices, every chord `c` of `E j` or
the root chord satisfies `regionSides (E j) c - 1 ∈ S`, then the same holds for the chords and
the root chord of the glued dissection. -/
theorem regionSides_glueChords_sub_one_mem (hℓ : ∀ j, 1 ≤ ℓ j) (hk : 2 ≤ k) (hkS : k ∈ S)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    (hB4 : ∀ j < k, 2 ≤ ℓ j → ∀ c ∈ insert (0, ℓ j) (E j), regionSides (E j) c - 1 ∈ S) :
    ∀ c ∈ insert (0, glueVertex ℓ k) (glueChords ℓ E k),
      regionSides (glueChords ℓ E k) c - 1 ∈ S := by
  intro c hc
  rcases Finset.mem_insert.1 hc with rfl | hc
  · rw [regionSides_eq_card_visibleVertices, visibleVertices_glueChords hℓ hk hB1,
      Finset.card_image_of_injective _ (glueVertex_strictMono hℓ).injective, Finset.card_range,
      Nat.add_sub_cancel]
    exact hkS
  · obtain ⟨j, hj, hcj⟩ := mem_glueChords.1 hc
    rcases mem_glueBlock.1 hcj with ⟨e, he, rfl⟩ | ⟨h2, rfl⟩
    · obtain ⟨h1, h2, -⟩ := hB1 j hj e he
      rw [regionSides_glueChords_add hℓ hB1 hj (a := e.1) (b := e.2) (by omega) h2]
      exact hB4 j hj (by omega) e (Finset.mem_insert_of_mem he)
    · have := regionSides_glueChords_add hℓ hB1 hj (a := 0) (b := ℓ j) (by omega) le_rfl
      rw [zero_add, add_comm] at this
      rw [glueVertex_succ, this]
      exact hB4 j hj h2 _ (Finset.mem_insert_self _ _)

/-- If `1 ∈ S` whenever `r` or one of the block multiplicities is nonzero, then `1 ∈ S`
whenever the glued multiplicities are nonzero. -/
theorem one_mem_of_glueMult_ne_zero (hrS : r ≠ 0 → 1 ∈ S) (hB5 : ∀ j < k, ν j ≠ 0 → 1 ∈ S) :
    glueMult ℓ ν k r ≠ 0 → 1 ∈ S := by
  intro hμ
  by_contra h1
  apply hμ
  rw [glueMult, not_not.1 (mt hrS h1), Finsupp.single_zero, zero_add]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [not_not.1 (mt (hB5 j (Finset.mem_range.1 hj)) h1), Finsupp.mapDomain_zero]

/-- The `j`-th block has the chords of `E j`, plus its root chord when it has at least three
vertices. -/
theorem card_glueBlock {j : ℕ} (hB1 : ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d) :
    (glueBlock ℓ E j).card = (E j).card + if 2 ≤ ℓ j then 1 else 0 := by
  rw [glueBlock, Finset.card_union_of_disjoint, Finset.card_map]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hd1
    split_ifs at hd2 with h
    · rw [Finset.mem_singleton, chordShift_apply, glueVertex_succ, Prod.mk.injEq] at hd2
      exact (hB1 e he).2.2 (Prod.ext (by simp only; omega) (by simp only; omega))
    · simp at hd2

/-- The number of chords of the glued dissection is the sum of the numbers of chords of the
blocks. -/
theorem card_glueChords (hℓ : ∀ j, 1 ≤ ℓ j)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d) :
    (glueChords ℓ E k).card = ∑ j ∈ range k, (glueBlock ℓ E j).card := by
  rw [glueChords, Finset.card_biUnion]
  intro i hi j hj hij
  change Disjoint (glueBlock ℓ E i) (glueBlock ℓ E j)
  rw [Finset.disjoint_left]
  intro d hdi hdj
  exact hij (eq_of_glueInterval hℓ
    (bounds_of_mem_glueBlock (hB1 i (Finset.mem_range.1 (Finset.mem_coe.1 hi))) hdi).1
    (bounds_of_mem_glueBlock (hB1 j (Finset.mem_range.1 (Finset.mem_coe.1 hj))) hdj).1)

/-- The total glued multiplicity is `r` plus the total multiplicities of the blocks. -/
theorem sum_glueMult :
    (glueMult ℓ ν k r).sum (fun _ x => x) = r + ∑ j ∈ range k, (ν j).sum (fun _ x => x) := by
  rw [glueMult, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl,
    ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  refine congrArg (r + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

/-- The glued dissection has the expected number of regions. -/
theorem card_glueChords_add_one_add_sum_glueMult (hℓ : ∀ j, 1 ≤ ℓ j) (N : ℕ → ℕ)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    (hB6 : ∀ j < k, (E j).card + (if 2 ≤ ℓ j then 1 else 0) + (ν j).sum (fun _ x => x) + ℓ j =
      N j) :
    (glueChords ℓ E k).card + 1 + (glueMult ℓ ν k r).sum (fun _ x => x) =
      1 + r + ∑ j ∈ range k, N j - glueVertex ℓ k := by
  have hNsum : ∑ j ∈ range k, N j = ∑ j ∈ range k, (glueBlock ℓ E j).card +
      ∑ j ∈ range k, (ν j).sum (fun _ x => x) + ∑ j ∈ range k, ℓ j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [card_glueBlock (hB1 j (Finset.mem_range.1 hj)), ← hB6 j (Finset.mem_range.1 hj)]
  rw [card_glueChords hℓ hB1, sum_glueMult, hNsum, glueVertex]
  omega

/-- The tree of the glued dissection is `⟨ω⟩^[r]` of the node whose subtrees are the trees of
the blocks. -/
theorem dissectionTree_glue (hℓ : ∀ j, 1 ≤ ℓ j) (hk : 2 ≤ k)
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    (hB3 : ∀ j < k, ∀ c ∈ (ν j).support, c ∈ E j ∨ IsPolygonEdge (ℓ j) c) :
    dissectionTree (glueChords ℓ E k) (glueMult ℓ ν k r) (0, glueVertex ℓ k) =
      (fun t => PlaneTree.node [t])^[r]
        (PlaneTree.node ((List.range k).map fun j => dissectionTree (E j) (ν j) (0, ℓ j))) := by
  have hv := glueVertex_strictMono hℓ
  have hsort : (visibleVertices (glueChords ℓ E k) (0, glueVertex ℓ k)).sort (· ≤ ·) =
      (List.range (k + 1)).map (glueVertex ℓ) := by
    rw [visibleVertices_glueChords hℓ hk hB1,
      show (range (k + 1)).image (glueVertex ℓ) = (range (k + 1)).map ⟨_, hv.injective⟩
        by ext; simp,
      ← Finset.map_sort _ _ (· ≤ ·) (· ≤ ·) (fun a _ b _ => hv.le_iff_le.symm),
      Finset.sort_range]
    rfl
  rw [dissectionTree.eq_def]
  simp only
  rw [hsort, glueMult_root hℓ hk hB1 hB3, List.length_map, List.length_range, if_neg (by omega),
    zip_tail_map_range, List.map_map]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  simp only [Function.comp_apply]
  have hvj := glueVertex_succ ℓ j
  have hvk1 := hv.monotone (show j + 1 ≤ k by omega)
  rw [if_pos ?_]
  · rw [dissectionTree_shift (D' := glueChords ℓ E k) (μ' := glueMult ℓ ν k r) (a := 0)
      (b := ℓ j) (glueVertex ℓ j) (hℓ j)
      (fun d _ hd12 hd2 hne => mem_iff_add_mem_glueChords hℓ hB1 hj hd12 hd2 hne)
      (fun d _ hd12 hd2 => (glueMult_apply_add hℓ hk hB1 hB3 hj hd12 hd2).symm),
      zero_add, add_comm (ℓ j), ← glueVertex_succ]
  · have : glueVertex ℓ (j + 1) < glueVertex ℓ k ∨ glueVertex ℓ 0 < glueVertex ℓ j := by
      rcases Nat.eq_zero_or_pos j with h0 | hjpos
      · exact Or.inl (hv (by omega))
      · exact Or.inr (hv hjpos)
    rw [glueVertex_zero] at this
    omega

end Glue

/-- Gluing `k ≥ 2` dissections of `(ℓ j + 1)`-gons along a root region with `k + 1` vertices. -/
theorem exists_glue {S : Set ℕ} {k r : ℕ} (hk : 2 ≤ k) (hkS : k ∈ S) (hrS : r ≠ 0 → 1 ∈ S)
    (ℓ N : ℕ → ℕ) (hℓ : ∀ j, 1 ≤ ℓ j) (E : ℕ → Finset (ℕ × ℕ)) (ν : ℕ → (ℕ × ℕ →₀ ℕ))
    (hB1 : ∀ j < k, ∀ d ∈ E j, IsPolygonDiagonal (ℓ j) d)
    (hB2 : ∀ j < k, ∀ d ∈ E j, ∀ e ∈ E j, ¬ Crosses d e)
    (hB3 : ∀ j < k, ∀ c ∈ (ν j).support, c ∈ E j ∨ IsPolygonEdge (ℓ j) c)
    (hB4 : ∀ j < k, 2 ≤ ℓ j → ∀ c ∈ insert (0, ℓ j) (E j), regionSides (E j) c - 1 ∈ S)
    (hB5 : ∀ j < k, ν j ≠ 0 → 1 ∈ S)
    (hB6 : ∀ j < k, (E j).card + (if 2 ≤ ℓ j then 1 else 0) + (ν j).sum (fun _ x => x) + ℓ j =
      N j) :
    ∃ p ∈ sDissections S (1 + r + ∑ j ∈ range k, N j) (∑ j ∈ range k, ℓ j),
      dissectionTree p.1 p.2 (0, ∑ j ∈ range k, ℓ j) =
        (fun t => PlaneTree.node [t])^[r]
          (PlaneTree.node ((List.range k).map fun j => dissectionTree (E j) (ν j) (0, ℓ j))) :=
  ⟨(glueChords ℓ E k, glueMult ℓ ν k r),
    ⟨isPolygonDiagonal_of_mem_glueChords hℓ hk hB1, not_crosses_glueChords hℓ hB1 hB2,
      mem_glueChords_or_isPolygonEdge hℓ hB1 hB3,
      regionSides_glueChords_sub_one_mem hℓ hk hkS hB1 hB4,
      one_mem_of_glueMult_ne_zero hrS hB5, card_glueChords_add_one_add_sum_glueMult hℓ N hB1 hB6⟩,
    dissectionTree_glue hℓ hk hB1 hB3⟩

/-- Gluing the dissections of the plane `S`-trees `σ 0, …, σ (k - 1)` given by the induction
hypothesis. -/
theorem exists_glue_of_blocks {S : Set ℕ} {k r : ℕ} (hk : 2 ≤ k) (hkS : k ∈ S)
    (hrS : r ≠ 0 → 1 ∈ S) {σ : ℕ → PlaneTree} (hσS : ∀ j < k, IsSTree S (σ j))
    (ih : ∀ j < k, 2 ≤ (σ j).typeCount 0 →
      ∃ p ∈ sDissections S (σ j).numVertices ((σ j).typeCount 0),
        dissectionTree p.1 p.2 (0, (σ j).typeCount 0) = σ j) :
    ∃ p ∈ sDissections S (1 + r + ∑ j ∈ range k, (σ j).numVertices)
        (∑ j ∈ range k, (σ j).typeCount 0),
      dissectionTree p.1 p.2 (0, ∑ j ∈ range k, (σ j).typeCount 0) =
        (fun t => PlaneTree.node [t])^[r] (PlaneTree.node ((List.range k).map σ)) := by
  have hblocks := fun j (hj : j < k) => exists_dissectionTree_eq_of_isSTree (hσS j hj) (ih j hj)
  choose! P hP using hblocks
  obtain ⟨p, hp, htree⟩ := exists_glue (S := S) (r := r) hk hkS hrS
    (fun j => (σ j).typeCount 0) (fun j => (σ j).numVertices)
    (fun j => PlaneTree.one_le_typeCount_zero _) (fun j => (P j).1) (fun j => (P j).2)
    (fun j hj => (hP j hj).1) (fun j hj => (hP j hj).2.1) (fun j hj => (hP j hj).2.2.1)
    (fun j hj => (hP j hj).2.2.2.1) (fun j hj => (hP j hj).2.2.2.2.1)
    (fun j hj => (hP j hj).2.2.2.2.2.1)
  refine ⟨p, hp, htree.trans ?_⟩
  congr 2
  exact List.map_congr_left fun j hj => (hP j (List.mem_range.1 hj)).2.2.2.2.2.2

/-- The number of vertices of degree `i` of `⟨ω⟩^[r]` with `ω` the node with subtrees `σs`. -/
theorem typeCount_iterate_node_node (r : ℕ) (σs : List PlaneTree) (i : ℕ) :
    ((fun t => PlaneTree.node [t])^[r] (PlaneTree.node σs)).typeCount i =
      ((if σs.length = i then 1 else 0) +
        ∑ j ∈ range σs.length, (σs.getD j (.node [])).typeCount i) + if i = 1 then r else 0 := by
  rw [typeCount_iterate_node, PlaneTree.typeCount, forestTypeCount_eq_sum]

/-- The subtrees of the root of degree not `1` in an `S`-tree are `S`-trees. -/
theorem isSTree_getD_of_isSTree_iterate_node {S : Set ℕ} {r : ℕ} {σs : List PlaneTree}
    (hS : IsSTree S ((fun t => PlaneTree.node [t])^[r] (PlaneTree.node σs))) {j : ℕ}
    (hj : j < σs.length) : IsSTree S (σs.getD j (.node [])) := by
  intro i hi hiS
  have h1 := typeCount_iterate_node_node r σs i
  rw [hS i hi hiS] at h1
  have h2 : (σs.getD j (.node [])).typeCount i ≤
      ∑ j ∈ range σs.length, (σs.getD j (.node [])).typeCount i :=
    Finset.single_le_sum (f := fun j => (σs.getD j (.node [])).typeCount i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  omega

/-- The subtrees of the root of degree not `1` have fewer vertices than the whole tree. -/
theorem numVertices_getD_lt_numVertices_iterate_node (r : ℕ) {σs : List PlaneTree} {j : ℕ}
    (hj : j < σs.length) : (σs.getD j (.node [])).numVertices <
      ((fun t => PlaneTree.node [t])^[r] (PlaneTree.node σs)).numVertices := by
  rw [numVertices_iterate_node, PlaneTree.numVertices, forestNumVertices_eq_sum]
  have : (σs.getD j (.node [])).numVertices ≤
      ∑ j ∈ range σs.length, (σs.getD j (.node [])).numVertices :=
    Finset.single_le_sum (f := fun j => (σs.getD j (.node [])).numVertices)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  omega

end EnumerativeCombinatorics
