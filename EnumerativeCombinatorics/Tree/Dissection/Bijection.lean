/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.Dissection.Basic
public import EnumerativeCombinatorics.Tree.Dissection.Glue
public import EnumerativeCombinatorics.Tree.Catalan
public import EnumerativeCombinatorics.NoncommutativeSeries.Basic

/-!
# Dissections of a convex polygon and plane trees (Proposition 6.2.1(vi), Corollary 6.2.3(vi))

The map `τ(D, e₀)` of Stanley, *Enumerative Combinatorics* Vol. 2, p. 170, in the chord model of
`EnumerativeCombinatorics.Definitions` (vertices `0, …, m`, root edge `(0, m)`), and the
bijection (vi)↔(i) of Proposition 6.2.1 between `S`-dissections of a convex `(m + 1)`-gon and
plane `S`-trees, with the triangulations of a convex `(n + 2)`-gon as `{2}`-dissections.

For `m ≥ 2` the bijection is `(D, μ) ↦ τ_{D,μ}(0, m)`, the tree `dissectionTree D μ (0, m)`.
For `m = 1` the "2-gon" has no diagonals, so a dissection of it into `n - 1` regions is just
`n - 2` curved copies of its edge; both sides are then singletons (when `1 ∈ S`) or empty, the
tree side being the path with `n` vertices.

Both results are false as printed in a degenerate case, which is excluded: there is one plane
tree with one vertex but no dissection of a "2-gon" into `0` regions, and Corollary 6.2.3(vi) at
`n = 0` speaks of a 2-gon cut into `0` triangles by `-1` diagonals.

## Main results

* `numVertices_dissectionTree`, `isSTree_dissectionTree`: vertices and degrees of `τ_{D,μ}(c)`;
* `dissectionTree_injective`: the tree of a dissection determines it;
* `exists_dissectionTree_eq`: every plane `S`-tree is the tree of a dissection;
* `exists_bijOn_sDissections_sTrees`: Proposition 6.2.1, (vi)↔(i);
* `sDissections_two_eq_image`: the triangulations are the `{2}`-dissections;
* `ncard_polygonTriangulations`: Corollary 6.2.3(vi), `C_n` triangulations of a convex
  `(n + 2)`-gon.

The other facts about `τ_{D,μ}` are in `EnumerativeCombinatorics.Tree.Dissection.Basic`,
`EnumerativeCombinatorics.Tree.Dissection.TreeInvariants` and
`EnumerativeCombinatorics.Tree.Dissection.Glue`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- The number of vertices of `τ_{D,μ}(a, b)` (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_tree_vertices"]
theorem numVertices_dissectionTree {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) (μ : ℕ × ℕ →₀ ℕ) {a b : ℕ} (hab : a < b) :
    (dissectionTree D μ (a, b)).numVertices =
      (chordsBelow D (a, b)).card + ∑ d ∈ chordsBelow D (a, b), μ d := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  obtain ⟨n, hn⟩ : ∃ n, b - a = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  rcases Nat.lt_or_ge (a + 1) b with h2 | h2
  · rw [dissectionTree_of_add_two_le hD μ (by omega), numVertices_iterate_node,
      PlaneTree.numVertices.eq_1, forestNumVertices_map,
      sum_chordsBelow_eq hD (by omega)]
    rw [List.map_congr_left (g := fun p => ∑ d ∈ chordsBelow D p, (1 + μ d))]
    · ring
    · intro p hp
      obtain ⟨-, hp1, -, hp2⟩ := consecutive_visible_bounds hD (by omega) hp
      exact ih _ (by omega) hp1 rfl
  · obtain rfl : b = a + 1 := by omega
    rw [dissectionTree_of_length_le D μ _
        (length_sort_visibleVertices_succ D a),
      numVertices_iterate_node, chordsBelow_succ]
    simp [PlaneTree.numVertices, PlaneTree.forestNumVertices]

/-- The tree of a dissection is a plane `S`-tree (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_tree_S_tree"]
theorem isSTree_dissectionTree {S : Set ℕ} {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) {μ : ℕ × ℕ →₀ ℕ} (hμ : μ ≠ 0 → 1 ∈ S) {a b : ℕ}
    (hab : a < b) (hsides : ∀ d ∈ chordsBelow D (a, b), d.1 + 2 ≤ d.2 → regionSides D d - 1 ∈ S) :
    IsSTree S (dissectionTree D μ (a, b)) := by
  intro i hi hiS
  obtain ⟨n, hn⟩ : ∃ n, b - a = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  have hμc : (if i = 1 then μ (a, b) else 0) = 0 := by
    split_ifs with h1
    · subst h1
      have : μ = 0 := by
        by_contra h
        exact hiS (hμ h)
      simp [this]
    · rfl
  rcases Nat.lt_or_ge (a + 1) b with h2 | h2
  · rw [dissectionTree_of_add_two_le hD μ (by omega), typeCount_iterate_node, hμc,
      add_zero, PlaneTree.typeCount.eq_1, forestTypeCount_map]
    have hS := hsides (a, b) (self_mem_chordsBelow D hab) (by simp only; omega)
    rw [if_neg, List.map_congr_left (g := fun _ => 0)]
    · simp
    · intro p hp
      obtain ⟨-, hp1, -, hp2⟩ := consecutive_visible_bounds hD (by omega) hp
      exact ih _ (by omega) hp1
        (fun d hd => hsides d (chordsBelow_subset hD (by omega) hp hd)) rfl
    · simp only [List.length_map, List.length_zip, List.length_tail, Finset.length_sort]
      intro h
      apply hiS
      have : regionSides D (a, b) - 1 = i := by
        change (visibleVertices D (a, b)).card - 1 = i
        omega
      rwa [← this]
  · obtain rfl : b = a + 1 := by omega
    rw [dissectionTree_of_length_le D μ _
        (length_sort_visibleVertices_succ D a),
      typeCount_iterate_node, hμc]
    simp [PlaneTree.typeCount, PlaneTree.forestTypeCount]
    omega

/-- The tree of a dissection determines the dissection (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_tree_injective"]
theorem dissectionTree_injective {m : ℕ} (hm : 2 ≤ m) {D D' : Finset (ℕ × ℕ)}
    {μ μ' : ℕ × ℕ →₀ ℕ} (hD : ∀ d ∈ D, IsPolygonDiagonal m d)
    (hD' : ∀ d ∈ D', IsPolygonDiagonal m d) (hDc : ∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e)
    (hD'c : ∀ d ∈ D', ∀ e ∈ D', ¬ Crosses d e)
    (hμ : ∀ c ∈ μ.support, c ∈ D ∨ IsPolygonEdge m c)
    (hμ' : ∀ c ∈ μ'.support, c ∈ D' ∨ IsPolygonEdge m c)
    (h : dissectionTree D μ (0, m) = dissectionTree D' μ' (0, m)) :
    (D, μ) = (D', μ') := by
  obtain ⟨hP, hμP⟩ :=
    chordsBelow_eq_of_dissectionTree_eq hDc hD'c m 0 m (by omega) (by omega) h
  have hDD' : D = D' := by
    ext d
    rw [mem_iff_mem_chordsBelow hD, mem_iff_mem_chordsBelow hD', hP]
  subst hDD'
  refine Prod.ext rfl (Finsupp.ext fun d => ?_)
  by_cases hd : d ∈ chordsBelow D (0, m)
  · exact hμP d hd
  · have h1 : μ d = 0 := by
      by_contra h0
      exact hd (mem_chordsBelow_of_mem_support hm hD
        (hμ d (Finsupp.mem_support_iff.2 h0)))
    have h2 : μ' d = 0 := by
      by_contra h0
      exact hd (mem_chordsBelow_of_mem_support hm hD
        (hμ' d (Finsupp.mem_support_iff.2 h0)))
    rw [h1, h2]

/-- Every plane `S`-tree with `m ≥ 2` endpoints is the tree of an `S`-dissection of the
`(m + 1)`-gon (p. 170). -/
@[enumerative_combinatorics "lem_6_2_p170_tree_surjective"]
theorem exists_dissectionTree_eq {S : Set ℕ} {n m : ℕ} (hm : 2 ≤ m) {τ : PlaneTree}
    (hτ : τ ∈ sTrees S n m) :
    ∃ p ∈ sDissections S n m, dissectionTree p.1 p.2 (0, m) = τ := by
  induction n using Nat.strong_induction_on generalizing m τ with
  | _ n ih =>
  obtain ⟨hS, hn, hm0⟩ := hτ
  obtain ⟨r, σs, hσ1, rfl⟩ := exists_eq_iterate_node τ
  have htype := typeCount_iterate_node_node r σs
  have hnum : ((fun t => PlaneTree.node [t])^[r] (PlaneTree.node σs)).numVertices =
      1 + ∑ j ∈ Finset.range σs.length, (σs.getD j (.node [])).numVertices + r := by
    rw [numVertices_iterate_node, PlaneTree.numVertices, forestNumVertices_eq_sum]
  have hσS := fun j (hj : j < σs.length) =>
    isSTree_getD_of_isSTree_iterate_node hS hj
  have hσN := fun j (hj : j < σs.length) =>
    (numVertices_getD_lt_numVertices_iterate_node r hj).trans_eq hn
  set k := σs.length
  have hk0 : k ≠ 0 := by
    intro h0
    have := htype 0
    rw [hm0, if_pos h0, h0, Finset.sum_range_zero, if_neg (by omega)] at this
    omega
  have hk2 : 2 ≤ k := by omega
  have hkS : k ∈ S := by
    by_contra h
    have := htype k
    rw [hS k (by omega) h, if_pos rfl] at this
    omega
  have hrS : r ≠ 0 → 1 ∈ S := by
    intro hr
    by_contra h
    have := htype 1
    rw [hS 1 le_rfl h, if_pos rfl] at this
    omega
  have hmsum : ∑ j ∈ Finset.range k, (σs.getD j (.node [])).typeCount 0 = m := by
    have := htype 0
    rw [hm0, if_neg (by omega), if_neg (by omega)] at this
    omega
  have hnsum : 1 + r + ∑ j ∈ Finset.range k, (σs.getD j (.node [])).numVertices = n := by
    rw [← hn, hnum]
    ring
  obtain ⟨p, hp, htree⟩ := exists_glue_of_blocks hk2 hkS hrS hσS
    fun j hj h2 => ih _ (hσN j hj) h2 ⟨hσS j hj, rfl, rfl⟩
  rw [hmsum, hnsum] at hp
  rw [hmsum] at htree
  refine ⟨p, hp, ?_⟩
  rw [htree]
  congr 2
  exact map_getD_range σs _

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-! ### The chords below the root edge -/

/-- For `m ≥ 2` and a set `D` of diagonals, the chords at or below the root edge `(0, m)` are the
root edge, the members of `D` and the `m` edges `(i, i + 1)`. -/
theorem chordsBelow_root_eq {m : ℕ} (hm : 1 ≤ m) {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, IsPolygonDiagonal m d) :
    chordsBelow D (0, m) = insert (0, m) (D ∪ (range m).image fun i => (i, i + 1)) := by
  ext ⟨x, y⟩
  simp only [chordsBelow, mem_filter, mem_product, mem_Icc, mem_insert, mem_union, mem_image,
    mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨-, hx⟩, -, hy⟩, hxy, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x, by omega, rfl, h.symm⟩)
  · rintro (⟨rfl, rfl⟩ | h | ⟨i, hi, rfl, rfl⟩)
    · exact ⟨⟨⟨le_rfl, by omega⟩, by omega, le_rfl⟩, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨h1, h2, -⟩ := hD _ h
      exact ⟨⟨⟨by omega, by omega⟩, by omega, h2⟩, by omega, Or.inr (Or.inl h)⟩
    · exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, Or.inr (Or.inr rfl)⟩

/-- For `m ≥ 2` and a set `D` of diagonals, there are `#D + 1 + m` chords at or below the root
edge `(0, m)`. -/
theorem card_chordsBelow_root {m : ℕ} (hm : 2 ≤ m) {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, IsPolygonDiagonal m d) : (chordsBelow D (0, m)).card = D.card + 1 + m := by
  have hinj : Function.Injective fun i : ℕ => (i, i + 1) := fun i j h => by
    simpa using congrArg Prod.fst h
  rw [chordsBelow_root_eq (by omega) hD, card_insert_of_notMem, card_union_of_disjoint,
    card_image_of_injective _ hinj, card_range]
  · omega
  · refine Finset.disjoint_left.2 fun d hd he => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    simpa using (hD _ hd).1
  · simp only [mem_union, mem_image, mem_range, Prod.mk.injEq, not_or, not_exists, not_and]
    exact ⟨fun h => (hD _ h).2.2 rfl, fun i _ hi => by omega⟩

/-- When the multiplicities `μ` live on `D` and the polygon edges, their total is the sum of `μ`
over the chords at or below the root edge. -/
theorem sum_chordsBelow_root {m : ℕ} (hm : 1 ≤ m) {D : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, IsPolygonDiagonal m d) {μ : ℕ × ℕ →₀ ℕ}
    (hμ : ∀ c ∈ μ.support, c ∈ D ∨ IsPolygonEdge m c) :
    ∑ d ∈ chordsBelow D (0, m), μ d = μ.sum fun _ r => r := by
  refine (Finsupp.sum_of_support_subset μ (fun c hc => ?_) (fun _ r => r) fun _ _ => rfl).symm
  rw [chordsBelow_root_eq hm hD]
  rcases hμ c hc with h | ⟨h1, h2⟩ | rfl
  · exact mem_insert_of_mem (mem_union_left _ h)
  · refine mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨c.1, by simp; omega, ?_⟩))
    ext <;> simp [h1]
  · exact mem_insert_self _ _

/-! ### The case `m = 1` -/

/-- `regionSides ∅ (0, 1) = 2`: the "2-gon" has two sides. -/
theorem regionSides_empty_zero_one : regionSides ∅ (0, 1) = 2 := by
  simp [regionSides]

/-- For `n ≥ 2`, the only dissection of the "2-gon" into `n - 1` regions is `n - 2` curved copies
of its edge, and it is an `S`-dissection exactly when `1 ∈ S`. -/
theorem mem_sDissections_one_iff {S : Set ℕ} {n : ℕ} (hn : 2 ≤ n)
    {p : Finset (ℕ × ℕ) × (ℕ × ℕ →₀ ℕ)} :
    p ∈ sDissections S n 1 ↔ 1 ∈ S ∧ p = (∅, Finsupp.single (0, 1) (n - 2)) := by
  constructor
  · obtain ⟨D, μ⟩ := p
    rintro ⟨hD, -, hμ, hsides, -, hcard⟩
    obtain rfl : D = ∅ := eq_empty_of_forall_notMem fun d hd => by
      have := hD d hd
      simp only [IsPolygonDiagonal] at this
      omega
    have hsupp : ∀ c ∈ μ.support, c = (0, 1) := by
      intro c hc
      rcases hμ c hc with h | ⟨h1, h2⟩ | h
      · simp at h
      · ext <;> simp <;> omega
      · exact h
    have hsum : (μ.sum fun _ r => r) = μ (0, 1) := by
      rw [Finsupp.sum_of_support_subset μ (s := {(0, 1)}) (fun c hc => by simp [hsupp c hc])
        (fun _ r => r) fun _ _ => rfl, sum_singleton]
    refine ⟨by simpa [regionSides_empty_zero_one] using hsides (0, 1) (mem_insert_self _ _),
      Prod.ext rfl (Finsupp.ext fun c => ?_)⟩
    by_cases hc : c = (0, 1)
    · subst hc
      simp only [card_empty, hsum] at hcard
      simp only [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_apply, if_neg (Ne.symm hc)]
      by_contra h
      exact hc (hsupp c (Finsupp.mem_support_iff.2 h))
  · rintro ⟨h1, rfl⟩
    refine ⟨by simp, by simp, fun c hc => ?_, fun c hc => ?_, fun _ => h1, ?_⟩
    · exact Or.inr (Or.inr (mem_singleton.1 (Finsupp.support_single_subset hc)))
    · simp only [insert_empty, mem_singleton] at hc
      subst hc
      rwa [regionSides_empty_zero_one]
    · simp only [card_empty, Finsupp.sum_single_index]
      omega

/-- The path `⟨⟩^[n - 1]` with `n ≥ 1` vertices: one endpoint and `n - 1` vertices of degree
`1`. -/
theorem typeCount_iterate_node_nil (n i : ℕ) :
    ((fun t => PlaneTree.node [t])^[n - 1] (PlaneTree.node [])).typeCount i =
      (if i = 0 then 1 else 0) + if i = 1 then n - 1 else 0 := by
  rw [typeCount_iterate_node]
  simp [PlaneTree.typeCount, PlaneTree.forestTypeCount, eq_comm]

/-- The path `⟨⟩^[n - 1]` has `n` vertices, for `n ≥ 1`. -/
theorem numVertices_iterate_node_nil {n : ℕ} (hn : 1 ≤ n) :
    ((fun t => PlaneTree.node [t])^[n - 1] (PlaneTree.node [])).numVertices = n := by
  rw [numVertices_iterate_node]
  simp [PlaneTree.numVertices, PlaneTree.forestNumVertices]
  omega

/-- For `n ≥ 2`, the only plane tree with `n` vertices and one endpoint is the path `⟨⟩^[n - 1]`,
and it is an `S`-tree exactly when `1 ∈ S`. -/
theorem mem_sTrees_one_iff {S : Set ℕ} {n : ℕ} (hn : 2 ≤ n) {τ : PlaneTree} :
    τ ∈ sTrees S n 1 ↔
      1 ∈ S ∧ τ = (fun t => PlaneTree.node [t])^[n - 1] (PlaneTree.node []) := by
  constructor
  · rintro ⟨hS, hv, h0⟩
    have hτ := PlaneTree.eq_iterate_of_typeCount_zero_eq_one h0
    rw [hv] at hτ
    refine ⟨?_, hτ⟩
    by_contra h1
    have := hS 1 le_rfl h1
    rw [hτ, typeCount_iterate_node_nil] at this
    simp at this
    omega
  · rintro ⟨h1, rfl⟩
    refine ⟨fun i hi hiS => ?_, numVertices_iterate_node_nil (by omega), ?_⟩
    · rw [typeCount_iterate_node_nil]
      simp [show i ≠ 1 from fun h => hiS (h ▸ h1)]
      omega
    · rw [typeCount_iterate_node_nil]
      simp

/-! ### The bijection and the triangulations -/

-- The tagged statement names this hypothesis; the proof does not need it.
set_option linter.unusedVariables false in
/-- Proposition 6.2.1, (vi)↔(i): for `S ⊆ ℙ`, `n, m ∈ ℙ` and `(n, m) ≠ (1, 1)` there is a
bijection from the dissections of a convex `(m + 1)`-gon into `n - m` regions, each a `k`-gon
with `k - 1 ∈ S`, onto the plane `S`-trees with `n` vertices and `m` endpoints. -/
@[enumerative_combinatorics "prop_6_2_1e"]
theorem exists_bijOn_sDissections_sTrees {S : Set ℕ} {n m : ℕ} (hS : 0 ∉ S) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (h11 : (n, m) ≠ (1, 1)) :
    ∃ f : Finset (ℕ × ℕ) × (ℕ × ℕ →₀ ℕ) → PlaneTree,
      Set.BijOn f (sDissections S n m) (sTrees S n m) := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · have hn2 : 2 ≤ n := by
      by_contra h
      exact h11 (by simp; omega)
    refine ⟨fun _ => (fun t => PlaneTree.node [t])^[n - 1] (PlaneTree.node []),
      fun p hp => ?_, fun p hp q hq _ => ?_, fun τ hτ => ?_⟩
    · exact (mem_sTrees_one_iff hn2).2 ⟨((mem_sDissections_one_iff hn2).1 hp).1, rfl⟩
    · rw [((mem_sDissections_one_iff hn2).1 hp).2, ((mem_sDissections_one_iff hn2).1 hq).2]
    · obtain ⟨h1, rfl⟩ := (mem_sTrees_one_iff hn2).1 hτ
      exact ⟨_, (mem_sDissections_one_iff hn2).2 ⟨h1, rfl⟩, rfl⟩
  · refine ⟨fun p => dissectionTree p.1 p.2 (0, m), ?_, ?_,
      fun τ hτ => exists_dissectionTree_eq hm2 hτ⟩
    · rintro ⟨D, μ⟩ ⟨hD, hDc, hμ, hsides, hμS, hcard⟩
      refine ⟨isSTree_dissectionTree hDc hμS (by omega) ?_, ?_, ?_⟩
      · intro d hd hd2
        rw [chordsBelow_root_eq (by omega) hD] at hd
        rcases mem_insert.1 hd with rfl | hd
        · exact hsides _ (mem_insert_self _ _)
        rcases mem_union.1 hd with hd | hd
        · exact hsides _ (mem_insert_of_mem hd)
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hd
          simp at hd2
      · change (dissectionTree D μ (0, m)).numVertices = n
        rw [numVertices_dissectionTree hDc μ (by omega), card_chordsBelow_root hm2 hD,
          sum_chordsBelow_root (by omega) hD hμ]
        omega
      · change (dissectionTree D μ (0, m)).typeCount 0 = m
        rw [typeCount_zero_dissectionTree hDc μ (by omega)]
        omega
    · rintro ⟨D, μ⟩ ⟨hD, hDc, hμ, -⟩ ⟨D', μ'⟩ ⟨hD', hD'c, hμ', -⟩ h
      exact dissectionTree_injective hm2 hD hD' hDc hD'c hμ hμ' h

/-- The triangulations of the convex `(n + 2)`-gon are the `{2}`-dissections of it into `n`
regions (which carry no curved copies, as `1 ∉ {2}`). -/
theorem sDissections_two_eq_image (n : ℕ) (hn : 1 ≤ n) :
    sDissections {2} (2 * n + 1) (n + 1) =
      (fun D => (D, (0 : ℕ × ℕ →₀ ℕ))) '' polygonTriangulations n := by
  ext ⟨D, μ⟩
  simp only [sDissections, polygonTriangulations, IsSDissection, Set.mem_ofPred_eq,
    Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hD, hDc, -, hsides, hμ, hcard⟩
    obtain rfl : μ = 0 := by
      by_contra h
      simpa using hμ h
    refine ⟨D, ⟨hD, hDc, ?_, fun c hc => ?_⟩, rfl, rfl⟩
    · simp only [Finsupp.sum_zero_index] at hcard
      omega
    · have := hsides c hc
      simp only [Set.mem_singleton_iff] at this
      omega
  · rintro ⟨D', ⟨hD, hDc, hcard, hsides⟩, rfl, rfl⟩
    refine ⟨hD, hDc, by simp, fun c hc => by simp [hsides c hc], fun h => absurd rfl h, ?_⟩
    simp only [Finsupp.sum_zero_index]
    omega

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- Corollary 6.2.3(vi): for `n ≥ 1`, the Catalan number `C_n` counts the triangulations of a
convex `(n + 2)`-gon. -/
@[enumerative_combinatorics "cor_6_2_3f"]
theorem ncard_polygonTriangulations {n : ℕ} (hn : 1 ≤ n) :
    (polygonTriangulations n).ncard = catalan n := by
  obtain ⟨f, hf⟩ := exists_bijOn_sDissections_sTrees (S := {2}) (n := 2 * n + 1) (m := n + 1)
    (by simp) (by omega) (by omega) (by simp; omega)
  rw [← Set.ncard_image_of_injective _ fun a b hab => (Prod.mk.inj hab).1,
    ← sDissections_two_eq_image n hn, hf.ncard_eq]
  exact (numSTrees_two_catalan n).1

end EnumerativeCombinatorics
