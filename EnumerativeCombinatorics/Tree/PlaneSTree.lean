/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic
public import EnumerativeCombinatorics.Tree.CycleLemma
public import EnumerativeCombinatorics.Tree.SBracketing
public import EnumerativeCombinatorics.Tree.StepSequence

/-!
# Plane `S`-trees and their encodings (Propositions 6.2.1(i)-(v) and 6.2.2)

Results of Section 6.2 of Stanley, *Enumerative Combinatorics* Vol. 2 (pp. 169-172). The objects
of Section 6.2 (plane `S`-trees and their counts `T_S(m, n)`, `T_S(n)`, the six classes of
Proposition 6.2.1, ballot sequences, Dyck paths and triangulations, and the series of
Proposition 6.2.4) are in `EnumerativeCombinatorics.Definitions`.

A plane tree is determined by its word, a list of `n` letters each less than `n`, so there are
finitely many plane trees with `n` vertices. If every vertex of positive degree of a plane forest
`σ` with `c` components has degree `k ≥ 1`, then equation (5.49) reads `N(σ) = r₀(σ) + r_k(σ)` and
`r₀(σ) = (k - 1) r_k(σ) + c`. Taking `c = 1` gives the second case of Proposition 6.2.2; the first
case follows from Theorem 5.3.10 applied to the type `r₀ = (k - 1) j + 1`, `r_k = j`, the plane
forests of that type all having one component.

## Main results

* `exists_bijOn_sTrees_stepSeqs`, `exists_bijOn_stepSeqs_lukPaths`,
  `exists_bijOn_lukPaths_diagPaths`: the bijections (i)↔(ii), (ii)↔(iv), (iv)↔(v) of
  Proposition 6.2.1 (the bijection (i)↔(iii), `exists_bijOn_sTrees_sBracketings`, is in
  `EnumerativeCombinatorics.Tree.SBracketing`);
* `finite_setOf_length_eq_forall_lt`: finitely many words of length `n` over `{0, …, n - 1}`;
* `PlaneTree.finite_setOf_numVertices_eq`: there are finitely many plane trees with `n` vertices;
* `PlaneTree.forestTypeCount_eq_zero_of_le`: `rᵢ(σ) = 0` for `i ≥ N(σ)`;
* `PlaneTree.forestNumVertices_eq_of_forestTypeCount_eq_zero`,
  `PlaneTree.forestTypeCount_zero_eq_of_forestTypeCount_eq_zero`: the vertices and endpoints of a
  forest all of whose degrees lie in `{0, k}`;
* `forestTypeCount_singleton_eq_of_mem_sTrees`, `exists_mem_sTrees_of_forestTypeCount_eq`: the
  plane `{k + 1}`-trees of Proposition 6.2.2 are the plane forests of one type;
* `numSTrees_singleton`, `numSTrees_singleton_eq_zero`: Proposition 6.2.2, the numbers
  `T_k(m, n)`.

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Finitely many plane trees with `n` vertices -/

/-- A list of natural numbers of length `n` with all entries less than `n`: finitely many. -/
theorem finite_setOf_length_eq_forall_lt (n : ℕ) :
    {l : List ℕ | l.length = n ∧ ∀ x ∈ l, x < n}.Finite := by
  refine ((List.finite_length_eq (Fin n) n).image (List.map Fin.val)).subset ?_
  rintro l ⟨hl, hlt⟩
  exact ⟨l.attach.map fun x => ⟨x.1, hlt x.1 x.2⟩, by simp [hl], by simp⟩

/-! ### Degrees at least the number of vertices -/

mutual

/-- A plane tree with `N` vertices has no vertex of degree `i ≥ N`. -/
theorem typeCount_eq_zero_of_le {i : ℕ} :
    ∀ τ : PlaneTree, τ.numVertices ≤ i → τ.typeCount i = 0
  | .node ts, h => by
    rw [PlaneTree.numVertices] at h
    have hlen := length_le_forestNumVertices ts
    rw [PlaneTree.typeCount, forestTypeCount_eq_zero_of_le' ts (by omega),
      if_neg (by omega)]

/-- A plane forest with `N` vertices has no vertex of degree `i ≥ N`. -/
theorem forestTypeCount_eq_zero_of_le' {i : ℕ} :
    ∀ σ : PlaneForest, PlaneTree.forestNumVertices σ ≤ i → PlaneTree.forestTypeCount i σ = 0
  | [], _ => by simp [PlaneTree.forestTypeCount]
  | t :: ts, h => by
    rw [PlaneTree.forestNumVertices] at h
    rw [PlaneTree.forestTypeCount, typeCount_eq_zero_of_le t (by omega),
      forestTypeCount_eq_zero_of_le' ts (by omega)]

end

/-! ### Forests all of whose degrees lie in `{0, k}` -/

/-- A sum over `range (N + 1)` of terms vanishing outside `{0, k}`, with the `k`-term vanishing
when `N < k`. -/
theorem sum_range_eq_of_eq_zero {M : Type*} [AddCommMonoid M] {N k : ℕ} (hk : 1 ≤ k)
    (f : ℕ → M) (hf : ∀ i, 1 ≤ i → i ≠ k → f i = 0) (hfk : N < k → f k = 0) :
    ∑ i ∈ range (N + 1), f i = f 0 + f k := by
  by_cases hNk : k ≤ N
  · rw [Finset.sum_eq_add_of_mem 0 k (by simp) (by simp; omega) (by omega)]
    intro i _ hi
    exact hf i (by omega) hi.2
  · rw [hfk (by omega), add_zero]
    refine Finset.sum_eq_single_of_mem 0 (by simp) fun i hi hi0 => hf i (by omega) ?_
    simp only [mem_range] at hi
    omega

/-- A plane forest all of whose vertices of positive degree have degree `k ≥ 1` has
`N(σ) = r₀(σ) + r_k(σ)` vertices. -/
@[enumerative_combinatorics "lem_6_2_p172_k_forest_vertices"]
theorem PlaneTree.forestNumVertices_eq_of_forestTypeCount_eq_zero {σ : PlaneForest} {k : ℕ}
    (hk : 1 ≤ k) (h : ∀ i, 1 ≤ i → i ≠ k → PlaneTree.forestTypeCount i σ = 0) :
    PlaneTree.forestNumVertices σ =
      PlaneTree.forestTypeCount 0 σ + PlaneTree.forestTypeCount k σ := by
  rw [← sum_range_eq_of_eq_zero hk _ h fun hlt =>
    forestTypeCount_eq_zero_of_le' σ hlt.le, PlaneTree.sum_forestTypeCount_eq]

/-- A plane forest with `c` components all of whose vertices of positive degree have degree
`k ≥ 1` has `r₀(σ) = (k - 1) r_k(σ) + c` endpoints. -/
@[enumerative_combinatorics "lem_6_2_p172_k_forest_endpoints"]
theorem PlaneTree.forestTypeCount_zero_eq_of_forestTypeCount_eq_zero {σ : PlaneForest} {k : ℕ}
    (hk : 1 ≤ k) (h : ∀ i, 1 ≤ i → i ≠ k → PlaneTree.forestTypeCount i σ = 0) :
    PlaneTree.forestTypeCount 0 σ = (k - 1) * PlaneTree.forestTypeCount k σ + σ.length := by
  have hsum := PlaneTree.sum_sub_one_mul_forestTypeCount_eq σ
  rw [sum_range_eq_of_eq_zero hk (fun i => ((i : ℤ) - 1) *
      PlaneTree.forestTypeCount i σ) (fun i hi hik => by simp [h i hi hik]) fun hlt => by
      simp [forestTypeCount_eq_zero_of_le' σ hlt.le]] at hsum
  zify
  rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]
  push_cast at hsum
  linarith

/-! ### Proposition 6.2.2 -/

/-- A one-component forest has the vertex counts of its tree. -/
theorem forestTypeCount_singleton (i : ℕ) (τ : PlaneTree) :
    PlaneTree.forestTypeCount i [τ] = τ.typeCount i := by
  simp [PlaneTree.forestTypeCount]

/-- A one-component forest has the number of vertices of its tree. -/
theorem forestNumVertices_singleton (τ : PlaneTree) :
    PlaneTree.forestNumVertices [τ] = τ.numVertices := by
  simp [PlaneTree.forestNumVertices]

/-- The one-component forest of a plane `{k}`-tree has no vertex of degree `i ≥ 1` other
than `k`. -/
theorem forestTypeCount_singleton_eq_zero_of_isSTree {k : ℕ} {τ : PlaneTree}
    (hS : IsSTree {k} τ) : ∀ i, 1 ≤ i → i ≠ k → PlaneTree.forestTypeCount i [τ] = 0 :=
  fun i hi hik => by
    rw [forestTypeCount_singleton]
    exact hS i hi (by simpa using hik)

/-- A plane `{k + 1}`-tree with `(k + 1) j + 1` vertices and `k j + 1` endpoints, as
a one-component forest, has the type `r` with `r₀ = k j + 1`, `r_{k+1} = j` and `rᵢ = 0`
otherwise. -/
theorem forestTypeCount_singleton_eq_of_mem_sTrees {k j : ℕ} {r : ℕ →₀ ℕ}
    (hr0 : r 0 = k * j + 1) (hrk : r (k + 1) = j) (hri : ∀ i, i ≠ 0 → i ≠ k + 1 → r i = 0)
    {τ : PlaneTree} (hτ : τ ∈ sTrees {k + 1} ((k + 1) * j + 1) (k * j + 1)) (i : ℕ) :
    PlaneTree.forestTypeCount i [τ] = r i := by
  obtain ⟨hS, hn, hm⟩ := hτ
  have h1 := PlaneTree.forestNumVertices_eq_of_forestTypeCount_eq_zero (by omega)
    (forestTypeCount_singleton_eq_zero_of_isSTree hS)
  simp only [forestTypeCount_singleton, forestNumVertices_singleton] at h1
  rw [forestTypeCount_singleton]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [hm, hr0]
  rcases eq_or_ne i (k + 1) with rfl | hik
  · have : (k + 1) * j + 1 = k * j + 1 + j := by ring
    omega
  · rw [hri i hi0 hik]
    exact hS i (by omega) (by simpa using hik)

/-- A plane forest of type `r` with `r₀ = k j + 1`, `r_{k+1} = j` and `rᵢ = 0` otherwise is a
plane `{k + 1}`-tree with `(k + 1) j + 1` vertices and `k j + 1` endpoints. -/
theorem exists_mem_sTrees_of_forestTypeCount_eq {k j : ℕ} {r : ℕ →₀ ℕ}
    (hr0 : r 0 = k * j + 1) (hrk : r (k + 1) = j) (hri : ∀ i, i ≠ 0 → i ≠ k + 1 → r i = 0)
    {σ : PlaneForest} (hσ : ∀ i, PlaneTree.forestTypeCount i σ = r i) :
    ∃ τ ∈ sTrees {k + 1} ((k + 1) * j + 1) (k * j + 1), [τ] = σ := by
  have hS' : ∀ i, 1 ≤ i → i ≠ k + 1 → PlaneTree.forestTypeCount i σ = 0 :=
    fun i hi hik => by rw [hσ i, hri i (by omega) hik]
  have h1 := PlaneTree.forestNumVertices_eq_of_forestTypeCount_eq_zero (by omega) hS'
  have h2 :=
    PlaneTree.forestTypeCount_zero_eq_of_forestTypeCount_eq_zero (by omega) hS'
  rw [hσ 0, hσ (k + 1), hr0, hrk, Nat.add_sub_cancel] at h2
  obtain ⟨τ, rfl⟩ : ∃ τ, σ = [τ] := by
    match σ, h2 with
    | [τ], _ => exact ⟨τ, rfl⟩
    | [], h2 => simp at h2
    | _ :: _ :: _, h2 => simp at h2
  refine ⟨τ, ⟨fun i hi hik => ?_, ?_, ?_⟩, rfl⟩
  · rw [← forestTypeCount_singleton]
    exact hS' i hi (by simpa using hik)
  · rw [← forestNumVertices_singleton, h1, hσ 0, hσ (k + 1), hr0, hrk]
    ring
  · rw [← forestTypeCount_singleton, hσ 0, hr0]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

variable {S : Set ℕ} {n m : ℕ}

/-- Proposition 6.2.1, (i)↔(ii): for `n, m ∈ ℙ` there is a bijection from the plane `S`-trees
with `n` vertices and `m` endpoints onto the step sequences of class (ii). (The book's `S ⊆ ℙ` is
not needed.) -/
@[enumerative_combinatorics "prop_6_2_1a"]
theorem exists_bijOn_sTrees_stepSeqs (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ f : PlaneTree → List ℤ, Set.BijOn f (sTrees S n m) (stepSeqs S n m) :=
  ⟨stepSeq, fun _ hτ => stepSeq_mem_stepSeqs hτ,
    fun _ _ _ _ h => stepSeq_injective h,
    fun _ hl => exists_stepSeq_eq hn hm hl⟩

/-- Proposition 6.2.1, (ii)↔(iv): for `n ∈ ℙ` there is a bijection from the step sequences of
class (ii) onto the lattice paths of class (iv). (The book's `S ⊆ ℙ` and `m ∈ ℙ` are not
needed.) -/
@[enumerative_combinatorics "prop_6_2_1c"]
theorem exists_bijOn_stepSeqs_lukPaths (hn : 1 ≤ n) :
    ∃ f : List ℤ → List (ℤ × ℤ), Set.BijOn f (stepSeqs S n m) (lukPaths S n m) := by
  refine ⟨fun l => l.map lukStep, ?_⟩
  refine Set.InvOn.bijOn (f' := fun p => p.map Prod.snd) ⟨fun l _ => ?_, fun p hp => ?_⟩
    (fun l hl => ?_) (fun p hp => ?_)
  · simp [List.map_map, Function.comp_def, lukStep]
  · exact map_snd_map_lukStep p fun s hs => (hp.1 s hs).1
  · obtain ⟨hlen, hst, hcnt, hpre, hsum⟩ := hl
    refine ⟨fun s hs => ?_, ?_, ?_, fun j => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
      exact ⟨rfl, hst i hi⟩
    · change List.count (lukStep (-1)) _ = _
      rw [List.count_map_of_injective _ _ lukStep_injective, hcnt]
    · rw [sum_map_lukStep, hlen, hsum]
      simp [Nat.cast_sub hn]
    · rw [← List.map_take, sum_map_lukStep]
      exact hpre j
  · obtain ⟨hst, hcnt, hsum, hpre⟩ := hp
    have h1 : ∀ s ∈ p, s.1 = 1 := fun s hs => (hst s hs).1
    have hp' := map_snd_map_lukStep p h1
    refine ⟨?_, fun i hi => ?_, ?_, fun j => ?_, ?_⟩
    · have := sum_fst_of_forall_fst_eq_one p h1
      rw [hsum] at this
      simp only [List.length_map]
      omega
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hi
      exact (hst s hs).2
    · rw [← hp'] at hcnt
      change List.count (lukStep (-1)) _ = _ at hcnt
      rwa [List.count_map_of_injective _ _ lukStep_injective] at hcnt
    · have := hpre j
      rw [← hp', ← List.map_take, sum_map_lukStep] at this
      exact this
    · have := congrArg (fun q : ℤ × ℤ => q.2) hsum
      rw [← hp', sum_map_lukStep] at this
      exact this

/-- Proposition 6.2.1, (iv)↔(v): for `S ⊆ ℙ` and `n, m ∈ ℙ` there is a bijection from the lattice
paths of class (iv) onto the lattice paths of class (v). -/
@[enumerative_combinatorics "prop_6_2_1d"]
theorem exists_bijOn_lukPaths_diagPaths (hS : 0 ∉ S) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ f : List (ℤ × ℤ) → List (ℤ × ℤ), Set.BijOn f (lukPaths S n m) (diagPaths S n m) := by
  have key : ∀ q : List (ℤ × ℤ), (∀ s ∈ q, IsDiagStep S s) →
      ((q.map lukStepOfDiag).count (1, -1) = q.count (0, 1) ∧ q.sum.2 = q.count (0, 1)) ∧
      (q.map lukStepOfDiag).sum = ((q.length : ℤ), q.sum.1 - q.sum.2) ∧
      ∀ j, ((q.map lukStepOfDiag).take j).sum.2 = (q.take j).sum.1 - (q.take j).sum.2 :=
    fun q h => ⟨count_map_lukStepOfDiag hS q h, sum_map_lukStepOfDiag q, fun j => by
      rw [← List.map_take, sum_map_lukStepOfDiag]⟩
  have inv1 : ∀ p ∈ lukPaths S n m, (p.map diagStep).map lukStepOfDiag = p := by
    intro p hp
    rw [List.map_map]
    conv_rhs => rw [← List.map_id p]
    exact List.map_congr_left fun s hs => lukStepOfDiag_diagStep (hp.1 s hs)
  have inv2 : ∀ q ∈ diagPaths S n m, (q.map lukStepOfDiag).map diagStep = q := by
    intro q hq
    rw [List.map_map]
    conv_rhs => rw [← List.map_id q]
    exact List.map_congr_left fun s hs => diagStep_lukStepOfDiag hS (hq.1 s hs)
  refine ⟨fun p => p.map diagStep, ?_⟩
  refine Set.InvOn.bijOn (f' := fun q => q.map lukStepOfDiag) ⟨inv1, inv2⟩
    (fun p hp => ?_) (fun q hq => ?_)
  · have hp' := inv1 p hp
    obtain ⟨hst, hcnt, hsum, hpre⟩ := hp
    have hst' : ∀ s ∈ p.map diagStep, IsDiagStep S s := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      obtain ⟨-, h2⟩ := hst t ht
      unfold diagStep IsDiagStep
      split_ifs with hb
      · exact Or.inl rfl
      · rcases h2 with h2 | ⟨k, hk, h2⟩
        · exact absurd h2 hb
        · exact Or.inr ⟨k, hk, by rw [h2]⟩
    obtain ⟨⟨hc1, hc2⟩, hs, hpr⟩ := key _ hst'
    rw [hp'] at hc1 hs hpr
    have hlen := sum_fst_of_forall_fst_eq_one p fun s hs => (hst s hs).1
    rw [hsum] at hlen hs
    simp only [Prod.mk.injEq] at hs
    refine ⟨hst', ?_, ?_, fun j => ?_⟩
    · simp only [List.length_map]
      omega
    · ext
      · omega
      · omega
    · have := hpre j
      rw [hpr j] at this
      omega
  · obtain ⟨hst, hlen, hsum, hpre⟩ := hq
    obtain ⟨⟨hc1, hc2⟩, hs, hpr⟩ := key q hst
    refine ⟨fun s hs => ?_, ?_, ?_, fun j => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      rcases hst t ht with rfl | ⟨k, hk, rfl⟩
      · exact ⟨rfl, Or.inl (by simp [lukStepOfDiag])⟩
      · exact ⟨rfl, Or.inr ⟨k, hk, by simp [lukStepOfDiag]⟩⟩
    · rw [hc1]
      rw [hsum] at hc2
      simp only at hc2
      omega
    · rw [hs, hlen, hsum]
      simp [Nat.cast_sub hn]
    · rw [hpr j]
      have := hpre j
      omega

/-- There are finitely many plane trees with `n` vertices (used silently on p. 172). -/
@[enumerative_combinatorics "lem_6_2_p172_finite_trees"]
theorem PlaneTree.finite_setOf_numVertices_eq (n : ℕ) :
    {τ : PlaneTree | τ.numVertices = n}.Finite := by
  refine Set.Finite.of_injOn (f := PlaneTree.word) ?_
    (fun _ _ _ _ h => word_injective _ _ h) (finite_setOf_length_eq_forall_lt n)
  rintro τ rfl
  exact ⟨length_word τ, lt_numVertices_of_mem_word τ⟩

/-- A plane forest with `N` vertices has no vertex of degree `i ≥ N`. -/
@[enumerative_combinatorics "lem_6_2_p172_typeCount_vanish"]
theorem PlaneTree.forestTypeCount_eq_zero_of_le {σ : PlaneForest} {i : ℕ}
    (h : PlaneTree.forestNumVertices σ ≤ i) : PlaneTree.forestTypeCount i σ = 0 :=
  forestTypeCount_eq_zero_of_le' σ h

/-- Proposition 6.2.2, first case: for `k ≥ 1` and `j ≥ 0`, with `n = kj + 1` and
`m = (k - 1)j + 1`, `T_k(m, n) = (1/n) C(n, j)`. -/
@[enumerative_combinatorics "prop_6_2_2a"]
theorem numSTrees_singleton (k j : ℕ) (hk : 1 ≤ k) :
    (numSTrees {k} ((k - 1) * j + 1) (k * j + 1) : ℚ) =
      ((k * j + 1).choose j : ℚ) / (k * j + 1 : ℕ) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set r : ℕ →₀ ℕ := Finsupp.single 0 (k * j + 1) + Finsupp.single (k + 1) j with hr
  have hr0 : r 0 = k * j + 1 := by simp [hr]
  have hrk : r (k + 1) = j := by simp [hr]
  have hri : ∀ i, i ≠ 0 → i ≠ k + 1 → r i = 0 := fun i h0 hik => by
    simp [hr, Ne.symm h0, Ne.symm hik]
  have hsum : r.sum (fun _ x => x) = (k + 1) * j + 1 := by
    rw [hr, Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    ring
  have hsum' : r.sum (fun i x => (1 - (i : ℤ)) * x) = ((1 : ℕ) : ℤ) := by
    rw [hr, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    push_cast
    ring
  obtain ⟨-, hcard⟩ := PlaneTree.ncard_forestTypeCount_eq le_rfl hsum hsum'
  have hmult : r.multinomial = ((k + 1) * j + 1).choose j := by
    have hsupp : r.support ⊆ {0, k + 1} := fun i hi => by
      by_contra hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      exact (Finsupp.mem_support_iff.mp hi) (hri i hne.1 hne.2)
    rw [← Finsupp.multinomial_of_support_subset hsupp, Nat.binomial_eq_choose (by omega), hr0,
      hrk, Nat.choose_symm_add]
    congr 1
    ring
  have himage : (fun τ : PlaneTree => [τ]) '' sTrees {k + 1} ((k + 1) * j + 1) (k * j + 1) =
      {σ : PlaneForest | ∀ i, PlaneTree.forestTypeCount i σ = r i} := by
    ext σ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact forestTypeCount_singleton_eq_of_mem_sTrees hr0 hrk hri hτ
    · exact exists_mem_sTrees_of_forestTypeCount_eq hr0 hrk hri
  have hinj : Function.Injective fun τ : PlaneTree => [τ] := fun _ _ h => by simpa using h
  rw [numSTrees, ← Set.ncard_image_of_injective _ hinj, himage, hcard, hmult]
  push_cast
  ring

/-- Proposition 6.2.2, second case: for `k ≥ 1`, `T_k(m, n) = 0` unless `n = kj + 1` and
`m = (k - 1)j + 1` for some `j ≥ 0`. -/
@[enumerative_combinatorics "prop_6_2_2b"]
theorem numSTrees_singleton_eq_zero (k m n : ℕ) (hk : 1 ≤ k)
    (h : ¬ ∃ j, n = k * j + 1 ∧ m = (k - 1) * j + 1) : numSTrees {k} m n = 0 := by
  rw [numSTrees]
  convert Set.ncard_empty PlaneTree
  refine Set.eq_empty_of_forall_notMem fun τ ⟨hS, hn, hm⟩ => h ⟨τ.typeCount k, ?_⟩
  have hS' := forestTypeCount_singleton_eq_zero_of_isSTree hS
  have h1 := PlaneTree.forestNumVertices_eq_of_forestTypeCount_eq_zero hk hS'
  have h2 := PlaneTree.forestTypeCount_zero_eq_of_forestTypeCount_eq_zero hk hS'
  simp only [forestTypeCount_singleton, forestNumVertices_singleton,
    List.length_singleton] at h1 h2
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2 ⊢
  constructor
  · rw [← hn, h1, h2]
    ring
  · rw [← hm, h2]

end EnumerativeCombinatorics
