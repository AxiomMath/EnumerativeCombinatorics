/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic
public import EnumerativeCombinatorics.Tree.PlaneForestWord
public import EnumerativeCombinatorics.Tree.SBracketing

/-!
# The generating function of plane `S`-trees (Proposition 6.2.4)

Proposition 6.2.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (pp. 173-174), equation (6.15):
`u = tx + x ∑_{j ∈ S} u^j` for `u = ∑ T_S(m, n) t^m x^n`, with `t = X 0`, `x = X 1` and
`∑_{j ∈ S} u^j` the composition of `∑_{j ∈ S} y^j` with `u` (which has zero constant term).

The coefficient of `t^m x^n` in `u^j` counts the plane forests of `j` plane `S`-trees with `n`
vertices and `m` endpoints: splitting off the first component of a forest is a bijection onto
pairs of a tree and a forest of `j - 1` trees, which is the product formula for coefficients.
Removing the root of a plane `S`-tree with more than one vertex leaves a forest of `j ∈ S` plane
`S`-trees, and summing over `j` gives `u = tx + x ∑_{j ∈ S} u^j`.

## Main results

* `coeff_treeBivariateGF_pow_eq`, `coeff_treeBivariateGF_pow`: the coefficients of `u^j`.
* `PlaneTree.bijOn_node_sTrees`: the root decomposition of plane `S`-trees.
* `ncard_sTrees_succ`: the plane `S`-trees with `n + 1` vertices, counted by the root
  decomposition.
* `treeBivariateGF_eq`: Proposition 6.2.4, (6.15).

## Implementation notes

The finiteness of the set of plane forests with at most `N` vertices is proved here directly by
induction on `N` (`finite_setOf_forestNumVertices_le`).

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Additivity and finiteness of plane forests -/

/-- The number of vertices of a concatenation of plane forests is the sum of their numbers of
vertices. -/
theorem forestNumVertices_append (a b : PlaneForest) :
    PlaneTree.forestNumVertices (a ++ b) =
      PlaneTree.forestNumVertices a + PlaneTree.forestNumVertices b := by
  induction a with
  | nil => simp [PlaneTree.forestNumVertices]
  | cons t ts ih =>
    simp only [List.cons_append, PlaneTree.forestNumVertices, ih]
    omega

/-- The number of vertices with `i` children in a concatenation of plane forests is the sum of
those numbers for the two forests. -/
theorem forestTypeCount_append (i : ℕ) (a b : PlaneForest) :
    PlaneTree.forestTypeCount i (a ++ b) =
      PlaneTree.forestTypeCount i a + PlaneTree.forestTypeCount i b := by
  induction a with
  | nil => simp [PlaneTree.forestTypeCount]
  | cons t ts ih =>
    simp only [List.cons_append, PlaneTree.forestTypeCount, ih]
    omega

/-- There are finitely many plane forests with at most `N` vertices. -/
theorem finite_setOf_forestNumVertices_le (N : ℕ) :
    {σ : PlaneForest | PlaneTree.forestNumVertices σ ≤ N}.Finite := by
  induction N with
  | zero =>
    refine (Set.finite_singleton ([] : PlaneForest)).subset fun σ hσ => ?_
    cases σ with
    | nil => rfl
    | cons t ts =>
      have := one_le_numVertices t
      simp only [Set.mem_ofPred_eq, PlaneTree.forestNumVertices] at hσ
      omega
  | succ N ih =>
    refine (((ih.prod ih).image
      (fun x : PlaneForest × PlaneForest => PlaneTree.node x.1 :: x.2)).insert []).subset
      fun σ hσ => ?_
    cases σ with
    | nil => simp
    | cons t rest =>
      cases t with
      | node ts =>
        simp only [Set.mem_ofPred_eq, PlaneTree.forestNumVertices, PlaneTree.numVertices] at hσ
        refine Or.inr ⟨(ts, rest), ⟨?_, ?_⟩, rfl⟩ <;> simp only [Set.mem_ofPred_eq] <;> omega

/-! ### The forests counted by `u^j` -/

/-- The plane forests of `j` plane `S`-trees with `e 1` vertices and `e 0` endpoints. -/
def forestSet (S : Set ℕ) (j : ℕ) (e : Fin 2 →₀ ℕ) : Set PlaneForest :=
  {σ | σ.length = j ∧ (∀ τ ∈ σ, IsSTree S τ) ∧
    PlaneTree.forestNumVertices σ = e 1 ∧ PlaneTree.forestTypeCount 0 σ = e 0}

/-- The set `forestSet S j e` is finite. -/
theorem finite_forestSet (S : Set ℕ) (j : ℕ) (e : Fin 2 →₀ ℕ) : (forestSet S j e).Finite :=
  (finite_setOf_forestNumVertices_le (e 1)).subset fun _ h => h.2.2.1.le

/-- The number of endpoints and the number of vertices of a plane forest, as an exponent of
`t^m x^n`. -/
noncomputable def forestVec (σ : PlaneForest) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (PlaneTree.forestTypeCount 0 σ) +
    Finsupp.single 1 (PlaneTree.forestNumVertices σ)

/-- `forestVec σ = e` exactly when `σ` has `e 1` vertices and `e 0` endpoints. -/
theorem forestVec_eq_iff (σ : PlaneForest) (e : Fin 2 →₀ ℕ) :
    forestVec σ = e ↔
      PlaneTree.forestNumVertices σ = e 1 ∧ PlaneTree.forestTypeCount 0 σ = e 0 := by
  constructor
  · rintro rfl
    simp [forestVec]
  · rintro ⟨h1, h0⟩
    ext i
    fin_cases i <;> simp [forestVec, h0, h1]

/-- `forestVec` is additive under concatenation of plane forests. -/
theorem forestVec_append (a b : PlaneForest) :
    forestVec (a ++ b) = forestVec a + forestVec b := by
  simp only [forestVec, forestNumVertices_append, forestTypeCount_append, Finsupp.single_add]
  abel

/-- A plane forest lies in `forestSet S j e` iff it has `j` components, each a plane `S`-tree,
and `forestVec σ = e`. -/
theorem mem_forestSet_iff (S : Set ℕ) (j : ℕ) (e : Fin 2 →₀ ℕ) (σ : PlaneForest) :
    σ ∈ forestSet S j e ↔ σ.length = j ∧ (∀ τ ∈ σ, IsSTree S τ) ∧ forestVec σ = e := by
  rw [forestVec_eq_iff]
  rfl

/-- The number of plane `S`-trees with `e 1` vertices and `e 0` endpoints equals the number of
forests in `forestSet S 1 e`. -/
theorem ncard_sTrees_eq (S : Set ℕ) (e : Fin 2 →₀ ℕ) :
    (sTrees S (e 1) (e 0)).ncard = (forestSet S 1 e).ncard := by
  have : forestSet S 1 e = (fun τ : PlaneTree => [τ]) '' sTrees S (e 1) (e 0) := by
    ext σ
    constructor
    · rintro ⟨hl, hS, hn, hm⟩
      obtain ⟨τ, rfl⟩ := List.length_eq_one_iff.mp hl
      refine ⟨τ, ⟨hS τ (by simp), ?_, ?_⟩, rfl⟩
      · simpa [PlaneTree.forestNumVertices] using hn
      · simpa [PlaneTree.forestTypeCount] using hm
    · rintro ⟨τ, ⟨hS, hn, hm⟩, rfl⟩
      refine ⟨rfl, by simpa using hS, ?_, ?_⟩
      · simpa [PlaneTree.forestNumVertices] using hn
      · simpa [PlaneTree.forestTypeCount] using hm
  rw [this, Set.ncard_image_of_injective _ List.singleton_injective]

/-- The coefficient of `t^(e 0) x^(e 1)` in `u` is the number of forests in `forestSet S 1 e`. -/
theorem coeff_treeBivariateGF (R : Type*) [CommRing R] (S : Set ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (treeBivariateGF R S) = ((forestSet S 1 e).ncard : R) := by
  rw [← ncard_sTrees_eq]
  rfl

/-- Concatenation is injective on pairs whose first factor is a forest of one tree. -/
theorem injOn_append_forestSet_one (S : Set ℕ) (p : Fin 2 →₀ ℕ) (B : Set PlaneForest) :
    Set.InjOn (fun x : PlaneForest × PlaneForest => x.1 ++ x.2) (forestSet S 1 p ×ˢ B) := by
  rintro ⟨a, b⟩ ⟨ha, -⟩ ⟨a', b'⟩ ⟨ha', -⟩ h
  obtain ⟨rfl, rfl⟩ := List.append_inj h (ha.1.trans ha'.1.symm)
  rfl

/-- Splitting off the first component of a forest of `j + 1` trees. -/
theorem ncard_forestSet_succ (S : Set ℕ) (j : ℕ) (e : Fin 2 →₀ ℕ) :
    (forestSet S (j + 1) e).ncard =
      ∑ p ∈ antidiagonal e, (forestSet S 1 p.1).ncard * (forestSet S j p.2).ncard := by
  classical
  have hfin := finite_forestSet S (j + 1) e
  rw [Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_fiberwise
      (f := fun σ : PlaneForest => (forestVec (σ.take 1), forestVec (σ.drop 1)))
      (t := antidiagonal e)]
  · refine Finset.sum_congr rfl fun ⟨p₁, p₂⟩ hp => ?_
    simp only [HasAntidiagonal.mem_antidiagonal] at hp
    rw [← Set.ncard_prod, ← (injOn_append_forestSet_one S p₁ _).ncard_image,
      ← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_prod, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨hσ, h1, h2⟩
      rw [mem_forestSet_iff] at hσ
      refine ⟨σ.take 1, σ.drop 1, ⟨?_, ?_⟩, List.take_append_drop 1 σ⟩
      · rw [mem_forestSet_iff]
        exact ⟨by simp [hσ.1], fun τ hτ => hσ.2.1 τ (List.mem_of_mem_take hτ), h1⟩
      · rw [mem_forestSet_iff]
        exact ⟨by simp [hσ.1], fun τ hτ => hσ.2.1 τ (List.mem_of_mem_drop hτ), h2⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      rw [mem_forestSet_iff] at ha hb
      have ht : (a ++ b).take 1 = a := List.take_left' ha.1
      have hd : (a ++ b).drop 1 = b := List.drop_left' ha.1
      refine ⟨?_, by rw [ht, ha.2.2], by rw [hd, hb.2.2]⟩
      rw [mem_forestSet_iff]
      exact ⟨by simp [ha.1, hb.1, Nat.add_comm],
        fun τ hτ => (List.mem_append.mp hτ).elim (ha.2.1 τ) (hb.2.1 τ),
        by rw [forestVec_append, ha.2.2, hb.2.2, hp]⟩
  · intro σ hσ
    simp only [Set.Finite.coe_toFinset] at hσ
    rw [mem_forestSet_iff] at hσ
    rw [Finset.mem_coe, HasAntidiagonal.mem_antidiagonal]
    change forestVec (σ.take 1) + forestVec (σ.drop 1) = e
    rw [← forestVec_append, List.take_append_drop, hσ.2.2]

/-- The empty forest has no vertices and no endpoints. -/
theorem forestVec_nil : forestVec [] = 0 := by
  simp [forestVec, PlaneTree.forestNumVertices, PlaneTree.forestTypeCount]

open scoped Classical in
/-- The only forest of no trees is the empty forest. -/
theorem forestSet_zero (S : Set ℕ) (e : Fin 2 →₀ ℕ) :
    forestSet S 0 e = if e = 0 then {[]} else ∅ := by
  ext σ
  rw [mem_forestSet_iff, List.length_eq_zero_iff]
  constructor
  · rintro ⟨rfl, -, h⟩
    rw [forestVec_nil] at h
    simp [← h]
  · intro h
    split_ifs at h with he
    · obtain rfl : σ = [] := h
      exact ⟨rfl, by simp, forestVec_nil.trans he.symm⟩
    · exact (Set.notMem_empty σ h).elim

/-! ### The coefficients of `u^j` and the root decomposition -/

/-- `u^j` is the generating function of ordered `j`-tuples of plane `S`-trees: the coefficient of
`t^(e 0) x^(e 1)` in `u^j` counts the forests in `forestSet S j e`. -/
theorem coeff_treeBivariateGF_pow_eq (R : Type*) [CommRing R] (S : Set ℕ) (j : ℕ)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (treeBivariateGF R S ^ j) = ((forestSet S j e).ncard : R) := by
  induction j generalizing e with
  | zero =>
    classical
    rw [pow_zero, MvPowerSeries.coeff_one, forestSet_zero]
    split_ifs <;> simp
  | succ j ih =>
    classical
    rw [pow_succ', MvPowerSeries.coeff_mul, ncard_forestSet_succ]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_treeBivariateGF, ih]

/-- The root decomposition (proof of Proposition 6.2.4, p. 174): for `S ⊆ ℙ`, taking
`τ₁, …, τ_j` as the subtrees of a root is a bijection from the forests of `j ∈ S` plane `S`-trees
with `n` vertices and `m` endpoints onto the plane `S`-trees with `n + 1` vertices, `m` endpoints
and more than one vertex. -/
@[enumerative_combinatorics "lem_6_2_p174_root_decomposition"]
theorem PlaneTree.bijOn_node_sTrees {S : Set ℕ} (hS : 0 ∉ S) (n m : ℕ) :
    Set.BijOn PlaneTree.node
      {σ : PlaneForest | σ.length ∈ S ∧ (∀ τ ∈ σ, IsSTree S τ) ∧
        PlaneTree.forestNumVertices σ = n ∧ PlaneTree.forestTypeCount 0 σ = m}
      (sTrees S (n + 1) m \ {PlaneTree.node []}) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro σ ⟨hl, hT, hn, hm⟩
    have hl0 : σ.length ≠ 0 := fun h => hS (h ▸ hl)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi hiS
      have hne : σ.length ≠ i := fun h => hiS (h ▸ hl)
      simp only [EnumerativeCombinatorics.PlaneTree.typeCount, hne, if_false, zero_add]
      exact (forestTypeCount_eq_zero_iff i σ).mpr fun τ hτ => hT τ hτ i hi hiS
    · simp only [EnumerativeCombinatorics.PlaneTree.numVertices, hn]
      omega
    · simp [EnumerativeCombinatorics.PlaneTree.typeCount, hl0, hm]
    · simp only [Set.mem_singleton_iff, EnumerativeCombinatorics.PlaneTree.node.injEq]
      rintro rfl
      exact hl0 rfl
  · exact fun _ _ _ _ h => EnumerativeCombinatorics.PlaneTree.node.inj h
  · rintro ⟨σ⟩ ⟨⟨hT, hn, hm⟩, hne⟩
    simp only [Set.mem_singleton_iff, EnumerativeCombinatorics.PlaneTree.node.injEq] at hne
    have hl0 : σ.length ≠ 0 := fun h => hne (List.length_eq_zero_iff.mp h)
    refine ⟨σ, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · by_contra hlS
      have := hT σ.length (Nat.one_le_iff_ne_zero.mpr hl0) hlS
      simp [EnumerativeCombinatorics.PlaneTree.typeCount] at this
    · intro τ hτ i hi hiS
      have := hT i hi hiS
      simp only [EnumerativeCombinatorics.PlaneTree.typeCount, Nat.add_eq_zero_iff] at this
      exact (forestTypeCount_eq_zero_iff i σ).mp this.2 τ hτ
    · simp only [EnumerativeCombinatorics.PlaneTree.numVertices] at hn
      omega
    · simpa [EnumerativeCombinatorics.PlaneTree.typeCount, hl0] using hm

open scoped Classical in
/-- Sorting the forests of `j ∈ S` trees by their number of components. -/
theorem ncard_forests_mem_eq_sum (S : Set ℕ) (e : Fin 2 →₀ ℕ) :
    {σ : PlaneForest | σ.length ∈ S ∧ (∀ τ ∈ σ, IsSTree S τ) ∧
        PlaneTree.forestNumVertices σ = e 1 ∧ PlaneTree.forestTypeCount 0 σ = e 0}.ncard =
      ∑ d ∈ (range (e 1 + 1)).filter (· ∈ S), (forestSet S d e).ncard := by
  set A := {σ : PlaneForest | σ.length ∈ S ∧ (∀ τ ∈ σ, IsSTree S τ) ∧
        PlaneTree.forestNumVertices σ = e 1 ∧ PlaneTree.forestTypeCount 0 σ = e 0} with hA
  have hfin : A.Finite :=
    (finite_setOf_forestNumVertices_le (e 1)).subset fun _ h => h.2.2.1.le
  rw [Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_fiberwise (f := List.length) (t := (range (e 1 + 1)).filter (· ∈ S))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_filter] at hd
    rw [← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hA, forestSet]
    constructor
    · rintro ⟨⟨-, hT, hn, hm⟩, rfl⟩
      exact ⟨rfl, hT, hn, hm⟩
    · rintro ⟨rfl, hT, hn, hm⟩
      exact ⟨⟨hd.2, hT, hn, hm⟩, rfl⟩
  · intro σ hσ
    simp only [Set.Finite.coe_toFinset, hA, Set.mem_ofPred_eq] at hσ
    have := length_le_forestNumVertices σ
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, hσ.1⟩

/-- There is no forest of `j` trees with fewer than `j` vertices. -/
theorem forestSet_eq_empty {S : Set ℕ} {j : ℕ} {e : Fin 2 →₀ ℕ} (h : e 1 < j) :
    forestSet S j e = ∅ := by
  ext σ
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨rfl, -, hn, -⟩
  have := length_le_forestNumVertices σ
  omega

/-- There are finitely many plane `S`-trees with `n` vertices and `m` endpoints. -/
theorem finite_sTrees (S : Set ℕ) (n m : ℕ) : (sTrees S n m).Finite := by
  refine ((finite_setOf_forestNumVertices_le n).image PlaneTree.node).subset ?_
  rintro ⟨σ⟩ ⟨-, hn, -⟩
  refine ⟨σ, ?_, rfl⟩
  simp only [EnumerativeCombinatorics.PlaneTree.numVertices] at hn
  simp only [Set.mem_ofPred_eq]
  omega

/-- An exponent `e : Fin 2 →₀ ℕ` equals `Finsupp.single 0 1` iff `e 1 = 0` and `e 0 = 1`. -/
theorem eq_single_zero_one_iff (e : Fin 2 →₀ ℕ) :
    e = Finsupp.single 0 1 ↔ e 1 = 0 ∧ e 0 = 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h1, h0⟩
    ext i
    fin_cases i <;> simp [h0, h1]

open scoped Classical in
/-- Counting plane `S`-trees with `n + 1` vertices by the root decomposition. -/
theorem ncard_sTrees_succ {S : Set ℕ} (hS : 0 ∉ S) (e : Fin 2 →₀ ℕ) :
    (sTrees S (e 1 + 1) (e 0)).ncard = (if e = Finsupp.single 0 1 then 1 else 0) +
      ∑ d ∈ (range (e 1 + 1)).filter (· ∈ S), (forestSet S d e).ncard := by
  have hbij := PlaneTree.bijOn_node_sTrees hS (e 1) (e 0)
  have h1 : (sTrees S (e 1 + 1) (e 0) \ {PlaneTree.node []}).ncard =
      ∑ d ∈ (range (e 1 + 1)).filter (· ∈ S), (forestSet S d e).ncard := by
    rw [← hbij.image_eq, hbij.injOn.ncard_image, ncard_forests_mem_eq_sum]
  have hmem : PlaneTree.node [] ∈ sTrees S (e 1 + 1) (e 0) ↔ e = Finsupp.single 0 1 := by
    rw [eq_single_zero_one_iff]
    simp only [sTrees, IsSTree, Set.mem_ofPred_eq, EnumerativeCombinatorics.PlaneTree.typeCount,
      EnumerativeCombinatorics.PlaneTree.numVertices, PlaneTree.forestTypeCount,
      PlaneTree.forestNumVertices, List.length_nil]
    constructor
    · rintro ⟨-, hn, hm⟩
      simp at hm
      omega
    · rintro ⟨hn, hm⟩
      refine ⟨fun i hi _ => ?_, by omega, by simp [hm]⟩
      simp [show (0 : ℕ) ≠ i by omega]
  by_cases h : e = Finsupp.single 0 1
  · rw [if_pos h, ← Set.ncard_sdiff_singleton_add_one (hmem.mpr h) (finite_sTrees S _ _), h1]
    omega
  · rw [if_neg h, ← h1, Set.sdiff_singleton_eq_self (fun hh => h (hmem.mp hh))]
    omega

/-- The series `u` has no constant term, so it can be substituted into a power series. -/
theorem hasSubst_treeBivariateGF (R : Type*) [CommRing R] (S : Set ℕ) :
    PowerSeries.HasSubst (treeBivariateGF R S) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_treeBivariateGF,
    forestSet_eq_empty (by simp)]
  simp

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- `u^j` is the generating function of ordered `j`-tuples of plane `S`-trees (proof of
Proposition 6.2.4, p. 173): the coefficient of `t^m x^n` in `u^j` is the number of plane forests
with `j` components, all plane `S`-trees, with `n` vertices and `m` endpoints. -/
@[enumerative_combinatorics "lem_6_2_p173_pow_coeff"]
theorem coeff_treeBivariateGF_pow (R : Type*) [CommRing R] (S : Set ℕ) (j : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (treeBivariateGF R S ^ j) =
      ({σ : PlaneForest | σ.length = j ∧ (∀ τ ∈ σ, IsSTree S τ) ∧
        PlaneTree.forestNumVertices σ = e 1 ∧ PlaneTree.forestTypeCount 0 σ = e 0}.ncard : R) :=
  coeff_treeBivariateGF_pow_eq R S j e

open Finset in
/-- Proposition 6.2.4, (6.15): for `S ⊆ ℙ`, `u = tx + x ∑_{j ∈ S} u^j`. -/
@[enumerative_combinatorics "prop_6_2_4"]
theorem treeBivariateGF_eq (R : Type*) [CommRing R] {S : Set ℕ} (hS : 0 ∉ S) :
    treeBivariateGF R S = MvPowerSeries.X 0 * MvPowerSeries.X 1 +
      MvPowerSeries.X 1 * (charSeries R S).subst (treeBivariateGF R S) := by
  classical
  ext e
  rw [show MvPowerSeries.X 0 * MvPowerSeries.X 1 +
      MvPowerSeries.X 1 * (charSeries R S).subst (treeBivariateGF R S) =
      MvPowerSeries.X 1 * (MvPowerSeries.X 0 + (charSeries R S).subst (treeBivariateGF R S))
      by ring, MvPowerSeries.X_def 1, MvPowerSeries.coeff_monomial_mul, coeff_treeBivariateGF]
  split_ifs with h
  · obtain ⟨e', rfl⟩ := exists_add_of_le h
    rw [add_tsub_cancel_left, one_mul, map_add,
      PowerSeries.coeff_subst (hasSubst_treeBivariateGF R S), MvPowerSeries.coeff_X,
      ← ncard_sTrees_eq]
    have hfs : ∑ᶠ d, PowerSeries.coeff d (charSeries R S) •
        MvPowerSeries.coeff e' (treeBivariateGF R S ^ d) =
        ∑ d ∈ (range (e' 1 + 1)).filter (· ∈ S), ((forestSet S d e').ncard : R) := by
      rw [finsum_eq_sum_of_support_subset _ (s := range (e' 1 + 1)), Finset.sum_filter]
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [coeff_treeBivariateGF_pow_eq, charSeries, PowerSeries.coeff_mk]
        split_ifs <;> simp
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hlt
        apply hd
        rw [coeff_treeBivariateGF_pow_eq, forestSet_eq_empty (by omega)]
        simp
    have he1 : (Finsupp.single (1 : Fin 2) 1 + e' : Fin 2 →₀ ℕ) 1 = e' 1 + 1 := by
      simp [add_comm]
    have he0 : (Finsupp.single (1 : Fin 2) 1 + e' : Fin 2 →₀ ℕ) 0 = e' 0 := by simp
    rw [hfs, he1, he0, ncard_sTrees_succ hS e']
    push_cast
    rfl
  · rw [Finsupp.single_le_iff, not_le, Nat.lt_one_iff] at h
    rw [forestSet_eq_empty (by omega)]
    simp

end EnumerativeCombinatorics
