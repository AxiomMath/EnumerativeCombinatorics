/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PlanePartition.ReverseTableauPair
public import EnumerativeCombinatorics.YoungTableau.RSK

/-!
# Lemmas for Theorem 7.20.1: plane partitions with at most `r` rows and `c` columns

Section 7.20 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 366:
`∑_{π ∈ 𝒫(r, c)} q^{tr(π)} x^{|π|} = ∏_{i ≤ r, j ≤ c} (1 - q x^{i+j-1})⁻¹`, proved in
`EnumerativeCombinatorics.PlanePartition.GeneratingFunction` from the lemmas here.

The proof (pp. 367-368) composes three bijections:

* an `ℕ`-matrix `A` supported in `[0, r) × [0, c)` goes under RSK to a pair `(P₀, Q₀)` of SSYT of
  the same shape with entries of `P₀` below `c` and of `Q₀` below `r` (Theorem 7.11.5);
* replacing every entry `e` of `P₀` by `c - 1 - e` and of `Q₀` by `r - 1 - e` gives a pair of
  reverse SSYT `(P, Q)` (this is `RSK′` of the book, up to the reflection `(i, j) ↦
  (r - 1 - i, c - 1 - j)` of the matrix);
* `(P, Q) ↦ π′(P, Q)` is a bijection onto the plane partitions, with the statistics (7.98).

Under the composite, `tr(π) = ∑ a_{ij}` and `|π| = ∑ a_{ij} (r + c - 1 - i - j)`, and the
generating function of the matrices is a product of geometric series, one for each cell.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset MvPowerSeries MvPowerSeries.WithPiTopology

noncomputable section

/-! ### The matrix side: a product of geometric series -/

/-- A family in `ℚ⟦q, x⟧` is summable if its `i`-th term is divisible by `q ^ v i` and only
finitely many `i` have `v i ≤ N`, for every `N`. -/
theorem summable_of_X_zero_pow_dvd {ι : Type*} (F : ι → MvPowerSeries (Fin 2) ℚ)
    (v : ι → ℕ) (hv : ∀ N, {i | v i ≤ N}.Finite) (hF : ∀ i, X 0 ^ v i ∣ F i) : Summable F := by
  rw [summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  refine (hv (d 0)).subset fun i hi => ?_
  by_contra h
  exact hi (MvPowerSeries.X_pow_dvd_iff.mp (hF i) d (by simpa using h))

/-- The matrices supported in a finite set `s` with entry sum at most `N` are finitely many. -/
theorem finite_setOf_sum_le_of_support_subset (s : Finset (ℕ × ℕ)) (N : ℕ) :
    {A : {A : ℕ × ℕ →₀ ℕ // A.support ⊆ s} | ∑ p ∈ s, A.1 p ≤ N}.Finite := by
  refine ((Set.finite_iUnion fun n : Fin (N + 1) =>
    (finsuppAntidiag s (n : ℕ)).finite_toSet).preimage Subtype.val_injective.injOn).subset ?_
  intro A hA
  simp only [Set.mem_ofPred_eq] at hA
  simp only [Set.mem_preimage, Set.mem_iUnion, mem_coe, mem_finsuppAntidiag]
  exact ⟨⟨_, Nat.lt_succ_of_le hA⟩, rfl, A.2⟩

/-- Adding a cell `a ∉ s` to the support: a matrix supported in `insert a s` is a matrix
supported in `s` together with its entry at `a`. -/
def supportSubsetInsertEquiv {s : Finset (ℕ × ℕ)} {a : ℕ × ℕ} (ha : a ∉ s) :
    {A : ℕ × ℕ →₀ ℕ // A.support ⊆ s} × ℕ ≃ {A : ℕ × ℕ →₀ ℕ // A.support ⊆ insert a s} where
  toFun B := ⟨B.1.1 + Finsupp.single a B.2, fun p hp => by
    rcases Finset.mem_union.1 (Finsupp.support_add hp) with h | h
    · exact mem_insert_of_mem (B.1.2 h)
    · rw [Finsupp.support_single_subset h |> Finset.mem_singleton.1]
      exact mem_insert_self a s⟩
  invFun A := (⟨A.1.erase a, fun p hp => by
    rw [Finsupp.support_erase, mem_erase] at hp
    exact (mem_insert.1 (A.2 hp.2)).resolve_left hp.1⟩, A.1 a)
  left_inv B := by
    have hBa : B.1.1 a = 0 := Finsupp.notMem_support_iff.1 fun h => ha (B.1.2 h)
    ext p
    · by_cases hp : p = a
      · subst hp
        simp [hBa]
      · simp [Finsupp.erase_ne hp]
    · simp [hBa]
  right_inv A := Subtype.ext (Finsupp.erase_add_single a A.1)

/-- The generating function of the `ℕ`-matrices supported in a finite set `s` of cells, a cell
`p` with entry `n` weighted by `(q x ^ (e p + 1)) ^ n`, is `∏_{p ∈ s} (1 - q x ^ (e p + 1))⁻¹`. -/
theorem hasSum_prod_pow_of_support_subset (s : Finset (ℕ × ℕ)) (e : ℕ × ℕ → ℕ) :
    HasSum (fun A : {A : ℕ × ℕ →₀ ℕ // A.support ⊆ s} =>
        ∏ p ∈ s, (X 0 * X 1 ^ (e p + 1) : MvPowerSeries (Fin 2) ℚ) ^ A.1 p)
      (∏ p ∈ s, (1 - X 0 * X 1 ^ (e p + 1))⁻¹) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ A : {A : ℕ × ℕ →₀ ℕ // A.support ⊆ ∅}, A = ⟨0, by simp⟩ := fun A =>
      Subtype.ext (Finsupp.support_eq_empty.1 (Finset.subset_empty.1 A.2))
    simp only [prod_empty]
    exact hasSum_single ⟨0, by simp⟩ fun b hb => absurd (h0 b) hb
  | insert a s ha ih =>
    have hprod := ih.mul (hasSum_pow_mul_X_pow (X 0) (e a)) (by
      refine summable_of_X_zero_pow_dvd _ (fun B => ∑ p ∈ s, B.1.1 p + B.2)
        (fun N => ?_) fun B => ⟨(∏ p ∈ s, (X 1 ^ (e p + 1)) ^ B.1.1 p) * (X 1 ^ (e a + 1)) ^ B.2,
          by simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]; ring⟩
      refine ((finite_setOf_sum_le_of_support_subset s N).prod (Set.finite_Iic N)).subset ?_
      rintro ⟨B, k⟩ h
      simp only [Set.mem_ofPred_eq] at h
      simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Iic]
      omega)
    rw [← (supportSubsetInsertEquiv ha).hasSum_iff, prod_insert ha, mul_comm]
    refine hprod.congr_fun fun B => ?_
    have hBa : B.1.1 a = 0 := Finsupp.notMem_support_iff.1 fun h => ha (B.1.2 h)
    simp only [Function.comp_apply, supportSubsetInsertEquiv, Equiv.coe_fn_mk, prod_insert ha,
      Finsupp.add_apply, hBa, Finsupp.single_eq_same, zero_add]
    rw [mul_comm]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [Finsupp.single_apply, if_neg (by rintro rfl; exact ha hp), add_zero]

/-- The product of Theorem 7.20.1 with its two indices reflected: the cell `(i, j)` of
`[0, r) × [0, c)` carries the factor `(1 - q x ^ (r + c - 1 - i - j))⁻¹`. -/
theorem prod_range_inv_one_sub_X_mul_X_pow_reflect (r c : ℕ) :
    ∏ p ∈ range r ×ˢ range c,
        (1 - X 0 * X 1 ^ ((r + c - 2 - p.1 - p.2) + 1) : MvPowerSeries (Fin 2) ℚ)⁻¹ =
      ∏ i ∈ range r, ∏ j ∈ range c, (1 - X 0 * X 1 ^ (i + j + 1))⁻¹ := by
  rw [prod_product]
  conv_rhs => rw [← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  conv_rhs => rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  dsimp only
  rw [show r + c - 2 - i - j = r - 1 - i + (c - 1 - j) by omega]

/-! ### Row and column sums against the type of a tableau -/

/-- The entries of `A.mapDomain f`, for `A` supported in `s`, as sums over `s`. -/
theorem mapDomain_apply_eq_sum_ite_of_support_subset (A : ℕ × ℕ →₀ ℕ) (f : ℕ × ℕ → ℕ)
    {s : Finset (ℕ × ℕ)} (hs : A.support ⊆ s) (k : ℕ) :
    A.mapDomain f k = ∑ p ∈ s, if f p = k then A p else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_of_support_subset A hs _ (by simp)]
  exact sum_congr rfl fun p _ => Finsupp.single_apply

/-- If the type of an SSYT `T` is `A.mapDomain f` (as for the RSK pair of `A`, with `f` the
column or the row index), then summing `g` over the entries of `T` is summing `A p * g (f p)`
over the cells `p` of `A`. -/
theorem sum_cells_entry_eq_sum_mul_of_tabContent_eq {μ : YoungDiagram}
    (T : SemistandardYoungTableau μ) (A : ℕ × ℕ →₀ ℕ) (f : ℕ × ℕ → ℕ) {s : Finset (ℕ × ℕ)}
    (hs : A.support ⊆ s) {n : ℕ}
    (hT : ∀ u ∈ μ.cells, T u.1 u.2 < n) (hf : ∀ p ∈ s, f p < n)
    (hc : ∀ k, tabContent T k = A.mapDomain f k) (g : ℕ → ℕ) :
    ∑ u ∈ μ.cells, g (T u.1 u.2) = ∑ p ∈ s, A p * g (f p) := by
  rw [← sum_fiberwise_of_maps_to (t := range n) (g := fun u => T u.1 u.2)
    fun u hu => mem_range.2 (hT u hu)]
  have key : ∀ k ∈ range n, ∑ u ∈ μ.cells with T u.1 u.2 = k, g (T u.1 u.2) =
      ∑ p ∈ s, if f p = k then A p * g k else 0 := by
    intro k _
    have hcard : (μ.cells.filter fun u => T u.1 u.2 = k).card = tabContent T k := rfl
    rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, smul_eq_mul, hcard,
      hc, mapDomain_apply_eq_sum_ite_of_support_subset A f hs, sum_mul]
    exact sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [sum_congr rfl key, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_ite_eq, if_pos (mem_range.2 (hf p hp))]

/-- An entry `k` of an SSYT whose type is `A.mapDomain f` is a value `f p` at a cell `p` of
`A`. -/
theorem exists_mem_support_eq_entry_of_tabContent_eq {μ : YoungDiagram}
    (T : SemistandardYoungTableau μ) (A : ℕ × ℕ →₀ ℕ) (f : ℕ × ℕ → ℕ)
    (hc : ∀ k, tabContent T k = A.mapDomain f k) {i j : ℕ}
    (hij : (i, j) ∈ μ) : ∃ p ∈ A.support, f p = T i j := by
  have hpos : 0 < tabContent T (T i j) :=
    card_pos.2 ⟨(i, j), mem_filter.2 ⟨(YoungDiagram.mem_cells (i, j)).2 hij, rfl⟩⟩
  rw [hc, mapDomain_apply_eq_sum_ite_of_support_subset A f subset_rfl] at hpos
  obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact ⟨p, hp, by_contra fun h => hne (if_neg h)⟩

/-- A cell `p` of `A` has `f p` an entry of an SSYT whose type is `A.mapDomain f`. -/
theorem exists_entry_eq_of_mem_support_of_tabContent_eq {μ : YoungDiagram}
    (T : SemistandardYoungTableau μ) (A : ℕ × ℕ →₀ ℕ) (f : ℕ × ℕ → ℕ)
    (hc : ∀ k, tabContent T k = A.mapDomain f k)
    {p : ℕ × ℕ} (hp : p ∈ A.support) : ∃ u ∈ μ.cells, T u.1 u.2 = f p := by
  have hpos : 0 < tabContent T (f p) := by
    rw [hc, mapDomain_apply_eq_sum_ite_of_support_subset A f subset_rfl]
    have hle := single_le_sum (f := fun q => if f q = f p then A q else 0)
      (fun _ _ => Nat.zero_le _) hp
    simp only at hle
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp)) hle
  obtain ⟨u, hu⟩ := card_pos.1 hpos
  exact ⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩

/-! ### Complementing the entries of a tableau -/

/-- The reverse SSYT obtained from an SSYT with entries below `n` by replacing every entry `e`
by `n - 1 - e`. -/
def reverseComplOfSsyt {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (n : ℕ)
    (hT : ∀ i j, (i, j) ∈ μ → T i j < n) : SkewReverseTableau μ ⊥ where
  inner_le := bot_le
  entry i j := if (i, j) ∈ μ then n - 1 - T i j else 0
  row_weak' := by
    intro i j₁ j₂ hj h₂ _
    have h₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le h₂
    have := T.row_weak hj h₂
    simp only [if_pos h₁, if_pos h₂]
    omega
  col_strict' := by
    intro i₁ i₂ j hi h₂ _
    have h₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl h₂
    have := T.col_strict hi h₂
    have := hT i₂ j h₂
    simp only [if_pos h₁, if_pos h₂]
    omega
  zeros' := by
    rintro i j (h | h)
    · simp [h]
    · simp at h

/-- The SSYT obtained from a reverse SSYT with entries below `n` by replacing every entry `e`
by `n - 1 - e`. -/
def ssytComplOfReverse {μ : YoungDiagram} (T : SkewReverseTableau μ ⊥) (n : ℕ)
    (hT : ∀ i j, (i, j) ∈ μ → T.entry i j < n) : SemistandardYoungTableau μ where
  entry i j := if (i, j) ∈ μ then n - 1 - T.entry i j else 0
  row_weak' := by
    intro i j₁ j₂ hj h₂
    have h₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le h₂
    have := T.row_weak' hj h₂ (by simp)
    simp only [if_pos h₁, if_pos h₂]
    omega
  col_strict' := by
    intro i₁ i₂ j hi h₂
    have h₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl h₂
    have := T.col_strict' hi h₂ (by simp)
    have := hT i₁ j h₁
    simp only [if_pos h₁, if_pos h₂]
    omega
  zeros' := by
    intro i j h
    simp [h]

/-- The entries of `reverseComplOfSsyt T n hT`: `n - 1 - T i j` inside `μ`, and `0` outside. -/
theorem reverseComplOfSsyt_entry {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (n : ℕ)
    (hT : ∀ i j, (i, j) ∈ μ → T i j < n) (i j : ℕ) :
    (reverseComplOfSsyt T n hT).entry i j = if (i, j) ∈ μ then n - 1 - T i j else 0 :=
  rfl

/-- The entries of `ssytComplOfReverse T n hT`: `n - 1 - T.entry i j` inside `μ`, and `0`
outside. -/
theorem ssytComplOfReverse_apply {μ : YoungDiagram} (T : SkewReverseTableau μ ⊥) (n : ℕ)
    (hT : ∀ i j, (i, j) ∈ μ → T.entry i j < n) (i j : ℕ) :
    ssytComplOfReverse T n hT i j = if (i, j) ∈ μ then n - 1 - T.entry i j else 0 :=
  rfl

/-- A reverse SSYT is determined by its entries. -/
theorem SkewReverseTableau.ext_of_forall_entry_eq {lam μ : YoungDiagram}
    {T T' : SkewReverseTableau lam μ}
    (h : ∀ i j, T.entry i j = T'.entry i j) : T = T' := by
  obtain ⟨_, e, _⟩ := T
  obtain ⟨_, e', _⟩ := T'
  simp only [SkewReverseTableau.mk.injEq]
  funext i j
  exact h i j

/-- `reverseComplOfSsyt` with bound `n` undoes `ssytComplOfReverse` with the same bound. -/
theorem reverseComplOfSsyt_ssytComplOfReverse {μ : YoungDiagram} (T : SkewReverseTableau μ ⊥)
    (n : ℕ)
    (hT : ∀ i j, (i, j) ∈ μ → T.entry i j < n)
    (hT' : ∀ i j, (i, j) ∈ μ → ssytComplOfReverse T n hT i j < n) :
    reverseComplOfSsyt (ssytComplOfReverse T n hT) n hT' = T := by
  refine SkewReverseTableau.ext_of_forall_entry_eq fun i j => ?_
  rw [reverseComplOfSsyt_entry, ssytComplOfReverse_apply]
  by_cases h : (i, j) ∈ μ
  · have := hT i j h
    rw [if_pos h, if_pos h]
    omega
  · rw [if_neg h, T.zeros' (Or.inl h)]

/-- `reverseComplOfSsyt` is injective on SSYT of shape `μ` with entries below `n`. -/
theorem eq_of_reverseComplOfSsyt_eq {μ : YoungDiagram} {T T' : SemistandardYoungTableau μ} {n : ℕ}
    (hT : ∀ i j, (i, j) ∈ μ → T i j < n) (hT' : ∀ i j, (i, j) ∈ μ → T' i j < n)
    (h : reverseComplOfSsyt T n hT = reverseComplOfSsyt T' n hT') : T = T' := by
  refine SemistandardYoungTableau.ext fun i j => ?_
  by_cases hij : (i, j) ∈ μ
  · have he := congrFun (congrFun (congrArg SkewReverseTableau.entry h) i) j
    simp only [reverseComplOfSsyt, if_pos hij] at he
    have := hT i j hij
    have := hT' i j hij
    omega
  · rw [T.zeros hij, T'.zeros hij]

/-- The largest entry of a reverse SSYT is in the corner `(0, 0)`. -/
theorem SkewReverseTableau.entry_le_entry_zero_zero {μ : YoungDiagram} (T : SkewReverseTableau μ ⊥)
    {i j : ℕ}
    (hij : (i, j) ∈ μ) : T.entry i j ≤ T.entry 0 0 := by
  have hi0 : (i, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le j) hij
  have h₁ : T.entry i j ≤ T.entry i 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact le_rfl
    · exact T.row_weak' hj hij (by simp)
  have h₂ : T.entry i 0 ≤ T.entry 0 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact le_rfl
    · exact (T.col_strict' hi hi0 (by simp)).le
  exact h₁.trans h₂

/-! ### The bijection of the proof (pp. 367-368) -/

/-- `A` and `π` correspond under the bijection of the proof of Theorem 7.20.1: `A →RSK (P, Q)`
with the entries of `P` below `c` and of `Q` below `r`, and `π = π′(P', Q')`, where `P'`, `Q'`
are obtained from `P`, `Q` by `e ↦ c - 1 - e` and `e ↦ r - 1 - e`. -/
def RSKPiPrimeCorr (r c : ℕ) (A : ℕ × ℕ →₀ ℕ) (π : PlanePartition) : Prop :=
  ∃ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ)
    (hP : ∀ i j, (i, j) ∈ μ → P i j < c) (hQ : ∀ i j, (i, j) ∈ μ → Q i j < r),
    rsk A = (ssytRows P, ssytRows Q) ∧
      ⇑π.toFinsupp = piPrime (reverseComplOfSsyt P c hP) (reverseComplOfSsyt Q r hQ)

/-- Every matrix supported in `[0, r) × [0, c)` corresponds to a plane partition: by
Theorem 7.11.5 the entries of its RSK tableaux are column, respectively row, indices of `A`. -/
theorem exists_rskPiPrimeCorr {r c : ℕ} {A : ℕ × ℕ →₀ ℕ} (hA : A.support ⊆ range r ×ˢ range c) :
    ∃ π, RSKPiPrimeCorr r c A π := by
  obtain ⟨μ, P, Q, h⟩ := rsk_bijective.1 A
  obtain ⟨hcP, hcQ⟩ := tabContent_of_rsk_eq A P Q h
  have hP : ∀ i j, (i, j) ∈ μ → P i j < c := fun i j hij => by
    obtain ⟨p, hp, hpe⟩ := exists_mem_support_eq_entry_of_tabContent_eq P A Prod.snd hcP hij
    exact hpe ▸ mem_range.1 (mem_product.1 (hA hp)).2
  have hQ : ∀ i j, (i, j) ∈ μ → Q i j < r := fun i j hij => by
    obtain ⟨p, hp, hpe⟩ := exists_mem_support_eq_entry_of_tabContent_eq Q A Prod.fst hcQ hij
    exact hpe ▸ mem_range.1 (mem_product.1 (hA hp)).1
  obtain ⟨π, hπ⟩ :=
    exists_planePartition_eq_piPrime (reverseComplOfSsyt P c hP) (reverseComplOfSsyt Q r hQ)
  exact ⟨π, μ, P, Q, hP, hQ, h, hπ⟩

/-- The statistics (7.98) along the correspondence: `π ∈ 𝒫(r, c)`, `tr(π) = ∑ a_{ij}` and
`|π| = ∑ a_{ij} (r + c - 1 - i - j)`. -/
theorem RSKPiPrimeCorr.mem_and_trace_and_size {r c : ℕ} {A : ℕ × ℕ →₀ ℕ}
    (hA : A.support ⊆ range r ×ˢ range c)
    {π : PlanePartition} (h : RSKPiPrimeCorr r c A π) :
    π ∈ planePartitionsRC r c ∧ π.trace = ∑ p ∈ range r ×ˢ range c, A p ∧
      π.size = ∑ p ∈ range r ×ˢ range c, A p * ((r + c - 2 - p.1 - p.2) + 1) := by
  obtain ⟨μ, P, Q, hP, hQ, hrsk, hπ⟩ := h
  obtain ⟨hcP, hcQ⟩ := tabContent_of_rsk_eq A P Q hrsk
  have hP' : ∀ u ∈ μ.cells, P u.1 u.2 < c := fun u hu => hP u.1 u.2 hu
  have hQ' : ∀ u ∈ μ.cells, Q u.1 u.2 < r := fun u hu => hQ u.1 u.2 hu
  have hsP : ∀ p ∈ range r ×ˢ range c, p.2 < c := fun p hp => mem_range.1 (mem_product.1 hp).2
  have hsQ : ∀ p ∈ range r ×ˢ range c, p.1 < r := fun p hp => mem_range.1 (mem_product.1 hp).1
  have hcard : μ.cells.card = ∑ p ∈ range r ×ˢ range c, A p := by
    simpa using sum_cells_entry_eq_sum_mul_of_tabContent_eq P A Prod.snd hA hP' hsP hcP fun _ => 1
  have hsumP : ∑ u ∈ μ.cells, ((reverseComplOfSsyt P c hP).entry u.1 u.2 + 1) =
      ∑ p ∈ range r ×ˢ range c, A p * (c - p.2) := by
    rw [← sum_cells_entry_eq_sum_mul_of_tabContent_eq P A Prod.snd hA hP' hsP hcP fun e => c - e]
    refine sum_congr rfl fun u hu => ?_
    rw [reverseComplOfSsyt_entry, if_pos (show (u.1, u.2) ∈ μ from hu)]
    have := hP' u hu
    omega
  have hsumQ : ∑ u ∈ μ.cells, ((reverseComplOfSsyt Q r hQ).entry u.1 u.2 + 1) =
      ∑ p ∈ range r ×ˢ range c, A p * (r - p.1) := by
    rw [← sum_cells_entry_eq_sum_mul_of_tabContent_eq Q A Prod.fst hA hQ' hsQ hcQ fun e => r - e]
    refine sum_congr rfl fun u hu => ?_
    rw [reverseComplOfSsyt_entry, if_pos (show (u.1, u.2) ∈ μ from hu)]
    have := hQ' u hu
    omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [numRows_eq_of_toFinsupp_eq_piPrime _ _ π hπ]
    unfold SkewReverseTableau.bookEntry
    split_ifs with h0
    · have := hQ 0 0 h0
      rw [reverseComplOfSsyt_entry, if_pos h0]
      omega
    · exact Nat.zero_le _
  · rw [numCols_eq_of_toFinsupp_eq_piPrime _ _ π hπ]
    unfold SkewReverseTableau.bookEntry
    split_ifs with h0
    · have := hP 0 0 h0
      rw [reverseComplOfSsyt_entry, if_pos h0]
      omega
    · exact Nat.zero_le _
  · rw [trace_eq_of_toFinsupp_eq_piPrime _ _ π hπ, hcard]
  · have hadd : ∑ p ∈ range r ×ˢ range c, A p * (c - p.2) +
        ∑ p ∈ range r ×ˢ range c, A p * (r - p.1) =
        ∑ p ∈ range r ×ˢ range c, A p * ((r + c - 2 - p.1 - p.2) + 1) +
          ∑ p ∈ range r ×ˢ range c, A p := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      have := hsP p hp
      have := hsQ p hp
      rw [← mul_add, ← mul_add_one]
      congr 1
      omega
    rw [size_eq_of_toFinsupp_eq_piPrime _ _ π hπ, hsumP, hsumQ, hcard]
    omega

/-- A matrix corresponds to at most one plane partition. -/
theorem RSKPiPrimeCorr.right_unique {r c : ℕ} {A : ℕ × ℕ →₀ ℕ} {π π' : PlanePartition}
    (h : RSKPiPrimeCorr r c A π) (h' : RSKPiPrimeCorr r c A π') : π = π' := by
  obtain ⟨μ, P, Q, hP, hQ, hrsk, hπ⟩ := h
  obtain ⟨μ', P', Q', hP', hQ', hrsk', hπ'⟩ := h'
  rw [hrsk] at hrsk'
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hrsk'
  obtain ⟨rfl, hPP⟩ := Sigma.mk.inj (ssytRows_injective P P' h₁)
  obtain ⟨-, hQQ⟩ := Sigma.mk.inj (ssytRows_injective Q Q' h₂)
  obtain rfl := eq_of_heq hPP
  obtain rfl := eq_of_heq hQQ
  exact PlanePartition.ext_of_coe_eq (hπ.trans hπ'.symm)

/-- A plane partition corresponds to at most one matrix: `π′` is injective (p. 368) and so is
RSK (Theorem 7.11.5). -/
theorem RSKPiPrimeCorr.left_unique {r c : ℕ} {A A' : ℕ × ℕ →₀ ℕ} {π : PlanePartition}
    (h : RSKPiPrimeCorr r c A π) (h' : RSKPiPrimeCorr r c A' π) : A = A' := by
  obtain ⟨μ, P, Q, hP, hQ, hrsk, hπ⟩ := h
  obtain ⟨μ', P', Q', hP', hQ', hrsk', hπ'⟩ := h'
  have hx : (⟨μ, reverseComplOfSsyt P c hP, reverseComplOfSsyt Q r hQ⟩ :
      Σ lam : YoungDiagram, SkewReverseTableau lam ⊥ × SkewReverseTableau lam ⊥) =
      ⟨μ', reverseComplOfSsyt P' c hP', reverseComplOfSsyt Q' r hQ'⟩ :=
    piPrime_bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) (hπ.symm.trans hπ')
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx
  obtain ⟨hx₁, hx₂⟩ := Prod.mk.inj (eq_of_heq hx)
  obtain rfl := eq_of_reverseComplOfSsyt_eq hP hP' hx₁
  obtain rfl := eq_of_reverseComplOfSsyt_eq hQ hQ' hx₂
  exact (rsk_bijective.2 μ P Q).unique hrsk hrsk'

/-- Every plane partition in `𝒫(r, c)` corresponds to a matrix supported in `[0, r) × [0, c)`:
it is `π′(P', Q')` (p. 368) with `max(P') ≤ c` and `max(Q') ≤ r` by (7.98), and the
complemented tableaux are the RSK pair of a matrix (Theorem 7.11.5). -/
theorem exists_rskPiPrimeCorr_of_mem_planePartitionsRC {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c)
    {π : PlanePartition}
    (hπ : π ∈ planePartitionsRC r c) :
    ∃ A : ℕ × ℕ →₀ ℕ, A.support ⊆ range r ×ˢ range c ∧ RSKPiPrimeCorr r c A π := by
  have hπ' : π.numRows ≤ r ∧ π.numCols ≤ c := hπ
  obtain ⟨⟨μ, P, Q⟩, -, hx⟩ := piPrime_bijOn.surjOn ⟨π, rfl⟩
  have hbd : ∀ (T : SkewReverseTableau μ ⊥) (n : ℕ), T.bookEntry 0 0 ≤ n →
      ∀ i j, (i, j) ∈ μ → T.entry i j < n := by
    intro T n hT i j hij
    have h0 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hij
    have := SkewReverseTableau.entry_le_entry_zero_zero T hij
    unfold SkewReverseTableau.bookEntry at hT
    rw [if_pos h0] at hT
    omega
  have hP := hbd P c ((numCols_eq_of_toFinsupp_eq_piPrime P Q π hx.symm).symm.le.trans hπ'.2)
  have hQ := hbd Q r ((numRows_eq_of_toFinsupp_eq_piPrime P Q π hx.symm).symm.le.trans hπ'.1)
  have hP₀ : ∀ i j, (i, j) ∈ μ → ssytComplOfReverse P c hP i j < c := fun i j hij => by
    rw [ssytComplOfReverse_apply, if_pos hij]
    omega
  have hQ₀ : ∀ i j, (i, j) ∈ μ → ssytComplOfReverse Q r hQ i j < r := fun i j hij => by
    rw [ssytComplOfReverse_apply, if_pos hij]
    omega
  obtain ⟨A, hA, -⟩ := rsk_bijective.2 μ (ssytComplOfReverse P c hP) (ssytComplOfReverse Q r hQ)
  obtain ⟨hcP, hcQ⟩ := tabContent_of_rsk_eq A _ _ hA
  refine ⟨A, fun p hp => ?_, μ, _, _, hP₀, hQ₀, hA, ?_⟩
  · obtain ⟨u, hu, hue⟩ := exists_entry_eq_of_mem_support_of_tabContent_eq _ A Prod.snd hcP hp
    obtain ⟨v, hv, hve⟩ := exists_entry_eq_of_mem_support_of_tabContent_eq _ A Prod.fst hcQ hp
    rw [mem_product, mem_range, mem_range, ← hue, ← hve]
    exact ⟨hQ₀ _ _ hv, hP₀ _ _ hu⟩
  · rw [reverseComplOfSsyt_ssytComplOfReverse, reverseComplOfSsyt_ssytComplOfReverse]
    exact hx.symm

/-- The plane partition corresponding to a matrix supported in `[0, r) × [0, c)`. -/
def matrixToPlanePartitionRC (r c : ℕ)
    (A : {A : ℕ × ℕ →₀ ℕ // A.support ⊆ range r ×ˢ range c}) : planePartitionsRC r c :=
  ⟨(exists_rskPiPrimeCorr A.2).choose,
    (RSKPiPrimeCorr.mem_and_trace_and_size A.2 (exists_rskPiPrimeCorr A.2).choose_spec).1⟩

/-- For `r, c ≥ 1`, `matrixToPlanePartitionRC r c` is a bijection from the matrices supported in
`[0, r) × [0, c)` onto `planePartitionsRC r c`. -/
theorem matrixToPlanePartitionRC_bijective {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    Function.Bijective (matrixToPlanePartitionRC r c) := by
  refine ⟨fun A A' h => Subtype.ext ?_, fun π => ?_⟩
  · refine RSKPiPrimeCorr.left_unique (exists_rskPiPrimeCorr A.2).choose_spec ?_
    rw [show (exists_rskPiPrimeCorr A.2).choose = (exists_rskPiPrimeCorr A'.2).choose from
      congrArg Subtype.val h]
    exact (exists_rskPiPrimeCorr A'.2).choose_spec
  · obtain ⟨A, hA, hAπ⟩ := exists_rskPiPrimeCorr_of_mem_planePartitionsRC hr hc π.2
    exact ⟨⟨A, hA⟩,
      Subtype.ext (RSKPiPrimeCorr.right_unique (exists_rskPiPrimeCorr hA).choose_spec hAπ)⟩

end

end EnumerativeCombinatorics
