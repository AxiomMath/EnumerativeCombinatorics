/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.Partition.Restricted
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial

/-!
# Matrices with given row and column sums (Sections 7.4-7.5)

For partitions `λ, μ ⊢ n`, let `M_{λμ}` be the number of `(0,1)`-matrices with row sums `λ` and
column sums `μ` (`zeroOneMatrixCount`). This file proves the lemmas behind the two combinatorial
clauses of Theorem 7.4.4 of [Stanley, *Enumerative Combinatorics* Vol. 2], which are stated in
`EnumerativeCombinatorics.SymmetricFunction.Basis.FundamentalTheorem`:

* if `M_{λμ} ≠ 0` then `μ ≤ λ'` in dominance order: the ones of the first `k` columns of such a
  matrix number `μ_1 + ⋯ + μ_k`, while row `i` contributes at most `min(λ_i, k)` of them, and
  `∑_i min(λ_i, k) = λ'_1 + ⋯ + λ'_k`;
* `M_{λλ'} = 1`: when `μ = λ'` every row must contribute exactly `min(λ_i, k)` ones to the first
  `k` columns, for every `k`, which forces the matrix to be the left-justified one, whose `i`-th
  row has its `λ_i` ones in the first `λ_i` columns.

It also proves two facts used in the expansions of the Cauchy kernels (pp. 292 and 296). The
coefficient of `x^a` in `f(x)` is the coefficient of `x^a` in `f`, and likewise for `g(y)`; the
coefficient formula for `f(x) g(y)` itself is `coeff_xVars_mul_yVars` in
`EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel`. And the counts `M_{ab}` of
`(0,1)`-matrices and `N_{ab}` of `ℕ`-matrices with row sums `a` and column sums `b` depend only
on the multisets of nonzero entries of `a` and `b`: two exponent vectors with the same multiset of
nonzero entries differ by a permutation `σ` of `ℕ`, and permuting the rows by `σ` and the columns
by `τ` is a bijection between the matrices counted by `M_{ab}` (or `N_{ab}`) and those counted by
`M_{a∘σ, b∘τ}` (or `N_{a∘σ, b∘τ}`).

## Main results

* `sum_range_partitionPart_partitionConjugate_of_le`: `λ'_1 + ⋯ + λ'_k = ∑_i min(λ_i, k)`.
* `sum_range_le_min_of_isZeroOneMatrix`: row `i` of a `(0,1)`-matrix with row sums `λ` has at most
  `min(λ_i, k)` ones in its first `k` columns.
* `leftJustifiedMatrix_spec`, `eq_leftJustifiedMatrix`: the left-justified matrix of shape `λ` is
  the only `(0,1)`-matrix with row sums `λ` and column sums `λ'`.
* `coeff_mapDomain_inl_xVars`, `coeff_mapDomain_inr_yVars`: `[x^a] f(x) = [x^a] f` and
  `[y^b] g(y) = [y^b] g`.
* `exists_equiv_eq_equivMapDomain_of_expMultiset_eq`: exponent vectors with the same multiset of
  nonzero entries differ by a permutation of the variables.
* `zeroOneMatrixCount_eq_of_expMultiset_eq`, `natMatrixCount_eq_of_expMultiset_eq`: `M_{ab}` and
  `N_{ab}` are invariant under rearranging the entries of `a` and of `b`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999], Theorem 7.4.4 and
  Sections 7.4-7.5.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- A finitely supported matrix vanishes outside some square box `[0, N) × [0, N)`, with `N` as
large as wanted. -/
theorem exists_support_subset_range_product (A : ℕ × ℕ →₀ ℕ) (M : ℕ) :
    ∃ N, M ≤ N ∧ A.support ⊆ range N ×ˢ range N := by
  refine ⟨max M (A.support.sup fun p => max p.1 p.2 + 1), le_max_left _ _, fun p hp => ?_⟩
  have h := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2 + 1) hp
  simp only [mem_product, mem_range]
  omega

/-- The row sums of a matrix supported in `[0, N) × [0, N)` are sums over `j < N`. -/
theorem rowSums_apply_of_support_subset {A : ℕ × ℕ →₀ ℕ} {N : ℕ}
    (hA : A.support ⊆ range N ×ˢ range N) (i : ℕ) :
    rowSums A i = ∑ j ∈ range N, A (i, j) := by
  unfold rowSums Finsupp.mapDomain
  rw [Finsupp.sum_apply, Finsupp.sum_of_support_subset A hA _ (by simp), Finset.sum_product]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · refine (Finsupp.notMem_support_iff.mp fun h => hi ?_).symm
    exact (mem_product.mp (hA h)).1

/-- The column sums of a matrix supported in `[0, N) × [0, N)` are sums over `i < N`. -/
theorem colSums_apply_of_support_subset {A : ℕ × ℕ →₀ ℕ} {N : ℕ}
    (hA : A.support ⊆ range N ×ˢ range N) (j : ℕ) :
    colSums A j = ∑ i ∈ range N, A (i, j) := by
  unfold colSums Finsupp.mapDomain
  rw [Finsupp.sum_apply, Finsupp.sum_of_support_subset A hA _ (by simp), Finset.sum_product]
  simp only [Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · refine (Finsupp.notMem_support_iff.mp fun h => hj ?_).symm
    exact (mem_product.mp (hA h)).2

/-- `λ'_t = #{i < N : t < λ_i}` for `N ≥ n`. -/
theorem partitionPart_partitionConjugate_eq_card_of_le {n : ℕ} (l : n.Partition) {N : ℕ}
    (hN : n ≤ N) (t : ℕ) :
    partitionPart (partitionConjugate l) t =
      ((range N).filter fun i => t < partitionPart l i).card := by
  rw [Finset.filter_congr fun i _ => lt_partitionPart_iff_lt_partitionPart_partitionConjugate l t i,
    show (range N).filter (· < partitionPart (partitionConjugate l) t) =
        range (partitionPart (partitionConjugate l) t) by
      ext i
      simp only [mem_filter, mem_range]
      have := partitionPart_le (partitionConjugate l) t
      omega]
  simp

/-- `λ'_1 + ⋯ + λ'_k = ∑_{i < N} min(λ_i, k)` for `N ≥ n`. -/
theorem sum_range_partitionPart_partitionConjugate_of_le {n : ℕ} (l : n.Partition) {N : ℕ}
    (hN : n ≤ N) (k : ℕ) :
    ∑ t ∈ range k, partitionPart (partitionConjugate l) t =
      ∑ i ∈ range N, min (partitionPart l i) k := by
  simp_rw [partitionPart_partitionConjugate_eq_card_of_le l hN, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter, show (range k).filter (· < partitionPart l i) =
      range (min (partitionPart l i) k) by
    ext t
    simp only [mem_filter, mem_range]
    omega]
  simp

/-- In a `(0,1)`-matrix supported in `[0, N) × [0, N)` with row sums `λ`, row `i` has at most
`min(λ_i, k)` ones in its first `k ≤ N` columns. -/
theorem sum_range_le_min_of_isZeroOneMatrix {A : ℕ × ℕ →₀ ℕ} {N : ℕ}
    (hA : A.support ⊆ range N ×ˢ range N) (h01 : IsZeroOneMatrix A) {k : ℕ} (hk : k ≤ N)
    (i : ℕ) :
    ∑ j ∈ range k, A (i, j) ≤ min (rowSums A i) k := by
  refine le_min ?_ ?_
  · rw [rowSums_apply_of_support_subset hA]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk)
  · calc ∑ j ∈ range k, A (i, j) ≤ ∑ _j ∈ range k, 1 :=
          Finset.sum_le_sum fun j _ => h01 (i, j)
      _ = k := by simp

/-- The left-justified `(0,1)`-matrix of shape `λ`: its `i`-th row has ones exactly in the first
`λ_i` columns. -/
noncomputable def leftJustifiedMatrix {n : ℕ} (l : n.Partition) : ℕ × ℕ →₀ ℕ :=
  Finsupp.onFinset (range n ×ˢ range n)
    (fun p => if p.2 < partitionPart l p.1 then 1 else 0) fun p hp => by
      have h : p.2 < partitionPart l p.1 := by
        by_contra h'
        exact hp (if_neg h')
      have h1 := partitionPart_le l p.1
      have h2 := (lt_partitionPart_iff_lt_partitionPart_partitionConjugate l p.2 p.1).mp h
      have h3 := partitionPart_le (partitionConjugate l) p.2
      simp only [mem_product, mem_range]
      omega

/-- The `(i, j)` entry of the left-justified matrix of shape `λ` is `1` if `j < λ_i` and `0`
otherwise. -/
theorem leftJustifiedMatrix_apply {n : ℕ} (l : n.Partition) (i j : ℕ) :
    leftJustifiedMatrix l (i, j) = if j < partitionPart l i then 1 else 0 :=
  rfl

/-- The support of the left-justified matrix of shape `λ ⊢ n` lies in `[0, n) × [0, n)`. -/
theorem support_leftJustifiedMatrix_subset {n : ℕ} (l : n.Partition) :
    (leftJustifiedMatrix l).support ⊆ range n ×ˢ range n :=
  Finsupp.support_onFinset_subset

/-- The left-justified matrix of shape `λ` is a `(0,1)`-matrix with row sums `λ` and column sums
`λ'`. -/
theorem leftJustifiedMatrix_spec {n : ℕ} (l : n.Partition) :
    IsZeroOneMatrix (leftJustifiedMatrix l) ∧ rowSums (leftJustifiedMatrix l) = partitionExp l ∧
      colSums (leftJustifiedMatrix l) = partitionExp (partitionConjugate l) := by
  have hS := support_leftJustifiedMatrix_subset l
  refine ⟨fun p => ?_, ?_, ?_⟩
  · change (if p.2 < partitionPart l p.1 then 1 else 0) ≤ 1
    split_ifs <;> omega
  · ext i
    rw [rowSums_apply_of_support_subset hS, partitionExp_apply]
    simp_rw [leftJustifiedMatrix_apply]
    rw [Finset.sum_boole, show (range n).filter (· < partitionPart l i) =
        range (partitionPart l i) by
      ext j
      simp only [mem_filter, mem_range]
      have := partitionPart_le l i
      omega]
    simp
  · ext j
    rw [colSums_apply_of_support_subset hS, partitionExp_apply,
      partitionPart_partitionConjugate_eq_card_of_le l le_rfl]
    simp_rw [leftJustifiedMatrix_apply]
    rw [Finset.sum_boole]
    simp

/-- A `(0,1)`-matrix with row sums `λ` and column sums `λ'` is the left-justified one. -/
theorem eq_leftJustifiedMatrix {n : ℕ} (l : n.Partition) {A : ℕ × ℕ →₀ ℕ}
    (h01 : IsZeroOneMatrix A) (hrow : rowSums A = partitionExp l)
    (hcol : colSums A = partitionExp (partitionConjugate l)) :
    A = leftJustifiedMatrix l := by
  obtain ⟨N, hN, hA⟩ := exists_support_subset_range_product A n
  have hr : ∀ i, partitionPart l i = ∑ j ∈ range N, A (i, j) := fun i => by
    rw [← partitionExp_apply, ← hrow, rowSums_apply_of_support_subset hA]
  -- For `k ≤ N`, row `i < N` has exactly `min(λ_i, k)` ones in its first `k` columns.
  have hk : ∀ k ≤ N, ∀ i ∈ range N, ∑ j ∈ range k, A (i, j) = min (partitionPart l i) k := by
    intro k hkN
    have hle : ∀ i ∈ range N, ∑ j ∈ range k, A (i, j) ≤ min (partitionPart l i) k :=
      fun i _ => by
        rw [← partitionExp_apply, ← hrow]
        exact sum_range_le_min_of_isZeroOneMatrix hA h01 hkN i
    refine (Finset.sum_eq_sum_iff_of_le hle).mp ?_
    rw [← sum_range_partitionPart_partitionConjugate_of_le l hN, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← partitionExp_apply, ← hcol, colSums_apply_of_support_subset hA]
  ext ⟨i, j⟩
  rw [leftJustifiedMatrix_apply]
  by_cases hij : i < N ∧ j < N
  · have h1 := hk (j + 1) (by omega) i (mem_range.mpr hij.1)
    have h0 := hk j (by omega) i (mem_range.mpr hij.1)
    rw [Finset.sum_range_succ, h0] at h1
    split_ifs with hj <;> omega
  · have hz : A (i, j) = 0 := Finsupp.notMem_support_iff.mp fun hm => hij (by
      simpa only [mem_product, mem_range] using hA hm)
    rw [hz]
    have hi0 : j < N → ¬ i < N → partitionPart l i = 0 := fun _ hi => by
      rw [hr i]
      refine Finset.sum_eq_zero fun j' _ => Finsupp.notMem_support_iff.mp fun hm => hi ?_
      exact mem_range.mp (mem_product.mp (hA hm)).1
    have := partitionPart_le l i
    split_ifs with hj
    · exfalso
      omega
    · rfl

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp

section TwoAlphabets

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^a` in `f(x)` is the coefficient of `x^a` in `f`. -/
theorem coeff_mapDomain_inl_xVars (f : MvPowerSeries ℕ R) (a : ℕ →₀ ℕ) :
    coeff (mapDomain Sum.inl a) (xVars R f) = coeff a f := by
  have := coeff_embDomain_rename (R := R) (Function.Embedding.inl : ℕ ↪ ℕ ⊕ ℕ) f a
  rwa [embDomain_eq_mapDomain] at this

/-- The coefficient of `y^b` in `g(y)` is the coefficient of `y^b` in `g`. -/
theorem coeff_mapDomain_inr_yVars (g : MvPowerSeries ℕ R) (b : ℕ →₀ ℕ) :
    coeff (mapDomain Sum.inr b) (yVars R g) = coeff b g := by
  have := coeff_embDomain_rename (R := R) (Function.Embedding.inr : ℕ ↪ ℕ ⊕ ℕ) g b
  rwa [embDomain_eq_mapDomain] at this

end TwoAlphabets

section Rearranging

/-- For `v ≠ 0`, the number of variables with exponent `v` in `x^a` is the multiplicity of `v`
in the multiset of nonzero exponents. -/
theorem natCard_subtype_apply_eq_eq_count_expMultiset (a : ℕ →₀ ℕ) {v : ℕ} (hv : v ≠ 0) :
    Nat.card {i // a i = v} = (expMultiset a).count v := by
  classical
  rw [expMultiset, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  simp only [Finset.mem_filter, mem_support_iff]
  constructor
  · rintro rfl
    exact ⟨hv, rfl⟩
  · rintro ⟨-, h⟩
    exact h.symm

/-- The variables with exponent `0` in `x^a` form a countably infinite set. -/
theorem infinite_subtype_apply_eq_zero (a : ℕ →₀ ℕ) : Infinite {i // a i = 0} := by
  have h : {i | a i = 0} = (a.support : Set ℕ)ᶜ := by
    ext i
    simp
  have hinf : ({i | a i = 0} : Set ℕ).Infinite := by
    rw [h]
    exact a.support.finite_toSet.infinite_compl
  exact hinf.to_subtype

/-- For `v ≠ 0`, only finitely many variables have exponent `v` in `x^a`. -/
theorem finite_subtype_apply_eq_of_ne_zero (a : ℕ →₀ ℕ) {v : ℕ} (hv : v ≠ 0) :
    Finite {i // a i = v} := by
  have : ({i | a i = v} : Set ℕ).Finite :=
    a.support.finite_toSet.subset fun i (hi : a i = v) => by
      rw [Finset.mem_coe, mem_support_iff, hi]
      exact hv
  exact this.to_subtype

/-- Two exponent vectors with the same multiset of nonzero entries differ by a permutation of the
variables. -/
theorem exists_equiv_eq_equivMapDomain_of_expMultiset_eq {a a' : ℕ →₀ ℕ}
    (h : expMultiset a = expMultiset a') : ∃ σ : ℕ ≃ ℕ, a' = equivMapDomain σ a := by
  have e : ∀ v, Nonempty ({i // a' i = v} ≃ {i // a i = v}) := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · have :=infinite_subtype_apply_eq_zero a
      have :=infinite_subtype_apply_eq_zero a'
      exact Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 _).trans (Cardinal.mk_eq_aleph0 _).symm)
    · have :=finite_subtype_apply_eq_of_ne_zero a hv
      have :=finite_subtype_apply_eq_of_ne_zero a' hv
      rw [← Finite.card_eq, natCard_subtype_apply_eq_eq_count_expMultiset a hv,
        natCard_subtype_apply_eq_eq_count_expMultiset a' hv, h]
  let τ : ℕ ≃ ℕ := (Equiv.sigmaFiberEquiv a').symm.trans
    ((Equiv.sigmaCongrRight fun v => (e v).some).trans (Equiv.sigmaFiberEquiv a))
  have hτ : ∀ i, a (τ i) = a' i := fun i =>
    ((e (a' i)).some ⟨i, rfl⟩).2
  refine ⟨τ.symm, ?_⟩
  ext i
  rw [equivMapDomain_apply, Equiv.symm_symm, hτ]

/-- Permuting the rows by `σ` and the columns by `τ` permutes the row sums by `σ`. -/
theorem rowSums_equivMapDomain_prodCongr (σ τ : ℕ ≃ ℕ) (A : ℕ × ℕ →₀ ℕ) :
    rowSums (equivMapDomain (σ.prodCongr τ) A) = equivMapDomain σ (rowSums A) := by
  simp only [rowSums, equivMapDomain_eq_mapDomain, ← mapDomain_comp]
  rfl

/-- Permuting the rows by `σ` and the columns by `τ` permutes the column sums by `τ`. -/
theorem colSums_equivMapDomain_prodCongr (σ τ : ℕ ≃ ℕ) (A : ℕ × ℕ →₀ ℕ) :
    colSums (equivMapDomain (σ.prodCongr τ) A) = equivMapDomain τ (colSums A) := by
  simp only [colSums, equivMapDomain_eq_mapDomain, ← mapDomain_comp]
  rfl

/-- For a property `P` of matrices invariant under permuting the rows by `σ` and the columns by
`τ`, the number of matrices with property `P`, row sums `a ∘ σ⁻¹` and column sums `b ∘ τ⁻¹` is the
number of matrices with property `P`, row sums `a` and column sums `b`. -/
theorem natCard_rowSums_colSums_equivMapDomain (P : (ℕ × ℕ →₀ ℕ) → Prop) (σ τ : ℕ ≃ ℕ)
    (hP : ∀ A, P (equivMapDomain (σ.prodCongr τ) A) ↔ P A) (a b : ℕ →₀ ℕ) :
    Nat.card {A : ℕ × ℕ →₀ ℕ //
        P A ∧ rowSums A = equivMapDomain σ a ∧ colSums A = equivMapDomain τ b} =
      Nat.card {A : ℕ × ℕ →₀ ℕ // P A ∧ rowSums A = a ∧ colSums A = b} := by
  refine (Nat.card_congr ((equivCongrLeft (σ.prodCongr τ)).subtypeEquiv fun A => ?_)).symm
  have hinj : ∀ (e : ℕ ≃ ℕ) (x y : ℕ →₀ ℕ), equivMapDomain e x = equivMapDomain e y ↔ x = y :=
    fun e _ _ => (equivCongrLeft e).injective.eq_iff
  rw [equivCongrLeft_apply, hP, rowSums_equivMapDomain_prodCongr,
    colSums_equivMapDomain_prodCongr, hinj, hinj]

/-- `M_{ab}` is invariant under permuting the entries of `a` and of `b`. -/
theorem zeroOneMatrixCount_equivMapDomain (σ τ : ℕ ≃ ℕ) (a b : ℕ →₀ ℕ) :
    zeroOneMatrixCount (equivMapDomain σ a) (equivMapDomain τ b) = zeroOneMatrixCount a b :=
  natCard_rowSums_colSums_equivMapDomain IsZeroOneMatrix σ τ
    (fun A => ⟨fun h p => by
        have := h ((σ.prodCongr τ) p)
        rwa [equivMapDomain_apply, Equiv.symm_apply_apply] at this,
      fun h p => by
        rw [equivMapDomain_apply]
        exact h _⟩) a b

/-- `N_{ab}` is invariant under permuting the entries of `a` and of `b`. -/
theorem natMatrixCount_equivMapDomain (σ τ : ℕ ≃ ℕ) (a b : ℕ →₀ ℕ) :
    natMatrixCount (equivMapDomain σ a) (equivMapDomain τ b) = natMatrixCount a b := by
  have key := natCard_rowSums_colSums_equivMapDomain (fun _ => True) σ τ (fun _ => Iff.rfl) a b
  simp only [true_and] at key
  exact key

/-- `M_{ab}` depends only on the multisets of nonzero entries of `a` and `b`. -/
theorem zeroOneMatrixCount_eq_of_expMultiset_eq {a a' b b' : ℕ →₀ ℕ}
    (ha : expMultiset a = expMultiset a') (hb : expMultiset b = expMultiset b') :
    zeroOneMatrixCount a b = zeroOneMatrixCount a' b' := by
  obtain ⟨σ, rfl⟩ := exists_equiv_eq_equivMapDomain_of_expMultiset_eq ha
  obtain ⟨τ, rfl⟩ := exists_equiv_eq_equivMapDomain_of_expMultiset_eq hb
  exact (zeroOneMatrixCount_equivMapDomain σ τ a b).symm

/-- `N_{ab}` depends only on the multisets of nonzero entries of `a` and `b`. -/
theorem natMatrixCount_eq_of_expMultiset_eq {a a' b b' : ℕ →₀ ℕ}
    (ha : expMultiset a = expMultiset a') (hb : expMultiset b = expMultiset b') :
    natMatrixCount a b = natMatrixCount a' b' := by
  obtain ⟨σ, rfl⟩ := exists_equiv_eq_equivMapDomain_of_expMultiset_eq ha
  obtain ⟨τ, rfl⟩ := exists_equiv_eq_equivMapDomain_of_expMultiset_eq hb
  exact (natMatrixCount_equivMapDomain σ τ a b).symm

end Rearranging

end EnumerativeCombinatorics
