/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.PlantedForestDegree
public import EnumerativeCombinatorics.Counting.Multiset

/-!
# Degree sequences and types of planted forests (Theorem 5.3.4, Corollary 5.3.5)

The results of Section 5.3 of Stanley, *Enumerative Combinatorics* Vol. 2 (pp. 30, 35), on the
degrees of the vertices of planted forests on `[n]` and on words with a prescribed number of each
letter.

The generating function of planted forests on `[n]` with `k` roots, by numbers of children, is
`(n - 1).choose (k - 1) * (x₁ + ⋯ + xₙ) ^ (n - k)`. Extracting coefficients, the number of
planted forests on `[n]` with prescribed numbers of children `δ`, where `∑ δᵢ + k = n`, is
`(n - 1).choose (k - 1)` times the multinomial coefficient of `δ`.

Equation (5.51) and Corollary 5.3.5 rest on the count of the maps `δ : Fin n → ℕ` taking each
value `i` exactly `rᵢ` times: when `rᵢ = 0` for `i > m` these are the maps `Fin n → {0, …, m}`
with fibres of sizes `r₀, …, r_m`, counted by the multinomial coefficient
(`numCategoryAssignments_eq_multinomial`, Volume 1, (1.23)). A word of type `r` is `List.ofFn δ`
for exactly one such `δ`, and a planted forest of type `r` has such a `δ` as its degree sequence,
whose fibre is counted by Theorem 5.3.4 (`card_numChildren_eq`).

## Main results

* `sum_prod_X_pow_numChildren`: Theorem 5.3.4, equation (5.47),
  `∑_σ x₁^{deg 1} ⋯ xₙ^{deg n} = C(n - 1, k - 1) (x₁ + ⋯ + xₙ)^{n-k}`.
* `card_numChildren_eq`: Theorem 5.3.4, the number of planted forests on `[n]` with ordered degree
  sequence `δ` is `C(n - 1, k - 1) (n - k; δ₁, …, δₙ)`.
* `exists_numChildren_eq_iff`: equation (5.46), the ordered degree sequences of planted forests on
  `[n]` with `k` components.
* `ncard_setOf_card_fiber_eq`: the number of maps `Fin n → ℕ` with fibres of sizes `r₀, …, r_m`
  is `(n; r₀, …, r_m)`.
* `ncard_wordsOfType`: equation (5.51), `#𝓐*_r = (n; r₀, …, r_m)`.
* `card_typeCount_eq`: Corollary 5.3.5, the number of planted forests on `[n]` of type `r`.

The file ends with witnesses that the hypotheses of these results can hold.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999], Theorem 5.3.4
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The sum of `∏ xᵥ ^ (number of children of v)` over planted forests on `[n]` with `k` roots
is the sum of `degreeGF` over the `k`-element subsets of `[n]`. -/
theorem sum_card_roots_eq_sum_degreeGF (k n : ℕ) :
    ∑ σ : PlantedForest (Fin n) with #σ.roots = k, ∏ v, MvPolynomial.X v ^ σ.numChildren v =
      ∑ S : Finset (Fin n) with #S = k, degreeGF (Fin n) S := by
  unfold degreeGF
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun σ : PlantedForest (Fin n) =>
    #σ.roots = k) (t := univ.filter fun S : Finset (Fin n) => #S = k)
    (g := PlantedForest.roots) (by simp)]
  refine sum_congr rfl fun S hS => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hS, h⟩⟩

/-- Theorem 5.3.4, equation (5.47) (p. 29): for `1 ≤ k ≤ n`,
`∑_σ x₁^{deg 1} ⋯ xₙ^{deg n} = C(n - 1, k - 1) (x₁ + ⋯ + xₙ)^{n-k}` in `ℤ[x₁, …, xₙ]`, the sum over
the planted forests on `[n]` with `k` roots. -/
@[enumerative_combinatorics "thm_5_3_4b"]
theorem sum_prod_X_pow_numChildren {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    ∑ σ : PlantedForest (Fin n) with #σ.roots = k, ∏ v, MvPolynomial.X v ^ σ.numChildren v =
      ((n - 1).choose (k - 1) : MvPolynomial (Fin n) ℤ) * (∑ v, MvPolynomial.X v) ^ (n - k) := by
  rw [sum_card_roots_eq_sum_degreeGF]
  rcases hkn.lt_or_eq with hlt | rfl
  · have hne : ∀ S ∈ (univ.filter fun S : Finset (Fin n) => #S = k), S ≠ univ := by
      intro S hS h
      simp only [mem_filter, mem_univ, true_and] at hS
      rw [h, card_univ, Fintype.card_fin] at hS
      omega
    rw [sum_congr rfl fun S hS => degreeGF_eq_of_ne_univ (hne S hS)]
    have hS : ∀ S ∈ (univ.filter fun S : Finset (Fin n) => #S = k),
        (∑ v, MvPolynomial.X v : MvPolynomial (Fin n) ℤ) ^ (Fintype.card (Fin n) - #S - 1) *
          ∑ s ∈ S, MvPolynomial.X s =
        (∑ v, MvPolynomial.X v) ^ (n - k - 1) * ∑ s ∈ S, MvPolynomial.X s := by
      intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      rw [hS, Fintype.card_fin]
    rw [sum_congr rfl hS, ← mul_sum,
      sum_powersetCard_sum_eq' (fun v : Fin n => (MvPolynomial.X v : MvPolynomial (Fin n) ℤ)) hk,
      Fintype.card_fin, mul_left_comm, ← pow_succ]
    congr 2
    omega
  · have : (univ.filter fun S : Finset (Fin k) => #S = k) = {univ} := by
      ext S
      simp [← card_eq_iff_eq_univ]
    rw [this, sum_singleton, degreeGF_univ]
    simp

/-- A monomial over a finite index type as a product of powers of the variables. -/
theorem prod_X_pow_eq_monomial_equivFunOnFinite {σ R : Type*} [Fintype σ] [CommSemiring R]
    (a : σ → ℕ) :
    ∏ v, (MvPolynomial.X v : MvPolynomial σ R) ^ a v =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1 := by
  classical
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp

/-- The multinomial theorem, coefficientwise: the coefficient of `∏ xᵢ ^ δᵢ` in
`(∑ xᵢ) ^ N` is the multinomial coefficient of `δ` when `∑ δᵢ = N`, and `0` otherwise. -/
theorem coeff_sum_X_pow {σ : Type*} [Fintype σ] (N : ℕ) (δ : σ → ℕ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm δ)
        ((∑ v, MvPolynomial.X v : MvPolynomial σ ℤ) ^ N) =
      if ∑ i, δ i = N then (Nat.multinomial univ δ : ℤ) else 0 := by
  classical
  rw [sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  simp_rw [prod_X_pow_eq_monomial_equivFunOnFinite,
    ← map_natCast (MvPolynomial.C (σ := σ) (R := ℤ)),
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq,
    mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  simp [mem_piAntidiag]

/-- The degrees of a planted forest on `[n]` determine its number of roots. -/
theorem card_roots_eq_of_numChildren_eq {k n : ℕ} {δ : Fin n → ℕ} (hδ : ∑ i, δ i + k = n)
    {σ : PlantedForest (Fin n)} (hσ : ∀ i, σ.numChildren i = δ i) : #σ.roots = k := by
  have := sum_numChildren_add_card_roots σ
  simp only [hσ, Fintype.card_fin] at this
  omega

/-- Theorem 5.3.4 (p. 29): for `k ≥ 1` and `δ ∈ ℕⁿ` with `δ₁ + ⋯ + δₙ + k = n`, the number of
planted forests on `[n]` with ordered degree sequence `δ` is
`C(n - 1, k - 1) (n - k; δ₁, …, δₙ)`. -/
@[enumerative_combinatorics "thm_5_3_4a"]
theorem card_numChildren_eq {k n : ℕ} (hk : 1 ≤ k)
    {δ : Fin n → ℕ} (hδ : ∑ i, δ i + k = n) :
    #{σ : PlantedForest (Fin n) | ∀ i, σ.numChildren i = δ i} =
      (n - 1).choose (k - 1) * Nat.multinomial univ δ := by
  have h := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm δ))
    (sum_prod_X_pow_numChildren hk (k := k) (n := n) (by omega))
  rw [MvPolynomial.coeff_sum, ← map_natCast (MvPolynomial.C (σ := Fin n) (R := ℤ)),
    MvPolynomial.coeff_C_mul,
    coeff_sum_X_pow, if_pos (by omega)] at h
  simp_rw [prod_X_pow_eq_monomial_equivFunOnFinite, MvPolynomial.coeff_monomial,
    EmbeddingLike.apply_eq_iff_eq] at h
  rw [sum_boole, filter_filter] at h
  have hset : (univ.filter fun σ : PlantedForest (Fin n) =>
      #σ.roots = k ∧ σ.numChildren = δ) =
      univ.filter fun σ : PlantedForest (Fin n) => ∀ i, σ.numChildren i = δ i := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, funext_iff]
    exact ⟨fun h => h.2, fun h => ⟨card_roots_eq_of_numChildren_eq hδ h, h⟩⟩
  rw [hset] at h
  exact_mod_cast h

/-- Equation (5.46) (p. 29): for `k ≥ 1`, `δ ∈ ℕⁿ` is the ordered degree sequence of a planted
forest on `[n]` with `k` roots iff `δ₁ + ⋯ + δₙ + k = n`. -/
@[enumerative_combinatorics "lem_5_3_p29_degree_sequences"]
theorem exists_numChildren_eq_iff {k n : ℕ} (hk : 1 ≤ k)
    (δ : Fin n → ℕ) :
    (∃ σ : PlantedForest (Fin n), #σ.roots = k ∧ ∀ i, σ.numChildren i = δ i) ↔
      ∑ i, δ i + k = n := by
  refine ⟨fun ⟨σ, hr, hσ⟩ => ?_, fun hδ => ?_⟩
  · simpa [hσ, hr] using sum_numChildren_add_card_roots σ
  · have hpos : 0 < #{σ : PlantedForest (Fin n) | ∀ i, σ.numChildren i = δ i} := by
      rw [card_numChildren_eq hk hδ]
      exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.multinomial_pos _ _)
    obtain ⟨σ, hσ⟩ := card_pos.mp hpos
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact ⟨σ, card_roots_eq_of_numChildren_eq hδ hσ, hσ⟩

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- The number of occurrences of `i` in the word `δ 0 ⋯ δ (n - 1)` is `#{v | δ v = i}`. -/
theorem count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] {n : ℕ} (δ : Fin n → α) (i : α) :
    (List.ofFn δ).count i = #{v | δ v = i} := by
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map, ← Finset.filter_val]
  simp only [eq_comm]
  rfl

/-- The multinomial coefficient over `Fin (m + 1)` is the one over `range (m + 1)`. -/
theorem multinomial_univ_fin_eq_multinomial_range (m : ℕ) (r : ℕ → ℕ) :
    Nat.multinomial univ (fun b : Fin (m + 1) => r b) = Nat.multinomial (range (m + 1)) r := by
  simp only [Nat.multinomial, Fin.sum_univ_eq_sum_range r,
    Fin.prod_univ_eq_prod_range (fun i => (r i).factorial)]

/-- If `δ` takes each value `i` exactly `rᵢ` times and `rᵢ = 0` for `i > m`, then `δ v < m + 1`
for every `v`. -/
theorem lt_of_card_fiber_eq {n m : ℕ} {r : ℕ → ℕ} (hm : ∀ i, m < i → r i = 0) {δ : Fin n → ℕ}
    (hδ : ∀ i, #{v | δ v = i} = r i) (v : Fin n) : δ v < m + 1 := by
  by_contra hv
  have h := hδ (δ v)
  rw [hm _ (by omega)] at h
  exact (Finset.card_pos.mpr ⟨v, by simp⟩).ne' h

/-- If `δ : Fin n → ℕ` takes each value `i` exactly `rᵢ` times and `rᵢ = 0` for `i > m`, then
`r₀ + ⋯ + r_m = n`. -/
theorem sum_range_eq_of_card_fiber_eq {n m : ℕ} {r : ℕ → ℕ} (hm : ∀ i, m < i → r i = 0)
    {δ : Fin n → ℕ} (hδ : ∀ i, #{v | δ v = i} = r i) : ∑ i ∈ range (m + 1), r i = n := by
  have hmaps : ∀ v ∈ (univ : Finset (Fin n)), δ v ∈ range (m + 1) :=
    fun v _ => mem_range.mpr (lt_of_card_fiber_eq hm hδ v)
  rw [← Fintype.card_fin n, ← card_univ, card_eq_sum_card_fiberwise hmaps]
  exact sum_congr rfl fun i _ => (hδ i).symm

/-- If `δ : Fin n → ℕ` takes each value `i` exactly `rᵢ` times and `rᵢ = 0` for `i > m`, then
`∑ᵥ δ v = ∑_{i ≤ m} i rᵢ`. -/
theorem sum_eq_sum_range_mul_of_card_fiber_eq {n m : ℕ} {r : ℕ → ℕ} (hm : ∀ i, m < i → r i = 0)
    {δ : Fin n → ℕ} (hδ : ∀ i, #{v | δ v = i} = r i) :
    ∑ v, δ v = ∑ i ∈ range (m + 1), i * r i := by
  have hmaps : ∀ v ∈ (univ : Finset (Fin n)), δ v ∈ range (m + 1) :=
    fun v _ => mem_range.mpr (lt_of_card_fiber_eq hm hδ v)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, hδ i, mul_comm]

/-- If `δ : Fin n → ℕ` takes each value `i` exactly `rᵢ` times and `rᵢ = 0` for `i > m`, then
`∏ᵥ (δ v)! = ∏_{i ≤ m} (i!)^{rᵢ}`. -/
theorem prod_factorial_eq_of_card_fiber_eq {n m : ℕ} {r : ℕ → ℕ} (hm : ∀ i, m < i → r i = 0)
    {δ : Fin n → ℕ} (hδ : ∀ i, #{v | δ v = i} = r i) :
    ∏ v, (δ v).factorial = ∏ i ∈ range (m + 1), i.factorial ^ r i := by
  have hmaps : ∀ v ∈ (univ : Finset (Fin n)), δ v ∈ range (m + 1) :=
    fun v _ => mem_range.mpr (lt_of_card_fiber_eq hm hδ v)
  rw [← prod_fiberwise_of_maps_to hmaps]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], prod_const, hδ i]

/-- When `rᵢ = 0` for `i > m`, the maps `Fin n → ℕ` taking each value `i` exactly `rᵢ` times are
the maps `Fin n → Fin (m + 1)` with fibres of sizes `rᵢ`, followed by the inclusion. -/
theorem setOf_card_fiber_eq_image {n m : ℕ} {r : ℕ → ℕ} (hm : ∀ i, m < i → r i = 0) :
    {δ : Fin n → ℕ | ∀ i, #{v | δ v = i} = r i} =
      (fun f : Fin n → Fin (m + 1) => fun v => (f v : ℕ)) ''
        {f | ∀ b : Fin (m + 1), #{v | f v = b} = r b} := by
  ext δ
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro h
    refine ⟨fun v => ⟨δ v, lt_of_card_fiber_eq hm h v⟩, fun b => ?_, rfl⟩
    rw [← h b]
    congr 1
    ext v
    simp [Fin.ext_iff]
  · rintro ⟨f, hf, rfl⟩ i
    by_cases hi : i < m + 1
    · rw [← hf ⟨i, hi⟩]
      congr 1
      ext v
      simp [Fin.ext_iff]
    · rw [hm i (by omega), card_eq_zero, filter_eq_empty_iff]
      intro v _ h
      have := (f v).2
      dsimp only at h
      omega

/-- The number of maps `δ : Fin n → ℕ` taking each value `i` exactly `rᵢ` times, where `rᵢ = 0`
for `i > m` and `r₀ + ⋯ + r_m = n`, is the multinomial coefficient `(n; r₀, …, r_m)`. -/
theorem ncard_setOf_card_fiber_eq {n m : ℕ} {r : ℕ → ℕ} (hm : ∀ i, m < i → r i = 0)
    (hn : ∑ i ∈ range (m + 1), r i = n) :
    {δ : Fin n → ℕ | ∀ i, #{v | δ v = i} = r i}.Finite ∧
      {δ : Fin n → ℕ | ∀ i, #{v | δ v = i} = r i}.ncard = Nat.multinomial (range (m + 1)) r := by
  rw [setOf_card_fiber_eq_image hm]
  have hinj : Function.Injective fun f : Fin n → Fin (m + 1) => fun v => (f v : ℕ) :=
    Fin.val_injective.comp_left
  refine ⟨Set.toFinite _, ?_⟩
  rw [Set.ncard_image_of_injective _ hinj, ← multinomial_univ_fin_eq_multinomial_range,
    ← numCategoryAssignments_eq_multinomial (Fin n) _
      (by rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range r, hn]),
    numCategoryAssignments, ← Set.ncard_coe_finset]
  congr 1
  ext f
  simp

/-- The words of type `r` are the words `List.ofFn δ` with `δ : Fin n → ℕ` taking each value `i`
exactly `rᵢ` times, where `n = r₀ + ⋯ + r_m` and `rᵢ = 0` for `i > m`. -/
theorem wordsOfType_eq_image_ofFn {r : ℕ →₀ ℕ} {m n : ℕ} (hm : ∀ i, m < i → r i = 0)
    (hn : ∑ i ∈ range (m + 1), r i = n) :
    wordsOfType r = List.ofFn '' {δ : Fin n → ℕ | ∀ i, #{v | δ v = i} = r i} := by
  ext l
  simp only [wordsOfType, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hl
    have hδ : ∀ i, #{v | l.get v = i} = r i := fun i => by
      rw [← hl i, ← count_ofFn_eq_card_filter, List.ofFn_get]
    have hL : l.length = n := (sum_range_eq_of_card_fiber_eq hm hδ).symm.trans hn
    refine ⟨fun v => l.get (Fin.cast hL.symm v), fun i => ?_, ?_⟩
    · rw [← hδ i]
      exact card_bij (fun v _ => Fin.cast hL.symm v) (by simp)
        (fun _ _ _ _ h => Fin.cast_injective _ h)
        (fun w hw => ⟨Fin.cast hL w, by simpa using hw, by simp⟩)
    · exact List.ext_get (by simp [hL]) (by simp)
  · rintro ⟨δ, hδ, rfl⟩ i
    rw [count_ofFn_eq_card_filter, hδ i]

/-- Equation (5.51) (p. 35): if `rᵢ = 0` for all `i > m`, then `𝓐*_r` is finite and
`#𝓐*_r = (n; r₀, r₁, …, r_m)` where `n = r₀ + ⋯ + r_m`. -/
@[enumerative_combinatorics "lem_5_3_p35_card_words"]
theorem ncard_wordsOfType {r : ℕ →₀ ℕ} {m : ℕ}
    (hm : ∀ i, m < i → r i = 0) :
    (wordsOfType r).Finite ∧
      (wordsOfType r).ncard = Nat.multinomial (range (m + 1)) r := by
  obtain ⟨hfin, hcard⟩ := ncard_setOf_card_fiber_eq (r := ⇑r) hm rfl
  rw [wordsOfType_eq_image_ofFn hm rfl]
  exact ⟨hfin.image _, by rw [Set.ncard_image_of_injective _ List.ofFn_injective, hcard]⟩

/-- If `r₀ + ⋯ + r_m = n` and `∑_{i ≤ m} (i - 1) rᵢ = -k`, then `∑_{i ≤ m} i rᵢ + k = n`. -/
theorem sum_range_mul_add_eq_of_sum_sub_one_mul_eq {m n k : ℕ} {r : ℕ → ℕ}
    (hn : ∑ i ∈ range (m + 1), r i = n)
    (hr : ∑ i ∈ range (m + 1), ((i : ℤ) - 1) * r i = -k) :
    ∑ i ∈ range (m + 1), i * r i + k = n := by
  have h₁ : ∑ i ∈ range (m + 1), ((i : ℤ) - 1) * r i =
      ∑ i ∈ range (m + 1), ((i * r i : ℕ) : ℤ) - ∑ i ∈ range (m + 1), ((r i : ℕ) : ℤ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [h₁, ← Nat.cast_sum, ← Nat.cast_sum, hn] at hr
  omega

open Classical in
/-- If `δ : Fin n → ℕ` takes each value `i` exactly `rᵢ` times, `rᵢ = 0` for `i > m` and
`∑_{i ≤ m} i rᵢ + k = n` with `k ≥ 1`, the number of planted forests on `Fin n` with degree
sequence `δ` is `C(n - 1, k - 1) (n - k)! / ∏_{i ≤ m} (i!)^{rᵢ}`. -/
theorem card_numChildren_eq_of_card_fiber_eq {m n k : ℕ} {r : ℕ → ℕ}
    (hm : ∀ i, m < i → r i = 0) (hk : 1 ≤ k) (hsum : ∑ i ∈ range (m + 1), i * r i + k = n)
    {δ : Fin n → ℕ} (hδ : ∀ i, #{v | δ v = i} = r i) :
    (#{σ : PlantedForest (Fin n) | ∀ v, σ.numChildren v = δ v} : ℚ) =
      (n - 1).choose (k - 1) * (n - k).factorial /
        ∏ i ∈ range (m + 1), (i.factorial : ℚ) ^ r i := by
  have hδsum : ∑ v, δ v + k = n := by
    rw [sum_eq_sum_range_mul_of_card_fiber_eq hm hδ, hsum]
  rw [card_numChildren_eq hk hδsum]
  have hspec := Nat.multinomial_spec (univ : Finset (Fin n)) δ
  rw [prod_factorial_eq_of_card_fiber_eq hm hδ, show ∑ i, δ i = n - k by omega] at hspec
  rw [eq_div_iff (by positivity), ← hspec]
  push_cast
  ring

/-- For `1 ≤ k` and `1 ≤ n`, `C(n - 1, k - 1) = (k / n) C(n, k)`. -/
theorem cast_choose_sub_one_eq_div_mul_choose {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((n - 1).choose (k - 1) : ℚ) = k / n * n.choose k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hch : ((n' + 1 : ℕ) : ℚ) * (n'.choose k' : ℚ) =
      ((n' + 1).choose (k' + 1) : ℚ) * ((k' + 1 : ℕ) : ℚ) :=
    mod_cast Nat.add_one_mul_choose_eq n' k'
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, div_mul_eq_mul_div,
    eq_div_iff (by positivity), mul_comm, hch, mul_comm]

open Classical in
/-- If `rᵢ = 0` for `i > m`, `r₀ + ⋯ + r_m = n` and `∑_{i ≤ m} (i - 1) rᵢ = -k` with `k ≥ 1`, then
the number of planted forests on `Fin n` of type `r` is
`C(n - 1, k - 1) (n - k)! / (∏_{i ≤ m} (i!)^{rᵢ}) (n; r₀, …, r_m)`. -/
theorem card_typeCount_eq_choose_mul {r : ℕ →₀ ℕ} {m n k : ℕ} (hm : ∀ i, m < i → r i = 0)
    (hk : 1 ≤ k) (hn : ∑ i ∈ range (m + 1), r i = n)
    (hr : ∑ i ∈ range (m + 1), ((i : ℤ) - 1) * r i = -k) :
    (#{σ : PlantedForest (Fin n) | ∀ i, σ.typeCount i = r i} : ℚ) =
      (n - 1).choose (k - 1) * (n - k).factorial /
        (∏ i ∈ range (m + 1), (i.factorial : ℚ) ^ r i) * Nat.multinomial (range (m + 1)) r := by
  obtain ⟨hfin, hcard⟩ := ncard_setOf_card_fiber_eq (r := ⇑r) hm hn
  set D := hfin.toFinset
  have hmemD : ∀ δ, δ ∈ D ↔ ∀ i, #{v | δ v = i} = r i := fun δ => by simp [D]
  have hcardD : #D = Nat.multinomial (range (m + 1)) r := by
    rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
  have hsum := sum_range_mul_add_eq_of_sum_sub_one_mul_eq (r := ⇑r) hn hr
  have hmaps : ∀ σ ∈ ({σ : PlantedForest (Fin n) | ∀ i, σ.typeCount i = r i} : Finset _),
      σ.numChildren ∈ D := fun σ hσ => (hmemD _).mpr (mem_filter.mp hσ).2
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum,
    sum_congr rfl fun δ hδ => ?_, sum_const, hcardD, nsmul_eq_mul, mul_comm]
  rw [← card_numChildren_eq_of_card_fiber_eq hm hk hsum ((hmemD δ).mp hδ)]
  congr 2
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, rfl⟩ v
    rfl
  · intro h
    have hfun : σ.numChildren = δ := funext h
    refine ⟨fun i => ?_, hfun⟩
    rw [PlantedForest.typeCount, hfun]
    exact (hmemD δ).mp hδ i

open Classical in
/-- Corollary 5.3.5 (p. 30): let `rᵢ = 0` for all `i > m`, `k ≥ 1`, `∑_{i ≤ m} rᵢ = n` and
`∑_{i ≤ m} (i - 1) rᵢ = -k`. Then the number `M(r)` of planted forests on `[n]` of type `r` is
`C(n - 1, k - 1) (n - k)! / ∏_{i ≤ m} (i!)^{rᵢ} · (n; r₀, …, r_m)
= (k / n) C(n, k) (n - k)! / ∏_{i ≤ m} (i!)^{rᵢ} · (n; r₀, …, r_m)`. -/
@[enumerative_combinatorics "cor_5_3_5"]
theorem card_typeCount_eq {r : ℕ →₀ ℕ} {m n k : ℕ}
    (hm : ∀ i, m < i → r i = 0) (hk : 1 ≤ k)
    (hn : ∑ i ∈ range (m + 1), r i = n)
    (hr : ∑ i ∈ range (m + 1), ((i : ℤ) - 1) * r i = -k) :
    (#{σ : PlantedForest (Fin n) | ∀ i, σ.typeCount i = r i} : ℚ) =
        (n - 1).choose (k - 1) * (n - k).factorial /
          (∏ i ∈ range (m + 1), (i.factorial : ℚ) ^ r i) * Nat.multinomial (range (m + 1)) r ∧
      (#{σ : PlantedForest (Fin n) | ∀ i, σ.typeCount i = r i} : ℚ) =
        k / n * n.choose k * (n - k).factorial /
          (∏ i ∈ range (m + 1), (i.factorial : ℚ) ^ r i) * Nat.multinomial (range (m + 1)) r := by
  have h := card_typeCount_eq_choose_mul hm hk hn hr
  have hn₁ : 1 ≤ n := by
    have := sum_range_mul_add_eq_of_sum_sub_one_mul_eq (r := ⇑r) hn hr
    omega
  exact ⟨h, by rw [h, cast_choose_sub_one_eq_div_mul_choose hk hn₁]⟩

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-! ### Witnesses: the hypotheses of these results can hold -/

/-- `k = n = 1`, `δ = 0` satisfies the hypotheses of `card_numChildren_eq`. -/
example : ∑ i : Fin 1, (0 : Fin 1 → ℕ) i + 1 = 1 := by
  simp

/-- `r = (1, 0, 0, …)`, `m = 0`, `n = k = 1` satisfies the hypotheses of `card_typeCount_eq`. -/
example : (∀ i, 0 < i → (Finsupp.single 0 1 : ℕ →₀ ℕ) i = 0) ∧
    ∑ i ∈ range (0 + 1), (Finsupp.single 0 1 : ℕ →₀ ℕ) i = 1 ∧
    ∑ i ∈ range (0 + 1), ((i : ℤ) - 1) * (Finsupp.single 0 1 : ℕ →₀ ℕ) i = -(1 : ℕ) := by
  refine ⟨fun i hi => ?_, by simp, by simp⟩
  simp [hi.ne]

/-- `r = (2, 0, 1, 0, …)`, `m = 2`, `n = 3`, `k = 1` (a root with two leaf children) satisfies
the hypotheses of `card_typeCount_eq` with a nonzero entry of positive index. -/
example : (∀ i, 2 < i → (Finsupp.single 0 2 + Finsupp.single 2 1 : ℕ →₀ ℕ) i = 0) ∧
    ∑ i ∈ range (2 + 1), (Finsupp.single 0 2 + Finsupp.single 2 1 : ℕ →₀ ℕ) i = 3 ∧
    ∑ i ∈ range (2 + 1), ((i : ℤ) - 1) * (Finsupp.single 0 2 + Finsupp.single 2 1 : ℕ →₀ ℕ) i =
      -(1 : ℕ) := by
  refine ⟨fun i hi => ?_, by simp [Finset.sum_range_succ], by simp [Finset.sum_range_succ]⟩
  simp [(show (0 : ℕ) ≠ i by omega), (show (2 : ℕ) ≠ i by omega)]

end EnumerativeCombinatorics
