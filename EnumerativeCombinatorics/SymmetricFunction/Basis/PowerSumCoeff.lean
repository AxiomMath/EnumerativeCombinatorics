/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Coefficients of products of power sums

The coefficient of `x^d` in `p_{a_1} ⋯ p_{a_ℓ}` (all `a_i > 0`) is the number of maps
`f : Fin ℓ → ℕ` with `∑ᵢ a_i e_{f i} = d`, that is, of ways to put the factor `x_{f i}^{a_i}`
of each `p_{a_i}` so that the product is `x^d`. Together with the parts of a partition seen as a
function on `Fin ℓ(λ)`, this is the input to Proposition 7.7.1 of Stanley, *Enumerative
Combinatorics* Vol. 2.

## Main results

* `EnumerativeCombinatorics.psumPartFun_eq_prod`: `p_λ = ∏_{i < ℓ(λ)} p_{λ_{i+1}}`.
* `EnumerativeCombinatorics.coeff_prod_psumFun`: the coefficient of `x^d` in `∏ᵢ p_{a_i}`.
* `EnumerativeCombinatorics.card_sum_single_eq_card`: transporting that count along a bijection
  between `Fin k` and the support of `d`.
* `EnumerativeCombinatorics.sum_le_sum_range_of_antitone`: any `k` values of a decreasing
  sequence sum to at most its first `k` values.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

/-! ### The parts of a partition as a function on `Fin ℓ(λ)` -/

section Parts

variable {n : ℕ} (lam : n.Partition)

/-- Listing the parts `λ_1, …, λ_ℓ` over `Fin ℓ(λ)` gives the parts of `λ` sorted in decreasing
order. -/
theorem ofFn_partitionPart :
    List.ofFn (fun i : Fin lam.parts.card => partitionPart lam i) =
      lam.parts.sort (· ≥ ·) := by
  apply List.ext_getElem
  · simp [Multiset.length_sort]
  · intro i _ h2
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2

/-- The parts `λ_1, …, λ_ℓ` listed over `Fin ℓ(λ)` form the multiset of parts of `λ`. -/
theorem map_univ_partitionPart :
    Multiset.map (fun i : Fin lam.parts.card => partitionPart lam i) univ.val = lam.parts := by
  rw [Fin.univ_val_map, ofFn_partitionPart, Multiset.sort_eq]

/-- Each `λ_{i+1}` with `i < ℓ(λ)` is a part of `λ`. -/
theorem partitionPart_mem_parts (i : Fin lam.parts.card) : partitionPart lam i ∈ lam.parts := by
  have h := Multiset.mem_map_of_mem (fun i : Fin lam.parts.card => partitionPart lam i)
    (Finset.mem_def.mp (mem_univ i))
  rwa [map_univ_partitionPart] at h

/-- Each `λ_{i+1}` with `i < ℓ(λ)` is positive. -/
theorem partitionPart_pos (i : Fin lam.parts.card) : 0 < partitionPart lam i :=
  lam.parts_pos (partitionPart_mem_parts lam i)

/-- `λ_{i+1} = 0` for `i ≥ ℓ(λ)`. -/
theorem partitionPart_eq_zero_of_le {i : ℕ} (h : lam.parts.card ≤ i) : partitionPart lam i = 0 :=
  List.getD_eq_default _ _ (by rwa [Multiset.length_sort])

/-- The parts of a partition `λ` of `n` sum to `n`: `λ_1 + ⋯ + λ_ℓ = n`. -/
theorem sum_univ_partitionPart : ∑ i : Fin lam.parts.card, partitionPart lam i = n := by
  rw [Finset.sum_eq_multiset_sum, map_univ_partitionPart, lam.parts_sum]

/-- The parts of a partition decrease: `λ_1 ≥ λ_2 ≥ ⋯`. -/
theorem partitionPart_antitone : Antitone (partitionPart lam) := by
  intro i j hij
  by_cases hj : j < lam.parts.card
  · rcases hij.lt_or_eq with h | rfl
    · have hs := List.pairwise_iff_getElem.mp (Multiset.pairwise_sort lam.parts (· ≥ ·))
      have hj' : j < (lam.parts.sort (· ≥ ·)).length := by rwa [Multiset.length_sort]
      have hi' : i < (lam.parts.sort (· ≥ ·)).length := lt_trans h hj'
      simp only [partitionPart, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
      exact hs i j hi' hj' h
    · exact le_rfl
  · rw [partitionPart_eq_zero_of_le lam (not_lt.mp hj)]
    exact Nat.zero_le _

variable (R : Type*) [CommRing R]

/-- `p_λ = ∏_{i < ℓ(λ)} p_{λ_{i+1}}`. -/
theorem psumPartFun_eq_prod :
    psumPartFun R lam = ∏ i : Fin lam.parts.card, psumFun R (partitionPart lam i) := by
  conv_lhs => rw [psumPartFun, ← map_univ_partitionPart lam]
  rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

end Parts

/-! ### Coefficients of products of power sums -/

section Coeff

variable (R : Type*) [CommRing R]

/-- The number of elements of `s` on which `g` takes the value `v` is the multiplicity of `v` in
the image multiset of `s` under `g`. -/
theorem card_filter_eq_count {α : Type*} (s : Finset α) (g : α → ℕ) (v : ℕ) :
    (s.filter fun x => g x = v).card = (s.val.map g).count v := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun x _ => eq_comm

/-- The value at `x` of `∑ᵢ a_i e_{f i}` is the sum of the `a_i` over those `i` with `f i = x`. -/
theorem sum_single_apply {ℓ : ℕ} (f a : Fin ℓ → ℕ) (x : ℕ) :
    (∑ i, Finsupp.single (f i) (a i)) x = ∑ i with f i = x, a i := by
  rw [Finsupp.finsetSum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]

/-- For `k ≠ 0`, the coefficient of `x_j^k` in `p_k` is `1`. -/
theorem coeff_single_psumFun {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    coeff (Finsupp.single j k) (psumFun R k) = 1 := by
  rw [coeff_apply]
  simp only [psumFun, hk, if_false]
  rw [if_pos ⟨j, rfl⟩]

/-- For `k ≠ 0`, the coefficient of `x^d` in `p_k` vanishes unless `x^d = x_j^k` for some `j`. -/
theorem coeff_psumFun_eq_zero {k : ℕ} (hk : k ≠ 0) {d : ℕ →₀ ℕ}
    (hd : ¬ ∃ j, d = Finsupp.single j k) : coeff d (psumFun R k) = 0 := by
  rw [coeff_apply]
  simp only [psumFun, hk, if_false]
  rw [if_neg hd]

/-- The coefficient of `x^d` in `p_{a_1} ⋯ p_{a_ℓ}`, all `a_i > 0`, is the number of maps
`f : Fin ℓ → ℕ` with `∑ᵢ a_i e_{f i} = d`. -/
theorem coeff_prod_psumFun {ℓ : ℕ} (a : Fin ℓ → ℕ) (ha : ∀ i, a i ≠ 0) (d : ℕ →₀ ℕ) :
    coeff d (∏ i, psumFun R (a i)) =
      Nat.card {f : Fin ℓ → ℕ // ∑ i, Finsupp.single (f i) (a i) = d} := by
  classical
  rw [coeff_prod]
  have h1 : ∀ l : Fin ℓ →₀ (ℕ →₀ ℕ), (∏ i, coeff (l i) (psumFun R (a i))) =
      if ∀ i ∈ (univ : Finset (Fin ℓ)), ∃ j, l i = Finsupp.single j (a i) then 1 else 0 := by
    intro l
    split_ifs with h
    · refine Finset.prod_eq_one fun i hi => ?_
      obtain ⟨j, hj⟩ := h i hi
      rw [hj, coeff_single_psumFun R (ha i)]
    · obtain ⟨i, hi⟩ : ∃ i, ¬ ∃ j, l i = Finsupp.single j (a i) := by
        by_contra hc
        exact h fun i _ => not_not.mp (not_exists.mp hc i)
      exact Finset.prod_eq_zero (mem_univ i) (coeff_psumFun_eq_zero R (ha i) hi)
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_boole]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun f => ⟨Finsupp.equivFunOnFinite.symm fun i => Finsupp.single (f.1 i) (a i), ?_⟩)
    ⟨?_, ?_⟩)
  · rw [mem_filter, mem_finsuppAntidiag]
    refine ⟨⟨?_, subset_univ _⟩, fun i _ => ⟨f.1 i, by simp⟩⟩
    simpa using f.2
  · intro f g hfg
    apply Subtype.ext
    funext i
    have := congrArg (fun l : Fin ℓ →₀ (ℕ →₀ ℕ) => l i) (congrArg Subtype.val hfg)
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at this
    exact (Finsupp.single_left_inj (ha i)).mp this
  · rintro ⟨l, hl⟩
    rw [mem_filter, mem_finsuppAntidiag] at hl
    choose g hg using fun i => hl.2 i (mem_univ i)
    refine ⟨⟨g, ?_⟩, ?_⟩
    · rw [← hl.1.1]
      exact Finset.sum_congr rfl fun i _ => (hg i).symm
    · apply Subtype.ext
      ext i : 1
      simp [hg i]

/-- The count of `coeff_prod_psumFun` only depends on the nonzero values of `d`: it is
transported along any bijection `e : Fin k ≃ supp d`. -/
theorem card_sum_single_eq_card {ℓ k : ℕ} (a : Fin ℓ → ℕ) (ha : ∀ i, a i ≠ 0) (d : ℕ →₀ ℕ)
    (m : Fin k → ℕ) (e : Fin k ≃ d.support) (he : ∀ j, d (e j) = m j) :
    Nat.card {f : Fin ℓ → ℕ // ∑ i, Finsupp.single (f i) (a i) = d} =
      Nat.card {g : Fin ℓ → Fin k // ∀ j, ∑ i with g i = j, a i = m j} := by
  classical
  have hmem : ∀ f : {f : Fin ℓ → ℕ // ∑ i, Finsupp.single (f i) (a i) = d}, ∀ i,
      f.1 i ∈ d.support := by
    intro f i
    have h : (∑ i', Finsupp.single (f.1 i') (a i')) (f.1 i) ≠ 0 := by
      rw [sum_single_apply]
      exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨i, by simp, Nat.pos_of_ne_zero (ha i)⟩).ne'
    rw [f.2] at h
    exact Finsupp.mem_support_iff.mpr h
  refine Nat.card_congr
    { toFun := fun f => ⟨fun i => e.symm ⟨f.1 i, hmem f i⟩, ?_⟩
      invFun := fun g => ⟨fun i => (e (g.1 i) : ℕ), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro j
    have := congrArg (fun x : ℕ →₀ ℕ => x (e j : ℕ)) f.2
    simp only [sum_single_apply] at this
    rw [← he j, ← this]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp [Equiv.symm_apply_eq, Subtype.ext_iff]
  · ext x
    rw [sum_single_apply]
    by_cases hx : x ∈ d.support
    · obtain ⟨j, rfl⟩ : ∃ j, (e j : ℕ) = x := ⟨e.symm ⟨x, hx⟩, by simp⟩
      rw [he, ← g.2 j]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp [Subtype.coe_injective.eq_iff, e.injective.eq_iff]
    · rw [Finsupp.notMem_support_iff.mp hx]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [mem_filter] at hi
      exact absurd (hi.2 ▸ (e (g.1 i)).2) hx
  · intro f
    ext i
    simp
  · intro g
    ext i
    simp

/-- If some `f` has `∑ᵢ a_i e_{f i} = d` with `∑ a_i = n`, then the nonzero exponents of `d` are
the parts of a partition of `n`. -/
theorem exists_partition_expMultiset {n ℓ : ℕ} (a : Fin ℓ → ℕ) (hsum : ∑ i, a i = n)
    (d : ℕ →₀ ℕ) (f : Fin ℓ → ℕ) (hf : ∑ i, Finsupp.single (f i) (a i) = d) :
    ∃ μ : n.Partition, expMultiset d = μ.parts := by
  refine ⟨⟨expMultiset d, fun {x} hx => ?_, ?_⟩, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
  · change ∑ i ∈ d.support, d i = n
    rw [← hsum, ← hf, ← Finsupp.degree_apply, map_sum]
    simp [Finsupp.degree_single]

/-- If the nonzero exponents of `d` are the parts of `μ`, then a bijection `Fin ℓ(μ) ≃ supp d`
carries the `j`-th part of `μ` to the corresponding exponent of `d`. -/
theorem exists_equiv_support {n : ℕ} (μ : n.Partition) (d : ℕ →₀ ℕ)
    (h : expMultiset d = μ.parts) :
    ∃ e : Fin μ.parts.card ≃ d.support, ∀ j, d (e j) = partitionPart μ j := by
  classical
  have hcard : ∀ v : ℕ, Fintype.card {j : Fin μ.parts.card // partitionPart μ j = v} =
      Fintype.card {x : d.support // d x = v} := by
    intro v
    have hu : Multiset.map (fun x : d.support => d x) (univ : Finset d.support).val =
        d.support.val.map d := by
      rw [Finset.univ_eq_attach, Finset.attach_val]
      exact Multiset.attach_map_val' _ _
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_eq_count, card_filter_eq_count,
      map_univ_partitionPart, hu, ← h, expMultiset]
  let F : ∀ v, {j : Fin μ.parts.card // partitionPart μ j = v} ≃
      {x : d.support // d x = v} := fun v => Fintype.equivOfCardEq (hcard v)
  exact ⟨Equiv.ofFiberEquiv F, fun j => Equiv.ofFiberEquiv_map F j⟩

/-- Any `k` values of a decreasing sequence sum to at most its first `k` values. -/
theorem sum_le_sum_range_of_antitone {u : ℕ → ℕ} (hu : Antitone u) {T : Finset ℕ} {k : ℕ}
    (hT : T.card ≤ k) : ∑ j ∈ T, u j ≤ ∑ j ∈ range k, u j := by
  classical
  have h1 := Finset.sum_sdiff (f := u) (inter_subset_left : T ∩ range k ⊆ T)
  have h2 := Finset.sum_sdiff (f := u) (inter_subset_right : T ∩ range k ⊆ range k)
  have hc : (T \ (T ∩ range k)).card ≤ (range k \ (T ∩ range k)).card := by
    rw [card_sdiff_of_subset inter_subset_left, card_sdiff_of_subset inter_subset_right,
      card_range]
    have := card_le_card (inter_subset_right : T ∩ range k ⊆ range k)
    rw [card_range] at this
    omega
  have h3 : ∑ x ∈ T \ (T ∩ range k), u x ≤ (T \ (T ∩ range k)).card • u k :=
    sum_le_card_nsmul _ _ _ fun x hx => hu (by
      simp only [mem_sdiff, mem_inter, mem_range, not_and, not_lt] at hx
      exact hx.2 hx.1)
  have h4 : (range k \ (T ∩ range k)).card • u k ≤ ∑ x ∈ range k \ (T ∩ range k), u x :=
    card_nsmul_le_sum _ _ _ fun x hx => hu (by
      simp only [mem_sdiff, mem_range] at hx
      exact hx.1.le)
  have h5 : (T \ (T ∩ range k)).card • u k ≤ (range k \ (T ∩ range k)).card • u k := by
    rw [smul_eq_mul, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  omega

end Coeff

end EnumerativeCombinatorics
