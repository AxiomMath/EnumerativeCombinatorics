/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.IncidenceAlgebra.OrderComplex
public import EnumerativeCombinatorics.Poset.Graded
public import EnumerativeCombinatorics.Permutation.DescentBlocks
public import EnumerativeCombinatorics.Poset.JordanHolderSet
public import EnumerativeCombinatorics.FiniteFieldMatrix.SubspaceChains
public import EnumerativeCombinatorics.Poset.RankExamples
public import EnumerativeCombinatorics.PPartition.LinearExtensionPerm

/-!
# Rank selection

Results of Section 3.13 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 335-337: the flag
`f`-vector `α_P(S)` and flag `h`-vector `β_P(S)` of a finite graded poset, the inversion (3.53),
the Möbius function of the rank-selected subposet (3.54), the vanishing of `β_P(S)` off `[n-1]`,
and the combinatorial interpretations of `β_L(S)` for `L = J(P)` (Theorem 3.13.1), `L = B_n`
(Corollary 3.13.2) and `L = B_n(q)` (Theorem 3.13.3), together with the identity (2.20)
`∑_{D(w) ⊆ S} q ^ inv(w) = (n; a₁, a₂ - a₁, …, n - a_k)_q` used in the proof of Theorem 3.13.3.

## Main definitions

* `gaps n S`: the composition `(a₁, a₂ - a₁, …, n - a_k)` of `n` cut out by
  `S = {a₁ < ⋯ < a_k} ⊆ [n - 1]`.

## Main results

* `flagF_eq_sum_flagH`: (3.53), `α_P(S) = ∑_{T ⊆ S} β_P(T)`.
* `flagH_eq_neg_one_pow_mul_mu`: (3.54), `β_P(S) = (-1) ^ (#S - 1) μ_{P̂_S}(0̂, 1̂)`.
* `flagH_lowerSet_eq_card_jordanHolderSet`: Theorem 3.13.1.
* `flagH_finset_eq_betaDes`: Corollary 3.13.2.
* `flagH_submodule_eq_sum`: Theorem 3.13.3.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial IncidenceAlgebra

section SignSums

variable {ι : Type*} [DecidableEq ι]

/-- For `U ⊆ S`, `∑_{V ⊆ S \ U} (-1) ^ #V` is `1` if `U = S` and `0` otherwise. -/
theorem sum_powerset_sdiff_neg_one_pow_card {U S : Finset ι} (hUS : U ⊆ S) :
    ∑ V ∈ (S \ U).powerset, (-1 : ℤ) ^ #V = if U = S then 1 else 0 := by
  rw [sum_powerset_neg_one_pow_card]
  by_cases h : U = S
  · simp [h]
  · rw [if_neg h, if_neg]
    rw [sdiff_eq_empty_iff_subset]
    exact mt hUS.antisymm h

/-- For `U ⊆ S`, `∑_{U ⊆ T ⊆ S} (-1) ^ #(T \ U)` is `1` if `U = S` and `0` otherwise. -/
theorem sum_filter_superset_neg_one_pow_card_sdiff_left {U S : Finset ι} (hUS : U ⊆ S) :
    ∑ T ∈ S.powerset with U ⊆ T, (-1 : ℤ) ^ #(T \ U) = if U = S then 1 else 0 := by
  rw [← sum_powerset_sdiff_neg_one_pow_card hUS]
  refine sum_nbij' (fun T => T \ U) (fun V => V ∪ U) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT ⊢
    exact sdiff_subset_sdiff hT.1 le_rfl
  · intro V hV
    simp only [mem_filter, mem_powerset] at hV ⊢
    exact ⟨union_subset (hV.trans sdiff_subset) hUS, subset_union_right⟩
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT
    exact sdiff_union_of_subset hT.2
  · intro V hV
    simp only [mem_powerset] at hV
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint]
    exact disjoint_of_subset_left hV disjoint_sdiff_self_left
  · exact fun _ _ => rfl

/-- For `U ⊆ S`, `∑_{U ⊆ T ⊆ S} (-1) ^ #(S \ T)` is `1` if `U = S` and `0` otherwise. -/
theorem sum_filter_superset_neg_one_pow_card_sdiff_right {U S : Finset ι} (hUS : U ⊆ S) :
    ∑ T ∈ S.powerset with U ⊆ T, (-1 : ℤ) ^ #(S \ T) = if U = S then 1 else 0 := by
  rw [← sum_filter_superset_neg_one_pow_card_sdiff_left hUS]
  refine sum_nbij' (fun T => S \ T ∪ U) (fun T => S \ T ∪ U) ?_ ?_ ?_ ?_ ?_
  · intro T _
    simp only [mem_filter, mem_powerset]
    exact ⟨union_subset sdiff_subset hUS, subset_union_right⟩
  · intro T _
    simp only [mem_filter, mem_powerset]
    exact ⟨union_subset sdiff_subset hUS, subset_union_right⟩
  all_goals intro T hT
  all_goals simp only [mem_filter, mem_powerset] at hT
  · ext x
    have := @hT.1 x
    have := @hT.2 x
    simp only [mem_union, mem_sdiff]
    tauto
  · ext x
    have := @hT.1 x
    have := @hT.2 x
    simp only [mem_union, mem_sdiff]
    tauto
  · congr 2
    ext x
    have := @hT.2 x
    simp only [mem_union, mem_sdiff]
    tauto

end SignSums

section FlagVectors

variable (α : Type*) [PartialOrder α] [Fintype α]

omit [Fintype α] in
/-- In a finite graded poset the rank is strictly monotone: `s < t` implies `ρ(s) < ρ(t)`. -/
@[enumerative_combinatorics "lem_3_13_p335_rank_strict_mono"]
theorem posetRank_lt_posetRank_of_isGradedOfRank [Finite α] {n : ℕ} (hP : IsGradedOfRank α n)
    {s t : α} (hst : s < t) : posetRank s < posetRank t :=
  (isGradedOfRank_iff.1 hP).2.1.posetRank_strictMono hst

open Classical in
/-- For `P` graded of rank `n` and `S ⊆ [0, n]`, `α_P(S)` is the number of chains of `P` whose
set of ranks is exactly `S`. -/
@[enumerative_combinatorics "lem_3_13_p335_flag_f_rank_image"]
theorem flagF_eq_card_chains {n : ℕ} (hP : IsGradedOfRank α n) {S : Finset ℕ}
    (hS : S ⊆ range (n + 1)) :
    flagF α S = #{c : Finset α | IsChain (· ≤ ·) (c : Set α) ∧ c.image posetRank = S} := by
  have hmem : ∀ c : Finset α, c.image posetRank = S → ∀ x ∈ c, x ∈ rankSelected α S :=
    fun c hc x hx => mem_rankSelected_iff.2 (hc ▸ mem_image_of_mem _ hx)
  let e : {C : Set (rankSelected α S) // IsMaxChain (· ≤ ·) C} ≃
      {c : Finset α // c ∈ ({c : Finset α | IsChain (· ≤ ·) (c : Set α) ∧
        c.image posetRank = S} : Finset (Finset α))} :=
    { toFun := fun C => ⟨C.1.toFinset.map (Function.Embedding.subtype _), by
        obtain ⟨h1, h2⟩ := (rankSel_isMaxChain_iff hP hS C.1).1 C.2
        refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
        · simpa using h1
        · apply Finset.coe_injective
          simpa using h2⟩
      invFun := fun c => ⟨{x | x.1 ∈ c.1}, by
        obtain ⟨-, h1, h2⟩ := mem_filter.1 c.2
        have hv : Subtype.val '' {x : rankSelected α S | x.1 ∈ c.1} = (c.1 : Set α) := by
          ext y
          exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨⟨y, hmem _ h2 y hy⟩, hy, rfl⟩⟩
        refine (rankSel_isMaxChain_iff hP hS _).2 ⟨?_, ?_⟩
        · rwa [hv]
        · rw [hv, ← coe_image, h2]⟩
      left_inv := fun C => by
        ext x
        simp
      right_inv := fun c => by
        ext y
        simp only [mem_map, Set.mem_toFinset, Set.mem_ofPred_eq, Function.Embedding.subtype_apply]
        exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx,
          fun hy => ⟨⟨y, hmem _ (mem_filter.1 c.2).2.2 y hy⟩, hy, rfl⟩⟩ }
  rw [flagF, numMaxChains, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- (3.53): `α_P(S) = ∑_{T ⊆ S} β_P(T)`. -/
@[enumerative_combinatorics "lem_3_13_p335_alpha_sum"]
theorem flagF_eq_sum_flagH (S : Finset ℕ) :
    (flagF α S : ℤ) = ∑ T ∈ S.powerset, flagH α T := by
  simp only [flagH]
  rw [sum_comm' (t' := S.powerset) (s' := fun U => S.powerset.filter (U ⊆ ·))]
  · rw [sum_eq_single_of_mem S (mem_powerset_self S)]
    · simp_rw [← sum_mul]
      rw [sum_filter_superset_neg_one_pow_card_sdiff_left le_rfl, if_pos rfl, one_mul]
    · intro U hU hUS
      rw [← sum_mul, sum_filter_superset_neg_one_pow_card_sdiff_left (mem_powerset.1 hU),
        if_neg hUS, zero_mul]
  · intro T U
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => ⟨h.1.1, h.1.2⟩⟩

open Classical in
/-- The chains of `P_S` are the chains of `P` with all ranks in `S`, so their signed counts
agree. -/
theorem sum_orderComplex_rankSelected (S : Finset ℕ) :
    ∑ F ∈ orderComplex (rankSelected α S), (-1 : ℤ) ^ (#F + 1) =
      ∑ c ∈ univ.filter (fun c : Finset α => IsChain (· ≤ ·) (c : Set α) ∧
        c.image posetRank ⊆ S), (-1 : ℤ) ^ (#c + 1) := by
  refine sum_nbij' (fun F => F.map (Function.Embedding.subtype _))
    (fun c => c.subtype (· ∈ rankSelected α S)) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    simp only [orderComplex, mem_filter, mem_univ, true_and] at hF
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro x hx y hy _
      simp only [coe_map, Function.Embedding.subtype_apply, Set.mem_image, mem_coe] at hx hy
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      exact hF x hx y hy
    · intro r hr
      simp only [mem_image, mem_map, Function.Embedding.subtype_apply] at hr
      obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hr
      exact mem_rankSelected_iff.1 x.2
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only [orderComplex, mem_filter, mem_univ, true_and, mem_subtype]
    intro x hx y hy
    by_cases hxy : x = y
    · exact Or.inl (le_of_eq hxy)
    · exact hc.1 hx hy (fun h => hxy (Subtype.ext h))
  · intro F _
    ext x
    simp
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    refine subtype_map_of_mem fun x hx => ?_
    exact mem_rankSelected_iff.2 (hc.2 (mem_image_of_mem _ hx))
  · intro F _
    simp

omit [Fintype α] in
/-- In a graded poset the rank is injective on a chain. -/
theorem card_image_posetRank_of_isChain [Finite α] {n : ℕ} (hP : IsGradedOfRank α n)
    {c : Finset α} (hc : IsChain (· ≤ ·) (c : Set α)) : #(c.image posetRank) = #c := by
  refine card_image_of_injOn fun x hx y hy hxy => ?_
  by_contra hne
  rcases hc hx hy hne with h | h
  · exact (posetRank_lt_posetRank_of_isGradedOfRank α hP (lt_of_le_of_ne h hne)).ne hxy
  · exact (posetRank_lt_posetRank_of_isGradedOfRank α hP
      (lt_of_le_of_ne h (Ne.symm hne))).ne hxy.symm

/-- (3.54): for `P` graded of rank `n` and `S ⊆ [0, n]`, `β_P(S) = (-1) ^ (#S - 1) μ_S(0̂, 1̂)`,
where `μ_S` is the Möbius function of `P̂_S`. The sign is written `-(-1) ^ #S`, which is
`(-1) ^ (#S - 1)` read in `ℤ` (also for `S = ∅`). -/
@[enumerative_combinatorics "lem_3_13_p335_beta_mu"]
theorem flagH_eq_neg_one_pow_mul_mu [DecidableEq α] {n : ℕ} (hP : IsGradedOfRank α n) {S : Finset ℕ}
    (hS : S ⊆ range (n + 1)) :
    flagH α S = -(-1) ^ #S * mu ℤ (⊥ : Hat (rankSelected α S)) ⊤ := by
  classical
  rw [mu_hat_bot_top_eq_reducedEulerChar, reducedEulerChar, sum_orderComplex_rankSelected]
  set A : Finset (Finset α) :=
    univ.filter fun c : Finset α => IsChain (· ≤ ·) (c : Set α) ∧ c.image posetRank ⊆ S
  rw [← sum_fiberwise_of_maps_to (g := fun c => c.image posetRank) (t := S.powerset)
    (fun c hc => by simpa [A] using (mem_filter.1 hc).2.2)]
  rw [flagH, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hTS := mem_powerset.1 hT
  have hfib : ∀ c ∈ A.filter (fun c => c.image posetRank = T),
      (-1 : ℤ) ^ (#c + 1) = (-1) ^ (#T + 1) := by
    intro c hc
    simp only [A, mem_filter, mem_univ, true_and] at hc
    rw [← hc.2, card_image_posetRank_of_isChain α hP hc.1.1]
  rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul,
    flagF_eq_card_chains α hP (hTS.trans hS)]
  have hcard : #(A.filter fun c => c.image posetRank = T) =
      #{c : Finset α | IsChain (· ≤ ·) (c : Set α) ∧ c.image posetRank = T} := by
    congr 1
    ext c
    simp only [A, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hTS⟩, h2⟩⟩
  rw [hcard]
  have h2 : ((-1 : ℤ) ^ #T) * (-1) ^ #T = 1 := by
    rw [← mul_pow]
    simp
  rw [← card_sdiff_add_card_eq_card hTS, pow_add, pow_succ]
  linear_combination
    (-(-1 : ℤ) ^ #(S \ T) *
      (#{c : Finset α | IsChain (· ≤ ·) (c : Set α) ∧ c.image posetRank = T} : ℤ)) * h2

omit [Fintype α] in
/-- Adjoining to a chain `d` with rank set `S ∩ [n - 1]` those of `0̂, 1̂` whose ranks lie in `S`
gives a chain with rank set `S ∩ [0, n]`. -/
theorem isChain_union_and_image_eq [Finite α] [BoundedOrder α] [DecidableEq α] {n : ℕ}
    (hP : IsGradedOfRank α n) {S : Finset ℕ} {E d : Finset α}
    (hE : ∀ x, x ∈ E ↔ (x = ⊥ ∨ x = ⊤) ∧ posetRank x ∈ S)
    (hch : IsChain (· ≤ ·) (d : Set α)) (himg : d.image posetRank = S ∩ Icc 1 (n - 1)) :
    IsChain (· ≤ ·) ((d ∪ E : Finset α) : Set α) ∧
      (d ∪ E).image posetRank = S ∩ range (n + 1) := by
  have hb : posetRank (⊥ : α) = 0 := rankSel_posetRank_eq_zero_iff.2 rfl
  have ht : posetRank (⊤ : α) = n := (rankSel_posetRank_eq_iff hP).2 rfl
  have hle : ∀ x : α, posetRank x ≤ n := (posetRank_spec_of_isGradedOfRank hP).2.2
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_union, Set.mem_union, mem_coe, hE] at hx hy
    rcases hx with hx | ⟨rfl | rfl, -⟩
    · rcases hy with hy | ⟨rfl | rfl, -⟩
      · exact hch hx hy hxy
      · exact Or.inr bot_le
      · exact Or.inl le_top
    · exact Or.inl bot_le
    · exact Or.inr le_top
  · ext k
    have hk := congrArg (k ∈ ·) himg
    simp only [mem_image, mem_inter, mem_Icc, mem_range, eq_iff_iff, mem_union, hE] at hk ⊢
    constructor
    · rintro ⟨x, hx | ⟨hx, hxS⟩, rfl⟩
      · have := hk.1 ⟨x, hx, rfl⟩
        exact ⟨this.1, by omega⟩
      · exact ⟨hxS, by have := hle x; omega⟩
    · rintro ⟨hkS, hkn⟩
      by_cases hI : 1 ≤ k ∧ k ≤ n - 1
      · obtain ⟨x, hx, rfl⟩ := hk.2 ⟨hkS, hI⟩
        exact ⟨x, Or.inl hx, rfl⟩
      · obtain rfl | rfl : k = 0 ∨ k = n := by omega
        · exact ⟨⊥, Or.inr ⟨Or.inl rfl, hb ▸ hkS⟩, hb⟩
        · exact ⟨⊤, Or.inr ⟨Or.inr rfl, ht ▸ hkS⟩, ht⟩

omit [Fintype α] in
/-- Removing from a chain `c` with rank set `S ∩ [0, n]` its elements of rank `0` or `n` and
adjoining those of `0̂, 1̂` whose ranks lie in `S` gives back `c`. -/
theorem filter_union_eq_of_image_eq [Finite α] [BoundedOrder α] [DecidableEq α] {n : ℕ}
    (hP : IsGradedOfRank α n) {S : Finset ℕ} {E c : Finset α}
    (hE : ∀ x, x ∈ E ↔ (x = ⊥ ∨ x = ⊤) ∧ posetRank x ∈ S)
    (himg : c.image posetRank = S ∩ range (n + 1)) :
    c.filter (fun x => posetRank x ∈ Icc 1 (n - 1)) ∪ E = c := by
  have hb : posetRank (⊥ : α) = 0 := rankSel_posetRank_eq_zero_iff.2 rfl
  have ht : posetRank (⊤ : α) = n := (rankSel_posetRank_eq_iff hP).2 rfl
  have hle : ∀ x : α, posetRank x ≤ n := (posetRank_spec_of_isGradedOfRank hP).2.2
  ext x
  simp only [mem_union, mem_filter, hE]
  constructor
  · rintro (⟨hx, -⟩ | ⟨hx, hxS⟩)
    · exact hx
    · have hxr : posetRank x ∈ c.image posetRank := by
        rw [himg, mem_inter, mem_range]
        exact ⟨hxS, Nat.lt_succ_of_le (hle x)⟩
      obtain ⟨z, hz, hzx⟩ := mem_image.1 hxr
      rcases hx with rfl | rfl
      · rwa [← rankSel_posetRank_eq_zero_iff.1 (hzx.trans hb)]
      · rwa [← (rankSel_posetRank_eq_iff hP).1 (hzx.trans ht)]
  · intro hx
    have hxS : posetRank x ∈ S := (mem_inter.1 (himg ▸ mem_image_of_mem _ hx)).1
    by_cases hI : posetRank x ∈ Icc 1 (n - 1)
    · exact Or.inl ⟨hx, hI⟩
    · exact Or.inr ⟨rankSel_eq_bot_or_eq_top hP hI, hxS⟩

omit [Fintype α] in
/-- Removing from a chain `c` with rank set `S ∩ [0, n]` its elements of rank outside `[n - 1]`
gives a chain with rank set `S ∩ [n - 1]`. -/
theorem isChain_filter_and_image_eq {n : ℕ} {S : Finset ℕ} {c : Finset α}
    (hch : IsChain (· ≤ ·) (c : Set α)) (himg : c.image posetRank = S ∩ range (n + 1)) :
    IsChain (· ≤ ·) ((c.filter fun x => posetRank x ∈ Icc 1 (n - 1) : Finset α) : Set α) ∧
      (c.filter fun x => posetRank x ∈ Icc 1 (n - 1)).image posetRank = S ∩ Icc 1 (n - 1) := by
  refine ⟨hch.mono fun x hx => (mem_filter.1 hx).1, ?_⟩
  ext k
  have hk := congrArg (k ∈ ·) himg
  simp only [mem_image, mem_filter, mem_inter, mem_range, eq_iff_iff] at hk ⊢
  constructor
  · rintro ⟨x, ⟨hx, hI⟩, rfl⟩
    exact ⟨(hk.1 ⟨x, hx, rfl⟩).1, hI⟩
  · rintro ⟨hkS, hkI⟩
    have hkn : k < n + 1 := by rw [mem_Icc] at hkI; omega
    obtain ⟨x, hx, rfl⟩ := hk.2 ⟨hkS, hkn⟩
    exact ⟨x, ⟨hx, hkI⟩, rfl⟩

omit [Fintype α] in
/-- Adjoining to a chain `d` with rank set `S ∩ [n - 1]` those of `0̂, 1̂` whose ranks lie in `S`
and then removing the elements of rank outside `[n - 1]` gives back `d`. -/
theorem union_filter_eq_of_image_eq [Finite α] [BoundedOrder α] [DecidableEq α] {n : ℕ}
    (hP : IsGradedOfRank α n) {S : Finset ℕ} {E d : Finset α}
    (hE : ∀ x, x ∈ E ↔ (x = ⊥ ∨ x = ⊤) ∧ posetRank x ∈ S)
    (himg : d.image posetRank = S ∩ Icc 1 (n - 1)) :
    (d ∪ E).filter (fun x => posetRank x ∈ Icc 1 (n - 1)) = d := by
  have hb : posetRank (⊥ : α) = 0 := rankSel_posetRank_eq_zero_iff.2 rfl
  have ht : posetRank (⊤ : α) = n := (rankSel_posetRank_eq_iff hP).2 rfl
  ext x
  simp only [mem_union, mem_filter, hE]
  constructor
  · rintro ⟨hx | ⟨hx | hx, -⟩, hI⟩
    · exact hx
    · rw [hx, hb, mem_Icc] at hI
      omega
    · rw [hx, ht, mem_Icc] at hI
      omega
  · intro hx
    exact ⟨Or.inl hx, (mem_inter.1 (himg ▸ mem_image_of_mem _ hx)).2⟩

/-- If `P` has a `0̂` and a `1̂` and is graded of rank `n`, then `α_P(S) = α_P(S ∩ [n - 1])`. -/
@[enumerative_combinatorics "lem_3_13_p335_alpha_restrict"]
theorem flagF_inter_Icc [BoundedOrder α] {n : ℕ} (hP : IsGradedOfRank α n) (S : Finset ℕ) :
    flagF α S = flagF α (S ∩ Icc 1 (n - 1)) := by
  classical
  have hT : S ∩ Icc 1 (n - 1) ⊆ range (n + 1) := fun k hk => by
    simp only [mem_inter, mem_Icc, mem_range] at hk ⊢
    omega
  rw [flagF, rankSelected_inter_range hP S, ← flagF, flagF_eq_card_chains α hP inter_subset_right,
    flagF_eq_card_chains α hP hT]
  let E : Finset α := ({⊥, ⊤} : Finset α).filter fun x => posetRank x ∈ S
  have hE : ∀ x, x ∈ E ↔ (x = ⊥ ∨ x = ⊤) ∧ posetRank x ∈ S := fun x => by
    simp [E]
  apply card_nbij' (fun c => c.filter fun x => posetRank x ∈ Icc 1 (n - 1)) (fun d => d ∪ E)
  · intro c hc
    simp only [coe_filter, mem_univ, true_and] at hc ⊢
    exact isChain_filter_and_image_eq α hc.1 hc.2
  · intro d hd
    simp only [coe_filter, mem_univ, true_and] at hd ⊢
    exact isChain_union_and_image_eq α hP hE hd.1 hd.2
  · intro c hc
    simp only [coe_filter, mem_univ, true_and] at hc
    exact filter_union_eq_of_image_eq α hP hE hc.2
  · intro d hd
    simp only [coe_filter, mem_univ, true_and] at hd
    exact union_filter_eq_of_image_eq α hP hE hd.2

/-- If `P` has a `0̂` and a `1̂` and is graded of rank `n`, then `β_P(S) = 0` unless
`S ⊆ [n - 1]`. -/
@[enumerative_combinatorics "lem_3_13_p335_beta_zero"]
theorem flagH_eq_zero_of_not_subset [BoundedOrder α] {n : ℕ} (hP : IsGradedOfRank α n)
    {S : Finset ℕ} (hS : ¬ S ⊆ Icc 1 (n - 1)) :
    flagH α S = 0 := by
  classical
  obtain ⟨s, hsS, hsI⟩ := not_subset.1 hS
  have hs : s ∉ S.erase s := notMem_erase s S
  rw [flagH, ← insert_erase hsS, sum_powerset_insert hs, ← sum_add_distrib]
  refine sum_eq_zero fun T hT => ?_
  have hsT : s ∉ T := fun h => hs (mem_powerset.1 hT h)
  rw [flagF_inter_Icc α hP (insert s T), insert_inter_of_notMem hsI, ← flagF_inter_Icc α hP,
    insert_sdiff_insert, sdiff_insert_of_notMem hs, insert_sdiff_of_notMem _ hsT,
    card_insert_of_notMem fun h => hs (mem_sdiff.1 h).1, pow_succ]
  ring

/-- The inversion (3.53) determines `β_P`: if `α_P(T) = ∑_{U ⊆ T} γ(U)` for every `T ⊆ S`, then
`γ(S) = β_P(S)`. -/
@[enumerative_combinatorics "lem_3_13_p336_gamma_eq_beta"]
theorem eq_flagH_of_flagF_eq_sum {S : Finset ℕ} (γ : Finset ℕ → ℤ)
    (h : ∀ T ⊆ S, (flagF α T : ℤ) = ∑ U ∈ T.powerset, γ U) :
    γ S = flagH α S := by
  have hsum : flagH α S = ∑ T ∈ S.powerset, (-1) ^ #(S \ T) * ∑ U ∈ T.powerset, γ U :=
    sum_congr rfl fun T hT => by rw [h T (mem_powerset.1 hT)]
  rw [hsum]
  simp_rw [mul_sum]
  rw [sum_comm' (t' := S.powerset) (s' := fun U => S.powerset.filter (U ⊆ ·))]
  · rw [sum_eq_single_of_mem S (mem_powerset_self S)]
    · simp_rw [← sum_mul]
      rw [sum_filter_superset_neg_one_pow_card_sdiff_right le_rfl, if_pos rfl, one_mul]
    · intro U hU hUS
      rw [← sum_mul, sum_filter_superset_neg_one_pow_card_sdiff_right (mem_powerset.1 hU),
        if_neg hUS, zero_mul]
  · intro T U
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => ⟨h.1.1, h.1.2⟩⟩

end FlagVectors

section JordanHolder

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

/-- The Jordan-Hölder set `L(P, ω)` has `e(P)` elements, for any labeling `ω`. -/
@[enumerative_combinatorics "lem_3_13_p336_card_jordan_holder"]
theorem card_jordanHolderSet (ω : α ≃ Fin (Fintype.card α)) :
    #(jordanHolderSet ω) = numLinearExtensions α :=
  have h := bijOn_linearExtensions_jordanHolderSet ω
  (card_nbij _ (fun _ hw => h.mapsTo hw) h.injOn h.surjOn).symm

omit [DecidableEq α] in
open Classical in
/-- Theorem 3.13.1: for `L = J(P)` with `#P = n`, a natural labeling `ω` of `P` and
`S ⊆ [n - 1]`, `β_L(S)` is the number of `w ∈ L(P, ω)` with descent set `S`. -/
@[enumerative_combinatorics "thm_3_13_1"]
theorem flagH_lowerSet_eq_card_jordanHolderSet {n : ℕ} (ω : α ≃ Fin n)
    (hω : IsNaturalLabeling ω) {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    flagH (LowerSet α) S =
      #((jordanHolderSet ω).filter fun w : Equiv.Perm (Fin n) => descentSet ⇑w = S) := by
  refine (eq_flagH_of_flagF_eq_sum (LowerSet α)
    (fun U => (#((jordanHolderSet ω).filter fun w : Equiv.Perm (Fin n) =>
      descentSet ⇑w = U) : ℤ))
    fun T hT => ?_).symm
  have hT' : T ⊆ Icc 1 (n - 1) := hT.trans hS
  have hcard : Nat.card α = n := (Nat.card_congr ω).trans (Nat.card_fin n)
  have hrange : T ⊆ range (n + 1) := fun t ht => by
    have := hT' ht
    simp only [mem_Icc, mem_range] at this ⊢
    omega
  rw [flagF_eq_card_chains (LowerSet α) (isGradedOfRank_lowerSet hcard) hrange]
  rw [card_chains_lowerSet_eq_card_jordanHolderSet ω hω hT']
  have hmaps : Set.MapsTo (fun w : Equiv.Perm (Fin n) => descentSet ⇑w)
      ↑((jordanHolderSet ω).filter fun w : Equiv.Perm (Fin n) => descentSet ⇑w ⊆ T)
      ↑T.powerset := fun w hw => by
    rw [mem_coe, mem_filter] at hw
    exact mem_coe.2 (mem_powerset.2 hw.2)
  convert congrArg (Nat.cast : ℕ → ℤ) (card_eq_sum_card_fiberwise hmaps) using 1
  · congr
  rw [Nat.cast_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [filter_filter]
  refine congrArg (fun s : Finset (Equiv.Perm (Fin n)) => ((#s : ℕ) : ℤ))
    (filter_congr fun w _ => ⟨fun h => ⟨h ▸ mem_powerset.1 hU, h⟩, fun h => h.2⟩)

end JordanHolder

/-- Corollary 3.13.2: for `L = B_n` and `S ⊆ [n - 1]`, `β_L(S) = β_n(S)`, the number of
permutations of `[n]` with descent set `S`. -/
@[enumerative_combinatorics "cor_3_13_2"]
theorem flagH_finset_eq_betaDes {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    flagH (Finset (Fin n)) S = betaDes n S := by
  classical
  have hrank : (posetRank : Finset (Fin n) → ℕ) = card := funext posetRank_finset
  have hF (T : Finset ℕ) (hT : T ⊆ S) :
      (flagF (Finset (Fin n)) T : ℤ) = ∑ U ∈ T.powerset, (betaDes n U : ℤ) := by
    have hT' : T ⊆ Icc 1 (n - 1) := hT.trans hS
    have hTr : T ⊆ range (n + 1) := fun t ht => by
      have := mem_Icc.mp (hT' ht)
      exact mem_range.mpr (by omega)
    rw [← Nat.cast_sum, ← alphaDes_eq_sum_betaDes, alphaDes_eq_card_blockWords hT',
      flagF_eq_card_chains _ (isGradedOfRank_finset n) hTr, hrank]
    exact congrArg _ (card_chains_eq_card_blockWords (S := T))
  exact (eq_flagH_of_flagF_eq_sum (Finset (Fin n)) (fun U => (betaDes n U : ℤ)) hF).symm

section Subspaces

/-- The composition `(a₁, a₂ - a₁, …, a_k - a_{k-1}, n - a_k)` of `n` determined by
`S = {a₁ < a₂ < ⋯ < a_k}`: entry `i` is `a_{i+1} - a_i`, with `a₀ = 0` and `a_{k+1} = n`. -/
@[enumerative_combinatorics "def_3_13_p337_gaps"]
def gaps (n : ℕ) (S : Finset ℕ) : Fin (#S + 1) → ℕ := fun i =>
  let a : ℕ → ℕ := fun j => if h : j < #S then S.orderEmbOfFin rfl ⟨j, h⟩ else n
  a i - if i.val = 0 then 0 else a (i.val - 1)

/-- A word in `blockWords n S` has letter counts `gaps n S`. -/
theorem gaps_eq_card_filter_of_mem_blockWords {n : ℕ} {S : Finset ℕ}
    {g : Fin n → Fin (#S + 1)} (hg : g ∈ blockWords n S) (a : Fin (#S + 1)) :
    #{x | g x = a} = gaps n S a := by
  have hcum (t : ℕ) (ht : t ≤ #S) : #{x | (g x).val ≤ t} =
      if h : t < #S then S.orderEmbOfFin rfl ⟨t, h⟩ else n := by
    split_ifs with h
    · exact (mem_filter.mp hg).2 ⟨t, h⟩
    · rw [filter_true_of_mem fun x _ => by have := (g x).isLt; omega]
      simp
  rw [card_filter_eq_card_filter_le_sub, gaps]
  dsimp only
  rw [hcum a.val (by omega)]
  by_cases h0 : a.val = 0
  · simp only [h0, if_true]
  · simp only [h0, if_false]
    rw [hcum (a.val - 1) (by omega)]

/-- A word with letter counts `gaps n S` lies in `blockWords n S`. -/
theorem mem_blockWords_of_card_filter_eq_gaps {n : ℕ} {S : Finset ℕ} {g : Fin n → Fin (#S + 1)}
    (hg : ∀ a, #{x | g x = a} = gaps n S a) : g ∈ blockWords n S := by
  refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
  obtain ⟨t, ht⟩ := j
  induction t with
  | zero =>
    have h0 := hg ⟨0, by omega⟩
    rw [card_filter_eq_card_filter_le_sub] at h0
    simpa only [gaps, if_true, dif_pos ht, Nat.sub_zero] using h0
  | succ t ih =>
    have h1 := hg ⟨t + 1, by omega⟩
    rw [card_filter_eq_card_filter_le_sub] at h1
    simp only [gaps, Nat.add_one_ne_zero, if_false, dif_pos ht, Nat.add_sub_cancel,
      dif_pos (show t < #S by omega)] at h1
    have hih := ih (by omega)
    simp only at hih
    rw [hih] at h1
    have hmono : S.orderEmbOfFin rfl ⟨t, by omega⟩ < S.orderEmbOfFin rfl ⟨t + 1, ht⟩ :=
      (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))
    have hle : #{x | (g x).val ≤ t} ≤ #{x | (g x).val ≤ t + 1} :=
      card_le_card fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        omega
    simp only
    omega

/-- The increasing enumeration of `insert s S'`, `S' < s`: that of `S'`, followed by `s`. -/
theorem gaps_orderEmbOfFin_insert {s : ℕ} {S' : Finset ℕ} (hS' : ∀ x ∈ S', x < s) (j : ℕ)
    (hj : j < #(insert s S')) :
    (insert s S').orderEmbOfFin rfl ⟨j, hj⟩ =
      if h : j < #S' then S'.orderEmbOfFin rfl ⟨j, h⟩ else s := by
  have hcard : #(insert s S') = #S' + 1 := card_insert_of_notMem fun h => (hS' s h).false
  let f : Fin #(insert s S') → ℕ := fun i =>
    if h : i.val < #S' then S'.orderEmbOfFin rfl ⟨i, h⟩ else s
  have hf := Finset.orderEmbOfFin_unique (s := insert s S') rfl (f := f) ?_ ?_
  · exact (congrFun hf ⟨j, hj⟩).symm
  · intro i
    simp only [f]
    split_ifs
    · exact mem_insert_of_mem (orderEmbOfFin_mem _ _ _)
    · exact mem_insert_self _ _
  · intro a b hab
    have hb := b.2
    have hab' : a.val < b.val := hab
    simp only [f]
    split_ifs with h1 h2 h2
    · exact (S'.orderEmbOfFin rfl).strictMono (show (⟨a, h1⟩ : Fin #S') < ⟨b, h2⟩ from hab')
    · exact hS' _ (orderEmbOfFin_mem _ _ _)
    · omega
    · omega

/-- The partial sums underlying `gaps n (insert s S')` and `gaps s S'` agree up to `#S'`. -/
theorem gaps_partialSum_insert {n s : ℕ} {S' : Finset ℕ} (hS' : ∀ x ∈ S', x < s) {j : ℕ}
    (hj : j ≤ #S') :
    (if h : j < #(insert s S') then (insert s S').orderEmbOfFin rfl ⟨j, h⟩ else n) =
      if h : j < #S' then S'.orderEmbOfFin rfl ⟨j, h⟩ else s := by
  have hcard : #(insert s S') = #S' + 1 := card_insert_of_notMem fun h => (hS' s h).false
  rw [dif_pos (by omega), gaps_orderEmbOfFin_insert hS']

/-- All but the last entry of `gaps n (insert s S')`, `S' < s`, form `gaps s S'`. -/
theorem gaps_insert_castSucc {n s : ℕ} {S' : Finset ℕ} (hS' : ∀ x ∈ S', x < s)
    (hcard : #(insert s S') = #S' + 1) (i : Fin #(insert s S')) :
    gaps n (insert s S') i.castSucc = gaps s S' (Fin.cast hcard i) := by
  have hi := i.2
  simp only [gaps, Fin.val_castSucc, Fin.val_cast]
  rw [gaps_partialSum_insert hS' (j := i) (by omega),
    gaps_partialSum_insert hS' (j := i - 1) (by omega)]

/-- The last entry of `gaps n (insert s S')`, `S' < s`, is `n - s`. -/
theorem gaps_insert_last {n s : ℕ} {S' : Finset ℕ} (hS' : ∀ x ∈ S', x < s) :
    gaps n (insert s S') (Fin.last _) = n - s := by
  have hcard : #(insert s S') = #S' + 1 := card_insert_of_notMem fun h => (hS' s h).false
  simp only [gaps, Fin.val_last, lt_irrefl, dite_false]
  rw [if_neg (by omega), gaps_partialSum_insert hS' (j := #(insert s S') - 1) (by omega),
    dif_neg (by omega)]

/-- `gaps n ∅ = (n)`. -/
theorem gaps_empty_apply (n : ℕ) (i : Fin (#(∅ : Finset ℕ) + 1)) : gaps n ∅ i = n := by
  have hi := i.2
  simp only [card_empty] at hi
  simp [gaps, show i.val = 0 by omega]

/-- The entries of `gaps n S` sum to `n`, for `S ⊆ [0, n]`. -/
theorem sum_gaps_of_forall_le {n : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ n) :
    ∑ i, gaps n S i = n := by
  induction S using Finset.induction_on_max generalizing n with
  | empty =>
    rw [Fin.sum_univ_succ, gaps_empty_apply, Finset.sum_eq_zero fun i _ => absurd i.2 (by simp),
      add_zero]
  | insert s S' hS' ih =>
    have hcard : #(insert s S') = #S' + 1 := card_insert_of_notMem fun h => (hS' s h).false
    have hs : s ≤ n := hS s (mem_insert_self _ _)
    rw [Fin.sum_univ_castSucc, gaps_insert_last hS',
      Fintype.sum_equiv (finCongr hcard) _ _ fun i => gaps_insert_castSucc hS' hcard i,
      ih fun x hx => (hS' x hx).le]
    omega

/-- The parts of `gaps n S` add up to `n`. -/
theorem sum_gaps {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) : ∑ a, gaps n S a = n :=
  sum_gaps_of_forall_le fun x hx => by have := mem_Icc.1 (hS hx); omega

/-- (2.20): for `S = {a₁ < ⋯ < a_k} ⊆ [n - 1]`,
`∑_{w ∈ S_n, D(w) ⊆ S} q ^ inv(w) = (n; a₁, a₂ - a₁, …, n - a_k)_q`. -/
@[enumerative_combinatorics "lem_3_13_p337_inv_descent_qmultinomial"]
theorem sum_descentSet_subset_X_pow_numInversions (R : Type*) [CommSemiring R] {n : ℕ}
    {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => descentSet ⇑w ⊆ S),
        (X : R[X]) ^ numInversions ⇑w =
      qMultinomial R (gaps n S) := by
  have hN := sum_gaps hS
  rw [sum_filter_descentSet_subset_eq_sum_blockWords hS fun k => (X : R[X]) ^ k,
    ← sum_wordsOf_X_pow_numInversions R (gaps n S)]
  refine sum_bij (fun g _ => g ∘ Fin.cast hN) (fun g hg => ?_) (fun g _ g' _ h => ?_)
    (fun f hf => ?_) (fun g _ => ?_)
  · simp only [wordsOf, mem_filter, mem_univ, true_and]
    intro a
    rw [← gaps_eq_card_filter_of_mem_blockWords hg a]
    exact card_nbij' (Fin.cast hN) (Fin.cast hN.symm) (fun x hx => by simpa using hx)
      (fun i hi => by simpa using hi) (fun x _ => by simp) (fun i _ => by simp)
  · funext y
    simpa using congrFun h (Fin.cast hN.symm y)
  · simp only [wordsOf, mem_filter, mem_univ, true_and] at hf
    refine ⟨f ∘ Fin.cast hN.symm, mem_blockWords_of_card_filter_eq_gaps fun a => ?_, ?_⟩
    · rw [← hf a]
      exact card_nbij' (Fin.cast hN.symm) (Fin.cast hN) (fun x hx => by simpa using hx)
        (fun i hi => by simpa using hi) (fun x _ => by simp) (fun i _ => by simp)
    · funext x
      simp
  · exact congrArg _ (stat_comp_finCast numInversions hN g).symm

variable (F : Type*) [Field F] [Fintype F]

/-- The q-multinomial coefficient of `gaps n (insert s S')`, `S' < s ≤ n`, is
`(n s)` times that of `gaps s S'`. -/
theorem qMultinomial_gaps_insert {n s : ℕ} {S' : Finset ℕ} (hS' : ∀ x ∈ S', x < s)
    (hs : s ≤ n) :
    qMultinomial ℕ (gaps n (insert s S')) = qBinom ℕ n s * qMultinomial ℕ (gaps s S') := by
  have hcard : #(insert s S') = #S' + 1 := card_insert_of_notMem fun h => (hS' s h).false
  have hinit : qMultinomial ℕ (Fin.init (gaps n (insert s S'))) = qMultinomial ℕ (gaps s S') := by
    rw [← qMultinomial_comp_cast ℕ hcard (gaps s S')]
    exact congrArg _ (funext fun i => gaps_insert_castSucc hS' hcard i)
  have hsum : ∑ i, Fin.init (gaps n (insert s S')) i = s := by
    simp only [Fin.init]
    rw [Fintype.sum_equiv (finCongr hcard) _ _ fun i => gaps_insert_castSucc hS' hcard i,
      sum_gaps_of_forall_le fun x hx => (hS' x hx).le]
  have hall : ∀ x ∈ insert s S', x ≤ n := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hs
    · exact ((hS' x hx).trans_le hs).le
  rw [qMultinomial_nat_eq_qBinom_mul_init, hinit, hsum, sum_gaps_of_forall_le hall]

/-- The number of chains of subspaces of `Fᵐ` with set of dimensions `S ⊆ [0, m]` is
`(m; a₁, a₂ - a₁, …, m - a_k)` at `q = #F`. -/
theorem subspaceFlag_card_chains_eq_qMultinomial (S : Finset ℕ) :
    ∀ m : ℕ, (∀ x ∈ S, x ≤ m) →
      Nat.card {c : Finset (Submodule F (Fin m → F)) //
        IsChain (· ≤ ·) (c : Set (Submodule F (Fin m → F))) ∧
          c.image (fun W : Submodule F (Fin m → F) => Module.finrank F W) = S} =
        (qMultinomial ℕ (gaps m S)).eval (Fintype.card F) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro m _
    have h1 : 1 = #(∅ : Finset ℕ) + 1 := by simp
    rw [subspaceFlag_card_chains_empty, ← qMultinomial_comp_cast ℕ h1,
      show (fun i : Fin 1 => gaps m ∅ (Fin.cast h1 i)) = fun _ => m from
        funext fun i => gaps_empty_apply m _]
    simp [qMultinomial]
  | insert s S' hS' ih =>
    intro m hm
    have hs : s ≤ m := hm s (mem_insert_self _ _)
    rw [subspaceFlag_card_chains_insert F hS', card_finrank_eq_qBinom_eval,
      ih s fun x hx => (hS' x hx).le, qMultinomial_gaps_insert hS' hs, eval_mul]

open Classical in
/-- For `L = B_n(q)` and `S = {a₁ < ⋯ < a_k} ⊆ [n - 1]`,
`α_L(S) = (n a₁)(n - a₁ a₂ - a₁) ⋯ (n - a_k n - a_k) = (n; a₁, a₂ - a₁, …, n - a_k)_q`,
`q = #F`. -/
@[enumerative_combinatorics "lem_3_13_p337_alpha_subspaces"]
theorem flagF_submodule_eq_qMultinomial_eval {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Icc 1 (n - 1)) :
    flagF (Submodule F (Fin n → F)) S = (qMultinomial ℕ (gaps n S)).eval (Fintype.card F) := by
  have hS' : ∀ x ∈ S, x ≤ n := fun x hx => by
    have := mem_Icc.1 (hS hx)
    omega
  rw [flagF_eq_card_chains _ (isGradedOfRank_submodule F n)
      (fun x hx => mem_range.2 (Nat.lt_succ_of_le (hS' x hx))),
    ← subspaceFlag_card_chains_eq_qMultinomial F S n hS', Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  refine filter_congr fun c _ => ?_
  rw [show (posetRank : Submodule F (Fin n → F) → ℕ) =
      fun W : Submodule F (Fin n → F) => Module.finrank F W from funext posetRank_submodule]

open Classical in
/-- Theorem 3.13.3: for `L = B_n(q)`, `q = #F`, and `S ⊆ [n - 1]`,
`β_L(S) = ∑ q ^ inv(w)` over the permutations `w ∈ S_n` with descent set `S`. -/
@[enumerative_combinatorics "thm_3_13_3"]
theorem flagH_submodule_eq_sum {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    flagH (Submodule F (Fin n → F)) S =
      ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => descentSet ⇑w = S),
        (Fintype.card F : ℤ) ^ numInversions ⇑w := by
  symm
  refine eq_flagH_of_flagF_eq_sum _ (fun U => ∑ w ∈ univ.filter
    (fun w : Equiv.Perm (Fin n) => descentSet ⇑w = U), (Fintype.card F : ℤ) ^ numInversions ⇑w)
    fun T hT => ?_
  have hT' : T ⊆ Icc 1 (n - 1) := hT.trans hS
  rw [flagF_submodule_eq_qMultinomial_eval F hT',
    ← sum_descentSet_subset_X_pow_numInversions ℕ hT', eval_finsetSum, Nat.cast_sum,
    ← sum_fiberwise_of_maps_to (s := univ.filter fun w : Equiv.Perm (Fin n) => descentSet ⇑w ⊆ T)
      (t := T.powerset) (g := fun w => descentSet ⇑w)
      fun w hw => mem_powerset.2 (mem_filter.1 hw).2]
  refine sum_congr rfl fun U hU => ?_
  rw [filter_filter]
  refine sum_congr (filter_congr fun w _ => ?_) fun w _ => ?_
  · exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_powerset.1 hU, h⟩⟩
  · simp

end Subspaces

end EnumerativeCombinatorics
