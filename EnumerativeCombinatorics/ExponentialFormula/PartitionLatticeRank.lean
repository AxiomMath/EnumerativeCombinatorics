/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.ExponentialFormula.ExponentialStructure
public import EnumerativeCombinatorics.Poset.RankExamples

/-!
# Ranks in products of posets and the single-block count

Ranks in a finite product of finite posets, the rank-one partitions below a partition, and the
single-block count `N_k` of a product of partition lattices (Stanley, *Enumerative
Combinatorics* Vol. 2, p. 45).

The rank-one partitions of `Π_b` are the partitions `blockPartition S` with one two-element block
`S` and singletons elsewhere, and such a partition lies below `σ` iff `S` lies in a block of `σ`.
In `Π_{b₁} × ⋯ × Π_{b_m}`, an element `x` has rank `∑ (#B - 1)` and lies above
`∑ C(#B, 2)` rank-one elements, both sums over all blocks `B` of all coordinates of `x`; the two
conditions defining `N_k` force a single block of size `k` with singletons elsewhere.

## Main definitions

* `blockPartition S`: the partition with the block `S` and singletons outside `S`.

## Main results

* `posetRank_pi`: `ρ(x) = ∑ⱼ ρ(xⱼ)` in a finite product of finite posets.
* `card_le_posetRank_eq_one_setPartitionLattice`: `#{τ ≤ σ | ρ(τ) = 1} = ∑_{B ∈ σ} C(#B, 2)`.
* `singleBlockCount_pi_setPartitionLattice`: `N_k(Π_{b₁} × ⋯ × Π_{b_m}) = ∑ⱼ C(bⱼ, k)`.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][stanley1999], Section 5.5.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- Lemma (p. 45): the rank of `x` in a finite product of finite posets is the sum of the ranks
of its coordinates. -/
@[enumerative_combinatorics "lem_5_5_p45_rank_pi"]
theorem posetRank_pi {m : ℕ} {P : Fin m → Type*} [∀ j, PartialOrder (P j)] [∀ j, Finite (P j)]
    (x : ∀ j, P j) : posetRank x = ∑ j, posetRank (x j) := by
  induction m with
  | zero =>
    have : IsMin x := fun y _ => le_of_eq (Subsingleton.elim x y)
    simp [posetRank_eq_zero_of_isMin this]
  | succ m ih =>
    rw [← posetRank_orderIso (Fin.consOrderIso P).symm x]
    have hx : (Fin.consOrderIso P).symm x = (x 0, Fin.tail x) := by
      apply (Fin.consOrderIso P).injective
      simp only [OrderIso.apply_symm_apply]
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]
    rw [hx, posetRank_prod, ih, Fin.sum_univ_succ]
    rfl

/-! ### Sums of natural numbers with one nonzero term -/

/-- If a sum of natural numbers is `1`, exactly one term is `1` and the others vanish. -/
theorem exists_eq_one_of_sum_eq_one {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, f i = 1 ∧ ∀ j ∈ s, j ≠ i → f j = 0 := by
  classical
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
  rw [← add_sum_erase s f hi] at h
  refine ⟨i, hi, by omega, fun j hj hji => ?_⟩
  have : ∑ k ∈ s.erase i, f k = 0 := by omega
  exact (sum_eq_zero_iff.1 this) j (mem_erase.2 ⟨hji, hj⟩)

/-- `C(a + c + 1, 2) = C(a + 1, 2) + C(c + 1, 2) + a c`. -/
theorem choose_two_add_add_one (a c : ℕ) :
    (a + c + 1).choose 2 = (a + 1).choose 2 + (c + 1).choose 2 + a * c := by
  have h : ∀ n, (n + 1).choose 2 = n.choose 2 + n := fun n => by
    simpa [add_comm] using Nat.choose_succ_succ n 1
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show a + (c + 1) + 1 = (a + c + 1) + 1 by ring, h, ih, h (c + 1)]
    ring

/-- `∑ C(fᵢ + 1, 2) ≤ C(∑ fᵢ + 1, 2)`. -/
theorem sum_choose_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i + 1).choose 2 ≤ (∑ i ∈ s, f i + 1).choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, choose_two_add_add_one]
    exact (Nat.add_le_add_left ih _).trans (Nat.le_add_right _ _)

/-- If `∑ fᵢ = k - 1` and `∑ C(fᵢ + 1, 2) = C(k, 2)` with `k ≥ 2`, then one term is `k - 1` and
the others vanish. -/
theorem exists_eq_of_sum_eq_of_sum_choose_two_eq {ι : Type*} {s : Finset ι} {f : ι → ℕ} {k : ℕ}
    (hk : 2 ≤ k) (h₁ : ∑ i ∈ s, f i = k - 1) (h₂ : ∑ i ∈ s, (f i + 1).choose 2 = k.choose 2) :
    ∃ i ∈ s, f i = k - 1 ∧ ∀ j ∈ s, j ≠ i → f j = 0 := by
  classical
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (h₁ ▸ (by omega : k - 1 ≠ 0))
  have hsum : f i + ∑ j ∈ s.erase i, f j = k - 1 := (add_sum_erase s f hi).trans h₁
  have hle := sum_choose_two_le (s.erase i) f
  rw [← add_sum_erase s _ hi, show k = f i + ∑ j ∈ s.erase i, f j + 1 by omega,
    choose_two_add_add_one] at h₂
  have hr : f i * ∑ j ∈ s.erase i, f j = 0 := by
    apply Nat.eq_zero_of_le_zero
    linarith
  have hr0 : ∑ j ∈ s.erase i, f j = 0 := (mul_eq_zero.1 hr).resolve_left hne
  refine ⟨i, hi, by omega, fun j hj hji => (sum_eq_zero_iff.1 hr0) j (mem_erase.2 ⟨hji, hj⟩)⟩

/-! ### Partitions with one prescribed block -/

/-- In `Π_n`, `ρ(τ) = ∑_{B ∈ τ} (#B - 1)`. -/
theorem posetRank_finpartition_eq_sum {n : ℕ} (τ : Finpartition (univ : Finset (Fin n))) :
    posetRank τ = ∑ B ∈ τ.parts, (#B - 1) := by
  rw [posetRank_finpartition]
  have h₁ := τ.sum_card_parts
  rw [card_univ, Fintype.card_fin] at h₁
  have h₂ : ∑ B ∈ τ.parts, (#B - 1) + #τ.parts = ∑ B ∈ τ.parts, #B := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun B hB => Nat.sub_add_cancel (card_pos.2 (τ.nonempty_of_mem_parts hB))
  omega

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The partition of `α` whose blocks are `S` and the singletons outside `S` (the discrete
partition if `S = ∅`). -/
noncomputable def blockPartition (S : Finset α) : Finpartition (univ : Finset α) :=
  if hS : S.Nonempty then
    (⊥ : Finpartition (univ \ S)).extend hS.ne_empty sdiff_disjoint
      (sdiff_sup_cancel (subset_univ S))
  else ⊥

/-- For nonempty `S`, the blocks of `blockPartition S` are `S` and the singletons `{w}` with
`w ∉ S`. -/
theorem parts_blockPartition {S : Finset α} (hS : S.Nonempty) :
    (blockPartition S).parts = insert S ((univ \ S).map ⟨singleton, singleton_injective⟩) := by
  simp [blockPartition, hS, Finpartition.extend_parts, Finpartition.parts_bot]

/-- For nonempty `S`, `B` is a block of `blockPartition S` iff `B = S` or `B = {w}` for some
`w ∉ S`. -/
theorem mem_parts_blockPartition {S B : Finset α} (hS : S.Nonempty) :
    B ∈ (blockPartition S).parts ↔ B = S ∨ ∃ w ∉ S, {w} = B := by
  rw [parts_blockPartition hS]
  simp

/-- A set with at least two elements is not of the form `{w}` for any `w ∈ T`. -/
theorem notMem_map_singleton_of_two_le {β : Type*} {S : Finset β} (hS : 2 ≤ #S) (T : Finset β) :
    S ∉ T.map ⟨singleton, singleton_injective⟩ := by
  simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  rintro w - rfl
  simp at hS

/-- If `#S ≥ 2`, then `blockPartition S` has rank `#S - 1` in `Π_n`. -/
theorem posetRank_blockPartition {n : ℕ} {S : Finset (Fin n)} (hS : 2 ≤ #S) :
    posetRank (blockPartition S) = #S - 1 := by
  rw [posetRank_finpartition_eq_sum, parts_blockPartition (card_pos.1 (by omega)),
    sum_insert (notMem_map_singleton_of_two_le hS _), sum_map]
  simp

/-- If `#S ≥ 2`, then `∑_{B ∈ blockPartition S} C(#B, 2) = C(#S, 2)`. -/
theorem sum_choose_two_blockPartition {S : Finset α} (hS : 2 ≤ #S) :
    ∑ B ∈ (blockPartition S).parts, (#B).choose 2 = (#S).choose 2 := by
  rw [parts_blockPartition (card_pos.1 (by omega)),
    sum_insert (notMem_map_singleton_of_two_le hS _), sum_map]
  simp

/-- `blockPartition` is injective on the sets with at least two elements. -/
theorem blockPartition_injOn :
    Set.InjOn (blockPartition (α := α)) {S | 2 ≤ #S} := by
  intro S hS S' hS' h
  have hmem : S ∈ (blockPartition S').parts :=
    h ▸ (mem_parts_blockPartition (card_pos.1 (zero_lt_two.trans_le hS))).2 (Or.inl rfl)
  rcases (mem_parts_blockPartition (card_pos.1 (zero_lt_two.trans_le hS'))).1 hmem with
    h | ⟨w, -, rfl⟩
  · exact h
  · simp at hS

/-- A partition of `α` having `S` as a block and only singletons as other blocks is
`blockPartition S`. -/
theorem eq_blockPartition {τ : Finpartition (univ : Finset α)} {S : Finset α}
    (hS : S ∈ τ.parts) (h : ∀ B ∈ τ.parts, B ≠ S → #B = 1) : τ = blockPartition S := by
  ext B
  rw [mem_parts_blockPartition (τ.nonempty_of_mem_parts hS)]
  constructor
  · intro hB
    by_cases hBS : B = S
    · exact Or.inl hBS
    · obtain ⟨w, rfl⟩ := card_eq_one.1 (h B hB hBS)
      exact Or.inr ⟨w, fun hw => disjoint_singleton_left.1 (τ.disjoint hB hS hBS) hw, rfl⟩
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact hS
    · obtain ⟨C, hC, hwC⟩ := τ.exists_mem (mem_univ w)
      have hCS : C ≠ S := fun h => hw (h ▸ hwC)
      obtain ⟨u, rfl⟩ := card_eq_one.1 (h C hC hCS)
      rw [mem_singleton] at hwC
      exact hwC ▸ hC

open Classical in
/-- A partition `τ ≤ σ` of `Π_b` has rank one iff it is `blockPartition S` for a two-element set
`S` contained in a block of `σ`. -/
theorem le_and_posetRank_eq_one_iff_exists_blockPartition {b : ℕ} (σ τ : SetPartitionLattice b) :
    τ ≤ σ ∧ posetRank τ = 1 ↔ ∃ S ∈ σ.parts.biUnion (powersetCard 2), blockPartition S = τ := by
  constructor
  · rintro ⟨hle, hr⟩
    rw [posetRank_finpartition_eq_sum] at hr
    obtain ⟨S, hS, hS1, hrest⟩ := exists_eq_one_of_sum_eq_one hr
    have hτ : τ = blockPartition S := eq_blockPartition hS fun B hB hBS => by
      have := hrest B hB hBS
      have := card_pos.2 (τ.nonempty_of_mem_parts hB)
      omega
    obtain ⟨C, hC, hSC⟩ := hle hS
    exact ⟨S, mem_biUnion.2 ⟨C, hC, mem_powersetCard.2 ⟨hSC, by omega⟩⟩, hτ.symm⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨C, hC, hS'⟩ := mem_biUnion.1 hS
    obtain ⟨hSC, hS2⟩ := mem_powersetCard.1 hS'
    refine ⟨fun B hB => ?_, ?_⟩
    · rcases (mem_parts_blockPartition (card_pos.1 (by omega))).1 hB with rfl | ⟨w, -, rfl⟩
      · exact ⟨C, hC, hSC⟩
      · obtain ⟨D, hD, hwD⟩ := σ.exists_mem (mem_univ w)
        exact ⟨D, hD, singleton_subset_iff.2 hwD⟩
    · rw [posetRank_blockPartition (by omega), hS2]

open Classical in
set_option linter.unusedVariables false in
/-- Lemma (p. 45): the number of rank-one partitions `τ ≤ σ` in `Π_b` is `∑_{B ∈ σ} C(#B, 2)`. -/
@[enumerative_combinatorics "lem_5_5_p45_partition_atoms_below"]
theorem card_le_posetRank_eq_one_setPartitionLattice {b : ℕ} (hb : 0 < b)
    (σ : SetPartitionLattice b) :
    #{τ : SetPartitionLattice b | τ ≤ σ ∧ posetRank τ = 1} = ∑ B ∈ σ.parts, (#B).choose 2 := by
  calc #{τ : SetPartitionLattice b | τ ≤ σ ∧ posetRank τ = 1}
      = #((σ.parts.biUnion (powersetCard 2)).image blockPartition) := by
        congr 1
        ext τ
        simp only [mem_filter, mem_univ, true_and, mem_image]
        exact le_and_posetRank_eq_one_iff_exists_blockPartition σ τ
    _ = #(σ.parts.biUnion (powersetCard 2)) := by
        refine card_image_of_injOn (blockPartition_injOn.mono fun S hS => ?_)
        obtain ⟨C, -, hS'⟩ := mem_biUnion.1 hS
        exact (mem_powersetCard.1 hS').2.ge
    _ = ∑ B ∈ σ.parts, (#B).choose 2 := by
        rw [card_biUnion]
        · simp [card_powersetCard]
        · intro B hB C hC hBC
          refine disjoint_left.2 fun S hSB hSC => ?_
          obtain ⟨hSB, hS2⟩ := mem_powersetCard.1 hSB
          obtain ⟨hSC, -⟩ := mem_powersetCard.1 hSC
          obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < #S)
          exact disjoint_left.1 (σ.disjoint hB hC hBC) (hSB hw) (hSC hw)

/-! ### Elements of a product supported on one coordinate -/

/-- A finite set of tuples, each `⊥` outside one coordinate `j` where it lies in `T j ∌ ⊥`, has
`∑ⱼ #(T j)` elements. -/
theorem card_eq_sum_card_of_forall_mem_iff_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Type*} [∀ j, Bot (P j)] (A : Finset (∀ j, P j)) (T : ∀ j, Finset (P j))
    (hT : ∀ j, ⊥ ∉ T j) (hA : ∀ y, y ∈ A ↔ ∃ j, ∃ t ∈ T j, Function.update ⊥ j t = y) :
    #A = ∑ j, #(T j) := by
  classical
  have hA' : A = (univ.sigma T).image fun p => Function.update (⊥ : ∀ j, P j) p.1 p.2 := by
    ext y
    simp only [hA, mem_image, mem_sigma, mem_univ, true_and, Sigma.exists]
  rw [hA', card_image_of_injOn, card_sigma]
  rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hs ht
  have h' := congrFun h i
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self] at h'
    rw [h']
  · simp only [Function.update_self, Function.update_of_ne hij, Pi.bot_apply] at h'
    exact absurd (h' ▸ hs.2) (hT i)

open Classical in
/-- In a product of finite posets with `0̂`, the rank-one elements below `x` are counted
coordinatewise. -/
theorem card_le_posetRank_eq_one_pi {m : ℕ} {P : Fin m → Type*} [∀ j, PartialOrder (P j)]
    [∀ j, OrderBot (P j)] [∀ j, Fintype (P j)] (x : ∀ j, P j) :
    #{y : ∀ j, P j | y ≤ x ∧ posetRank y = 1} = ∑ j, #{t : P j | t ≤ x j ∧ posetRank t = 1} := by
  refine card_eq_sum_card_of_forall_mem_iff_update _ _ (fun j h => ?_) (fun y => ?_)
  · rw [mem_filter, posetRank_eq_zero_of_isMin isMin_bot] at h
    exact zero_ne_one h.2.2
  · simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hle, hr⟩
      rw [posetRank_pi] at hr
      obtain ⟨j, -, hj, hrest⟩ := exists_eq_one_of_sum_eq_one hr
      refine ⟨j, y j, ⟨hle j, hj⟩, funext fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        simp
      · rw [Function.update_of_ne hij]
        exact ((posetRank_eq_zero_iff.1 (hrest i (mem_univ _) hij)).eq_bot).symm
    · rintro ⟨j, t, ⟨htx, ht⟩, rfl⟩
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hij : i = j
        · subst hij
          simpa using htx
        · simp [Function.update_of_ne hij]
      · rw [posetRank_pi, sum_eq_single j]
        · simpa using ht
        · intro i _ hij
          rw [Function.update_of_ne hij]
          exact posetRank_eq_zero_of_isMin isMin_bot
        · simp

open Classical in
/-- In `Π_{b₁} × ⋯ × Π_{b_m}`, the number of rank-one elements below `x` is the sum of `C(#B, 2)`
over all blocks `B` of all coordinates of `x`. -/
theorem card_le_posetRank_eq_one_pi_setPartitionLattice {m : ℕ} {b : Fin m → ℕ}
    (hb : ∀ j, 0 < b j) (x : (j : Fin m) → SetPartitionLattice (b j)) :
    #{y : (j : Fin m) → SetPartitionLattice (b j) | y ≤ x ∧ posetRank y = 1} =
      ∑ j, ∑ B ∈ (x j).parts, (#B).choose 2 := by
  rw [← sum_congr rfl fun j _ => card_le_posetRank_eq_one_setPartitionLattice (hb j) (x j)]
  convert card_le_posetRank_eq_one_pi x

/-- In `Π_{b₁} × ⋯ × Π_{b_m}`, the rank of `x` is the sum of `#B - 1` over all blocks `B` of all
coordinates of `x`. -/
theorem posetRank_pi_setPartitionLattice {m : ℕ} {b : Fin m → ℕ}
    (x : (j : Fin m) → SetPartitionLattice (b j)) :
    posetRank x = ∑ j, ∑ B ∈ (x j).parts, (#B - 1) := by
  rw [posetRank_pi]
  exact sum_congr rfl fun j _ => posetRank_finpartition_eq_sum (x j)

/-- In `Π_{b₁} × ⋯ × Π_{b_m}`, the element with `blockPartition S` in coordinate `j` and `0̂`
elsewhere has rank `#S - 1` when `#S ≥ 2`. -/
theorem posetRank_update_blockPartition {m : ℕ} {b : Fin m → ℕ} (j : Fin m)
    {S : Finset (Fin (b j))} (hS : 2 ≤ #S) :
    posetRank (Function.update (⊥ : (j : Fin m) → SetPartitionLattice (b j)) j
      (blockPartition S)) = #S - 1 := by
  rw [posetRank_pi, sum_eq_single j]
  · rw [Function.update_self, posetRank_blockPartition hS]
  · intro i _ hij
    rw [Function.update_of_ne hij]
    exact posetRank_eq_zero_of_isMin isMin_bot
  · simp

open Classical in
/-- In `Π_{b₁} × ⋯ × Π_{b_m}`, the element with `blockPartition S` in coordinate `j` and `0̂`
elsewhere lies above `C(#S, 2)` rank-one elements when `#S ≥ 2`. -/
theorem card_le_posetRank_eq_one_update_blockPartition {m : ℕ} {b : Fin m → ℕ}
    (hb : ∀ j, 0 < b j) (j : Fin m) {S : Finset (Fin (b j))} (hS : 2 ≤ #S) :
    #{y : (j : Fin m) → SetPartitionLattice (b j) | y ≤ Function.update ⊥ j (blockPartition S) ∧
      posetRank y = 1} = (#S).choose 2 := by
  rw [card_le_posetRank_eq_one_pi_setPartitionLattice hb, sum_eq_single j]
  · rw [Function.update_self, sum_choose_two_blockPartition hS]
  · intro i _ hij
    rw [Function.update_of_ne hij, Pi.bot_apply, Finpartition.parts_bot, sum_map]
    simp
  · simp

open Classical in
/-- An element of `Π_{b₁} × ⋯ × Π_{b_m}` of rank `k - 1` lying above `C(k, 2)` rank-one elements
is `blockPartition S` with `#S = k` in one coordinate and `0̂` elsewhere. -/
theorem exists_update_blockPartition_of_posetRank_eq {m : ℕ} {b : Fin m → ℕ}
    (hb : ∀ j, 0 < b j) {k : ℕ} (hk : 2 ≤ k) {x : (j : Fin m) → SetPartitionLattice (b j)}
    (hr : posetRank x = k - 1)
    (ha : #{y : (j : Fin m) → SetPartitionLattice (b j) | y ≤ x ∧ posetRank y = 1} =
      k.choose 2) :
    ∃ j, ∃ S : Finset (Fin (b j)), #S = k ∧ Function.update ⊥ j (blockPartition S) = x := by
  have hr' : ∑ p ∈ univ.sigma fun j => (x j).parts, (#p.2 - 1) = k - 1 := by
    rw [sum_sigma, ← posetRank_pi_setPartitionLattice, hr]
  have ha' : ∑ p ∈ univ.sigma fun j => (x j).parts, (#p.2 - 1 + 1).choose 2 = k.choose 2 := by
    rw [sum_sigma, ← ha, card_le_posetRank_eq_one_pi_setPartitionLattice hb]
    refine sum_congr rfl fun j _ => sum_congr rfl fun B hB => ?_
    rw [Nat.sub_add_cancel (card_pos.2 ((x j).nonempty_of_mem_parts hB))]
  obtain ⟨⟨j, B⟩, hp, hB, hrest⟩ := exists_eq_of_sum_eq_of_sum_choose_two_eq hk hr' ha'
  have hBj : B ∈ (x j).parts := (mem_sigma.1 hp).2
  have hBk : #B = k := by
    have := card_pos.2 ((x j).nonempty_of_mem_parts hBj)
    dsimp only at hB
    omega
  have hcard : ∀ i, ∀ C ∈ (x i).parts, (⟨i, C⟩ : Σ j, Finset (Fin (b j))) ≠ ⟨j, B⟩ →
      #C = 1 := by
    intro i C hC hne
    have h₁ := hrest ⟨i, C⟩ (mem_sigma.2 ⟨mem_univ _, hC⟩) hne
    have h₂ := card_pos.2 ((x i).nonempty_of_mem_parts hC)
    dsimp only at h₁
    omega
  refine ⟨j, B, hBk, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    refine (eq_blockPartition hBj fun C hC hCB => hcard i C hC ?_).symm
    simpa using hCB
  · rw [Function.update_of_ne hij, Pi.bot_apply]
    refine (posetRank_eq_zero_iff.1 ?_).eq_bot.symm
    rw [posetRank_finpartition_eq_sum]
    refine sum_eq_zero fun C hC => ?_
    simp [hcard i C hC (by simp [hij])]

/-- Lemma (p. 45): for positive `b₁, …, b_m` and `k ≥ 2`,
`N_k(Π_{b₁} × ⋯ × Π_{b_m}) = ∑ⱼ C(bⱼ, k)`. -/
@[enumerative_combinatorics "lem_5_5_p45_single_block_count_pi"]
theorem singleBlockCount_pi_setPartitionLattice {m : ℕ} (b : Fin m → ℕ) (hb : ∀ j, 0 < b j)
    {k : ℕ} (hk : 2 ≤ k) :
    singleBlockCount ((j : Fin m) → SetPartitionLattice (b j)) k = ∑ j, (b j).choose k := by
  classical
  unfold singleBlockCount
  refine card_eq_sum_card_of_forall_mem_iff_update _
    (fun j => (powersetCard k (univ : Finset (Fin (b j)))).image blockPartition)
    (fun j h => ?_) (fun x => ?_) |>.trans (sum_congr rfl fun j _ => ?_)
  · obtain ⟨S, hS, hSb⟩ := mem_image.1 h
    have := posetRank_blockPartition (S := S) ((mem_powersetCard.1 hS).2 ▸ hk)
    rw [hSb, posetRank_eq_zero_of_isMin isMin_bot, (mem_powersetCard.1 hS).2] at this
    omega
  · simp only [mem_filter, mem_univ, true_and, mem_image, mem_powersetCard, subset_univ]
    constructor
    · rintro ⟨hr, ha⟩
      obtain ⟨j, S, hS, rfl⟩ := exists_update_blockPartition_of_posetRank_eq hb hk hr ha
      exact ⟨j, _, ⟨S, hS, rfl⟩, rfl⟩
    · rintro ⟨j, t, ⟨S, hS, rfl⟩, rfl⟩
      have hS2 : 2 ≤ #S := hS ▸ hk
      exact ⟨by rw [posetRank_update_blockPartition j hS2, hS],
        by rw [card_le_posetRank_eq_one_update_blockPartition hb j hS2, hS]⟩
  · rw [card_image_of_injOn, card_powersetCard, card_univ, Fintype.card_fin]
    refine blockPartition_injOn.mono fun S hS => ?_
    rw [mem_coe, mem_powersetCard] at hS
    exact (hS.2 ▸ hk : 2 ≤ #S)

end EnumerativeCombinatorics
