/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse
public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.PowerSeries.Basic

/-!
# Products of exponential generating functions (Section 5.1)

## Sections 5.1-5.2: definitions

The objects of Sections 5.1-5.2 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999):
the sums over weak ordered partitions, set partitions and permutations whose exponential generating
functions the exponential and compositional formulas compute (equations (5.1), (5.3), (5.10) and
Proposition 5.1.3), the partition of the blocks below a block induced by an intermediate partition
(behind the decomposition (5.11) of an interval of `Π_n`), and the multiplicative functions on the
partition lattices `Π = (Π_1, Π_2, …)` with the map `φ` of Theorem 5.1.11, are in
`EnumerativeCombinatorics.Definitions`.

## Products of exponential generating functions (Propositions 5.1.1 and 5.1.3)

Sums over weak ordered partitions of `[n]` have the product of the exponential generating functions
as their exponential generating function (Stanley, *Enumerative Combinatorics* Vol. 2, §5.1).

### Main results

* `egf_subsetConvolution`: Proposition 5.1.1, `E_h(x) = E_f(x) E_g(x)` for the sum over pairs
  `(S, [n] \ S)`.
* `egf_orderedPartitionSum`: Proposition 5.1.3, the `k`-block version.

### Implementation notes

Proposition 5.1.3 is proved by induction on `k`: a map `c : α → Fin (k + 1)` is determined by the
preimage `S` of `0` and a map from the complement of `S` to `Fin k` (`extendZero`), which reduces
the `k + 1`-block sum to the two-block convolution of Proposition 5.1.1. The sum is first taken
over an arbitrary finite type (`orderedPartitionSumOn`), on which it depends only through its
cardinality.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Proposition 5.1.1, (5.2): `E_h = E_f E_g` for `h` the subset convolution (5.1). -/
@[enumerative_combinatorics "prop_5_1_1"]
theorem egf_subsetConvolution (f g : ℕ → K) :
    egf (subsetConvolution f g) = egf f * egf g := by
  rw [egf_mul]
  congr 1
  funext n
  rw [subsetConvolution, Finset.sum_powerset_apply_card (fun m => f m * g (n - m))]
  simp [nsmul_eq_mul, mul_assoc]

/-- The sum over the maps `c : α → Fin k` of `∏ i, f i #(c⁻¹ i)`, for any finite type `α`. -/
def orderedPartitionSumOn {k : ℕ} (f : Fin k → ℕ → K) (α : Type*) [Fintype α] [DecidableEq α] :
    K :=
  ∑ c : α → Fin k, ∏ i, f i #{x | c x = i}

omit [Algebra ℚ K] in
/-- `orderedPartitionSumOn f α` is invariant under an equivalence `α ≃ β`. -/
theorem orderedPartitionSumOn_congr {k : ℕ} (f : Fin k → ℕ → K) {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β) :
    orderedPartitionSumOn f α = orderedPartitionSumOn f β := by
  unfold orderedPartitionSumOn
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun c => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  refine Finset.card_bij' (fun a _ => e a) (fun b _ => e.symm b) ?_ ?_ ?_ ?_ <;>
    simp [Equiv.arrowCongr_apply]

omit [Algebra ℚ K] in
/-- `orderedPartitionSumOn f α` equals `orderedPartitionSum f (Fintype.card α)`. -/
theorem orderedPartitionSumOn_eq {k : ℕ} (f : Fin k → ℕ → K) (α : Type*) [Fintype α]
    [DecidableEq α] : orderedPartitionSumOn f α = orderedPartitionSum f (Fintype.card α) :=
  orderedPartitionSumOn_congr f (Fintype.equivFin α)

/-- Extend `d : Sᶜ → Fin k` to `α → Fin (k + 1)` by sending `S` to `0`. -/
def extendZero {k : ℕ} {α : Type*} [DecidableEq α] (S : Finset α) (d : {x // x ∉ S} → Fin k) :
    α → Fin (k + 1) :=
  fun x => if h : x ∈ S then 0 else (d ⟨x, h⟩).succ

/-- `extendZero S d` sends every element of `S` to `0`. -/
theorem extendZero_of_mem {k : ℕ} {α : Type*} [DecidableEq α] {S : Finset α}
    (d : {x // x ∉ S} → Fin k) {x : α} (h : x ∈ S) : extendZero S d x = 0 :=
  dif_pos h

/-- `extendZero S d` sends `x ∉ S` to the successor of `d ⟨x, h⟩`. -/
theorem extendZero_of_notMem {k : ℕ} {α : Type*} [DecidableEq α] {S : Finset α}
    (d : {x // x ∉ S} → Fin k) {x : α} (h : x ∉ S) : extendZero S d x = (d ⟨x, h⟩).succ :=
  dif_neg h

/-- `extendZero S d x = 0` if and only if `x ∈ S`. -/
theorem extendZero_eq_zero_iff {k : ℕ} {α : Type*} [DecidableEq α] {S : Finset α}
    (d : {x // x ∉ S} → Fin k) {x : α} : extendZero S d x = 0 ↔ x ∈ S := by
  by_cases h : x ∈ S
  · simp [extendZero_of_mem d h, h]
  · simp [extendZero_of_notMem d h, h, Fin.succ_ne_zero]

/-- The preimage of `0` under `extendZero S d` is `S`. -/
theorem filter_extendZero_eq_zero {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (d : {x // x ∉ S} → Fin k) : ({x | extendZero S d x = 0} : Finset α) = S := by
  ext x
  simp [extendZero_eq_zero_iff]

/-- The preimage of `i.succ` under `extendZero S d` has the same cardinality as the preimage of
`i` under `d`. -/
theorem card_extendZero_eq_succ {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (d : {x // x ∉ S} → Fin k) (i : Fin k) :
    #{x | extendZero S d x = i.succ} = #{y | d y = i} := by
  refine Finset.card_bij' (fun a ha => (⟨a, ?_⟩ : {x // x ∉ S})) (fun b _ => b.1) ?_ ?_ ?_ ?_
  · intro h
    rw [mem_filter, extendZero_of_mem d h] at ha
    exact Fin.succ_ne_zero _ ha.2.symm
  · intro a ha
    rw [mem_filter] at ha ⊢
    have h : a ∉ S := fun h => Fin.succ_ne_zero _ ((extendZero_of_mem d h).symm.trans ha.2).symm
    rw [extendZero_of_notMem d h] at ha
    exact ⟨mem_univ _, Fin.succ_injective _ ha.2⟩
  · intro b hb
    rw [mem_filter] at hb ⊢
    rw [extendZero_of_notMem d b.2, hb.2]
    exact ⟨mem_univ _, rfl⟩
  · intro a ha; rfl
  · intro b hb; rfl

omit [Algebra ℚ K] in
/-- The `k + 1`-block sum over `α` is the sum over subsets `S` of `α` of `f 0 #S` times the
`k`-block sum, with the functions `f i.succ`, over the complement of `S`. -/
theorem orderedPartitionSumOn_succ {k : ℕ} (f : Fin (k + 1) → ℕ → K) (α : Type*) [Fintype α]
    [DecidableEq α] :
    orderedPartitionSumOn f α =
      ∑ S : Finset α, f 0 #S * orderedPartitionSumOn (fun i => f i.succ) {x // x ∉ S} := by
  rw [orderedPartitionSumOn,
    ← Finset.sum_fiberwise univ (fun c : α → Fin (k + 1) => ({x | c x = 0} : Finset α))]
  refine Fintype.sum_congr _ _ fun S => ?_
  rw [orderedPartitionSumOn, Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun d _ => extendZero S d)
    (fun c hc x => (c x.1).pred ?_) ?_ ?_ ?_ ?_ ?_
  · intro h0
    simp only [mem_filter, mem_univ, true_and] at hc
    exact x.2 (hc ▸ by simp [h0])
  · intro d _
    simp only [mem_filter, mem_univ, true_and]
    exact filter_extendZero_eq_zero S d
  · intro c _; exact mem_univ _
  · intro d _
    funext x
    simp [extendZero_of_notMem d x.2]
  · intro c hc
    funext x
    simp only [mem_filter, mem_univ, true_and] at hc
    by_cases h : x ∈ S
    · have : x ∈ ({x | c x = 0} : Finset α) := hc ▸ h
      simp only [mem_filter, mem_univ, true_and] at this
      rw [extendZero_of_mem _ h, this]
    · rw [extendZero_of_notMem _ h]
      simp
  · intro d _
    rw [Fin.prod_univ_succ, filter_extendZero_eq_zero]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [card_extendZero_eq_succ]

/-- Proposition 5.1.3 (for every `k : ℕ`; the book has `k ∈ ℙ`): `E_h = ∏_{i=1}^k E_{f_i}` for
`h` the sum over weak ordered partitions into `k` blocks. -/
@[enumerative_combinatorics "prop_5_1_3"]
theorem egf_orderedPartitionSum {k : ℕ} (f : Fin k → ℕ → K) :
    egf (orderedPartitionSum f) = ∏ i, egf (f i) := by
  induction k with
  | zero =>
    ext n
    rcases n with _ | n
    · simp [egf, orderedPartitionSum]
    · simp [egf, orderedPartitionSum]
  | succ k ih =>
    rw [Fin.prod_univ_succ, ← ih, ← egf_subsetConvolution]
    congr 1
    funext n
    have h := orderedPartitionSumOn_eq f (Fin n)
    rw [Fintype.card_fin] at h
    rw [← h, orderedPartitionSumOn_succ, subsetConvolution, Finset.powerset_univ]
    refine Fintype.sum_congr _ _ fun S => ?_
    rw [orderedPartitionSumOn_eq]
    simp [Fintype.card_subtype_compl]

end EnumerativeCombinatorics
