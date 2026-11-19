/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse
public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.ExponentialFormula.PartitionLatticeInterval
public import EnumerativeCombinatorics.ExponentialFormula.CompositionalFormula
public import EnumerativeCombinatorics.SymmetricFunction.PermCyclePartition

/-!
# The compositional formula for permutations (Section 5.1)

Stanley, *Enumerative Combinatorics* Vol. 2, §5.1.

## Permutations with prescribed cycle sets

The permutations whose cycles have the blocks of a partition `π` as vertex sets number
`∏_{B ∈ π} (#B - 1)!`, which turns the permutation sum (5.10) into a partition sum (5.3).

## The compositional formula for permutations (Corollaries 5.1.8 and 5.1.9)

The permutation sum (5.10) has exponential generating function `E_g(∑_{n ≥ 1} f(n) xⁿ/n)`.

## Transitive permutations

There are `(n - 1)!` permutations `ρ` of `[n]` (`n ≥ 1`) such that every `j` is `ρᵏ(i)` for some
`k`, for all `i, j` (Stanley, *Enumerative Combinatorics* Vol. 2, p. 53).

## Main results

* `card_perm_forall_sameCycle`: a finite type `β` carries `(#β - 1)!` permutations with a single
  cycle.
* `card_perm_sameCycle_partition_eq`: the permutations whose cycles are the blocks of `π` number
  `∏_{B ∈ π} (#B - 1)!`.
* `permutationSum_eq_partitionSum`: the permutation sum (5.10) equals the partition sum (5.3) with
  `f'(j) = (j - 1)! f(j)`.
* `egf_permutationSum_eq_subst`, `egf_eq_subst_cycleSeries_of_permutationSum`,
  `egf_eq_exp_cycleSeries_of_permutationSum`: Corollaries 5.1.8 and 5.1.9.
* `Equiv.Perm.forall_exists_pow_apply_eq_iff_cycleType_eq`: on at least two points, a permutation
  is transitive iff it is a single cycle through all the points.
* `card_perm_forall_exists_pow_apply_eq`: there are `(n - 1)!` transitive permutations of
  `[n]`, from `Equiv.Perm.card_of_cycleType_singleton`.

## Implementation notes

A permutation whose cycles are the blocks of `π` is glued from one single-cycle permutation of
each block, the blocks being the fibres of `x ↦ π.part x`; the permutation sum is regrouped by the
partition of `α` into the cycles of a permutation.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {K : Type*} [CommRing K] [Algebra ℚ K]

open Equiv Equiv.Perm

/-! ### Full cycles -/

/-- The permutations of a finite type `β` with a single cycle (fixed points included), i.e. those
under which any two points lie in the same cycle, number `(#β - 1)!`. -/
theorem card_perm_forall_sameCycle (β : Type*) [Fintype β] [DecidableEq β] :
    #{c : Perm β | ∀ x y, c.SameCycle x y} = (Fintype.card β - 1).factorial := by
  rcases le_or_gt (Fintype.card β) 1 with h | h
  · have : Subsingleton β := Fintype.card_le_one_iff_subsingleton.1 h
    have hfilter : ({c : Perm β | ∀ x y, c.SameCycle x y} : Finset (Perm β)) = univ := by
      refine filter_true_of_mem fun c _ x y => ?_
      rw [Subsingleton.elim x y]
    rw [hfilter, card_univ, Fintype.card_perm]
    interval_cases (Fintype.card β) <;> rfl
  · have hfilter : ({c : Perm β | ∀ x y, c.SameCycle x y} : Finset (Perm β)) =
        ({c : Perm β | c.cycleType = {Fintype.card β}} : Finset (Perm β)) := by
      refine filter_congr fun c _ => ?_
      constructor
      · intro hc
        have hsupp : ∀ x, c x ≠ x := by
          intro x hx
          obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card h x
          exact hy ((hc x y).eq_of_left hx).symm
        obtain ⟨x⟩ : Nonempty β := Fintype.card_pos_iff.1 (by omega)
        have hcyc : c.IsCycle := ⟨x, hsupp x, fun y _ => hc x y⟩
        rw [hcyc.cycleType]
        congr 1
        rw [show c.support = univ from eq_univ_of_forall fun y => mem_support.2 (hsupp y),
          card_univ]
      · intro hc x y
        have hcyc : c.IsCycle := card_cycleType_eq_one.1 (by rw [hc, Multiset.card_singleton])
        rw [hcyc.cycleType, Multiset.singleton_inj] at hc
        have huniv : c.support = univ := eq_univ_of_card _ hc
        exact hcyc.sameCycle (mem_support.1 (huniv ▸ mem_univ x))
          (mem_support.1 (huniv ▸ mem_univ y))
    rw [hfilter, card_of_cycleType_singleton (by omega) le_rfl, Nat.choose_self, mul_one]

/-! ### Gluing permutations of the fibres of a map -/

section Glue

variable {α ι : Type*} {p : α → ι}

/-- Gluing permutations of the fibres of `p : α → ι` into a permutation of `α`, as a monoid
homomorphism. -/
private def glueHom (p : α → ι) : (∀ i, Perm {a // p a = i}) →* Perm α where
  toFun g := DomMulAct.stabilizerEquiv_invFun_aux g
  map_one' := by
    ext a
    change DomMulAct.stabilizerEquiv_invFun (1 : ∀ i, Perm {a // p a = i}) a = a
    rw [DomMulAct.stabilizerEquiv_invFun_eq _ (rfl : p a = p a)]
    rfl
  map_mul' g h := by
    ext a
    change DomMulAct.stabilizerEquiv_invFun (g * h) a =
      DomMulAct.stabilizerEquiv_invFun g (DomMulAct.stabilizerEquiv_invFun h a)
    rw [DomMulAct.stabilizerEquiv_invFun_eq (g * h) rfl,
      DomMulAct.stabilizerEquiv_invFun_eq h rfl,
      DomMulAct.stabilizerEquiv_invFun_eq g (((h (p a)) ⟨a, rfl⟩).2)]
    rfl

private lemma glueHom_apply (g : ∀ i, Perm {a // p a = i}) {i : ι} (a : {a // p a = i}) :
    glueHom p g a = (g i a : α) :=
  DomMulAct.stabilizerEquiv_invFun_eq g a.2

private lemma sameCycle_glueHom_iff (g : ∀ i, Perm {a // p a = i}) {i : ι}
    (a b : {a // p a = i}) : (glueHom p g).SameCycle a b ↔ (g i).SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    rw [← map_zpow, glueHom_apply] at hk
    simpa using hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← map_zpow, glueHom_apply]
    simpa using congrArg Subtype.val hk

end Glue

/-! ### Permutations whose cycles are the blocks of a partition -/

section Fiber

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For a partition `π` of a finite type `α`, the permutations of `α` whose cycles (fixed points
included) have exactly the blocks of `π` as vertex sets number `∏_{B ∈ π} (#B - 1)!`. -/
@[enumerative_combinatorics "lem_5_1_p6_perm_partition_fiber"]
theorem card_perm_sameCycle_partition_eq
    (π : Finpartition (univ : Finset α)) :
    #{w : Equiv.Perm α | ∀ x y, w.SameCycle x y ↔ ∃ B ∈ π.parts, x ∈ B ∧ y ∈ B} =
      ∏ B ∈ π.parts, (#B - 1).factorial := by
  set p := Finpartition.partSubtype π
  set T : Finset (∀ B, Perm {x // p x = B}) :=
    Fintype.piFinset fun B => {c | ∀ x y, c.SameCycle x y} with hT
  have hS : ({w : Equiv.Perm α | ∀ x y, w.SameCycle x y ↔ ∃ B ∈ π.parts, x ∈ B ∧ y ∈ B} :
      Finset (Perm α)) = T.image (glueHom p) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image, hT, Fintype.mem_piFinset]
    constructor
    · intro hw
      have hpres : ∀ x, p (w x) = p x := fun x =>
        ((Finpartition.partSubtype_eq_partSubtype_iff π _ _).2
          ((hw x (w x)).1 (SameCycle.refl w x).apply_right)).symm
      set g : ∀ B, Perm {x // p x = B} := fun B =>
        w.subtypePerm fun x => by rw [hpres]
      have hg : glueHom p g = w := by
        ext x
        rw [glueHom_apply (i := p x) g ⟨x, rfl⟩]
        rfl
      refine ⟨g, fun B a b => ?_, hg⟩
      rw [← sameCycle_glueHom_iff, hg, hw, ← Finpartition.partSubtype_eq_partSubtype_iff]
      exact a.2.trans b.2.symm
    · rintro ⟨g, hg, rfl⟩ x y
      rw [← Finpartition.partSubtype_eq_partSubtype_iff]
      refine ⟨fun ⟨k, hk⟩ => ?_, fun hxy => ?_⟩
      · rw [← hk, ← map_zpow]
        exact (DomMulAct.comp_stabilizerEquiv_invFun (g ^ k) x).symm
      exact (sameCycle_glueHom_iff g (i := p x) ⟨x, rfl⟩ ⟨y, hxy.symm⟩).2 (hg _ _ _)
  have hinj : Function.Injective (glueHom p) := by
    intro g h hgh
    funext i
    ext a
    rw [← glueHom_apply, ← glueHom_apply, hgh]
  rw [hS, card_image_of_injective _ hinj, hT, Fintype.card_piFinset]
  simp only [card_perm_forall_sameCycle]
  rw [← prod_coe_sort π.parts]
  refine prod_congr rfl fun B _ => ?_
  congr 2
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simpa using Finpartition.partSubtype_eq_iff π x B

end Fiber

/-! ### The permutation sum as a partition sum -/

section Sum

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma permCyclePartition_eq_iff (w : Perm α) (π : Finpartition (univ : Finset α)) :
    permCyclePartition w = π ↔ ∀ x y, w.SameCycle x y ↔ ∃ B ∈ π.parts, x ∈ B ∧ y ∈ B := by
  constructor
  · rintro rfl x y
    rw [← mem_part_permCyclePartition_iff, Finpartition.mem_part_iff_exists]
    exact ⟨fun ⟨B, hB, h1, h2⟩ => ⟨B, hB, h2, h1⟩, fun ⟨B, hB, h1, h2⟩ => ⟨B, hB, h2, h1⟩⟩
  · intro h
    refine finpartition_eq_of_part_eq fun x _ => ?_
    ext y
    rw [mem_part_permCyclePartition_iff, h, Finpartition.mem_part_iff_exists]
    exact ⟨fun ⟨B, hB, h1, h2⟩ => ⟨B, hB, h2, h1⟩, fun ⟨B, hB, h1, h2⟩ => ⟨B, hB, h2, h1⟩⟩

-- The statement keeps the section's `[Algebra ℚ K]` binder (shared with the other statements of
-- §5.1), which the proof does not use.
set_option linter.unusedSectionVars false in
/-- (5.10) as a sum over set partitions: with `f'(j) = (j - 1)! f(j)` for `j ≥ 1`,
`∑_{w ∈ 𝔖(α)} f(#C_1) ⋯ f(#C_k) g(k) = ∑_{π ∈ Π(α)} f'(#B_1) ⋯ f'(#B_k) g(k)`. -/
@[enumerative_combinatorics "lem_5_1_p6_perm_sum_eq_partition_sum"]
theorem permutationSum_eq_partitionSum (f g f' : ℕ → K)
    (hf' : ∀ j, 0 < j → f' j = ((j - 1).factorial : K) * f j) :
    permutationSum (α := α) f g = partitionSum f' g (univ : Finset α) := by
  have hterm : ∀ w : Perm α, (w.partition.parts.map f).prod * g (numCycles w) =
      (∏ B ∈ (permCyclePartition w).parts, f #B) * g #(permCyclePartition w).parts := by
    intro w
    rw [numCycles, parts_partition_eq_map_card_permCyclePartition, Multiset.map_map,
      Multiset.card_map]
    rfl
  rw [permutationSum, partitionSum, ← sum_fiberwise univ permCyclePartition]
  refine sum_congr rfl fun π _ => ?_
  rw [sum_congr rfl fun w hw => by rw [hterm, (mem_filter.1 hw).2], sum_const, nsmul_eq_mul,
    filter_congr fun w _ => permCyclePartition_eq_iff w π, card_perm_sameCycle_partition_eq,
    ← mul_assoc, Nat.cast_prod, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun B hB => (hf' _ (card_pos.2 (π.nonempty_of_mem_parts hB))).symm

end Sum

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open Finset PowerSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The exponential generating function of `j ↦ (j - 1)! f(j)` (and `0` at `j = 0`) is
`∑_{n ≥ 1} f(n) xⁿ / n`. -/
theorem egf_factorial_mul_eq_cycleSeries (f : ℕ → K) :
    egf (fun j => if j = 0 then 0 else ((j - 1).factorial : K) * f j) = cycleSeries f := by
  ext n
  rw [egf, cycleSeries, coeff_mk, coeff_mk]
  rcases n with _ | n
  · simp
  · rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel, ← map_natCast (algebraMap ℚ K),
      ← mul_assoc, ← map_mul]
    congr 2
    rw [Nat.factorial_succ]
    push_cast
    field_simp

omit [Algebra ℚ K] in
/-- The permutation sum over the empty type is `g 0`. -/
theorem permutationSum_fin_zero (f g : ℕ → K) : permutationSum (α := Fin 0) f g = g 0 := by
  rw [permutationSum, Fintype.sum_unique]
  have : (default : Equiv.Perm (Fin 0)).partition.parts = 0 := by
    simp [Equiv.Perm.partition]
  rw [numCycles, this]
  simp

/-- Corollary 5.1.8 without `g(0) = 1` (then `h(0) = g(0)`):
`∑_n h(n) xⁿ/n! = E_g(∑_{n ≥ 1} f(n) xⁿ/n)`, `h(n)` the permutation sum (5.10) on `[n]`. -/
@[enumerative_combinatorics "lem_5_1_p6_perm_compositional_general"]
theorem egf_permutationSum_eq_subst (f g : ℕ → K) :
    egf (fun n => permutationSum (α := Fin n) f g) = (egf g).subst (cycleSeries f) := by
  rw [← egf_factorial_mul_eq_cycleSeries, ← egf_partitionSum_eq_subst _ _ (by simp)]
  congr 1
  funext n
  exact permutationSum_eq_partitionSum f g _ fun j hj => if_neg hj.ne'

/-- Corollary 5.1.8 (the compositional formula, permutation version), in the book's form:
`g(0) = 1`, `h(n)` given by (5.10) for `n > 0` and `h(0) = 1` (the book prints `h : ℙ → K`). -/
@[enumerative_combinatorics "cor_5_1_8"]
theorem egf_eq_subst_cycleSeries_of_permutationSum (f g h : ℕ → K)
    (hg : g 0 = 1) (hh : ∀ n, 0 < n → h n = permutationSum (α := Fin n) f g) (h0 : h 0 = 1) :
    egf h = (egf g).subst (cycleSeries f) := by
  rw [← egf_permutationSum_eq_subst]
  congr 1
  funext n
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [h0, permutationSum_fin_zero, hg]
  · exact hh n hn

/-- Corollary 5.1.9 (the exponential formula, permutation version): for
`h(n) = ∑_{π ∈ 𝔖_n} f(#C_1) ⋯ f(#C_k)` (`n > 0`) and `h(0) = 1`,
`E_h(x) = exp ∑_{n ≥ 1} f(n) xⁿ/n`. -/
@[enumerative_combinatorics "cor_5_1_9"]
theorem egf_eq_exp_cycleSeries_of_permutationSum (f h : ℕ → K)
    (hh : ∀ n, 0 < n → h n = permutationSum (α := Fin n) f 1) (h0 : h 0 = 1) :
    egf h = (exp K).subst (cycleSeries f) := by
  have : egf (1 : ℕ → K) = exp K := by
    ext n
    simp [egf, coeff_exp]
  rw [← this]
  exact egf_eq_subst_cycleSeries_of_permutationSum f 1 h rfl hh h0

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- A permutation of a type with at least two elements is transitive (every point reaches every
point under its powers) exactly when it is a single cycle through all the points. -/
theorem _root_.Equiv.Perm.forall_exists_pow_apply_eq_iff_cycleType_eq {α : Type*} [Fintype α]
    [DecidableEq α] (h : 2 ≤ Fintype.card α) (ρ : Equiv.Perm α) :
    (∀ i j : α, ∃ k : ℕ, (ρ ^ k) i = j) ↔ ρ.cycleType = {Fintype.card α} := by
  constructor
  · intro hρ
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card h
    have hx : ρ x ≠ x := by
      intro hx
      obtain ⟨k, hk⟩ := hρ x y
      exact hxy ((Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx k).symm.trans hk)
    have hsame : ∀ z, ρ.SameCycle x z := fun z => by
      obtain ⟨k, hk⟩ := hρ x z
      exact ⟨k, by simpa using hk⟩
    have hcyc : ρ.IsCycle := ⟨x, hx, fun z _ => hsame z⟩
    have hsupp : ρ.support = univ := eq_univ_of_forall fun z =>
      ((hsame z).mem_support_iff).1 (Equiv.Perm.mem_support.2 hx)
    rw [hcyc.cycleType, hsupp, card_univ]
  · intro hρ i j
    have hcyc : ρ.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hρ, Multiset.card_singleton]
    have hsupp : ρ.support = univ := by
      apply eq_univ_of_card
      rw [← Equiv.Perm.sum_cycleType, hρ, Multiset.sum_singleton]
    have hi : ρ i ≠ i := Equiv.Perm.mem_support.1 (hsupp ▸ mem_univ i)
    have hj : ρ j ≠ j := Equiv.Perm.mem_support.1 (hsupp ▸ mem_univ j)
    obtain ⟨k, -, hk⟩ := (hcyc.sameCycle hi hj).exists_pow_eq'
    exact ⟨k, hk⟩

open Classical in
/-- For `n ≥ 1`, there are `(n - 1)!` permutations `ρ` of `[n]` such that every `j` is `ρᵏ(i)`
for some `k`, for all `i, j` (p. 53). -/
@[enumerative_combinatorics "lem_5_5_p53_transitive_count"]
theorem card_perm_forall_exists_pow_apply_eq {n : ℕ} (hn : 0 < n) :
    #{ρ : Equiv.Perm (Fin n) | ∀ i j : Fin n, ∃ k : ℕ, (ρ ^ k) i = j} = (n - 1).factorial := by
  obtain _ | _ | n := n
  · omega
  · rw [Nat.add_sub_cancel, Nat.factorial_zero, Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext ρ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ => Equiv.ext fun i => Fin.ext (by omega),
      fun _ i j => ⟨0, Fin.ext (by omega)⟩⟩
  · have h2 : 2 ≤ Fintype.card (Fin (n + 2)) := by simp
    simp_rw [Equiv.Perm.forall_exists_pow_apply_eq_iff_cycleType_eq h2]
    rw [Equiv.Perm.card_of_cycleType_singleton h2 le_rfl]
    simp

end EnumerativeCombinatorics
