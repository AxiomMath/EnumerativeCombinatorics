/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.PolyaEnumeration
public import EnumerativeCombinatorics.Permutation.CycleIndicator
public import EnumerativeCombinatorics.Permutation.FundamentalWord
public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Cycles of elements of the wreath product `𝔖_k § 𝔖_m`

The cycle structure of the wreath product used in the proof of Theorem A2.8 of Stanley,
*Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 449 (Macdonald, *Symmetric Functions and
Hall Polynomials*, Chapter I, Appendix A):

* `IsCycleReps v R`: `R` meets every cycle of the permutation `v` in exactly one point;
* `parts_partition_eq_map_minimalPeriod`: the cycle type of `v` is the multiset of the cycle
  lengths of a set of cycle representatives;
* `wreathCycleProduct x i`: the cycle product `g_i(x) = f(i) f(v⁻¹ i) ⋯ f(v^{-(r-1)} i)` of
  `x = (f, v)` at `i`, `r` the length of the cycle of `v` through `i`;
* `wreath_pow_left`: `(x^j)_L(i) = ∏_{t < j} f(v^{-t} i)`;
* `parts_partition_wreathToPerm`: the cycle type of the block embedding of `x`;
* `sum_prod_wreathCycleProduct`: summing a product of functions of the cycle products over the
  base group;
* `wreathChar_eq_prod`: the cycle formula `χ^{σ § ρ}(f, v) = χ^ρ(v) ∏_{i ∈ R} χ^σ(g_i(f, v))`.

## The wreath product `𝔖_k § 𝔖_m` and the representation `σ § ρ`

Appendix 2 of Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
p. 449:

* `Wreath k m`: the wreath product `𝔖_k § 𝔖_m`, the pairs `(f, v)` with `f : [m] → 𝔖_k` and
  `v ∈ 𝔖_m`, multiplied by `(f, v) (g, w) = (i ↦ f(i) g(v⁻¹ i), v w)`;
* `wreathToPerm k m`: its embedding into `𝔖_{km}` permuting the blocks
  `{k i, …, k i + k - 1}` (the book's `{k(i-1)+1, …, ki}`, `0`-indexed);
* `blockComposition k m`: the composition `(k, …, k)` of `k m` with `m` parts;
* `wreathRep σ ρ`: the representation `σ § ρ` on `V^{⊗m} ⊗ W`,
  `(f, v)·(x_1 ⊗ ⋯ ⊗ x_m ⊗ y) = (f(1)x_{v⁻¹(1)}) ⊗ ⋯ ⊗ (f(m)x_{v⁻¹(m)}) ⊗ (v·y)`;
* `wreathChar σ ρ`: its character `χ^σ § χ^ρ`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open scoped TensorProduct

/-- Equality of elements of the wreath product `𝔖_k § 𝔖_m` is decidable. -/
instance instDecidableEqWreath (k m : ℕ) : DecidableEq (Wreath k m) :=
  SemidirectProduct.equivProd.decidableEq

variable {k m : ℕ}

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- `R` is a set of cycle representatives of the permutation `v`: every point lies in the same
cycle of `v` as exactly one element of `R` (p. 449; fixed points are cycles of length `1`). -/
@[enumerative_combinatorics "def_7A2_p449_cycle_reps"]
def IsCycleReps {α : Type*} (v : Equiv.Perm α) (R : Finset α) : Prop :=
  ∀ x, ∃! i, i ∈ R ∧ v.SameCycle i x

section WreathReps

open Finset Function

/-- Every permutation of a finite type has a set of cycle representatives. -/
theorem exists_isCycleReps {α : Type*} [Finite α] (v : Equiv.Perm α) :
    ∃ R : Finset α, IsCycleReps v R := by
  classical
  let _ := Fintype.ofFinite α
  let s := Equiv.Perm.SameCycle.setoid v
  refine ⟨univ.image fun x => (Quotient.mk s x).out, fun x => ⟨(Quotient.mk s x).out,
    ⟨mem_image.2 ⟨x, mem_univ _, rfl⟩, Quotient.mk_out (s := s) x⟩, ?_⟩⟩
  rintro _ ⟨hj, hjx⟩
  obtain ⟨y, -, rfl⟩ := mem_image.1 hj
  have h1 : Quotient.mk s (Quotient.mk s y).out = Quotient.mk s y := Quotient.out_eq _
  have h2 : Quotient.mk s (Quotient.mk s y).out = Quotient.mk s x := Quotient.sound hjx
  rw [← h1, h2]

/-- The parts of the cycle type `ρ(v)` are the lengths `r_v(i)` of the cycles through the
elements `i` of a set `R` of cycle representatives of `v`. -/
@[enumerative_combinatorics "lem_7A2_p449_parts_partition"]
theorem parts_partition_eq_map_minimalPeriod {n : ℕ} (v : Equiv.Perm (Fin n)) {R : Finset (Fin n)}
    (hR : IsCycleReps v R) :
    v.partition.parts = R.val.map (Function.minimalPeriod v) := by
  set P := permCyclePartition v
  have hinj : Set.InjOn P.part (R : Set (Fin n)) := by
    intro i hi j hj hij
    have hj' : j ∈ P.part i := by
      rw [hij, mem_part_permCyclePartition_iff]
    rw [mem_part_permCyclePartition_iff] at hj'
    exact (hR j).unique ⟨hi, hj'⟩ ⟨hj, Equiv.Perm.SameCycle.refl _ _⟩
  have hparts : P.parts = R.image P.part := by
    ext B
    refine ⟨fun hB => ?_, fun hB => ?_⟩
    · obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
      obtain ⟨i, ⟨hi, hix⟩, -⟩ := hR x
      refine mem_image.2 ⟨i, hi, ?_⟩
      rw [← (P.part_eq_iff_mem hB).2 hx, part_permCyclePartition, part_permCyclePartition]
      ext y
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hix.symm.trans, hix.trans⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hB
      exact P.part_mem.2 (mem_univ i)
  rw [parts_partition_eq_map_card_permCyclePartition, hparts, image_val_of_injOn hinj,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [comp_apply, part_permCyclePartition, card_filter_sameCycle]

end WreathReps

variable {k m : ℕ}

/-- The cycle product `g_i(x) = (x^r)_L(i)` of `x = (f, v)` at `i`, `r = r_v(i)` the length of the
cycle of `v` through `i`; by `wreath_pow_left` it is `f(i) f(v⁻¹ i) ⋯ f(v^{-(r-1)} i)`. -/
@[enumerative_combinatorics "def_7A2_p449_cycle_product"]
noncomputable def wreathCycleProduct (x : Wreath k m) (i : Fin m) : Equiv.Perm (Fin k) :=
  (x ^ Function.minimalPeriod x.right i).left i

section WreathReps

open Finset Function

/-- Powers in the wreath product: `(x^j)_L(i) = f(i) f(v⁻¹ i) ⋯ f(v^{-(j-1)} i)` for
`x = (f, v)`, the product taken left to right. -/
@[enumerative_combinatorics "lem_7A2_p449_wreath_pow_left"]
theorem wreath_pow_left (x : Wreath k m) (j : ℕ) (i : Fin m) :
    (x ^ j).left i = ((List.range j).map fun t => x.left ((x.right ^ t)⁻¹ i)).prod := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hr : (x ^ j).right = x.right ^ j := map_pow SemidirectProduct.rightHom x j
    have h : (x ^ j * x).left i = (x ^ j).left i * x.left ((x ^ j).right⁻¹ i) := rfl
    rw [pow_succ, h, ih, hr, List.range_succ, List.map_append, List.prod_append]
    simp

/-- The factor of the cycle product `g_i(f, v)` after `f(i)`:
`f(v⁻¹ i) f(v⁻² i) ⋯ f(v^{-(r-1)} i)`, `r = r_v(i)`. -/
noncomputable def cycleProductTail (v : Equiv.Perm (Fin m)) (f : Fin m → Equiv.Perm (Fin k))
    (i : Fin m) : Equiv.Perm (Fin k) :=
  ((List.range (minimalPeriod v i - 1)).map fun t => f ((v ^ (t + 1))⁻¹ i)).prod

/-- `g_i(f, v) = f(i) · (f(v⁻¹ i) ⋯ f(v^{-(r-1)} i))`. -/
theorem wreathCycleProduct_eq_mul (v : Equiv.Perm (Fin m)) (f : Fin m → Equiv.Perm (Fin k))
    (i : Fin m) :
    wreathCycleProduct (⟨f, v⟩ : Wreath k m) i = f i * cycleProductTail v f i := by
  rw [wreathCycleProduct, wreath_pow_left, cycleProductTail]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt (minimalPeriod_perm_pos v i)
  simp only [zero_add] at hr
  simp only [hr, Nat.add_sub_cancel, List.range_succ_eq_map, List.map_cons, List.prod_cons,
    List.map_map]
  simp
  rfl

/-- The points `v^{-(t+1)} i`, `t + 1 < r_v(i)`, of the cycle through a representative `i ∈ R`
are not in `R`. -/
theorem pow_inv_apply_notMem (v : Equiv.Perm (Fin m)) {R : Finset (Fin m)}
    (hR : IsCycleReps v R) {i : Fin m} (hi : i ∈ R) {t : ℕ} (ht : t + 1 < minimalPeriod v i) :
    (v ^ (t + 1))⁻¹ i ∉ R := by
  intro hmem
  have hsc : v.SameCycle ((v ^ (t + 1))⁻¹ i) i :=
    ⟨t + 1, by simp [← zpow_natCast]⟩
  have heq := (hR i).unique ⟨hmem, hsc⟩ ⟨hi, Equiv.Perm.SameCycle.refl _ _⟩
  have hfix : IsPeriodicPt v (t + 1) i := by
    rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
    simpa using (congrArg (v ^ (t + 1)) heq).symm
  exact absurd (hfix.minimalPeriod_le t.succ_pos) (not_le.2 ht)

/-- The tail of the cycle product at a representative depends only on the values off `R`. -/
theorem cycleProductTail_congr (v : Equiv.Perm (Fin m)) {R : Finset (Fin m)}
    (hR : IsCycleReps v R) {f g : Fin m → Equiv.Perm (Fin k)} (hfg : ∀ y ∉ R, f y = g y)
    {i : Fin m} (hi : i ∈ R) : cycleProductTail v f i = cycleProductTail v g i := by
  rw [cycleProductTail, cycleProductTail]
  congr 1
  refine List.map_congr_left fun t ht => hfg _ (pow_inv_apply_notMem v hR hi ?_)
  rw [List.mem_range] at ht
  omega

/-- Summing over the base group: for a set `R` of cycle representatives of `v` and functions
`F i : 𝔖_k → M`,
`∑_{f : [m] → 𝔖_k} ∏_{i ∈ R} F_i(g_i(f, v)) = (k!)^{m - #R} ∏_{i ∈ R} ∑_{g ∈ 𝔖_k} F_i(g)`. -/
@[enumerative_combinatorics "lem_7A2_p449_sum_base"]
theorem sum_prod_wreathCycleProduct {M : Type*} [CommSemiring M] (v : Equiv.Perm (Fin m))
    {R : Finset (Fin m)} (hR : IsCycleReps v R) (F : Fin m → Equiv.Perm (Fin k) → M) :
    ∑ f : Fin m → Equiv.Perm (Fin k),
        ∏ i ∈ R, F i (wreathCycleProduct (⟨f, v⟩ : Wreath k m) i) =
      (k.factorial : M) ^ (m - R.card) * ∏ i ∈ R, ∑ g, F i g := by
  classical
  have hoff : ∀ f : Fin m → Equiv.Perm (Fin k), ∀ y ∉ R,
      (fun j => if j ∈ R then f j * cycleProductTail v f j else f j) y = f y :=
    fun f y hy => if_neg hy
  have hoff' : ∀ f : Fin m → Equiv.Perm (Fin k), ∀ y ∉ R,
      (fun j => if j ∈ R then f j * (cycleProductTail v f j)⁻¹ else f j) y = f y :=
    fun f y hy => if_neg hy
  let Φ : (Fin m → Equiv.Perm (Fin k)) ≃ (Fin m → Equiv.Perm (Fin k)) :=
    { toFun f j := if j ∈ R then f j * cycleProductTail v f j else f j
      invFun f j := if j ∈ R then f j * (cycleProductTail v f j)⁻¹ else f j
      left_inv f := by
        funext j
        by_cases hj : j ∈ R
        · simp only [if_pos hj]
          rw [cycleProductTail_congr v hR (hoff f) hj]
          simp
        · simp only [if_neg hj]
      right_inv f := by
        funext j
        by_cases hj : j ∈ R
        · simp only [if_pos hj]
          rw [cycleProductTail_congr v hR (hoff' f) hj]
          simp
        · simp only [if_neg hj] }
  have hΦ : ∀ f, ∏ i ∈ R, F i (wreathCycleProduct (⟨f, v⟩ : Wreath k m) i) =
      ∏ i ∈ R, F i (Φ f i) := fun f =>
    prod_congr rfl fun i hi => by
      rw [wreathCycleProduct_eq_mul]
      exact congrArg (F i) (if_pos hi).symm
  simp_rw [hΦ]
  rw [Equiv.sum_comp Φ (fun g => ∏ i ∈ R, F i (g i))]
  have hG : ∀ g : Fin m → Equiv.Perm (Fin k), ∏ i ∈ R, F i (g i) =
      ∏ i, (if i ∈ R then F i (g i) else 1) := fun g => by
    rw [← prod_subset (subset_univ R) fun i _ hi => by simp [hi]]
    exact prod_congr rfl fun i hi => by simp [hi]
  simp_rw [hG]
  rw [← Fintype.prod_sum (fun i a => if i ∈ R then F i a else 1)]
  have hS : ∀ i, ∑ a, (if i ∈ R then F i a else 1) =
      if i ∈ R then ∑ a, F i a else (k.factorial : M) := fun i => by
    split_ifs with h
    · rfl
    · simp [Fintype.card_perm]
  rw [prod_congr rfl fun i _ => hS i, prod_ite, filter_mem_eq_inter, univ_inter, prod_const,
    mul_comm]
  congr 2
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ R),
    card_univ, Fintype.card_fin]

end WreathReps

section WreathCycleType

open Function

section Transfer

variable {α β : Type*} (e : α ≃ β) (P : Equiv.Perm α)

/-- Conjugating a permutation by `e` conjugates its integer powers:
`(e P e⁻¹)^n (e p) = e (P^n p)`. -/
theorem permCongr_zpow_apply (n : ℤ) (p : α) : (e.permCongr P ^ n) (e p) = e ((P ^ n) p) := by
  have h : e.permCongr P ^ n = e.permCongr (P ^ n) := (map_zpow (Equiv.permCongrHom e) P n).symm
  rw [h, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Conjugating a permutation by `e` conjugates its natural powers:
`(e P e⁻¹)^n (e p) = e (P^n p)`. -/
theorem permCongr_pow_apply (n : ℕ) (p : α) : (e.permCongr P ^ n) (e p) = e ((P ^ n) p) := by
  simpa using permCongr_zpow_apply e P n p

/-- The points `e p` and `e q` lie in one cycle of `e P e⁻¹` if and only if `p` and `q` lie in one
cycle of `P`. -/
theorem sameCycle_permCongr_apply {p q : α} :
    (e.permCongr P).SameCycle (e p) (e q) ↔ P.SameCycle p q := by
  simp only [Equiv.Perm.SameCycle, permCongr_zpow_apply, e.apply_eq_iff_eq]

/-- The length of the cycle of `e P e⁻¹` through `e p` is the length of the cycle of `P` through
`p`. -/
theorem minimalPeriod_permCongr_apply (p : α) :
    minimalPeriod (e.permCongr P) (e p) = minimalPeriod P p := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  simp only [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, permCongr_pow_apply,
    e.apply_eq_iff_eq]

/-- The image under `e` of a set of cycle representatives of `P` is a set of cycle representatives
of `e P e⁻¹`. -/
theorem isCycleReps_permCongr {T : Finset α} (hT : IsCycleReps P T) :
    IsCycleReps (e.permCongr P) (T.map e.toEmbedding) := by
  intro y
  obtain ⟨z, ⟨hzT, hz⟩, hzu⟩ := hT (e.symm y)
  refine ⟨e z, ⟨Finset.mem_map_equiv.2 (by simpa using hzT), ?_⟩, ?_⟩
  · simpa [← sameCycle_permCongr_apply e P] using hz
  · rintro w ⟨hwT, hw⟩
    rw [Finset.mem_map_equiv] at hwT
    rw [← e.apply_symm_apply w, ← e.apply_symm_apply y, sameCycle_permCongr_apply] at hw
    rw [← e.apply_symm_apply w, hzu _ ⟨hwT, hw⟩]

end Transfer

/-- The permutation component of an integer power in the wreath product is the power of the
permutation component. -/
theorem right_zpow (x : Wreath k m) (n : ℤ) : (x ^ n).right = x.right ^ n := by
  rw [← SemidirectProduct.rightHom_eq_right, map_zpow]

/-- The permutation component of a natural power in the wreath product is the power of the
permutation component. -/
theorem right_pow (x : Wreath k m) (n : ℕ) : (x ^ n).right = x.right ^ n := by
  rw [← SemidirectProduct.rightHom_eq_right, map_pow]

/-- The integer powers of `(a, b) ↦ (v a, f(v a) b)` for `x = (f, v)`, in terms of the components
of `x ^ n`. -/
theorem wreathProdPerm_zpow_apply (x : Wreath k m) (n : ℤ) (p : Fin m × Fin k) :
    (wreathProdPerm x ^ n) p = ((x.right ^ n) p.1, (x ^ n).left ((x.right ^ n) p.1) p.2) := by
  change (wreathProdHom k m x ^ n) p = _
  rw [← map_zpow]
  simp [wreathProdHom, wreathProdPerm, right_zpow]

/-- The natural powers of `(a, b) ↦ (v a, f(v a) b)` for `x = (f, v)`, in terms of the components
of `x ^ n`. -/
theorem wreathProdPerm_pow_apply (x : Wreath k m) (n : ℕ) (p : Fin m × Fin k) :
    (wreathProdPerm x ^ n) p = ((x.right ^ n) p.1, (x ^ n).left ((x.right ^ n) p.1) p.2) := by
  simpa using wreathProdPerm_zpow_apply x n p

/-- The `r_v(i)`-th power of `v` fixes `i`, where `r_v(i)` is the length of the cycle of `v`
through `i`. -/
theorem pow_minimalPeriod_apply (v : Equiv.Perm (Fin m)) (i : Fin m) :
    (v ^ minimalPeriod v i) i = i := by
  rw [← Equiv.Perm.iterate_eq_pow]
  exact isPeriodicPt_minimalPeriod v i

/-- Over a point `i`, the `r_v(i) t`-th power of `(a, b) ↦ (v a, f(v a) b)` acts on the fibre
over `i` as the `t`-th power of the cycle product `g_i(x)`. -/
theorem wreathProdPerm_pow_mul_apply (x : Wreath k m) (i : Fin m) (t : ℕ) (b : Fin k) :
    (wreathProdPerm x ^ (minimalPeriod x.right i * t)) (i, b) =
      (i, (wreathCycleProduct x i ^ t) b) := by
  induction t generalizing b with
  | zero => simp
  | succ t ih =>
    have h0 : (wreathProdPerm x ^ minimalPeriod x.right i) (i, b) =
        (i, wreathCycleProduct x i b) := by
      rw [wreathProdPerm_pow_apply]
      simp only [pow_minimalPeriod_apply]
      rfl
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, h0, ih, pow_succ, Equiv.Perm.mul_apply]

/-- The length of the cycle of `(a, b) ↦ (v a, f(v a) b)` through `(i, b)` is `r_v(i)` times the
length of the cycle of `g_i(x)` through `b`. -/
theorem minimalPeriod_wreathProdPerm (x : Wreath k m) (i : Fin m) (b : Fin k) :
    minimalPeriod (wreathProdPerm x) (i, b) =
      minimalPeriod x.right i * minimalPeriod (wreathCycleProduct x i) b := by
  refine Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd ?_) ?_
  · rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, wreathProdPerm_pow_mul_apply,
      ← Equiv.Perm.iterate_eq_pow, isPeriodicPt_minimalPeriod]
  · have h := isPeriodicPt_minimalPeriod (wreathProdPerm x) (i, b)
    rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow] at h
    have h1 : IsPeriodicPt x.right (minimalPeriod (wreathProdPerm x) (i, b)) i := by
      rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
      simpa [wreathProdPerm_pow_apply] using congrArg Prod.fst h
    obtain ⟨t, ht⟩ := h1.minimalPeriod_dvd
    rw [ht] at h ⊢
    rw [wreathProdPerm_pow_mul_apply, Prod.mk.injEq] at h
    refine Nat.mul_dvd_mul_left _ (IsPeriodicPt.minimalPeriod_dvd ?_)
    rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
    exact h.2

/-- Points of the same fibre in one cycle of `(a, b) ↦ (v a, f(v a) b)` are in one cycle of
the cycle product. -/
theorem sameCycle_of_sameCycle_wreathProdPerm (x : Wreath k m) {i : Fin m} {b c : Fin k}
    (h : (wreathProdPerm x).SameCycle (i, b) (i, c)) :
    (wreathCycleProduct x i).SameCycle b c := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have h1 : IsPeriodicPt x.right n i := by
    rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
    simpa [wreathProdPerm_pow_apply] using congrArg Prod.fst hn
  obtain ⟨t, rfl⟩ := h1.minimalPeriod_dvd
  rw [wreathProdPerm_pow_mul_apply, Prod.mk.injEq] at hn
  exact ⟨t, by simpa using hn.2⟩

/-- If two points lie in one cycle of `(a, b) ↦ (v a, f(v a) b)`, their first coordinates lie in
one cycle of `v`. -/
theorem sameCycle_wreathProdPerm_fst (x : Wreath k m) {p q : Fin m × Fin k}
    (h : (wreathProdPerm x).SameCycle p q) : x.right.SameCycle p.1 q.1 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by simpa [wreathProdPerm_zpow_apply] using congrArg Prod.fst hn⟩

/-- Cycle representatives of `(a, b) ↦ (v a, f(v a) b)`: the pairs `(i, b)` with `i` running over
cycle representatives `R` of `v` and `b` over cycle representatives `S i` of `g_i(x)`. -/
theorem isCycleReps_wreathProdPerm (x : Wreath k m) {R : Finset (Fin m)}
    (hR : IsCycleReps x.right R) {S : Fin m → Finset (Fin k)}
    (hS : ∀ i, IsCycleReps (wreathCycleProduct x i) (S i)) :
    IsCycleReps (wreathProdPerm x) ((R.sigma S).map (Equiv.sigmaEquivProd _ _).toEmbedding) := by
  have mem : ∀ {p : Fin m × Fin k},
      p ∈ (R.sigma S).map (Equiv.sigmaEquivProd _ _).toEmbedding ↔ p.1 ∈ R ∧ p.2 ∈ S p.1 := by
    intro p
    simp [Finset.mem_map_equiv]
  rintro ⟨a, b⟩
  obtain ⟨i, ⟨hiR, hi⟩, hiu⟩ := hR a
  obtain ⟨j, hj⟩ := hi.exists_nat_pow_eq
  set b' := ((x ^ j).left a)⁻¹ b
  obtain ⟨s, ⟨hsS, hs⟩, hsu⟩ := hS i b'
  obtain ⟨t, ht⟩ := hs.exists_nat_pow_eq
  have h1 : (wreathProdPerm x).SameCycle (i, s) (i, b') :=
    ⟨(minimalPeriod x.right i * t : ℕ), by
      rw [zpow_natCast, wreathProdPerm_pow_mul_apply, ht]⟩
  have h2 : (wreathProdPerm x).SameCycle (i, b') (a, b) :=
    ⟨(j : ℕ), by simp [wreathProdPerm_pow_apply, hj, b']⟩
  refine ⟨(i, s), ⟨mem.2 ⟨hiR, hsS⟩, h1.trans h2⟩, ?_⟩
  rintro ⟨i', s'⟩ ⟨hT, hc⟩
  obtain ⟨hi'R, hs'S⟩ := mem.1 hT
  obtain rfl : i' = i := hiu i' ⟨hi'R, sameCycle_wreathProdPerm_fst x hc⟩
  have h3 := sameCycle_of_sameCycle_wreathProdPerm x (hc.trans (h1.trans h2).symm)
  obtain rfl : s' = s := hsu s' ⟨hs'S, h3.trans hs⟩
  rfl

/-- The cycle type of the block embedding `φ(x) ∈ 𝔖_{km}` of `x = (f, v)`: for a set `R` of cycle
representatives of `v`, its parts are the parts of the cycle types of the cycle products
`g_i(x)`, `i ∈ R`, each multiplied by the cycle length `r_v(i)`. -/
@[enumerative_combinatorics "lem_7A2_p449_cycle_type_embed"]
theorem parts_partition_wreathToPerm (x : Wreath k m) {R : Finset (Fin m)}
    (hR : IsCycleReps x.right R) :
    (wreathToPerm k m x).partition.parts =
      ∑ i ∈ R, (wreathCycleProduct x i).partition.parts.map
        (fun a => Function.minimalPeriod x.right i * a) := by
  choose S hS using fun i => exists_isCycleReps (wreathCycleProduct x i)
  have hT := isCycleReps_permCongr (wreathBlockEquiv k m) _ (isCycleReps_wreathProdPerm x hR hS)
  have hφ : wreathToPerm k m x = (wreathBlockEquiv k m).permCongr (wreathProdPerm x) := rfl
  rw [hφ, parts_partition_eq_map_minimalPeriod _ hT]
  simp only [Finset.map_val, Multiset.map_map]
  simp_rw [parts_partition_eq_map_minimalPeriod _ (hS _), Multiset.map_map]
  change Multiset.map _ (R.val.sigma fun i => (S i).val) = _
  rw [Multiset.sigma, Multiset.map_bind, Multiset.bind, Multiset.join, Finset.sum_eq_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun b _ => ?_
  simp [minimalPeriod_permCongr_apply, minimalPeriod_wreathProdPerm]

end WreathCycleType

section WreathCharCycle

open Finset

open scoped TensorProduct

section Matrix

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring S]

/-- An entry of a product of matrices `N_0 ⋯ N_n` as a sum over index paths. -/
theorem list_prod_ofFn_apply (n : ℕ) (N : Fin (n + 1) → Matrix ι ι S) (a b : ι) :
    (List.ofFn N).prod a b = ∑ d : Fin n → ι,
      ∏ t, N t ((Fin.cons a d : Fin (n + 1) → ι) t) ((Fin.snoc d b : Fin (n + 1) → ι) t) := by
  induction n generalizing a with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih]
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, ← Fin.cons_snoc_eq_snoc_cons]
    rw [Fin.prod_univ_succ (n := n + 1)]
    simp only [Fin.cons_zero, Fin.cons_succ]

omit [Fintype ι] [DecidableEq ι] in
/-- Precomposing `Fin.cons a d` with the rotation `finRotate (n + 1)` gives `Fin.snoc d a`. -/
theorem cons_finRotate {n : ℕ} (a : ι) (d : Fin n → ι) (t : Fin (n + 1)) :
    (Fin.cons a d : Fin (n + 1) → ι) (finRotate (n + 1) t) =
      (Fin.snoc d a : Fin (n + 1) → ι) t := by
  induction t using Fin.lastCases with
  | last => simp
  | cast s => simp [Fin.coeSucc_eq_succ]

/-- The trace of a product of matrices `N_0 ⋯ N_{n-1}`, `n > 0`, is the sum over the closed
index paths `c` of `∏_t N_t(c_t, c_{t+1})`, the indices taken modulo `n`. -/
theorem trace_list_prod_ofFn {n : ℕ} (hn : 0 < n) (N : Fin n → Matrix ι ι S) :
    (List.ofFn N).prod.trace = ∑ c : Fin n → ι, ∏ t, N t (c t) (c (finRotate n t)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp_rw [Matrix.trace, Matrix.diag, list_prod_ofFn_apply]
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, cons_finRotate]

end Matrix

section Cycles

variable {α : Type*}

/-- A point has the same minimal period under `v⁻¹` as under `v`. -/
theorem minimalPeriod_perm_inv (v : Equiv.Perm α) (x : α) :
    Function.minimalPeriod (⇑v⁻¹) x = Function.minimalPeriod v x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, inv_pow]
  rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]

/-- The inverse of `v ^ t` is the `t`-th iterate of `v⁻¹`. -/
theorem perm_pow_inv_apply (v : Equiv.Perm α) (x : α) (t : ℕ) :
    (v ^ t)⁻¹ x = (⇑v⁻¹)^[t] x := by
  rw [← inv_pow, ← Equiv.Perm.iterate_eq_pow]

/-- For `n > 0`, `finRotate n` sends `t` to `(t + 1) % n`. -/
theorem val_finRotate {n : ℕ} (hn : 0 < n) (t : Fin n) :
    (finRotate n t : ℕ) = (t + 1) % n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- The point `v^{-t}(i)` indexed by a cycle representative `i ∈ R` of `v` and `t < r_v(i)`. -/
def cycleEmb (v : Equiv.Perm α) (R : Finset α)
    (p : Σ i : R, Fin (Function.minimalPeriod v i)) : α :=
  (v ^ (p.2 : ℕ))⁻¹ p.1

/-- For a set `R` of cycle representatives of `v`, the map `(i, t) ↦ v^{-t}(i)`, `i ∈ R`,
`t < r_v(i)`, is a bijection. -/
theorem cycleEmb_bijective [Finite α] {v : Equiv.Perm α} {R : Finset α}
    (hR : IsCycleReps v R) : Function.Bijective (cycleEmb v R) := by
  constructor
  · rintro ⟨⟨i, hi⟩, t⟩ ⟨⟨j, hj⟩, s⟩ h
    simp only [cycleEmb] at h
    have hsame (y : α) (u : ℕ) : v.SameCycle y ((v ^ u)⁻¹ y) :=
      ⟨-(u : ℤ), by simp [zpow_neg]⟩
    obtain rfl : i = j := (hR _).unique ⟨hi, hsame i t⟩ ⟨hj, h ▸ hsame j s⟩
    obtain rfl : t = s := by
      rw [perm_pow_inv_apply, perm_pow_inv_apply] at h
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
        (by rw [Set.mem_Iio, minimalPeriod_perm_inv]; exact t.2)
        (by rw [Set.mem_Iio, minimalPeriod_perm_inv]; exact s.2) h)
    rfl
  · intro x
    obtain ⟨i, ⟨hiR, hix⟩, -⟩ := hR x
    obtain ⟨n, hn⟩ := hix.inv.exists_nat_pow_eq
    refine ⟨⟨⟨i, hiR⟩, ⟨n % Function.minimalPeriod v i,
      Nat.mod_lt _ (minimalPeriod_perm_pos v i)⟩⟩, ?_⟩
    simp only [cycleEmb]
    rw [perm_pow_inv_apply, ← minimalPeriod_perm_inv, Function.iterate_mod_minimalPeriod_eq,
      Equiv.Perm.iterate_eq_pow, hn]

/-- Applying `v⁻¹` to `v^{-t}(i)` advances the index `t` cyclically modulo `r_v(i)`. -/
theorem inv_cycleEmb [Finite α] (v : Equiv.Perm α) (R : Finset α)
    (p : Σ i : R, Fin (Function.minimalPeriod v i)) :
    v⁻¹ (cycleEmb v R p) = cycleEmb v R ⟨p.1, finRotate _ p.2⟩ := by
  obtain ⟨i, t⟩ := p
  have hmod (n : ℕ) :
      (⇑v⁻¹)^[n % Function.minimalPeriod v i] i = (⇑v⁻¹)^[n] i := by
    rw [← minimalPeriod_perm_inv]
    exact Function.iterate_mod_minimalPeriod_eq
  simp only [cycleEmb]
  rw [perm_pow_inv_apply, perm_pow_inv_apply, val_finRotate (minimalPeriod_perm_pos v i), hmod,
    Function.iterate_succ_apply']

variable [Fintype α] [DecidableEq α] {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring S]

/-- Grouping the sum `∑_c ∏_j M_j(c_j, c_{v⁻¹ j})` along the cycles of `v`: it is the product,
over a set `R` of cycle representatives, of the traces of the cyclic products
`M_i M_{v⁻¹ i} ⋯ M_{v^{-(r-1)} i}`, `r = r_v(i)`. -/
theorem sum_prod_eq_prod_trace {v : Equiv.Perm α} {R : Finset α} (hR : IsCycleReps v R)
    (M : α → Matrix ι ι S) :
    ∑ c : α → ι, ∏ j, M j (c j) (c (v⁻¹ j)) =
      ∏ i ∈ R, (List.ofFn fun t : Fin (Function.minimalPeriod v i) =>
        M ((v ^ (t : ℕ))⁻¹ i)).prod.trace := by
  set e := Equiv.ofBijective _ (cycleEmb_bijective hR)
  have he (p) : e p = cycleEmb v R p := rfl
  calc ∑ c : α → ι, ∏ j, M j (c j) (c (v⁻¹ j))
      = ∑ c : α → ι, ∏ p, M (cycleEmb v R p) (c (e p)) (c (e ⟨p.1, finRotate _ p.2⟩)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← e.prod_comp]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [he, he, inv_cycleEmb]
    _ = ∑ d : (Σ i : R, Fin (Function.minimalPeriod v i)) → ι,
          ∏ p, M (cycleEmb v R p) (d p) (d ⟨p.1, finRotate _ p.2⟩) :=
        Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl ι)) _ _ fun c => by
          simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl,
            Function.comp_apply, id_eq]
    _ = ∑ D : (i : R) → Fin (Function.minimalPeriod v i) → ι,
          ∏ i, ∏ t, M (cycleEmb v R ⟨i, t⟩) (D i t) (D i (finRotate _ t)) := by
        refine Fintype.sum_equiv (Equiv.piCurry fun _ _ => ι) _ _ fun d => ?_
        rw [Fintype.prod_sigma]
        rfl
    _ = ∏ i : R, ∑ c : Fin (Function.minimalPeriod v i) → ι,
          ∏ t, M (cycleEmb v R ⟨i, t⟩) (c t) (c (finRotate _ t)) :=
        (Fintype.prod_sum fun (i : R) (c : Fin (Function.minimalPeriod v i) → ι) =>
          ∏ t, M (cycleEmb v R ⟨i, t⟩) (c t) (c (finRotate _ t))).symm
    _ = _ := by
        rw [← Finset.prod_coe_sort R]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [trace_list_prod_ofFn (minimalPeriod_perm_pos v i)]
        rfl

end Cycles

section TensorPower

variable {R V α ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι]

/-- The trace of `x_1 ⊗ ⋯ ⊗ x_m ↦ A_1 x_{v⁻¹ 1} ⊗ ⋯ ⊗ A_m x_{v⁻¹ m}` on `V^{⊗m}`, computed in the
tensor basis built from a basis `b` of `V`. -/
theorem trace_map_comp_reindex (b : Module.Basis ι R V) (A : α → V →ₗ[R] V)
    (v : Equiv.Perm α) :
    LinearMap.trace R (⨂[R] _ : α, V)
        ((PiTensorProduct.map A) ∘ₗ (PiTensorProduct.reindex R (fun _ : α => V) v).toLinearMap) =
      ∑ c : α → ι, ∏ j, LinearMap.toMatrix b b (A j) (c j) (c (v⁻¹ j)) := by
  rw [LinearMap.trace_eq_matrix_trace R (Basis.piTensorProduct fun _ => b)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
  rfl

end TensorPower

/-- The cycle formula for the character of `σ § ρ`: for `x = (f, v)` and a set `R` of cycle
representatives of `v`, `χ^{σ § ρ}(x) = χ^ρ(v) ∏_{i ∈ R} χ^σ(g_i(x))`. -/
@[enumerative_combinatorics "lem_7A2_p449_wreath_char_cycle"]
theorem wreathChar_eq_prod (σ : FDRep ℂ (Equiv.Perm (Fin k)))
    (ρ : FDRep ℂ (Equiv.Perm (Fin m))) (x : Wreath k m) {R : Finset (Fin m)}
    (hR : IsCycleReps x.right R) :
    wreathChar σ ρ x = ρ.character x.right * ∏ i ∈ R, σ.character (wreathCycleProduct x i) := by
  let b := Module.Free.chooseBasis ℂ σ.V
  let φ : Equiv.Perm (Fin k) →* Matrix _ _ ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom.comp σ.ρ
  have hchar (g : Equiv.Perm (Fin k)) : σ.character g = (φ g).trace :=
    LinearMap.trace_eq_matrix_trace ℂ b _
  have hcyc (i : Fin m) : σ.character (wreathCycleProduct x i) =
      (List.ofFn fun t : Fin (Function.minimalPeriod x.right i) =>
        φ (x.left ((x.right ^ (t : ℕ))⁻¹ i))).prod.trace := by
    rw [hchar, wreathCycleProduct, wreath_pow_left, map_list_prod, List.map_map,
      List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  simp_rw [hcyc]
  rw [← sum_prod_eq_prod_trace hR (fun j => φ (x.left j)), wreathChar,
    show wreathRep σ ρ x = TensorProduct.map
      ((PiTensorProduct.map fun i => σ.ρ (x.left i)) ∘ₗ
        (PiTensorProduct.reindex ℂ (fun _ : Fin m => σ.V) x.right).toLinearMap)
      (ρ.ρ x.right) from rfl,
    LinearMap.trace_tensorProduct', trace_map_comp_reindex b, mul_comm]
  rfl

end WreathCharCycle

end EnumerativeCombinatorics
