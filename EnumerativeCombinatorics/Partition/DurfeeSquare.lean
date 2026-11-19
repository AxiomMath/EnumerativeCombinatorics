/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.Restricted
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# The rank of a partition and two-variable partition generating functions

Section 1.8 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 71-73): the rank of a partition
(the side of its Durfee square), the generating function of partitions by size and number of parts
in `ℚ⟦x, q⟧` (Proposition 1.8.6(a)), and its expansion by Durfee squares
(Proposition 1.8.6(b)).

Infinite sums and products of power series converge coefficientwise
(`MvPowerSeries.WithPiTopology`). Two-variable identities live in
`ℚ⟦x, q⟧ = MvPowerSeries (Fin 2) ℚ`, with `x = X 0` and `q = X 1`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The rank of a partition: the largest `i ≥ 1` with `λ_i ≥ i` (`0` if there is none), the side
of its Durfee square. -/
@[enumerative_combinatorics "def_1_8_p71_rank"]
def partitionRank {n : ℕ} (l : Nat.Partition n) : ℕ :=
  Nat.findGreatest (fun i => i ≤ partitionPart l (i - 1)) n

section TwoVariables

open MvPowerSeries MvPowerSeries.WithPiTopology

/-- The variable `x` of `ℚ⟦x, q⟧`. -/
local notation "𝔵" => (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)
/-- The variable `q` of `ℚ⟦x, q⟧`. -/
local notation "𝔮" => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)

/-- The isomorphism `ℚ⟦x, q⟧ ≃ (ℚ⟦x⟧)⟦q⟧` which makes `q = X 1` the outer variable. -/
noncomputable def qOuterEquiv :
    MvPowerSeries (Fin 2) ℚ ≃ₐ[ℚ] PowerSeries (MvPowerSeries (Fin 1) ℚ) :=
  (renameEquiv ℚ (Equiv.swap 0 1)).trans (finSuccEquiv ℚ 1)

/-- The coefficient of `x ^ a q ^ b` in `qOuterEquiv.symm F` is the coefficient of `x ^ a` in the
coefficient of `q ^ b` in `F`. -/
theorem coeff_qOuterEquiv_symm (F : PowerSeries (MvPowerSeries (Fin 1) ℚ)) (d : Fin 2 →₀ ℕ) :
    coeff d (qOuterEquiv.symm F) =
      coeff (Finsupp.single 0 (d 0)) (PowerSeries.coeff (d 1) F) := by
  have hd : d = Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding
      (Finsupp.cons (d 1) (Finsupp.single 0 (d 0))) := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Finsupp.embDomain_eq_mapDomain,
        Function.Embedding.coeFn_mk, Finsupp.mapDomain_equiv_apply, Equiv.symm_swap,
        Equiv.swap_apply_left]
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Finsupp.cons_succ]
      simp
    · simp [Finsupp.embDomain_eq_mapDomain]
  conv_rhs => rw [← AlgEquiv.apply_symm_apply (finSuccEquiv ℚ 1) F, coeff_coeff_finSuccEquiv]
  have : qOuterEquiv.symm F =
      rename (Equiv.swap (0 : Fin 2) 1).toEmbedding ((finSuccEquiv ℚ 1).symm F) := by
    simp [qOuterEquiv, renameEquiv_apply]
  conv_lhs => rw [this, hd]
  rw [coeff_embDomain_rename]

/-- `qOuterEquiv.symm` sends the outer variable of `(ℚ⟦x⟧)⟦q⟧` to `q`. -/
theorem qOuterEquiv_symm_X : qOuterEquiv.symm PowerSeries.X = 𝔮 := by
  rw [AlgEquiv.symm_apply_eq]
  simp [qOuterEquiv, renameEquiv_apply]

/-- `qOuterEquiv.symm` sends the constant `x` of `(ℚ⟦x⟧)⟦q⟧` to `x`. -/
theorem qOuterEquiv_symm_C_X : qOuterEquiv.symm (PowerSeries.C (X 0)) = 𝔵 := by
  rw [AlgEquiv.symm_apply_eq]
  simp only [Fin.isValue, qOuterEquiv, AlgEquiv.trans_apply, renameEquiv_apply,
    AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
    OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe, rename_X,
    Equiv.swap_apply_left]
  rw [show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_X_succ]

open PowerSeries.WithPiTopology in
/-- `qOuterEquiv.symm` is continuous for the coefficientwise topologies. -/
theorem continuous_qOuterEquiv_symm :
    Continuous (qOuterEquiv.symm :
      PowerSeries (MvPowerSeries (Fin 1) ℚ) → MvPowerSeries (Fin 2) ℚ) := by
  refine continuous_pi fun d => ?_
  have : (fun F => qOuterEquiv.symm F d) =
      fun F => coeff (Finsupp.single 0 (d 0)) (PowerSeries.coeff (d 1) F) :=
    funext fun F => coeff_qOuterEquiv_symm F d
  rw [this]
  exact (MvPowerSeries.WithPiTopology.continuous_coeff ℚ _).comp
    (PowerSeries.WithPiTopology.continuous_coeff _ _)

/-- If `φ * ψ = 1` for multivariate power series over `ℚ`, then `ψ⁻¹ = φ`. -/
theorem inv_eq_of_mul_eq_one_of_mvPowerSeries {σ : Type*} {φ ψ : MvPowerSeries σ ℚ}
    (h : φ * ψ = 1) : ψ⁻¹ = φ := by
  refine (MvPowerSeries.inv_eq_iff_mul_eq_one fun h0 => ?_).mpr h
  simpa [h0] using congrArg constantCoeff h

/-- The two-variable partition generating function `∑_λ x ^ ℓ(λ) q ^ |λ|`, built in `(ℚ⟦x⟧)⟦q⟧`
as Mathlib's `Nat.Partition.genFun` and transported to `ℚ⟦x, q⟧`. -/
noncomputable def partitionsLengthGenFun : MvPowerSeries (Fin 2) ℚ :=
  qOuterEquiv.symm (Nat.Partition.genFun fun _ j => (X 0 : MvPowerSeries (Fin 1) ℚ) ^ j)

/-- The coefficient of `x ^ k q ^ n` in `partitionsLengthGenFun` is the number of partitions of
`n` into exactly `k` parts. -/
theorem coeff_partitionsLengthGenFun (d : Fin 2 →₀ ℕ) :
    coeff d partitionsLengthGenFun = numPartitionsParts (d 1) (d 0) := by
  rw [partitionsLengthGenFun, coeff_qOuterEquiv_symm, Nat.Partition.coeff_genFun, map_sum]
  have : ∀ p : Nat.Partition (d 1), (Multiset.toFinsupp p.parts).prod
      (fun _ j => (X 0 : MvPowerSeries (Fin 1) ℚ) ^ j) = X 0 ^ p.parts.card := by
    intro p
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    congr 1
    conv_rhs => rw [← Multiset.toFinsupp_toMultiset p.parts, Finsupp.card_toMultiset]
    rfl
  simp_rw [this, coeff_X_pow]
  simp [numPartitionsParts, Finset.sum_boole, eq_comm]

open PowerSeries.WithPiTopology in
/-- `qOuterEquiv.symm` sends `1 + ∑_{j ≥ 1} x ^ j q ^ ((i + 1) j)` to `1 / (1 - x q ^ (i + 1))`. -/
theorem qOuterEquiv_symm_one_add_tsum (i : ℕ) :
    qOuterEquiv.symm (1 + ∑' j : ℕ, (X 0 : MvPowerSeries (Fin 1) ℚ) ^ (j + 1) •
      (PowerSeries.X : PowerSeries (MvPowerSeries (Fin 1) ℚ)) ^ ((i + 1) * (j + 1))) =
      (1 - 𝔵 * 𝔮 ^ (i + 1))⁻¹ := by
  refine inv_eq_of_mul_eq_one_of_mvPowerSeries ?_ |>.symm
  apply qOuterEquiv.symm.symm.injective
  rw [AlgEquiv.symm_symm, map_mul, map_one, AlgEquiv.apply_symm_apply, map_sub, map_one, map_mul,
    map_pow, ← qOuterEquiv_symm_X, ← qOuterEquiv_symm_C_X, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]
  set a := PowerSeries.C (X 0 : MvPowerSeries (Fin 1) ℚ) * PowerSeries.X ^ (i + 1) with ha_def
  have ha : PowerSeries.constantCoeff a = 0 := by simp [a]
  have hterm : ∀ j : ℕ, (X 0 : MvPowerSeries (Fin 1) ℚ) ^ (j + 1) •
      (PowerSeries.X : PowerSeries (MvPowerSeries (Fin 1) ℚ)) ^ ((i + 1) * (j + 1)) =
      a ^ (j + 1) := by
    intro j
    rw [PowerSeries.smul_eq_C_mul, ha_def, mul_pow, map_pow, pow_mul]
  simp_rw [hterm]
  have hsum : Summable (fun j : ℕ => a ^ j) :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero ha
  have hs : 1 + ∑' j : ℕ, a ^ (j + 1) = ∑' j : ℕ, a ^ j := by
    rw [hsum.tsum_eq_zero_add, pow_zero]
  rw [hs]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero ha

open PowerSeries.WithPiTopology in
/-- The product `∏_{i ≥ 1} 1 / (1 - x q ^ i)` converges to `partitionsLengthGenFun`. -/
theorem hasProd_inv_one_sub_partitionsLengthGenFun :
    HasProd (fun i : ℕ => (1 - 𝔵 * 𝔮 ^ (i + 1))⁻¹) partitionsLengthGenFun := by
  have h := (Nat.Partition.hasProd_genFun (R := MvPowerSeries (Fin 1) ℚ)
    fun _ j => X 0 ^ j).map qOuterEquiv.symm continuous_qOuterEquiv_symm
  have hf : (fun i : ℕ => (1 - 𝔵 * 𝔮 ^ (i + 1))⁻¹) = ⇑qOuterEquiv.symm ∘
      fun i : ℕ => 1 + ∑' j : ℕ, (X 0 : MvPowerSeries (Fin 1) ℚ) ^ (j + 1) •
        (PowerSeries.X : PowerSeries (MvPowerSeries (Fin 1) ℚ)) ^ ((i + 1) * (j + 1)) :=
    funext fun i => (qOuterEquiv_symm_one_add_tsum i).symm
  rwa [hf]

/-- The product `∏_{i ≥ 1} (1 - x q ^ i)` converges. -/
theorem multipliable_one_sub_X_mul_X_pow :
    Multipliable (fun i : ℕ => 1 - 𝔵 * 𝔮 ^ (i + 1)) := by
  simp_rw [sub_eq_add_neg]
  refine multipliable_one_add_of_tendsto_order_atTop_nhds_top ?_
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop n] with i hi
  rw [MvPowerSeries.order_neg, X_pow_eq, ← pow_one (X 0), X_pow_eq, monomial_mul_monomial,
    order_monomial]
  simp only [one_ne_zero, if_false, mul_one, map_add, Finsupp.degree_single]
  exact_mod_cast (by omega : n < 1 + (i + 1))

/-- `1 / ∏_{i ≥ 1} (1 - x q ^ i) = partitionsLengthGenFun`. -/
theorem inv_tprod_one_sub_eq_partitionsLengthGenFun :
    (∏' i : ℕ, (1 - 𝔵 * 𝔮 ^ (i + 1)))⁻¹ = partitionsLengthGenFun := by
  have h := multipliable_one_sub_X_mul_X_pow.hasProd.mul
    hasProd_inv_one_sub_partitionsLengthGenFun
  have h1 : (fun i : ℕ => (1 - 𝔵 * 𝔮 ^ (i + 1)) * (1 - 𝔵 * 𝔮 ^ (i + 1))⁻¹) = fun _ => 1 :=
    funext fun i => MvPowerSeries.mul_inv_cancel _ (by simp)
  rw [h1] at h
  exact inv_eq_of_mul_eq_one_of_mvPowerSeries ((mul_comm _ _).trans (h.unique hasProd_one))

/-- The series `∑_λ x ^ ℓ(λ) q ^ |λ|` over all partitions converges to
`partitionsLengthGenFun`. -/
theorem hasSum_partitionsLengthGenFun :
    HasSum (fun l : (Σ n, Nat.Partition n) => 𝔵 ^ l.2.parts.card * 𝔮 ^ l.1)
      partitionsLengthGenFun := by
  rw [hasSum_iff_hasSum_coeff]
  intro d
  rw [coeff_partitionsLengthGenFun]
  have hc : ∀ l : (Σ n, Nat.Partition n), coeff d (𝔵 ^ l.2.parts.card * 𝔮 ^ l.1) =
      if l.1 = d 1 ∧ l.2.parts.card = d 0 then 1 else 0 := by
    intro l
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, coeff_monomial, one_mul]
    congr 1
    apply propext
    constructor
    · rintro rfl
      simp
    · rintro ⟨h1, h2⟩
      ext i
      fin_cases i <;> simp [h1, h2]
  simp_rw [hc]
  have key := hasSum_sum_of_ne_finset_zero
    (f := fun l : (Σ n, Nat.Partition n) => if l.1 = d 1 ∧ l.2.parts.card = d 0 then (1 : ℚ) else 0)
    (s := ((univ.filter fun p : Nat.Partition (d 1) =>
      p.parts.card = d 0).map (Function.Embedding.sigmaMk (d 1))))
    (L := SummationFilter.unconditional _) ?_
  · have hv : (numPartitionsParts (d 1) (d 0) : ℚ) =
        ∑ b ∈ (univ.filter fun p : Nat.Partition (d 1) => p.parts.card = d 0).map
          (Function.Embedding.sigmaMk (d 1)),
          if b.1 = d 1 ∧ b.2.parts.card = d 0 then (1 : ℚ) else 0 := by
      rw [sum_map, Finset.sum_congr rfl (g := fun _ => (1 : ℚ))]
      · simp [numPartitionsParts]
      · intro p hp
        exact if_pos ⟨rfl, (Finset.mem_filter.mp hp).2⟩
    rwa [hv]
  · rintro ⟨n, p⟩ hb
    rw [if_neg]
    rintro ⟨rfl, h⟩
    exact hb (by simp [h])

/-- (1.84): `1 / ∏_{i ≥ 1} (1 - x q ^ i) = ∑_λ x ^ ℓ(λ) q ^ |λ|`, over all partitions of all
`n`. -/
@[enumerative_combinatorics "lem_1_8_p72_gf_length"]
theorem inv_tprod_one_sub_eq_tsum_partitions :
    (∏' i : ℕ, (1 - 𝔵 * 𝔮 ^ (i + 1)))⁻¹ =
      ∑' l : (Σ n, Nat.Partition n), 𝔵 ^ l.2.parts.card * 𝔮 ^ l.1 := by
  rw [inv_tprod_one_sub_eq_partitionsLengthGenFun, hasSum_partitionsLengthGenFun.tsum_eq]

/-- The `k`-th term of Proposition 1.8.6(a), read in `(ℚ⟦x⟧)⟦q⟧`: it is `x ^ k` times the
generating function of partitions with exactly `k` parts. -/
theorem X_pow_mul_X_pow_mul_inv_prod_eq (k : ℕ) :
    𝔵 ^ k * 𝔮 ^ k * (∏ i ∈ range k, (1 - 𝔮 ^ (i + 1)))⁻¹ =
      qOuterEquiv.symm (PowerSeries.C (X 0 : MvPowerSeries (Fin 1) ℚ) ^ k *
        PowerSeries.map (MvPowerSeries.C : ℚ →+* MvPowerSeries (Fin 1) ℚ)
          (PowerSeries.mk fun n => (numPartitionsParts n k : ℚ))) := by
  have hinv : (∏ i ∈ range k, (1 - 𝔮 ^ (i + 1)))⁻¹ =
      qOuterEquiv.symm (PowerSeries.map (MvPowerSeries.C : ℚ →+* MvPowerSeries (Fin 1) ℚ)
        (∏ i ∈ range k, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (i + 1)))⁻¹) := by
    refine inv_eq_of_mul_eq_one_of_mvPowerSeries ?_
    apply qOuterEquiv.symm.symm.injective
    rw [AlgEquiv.symm_symm, map_mul, map_one, AlgEquiv.apply_symm_apply, ← qOuterEquiv_symm_X]
    simp only [map_prod, map_sub, map_one, map_pow, AlgEquiv.apply_symm_apply]
    rw [← PowerSeries.map_X (MvPowerSeries.C : ℚ →+* MvPowerSeries (Fin 1) ℚ)]
    simp only [← map_pow,
      ← map_one (PowerSeries.map (MvPowerSeries.C : ℚ →+* MvPowerSeries (Fin 1) ℚ)),
      ← map_sub, ← map_prod, ← map_mul]
    rw [PowerSeries.inv_mul_cancel _ (by simp [map_prod]), map_one]
  rw [powerSeries_numPartitionsParts_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    PowerSeries.map_X, qOuterEquiv_symm_C_X, qOuterEquiv_symm_X, ← hinv, mul_assoc]

/-- The coefficient of `x ^ a q ^ b` in `x ^ k F(q)`, for `F ∈ ℚ⟦q⟧`, is the coefficient of
`q ^ b` in `F` if `a = k`, and `0` otherwise. -/
theorem coeff_qOuterEquiv_symm_C_X_pow_mul_map (k : ℕ) (F : PowerSeries ℚ) (d : Fin 2 →₀ ℕ) :
    coeff d (qOuterEquiv.symm (PowerSeries.C (X 0 : MvPowerSeries (Fin 1) ℚ) ^ k *
        PowerSeries.map (MvPowerSeries.C : ℚ →+* MvPowerSeries (Fin 1) ℚ) F)) =
      if k = d 0 then PowerSeries.coeff (d 1) F else 0 := by
  rw [coeff_qOuterEquiv_symm, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    mul_comm, coeff_C_mul, coeff_X_pow]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (by simpa using h1.symm) h2
  · exact absurd (by simp [h2]) h1
  · simp

/-- **Proposition 1.8.6(a)**, (1.82):
`1 / ∏_{i ≥ 1} (1 - x q ^ i) = ∑_{k ≥ 0} x ^ k q ^ k / ((1 - q) ⋯ (1 - q ^ k))`, the product
and the series converging. -/
@[enumerative_combinatorics "prop_1_8_6a"]
theorem inv_tprod_one_sub_eq_tsum :
    Multipliable (fun i : ℕ => 1 - 𝔵 * 𝔮 ^ (i + 1)) ∧
      HasSum (fun k : ℕ => 𝔵 ^ k * 𝔮 ^ k * (∏ i ∈ range k, (1 - 𝔮 ^ (i + 1)))⁻¹)
        (∏' i : ℕ, (1 - 𝔵 * 𝔮 ^ (i + 1)))⁻¹ := by
  refine ⟨multipliable_one_sub_X_mul_X_pow, ?_⟩
  rw [inv_tprod_one_sub_eq_partitionsLengthGenFun, hasSum_iff_hasSum_coeff]
  intro d
  simp_rw [X_pow_mul_X_pow_mul_inv_prod_eq, coeff_qOuterEquiv_symm_C_X_pow_mul_map,
    PowerSeries.coeff_mk, coeff_partitionsLengthGenFun]
  have h := hasSum_single (f := fun i : ℕ =>
    if i = d 0 then (numPartitionsParts (d 1) i : ℚ) else 0) (d 0) fun k hk => if_neg hk
  rwa [if_pos rfl] at h

/-- The partition (of the sum of its elements) with a given multiset of positive parts. -/
def partitionOfParts (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) : Σ n, Nat.Partition n :=
  ⟨s.sum, ⟨s, fun hx => hs _ hx, rfl⟩⟩

/-- `partitionOfParts s hs` is the partition `l` iff `s` is the multiset of parts of `l`. -/
theorem partitionOfParts_eq_iff {s : Multiset ℕ} {hs : ∀ x ∈ s, 0 < x}
    {l : Σ n, Nat.Partition n} : partitionOfParts s hs = l ↔ s = l.2.parts := by
  constructor
  · rintro rfl
    rfl
  · rintro rfl
    obtain ⟨n, p, hp, rfl⟩ := l
    rfl

/-- `#{x ∈ s : x ≥ k} = #{x ∈ s : x = k} + #{x ∈ s : x > k}`. -/
theorem card_filter_le_eq_count_add (s : Multiset ℕ) (k : ℕ) :
    (s.filter (k ≤ ·)).card = s.count k + (s.filter (k < ·)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Multiset.filter_cons, Multiset.card_add]
    split_ifs <;> simp <;> omega

/-- The rank of `λ` is `k` iff at least `k` parts are `≥ k` and at most `k` parts are `> k`. -/
theorem partitionRank_eq_iff {n : ℕ} (l : Nat.Partition n) (k : ℕ) :
    partitionRank l = k ↔
      k ≤ (l.parts.filter (k ≤ ·)).card ∧ (l.parts.filter (k < ·)).card ≤ k := by
  have hP : ∀ i, (i ≤ partitionPart l (i - 1) ↔ i ≤ (l.parts.filter (i ≤ ·)).card) := by
    intro i
    rcases i with _ | i
    · simp
    · simp only [Nat.add_sub_cancel]
      exact Nat.succ_le_iff.trans (lt_card_filter_parts_iff l i i).symm
  have hmono : ∀ i j, i ≤ j → (l.parts.filter (j ≤ ·)).card ≤ (l.parts.filter (i ≤ ·)).card :=
    fun i j hij => Multiset.card_le_card
      (Multiset.monotone_filter_right _ fun b hb => le_trans hij hb)
  have hcard : ∀ i, (l.parts.filter (i ≤ ·)).card ≤ n := fun i =>
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_parts_le l)
  have hsucc : (l.parts.filter (k + 1 ≤ ·)).card = (l.parts.filter (k < ·)).card := rfl
  unfold partitionRank
  rw [Nat.findGreatest_eq_iff]
  simp only [hP]
  constructor
  · rintro ⟨hkn, hk, hgt⟩
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact Nat.zero_le _
      · exact hk hk0.ne'
    · by_cases hk1 : k + 1 ≤ n
      · have := hgt (Nat.lt_succ_self k) hk1
        simp only [Nat.succ_eq_add_one, hsucc] at this
        omega
      · have := hcard (k + 1)
        rw [hsucc] at this
        omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1.trans (hcard k), fun _ => h1, fun m hm _ => ?_⟩
    have := hmono (k + 1) m hm
    rw [hsucc] at this
    omega


/-- Gluing a `k × k` square onto `μ` (at most `k` parts, padded by zeros) and `ν` (parts `≤ k`):
the parts `μ_1 + k, …, μ_k + k` followed by the parts of `ν`. -/
def durfeeGlue (k : ℕ) (μ ν : Multiset ℕ) : Multiset ℕ :=
  μ.map (· + k) + Multiset.replicate (k - μ.card) k + ν

/-- The parts to the right of the Durfee square: `λ_i - k` for the parts `λ_i > k`. -/
def durfeeTop (k : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  (s.filter (k < ·)).map (· - k)

/-- The parts below the Durfee square: the parts `< k`, and the parts `= k` beyond the `k`-th. -/
def durfeeBot (k : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  s.filter (· < k) + Multiset.replicate (s.count k + (s.filter (k < ·)).card - k) k

section Durfee

variable {k : ℕ} {μ ν s : Multiset ℕ}

/-- The parts `> k` of `durfeeGlue k μ ν` are the `μ_i + k`. -/
theorem filter_lt_durfeeGlue (hμ : ∀ x ∈ μ, 0 < x) (hν : ∀ x ∈ ν, x ≤ k) :
    (durfeeGlue k μ ν).filter (k < ·) = μ.map (· + k) := by
  have h1 : (μ.map (· + k)).filter (k < ·) = μ.map (· + k) :=
    Multiset.filter_eq_self.mpr fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      have := hμ y hy
      omega
  have h2 : (Multiset.replicate (k - μ.card) k).filter (k < ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx => by
      rw [Multiset.mem_replicate] at hx
      omega
  have h3 : ν.filter (k < ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx => by
      have := hν x hx
      omega
  rw [durfeeGlue, Multiset.filter_add, Multiset.filter_add, h1, h2, h3, add_zero, add_zero]

/-- `durfeeTop` recovers `μ` from `durfeeGlue k μ ν`. -/
theorem durfeeTop_durfeeGlue (hμ : ∀ x ∈ μ, 0 < x) (hν : ∀ x ∈ ν, x ≤ k) :
    durfeeTop k (durfeeGlue k μ ν) = μ := by
  rw [durfeeTop, filter_lt_durfeeGlue hμ hν, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id μ]
  exact Multiset.map_congr rfl fun x _ => by simp

/-- The multiplicity of `k` in `durfeeGlue k μ ν` is `(k - ℓ(μ))` plus its multiplicity in `ν`. -/
theorem count_durfeeGlue (hμ : ∀ x ∈ μ, 0 < x) :
    (durfeeGlue k μ ν).count k = (k - μ.card) + ν.count k := by
  have h : (μ.map (· + k)).count k = 0 := Multiset.count_eq_zero.mpr fun hx => by
    obtain ⟨y, hy, hyk⟩ := Multiset.mem_map.mp hx
    have := hμ y hy
    omega
  rw [durfeeGlue, Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self, h,
    zero_add]

/-- `durfeeBot` recovers `ν` from `durfeeGlue k μ ν`. -/
theorem durfeeBot_durfeeGlue (hμ : ∀ x ∈ μ, 0 < x) (hμk : μ.card ≤ k) (hν : ∀ x ∈ ν, x ≤ k) :
    durfeeBot k (durfeeGlue k μ ν) = ν := by
  have hlt : (durfeeGlue k μ ν).filter (· < k) = ν.filter (· < k) := by
    have h1 : (μ.map (· + k)).filter (· < k) = 0 := Multiset.filter_eq_nil.mpr fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      omega
    have h2 : (Multiset.replicate (k - μ.card) k).filter (· < k) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx => by
        rw [Multiset.mem_replicate] at hx
        omega
    rw [durfeeGlue, Multiset.filter_add, Multiset.filter_add, h1, h2, zero_add, zero_add]
  rw [durfeeBot, hlt, count_durfeeGlue hμ, filter_lt_durfeeGlue hμ hν, Multiset.card_map]
  ext x
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  split_ifs with h1 h2 h2
  · omega
  · omega
  · subst h2
    omega
  · have : x ∉ ν := fun hx => by
      have := hν x hx
      omega
    simp [Multiset.count_eq_zero.mpr this]

/-- If at least `k` elements of `s` are `≥ k` and at most `k` are `> k`, gluing `durfeeTop k s`
and `durfeeBot k s` onto a `k × k` square recovers `s`. -/
theorem durfeeGlue_durfeeTop_durfeeBot (h2 : (s.filter (k < ·)).card ≤ k)
    (h1 : k ≤ (s.filter (k ≤ ·)).card) :
    durfeeGlue k (durfeeTop k s) (durfeeBot k s) = s := by
  have hc := card_filter_le_eq_count_add s k
  have htop : (durfeeTop k s).map (· + k) = s.filter (k < ·) := by
    rw [durfeeTop, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (s.filter (k < ·))]
    exact Multiset.map_congr rfl fun x hx => by
      have := (Multiset.mem_filter.mp hx).2
      simp only [Function.comp_apply, id]
      omega
  rw [durfeeGlue, htop, durfeeTop, Multiset.card_map, durfeeBot]
  ext x
  simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  split_ifs <;> subst_vars <;> omega

/-- If `μ` and `ν` have positive elements, so does `durfeeGlue k μ ν`. -/
theorem durfeeGlue_pos (hμ : ∀ x ∈ μ, 0 < x) (hν : ∀ x ∈ ν, 0 < x) :
    ∀ x ∈ durfeeGlue k μ ν, 0 < x := by
  intro x hx
  simp only [durfeeGlue, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at hx
  rcases hx with (⟨y, hy, rfl⟩ | ⟨h, rfl⟩) | hx
  · have := hμ y hy
    omega
  · omega
  · exact hν x hx

/-- If `ℓ(μ) ≤ k`, then `durfeeGlue k μ ν` has `k + ℓ(ν)` elements. -/
theorem card_durfeeGlue (hμk : μ.card ≤ k) : (durfeeGlue k μ ν).card = k + ν.card := by
  simp only [durfeeGlue, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
  omega

/-- If `ℓ(μ) ≤ k`, then `durfeeGlue k μ ν` sums to `k ^ 2 + |μ| + |ν|`. -/
theorem sum_durfeeGlue (hμk : μ.card ≤ k) :
    (durfeeGlue k μ ν).sum = k ^ 2 + μ.sum + ν.sum := by
  simp only [durfeeGlue, Multiset.sum_add, Multiset.sum_map_add, Multiset.map_id',
    Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
  have : (k - μ.card) * k + μ.card * k = k ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel hμk, sq]
  rw [← this]
  ring

/-- At most `k` elements of `durfeeGlue k μ ν` are `> k`. -/
theorem card_filter_lt_durfeeGlue (hμ : ∀ x ∈ μ, 0 < x) (hμk : μ.card ≤ k)
    (hν : ∀ x ∈ ν, x ≤ k) : ((durfeeGlue k μ ν).filter (k < ·)).card ≤ k := by
  rwa [filter_lt_durfeeGlue hμ hν, Multiset.card_map]

/-- At least `k` elements of `durfeeGlue k μ ν` are `≥ k`. -/
theorem le_card_filter_durfeeGlue (hμ : ∀ x ∈ μ, 0 < x) (hν : ∀ x ∈ ν, x ≤ k) :
    k ≤ ((durfeeGlue k μ ν).filter (k ≤ ·)).card := by
  rw [card_filter_le_eq_count_add, count_durfeeGlue hμ, filter_lt_durfeeGlue hμ hν,
    Multiset.card_map]
  omega

/-- Every element of `durfeeTop k s` is positive. -/
theorem durfeeTop_pos : ∀ x ∈ durfeeTop k s, 0 < x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  have := (Multiset.mem_filter.mp hy).2
  omega

/-- If `s` has positive elements, at most `k` of them `> k`, then `durfeeBot k s` has positive
elements. -/
theorem durfeeBot_pos (hs : ∀ x ∈ s, 0 < x) (h2 : (s.filter (k < ·)).card ≤ k) :
    ∀ x ∈ durfeeBot k s, 0 < x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · exact hs x (Multiset.mem_filter.mp hx).1
  · rw [Multiset.mem_replicate] at hx
    obtain ⟨hn, rfl⟩ := hx
    by_contra h0
    obtain rfl : x = 0 := by omega
    have : s.count 0 = 0 := Multiset.count_eq_zero.mpr fun h => (hs 0 h).ne rfl
    omega

/-- Every element of `durfeeBot k s` is at most `k`. -/
theorem durfeeBot_le : ∀ x ∈ durfeeBot k s, x ≤ k := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · exact (Multiset.mem_filter.mp hx).2.le
  · exact ((Multiset.mem_replicate.mp hx).2).le

end Durfee

/-- Removing the Durfee square of a partition of rank `k`: the bijection between pairs
`(μ, ν)`, `μ` with at most `k` parts and `ν` with every part at most `k`, and partitions of
rank `k`. -/
def durfeeEquiv (k : ℕ) :
    {l : Σ n, Nat.Partition n // l.2.parts.card ≤ k} ×
        {l : Σ n, Nat.Partition n // ∀ i ∈ l.2.parts, i ≤ k} ≃
      {l : Σ n, Nat.Partition n // partitionRank l.2 = k} where
  toFun p := ⟨partitionOfParts (durfeeGlue k p.1.1.2.parts p.2.1.2.parts)
      (durfeeGlue_pos (fun _ hx => p.1.1.2.parts_pos hx) (fun _ hx => p.2.1.2.parts_pos hx)),
    (partitionRank_eq_iff _ k).mpr
      ⟨le_card_filter_durfeeGlue (fun _ hx => p.1.1.2.parts_pos hx) p.2.2,
        card_filter_lt_durfeeGlue (fun _ hx => p.1.1.2.parts_pos hx) p.1.2 p.2.2⟩⟩
  invFun l :=
    (⟨partitionOfParts (durfeeTop k l.1.2.parts) durfeeTop_pos, by
        change (durfeeTop k l.1.2.parts).card ≤ k
        rw [durfeeTop, Multiset.card_map]
        exact ((partitionRank_eq_iff _ k).mp l.2).2⟩,
      ⟨partitionOfParts (durfeeBot k l.1.2.parts)
        (durfeeBot_pos (fun _ hx => l.1.2.parts_pos hx) ((partitionRank_eq_iff _ k).mp l.2).2),
        durfeeBot_le⟩)
  left_inv p := by
    obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := p
    ext1
    · exact Subtype.ext (partitionOfParts_eq_iff.mpr
        (durfeeTop_durfeeGlue (fun _ hx => μ.2.parts_pos hx) hν))
    · exact Subtype.ext (partitionOfParts_eq_iff.mpr
        (durfeeBot_durfeeGlue (fun _ hx => μ.2.parts_pos hx) hμ hν))
  right_inv l := by
    obtain ⟨l, hl⟩ := l
    have h := (partitionRank_eq_iff _ k).mp hl
    exact Subtype.ext (partitionOfParts_eq_iff.mpr (durfeeGlue_durfeeTop_durfeeBot h.2 h.1))


/-- Adding parts equal to `k + 1`: partitions with parts `≤ k`, together with a multiplicity
`m`, are the partitions with parts `≤ k + 1`. -/
def partsLeSuccEquiv (k : ℕ) :
    {l : Σ n, Nat.Partition n // ∀ i ∈ l.2.parts, i ≤ k} × ℕ ≃
      {l : Σ n, Nat.Partition n // ∀ i ∈ l.2.parts, i ≤ k + 1} where
  toFun p := ⟨partitionOfParts (p.1.1.2.parts + Multiset.replicate p.2 (k + 1)) (by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact p.1.1.2.parts_pos hx
      · rw [(Multiset.mem_replicate.mp hx).2]
        omega), by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact (p.1.2 x hx).trans (Nat.le_succ k)
      · exact (Multiset.mem_replicate.mp hx).2.le⟩
  invFun l := (⟨partitionOfParts (l.1.2.parts.filter (· ≤ k))
      (fun _ hx => l.1.2.parts_pos (Multiset.mem_filter.mp hx).1),
      fun _ hx => (Multiset.mem_filter.mp hx).2⟩, l.1.2.parts.count (k + 1))
  left_inv p := by
    obtain ⟨⟨ν, hν⟩, m⟩ := p
    have h1 : (ν.2.parts + Multiset.replicate m (k + 1)).filter (· ≤ k) = ν.2.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hν,
        Multiset.filter_eq_nil.mpr fun x hx => by
          rw [(Multiset.mem_replicate.mp hx).2]
          omega, add_zero]
    have h2 : (ν.2.parts + Multiset.replicate m (k + 1)).count (k + 1) = m := by
      rw [Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero.mpr fun hx => by
          have := hν _ hx
          omega, zero_add]
    ext1
    · exact Subtype.ext (partitionOfParts_eq_iff.mpr h1)
    · exact h2
  right_inv l := by
    obtain ⟨l, hl⟩ := l
    refine Subtype.ext (partitionOfParts_eq_iff.mpr ?_)
    change l.2.parts.filter (· ≤ k) + Multiset.replicate (l.2.parts.count (k + 1)) (k + 1) =
      l.2.parts
    ext x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases h1 : x ≤ k
    · rw [if_pos h1, if_neg (by omega), add_zero]
    · rw [if_neg h1, zero_add]
      by_cases h2 : k + 1 = x
      · rw [if_pos h2, h2]
      · rw [if_neg h2]
        have : x ∉ l.2.parts := fun hx => by
          have := hl x hx
          omega
        exact (Multiset.count_eq_zero.mpr this).symm

/-- Conjugation: partitions with at most `k` parts and partitions with every part at most `k`. -/
def partitionConjugateEquiv (k : ℕ) :
    {l : Σ n, Nat.Partition n // l.2.parts.card ≤ k} ≃
      {l : Σ n, Nat.Partition n // ∀ i ∈ l.2.parts, i ≤ k} where
  toFun l := ⟨⟨l.1.1, partitionConjugate l.1.2⟩,
    (card_parts_le_iff_partitionConjugate l.1.2 k).mp l.2⟩
  invFun l := ⟨⟨l.1.1, partitionConjugate l.1.2⟩, by
    rw [card_parts_le_iff_partitionConjugate, partitionConjugate_partitionConjugate]
    exact l.2⟩
  left_inv l := by
    obtain ⟨⟨n, l⟩, hl⟩ := l
    simp [partitionConjugate_partitionConjugate]
  right_inv l := by
    obtain ⟨⟨n, l⟩, hl⟩ := l
    simp [partitionConjugate_partitionConjugate]

/-- Partitions of size at most `N` form a finite set. -/
theorem finite_setOf_fst_le (N : ℕ) : {l : Σ n, Nat.Partition n | l.1 ≤ N}.Finite := by
  refine (Set.finite_iUnion fun n : Fin (N + 1) =>
    Set.finite_range (Sigma.mk (β := Nat.Partition) n.1)).subset ?_
  rintro ⟨n, l⟩ hn
  exact Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn⟩, l, rfl⟩

/-- A family of power series in `ℚ⟦x, q⟧` is summable if the `i`-th term is divisible by
`q ^ w i` and only finitely many `i` have `w i ≤ N`, for every `N`. -/
theorem summable_of_X_pow_dvd {ι : Type*} (F : ι → MvPowerSeries (Fin 2) ℚ) (w : ι → ℕ)
    (hw : ∀ N, {i | w i ≤ N}.Finite) (hF : ∀ i, 𝔮 ^ w i ∣ F i) : Summable F := by
  rw [summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  refine (hw (d 1)).subset fun i hi => ?_
  by_contra h
  exact hi (MvPowerSeries.X_pow_dvd_iff.mp (hF i) d (by simpa using h))

/-- The geometric series `∑_m (c q ^ (i+1)) ^ m = 1 / (1 - c q ^ (i+1))`. -/
theorem hasSum_pow_mul_X_pow (c : MvPowerSeries (Fin 2) ℚ) (i : ℕ) :
    HasSum (fun m : ℕ => (c * 𝔮 ^ (i + 1)) ^ m) (1 - c * 𝔮 ^ (i + 1))⁻¹ := by
  have h0 : constantCoeff (c * 𝔮 ^ (i + 1)) = 0 := by simp
  have hs := summable_pow_of_constantCoeff_eq_zero h0
  convert hs.hasSum
  rw [eq_comm, MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [h0])]
  exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0

/-- The inverse of `1` in `ℚ⟦x, q⟧` is `1`. -/
theorem inv_one_mvPowerSeries : (1 : MvPowerSeries (Fin 2) ℚ)⁻¹ = 1 :=
  ((MvPowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr (mul_one 1)).symm

/-- `∑_{ν : parts ≤ k} c ^ ℓ(ν) q ^ |ν| = 1 / ((1 - c q) ⋯ (1 - c q ^ k))`. -/
theorem hasSum_parts_le (c : MvPowerSeries (Fin 2) ℚ) (k : ℕ) :
    HasSum (fun l : {l : Σ n, Nat.Partition n // ∀ i ∈ l.2.parts, i ≤ k} =>
        c ^ l.1.2.parts.card * 𝔮 ^ l.1.1) (∏ i ∈ range k, (1 - c * 𝔮 ^ (i + 1)))⁻¹ := by
  induction k with
  | zero =>
    let l₀ : {l : Σ n, Nat.Partition n // ∀ i ∈ l.2.parts, i ≤ 0} :=
      ⟨partitionOfParts 0 (by simp), by simp [partitionOfParts]⟩
    have hsub : ∀ l, l = l₀ := by
      intro l
      refine Subtype.ext (partitionOfParts_eq_iff.mpr ?_).symm
      exact (Multiset.eq_zero_of_forall_notMem fun x hx =>
        (l.1.2.parts_pos hx).ne' (Nat.le_zero.mp (l.2 x hx))).symm
    rw [prod_range_zero, inv_one_mvPowerSeries]
    convert hasSum_single l₀ fun b hb => absurd (hsub b) hb
    simp [l₀, partitionOfParts]
  | succ k ih =>
    have hprod := ih.mul (hasSum_pow_mul_X_pow c k) (by
      refine summable_of_X_pow_dvd _ (fun p => p.1.1.1 + p.2 * (k + 1)) (fun N => ?_)
        fun p => ⟨c ^ p.1.1.2.parts.card * c ^ p.2, by ring⟩
      refine (((finite_setOf_fst_le N).preimage Subtype.val_injective.injOn).prod
        (Set.finite_Iic N)).subset ?_
      rintro ⟨l, m⟩ h
      simp only [Set.mem_ofPred_eq] at h
      simp only [Set.mem_prod, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic]
      constructor <;> nlinarith)
    rw [← (partsLeSuccEquiv k).hasSum_iff, prod_range_succ, MvPowerSeries.mul_inv_rev, mul_comm]
    have hf : (fun l : {l : Σ n, Nat.Partition n // ∀ i ∈ l.2.parts, i ≤ k + 1} =>
        c ^ l.1.2.parts.card * 𝔮 ^ l.1.1) ∘ partsLeSuccEquiv k =
        fun p => c ^ p.1.1.2.parts.card * 𝔮 ^ p.1.1.1 * (c * 𝔮 ^ (k + 1)) ^ p.2 := by
      funext p
      simp only [Function.comp_apply, partsLeSuccEquiv, Equiv.coe_fn_mk, partitionOfParts,
        Multiset.card_add, Multiset.card_replicate, Multiset.sum_add, Multiset.sum_replicate,
        smul_eq_mul, p.1.1.2.parts_sum]
      ring
    rwa [hf]

/-- `∑_{μ : ℓ(μ) ≤ k} q ^ |μ| = 1 / ((1 - q) ⋯ (1 - q ^ k))`. -/
theorem hasSum_card_parts_le (k : ℕ) :
    HasSum (fun l : {l : Σ n, Nat.Partition n // l.2.parts.card ≤ k} => 𝔮 ^ l.1.1)
      (∏ i ∈ range k, (1 - 𝔮 ^ (i + 1)))⁻¹ := by
  have h := hasSum_parts_le 1 k
  rw [← (partitionConjugateEquiv k).hasSum_iff] at h
  simpa [partitionConjugateEquiv, Function.comp_def] using h

/-- Removing the Durfee square: `∑_{rank λ = k} x ^ ℓ(λ) q ^ |λ| =
x ^ k q ^ (k ^ 2) / ((1 - q) ⋯ (1 - q ^ k) (1 - x q) ⋯ (1 - x q ^ k))`. -/
@[enumerative_combinatorics "lem_1_8_p73_durfee_gf"]
theorem tsum_partitionRank_eq (k : ℕ) :
    ∑' l : {l : Σ n, Nat.Partition n // partitionRank l.2 = k}, 𝔵 ^ l.1.2.parts.card * 𝔮 ^ l.1.1 =
      𝔵 ^ k * 𝔮 ^ (k ^ 2) *
        ((∏ i ∈ range k, (1 - 𝔮 ^ (i + 1))) * ∏ i ∈ range k, (1 - 𝔵 * 𝔮 ^ (i + 1)))⁻¹ := by
  have hAB := ((hasSum_card_parts_le k).mul (hasSum_parts_le 𝔵 k) (by
      refine summable_of_X_pow_dvd _ (fun p => p.1.1.1 + p.2.1.1) (fun N => ?_)
        fun p => ⟨𝔵 ^ p.2.1.2.parts.card, by ring⟩
      refine (((finite_setOf_fst_le N).preimage Subtype.val_injective.injOn).prod
        ((finite_setOf_fst_le N).preimage Subtype.val_injective.injOn)).subset ?_
      rintro ⟨l, m⟩ h
      simp only [Set.mem_ofPred_eq] at h
      simp only [Set.mem_prod, Set.mem_preimage, Set.mem_ofPred_eq]
      omega)).mul_left (𝔵 ^ k * 𝔮 ^ (k ^ 2))
  refine HasSum.tsum_eq ?_
  rw [← (durfeeEquiv k).hasSum_iff, MvPowerSeries.mul_inv_rev,
    mul_comm (∏ i ∈ range k, (1 - 𝔵 * 𝔮 ^ (i + 1)))⁻¹]
  have hf : (fun l : {l : Σ n, Nat.Partition n // partitionRank l.2 = k} =>
      𝔵 ^ l.1.2.parts.card * 𝔮 ^ l.1.1) ∘ durfeeEquiv k =
      fun p => 𝔵 ^ k * 𝔮 ^ (k ^ 2) * (𝔮 ^ p.1.1.1 * (𝔵 ^ p.2.1.2.parts.card * 𝔮 ^ p.2.1.1)) := by
    funext p
    simp only [Function.comp_apply, durfeeEquiv, Equiv.coe_fn_mk, partitionOfParts]
    rw [card_durfeeGlue p.1.2, sum_durfeeGlue p.1.2, p.1.1.2.parts_sum, p.2.1.2.parts_sum]
    ring
  rwa [hf]

/-- **Proposition 1.8.6(b)**: `1 / ∏_{i ≥ 1} (1 - x q ^ i) =
∑_{k ≥ 0} x ^ k q ^ (k ^ 2) / ((1 - q) ⋯ (1 - q ^ k) (1 - x q) ⋯ (1 - x q ^ k))`, the product and
the series converging. -/
@[enumerative_combinatorics "prop_1_8_6b"]
theorem inv_tprod_one_sub_eq_tsum_durfee :
    Multipliable (fun i : ℕ => 1 - 𝔵 * 𝔮 ^ (i + 1)) ∧
      HasSum (fun k : ℕ => 𝔵 ^ k * 𝔮 ^ (k ^ 2) *
          ((∏ i ∈ range k, (1 - 𝔮 ^ (i + 1))) * ∏ i ∈ range k, (1 - 𝔵 * 𝔮 ^ (i + 1)))⁻¹)
        (∏' i : ℕ, (1 - 𝔵 * 𝔮 ^ (i + 1)))⁻¹ := by
  refine ⟨multipliable_one_sub_X_mul_X_pow, ?_⟩
  have hg : Summable fun l : (Σ n, Nat.Partition n) => 𝔵 ^ l.2.parts.card * 𝔮 ^ l.1 :=
    summable_of_X_pow_dvd _ (fun l => l.1) finite_setOf_fst_le fun _ => dvd_mul_left _ _
  rw [inv_tprod_one_sub_eq_tsum_partitions]
  have h := hg.hasSum
  rw [← (Equiv.sigmaFiberEquiv fun l : (Σ n, Nat.Partition n) =>
    partitionRank l.2).hasSum_iff] at h
  refine h.sigma fun k => ?_
  have hk : Summable fun l : {l : Σ n, Nat.Partition n // partitionRank l.2 = k} =>
      𝔵 ^ l.1.2.parts.card * 𝔮 ^ l.1.1 :=
    summable_of_X_pow_dvd _ (fun l => l.1.1)
      (fun N => (finite_setOf_fst_le N).preimage Subtype.val_injective.injOn)
      fun _ => dvd_mul_left _ _
  have hk' := hk.hasSum
  rw [tsum_partitionRank_eq k] at hk'
  exact hk'

end TwoVariables

end EnumerativeCombinatorics
