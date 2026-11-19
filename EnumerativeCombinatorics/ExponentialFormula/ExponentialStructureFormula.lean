/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.ExponentialFormula.ExponentialStructureType
public import EnumerativeCombinatorics.Counting.SetPartitionBlockType
public import EnumerativeCombinatorics.PowerSeries.EGFOperations
public import EnumerativeCombinatorics.ExponentialFormula.PartitionSumRelabel
public import EnumerativeCombinatorics.ExponentialFormula.PermutationFormula

/-!
# The compositional formula for exponential structures

Lemma 5.5.3, Theorem 5.5.4 and Corollary 5.5.5 of Stanley, *Enumerative Combinatorics* Vol. 2
(pp. 46-48): the number of elements of `Q n` of a given type, and the compositional and
exponential formulas for the generating function `∑ h(n) xⁿ / (n! M(n))`, with the two auxiliary
counts used in the proof of Lemma 5.5.3.

## Main results

* `IsExponentialStructure.ncard_expType_mul_prod`: Lemma 5.5.3, proved by counting the pairs
  `ρ ≤ π` with `ρ` minimal and `π` of type `λ` in two ways.
* `IsExponentialStructure.denomEGF_eq_subst`: Theorem 5.5.4, deduced from the compositional
  formula `egf_eq_subst_of_partitionSum` applied to `n ↦ f(n) / M(n)`, grouping both sums by type.
* `IsExponentialStructure.denomEGF_eq_exp_subst`: Corollary 5.5.5, the case `g = 1`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

universe u

/-- The minimal elements of a finite product of finite posets (proof of Lemma 5.5.3, p. 47):
their number is the product of the numbers of minimal elements of the factors. -/
@[enumerative_combinatorics "lem_5_5_p47_min_pi"]
theorem ncard_setOf_isMin_pi {m : ℕ} (P : Fin m → Type*) [∀ j, PartialOrder (P j)]
    [∀ j, Finite (P j)] :
    {x : (j : Fin m) → P j | IsMin x}.ncard = ∏ j, {z : P j | IsMin z}.ncard := by
  rw [← Nat.card_coe_set_eq]
  have e : {x : (j : Fin m) → P j | IsMin x} ≃ ((j : Fin m) → {z : P j // IsMin z}) :=
    (Equiv.subtypeEquivRight isMin_pi_iff).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun j _ => Nat.card_coe_set_eq {z : P j | IsMin z}

/-- An element of a lower interval `Set.Iic a` is minimal there if and only if it is minimal in
the ambient poset. -/
theorem isMin_coe_Iic_iff {P : Type*} [PartialOrder P] {a : P} (x : Set.Iic a) :
    IsMin x ↔ IsMin (x : P) := by
  refine ⟨fun hx y hy => ?_, fun hx y hy => hx hy⟩
  exact hx (show (⟨y, hy.trans x.2⟩ : Set.Iic a) ≤ x from hy)

/-- For a partition `μ` of `n`, the product `∏_{1 ≤ i ≤ n} f(i)^{aᵢ}`, with `aᵢ` the multiplicity
of `i` in `μ`, is the product of `f` over the parts of `μ`. -/
theorem prod_Icc_pow_count_parts {M : Type*} [CommMonoid M] {n : ℕ}
    (μ : Nat.Partition n) (f : ℕ → M) :
    ∏ i ∈ Icc 1 n, f i ^ μ.parts.count i = (μ.parts.map f).prod := by
  rw [Finset.prod_multiset_map_count]
  refine (prod_subset (fun i hi => ?_) fun i _ hi => ?_).symm
  · rw [Multiset.mem_toFinset] at hi
    exact mem_Icc.2 ⟨μ.parts_pos hi, μ.le_of_mem_parts hi⟩
  · rw [Multiset.count_eq_zero.2 (by simpa using hi), pow_zero]

variable {Q : ℕ → Type u} [∀ n, PartialOrder (Q n)] [∀ n, Fintype (Q n)]

omit [∀ n, Fintype (Q n)] in
/-- In an exponential structure, `M(n) ≥ 1` for every `n`: `Q n` is finite and nonempty, so it
has a minimal element. -/
theorem IsExponentialStructure.denomSeq_pos [∀ n, Finite (Q n)] (hQ : IsExponentialStructure Q)
    (n : ℕ) : 0 < denomSeq Q n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [denomSeq]
  rw [denomSeq, if_neg hn.ne', Set.ncard_pos (Set.toFinite _)]
  obtain ⟨t, -⟩ := hQ.exists_greatest n hn
  obtain ⟨y, -, hy⟩ := (Finite.to_wellFoundedLT (α := Q n)).wf.has_min Set.univ ⟨t, trivial⟩
  exact ⟨y, fun z hz => not_lt_iff_le_imp_ge.1 (hy z trivial) hz⟩

omit [∀ n, Fintype (Q n)] in
/-- First count in the proof of Lemma 5.5.3: above a minimal `ρ ∈ Q n` there are as many elements
of type `μ` as there are partitions of `[n]` of type `μ`, since `[ρ, 1̂] ≅ Π_n` and the type is
read off from this isomorphism. -/
theorem IsExponentialStructure.card_expType_Ici_eq_card_blockType [∀ n, Finite (Q n)]
    (hQ : IsExponentialStructure Q) {n : ℕ} (hn : 0 < n) (μ : Nat.Partition n) {ρ : Q n}
    (hρ : IsMin ρ) :
    Nat.card {π : Q n // expType π = μ ∧ ρ ≤ π} =
      Nat.card {σ : SetPartitionLattice n // (Finpartition.blockType σ).parts = μ.parts} := by
  obtain ⟨t, ht⟩ := hQ.exists_greatest n hn
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Icc_of_isMin hn hρ ht
  have wd := hQ.expType_parts_eq_map_card hn t ht
  refine Nat.card_congr
    { toFun := fun π => ⟨e ⟨π.1, π.2.2, ht _⟩,
        (wd π.1 ρ hρ π.2.2 e).symm.trans (congrArg Nat.Partition.parts π.2.1)⟩
      invFun := fun σ => ⟨(e.symm σ).1, Nat.Partition.ext ?_, (e.symm σ).2.1⟩
      left_inv := fun π => Subtype.ext (by simp)
      right_inv := fun σ => Subtype.ext (e.apply_symm_apply σ.1) }
  rw [wd _ ρ hρ (e.symm σ).2.1 e, show (⟨(e.symm σ).1, (e.symm σ).2.1, ht _⟩ : Set.Icc ρ t) =
    e.symm σ from rfl, e.apply_symm_apply]
  exact σ.2

omit [∀ n, Fintype (Q n)] in
/-- Second count in the proof of Lemma 5.5.3: below `π ∈ Q n` of type `μ` there are
`∏ⱼ M(bⱼ)` minimal elements, the product over the parts `bⱼ` of `μ`, since
`Λ_π ≅ Q_{b₁} × ⋯ × Q_{b_m}`. -/
theorem IsExponentialStructure.card_isMin_Iic_eq_prod_denomSeq [∀ n, Finite (Q n)]
    (hQ : IsExponentialStructure Q) {n : ℕ} (hn : 0 < n) (π : Q n) :
    Nat.card {ρ : Q n // IsMin ρ ∧ ρ ≤ π} = ((expType π).parts.map (denomSeq Q)).prod := by
  obtain ⟨-, m, b, -, -, hb, -, hbμ, -, ⟨φ⟩⟩ := hQ.exists_realization_expType hn π
  let E₁ : {ρ : Q n // IsMin ρ ∧ ρ ≤ π} ≃ {x : Set.Iic π // IsMin x} :=
    { toFun := fun ρ => ⟨⟨ρ.1, ρ.2.2⟩, (isMin_coe_Iic_iff _).2 ρ.2.1⟩
      invFun := fun x => ⟨x.1.1, (isMin_coe_Iic_iff _).1 x.2, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E₂ : {x : Set.Iic π // IsMin x} ≃ {y : (j : Fin m) → Q (b j) | IsMin y} :=
    φ.toEquiv.subtypeEquiv fun x => φ.isMin_apply.symm
  rw [Nat.card_congr (E₁.trans E₂), Nat.card_coe_set_eq,
    ncard_setOf_isMin_pi, ← hbμ, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [denomSeq, (hb j).ne']

omit [∀ n, Fintype (Q n)] in
/-- Lemma 5.5.3 (p. 46), cleared of denominators: for `n ≥ 1` and a partition `λ` of `n` with
`aᵢ` parts equal to `i`, `#{π ∈ Q n : type π = λ} · ∏ᵢ (i!)^{aᵢ} aᵢ! M(i)^{aᵢ} = n! M(n)`. -/
@[enumerative_combinatorics "lem_5_5_3"]
theorem IsExponentialStructure.ncard_expType_mul_prod [∀ n, Finite (Q n)]
    (hQ : IsExponentialStructure Q) {n : ℕ} (hn : 0 < n) (μ : Nat.Partition n) :
    {π : Q n | expType π = μ}.ncard *
      ∏ i ∈ Icc 1 n, (i.factorial ^ μ.parts.count i * (μ.parts.count i).factorial *
        denomSeq Q i ^ μ.parts.count i) =
      n.factorial * denomSeq Q n := by
  classical
  let : ∀ k, Fintype (Q k) := fun k => Fintype.ofFinite _
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (· ≤ ·)
    (s := (univ.filter fun ρ : Q n => IsMin ρ)) (t := univ.filter fun π : Q n => expType π = μ)
  rw [Finset.sum_const_nat (m :=
      #{σ : SetPartitionLattice n | (Finpartition.blockType σ).parts = μ.parts}),
    Finset.sum_const_nat (m := (μ.parts.map (denomSeq Q)).prod)] at key
  rotate_left
  · intro π hπ
    rw [mem_filter] at hπ
    rw [bipartiteBelow, filter_filter, ← Fintype.card_subtype, Fintype.card_eq_nat_card,
      hQ.card_isMin_Iic_eq_prod_denomSeq hn, hπ.2]
  · intro ρ hρ
    rw [mem_filter] at hρ
    rw [bipartiteAbove, filter_filter, ← Fintype.card_subtype, ← Fintype.card_subtype,
      Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact hQ.card_expType_Ici_eq_card_blockType hn μ hρ.2
  have hA : #(univ.filter fun ρ : Q n => IsMin ρ) = denomSeq Q n := by
    rw [denomSeq, if_neg hn.ne', Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hB : {π : Q n | expType π = μ}.ncard = #(univ.filter fun π : Q n => expType π = μ) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [hB, prod_mul_distrib, prod_Icc_pow_count_parts, ← hA, ← card_blockType_eq_mul_prod n μ]
  linear_combination
    (∏ i ∈ Icc 1 n, (i.factorial ^ μ.parts.count i * (μ.parts.count i).factorial)) * key.symm

omit [∀ n, Fintype (Q n)] in
/-- Lemma 5.5.3 with denominators:
`#{π ∈ Q n : type π = λ} / M(n) = #{σ ∈ Π_n : type σ = λ} / ∏ⱼ M(bⱼ)`, the product over the
parts `bⱼ` of `λ`. -/
theorem IsExponentialStructure.ncard_expType_mul_inv [∀ n, Finite (Q n)]
    (hQ : IsExponentialStructure Q) {n : ℕ} (hn : 0 < n) (μ : Nat.Partition n) :
    ({π : Q n | expType π = μ}.ncard : ℚ) * (denomSeq Q n : ℚ)⁻¹ =
      (#{σ : SetPartitionLattice n | (Finpartition.blockType σ).parts = μ.parts} : ℚ) *
        ((μ.parts.map (denomSeq Q)).prod : ℚ)⁻¹ := by
  have h1 := hQ.ncard_expType_mul_prod hn μ
  rw [prod_mul_distrib, prod_Icc_pow_count_parts, ← card_blockType_eq_mul_prod n μ] at h1
  have hF : 0 < ∏ i ∈ Icc 1 n, (i.factorial ^ μ.parts.count i * (μ.parts.count i).factorial) :=
    prod_pos fun i _ => by positivity
  have hM := hQ.denomSeq_pos n
  have hP : 0 < (μ.parts.map (denomSeq Q)).prod := by
    rw [← prod_Icc_pow_count_parts]
    exact prod_pos fun i _ => pow_pos (hQ.denomSeq_pos i) _
  have h3 : {π : Q n | expType π = μ}.ncard * (μ.parts.map (denomSeq Q)).prod =
      #{σ : SetPartitionLattice n | (Finpartition.blockType σ).parts = μ.parts} *
        denomSeq Q n := by
    apply Nat.eq_of_mul_eq_mul_right hF
    linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast h3

omit [∀ n, Fintype (Q n)] in
/-- The generating function `∑ a(n) xⁿ / (n! M(n))` is the exponential generating function of
`n ↦ a(n) / M(n)`. -/
theorem denomEGF_eq_egf {K : Type*} [CommRing K] [Algebra ℚ K] (a : ℕ → K) :
    denomEGF Q a = egf fun n => algebraMap ℚ K ((denomSeq Q n : ℚ)⁻¹) * a n := by
  ext n
  simp only [denomEGF, egf, coeff_mk]
  rw [← mul_assoc, ← map_mul, one_div, mul_inv]

omit [∀ n, Fintype (Q n)] in
/-- Over the parts of a partition `μ`, the product of `M(i)⁻¹ f(i)` (with `f` replaced by `0` at
`0`) is `(∏ⱼ M(μⱼ))⁻¹ ∏ⱼ f(μⱼ)`. -/
theorem prod_map_inv_denomSeq_mul_ite {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ}
    (μ : Nat.Partition n) (f : ℕ → K) :
    (μ.parts.map fun i => algebraMap ℚ K ((denomSeq Q i : ℚ)⁻¹) * if i = 0 then 0 else f i).prod =
      algebraMap ℚ K (((μ.parts.map (denomSeq Q)).prod : ℚ)⁻¹) * (μ.parts.map f).prod := by
  rw [Multiset.map_congr rfl (g := fun i => algebraMap ℚ K ((denomSeq Q i : ℚ)⁻¹) * f i)
    fun i hi => by simp [(μ.parts_pos hi).ne'], Multiset.prod_map_mul]
  congr 1
  rw [Nat.cast_multiset_prod, ← Multiset.prod_map_inv, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  rfl

/-- Theorem 5.5.4 (p. 47), the compositional formula: if `g 0 = 1`, `h 0 = 1` and
`h n = ∑_{π ∈ Q n} f(1)^{a₁(π)} ⋯ f(n)^{aₙ(π)} g(|π|)` for `n ≥ 1`, then
`∑ h(n) xⁿ / (n! M(n)) = E_g(∑_{n ≥ 1} f(n) xⁿ / (n! M(n)))`. -/
@[enumerative_combinatorics "thm_5_5_4"]
theorem IsExponentialStructure.denomEGF_eq_subst (hQ : IsExponentialStructure Q) {K : Type*}
    [CommRing K] [Algebra ℚ K] (f g h : ℕ → K) (hg : g 0 = 1) (h0 : h 0 = 1)
    (hh : ∀ n, 0 < n →
      h n = ∑ π : Q n, ((expType π).parts.map f).prod * g (expRank π)) :
    denomEGF Q h = (egf g).subst (denomEGF Q fun n => if n = 0 then 0 else f n) := by
  classical
  rw [denomEGF_eq_egf, denomEGF_eq_egf]
  refine egf_eq_subst_of_partitionSum _ g _ (by simp) hg (by simp [denomSeq, h0])
    fun n hn => ?_
  set a : K := algebraMap ℚ K ((denomSeq Q n : ℚ)⁻¹)
  set f' : ℕ → K := fun i => algebraMap ℚ K ((denomSeq Q i : ℚ)⁻¹) * if i = 0 then 0 else f i
  let X : Nat.Partition n → K := fun μ => (μ.parts.map f).prod * g μ.parts.card
  let τ : SetPartitionLattice n → Nat.Partition n := fun σ =>
    { parts := σ.parts.val.map card
      parts_pos := (Finpartition.blockType σ).parts_pos
      parts_sum := (Finpartition.blockType σ).parts_sum.trans (Fintype.card_fin n) }
  have hL : ∀ μ, ∑ π ∈ univ.filter (fun π : Q n => expType π = μ),
      a * (((expType π).parts.map f).prod * g (expRank π)) =
        #(univ.filter fun π : Q n => expType π = μ) • (a * X μ) := fun μ => by
    rw [← sum_const]
    refine sum_congr rfl fun π hπ => ?_
    obtain rfl := (mem_filter.1 hπ).2
    rfl
  have hR : ∀ μ, ∑ σ ∈ univ.filter (fun σ => τ σ = μ),
      (∏ B ∈ σ.parts, f' #B) * g #σ.parts =
        #(univ.filter fun σ => τ σ = μ) • ((μ.parts.map f').prod * g μ.parts.card) := fun μ => by
    rw [← sum_const]
    refine sum_congr rfl fun σ hσ => ?_
    obtain rfl := (mem_filter.1 hσ).2
    rw [Finset.prod_eq_multiset_prod]
    simp only [τ, Multiset.map_map, Multiset.card_map]
    rfl
  rw [hh n hn, partitionSum, mul_sum, ← Finset.sum_fiberwise univ expType,
    ← Finset.sum_fiberwise univ τ]
  refine sum_congr rfl fun μ _ => ?_
  rw [hL, hR]
  have hf' : (μ.parts.map f').prod =
      algebraMap ℚ K (((μ.parts.map (denomSeq Q)).prod : ℚ)⁻¹) * (μ.parts.map f).prod :=
    prod_map_inv_denomSeq_mul_ite μ f
  have hN : #(univ.filter fun σ => τ σ = μ) =
      #{σ : SetPartitionLattice n | (Finpartition.blockType σ).parts = μ.parts} :=
    congrArg card (filter_congr fun σ _ => Nat.Partition.ext_iff)
  have hB : #(univ.filter fun π : Q n => expType π = μ) = {π : Q n | expType π = μ}.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hq := hQ.ncard_expType_mul_inv hn μ
  rw [hf', hN, hB, nsmul_eq_mul, nsmul_eq_mul, ← map_natCast (algebraMap ℚ K),
    ← map_natCast (algebraMap ℚ K)]
  simp only [X, a, mul_assoc]
  rw [← mul_assoc (algebraMap ℚ K _), ← mul_assoc (algebraMap ℚ K _), ← map_mul, ← map_mul, hq]

/-- Corollary 5.5.5 (p. 48), the exponential formula: if `h 0 = 1` and
`h n = ∑_{π ∈ Q n} f(1)^{a₁(π)} ⋯ f(n)^{aₙ(π)}` for `n ≥ 1`, then
`∑ h(n) xⁿ / (n! M(n)) = exp(∑_{n ≥ 1} f(n) xⁿ / (n! M(n)))`. -/
@[enumerative_combinatorics "cor_5_5_5"]
theorem IsExponentialStructure.denomEGF_eq_exp_subst (hQ : IsExponentialStructure Q)
    {K : Type*} [CommRing K] [Algebra ℚ K] (f h : ℕ → K) (h0 : h 0 = 1)
    (hh : ∀ n, 0 < n → h n = ∑ π : Q n, ((expType π).parts.map f).prod) :
    denomEGF Q h = (PowerSeries.exp K).subst (denomEGF Q fun n => if n = 0 then 0 else f n) := by
  have hexp : egf (fun _ => (1 : K)) = PowerSeries.exp K := by
    ext n
    simp [egf, PowerSeries.coeff_exp]
  rw [← hexp]
  exact hQ.denomEGF_eq_subst f _ h rfl h0 fun n hn => by simp [hh n hn]

end EnumerativeCombinatorics
