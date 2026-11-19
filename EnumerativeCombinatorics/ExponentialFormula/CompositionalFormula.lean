/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.ExponentialFormula.OrderedPartitionSum

/-!
# The compositional and exponential formulas (Section 5.1)

## The exponential formula (Section 5.1)

Section 5.1 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 1-7 and 9-10:
products of exponential generating functions (Propositions 5.1.1 and 5.1.3), the compositional
formula (Theorem 5.1.4) and the exponential formula (Corollary 5.1.6), their recurrences
(Proposition 5.1.7), the permutation versions (Corollaries 5.1.8 and 5.1.9) and
Proposition 5.1.15. Coefficients are in any commutative `ℚ`-algebra `K`; a function `f : ℙ → K` of
the book is a function `f : ℕ → K` with `f 0 = 0`.

The results are stated and proved in these modules of `EnumerativeCombinatorics`:

* `ExponentialFormula.OrderedPartitionSum`: Propositions 5.1.1 (`egf_subsetConvolution`) and
  5.1.3 (`egf_orderedPartitionSum`);
* `PowerSeries.EGFOperations`: Proposition 5.1.15 (`egf_eq_egf_add_egf`, `egf_eq_X_mul_egf`,
  `egf_eq_derivative_egf`, `egf_eq_X_mul_derivative_egf`) and (5.9)
  (`derivative_egf_of_egf_eq_exp_subst`);
* `ExponentialFormula.PartitionSumRelabel`: the partition sum (5.3) depends only on `#S`
  (`partitionSum_eq_partitionSum_univ_fin`);
* this file: equation (5.4) (`egf_sum_card_parts_eq_C_mul_pow`), Theorem 5.1.4
  (`egf_partitionSum_eq_subst`, `egf_eq_subst_of_partitionSum`) and Corollary 5.1.6
  (`egf_partitionSum_one_eq_exp_subst`);
* `PowerSeries.EGFOperations`: Proposition 5.1.7 (`apply_succ_eq_sum_of_egf_eq_exp_subst`,
  `apply_succ_eq_sub_sum_of_egf_eq_exp_subst`);
* `ExponentialFormula.PermutationFormula`: the permutation sum (5.10) as a partition sum
  (`card_perm_sameCycle_partition_eq`, `permutationSum_eq_partitionSum`) and Corollaries 5.1.8
  (`egf_permutationSum_eq_subst`, `egf_eq_subst_cycleSeries_of_permutationSum`) and 5.1.9
  (`egf_eq_exp_cycleSeries_of_permutationSum`).

## Partitions with `k` blocks (equation (5.4))

The exponential generating function of the sums over the partitions of `[n]` into `k` blocks is
`(g(k)/k!) E_f(x)^k` (Stanley, *Enumerative Combinatorics* Vol. 2, proof of Theorem 5.1.4).

A surjection `c : [n] → [k]` is the same as a partition `π` of `[n]` into `k` blocks together with
a labelling `Fin k ≃ π.parts` of its blocks; so when `f 0 = 0` the sum over weak ordered partitions
of `[n]` into `k` blocks, all weighted by `f`, is `k!` times the sum over the partitions of `[n]`
into `k` blocks.

### Main results

* `orderedPartitionSum_const_eq_factorial_smul`: the ordered-partition sum with all weights equal
  to `f` counts each partition into `k` blocks `k!` times.
* `egf_sum_card_parts_eq_C_mul_pow`: equation (5.4).

### References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]

## The compositional formula (Theorem 5.1.4)

Summing equation (5.4) over `k` gives `E_h = E_g(E_f(x))` (Stanley, *Enumerative Combinatorics*
Vol. 2, Theorem 5.1.4), and with `g = 1` the exponential formula (Corollary 5.1.6).

### Main results

* `egf_partitionSum_eq_subst`: `∑_n (∑_{π ∈ Π_n} f(#B_1) ⋯ f(#B_k) g(k)) xⁿ / n! = E_g(E_f(x))`
  when `f(0) = 0`.
* `egf_eq_subst_of_partitionSum`: the compositional formula, Theorem 5.1.4.
* `egf_partitionSum_one_eq_exp_subst`: the exponential formula, Corollary 5.1.6.

### Implementation notes

The coefficient of `xⁿ` in `E_g(E_f(x))` is the finite sum `∑_{k ≤ n} (g(k)/k!) [xⁿ] E_f(x)^k`,
since `E_f(x)^k` has order at least `k`; grouping the partitions of `[n]` by their number of
blocks and applying equation (5.4) to each group gives the same sum.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

section Labelling

variable {n k : ℕ}

section PartSubtype

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The part of a partition `π` of a finite type containing `x`, as an element of `π.parts`. -/
noncomputable def Finpartition.partSubtype (π : Finpartition (univ : Finset α)) (x : α) :
    π.parts :=
  ⟨π.part x, π.part_mem.2 (mem_univ x)⟩

/-- Every part of `π` is the part of some element. -/
theorem Finpartition.partSubtype_surjective (π : Finpartition (univ : Finset α)) :
    Function.Surjective (Finpartition.partSubtype π) := by
  rintro ⟨B, hB⟩
  obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hB
  exact ⟨x, Subtype.ext (π.part_eq_of_mem hB hx)⟩

/-- The part of `π` containing `x` is `B` if and only if `x ∈ B`. -/
theorem Finpartition.partSubtype_eq_iff (π : Finpartition (univ : Finset α)) (x : α)
    (B : π.parts) : Finpartition.partSubtype π x = B ↔ x ∈ (B : Finset α) := by
  rw [← Subtype.coe_inj]
  exact π.part_eq_iff_mem B.2

/-- Two elements lie in the same part of `π` if and only if some part contains both. -/
theorem Finpartition.partSubtype_eq_partSubtype_iff (π : Finpartition (univ : Finset α))
    (x y : α) :
    Finpartition.partSubtype π x = Finpartition.partSubtype π y ↔
      ∃ B ∈ π.parts, x ∈ B ∧ y ∈ B := by
  rw [Finpartition.partSubtype_eq_iff, Finpartition.partSubtype,
    ← Finpartition.mem_part_iff_exists]

end PartSubtype

/-- The map `[n] → [k]` sending `x` to the label of its block, for a labelling `e` of the blocks
of `π`. -/
noncomputable def Finpartition.partIndex (π : SetPartitionLattice n) (e : Fin k ≃ π.parts) :
    Fin n → Fin k :=
  fun x => e.symm (Finpartition.partSubtype π x)

/-- The fibre of `Finpartition.partIndex π e` over `i` is the block `e i`. -/
theorem Finpartition.filter_partIndex_eq (π : SetPartitionLattice n) (e : Fin k ≃ π.parts)
    (i : Fin k) :
    ({x | Finpartition.partIndex π e x = i} : Finset (Fin n)) = (e i : Finset (Fin n)) := by
  ext x
  simp only [Finpartition.partIndex, mem_filter, mem_univ, true_and, Equiv.symm_apply_eq,
    Finpartition.partSubtype_eq_iff]

/-- The labelling of the blocks of a partition is a surjection `[n] → [k]`. -/
theorem Finpartition.partIndex_surjective (π : SetPartitionLattice n) (e : Fin k ≃ π.parts) :
    Function.Surjective (Finpartition.partIndex π e) :=
  e.symm.surjective.comp (Finpartition.partSubtype_surjective π)

/-- The block of `π` containing `x` is the fibre of `Finpartition.partIndex π e` through `x`. -/
theorem Finpartition.part_eq_filter_partIndex (π : SetPartitionLattice n) (e : Fin k ≃ π.parts)
    (x : Fin n) :
    π.part x =
      ({y | Finpartition.partIndex π e y = Finpartition.partIndex π e x} : Finset (Fin n)) := by
  rw [Finpartition.filter_partIndex_eq]
  simp [Finpartition.partIndex, Finpartition.partSubtype]

/-- Two partitions with labellings giving the same map `[n] → [k]` are equal. -/
theorem Finpartition.eq_of_partIndex_eq {π π' : SetPartitionLattice n} {e : Fin k ≃ π.parts}
    {e' : Fin k ≃ π'.parts} (h : Finpartition.partIndex π e = Finpartition.partIndex π' e') :
    π = π' := by
  have hpart : ∀ x, π.part x = π'.part x := fun x => by
    rw [Finpartition.part_eq_filter_partIndex π e, Finpartition.part_eq_filter_partIndex π' e', h]
  have key : ∀ {P Q : SetPartitionLattice n}, (∀ x, P.part x = Q.part x) →
      ∀ B ∈ P.parts, B ∈ Q.parts := by
    intro P Q hPQ B hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB hx, hPQ]
    exact Q.part_mem.2 (mem_univ x)
  exact Finpartition.ext <| Finset.ext fun B => ⟨key hpart B, key (fun x => (hpart x).symm) B⟩

/-- Distinct labellings of the blocks of `π` give distinct maps `[n] → [k]`. -/
theorem Finpartition.partIndex_injective (π : SetPartitionLattice n) :
    Function.Injective (Finpartition.partIndex (k := k) π) := by
  intro e e' h
  have h' : e.symm = e'.symm := by
    ext1 B
    obtain ⟨x, rfl⟩ := Finpartition.partSubtype_surjective π B
    exact congrFun h x
  simpa using congrArg Equiv.symm h'

open Classical in
/-- Every surjection `[n] → [k]` is the labelling of the partition into its fibres. -/
theorem Finpartition.exists_partIndex_eq {c : Fin n → Fin k} (hc : Function.Surjective c) :
    ∃ (π : SetPartitionLattice n) (e : Fin k ≃ π.parts), Finpartition.partIndex π e = c := by
  set π : SetPartitionLattice n := Finpartition.ofSetoid (Setoid.ker c)
  have hpart : ∀ x, π.part x = ({y | c y = c x} : Finset (Fin n)) := by
    intro x
    ext y
    simp only [π, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def, mem_filter, mem_univ,
      true_and, eq_comm]
  have hmem : ∀ i, ({y | c y = i} : Finset (Fin n)) ∈ π.parts := by
    intro i
    obtain ⟨x, rfl⟩ := hc i
    rw [← hpart]
    exact π.part_mem.2 (mem_univ x)
  let φ : Fin k → π.parts := fun i => ⟨({y | c y = i} : Finset (Fin n)), hmem i⟩
  have hφ_val : ∀ i, (φ i : Finset (Fin n)) = ({y | c y = i} : Finset (Fin n)) := fun _ => rfl
  have hφ : Function.Bijective φ := by
    refine ⟨fun i j hij => ?_, fun B => ?_⟩
    · obtain ⟨x, rfl⟩ := hc i
      have hx : x ∈ (φ (c x) : Finset (Fin n)) := by simp [hφ_val]
      rw [hij, hφ_val] at hx
      simpa using hx
    · obtain ⟨x, rfl⟩ := Finpartition.partSubtype_surjective π B
      exact ⟨c x, Subtype.ext (hpart x).symm⟩
  refine ⟨π, Equiv.ofBijective φ hφ, funext fun x => ?_⟩
  simp only [Finpartition.partIndex, Equiv.symm_apply_eq]
  exact Subtype.ext (hpart x)

end Labelling

omit [Algebra ℚ K] in
/-- With all weights equal to `f` and `f 0 = 0`, the sum over weak ordered partitions of `[n]` into
`k` blocks counts each partition of `[n]` into `k` blocks `k!` times. -/
theorem orderedPartitionSum_const_eq_factorial_smul (f : ℕ → K) (hf : f 0 = 0) (n k : ℕ) :
    orderedPartitionSum (fun _ : Fin k => f) n =
      k.factorial • ∑ π : SetPartitionLattice n with #π.parts = k, ∏ B ∈ π.parts, f #B := by
  classical
  have hsurj : orderedPartitionSum (fun _ : Fin k => f) n =
      ∑ c : Fin n → Fin k with Function.Surjective c, ∏ i, f #{x | c x = i} := by
    unfold orderedPartitionSum
    refine (sum_filter_of_ne fun c _ hc => ?_).symm
    by_contra hns
    obtain ⟨i, hi⟩ := not_forall.1 hns
    refine hc (prod_eq_zero (mem_univ i) ?_)
    rw [filter_eq_empty_iff.2 fun x _ => fun hx => hi ⟨x, hx⟩, card_empty]
    exact hf
  have hlab : ∀ π ∈ ({π : SetPartitionLattice n | #π.parts = k} : Finset _),
      k.factorial • ∏ B ∈ π.parts, f #B =
        ∑ e : Fin k ≃ π.parts, ∏ i, f #{x | Finpartition.partIndex π e x = i} := by
    intro π hπ
    have hcard : Fintype.card π.parts = k := (Fintype.card_coe _).trans (mem_filter.1 hπ).2
    have e₀ : Fin k ≃ π.parts := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
    have hterm : ∀ e : Fin k ≃ π.parts,
        ∏ i, f #{x | Finpartition.partIndex π e x = i} = ∏ B ∈ π.parts, f #B := by
      intro e
      simp_rw [Finpartition.filter_partIndex_eq]
      rw [Equiv.prod_comp e (fun B : π.parts => f #(B : Finset (Fin n))),
        prod_coe_sort π.parts (fun B => f #B)]
    rw [sum_congr rfl fun e _ => hterm e, sum_const, card_univ, Fintype.card_equiv e₀,
      Fintype.card_fin]
  rw [hsurj, smul_sum, sum_congr rfl hlab, sum_sigma']
  symm
  refine sum_bij (fun x _ => Finpartition.partIndex x.1 x.2) (fun x _ => ?_)
    (fun x hx y hy hxy => ?_)
    (fun c hc => ?_) (fun x _ => rfl)
  · exact mem_filter.2 ⟨mem_univ _, Finpartition.partIndex_surjective _ _⟩
  · obtain ⟨π, e⟩ := x
    obtain ⟨π', e'⟩ := y
    obtain rfl := Finpartition.eq_of_partIndex_eq hxy
    obtain rfl := Finpartition.partIndex_injective π hxy
    rfl
  · obtain ⟨π, e, rfl⟩ := Finpartition.exists_partIndex_eq (mem_filter.1 hc).2
    refine ⟨⟨π, e⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩, rfl⟩
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]

/-- Equation (5.4): for `f 0 = 0` and every `k : ℕ`,
`∑_n (∑_{π ∈ Π_n, |π| = k} f(#B_1) ⋯ f(#B_k) g(k)) xⁿ/n! = (g(k)/k!) E_f(x)^k`. -/
@[enumerative_combinatorics "lem_5_1_p3_k_blocks"]
theorem egf_sum_card_parts_eq_C_mul_pow (f g : ℕ → K)
    (hf : f 0 = 0) (k : ℕ) :
    egf (fun n => ∑ π : SetPartitionLattice n with #π.parts = k,
        (∏ B ∈ π.parts, f #B) * g k) =
      PowerSeries.C (algebraMap ℚ K (1 / k.factorial) * g k) * egf f ^ k := by
  have hpow : egf f ^ k = egf (orderedPartitionSum (fun _ : Fin k => f)) := by
    rw [egf_orderedPartitionSum, prod_const, card_univ, Fintype.card_fin]
  rw [hpow]
  ext n
  simp only [egf, coeff_mk, coeff_C_mul, orderedPartitionSum_const_eq_factorial_smul f hf,
    ← sum_mul, nsmul_eq_mul]
  have hk : algebraMap ℚ K (1 / k.factorial) * (k.factorial : K) = 1 := by
    rw [← map_natCast (algebraMap ℚ K), ← map_mul, one_div,
      inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero), map_one]
  linear_combination (algebraMap ℚ K (1 / n.factorial) *
    (∑ π : SetPartitionLattice n with #π.parts = k, ∏ B ∈ π.parts, f #B) * g k) * hk.symm

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset PowerSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

omit [Algebra ℚ K] in
/-- Grouping the partitions of `[n]` by their number of blocks `k ≤ n`. -/
theorem partitionSum_univ_eq_sum_range (f g : ℕ → K) (n : ℕ) :
    partitionSum f g (univ : Finset (Fin n)) =
      ∑ k ∈ range (n + 1), ∑ π : SetPartitionLattice n with #π.parts = k,
        (∏ B ∈ π.parts, f #B) * g k := by
  unfold partitionSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : SetPartitionLattice n => #π.parts)
    (t := range (n + 1))]
  · refine sum_congr rfl fun k _ => sum_congr rfl fun π hπ => ?_
    rw [(mem_filter.1 hπ).2]
  · intro π _
    have := π.card_parts_le_card
    simp only [card_univ, Fintype.card_fin] at this
    exact mem_range.2 (Nat.lt_succ_of_le this)

omit [Algebra ℚ K] in
/-- The empty set has exactly one partition, with no blocks. -/
theorem partitionSum_univ_fin_zero (f g : ℕ → K) :
    partitionSum f g (univ : Finset (Fin 0)) = g 0 := by
  have hp : ∀ π : Finpartition (univ : Finset (Fin 0)), π.parts = ∅ := fun π =>
    Finpartition.parts_eq_empty_iff.2 (by simp)
  have hc : Fintype.card (Finpartition (univ : Finset (Fin 0))) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⊥, fun π => Finpartition.ext (by rw [hp, hp])⟩
  simp only [partitionSum, hp, prod_empty, card_empty, one_mul, sum_const, card_univ, hc,
    one_smul]

omit [Algebra ℚ K] in
/-- A power series with zero constant term has `k`-th power vanishing below degree `k`. -/
theorem coeff_pow_eq_zero_of_lt {p : PowerSeries K} (hp : constantCoeff p = 0) {n k : ℕ}
    (h : n < k) : coeff n (p ^ k) = 0 :=
  X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 hp) k) n h

/-- The compositional formula without `g(0) = 1`: for `f 0 = 0`,
`∑_n h(n) xⁿ/n! = E_g(E_f(x))` with `h(n)` the partition sum (5.3) on `[n]` (so `h(0) = g(0)`). -/
@[enumerative_combinatorics "lem_5_1_p3_compositional_general"]
theorem egf_partitionSum_eq_subst (f g : ℕ → K) (hf : f 0 = 0) :
    egf (fun n => partitionSum f g (univ : Finset (Fin n))) = (egf g).subst (egf f) := by
  have h0 : constantCoeff (egf f) = 0 := by
    simp [egf, hf]
  ext n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0),
    finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · rw [egf, coeff_mk, partitionSum_univ_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := congrArg (coeff n) (egf_sum_card_parts_eq_C_mul_pow f g hf k)
    rw [egf, coeff_mk, coeff_C_mul] at this
    rw [this]
    simp only [egf, coeff_mk, smul_eq_mul]
  · intro k hk
    rw [Function.mem_support] at hk
    by_contra hk'
    rw [coe_range, Set.mem_Iio, not_lt] at hk'
    exact hk (by rw [coeff_pow_eq_zero_of_lt h0 (by omega), smul_zero])

/-- Theorem 5.1.4 (the compositional formula), in the book's form: `f : ℙ → K`, `g : ℕ → K` with
`g(0) = 1`, `h(n)` given by (5.3) for `n > 0` and `h(0) = 1`; then `E_h(x) = E_g(E_f(x))`. -/
@[enumerative_combinatorics "thm_5_1_4"]
theorem egf_eq_subst_of_partitionSum (f g h : ℕ → K)
    (hf : f 0 = 0) (hg : g 0 = 1) (h0 : h 0 = 1)
    (hh : ∀ n, 0 < n → h n = partitionSum f g (univ : Finset (Fin n))) :
    egf h = (egf g).subst (egf f) := by
  rw [← egf_partitionSum_eq_subst f g hf]
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h0, partitionSum_univ_fin_zero, hg]
  · exact hh n hn

/-- Corollary 5.1.6 (the exponential formula), (5.6): for `f 0 = 0`,
`∑_n h(n) xⁿ/n! = exp E_f(x)` with `h(n) = ∑_{π ∈ Π_n} f(#B_1) ⋯ f(#B_k)` (so `h(0) = 1`). -/
@[enumerative_combinatorics "cor_5_1_6"]
theorem egf_partitionSum_one_eq_exp_subst (f : ℕ → K)
    (hf : f 0 = 0) :
    egf (fun n => partitionSum f 1 (univ : Finset (Fin n))) = (exp K).subst (egf f) := by
  rw [egf_partitionSum_eq_subst f 1 hf]
  congr 1
  ext n
  simp [egf, coeff_exp]

end EnumerativeCombinatorics
