/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Permutation.FundamentalWord
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Cycle structure of permutations and the cycle indicator

Section 1.3 of Stanley, *Enumerative Combinatorics* Vol. 1, up to Theorem 1.3.3: the standard
form of a permutation and the fundamental bijection `w ↦ ŵ` (Proposition 1.3.1), the type of a
permutation and the number of permutations of a given type (Proposition 1.3.2), and the cycle
indicator `Z_n` with its exponential generating function (Theorem 1.3.3).

Cycles themselves are Mathlib's: `Equiv.Perm.cycleOf`, `Equiv.Perm.cycleFactorsFinset` and
`Equiv.Perm.IsCycle`. Fixed points are cycles of length one throughout, as in the book.

The file first computes the coefficients of `exp (∑ tᵢ xⁱ / i)`: the coefficient of `xⁿ` in
`exp (∑_{i ≥ 1} tᵢ xⁱ / i)`, a power series over `ℚ[t₁, t₂, …]`, is
`∑ ∏ᵢ tᵢ ^ cᵢ / (i ^ cᵢ cᵢ!)`, the sum over the sequences `c` with `∑ i cᵢ = n`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The coefficients of `∑ tᵢ xⁱ / i` agree in degrees `m ≤ n` with those of its truncation
`∑_{i ∈ [1, n]} (tᵢ / i) xⁱ`. -/
theorem coeff_cycleSeries_eq_coeff_sum (n m : ℕ) (hm : m ≤ n) :
    PowerSeries.coeff m
        (PowerSeries.mk fun i : ℕ => (i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) =
      PowerSeries.coeff m (∑ i ∈ Icc 1 n,
        PowerSeries.C ((i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) * PowerSeries.X ^ i) := by
  simp only [PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  · rw [if_pos (mem_Icc.2 ⟨hpos, hm⟩)]

/-- Only the coefficients of degree at most `n` contribute to the `n`-th coefficient of a power
of `∑ tᵢ xⁱ / i`. -/
theorem coeff_cycleSeries_pow (n k : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk fun i : ℕ => (i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) ^ k) =
      PowerSeries.coeff n ((∑ i ∈ Icc 1 n,
        PowerSeries.C ((i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) *
          PowerSeries.X ^ i) ^ k) := by
  rw [PowerSeries.coeff_pow, PowerSeries.coeff_pow]
  refine sum_congr rfl fun l hl => prod_congr rfl fun j hj =>
    coeff_cycleSeries_eq_coeff_sum _ _ ?_
  exact (mem_finsuppAntidiag.1 hl).1 ▸ single_le_sum (fun _ _ => Nat.zero_le _) hj

/-- The multinomial theorem for the truncation `∑_{i ∈ [1, n]} (tᵢ / i) xⁱ`, read off at `xⁿ`. -/
theorem coeff_sum_Icc_cycleSeries_pow (n k : ℕ) :
    PowerSeries.coeff n ((∑ i ∈ Icc 1 n,
        PowerSeries.C ((i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) *
          PowerSeries.X ^ i) ^ k) =
      ∑ c ∈ (Icc 1 n).piAntidiag k,
        if ∑ i ∈ Icc 1 n, i * c i = n then
          (Nat.multinomial (Icc 1 n) c : MvPolynomial ℕ ℚ) *
            ∏ i ∈ Icc 1 n, ((i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) ^ c i
        else 0 := by
  rw [sum_pow_eq_sum_piAntidiag, map_sum]
  refine sum_congr rfl fun c _ => ?_
  have : ∏ i ∈ Icc 1 n, (PowerSeries.C ((i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) *
      PowerSeries.X ^ i) ^ c i =
      PowerSeries.C (∏ i ∈ Icc 1 n, ((i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) ^ c i) *
        PowerSeries.X ^ (∑ i ∈ Icc 1 n, i * c i) := by
    simp only [mul_pow, prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul, prod_pow_eq_pow_sum]
  rw [this, ← map_natCast PowerSeries.C, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- `∑ tᵢ xⁱ / i` has constant coefficient `0`. -/
theorem constantCoeff_cycleSeries :
    PowerSeries.constantCoeff
      (PowerSeries.mk fun i : ℕ => (i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `∑ tᵢ xⁱ / i` can be substituted into a power series. -/
theorem hasSubst_cycleSeries :
    PowerSeries.HasSubst
      (PowerSeries.mk fun i : ℕ => (i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_cycleSeries

/-- The `n`-th coefficient of `exp (∑ tᵢ xⁱ / i)` is
`∑_{k ≤ n} (1 / k!) [xⁿ] (∑ tᵢ xⁱ / i) ^ k`. -/
theorem coeff_subst_exp_cycleSeries_eq_sum_range (n : ℕ) :
    PowerSeries.coeff n
      (PowerSeries.subst
        (PowerSeries.mk fun i : ℕ => (i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ))
        (PowerSeries.exp (MvPolynomial ℕ ℚ))) =
      ∑ k ∈ range (n + 1), PowerSeries.coeff k (PowerSeries.exp (MvPolynomial ℕ ℚ)) •
        PowerSeries.coeff n
          ((PowerSeries.mk fun i : ℕ => (i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ)) ^
            k) := by
  rw [PowerSeries.coeff_subst' hasSubst_cycleSeries]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra h
  apply hk
  obtain ⟨B, hB⟩ := PowerSeries.X_dvd_iff.2 constantCoeff_cycleSeries
  dsimp only
  rw [hB, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by simpa using h), smul_zero]

/-- The coefficient of `xⁿ` in `exp (∑ tᵢ xⁱ / i)` is `∑ ∏ᵢ tᵢ ^ cᵢ / (i ^ cᵢ cᵢ!)`, the sum over
the sequences `c` supported on `[1, n]` with `∑ i cᵢ = n`. -/
theorem coeff_subst_exp_cycleSeries [DecidableEq (ℕ → ℕ)] (n : ℕ) :
    PowerSeries.coeff n
      (PowerSeries.subst
        (PowerSeries.mk fun i : ℕ => (i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ))
        (PowerSeries.exp (MvPolynomial ℕ ℚ))) =
      ∑ c ∈ ((range (n + 1)).biUnion fun k => (Icc 1 n).piAntidiag k).filter
          (fun c : ℕ → ℕ => ∑ i ∈ Icc 1 n, i * c i = n),
        MvPolynomial.C (∏ i ∈ Icc 1 n, ((i : ℚ) ^ c i * ((c i).factorial : ℚ)))⁻¹ *
          ∏ i ∈ Icc 1 n, (MvPolynomial.X i : MvPolynomial ℕ ℚ) ^ c i := by
  rw [coeff_subst_exp_cycleSeries_eq_sum_range, sum_filter, sum_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [coeff_cycleSeries_pow, coeff_sum_Icc_cycleSeries_pow, smul_sum]
    refine sum_congr rfl fun c hc => ?_
    split_ifs with h
    · have hM : (Nat.multinomial (Icc 1 n) c : ℚ) =
          k.factorial / ∏ i ∈ Icc 1 n, ((c i).factorial : ℚ) := by
        rw [eq_div_iff (by positivity), mul_comm, ← (mem_piAntidiag.1 hc).1]
        exact_mod_cast Nat.multinomial_spec (Icc 1 n) c
      rw [PowerSeries.coeff_exp, smul_eq_mul, MvPolynomial.algebraMap_eq]
      simp only [MvPolynomial.smul_eq_C_mul, mul_pow, prod_mul_distrib, ← map_pow, ← map_prod,
        ← map_natCast MvPolynomial.C, ← mul_assoc, ← map_mul]
      congr 2
      simp only [hM, inv_pow, prod_inv_distrib, mul_inv]
      field_simp
    · exact smul_zero _
  · intro k _ l _ hkl
    refine disjoint_left.2 fun c hck hcl => hkl ?_
    rw [mem_coe, mem_piAntidiag] at *
    exact hck.1.symm.trans hcl.1

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

/-! ### Lists of blocks, each headed by its largest letter

A list of nonempty blocks, each starting with its strictly largest letter and each block lying
entirely below the head of every later block, can be recovered from its concatenation, and the
left-to-right maxima of the concatenation are exactly the block heads. -/

section Blocks

variable {α : Type*} [LinearOrder α]

private theorem head?_flatten_gt {b : List α} {L : List (List α)}
    (hQ : ∀ b ∈ L, ∃ m t, b = m :: t ∧ ∀ x ∈ t, x < m)
    (hR : ∀ b' ∈ L, ∀ x ∈ b, ∀ y ∈ b'.head?, x < y) :
    ∀ y ∈ L.flatten.head?, ∀ x ∈ b, x < y := by
  cases L with
  | nil => simp
  | cons b₁ L =>
    obtain ⟨m₁, t₁, rfl, -⟩ := hQ _ List.mem_cons_self
    intro y hy x hx
    simp only [List.flatten_cons, List.cons_append, List.head?_cons, Option.mem_def,
      Option.some.injEq] at hy
    exact hR _ List.mem_cons_self x hx y (by simp [hy])

private theorem eq_of_append_eq_append {m : α} {t t' u u' : List α} (h : t ++ u = t' ++ u')
    (ht : ∀ x ∈ t, x < m) (ht' : ∀ x ∈ t', x < m) (hu : ∀ y ∈ u.head?, m < y)
    (hu' : ∀ y ∈ u'.head?, m < y) : t = t' := by
  rcases List.append_eq_append_iff.1 h with ⟨a, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · cases a with
    | nil => simp
    | cons a as =>
      exact absurd (ht' a (by simp)) (not_lt.2 (hu a (by simp)).le)
  · cases c with
    | nil => simp
    | cons c cs =>
      exact absurd (ht c (by simp)) (not_lt.2 (hu' c (by simp)).le)

private theorem eq_of_flatten_eq {L L' : List (List α)}
    (hQ : ∀ b ∈ L, ∃ m t, b = m :: t ∧ ∀ x ∈ t, x < m)
    (hR : L.Pairwise fun b b' => ∀ x ∈ b, ∀ y ∈ b'.head?, x < y)
    (hQ' : ∀ b ∈ L', ∃ m t, b = m :: t ∧ ∀ x ∈ t, x < m)
    (hR' : L'.Pairwise fun b b' => ∀ x ∈ b, ∀ y ∈ b'.head?, x < y)
    (h : L.flatten = L'.flatten) : L = L' := by
  induction L generalizing L' with
  | nil =>
    cases L' with
    | nil => rfl
    | cons b' L' =>
      obtain ⟨m, t, rfl, -⟩ := hQ' _ List.mem_cons_self
      simp at h
  | cons b L ih =>
    cases L' with
    | nil =>
      obtain ⟨m, t, rfl, -⟩ := hQ _ List.mem_cons_self
      simp at h
    | cons b' L' =>
      obtain ⟨m, t, rfl, ht⟩ := hQ _ List.mem_cons_self
      obtain ⟨m', t', rfl, ht'⟩ := hQ' _ List.mem_cons_self
      rw [List.pairwise_cons] at hR hR'
      simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have hu := head?_flatten_gt (fun b hb => hQ b (List.mem_cons_of_mem _ hb)) hR.1
      have hu' := head?_flatten_gt (fun b hb => hQ' b (List.mem_cons_of_mem _ hb)) hR'.1
      have htt : t = t' := eq_of_append_eq_append h ht ht'
        (fun y hy => hu y hy m List.mem_cons_self) (fun y hy => hu' y hy m List.mem_cons_self)
      subst htt
      rw [ih (fun b hb => hQ b (List.mem_cons_of_mem _ hb)) hR.2
        (fun b hb => hQ' b (List.mem_cons_of_mem _ hb)) hR'.2 (List.append_cancel_left h)]

private theorem ltr_flatten_iff {L : List (List α)}
    (hQ : ∀ b ∈ L, ∃ m t, b = m :: t ∧ ∀ x ∈ t, x < m)
    (hR : L.Pairwise fun b b' => ∀ x ∈ b, ∀ y ∈ b'.head?, x < y)
    (hnd : L.flatten.Nodup) {u v : List α} {x : α} (h : L.flatten = u ++ x :: v) :
    (∀ y ∈ u, y < x) ↔ ∃ b ∈ L, x ∈ b.head? := by
  induction L generalizing u with
  | nil => simp at h
  | cons b L ih =>
    obtain ⟨m, t, rfl, ht⟩ := hQ _ List.mem_cons_self
    rw [List.pairwise_cons] at hR
    simp only [List.flatten_cons, List.cons_append] at h hnd
    have hmF : m ∉ L.flatten := fun hm => (List.nodup_cons.1 hnd).1 (List.mem_append_right _ hm)
    have ih' := fun {u} => @ih (fun b hb => hQ b (List.mem_cons_of_mem _ hb)) hR.2
      (List.Nodup.of_append_right (List.nodup_cons.1 hnd).2) u
    -- the case where `x` lies in a later block
    have key : ∀ c, L.flatten = c ++ x :: v →
        ((∀ y ∈ m :: (t ++ c), y < x) ↔ ∃ b ∈ (m :: t) :: L, x ∈ b.head?) := by
      intro c hF
      have hx : x ∈ L.flatten := by simp [hF]
      rw [List.exists_mem_cons_iff, List.head?_cons, Option.mem_some_iff, ← ih' hF]
      constructor
      · intro H
        exact Or.inr fun y hy => H y (by simp [hy])
      · rintro (rfl | H)
        · exact absurd hx hmF
        · obtain ⟨b', hb', hxb'⟩ := (ih' hF).1 H
          intro y hy
          simp only [List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | hy
          · exact hR.1 b' hb' y List.mem_cons_self x hxb'
          · exact hR.1 b' hb' y (List.mem_cons_of_mem _ hy) x hxb'
          · exact H y hy
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp
    | cons a u =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases List.append_eq_append_iff.1 h with ⟨c, rfl, hF⟩ | ⟨c, rfl, hc⟩
      · exact key c hF
      · cases c with
        | nil =>
          simp only [List.nil_append] at hc
          simpa using key [] hc.symm
        | cons d ds =>
          simp only [List.cons_append, List.cons.injEq] at hc
          obtain ⟨rfl, -⟩ := hc
          have hxt : x < m := ht x (by simp)
          refine iff_of_false (fun H => lt_asymm hxt (H m List.mem_cons_self)) ?_
          rintro ⟨b', hb', hxb'⟩
          rcases List.mem_cons.1 hb' with rfl | hb'
          · simp only [List.head?_cons, Option.mem_some_iff] at hxb'
            exact lt_irrefl _ (hxb' ▸ hxt)
          · exact lt_irrefl _ (hR.1 b' hb' x (by simp) x hxb')

end Blocks

/-! ### The blocks of the standard form -/

section StandardForm

variable (w : Equiv.Perm (Fin n))

/-- Applying `w ^ j` to `m` depends only on `j` modulo the minimal period of `m`. -/
theorem pow_mod_minimalPeriod_apply (m : Fin n) (j : ℕ) :
    (w ^ (j % Function.minimalPeriod w m)) m = (w ^ j) m := by
  simp only [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq]

private lemma filter_sameCycle_eq (m : Fin n) :
    (univ.filter fun y => w.SameCycle m y) =
      (range (Function.minimalPeriod w m)).image fun j => (w ^ j) m := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨i % Function.minimalPeriod w m, Nat.mod_lt _ (minimalPeriod_perm_pos w m),
      pow_mod_minimalPeriod_apply w m i⟩
  · rintro ⟨j, -, rfl⟩
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)

/-- The cycle of a permutation of `Fin n` through `m` has as many elements as the minimal
period of `m`. -/
theorem card_filter_sameCycle (m : Fin n) :
    (univ.filter fun y => w.SameCycle m y).card = Function.minimalPeriod w m := by
  rw [filter_sameCycle_eq, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by simpa using hi)
    (by simpa using hj)).mp h

private lemma mem_block {m y : Fin n} :
    y ∈ (List.range (Function.minimalPeriod w m)).map (fun j => (w ^ j) m) ↔
      w.SameCycle m y := by
  have h := Finset.ext_iff.1 (filter_sameCycle_eq w m) y
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_range] at h
  simp only [List.mem_map, List.mem_range, h]

private lemma block_eq_cons (m : Fin n) : ∃ t,
    (List.range (Function.minimalPeriod w m)).map (fun j => (w ^ j) m) = m :: t := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_one_of_ne_zero (minimalPeriod_perm_pos w m).ne'
  rw [hp, List.range_succ_eq_map, List.map_cons, pow_zero]
  exact ⟨_, rfl⟩

private lemma standardForm_blocks : ∀ b ∈ standardForm w,
    ∃ m t, b = m :: t ∧ ∀ x ∈ t, x < m := by
  intro b hb
  rw [standardForm_eq_map] at hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
  have hmax : ∀ y, w.SameCycle m y → y ≤ m := by simpa using (List.mem_filter.1 hm).2
  obtain ⟨t, ht⟩ := block_eq_cons w m
  have hnd : ((List.range (Function.minimalPeriod w m)).map fun j => (w ^ j) m).Nodup :=
    List.Nodup.map_on (fun _ hi _ hj h => (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (List.mem_range.1 hi) (List.mem_range.1 hj)).mp h) List.nodup_range
  rw [ht] at hnd ⊢
  refine ⟨m, t, rfl, fun x hx => lt_of_le_of_ne (hmax x ((mem_block w).1 ?_)) ?_⟩
  · rw [ht]
    exact List.mem_cons_of_mem _ hx
  · rintro rfl
    exact (List.nodup_cons.1 hnd).1 hx

private lemma standardForm_pairwise : (standardForm w).Pairwise
    fun b b' => ∀ x ∈ b, ∀ y ∈ b'.head?, x < y := by
  rw [standardForm_eq_map, List.pairwise_map]
  refine ((List.pairwise_lt_finRange n).filter _).imp_of_mem fun {m m'} hm _ hlt x hx y hy => ?_
  have hmax : ∀ y, w.SameCycle m y → y ≤ m := by simpa using (List.mem_filter.1 hm).2
  obtain ⟨t, ht⟩ := block_eq_cons w m'
  rw [ht, List.head?_cons, Option.mem_some_iff] at hy
  exact hy ▸ (hmax x ((mem_block w).1 hx)).trans_lt hlt

/-- The heads of the blocks of the standard form are the largest elements of the cycles. -/
private lemma exists_head_iff (x : Fin n) :
    (∃ b ∈ standardForm w, x ∈ b.head?) ↔ ∀ y, w.SameCycle x y → y ≤ x := by
  rw [standardForm_eq_map]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, hx⟩
    obtain ⟨t, ht⟩ := block_eq_cons w m
    rw [ht, List.head?_cons, Option.mem_some_iff] at hx
    exact hx ▸ hm
  · intro hx
    obtain ⟨t, ht⟩ := block_eq_cons w x
    exact ⟨_, ⟨x, hx, rfl⟩, by simp [ht]⟩

end StandardForm

/-- The word `ŵ` uses every letter of `[n]` exactly once. -/
@[enumerative_combinatorics "lem_1_3_p30_fundamental_word_bijective"]
theorem fundamentalWord_bijective (w : Equiv.Perm (Fin n)) :
    Function.Bijective (fundamentalWord w) := by
  refine Finite.injective_iff_bijective.1 fun i j h => ?_
  rw [fundamentalWord_eq_getElem, fundamentalWord_eq_getElem] at h
  exact Fin.ext ((nodup_flatten_standardForm w).getElem_inj_iff.1 h)

/-- The left-to-right maxima of `ŵ` are exactly the positions holding the largest element of a
cycle of `w`. -/
@[enumerative_combinatorics "lem_1_3_p30_ltr_maxima_fundamental_word"]
theorem mem_ltrMaxima_fundamentalWord_iff (w : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ ltrMaxima (fundamentalWord w) ↔
      ∀ y, w.SameCycle (fundamentalWord w i) y → y ≤ fundamentalWord w i := by
  have hi : i.val < (standardForm w).flatten.length := by
    rw [length_flatten_standardForm]
    exact i.isLt
  have hsplit : (standardForm w).flatten = (standardForm w).flatten.take i ++
      (standardForm w).flatten[i.val] :: (standardForm w).flatten.drop (i.val + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  rw [← exists_head_iff, fundamentalWord_eq_getElem w i, ← ltr_flatten_iff (standardForm_blocks w)
    (standardForm_pairwise w) (nodup_flatten_standardForm w) hsplit]
  simp only [ltrMaxima, mem_filter, mem_univ, true_and, fundamentalWord_eq_getElem]
  constructor
  · intro H y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hy
    exact H ⟨j, by omega⟩ (Fin.mk_lt_mk.2 (by omega))
  · intro H j hj
    exact H _ (List.mem_take_iff_getElem.2 ⟨j, by simp only [Fin.lt_def] at hj; omega, rfl⟩)

/-- A permutation is determined by its standard form. -/
private lemma standardForm_injective : Function.Injective (standardForm (n := n)) := by
  intro w₁ w₂ h
  ext x : 1
  -- the largest element `m` of the cycle of `x`
  obtain ⟨m, hmx, hmax⟩ : ∃ m, w₁.SameCycle m x ∧ ∀ z, w₁.SameCycle m z → z ≤ m := by
    set s := univ.filter fun z => w₁.SameCycle x z
    have hs : s.Nonempty := ⟨x, by simpa [s] using Equiv.Perm.SameCycle.refl w₁ x⟩
    have hm : w₁.SameCycle x (s.max' hs) := by simpa [s] using s.max'_mem hs
    refine ⟨s.max' hs, hm.symm, fun z hz => s.le_max' z ?_⟩
    simpa [s] using hm.trans hz
  have hb : (List.range (Function.minimalPeriod w₁ m)).map (fun j => (w₁ ^ j) m) ∈
      standardForm w₂ := by
    rw [← h, standardForm_eq_map]
    exact List.mem_map.2 ⟨m, List.mem_filter.2 ⟨List.mem_finRange m, by simpa using hmax⟩, rfl⟩
  rw [standardForm_eq_map] at hb
  obtain ⟨m', -, hm'⟩ := List.mem_map.1 hb
  have hmm : m' = m := by
    obtain ⟨t, ht⟩ := block_eq_cons w₁ m
    obtain ⟨t', ht'⟩ := block_eq_cons w₂ m'
    rw [ht, ht'] at hm'
    exact (List.cons.inj hm').1
  rw [hmm] at hm'
  have hp : Function.minimalPeriod w₂ m = Function.minimalPeriod w₁ m := by
    simpa using congrArg List.length hm'
  have hpow : ∀ j, (w₁ ^ j) m = (w₂ ^ j) m := by
    intro j
    have hj := Nat.mod_lt j (minimalPeriod_perm_pos w₁ m)
    have := congrArg (fun l => l[j % Function.minimalPeriod w₁ m]?) hm'
    simp only [List.getElem?_map, List.getElem?_range, hp, hj, Option.map_some,
      Option.some.injEq] at this
    rw [← pow_mod_minimalPeriod_apply w₁, ← this, ← hp, pow_mod_minimalPeriod_apply]
  obtain ⟨j, rfl⟩ := hmx.exists_nat_pow_eq
  calc w₁ ((w₁ ^ j) m) = (w₁ ^ (j + 1)) m := by rw [pow_succ', Equiv.Perm.mul_apply]
    _ = (w₂ ^ (j + 1)) m := hpow _
    _ = w₂ ((w₁ ^ j) m) := by rw [pow_succ', Equiv.Perm.mul_apply, hpow]

/-- A permutation is determined by its word `ŵ`. -/
theorem fundamentalWord_injective :
    Function.Injective (fundamentalWord (n := n)) := by
  intro w₁ w₂ h
  refine standardForm_injective (eq_of_flatten_eq (standardForm_blocks w₁)
    (standardForm_pairwise w₁) (standardForm_blocks w₂) (standardForm_pairwise w₂) ?_)
  refine List.ext_getElem (by rw [length_flatten_standardForm, length_flatten_standardForm])
    fun i h₁ h₂ => ?_
  have := congrFun h ⟨i, by rwa [length_flatten_standardForm] at h₁⟩
  simpa only [fundamentalWord_eq_getElem] using this

/-- **Proposition 1.3.1(a)**: the fundamental bijection. The map `w ↦ ŵ` is a bijection from
`S_n` to itself. -/
@[enumerative_combinatorics "prop_1_3_1a"]
theorem exists_equiv_coe_eq_fundamentalWord :
    ∃ e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n), ∀ w, ⇑(e w) = fundamentalWord w :=
  ⟨Equiv.ofBijective (fun w => Equiv.ofBijective _ (fundamentalWord_bijective w))
    (Finite.injective_iff_bijective.1 fun _ _ h =>
      fundamentalWord_injective (congrArg DFunLike.coe h)), fun _ => rfl⟩

/-- The number of cycles of `w` is the number of letters that are the largest of their cycle. -/
private lemma numCycles_eq_card_filter_cycleMax (w : Equiv.Perm (Fin n)) :
    numCycles w = (univ.filter fun x => ∀ y, w.SameCycle x y → y ≤ x).card := by
  have hfix : (univ.filter fun x => ∀ y, w.SameCycle x y → y ≤ x) =
      w.supportᶜ ∪ (w.support.filter fun x => ∀ y, w.SameCycle x y → y ≤ x) := by
    ext x
    by_cases hx : w x = x
    · have : ∀ y, w.SameCycle x y → y ≤ x := fun y hy => (hy.eq_of_left hx).ge
      simpa [hx] using this
    · simp [hx]
  have hcyc : (w.support.filter fun x => ∀ y, w.SameCycle x y → y ≤ x).card =
      w.cycleFactorsFinset.card := by
    refine card_nbij w.cycleOf (fun x hx => ?_) (fun x hx x' hx' h => ?_)
      fun c hc => ?_
    · exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (mem_filter.1 hx).1
    · obtain ⟨hxs, hxm⟩ := mem_filter.1 hx
      obtain ⟨hxs', hxm'⟩ := mem_filter.1 hx'
      have hs : w.SameCycle x x' := by
        have : x' ∈ (w.cycleOf x).support := by
          rw [show w.cycleOf x = w.cycleOf x' from h]
          exact Equiv.Perm.mem_support_cycleOf_iff.2 ⟨Equiv.Perm.SameCycle.refl _ _, hxs'⟩
        exact (Equiv.Perm.mem_support_cycleOf_iff.1 this).1
      exact le_antisymm (hxm' x hs.symm) (hxm x' hs)
    · have hc' := Finset.mem_coe.1 hc
      have hne := (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc').1.nonempty_support
      have hmem := c.support.max'_mem hne
      have hcx := Equiv.Perm.cycle_is_cycleOf hmem hc'
      have hsupp := Equiv.Perm.mem_cycleFactorsFinset_support_le hc' hmem
      refine ⟨c.support.max' hne, mem_filter.2 ⟨hsupp, fun y hy => ?_⟩, hcx.symm⟩
      refine c.support.le_max' y ?_
      rw [hcx]
      exact Equiv.Perm.mem_support_cycleOf_iff.2 ⟨hy, hsupp⟩
  rw [hfix, card_union_of_disjoint (disjoint_left.2 fun x hx hx' =>
      (mem_compl.1 hx) (mem_filter.1 hx').1), hcyc, card_compl, numCycles,
    Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate,
    Equiv.Perm.cycleType_def, Multiset.card_map, add_comm]
  rfl

/-- **Proposition 1.3.1(b)**: the number of cycles of `w` is the number of left-to-right maxima
of `ŵ`. -/
@[enumerative_combinatorics "prop_1_3_1b"]
theorem numCycles_eq_card_ltrMaxima_fundamentalWord (w : Equiv.Perm (Fin n)) :
    numCycles w = (ltrMaxima (fundamentalWord w)).card := by
  have h₁ : (ltrMaxima (fundamentalWord w)).card =
      (univ.filter fun x => ∀ y, w.SameCycle x y → y ≤ x).card := by
    refine card_nbij (fundamentalWord w) (fun i hi => ?_) (fundamentalWord_bijective w).1.injOn
      fun x hx => ?_
    · simpa using (mem_ltrMaxima_fundamentalWord_iff w i).1 hi
    · obtain ⟨i, rfl⟩ := (fundamentalWord_bijective w).2 x
      exact ⟨i, (mem_ltrMaxima_fundamentalWord_iff w i).2 (by simpa using hx), rfl⟩
  rw [h₁, numCycles_eq_card_filter_cycleMax]

/-- The book's count `c_i(w)` of `i`-cycles is Mathlib's count of `i` in the cycle type, plus the
number of fixed points when `i = 1`. -/
theorem cycleTypeCount_eq_count_cycleType_add {β : Type*} [Fintype β] [DecidableEq β]
    (w : Equiv.Perm β) (i : ℕ) : cycleTypeCount w i =
      w.cycleType.count i + if i = 1 then Fintype.card β - w.support.card else 0 := by
  rw [cycleTypeCount, Equiv.Perm.parts_partition, Multiset.count_add, Multiset.count_replicate]
  simp only [eq_comm]

/- The cycle type (Mathlib's, which omits fixed points) that the type `c` prescribes. -/
private def typeMultiset (n : ℕ) (c : ℕ → ℕ) : Multiset ℕ :=
  ∑ i ∈ Icc 2 n, Multiset.replicate (c i) i

private lemma count_typeMultiset (c : ℕ → ℕ) (k : ℕ) :
    (typeMultiset n c).count k = if k ∈ Icc 2 n then c k else 0 := by
  simp only [typeMultiset, Multiset.count_sum', Multiset.count_replicate, sum_ite_eq']

private lemma toFinset_typeMultiset_subset (c : ℕ → ℕ) :
    (typeMultiset n c).toFinset ⊆ Icc 2 n := fun k hk => by
  by_contra h
  have := count_typeMultiset (n := n) c k
  rw [if_neg h] at this
  exact Multiset.count_ne_zero.2 (Multiset.mem_toFinset.1 hk) this

private lemma sum_typeMultiset (c : ℕ → ℕ) :
    (typeMultiset n c).sum = ∑ i ∈ Icc 2 n, i * c i := by
  simp only [typeMultiset, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma sub_sum_typeMultiset {c : ℕ → ℕ} (hc : ∑ i ∈ Icc 1 n, i * c i = n) :
    n - (typeMultiset n c).sum = if 1 ≤ n then c 1 else 0 := by
  split_ifs with h1
  · have h12 : Icc 1 n = insert 1 (Icc 2 n) := (insert_Icc_add_one_left_eq_Icc h1).symm
    rw [h12, sum_insert (by simp)] at hc
    rw [sum_typeMultiset]
    omega
  · omega

/- The denominator of Mathlib's count of permutations of a given cycle type is the book's. -/
private lemma denominator_typeMultiset {c : ℕ → ℕ} (hc : ∑ i ∈ Icc 1 n, i * c i = n) :
    (n - (typeMultiset n c).sum).factorial * (typeMultiset n c).prod *
        ∏ k ∈ (typeMultiset n c).toFinset, ((typeMultiset n c).count k).factorial =
      ∏ i ∈ Icc 1 n, (i ^ c i * (c i).factorial) := by
  have hprod : (typeMultiset n c).prod = ∏ i ∈ Icc 2 n, i ^ c i := by
    simp only [typeMultiset, Multiset.prod_sum, Multiset.prod_replicate]
  have hfact : ∏ k ∈ (typeMultiset n c).toFinset, ((typeMultiset n c).count k).factorial =
      ∏ i ∈ Icc 2 n, (c i).factorial := by
    rw [prod_subset (toFinset_typeMultiset_subset c) fun k _ hk => by
      rw [Multiset.count_eq_zero.2 fun h => hk (Multiset.mem_toFinset.2 h), Nat.factorial_zero]]
    exact prod_congr rfl fun k hk => by rw [count_typeMultiset, if_pos hk]
  rw [sub_sum_typeMultiset hc, hprod, hfact, mul_assoc, ← prod_mul_distrib]
  split_ifs with h1
  · have h12 : Icc 1 n = insert 1 (Icc 2 n) := (insert_Icc_add_one_left_eq_Icc h1).symm
    rw [h12, prod_insert (by simp)]
    simp
  · rw [Icc_eq_empty (show ¬2 ≤ n by omega), Icc_eq_empty (show ¬1 ≤ n by omega)]
    simp

/- The permutations of type `c` are those of cycle type `typeMultiset n c`. -/
private lemma filter_cycleTypeCount_eq {β : Type*} [Fintype β] [DecidableEq β]
    (hn : Fintype.card β = n) {c : ℕ → ℕ} (hc : ∑ i ∈ Icc 1 n, i * c i = n) :
    (univ.filter fun w : Equiv.Perm β =>
      ∀ i ∈ (Icc 1 n : Finset ℕ), cycleTypeCount w i = c i) =
      univ.filter fun w : Equiv.Perm β => w.cycleType = typeMultiset n c := by
  ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro H
    ext k
    rw [count_typeMultiset]
    split_ifs with hk
    · have hk1 : k ≠ 1 := by simp at hk; omega
      rw [← H k (by simp at hk ⊢; omega), cycleTypeCount_eq_count_cycleType_add, if_neg hk1,
        add_zero]
    · refine Multiset.count_eq_zero.2 fun h => hk ?_
      exact mem_Icc.2 ⟨Equiv.Perm.two_le_of_mem_cycleType h,
        (Equiv.Perm.le_card_support_of_mem_cycleType h).trans (hn ▸ card_le_univ w.support)⟩
  · intro H i hi
    rw [cycleTypeCount_eq_count_cycleType_add, H]
    by_cases hi1 : i = 1
    · subst hi1
      rw [if_pos rfl, hn, ← Equiv.Perm.sum_cycleType, H, sub_sum_typeMultiset hc,
        if_pos (by simp at hi; omega), Multiset.count_eq_zero.2 fun h =>
          (by simpa using toFinset_typeMultiset_subset c (Multiset.mem_toFinset.2 h)), zero_add]
    · rw [if_neg hi1, add_zero, count_typeMultiset, if_pos (by simp at hi ⊢; omega)]

/-- **Proposition 1.3.2**: if `#S = n` and `∑ i * c_i = n`, the number of permutations of `S` of
type `(c_1, …, c_n)` is `n! / (1^{c_1} c_1! 2^{c_2} c_2! ⋯ n^{c_n} c_n!)`. -/
@[enumerative_combinatorics "prop_1_3_2"]
theorem card_cycleTypeCount_eq {β : Type*} [Fintype β] [DecidableEq β]
    (hn : Fintype.card β = n) (c : ℕ → ℕ) (hc : ∑ i ∈ Icc 1 n, i * c i = n) :
    ((univ.filter fun w : Equiv.Perm β =>
        ∀ i ∈ (Icc 1 n : Finset ℕ), cycleTypeCount w i = c i).card : ℚ) =
      (n.factorial : ℚ) / ∏ i ∈ Icc 1 n, ((i : ℚ) ^ c i * ((c i).factorial : ℚ)) := by
  have hle : (typeMultiset n c).sum ≤ n := by
    rw [sum_typeMultiset]
    calc _ ≤ ∑ i ∈ Icc 1 n, i * c i := sum_le_sum_of_subset (Icc_subset_Icc_left (by norm_num))
      _ = n := hc
  have hmul := Equiv.Perm.card_of_cycleType_mul_eq β (typeMultiset n c)
  rw [if_pos ⟨hn ▸ hle, fun a ha =>
      (mem_Icc.1 (toFinset_typeMultiset_subset c (Multiset.mem_toFinset.2 ha))).1⟩,
    hn, denominator_typeMultiset hc] at hmul
  rw [filter_cycleTypeCount_eq hn hc, eq_div_iff (prod_ne_zero_iff.2 fun i hi => mul_ne_zero
    (pow_ne_zero _ (by simp only [mem_Icc] at hi; exact_mod_cast (by omega : i ≠ 0)))
    (by positivity))]
  exact_mod_cast hmul

/-- The parts of the type of `w ∈ S_n` add up to `n`: `∑ i c_i(w) = n`. -/
private lemma sum_mul_cycleTypeCount (w : Equiv.Perm (Fin n)) :
    ∑ i ∈ Icc 1 n, i * cycleTypeCount w i = n := by
  have hsub : w.partition.parts.toFinset ⊆ Icc 1 n := fun k hk => by
    have hk := Multiset.mem_toFinset.1 hk
    have h1 := w.partition.parts_pos hk
    have h2 := (Multiset.le_sum_of_mem hk).trans_eq w.partition.parts_sum
    simp only [mem_Icc, Fintype.card_fin] at h2 ⊢
    omega
  have h := w.partition.parts_sum
  rw [Finset.sum_multiset_count, sum_subset hsub fun k _ hk => by
    rw [Multiset.count_eq_zero.2 fun h => hk (Multiset.mem_toFinset.2 h), zero_smul]] at h
  simpa [cycleTypeCount, smul_eq_mul, mul_comm] using h

/- The type of `w`, extended by zero outside `[1, n]`. -/
private def typeVector (w : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if i ∈ Icc 1 n then cycleTypeCount w i else 0

/- Proposition 1.3.2 counts each fibre of `typeVector`. -/
private lemma card_filter_typeVector_eq {c : ℕ → ℕ} (hc : ∑ i ∈ Icc 1 n, i * c i = n)
    (hsupp : ∀ i, c i ≠ 0 → i ∈ Icc 1 n)
    [DecidablePred fun w : Equiv.Perm (Fin n) => typeVector w = c] :
    ((univ.filter fun w : Equiv.Perm (Fin n) => typeVector w = c).card : ℚ) =
      n.factorial / ∏ i ∈ Icc 1 n, ((i : ℚ) ^ c i * ((c i).factorial : ℚ)) := by
  rw [← card_cycleTypeCount_eq (β := Fin n) (Fintype.card_fin n) c hc]
  congr 2
  ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl i hi
    simp only [typeVector, if_pos hi]
  · intro H
    funext i
    by_cases hi : i ∈ Icc 1 n
    · simp only [typeVector, if_pos hi, H i hi]
    · simp only [typeVector, if_neg hi]
      by_contra h
      exact hi (hsupp i (Ne.symm h))

/-- **Theorem 1.3.3**: `∑_{n ≥ 0} Z_n x^n = exp(t_1 x + t_2 x^2 / 2 + t_3 x^3 / 3 + ⋯)`. The
inner series has coefficient `t_i / i` at `x^i` (and `0` at `x^0`, as `(0 : ℚ)⁻¹ = 0`). -/
@[enumerative_combinatorics "thm_1_3_3"]
theorem powerSeries_mk_cycleIndicator :
    PowerSeries.mk cycleIndicator =
      PowerSeries.subst
        (PowerSeries.mk fun i : ℕ => (i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ))
        (PowerSeries.exp (MvPolynomial ℕ ℚ)) := by
  classical
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mk, coeff_subst_exp_cycleSeries]
  set T := ((range (n + 1)).biUnion fun k => (Icc 1 n).piAntidiag k).filter
    (fun c : ℕ → ℕ => ∑ i ∈ Icc 1 n, i * c i = n)
  have hτ : ∀ w : Equiv.Perm (Fin n), typeVector w ∈ T := by
    intro w
    have hs : ∑ i ∈ Icc 1 n, i * typeVector w i = n :=
      (sum_congr rfl fun i hi => by simp only [typeVector, if_pos hi]).trans
        (sum_mul_cycleTypeCount w)
    refine mem_filter.2 ⟨mem_biUnion.2 ⟨∑ i ∈ Icc 1 n, typeVector w i, mem_range.2 ?_,
      mem_piAntidiag.2 ⟨rfl, fun i hi => ?_⟩⟩, hs⟩
    · calc ∑ i ∈ Icc 1 n, typeVector w i ≤ ∑ i ∈ Icc 1 n, i * typeVector w i :=
            sum_le_sum fun i hi => Nat.le_mul_of_pos_left _ (mem_Icc.1 hi).1
        _ < n + 1 := by omega
    · by_contra h
      exact hi (by simp only [typeVector, if_neg h])
  rw [cycleIndicator, ← sum_fiberwise_of_maps_to (fun w _ => hτ w), mul_sum]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨hc₁, hc₂⟩ := mem_filter.1 hc
  obtain ⟨k, -, hk⟩ := mem_biUnion.1 hc₁
  have hinner : ∑ w ∈ (univ : Finset (Equiv.Perm (Fin n))) with typeVector w = c,
      ∏ i ∈ Icc 1 n, (MvPolynomial.X i : MvPolynomial ℕ ℚ) ^ cycleTypeCount w i =
      ∑ w ∈ (univ : Finset (Equiv.Perm (Fin n))) with typeVector w = c,
        ∏ i ∈ Icc 1 n, (MvPolynomial.X i : MvPolynomial ℕ ℚ) ^ c i :=
    sum_congr rfl fun w hw => prod_congr rfl fun i hi => by
      rw [← (mem_filter.1 hw).2]
      simp only [typeVector, if_pos hi]
  rw [hinner, sum_const, nsmul_eq_mul, ← mul_assoc, ← map_natCast MvPolynomial.C, ← map_mul,
    card_filter_typeVector_eq hc₂ (mem_piAntidiag.1 hk).2, one_div, div_eq_mul_inv,
    inv_mul_cancel_left₀ (by positivity)]

/-- The book's example `w = 4271365 = (14)(2)(375)(6)`, written `0`-indexed. -/
private def examplePerm : Equiv.Perm (Fin 7) :=
  ⟨![3, 1, 6, 0, 2, 5, 4], ![3, 1, 4, 0, 6, 5, 2], by decide, by decide⟩

/-- `ŵ = 2416753`, `0`-indexed. -/
example : fundamentalWord examplePerm = ![1, 3, 0, 5, 6, 4, 2] := by decide +kernel

example : cycleTypeCount examplePerm 1 = 2 ∧ cycleTypeCount examplePerm 2 = 1 ∧
    cycleTypeCount examplePerm 3 = 1 := by decide +kernel

example : numCycles examplePerm = 4 ∧ (ltrMaxima (fundamentalWord examplePerm)).card = 4 := by
  decide +kernel

end EnumerativeCombinatorics
