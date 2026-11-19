/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.CompatibleFunction
public import EnumerativeCombinatorics.Permutation.CycleIndicator
public import EnumerativeCombinatorics.Permutation.FundamentalWord
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Eulerian numbers and excedances

Results of Section 1.4 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 40-41: excedances and
weak excedances, their relation to descents through the fundamental bijection `w ↦ ŵ`
(Proposition 1.4.3), the recurrence (1.39) for the Eulerian numbers, the generating function
`∑_m m ^ d x ^ m = A_d(x) / (1 - x) ^ (d + 1)` (Proposition 1.4.4) and the exponential generating
function of the Eulerian polynomials (Proposition 1.4.5).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

section Descents

variable {α : Type*} [LinearOrder α]

/-- `des` counts the positions `i` (0-based) followed by a smaller letter. -/
theorem des_eq_card_filter (u : Fin n → α) :
    des u = (univ.filter fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ u j < u i).card := by
  unfold des descentSet
  exact card_image_of_injective _ fun a b h => Fin.ext (by simpa using h)

/-- Exactly `n - 1` positions `i` of `Fin n` have a successor `i + 1 < n`. -/
theorem card_filter_succ_lt : (univ.filter fun i : Fin n => i.val + 1 < n).card = n - 1 := by
  have : (univ.filter fun i : Fin n => i.val + 1 < n) =
      univ.filter fun i : Fin n => i.val < n - 1 := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [this, Fin.card_filter_val_lt]
  omega

/-- A word of length `n` has at most `n - 1` descents. -/
theorem des_le_sub_one (u : Fin n → α) : des u ≤ n - 1 := by
  rw [des_eq_card_filter, ← card_filter_succ_lt]
  refine card_le_card fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨j, hj, -⟩ := hi
  omega

/-- For an injective word, every position followed by a letter is an ascent or a descent, so the
descents of `u` and of its complement `rev ∘ u` add up to `n - 1`. -/
theorem des_add_des_rev (u : Fin n → Fin n) (hu : Function.Injective u) :
    des u + des (Fin.rev ∘ u) = n - 1 := by
  rw [des_eq_card_filter, des_eq_card_filter, ← card_filter_succ_lt, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, Function.comp_apply, Fin.rev_lt_rev]
    refine ⟨by rintro (⟨j, hj, -⟩ | ⟨j, hj, -⟩) <;> omega, fun hi => ?_⟩
    have hne : u ⟨i.val + 1, hi⟩ ≠ u i := fun h => by simpa using congrArg Fin.val (hu h)
    exact (lt_or_gt_of_ne hne).imp (⟨_, rfl, ·⟩) (⟨_, rfl, ·⟩)
  · rw [disjoint_filter]
    rintro i - ⟨j, hj, h⟩ ⟨j', hj', h'⟩
    obtain rfl : j = j' := Fin.ext (by omega)
    exact lt_asymm h (Fin.rev_lt_rev.mp h')

end Descents

/-- For `d ≥ 1`, the Eulerian number `A(d, k + 1)` is the number of permutations of `[d]` with
exactly `k` descents. -/
@[enumerative_combinatorics "lem_1_4_p39_eulerian_eq_card"]
theorem eulerian_succ_eq_card (d k : ℕ) (hd : 1 ≤ d) :
    eulerian d (k + 1) = (univ.filter fun w : Equiv.Perm (Fin d) => des ⇑w = k).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [eulerian, eulerianPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  simp only [eq_iff_iff]
  omega

/-- `d - des(ŵ)` is the number of weak excedances of `w ∈ S_d`, where `ŵ` is the word obtained
from the standard form of `w` by erasing the parentheses. -/
@[enumerative_combinatorics "lem_1_4_p40_des_hat"]
theorem sub_des_fundamentalWord (w : Equiv.Perm (Fin n)) :
    n - des (fundamentalWord w) = (weakExcedances w).card := by
  have hdes : des (fundamentalWord w) = (univ.filter fun x => w x < x).card := by
    rw [des_eq_card_filter]
    refine card_equiv (Equiv.ofBijective _ (fundamentalWord_bijective w)) fun i => ?_
    simp [exists_descent_fundamentalWord_iff]
  have hsum := card_filter_add_card_filter_not (s := univ) fun x : Fin n => w x < x
  simp only [not_lt, card_univ, Fintype.card_fin] at hsum
  rw [hdes, weakExcedances]
  omega

/-- The symmetry of the Eulerian numbers: `A(d, d - k) = A(d, k + 1)` for `k < d`. -/
@[enumerative_combinatorics "lem_1_4_p40_eulerian_symm"]
theorem eulerian_sub_eq_eulerian_succ (d k : ℕ) (hk : k < d) :
    eulerian d (d - k) = eulerian d (k + 1) := by
  have hd : 1 ≤ d := by omega
  obtain ⟨j, hj⟩ : ∃ j, d - k = j + 1 := ⟨d - k - 1, by omega⟩
  rw [hj, eulerian_succ_eq_card d j hd, eulerian_succ_eq_card d k hd]
  refine card_equiv (Equiv.mulLeft Fin.revPerm) fun w => ?_
  have := des_add_des_rev (⇑w) w.injective
  have hrev : (⇑(Fin.revPerm : Equiv.Perm (Fin d))) = Fin.rev := funext Fin.revPerm_apply
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, Equiv.Perm.coe_mul, hrev]
  omega

/-- `A(d, k + 1) = 0` once `k ≥ d`: a permutation of `[d]` has at most `d - 1` descents. -/
theorem eulerian_succ_eq_zero (d k : ℕ) (hk : d ≤ k) : eulerian d (k + 1) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [eulerian, eulerianPoly, Polynomial.coeff_one]
  rw [eulerian_succ_eq_card d k hd, card_eq_zero, filter_eq_empty_iff]
  intro w _ h
  have := des_le_sub_one (⇑w)
  omega

/-- The excedances of `w` and the weak excedances of `w⁻¹` together number `n`: `w(i) ≤ i`
exactly when `j = w(i)` satisfies `j ≤ w⁻¹(j)`. -/
theorem card_excedances_add_card_weakExcedances_inv (w : Equiv.Perm (Fin n)) :
    (excedances w).card + (weakExcedances w⁻¹).card = n := by
  have : weakExcedances w⁻¹ = (univ.filter fun i => ¬ i < w i).map w.toEmbedding := by
    ext j
    simp only [weakExcedances, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply,
      not_lt]
    refine ⟨fun h => ⟨w⁻¹ j, by simpa using h, by simp⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩
    simpa using hi
  rw [this, card_map, excedances, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- A permutation of `[n]` with `1 ≤ n` has at least one weak excedance. -/
theorem one_le_card_weakExcedances (w : Equiv.Perm (Fin n)) (hn : 1 ≤ n) :
    1 ≤ (weakExcedances w).card := by
  refine card_pos.mpr ⟨w⁻¹ ⟨n - 1, by omega⟩, ?_⟩
  simp only [weakExcedances, mem_filter, mem_univ, true_and, Fin.le_def]
  rw [show w (w⁻¹ ⟨n - 1, _⟩) = ⟨n - 1, by omega⟩ from w.apply_symm_apply _]
  exact Nat.le_sub_one_of_lt (w⁻¹ _).isLt

/-- **Proposition 1.4.3**, weak excedances: the number of permutations of `[d]` with `k + 1`
weak excedances is the Eulerian number `A(d, k + 1)`. -/
@[enumerative_combinatorics "prop_1_4_3b"]
theorem card_weakExcedances_eq_eulerian (d k : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin d) => (weakExcedances w).card = k + 1).card =
      eulerian d (k + 1) := by
  by_cases hk : k < d
  · obtain ⟨e, he⟩ := exists_equiv_coe_eq_fundamentalWord (n := d)
    rw [← eulerian_sub_eq_eulerian_succ d k hk, show d - k = d - 1 - k + 1 by omega,
      eulerian_succ_eq_card d _ (by omega)]
    refine card_equiv e fun w => ?_
    have := sub_des_fundamentalWord w
    have := des_le_sub_one (fundamentalWord w)
    simp only [mem_filter, mem_univ, true_and, he]
    omega
  · rw [eulerian_succ_eq_zero d k (by omega), card_eq_zero, filter_eq_empty_iff]
    intro w _ h
    have := card_le_univ (weakExcedances w)
    simp only [Fintype.card_fin] at this
    omega

/-- **Proposition 1.4.3**, excedances: for `d ≥ 1`, the number of permutations of `[d]` with `k`
excedances is the Eulerian number `A(d, k + 1)`. (For `d = 0` the book's convention
`A(0, k) = δ_{0k}` makes the statement false at `k = 0`.) -/
@[enumerative_combinatorics "prop_1_4_3a"]
theorem card_excedances_eq_eulerian (d k : ℕ) (hd : 1 ≤ d) :
    (univ.filter fun w : Equiv.Perm (Fin d) => (excedances w).card = k).card =
      eulerian d (k + 1) := by
  by_cases hk : k < d
  · rw [← eulerian_sub_eq_eulerian_succ d k hk, show d - k = d - k - 1 + 1 by omega,
      ← card_weakExcedances_eq_eulerian]
    refine card_equiv (Equiv.inv _) fun w => ?_
    have := card_excedances_add_card_weakExcedances_inv w
    simp only [mem_filter, mem_univ, true_and, Equiv.inv_apply]
    omega
  · rw [eulerian_succ_eq_zero d k (by omega), card_eq_zero, filter_eq_empty_iff]
    intro w _ h
    have := card_excedances_add_card_weakExcedances_inv w
    have := one_le_card_weakExcedances w⁻¹ hd
    omega

/-- Summing (1.51) over `w`: `∑_{w ∈ 𝔖_d} #A_m(w) = m ^ d`. -/
theorem sum_card_compatibleSetBounded (m d : ℕ) :
    ∑ w : Equiv.Perm (Fin d), #(compatibleSetBounded m w) = m ^ d := by
  obtain ⟨e, -⟩ := exists_equiv_sigma_compatibleSetBounded m d
  have := Nat.card_congr e
  simp only [Nat.card_sigma, Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
  rw [this]
  simp

/-- **Proposition 1.4.4**, equation (1.37): `∑_{m ≥ 0} m ^ d x ^ m = A_d(x) / (1 - x) ^ (d + 1)`
for every `d ≥ 0` (with `0 ^ 0 = 1`), stated with the denominator cleared: `(1 - x) ^ (d + 1)` is
a unit of `ℤ⟦x⟧`, so this determines the series. -/
@[enumerative_combinatorics "prop_1_4_4"]
theorem mk_pow_mul_one_sub_X_pow (d : ℕ) :
    PowerSeries.mk (fun m : ℕ => (m : ℤ) ^ d) * (1 - PowerSeries.X) ^ (d + 1) =
      (((eulerianPoly d).map (Nat.castRingHom ℤ) : Polynomial ℤ) : PowerSeries ℤ) := by
  rcases d with _ | d
  · ext m
    rcases m with _ | m <;>
      simp [eulerianPoly, sub_eq_add_neg, mul_add, PowerSeries.coeff_succ_mul_X]
  have hmk : PowerSeries.mk (fun m : ℕ => (m : ℤ) ^ (d + 1)) =
      ∑ w : Equiv.Perm (Fin (d + 1)),
        PowerSeries.mk (fun m => if m = 0 then 0 else (#(compatibleSetBounded m w) : ℤ)) := by
    ext m
    rcases m with _ | m
    · simp
    · simp only [PowerSeries.coeff_mk, map_sum, Nat.add_one_ne_zero, if_false]
      exact_mod_cast (sum_card_compatibleSetBounded (m + 1) (d + 1)).symm
  rw [hmk, sum_mul]
  simp only [powerSeries_card_compatibleSetBounded, eulerianPoly, Polynomial.map_sum,
    Polynomial.map_pow, Polynomial.map_X]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp

/-- `x d/dx ∑_m m ^ d x ^ m = ∑_m m ^ (d + 1) x ^ m`. -/
theorem X_mul_derivative_mk_pow (d : ℕ) :
    PowerSeries.X * PowerSeries.derivative ℤ (PowerSeries.mk fun m : ℕ => (m : ℤ) ^ d) =
      PowerSeries.mk fun m : ℕ => (m : ℤ) ^ (d + 1) := by
  ext m
  rcases m with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp [pow_succ]

/-- The Eulerian polynomials satisfy `A_{d+1}(x) = x (1 - x) A_d'(x) + (d + 1) x A_d(x)`. -/
theorem map_eulerianPoly_succ (d : ℕ) :
    (eulerianPoly (d + 1)).map (Nat.castRingHom ℤ) =
      Polynomial.X * (1 - Polynomial.X) *
          Polynomial.derivative ((eulerianPoly d).map (Nat.castRingHom ℤ)) +
        ((d : Polynomial ℤ) + 1) * Polynomial.X * (eulerianPoly d).map (Nat.castRingHom ℤ) := by
  have hd : ((d : Polynomial ℤ) : PowerSeries ℤ) = d :=
    map_natCast Polynomial.coeToPowerSeries.ringHom d
  rw [← Polynomial.coe_inj]
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, hd, ← PowerSeries.derivative_coe,
    ← mk_pow_mul_one_sub_X_pow, ← X_mul_derivative_mk_pow, Derivation.leibniz,
    Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_X,
    smul_eq_mul]
  push_cast
  ring

/-- The recurrence (1.39): `A(d + 1, k) = k A(d, k) + (d - k + 2) A(d, k - 1)` for `k ≥ 1`,
with the subtraction `d - k + 2` taken in `ℤ`. -/
@[enumerative_combinatorics "lem_1_4_p40_eulerian_recurrence"]
theorem eulerian_succ (d k : ℕ) (hk : 1 ≤ k) :
    (eulerian (d + 1) k : ℤ) =
      k * eulerian d k + ((d : ℤ) - k + 2) * eulerian d (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set p := (eulerianPoly d).map (Nat.castRingHom ℤ)
  have hcoeff (d i : ℕ) :
      (eulerian d i : ℤ) = ((eulerianPoly d).map (Nat.castRingHom ℤ)).coeff i := by
    simp [eulerian, Polynomial.coeff_map]
  have hrw : Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative p +
      ((d : Polynomial ℤ) + 1) * Polynomial.X * p =
      Polynomial.X * (Polynomial.derivative p - Polynomial.X * Polynomial.derivative p +
        Polynomial.C ((d : ℤ) + 1) * p) := by
    simp only [Polynomial.C_add, Polynomial.C_1, map_natCast]
    ring
  rw [hcoeff, hcoeff, hcoeff, map_eulerianPoly_succ, hrw, Polynomial.coeff_X_mul,
    Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative, Nat.add_sub_cancel]
  rcases j with _ | j
  · simp only [Polynomial.coeff_X_mul_zero]
    push_cast
    ring
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- `x ∑_j binom(n, j) ∑_m m ^ j x ^ m = ∑_m (m + 1) ^ n x ^ (m + 1)`, which is
`∑_m m ^ n x ^ m` except for the term `0 ^ 0 = 1` when `n = 0`. -/
theorem X_mul_sum_choose_mk_pow (n : ℕ) :
    PowerSeries.X * ∑ j ∈ range (n + 1),
        (n.choose j : PowerSeries ℤ) * PowerSeries.mk (fun m : ℕ => (m : ℤ) ^ j) =
      PowerSeries.mk (fun m : ℕ => (m : ℤ) ^ n) - if n = 0 then 1 else 0 := by
  ext m
  rcases m with _ | m
  · split_ifs with h <;> simp [h]
  · rw [PowerSeries.coeff_succ_X_mul, map_sum, map_sub]
    simp only [← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
    rw [show (if n = 0 then (1 : PowerSeries ℤ) else 0) = PowerSeries.C (if n = 0 then 1 else 0)
      by split_ifs <;> simp, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m), sub_zero,
      Nat.cast_succ, add_pow]
    refine sum_congr rfl fun j _ => ?_
    ring

/-- The identity behind Proposition 1.4.5:
`A_n(x) = x ∑_{j=0}^n binom(n, j) A_j(x) (1 - x) ^ (n - j)` for `n ≥ 1`, while for `n = 0` the
right side misses `A_0(x)` by `1 - x`. -/
theorem map_eulerianPoly_eq_X_mul_sum (n : ℕ) :
    (eulerianPoly n).map (Nat.castRingHom ℤ) =
      Polynomial.X * ∑ j ∈ range (n + 1), (n.choose j : Polynomial ℤ) *
          (eulerianPoly j).map (Nat.castRingHom ℤ) * (1 - Polynomial.X) ^ (n - j) +
        if n = 0 then 1 - Polynomial.X else 0 := by
  rw [← Polynomial.coe_inj]
  have hite : ((if n = 0 then 1 - Polynomial.X else 0 : Polynomial ℤ) : PowerSeries ℤ) =
      (if n = 0 then 1 else 0) * (1 - PowerSeries.X) ^ (n + 1) := by
    split_ifs with h <;> simp [h]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply (φ := _ + _)]
  simp only [map_add, map_mul, map_sum, map_natCast, map_pow, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, hite]
  simp only [← mk_pow_mul_one_sub_X_pow]
  have key := congrArg (· * (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1))
    (X_mul_sum_choose_mk_pow n)
  simp only [sub_mul, mul_assoc, sum_mul] at key
  rw [← sub_eq_iff_eq_add, ← key]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show n + 1 = (j + 1) + (n - j) by omega, pow_add]
  ring

/-- The identity `A_n(x) = x ∑_{j=0}^n binom(n, j) A_j(x) (1 - x) ^ (n - j)` (plus `1 - x` when
`n = 0`), for the Eulerian polynomials mapped to `ℚ[x]`. -/
theorem map_eulerianPoly_eq_X_mul_sum_rat (n : ℕ) :
    (eulerianPoly n).map (Nat.castRingHom ℚ) =
      Polynomial.X * ∑ j ∈ range (n + 1), (n.choose j : Polynomial ℚ) *
          (eulerianPoly j).map (Nat.castRingHom ℚ) * (1 - Polynomial.X) ^ (n - j) +
        if n = 0 then 1 - Polynomial.X else 0 := by
  have hmap (j : ℕ) : ((eulerianPoly j).map (Nat.castRingHom ℤ)).map (Int.castRingHom ℚ) =
      (eulerianPoly j).map (Nat.castRingHom ℚ) := by
    rw [Polynomial.map_map, RingHom.eq_natCast' ((Int.castRingHom ℚ).comp (Nat.castRingHom ℤ))]
  have := congrArg (Polynomial.map (Int.castRingHom ℚ)) (map_eulerianPoly_eq_X_mul_sum n)
  simp only [hmap, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum,
    Polynomial.map_natCast, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X] at this
  rw [this]
  split_ifs <;> simp

/-- **Proposition 1.4.5**, equation (1.40):
`∑_{d ≥ 0} A_d(x) t ^ d / d! = (1 - x) / (1 - x e ^ {(1 - x) t})`, as power series in `t` over
`ℚ[x]`, stated with the denominator cleared. The denominator `1 - x e ^ {(1 - x) t}` has constant
term `1 - x ≠ 0`, so it is a nonzero element of the integral domain `ℚ[x]⟦t⟧` and the identity
determines the left-hand side. -/
@[enumerative_combinatorics "prop_1_4_5"]
theorem egf_eulerianPoly_mul :
    egf (fun d => (eulerianPoly d).map (Nat.castRingHom ℚ)) *
        (1 - PowerSeries.C Polynomial.X *
          PowerSeries.rescale (1 - Polynomial.X) (PowerSeries.exp (Polynomial ℚ))) =
      PowerSeries.C (1 - Polynomial.X) := by
  refine PowerSeries.ext fun n => ?_
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul]
  simp only [egf, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp,
    PowerSeries.coeff_C, Polynomial.algebraMap_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_eulerianPoly_eq_X_mul_sum_rat n,
    mul_add, mul_left_comm, mul_sum, mul_sum]
  have hterm : ∀ j ∈ range (n + 1),
      Polynomial.X * (Polynomial.C (1 / (n.factorial : ℚ)) *
          ((n.choose j : Polynomial ℚ) * (eulerianPoly j).map (Nat.castRingHom ℚ) *
            (1 - Polynomial.X) ^ (n - j))) =
        Polynomial.C (1 / ((j, n - j).1.factorial : ℚ)) *
            (eulerianPoly (j, n - j).1).map (Nat.castRingHom ℚ) *
          (Polynomial.X * ((1 - Polynomial.X) ^ (j, n - j).2 *
            Polynomial.C (1 / ((j, n - j).2.factorial : ℚ)))) := by
    intro j hj
    have hj : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hc : (1 / (n.factorial : ℚ)) * n.choose j =
        1 / (j.factorial : ℚ) * (1 / ((n - j).factorial : ℚ)) := by
      rw [Nat.cast_choose ℚ hj]
      field_simp
    have hcC : Polynomial.C (1 / (n.factorial : ℚ)) * (n.choose j : Polynomial ℚ) =
        Polynomial.C (1 / (j.factorial : ℚ)) * Polynomial.C (1 / ((n - j).factorial : ℚ)) := by
      rw [← Polynomial.C_eq_natCast, ← map_mul, ← map_mul, hc]
    linear_combination (Polynomial.X * (eulerianPoly j).map (Nat.castRingHom ℚ) *
      (1 - Polynomial.X) ^ (n - j)) * hcC
  rw [sum_congr rfl hterm, add_sub_cancel_left]
  split_ifs with h
  · subst h
    simp
  · simp

example : (univ.filter fun w : Equiv.Perm (Fin 4) => (excedances w).card = 1).card = 11 := by
  decide

example : (univ.filter fun w : Equiv.Perm (Fin 4) => (weakExcedances w).card = 2).card = 11 := by
  decide

end EnumerativeCombinatorics
