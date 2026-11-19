/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Eulerian.Basic
public import EnumerativeCombinatorics.Poset.Graded

/-!
# The recursion of the toric `h`- and `g`-polynomials

The defining recursion (3.74)-(3.76) of the toric polynomials `toricF` and `toricG` of a finite
poset with `0̂`, and the elementary facts about ranks used with it.

## Main results

* `toricF_bot`, `toricG_bot`: `f(0̂) = g(0̂) = 1`.
* `toricF_of_ne_bot`: `f(t) = ∑_{s < t} g(s) (x - 1)^{ρ(t) - 1 - ρ(s)}` for `t ≠ 0̂`.
* `toricG_of_ne_bot`: `g(t)` is the truncation at degree `⌊(ρ(t) - 1)/2⌋` of `(1 - x) f(t)`.
* `natDegree_toricG_le`: `deg g(t) ≤ ⌊(ρ(t) - 1)/2⌋`.
* `coeff_toricG`: the coefficients of `g(t)`.
* `ite_toricG_add_mul_toricF_eq_sum`: `g(u) + (x - 1) f(u) = ∑_{s ≤ u} g(s) (x - 1)^{ρ(u) - ρ(s)}`
  for `u ≠ 0̂`.
* `reflect_X_sub_one_pow`: `x^k (x - 1)^k (1/x) = (1 - x)^k`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

section Rank

variable {α : Type*} [PartialOrder α]

/-- In a finite poset the rank is strictly monotone. -/
theorem posetRank_strictMono_of_finite [Finite α] : StrictMono (posetRank : α → ℕ) := by
  intro s t hst
  unfold posetRank
  have h1 := height_ne_top_of_finite s
  have h2 := height_ne_top_of_finite t
  have := Order.height_strictMono hst (lt_top_iff_ne_top.2 h1)
  lift Order.height s to ℕ using h1 with a
  lift Order.height t to ℕ using h2 with b
  simpa using this

/-- The bottom element has rank `0`. -/
@[simp]
theorem posetRank_bot [OrderBot α] : posetRank (⊥ : α) = 0 :=
  posetRank_eq_zero_of_isMin isMin_bot

/-- In a finite poset with `0̂`, every element other than `0̂` has positive rank. -/
theorem posetRank_pos_of_ne_bot [Finite α] [OrderBot α] {s : α} (hs : s ≠ ⊥) :
    0 < posetRank s :=
  Nat.pos_of_ne_zero fun h => hs (isMin_iff_eq_bot.1 (posetRank_eq_zero_iff.1 h))

end Rank

section XSubOne

/-- The polynomial `(x - 1)^k` is monic. -/
theorem monic_X_sub_one_pow (k : ℕ) : ((X - 1 : ℤ[X]) ^ k).Monic := by
  simpa using (monic_X_sub_C (1 : ℤ)).pow k

/-- The polynomial `(x - 1)^k` has degree `k`. -/
theorem natDegree_X_sub_one_pow (k : ℕ) : ((X - 1 : ℤ[X]) ^ k).natDegree = k := by
  rw [← C_1, natDegree_pow, natDegree_X_sub_C, mul_one]

/-- `x^k (y^k)(1/x) = (-y)^k` for `y = x - 1`. -/
theorem reflect_X_sub_one_pow (k : ℕ) :
    ((X - 1 : ℤ[X]) ^ k).reflect k = (-(X - 1)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (X - 1 : ℤ[X]).natDegree ≤ 1 := by
      simpa using (natDegree_X_sub_one_pow 1).le
    rw [pow_succ, reflect_mul _ _ (natDegree_X_sub_one_pow k).le h1, ih, pow_succ]
    congr 1
    rw [reflect_sub, reflect_one_X, reflect_one]
    ring

/-- `reflect N` commutes with finite sums. -/
theorem reflect_finset_sum {R ι : Type*} [Semiring R] (N : ℕ) (s : Finset ι) (p : ι → R[X]) :
    (∑ i ∈ s, p i).reflect N = ∑ i ∈ s, (p i).reflect N :=
  map_sum (⟨⟨reflect N, reflect_zero⟩, fun f g => reflect_add f g N⟩ : R[X] →+ R[X]) p s

end XSubOne

section Toric

variable {α : Type*} [PartialOrder α] [OrderBot α] [Fintype α] [DecidableEq α]
  [LocallyFiniteOrder α]

/-- The pair `(f(t), g(t))` satisfies the defining recursion: it is `(1, 1)` at `t = 0̂`, and
otherwise `f(t) = ∑_{s < t} g(s) (x - 1)^{ρ(t) - 1 - ρ(s)}` and `g(t)` is the truncation at
degree `⌊(ρ(t) - 1)/2⌋` of `(1 - x) f(t)`. -/
theorem toricFG_eq (t : α) :
    toricFG α t = if t = ⊥ then (1, 1) else
      let f : ℤ[X] := ∑ s ∈ Iio t, toricG α s * (X - 1) ^ (posetRank t - 1 - posetRank s)
      (f, ∑ i ∈ range ((posetRank t - 1) / 2 + 1), C (((1 - X) * f).coeff i) * X ^ i) := by
  rw [toricFG, WellFounded.fix_eq]
  split_ifs
  · rfl
  · simp only [toricG]
    rw [← Finset.sum_attach (Iio t)]
    rfl

/-- The toric `h`-polynomial of `0̂` is `1`. -/
@[simp]
theorem toricF_bot : toricF α ⊥ = 1 := by
  simp [toricF, toricFG_eq]

/-- The toric `g`-polynomial of `0̂` is `1`. -/
@[simp]
theorem toricG_bot : toricG α ⊥ = 1 := by
  simp [toricG, toricFG_eq]

/-- For `t ≠ 0̂`, `f(t) = ∑_{s < t} g(s) (x - 1)^{ρ(t) - 1 - ρ(s)}`. -/
theorem toricF_of_ne_bot {t : α} (ht : t ≠ ⊥) :
    toricF α t = ∑ s ∈ Iio t, toricG α s * (X - 1) ^ (posetRank t - 1 - posetRank s) := by
  rw [toricF, toricFG_eq, if_neg ht]

/-- For `t ≠ 0̂`, `g(t)` is the truncation at degree `⌊(ρ(t) - 1)/2⌋` of `(1 - x) f(t)`. -/
theorem toricG_of_ne_bot {t : α} (ht : t ≠ ⊥) :
    toricG α t = ∑ i ∈ range ((posetRank t - 1) / 2 + 1),
      C (((1 - X) * toricF α t).coeff i) * X ^ i := by
  rw [toricG, toricFG_eq, if_neg ht, toricF_of_ne_bot ht]

/-- The toric `g`-polynomial satisfies `deg g(t) ≤ ⌊(ρ(t) - 1)/2⌋`. -/
theorem natDegree_toricG_le (t : α) : (toricG α t).natDegree ≤ (posetRank t - 1) / 2 := by
  by_cases ht : t = ⊥
  · simp [ht]
  rw [toricG_of_ne_bot ht]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := mem_range.1 hi
  omega

/-- `g(u) + (x - 1) f(u) = ∑_{s ≤ u} g(s) (x - 1)^{ρ(u) - ρ(s)}` for `u ≠ 0̂`, and `1` is the
right side at `u = 0̂`. -/
theorem ite_toricG_add_mul_toricF_eq_sum (u : α) :
    (if u = ⊥ then 1 else toricG α u + (X - 1) * toricF α u) =
      ∑ s ∈ Iic u, toricG α s * (X - 1) ^ (posetRank u - posetRank s) := by
  by_cases hu : u = ⊥
  · subst hu
    simp
  rw [if_neg hu, toricF_of_ne_bot hu, ← Iio_insert, sum_insert notMem_Iio_self, mul_sum,
    Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have := posetRank_strictMono_of_finite (mem_Iio.1 hs)
  rw [show posetRank u - posetRank s = posetRank u - 1 - posetRank s + 1 by omega, pow_succ]
  ring

/-- For `t ≠ 0̂`, the coefficient of `x^j` in `g(t)` is that of `(1 - x) f(t)` when
`j ≤ ⌊(ρ(t) - 1)/2⌋`, and `0` otherwise. -/
theorem coeff_toricG (t : α) (j : ℕ) (ht : t ≠ ⊥) :
    (toricG α t).coeff j =
      if j ≤ (posetRank t - 1) / 2 then ((1 - X) * toricF α t).coeff j else 0 := by
  rw [toricG_of_ne_bot ht, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp

end Toric

end EnumerativeCombinatorics
