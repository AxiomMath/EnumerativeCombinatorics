/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic
public import EnumerativeCombinatorics.AlgebraicSeries.DFinite

/-!
# Algebraic series are D-finite

Section 6.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 190-193:

* `iterate_derivative_mem_adjoin`: in characteristic `0`, every derivative `u⁽ᵏ⁾` of an
  algebraic series `u` lies in `K(x, u)` (the proof of Theorem 6.4.6);
* `IsAlgebraicSeries.isDFinite`, `IsAlgebraicSeries.exists_eq_zero_order_algebraicDegree`,
  `IsAlgebraicSeries.exists_eq_polynomial_order_algebraicDegree_sub_one`: Theorem 6.4.6, an
  algebraic series of degree `d` satisfies an equation (6.31) of order `d` and an equation
  (6.32) of order `d - 1`;
* `IsDFinite.subst`: Theorem 6.4.10, `u(v(x))` is D-finite for `u` D-finite and `v` algebraic
  with `v(0) = 0`.

The field `K` is arbitrary, as in the book, except for `iterate_derivative_mem_adjoin`. The
composition `u(v(x))` is Mathlib's `PowerSeries.subst v u`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries Polynomial
open scoped RatFunc

variable {K : Type*} [Field K]

/-- Evaluating a constant polynomial of `K[x][y]` at a power series gives the coefficient. -/
theorem aeval_C_eq_coe (u : K⟦X⟧) (a : K[X]) : aeval u (C a) = (a : K⟦X⟧) := by
  rw [aeval_C]; rfl

/-- A polynomial in `x`, seen in `K((x))`, lies in `K(x, v)`. -/
theorem ofPowerSeries_coe_mem_adjoin (v : K⟦X⟧) (a : K[X]) :
    (HahnSeries.ofPowerSeries ℤ K (a : K⟦X⟧) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K v : LaurentSeries K)} := by
  rw [RatFunc.coe_coe]
  exact IntermediateField.algebraMap_mem _ _

/-- A nonzero `Q ∈ K[x][y]` with `Q(x, u) = 0` has positive degree in `y`. -/
@[enumerative_combinatorics "lem_6_4_p190_natDegree_pos"]
theorem natDegree_pos_of_aeval_eq_zero {u : K⟦X⟧} {Q : K[X][X]} (hQ : Q ≠ 0)
    (h : aeval u Q = 0) : 0 < Q.natDegree := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [eq_C_of_natDegree_eq_zero h0, aeval_C_eq_coe, Polynomial.coe_eq_zero_iff] at h
  exact hQ (by rw [eq_C_of_natDegree_eq_zero h0, h, map_zero])

/-- The set of power series `w` with `w, w' ∈ K(x, u)` is closed under products. -/
theorem mem_adjoin_and_derivative_mem_adjoin_mul {u a b : K⟦X⟧}
    (ha : HahnSeries.ofPowerSeries ℤ K a ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} ∧
      HahnSeries.ofPowerSeries ℤ K (d⁄dX K a) ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)})
    (hb : HahnSeries.ofPowerSeries ℤ K b ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} ∧
      HahnSeries.ofPowerSeries ℤ K (d⁄dX K b) ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) :
    HahnSeries.ofPowerSeries ℤ K (a * b) ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} ∧
      HahnSeries.ofPowerSeries ℤ K (d⁄dX K (a * b)) ∈
        IntermediateField.adjoin (RatFunc K)
          {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} := by
  refine ⟨by rw [map_mul]; exact mul_mem ha.1 hb.1, ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)

/-- The set of power series `w` with `w, w' ∈ K(x, u)` is closed under sums. -/
theorem mem_adjoin_and_derivative_mem_adjoin_add {u a b : K⟦X⟧}
    (ha : HahnSeries.ofPowerSeries ℤ K a ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} ∧
      HahnSeries.ofPowerSeries ℤ K (d⁄dX K a) ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)})
    (hb : HahnSeries.ofPowerSeries ℤ K b ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} ∧
      HahnSeries.ofPowerSeries ℤ K (d⁄dX K b) ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) :
    HahnSeries.ofPowerSeries ℤ K (a + b) ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} ∧
      HahnSeries.ofPowerSeries ℤ K (d⁄dX K (a + b)) ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} :=
  ⟨by rw [map_add]; exact add_mem ha.1 hb.1,
    by rw [Derivation.map_add, map_add]; exact add_mem ha.2 hb.2⟩

/-- If `u' ∈ K(x, u)`, every element `y` of `K(x, u)` is a quotient `a / b` of power series
`a, b` with `a, a', b, b' ∈ K(x, u)` and `b ≠ 0`. -/
theorem exists_mul_eq_of_mem_adjoin {u : K⟦X⟧}
    (h : (HahnSeries.ofPowerSeries ℤ K (d⁄dX K u) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)})
    {y : LaurentSeries K}
    (hy : y ∈ IntermediateField.adjoin (RatFunc K)
      {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) :
    ∃ a b : K⟦X⟧,
      (HahnSeries.ofPowerSeries ℤ K a ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} ∧
      HahnSeries.ofPowerSeries ℤ K (d⁄dX K a) ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) ∧
      (HahnSeries.ofPowerSeries ℤ K b ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} ∧
      HahnSeries.ofPowerSeries ℤ K (d⁄dX K b) ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) ∧
      HahnSeries.ofPowerSeries ℤ K b ≠ 0 ∧
      y * HahnSeries.ofPowerSeries ℤ K b = HahnSeries.ofPowerSeries ℤ K a := by
  have hpoly : ∀ c : K[X],
      HahnSeries.ofPowerSeries ℤ K (c : K⟦X⟧) ∈
        IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} ∧
      HahnSeries.ofPowerSeries ℤ K (d⁄dX K (c : K⟦X⟧)) ∈
        IntermediateField.adjoin (RatFunc K)
          {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} := fun c =>
    ⟨ofPowerSeries_coe_mem_adjoin u c, by
      rw [derivative_coe]; exact ofPowerSeries_coe_mem_adjoin u _⟩
  have h1 := hpoly 1
  rw [Polynomial.coe_one] at h1
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨u, 1, ⟨IntermediateField.mem_adjoin_simple_self _ _, h⟩, h1, by simp, by simp⟩
  | algebraMap r =>
    have hden : algebraMap K[X] (RatFunc K) r.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 r.denom_ne_zero
    refine ⟨(r.num : K⟦X⟧), (r.denom : K⟦X⟧), hpoly _, hpoly _, ?_, ?_⟩
    · rw [RatFunc.coe_coe]
      exact (_root_.map_ne_zero _).2 hden
    · rw [RatFunc.coe_coe, RatFunc.coe_coe, ← map_mul]
      congr 1
      exact ((div_eq_iff hden).1 (RatFunc.num_div_denom r)).symm
  | add x y _ _ hx hy =>
    obtain ⟨a₁, b₁, ha₁, hb₁, hb₁0, hx⟩ := hx
    obtain ⟨a₂, b₂, ha₂, hb₂, hb₂0, hy⟩ := hy
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
      mem_adjoin_and_derivative_mem_adjoin_add (mem_adjoin_and_derivative_mem_adjoin_mul ha₁ hb₂)
        (mem_adjoin_and_derivative_mem_adjoin_mul ha₂ hb₁),
      mem_adjoin_and_derivative_mem_adjoin_mul hb₁ hb₂,
      by rw [map_mul]; exact mul_ne_zero hb₁0 hb₂0, ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← hx, ← hy]
    ring
  | inv x _ hx =>
    obtain ⟨a, b, ha, hb, hb0, hx⟩ := hx
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨0, 1, by simp, h1, by simp, by simp⟩
    · refine ⟨b, a, hb, ha, ?_, ?_⟩
      · rw [← hx]; exact mul_ne_zero hx0 hb0
      · rw [← hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  | mul x y _ _ hx hy =>
    obtain ⟨a₁, b₁, ha₁, hb₁, hb₁0, hx⟩ := hx
    obtain ⟨a₂, b₂, ha₂, hb₂, hb₂0, hy⟩ := hy
    refine ⟨a₁ * a₂, b₁ * b₂, mem_adjoin_and_derivative_mem_adjoin_mul ha₁ ha₂,
      mem_adjoin_and_derivative_mem_adjoin_mul hb₁ hb₂,
      by rw [map_mul]; exact mul_ne_zero hb₁0 hb₂0, ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]
    ring

/-- If `u' ∈ K(x, u)`, then `w' ∈ K(x, u)` for every power series `w ∈ K(x, u)`. -/
theorem derivative_mem_adjoin_of_mem_adjoin {u w : K⟦X⟧}
    (h : (HahnSeries.ofPowerSeries ℤ K (d⁄dX K u) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)})
    (hw : (HahnSeries.ofPowerSeries ℤ K w : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) :
    (HahnSeries.ofPowerSeries ℤ K (d⁄dX K w) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} := by
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := exists_mul_eq_of_mem_adjoin h hw
  rw [← map_mul] at hab
  have hab' := HahnSeries.ofPowerSeries_injective hab
  have hd : w * d⁄dX K b + b * d⁄dX K w = d⁄dX K a := by
    rw [← hab', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have key : HahnSeries.ofPowerSeries ℤ K (d⁄dX K w) =
      (HahnSeries.ofPowerSeries ℤ K (d⁄dX K a) -
        HahnSeries.ofPowerSeries ℤ K w * HahnSeries.ofPowerSeries ℤ K (d⁄dX K b)) /
        HahnSeries.ofPowerSeries ℤ K b := by
    rw [eq_div_iff hb0, ← hd, map_add, map_mul, map_mul]
    ring
  rw [key]
  exact div_mem (sub_mem ha.2 (mul_mem hw hb.2)) hb.1

/-- If `u' ∈ K(x, u)`, then `u⁽ᵏ⁾ ∈ K(x, u)` for all `k ≥ 0`: the derivative of `K((x))` maps
`K(x, u)` into itself (the proof of Theorem 6.4.6, p. 190, "continually differentiating"). -/
@[enumerative_combinatorics "lem_6_4_p190_iterate_derivative_mem_adjoin_of_derivative"]
theorem iterate_derivative_mem_adjoin_of_derivative_mem {u : K⟦X⟧}
    (h : (HahnSeries.ofPowerSeries ℤ K (d⁄dX K u) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)})
    (k : ℕ) :
    (HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[k] u) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} := by
  induction k with
  | zero => exact IntermediateField.mem_adjoin_simple_self _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact derivative_mem_adjoin_of_mem_adjoin h ih

/-- (6.11)-(6.12) over any field: if `P(x, u) = 0` and `(∂P/∂y)(x, u) ≠ 0`, then
`u' ∈ K(x, u)`. -/
@[enumerative_combinatorics "lem_6_4_p190_derivative_mem_adjoin_of_aeval_derivative_ne_zero"]
theorem derivative_mem_adjoin_of_aeval_derivative_ne_zero {u : K⟦X⟧} {P : K[X][X]}
    (hP : aeval u P = 0) (hP' : aeval u (derivative P) ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ K (d⁄dX K u) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} := by
  obtain ⟨R, hR⟩ := exists_derivative_aeval_eq u P
  rw [hP, map_zero] at hR
  have hne : HahnSeries.ofPowerSeries ℤ K (aeval u (derivative P)) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 hP'
  have key : HahnSeries.ofPowerSeries ℤ K (d⁄dX K u) =
      -HahnSeries.ofPowerSeries ℤ K (aeval u R) /
        HahnSeries.ofPowerSeries ℤ K (aeval u (derivative P)) := by
    rw [eq_div_iff hne, ← map_neg, ← map_mul]
    congr 1
    linear_combination -hR
  rw [key]
  have hu := IntermediateField.mem_adjoin_simple_self (RatFunc K)
    (HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)
  exact div_mem (neg_mem (ofPowerSeries_aeval_mem hu R)) (ofPowerSeries_aeval_mem hu _)

/-- If `K` has characteristic `0` and `u ∈ K[[x]]` is algebraic, then `u⁽ᵏ⁾ ∈ K(x, u)` for all
`k ≥ 0` (the proof of Theorem 6.4.6, p. 190, from (6.12)). -/
@[enumerative_combinatorics "lem_6_4_p190_iterate_derivative_mem_adjoin"]
theorem iterate_derivative_mem_adjoin [CharZero K] {u : K⟦X⟧} (hu : IsAlgebraicSeries u)
    (k : ℕ) :
    (HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[k] u) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} := by
  classical
  have hex : ∃ n, ∃ P : K[X][X], P ≠ 0 ∧ P.natDegree = n ∧ aeval u P = 0 := by
    obtain ⟨P, hP0, hPu⟩ := hu
    exact ⟨_, P, hP0, rfl, hPu⟩
  obtain ⟨P, hP0, hPd, hPu⟩ := Nat.find_spec hex
  have hP' : aeval u (derivative P) ≠ 0 := by
    intro h
    have hd0 : derivative P ≠ 0 := fun h0 =>
      (natDegree_pos_of_aeval_eq_zero hP0 hPu).ne'
        (Polynomial.derivative_eq_zero.1 h0)
    have hlt := natDegree_derivative_lt (natDegree_pos_of_aeval_eq_zero hP0 hPu).ne'
    rw [hPd] at hlt
    exact Nat.find_min hex hlt ⟨_, hd0, rfl, h⟩
  exact iterate_derivative_mem_adjoin_of_derivative_mem
    (derivative_mem_adjoin_of_aeval_derivative_ne_zero hPu hP') k

/-- The degree of `u` is at most the `y`-degree of any nonzero `Q ∈ K[x][y]` with
`Q(x, u) = 0`. -/
@[enumerative_combinatorics "lem_6_4_p190_algebraicDegree_le_natDegree"]
theorem algebraicDegree_le_natDegree {u : K⟦X⟧} {Q : K[X][X]} (hQ : Q ≠ 0)
    (h : aeval u Q = 0) : algebraicDegree u ≤ Q.natDegree :=
  Nat.sInf_le ⟨natDegree_pos_of_aeval_eq_zero hQ h, Q, hQ, le_rfl, h⟩

/-- An algebraic series `u` of degree `d` is a root of a nonzero `P ∈ K[x][y]` of `y`-degree
exactly `d`. -/
@[enumerative_combinatorics "lem_6_4_p190_exists_natDegree_eq_algebraicDegree"]
theorem IsAlgebraicSeries.exists_natDegree_eq_algebraicDegree {u : K⟦X⟧}
    (hu : IsAlgebraicSeries u) :
    ∃ P : K[X][X], P ≠ 0 ∧ P.natDegree = algebraicDegree u ∧ aeval u P = 0 := by
  obtain ⟨Q, hQ, h⟩ := hu
  have hmem : algebraicDegree u ∈
      {d : ℕ | 0 < d ∧ ∃ P : K[X][X], P ≠ 0 ∧ P.natDegree ≤ d ∧ aeval u P = 0} :=
    Nat.sInf_mem ⟨Q.natDegree, natDegree_pos_of_aeval_eq_zero hQ h, Q, hQ, le_rfl, h⟩
  obtain ⟨-, P, hP, hle, hPu⟩ := hmem
  exact ⟨P, hP, le_antisymm hle (algebraicDegree_le_natDegree hP hPu), hPu⟩

/-- If `P` is a minimal-degree polynomial for `u` and `u` is also a root of `P'`, then
`P' = 0`. -/
theorem derivative_eq_zero_of_aeval_derivative_eq_zero {u : K⟦X⟧} {P : K[X][X]} (hP0 : P ≠ 0)
    (hPd : P.natDegree = algebraicDegree u) (hPu : aeval u P = 0)
    (h : aeval u (derivative P) = 0) : derivative P = 0 := by
  by_contra h0
  have h₁ := algebraicDegree_le_natDegree h0 h
  have h₂ := natDegree_derivative_lt (natDegree_pos_of_aeval_eq_zero hP0 hPu).ne'
  omega

/-- Evaluating `P ∈ K[x][y]` at a power series commutes with the embedding
`K[[x]] → K((x))`. -/
theorem aeval_ofPowerSeries_eq (u : K⟦X⟧) (P : K[X][X]) :
    aeval (HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K) P =
      HahnSeries.ofPowerSeries ℤ K (aeval u P) := by
  have : IsScalarTower K[X] K⟦X⟧ (LaurentSeries K) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact aeval_algebraMap_apply (LaurentSeries K) u P

/-- The image of a polynomial under `K[x] → K(x) → K((x))` is its image under
`K[x] → K[[x]] → K((x))`. -/
theorem algebraMap_ratFunc_algebraMap_polynomial (p : K[X]) :
    algebraMap (RatFunc K) (LaurentSeries K) (algebraMap K[X] (RatFunc K) p) =
      HahnSeries.ofPowerSeries ℤ K (p : K⟦X⟧) := by
  rw [← IsScalarTower.algebraMap_apply]
  rfl

/-- A root `u ∈ K[[x]]` of a nonzero `P ∈ K[x][y]` is a root of the nonzero image of `P` in
`K(x)[y]`, viewed in `K((x))`. -/
theorem aeval_ofPowerSeries_map_ratFunc_eq_zero {u : K⟦X⟧} {P : K[X][X]} (hP : P ≠ 0)
    (h : aeval u P = 0) :
    P.map (algebraMap K[X] (RatFunc K)) ≠ 0 ∧
      aeval (HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)
        (P.map (algebraMap K[X] (RatFunc K))) = 0 :=
  ⟨(Polynomial.map_ne_zero_iff (IsFractionRing.injective K[X] (RatFunc K))).mpr hP, by
    rw [aeval_map_algebraMap, aeval_ofPowerSeries_eq, h, map_zero]⟩

/-- A root `u ∈ K[[x]]` of a nonzero `P ∈ K[x][y]` is integral over `K(x)` in `K((x))`. -/
theorem isIntegral_ofPowerSeries_of_aeval_eq_zero {u : K⟦X⟧} {P : K[X][X]} (hP : P ≠ 0)
    (h : aeval u P = 0) :
    IsIntegral (RatFunc K) (HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K) :=
  (isAlgebraic_iff_isIntegral).mp ⟨_, (aeval_ofPowerSeries_map_ratFunc_eq_zero hP h).1,
    (aeval_ofPowerSeries_map_ratFunc_eq_zero hP h).2⟩

/-- If `u ∈ K[[x]]` is a root of a nonzero `P ∈ K[x][y]`, then
`dim_{K(x)} K(x, u) ≤ deg_y P`. -/
theorem finrank_adjoin_ofPowerSeries_le_natDegree {u : K⟦X⟧} {P : K[X][X]} (hP : P ≠ 0)
    (h : aeval u P = 0) :
    Module.finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K)
      {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) ≤ P.natDegree := by
  obtain ⟨hQ, hQu⟩ := aeval_ofPowerSeries_map_ratFunc_eq_zero hP h
  rw [IntermediateField.adjoin.finrank (isIntegral_ofPowerSeries_of_aeval_eq_zero hP h),
    ← natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K)) P]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hQ hQu)

/-- If `u` is algebraic of degree `d` and `w₀, …, w_d ∈ K[[x]]` lie in `K(x, u)`, then
`p₀w₀ + ⋯ + p_d w_d = 0` for some polynomials `pⱼ ∈ K[x]`, not all `0` (since
`dim_{K(x)} K(x, u) = d`; the proof of Theorem 6.4.6). -/
@[enumerative_combinatorics "lem_6_4_p190_exists_polynomial_relation"]
theorem IsAlgebraicSeries.exists_polynomial_relation {u : K⟦X⟧} (hu : IsAlgebraicSeries u)
    (w : Fin (algebraicDegree u + 1) → K⟦X⟧)
    (hw : ∀ j, (HahnSeries.ofPowerSeries ℤ K (w j) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) :
    ∃ p : Fin (algebraicDegree u + 1) → K[X], p ≠ 0 ∧ ∑ j, (p j : K⟦X⟧) * w j = 0 := by
  set F := IntermediateField.adjoin (RatFunc K)
    {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}
  obtain ⟨P, hP, hdeg, hPu⟩ := hu.exists_natDegree_eq_algebraicDegree
  have hfin : Module.finrank (RatFunc K) F ≤ algebraicDegree u :=
    hdeg ▸ finrank_adjoin_ofPowerSeries_le_natDegree hP hPu
  let v : Fin (algebraicDegree u + 1) → F := fun j => ⟨_, hw j⟩
  have hint := isIntegral_ofPowerSeries_of_aeval_eq_zero hP hPu
  have : FiniteDimensional (RatFunc K) F := IntermediateField.adjoin.finiteDimensional hint
  have hnli : ¬ LinearIndependent (RatFunc K) v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hnli
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors K[X])
    (Finset.univ : Finset (Fin (algebraicDegree u + 1))) g
  choose p hp using fun j => hb j (Finset.mem_univ j)
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective _ _
  refine ⟨p, ?_, ?_⟩
  · intro hp0
    have h1 := hp j₀
    rw [hp0, Pi.zero_apply, map_zero, Algebra.smul_def] at h1
    rcases mul_eq_zero.mp h1.symm with h2 | h2
    · exact nonZeroDivisors.coe_ne_zero b (hinj (h2.trans (map_zero _).symm))
    · exact hj₀ h2
  · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [map_zero, map_sum]
    have hsum : ∑ j, algebraMap K[X] (RatFunc K) (p j) • v j = 0 := by
      simp_rw [hp, smul_assoc, ← Finset.smul_sum, hg, smul_zero]
    have := congrArg (fun x : F => (x : LaurentSeries K)) hsum
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul,
      IntermediateField.coe_zero, v] at this
    simp only [Algebra.smul_def, algebraMap_ratFunc_algebraMap_polynomial] at this
    simpa only [map_mul] using this

/-- A relation `∑_{i ≤ n} pᵢ u⁽ⁱ⁾ = q` with polynomial coefficients, not all `pᵢ = 0`, can be
raised to one of exact order `n`: differentiating `k` times gives
`∑_{i ≤ n} sᵢ u⁽ⁱ⁾ = q⁽ᵏ⁾` with `s_n ≠ 0` (the exact orders in Theorem 6.4.6). -/
@[enumerative_combinatorics "lem_6_4_p190_exists_relation_exact_order"]
theorem exists_sum_iterate_derivative_eq_order {u : K⟦X⟧} (n : ℕ) (p : Fin (n + 1) → K[X])
    (hp : p ≠ 0) (q : K[X]) (h : ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u = q) :
    ∃ k ≤ n, ∃ s : Fin (n + 1) → K[X], s (Fin.last n) ≠ 0 ∧
      ∑ i, (s i : K⟦X⟧) * (d⁄dX K)^[i] u = ((derivative^[k] q : K[X]) : K⟦X⟧) := by
  obtain ⟨m, hmn, c, hc0, hcm, hsum⟩ := exists_sum_range_of_sum_fin u n p hp _ h
  obtain ⟨c', -, hc'top, hc'sum⟩ :=
    exists_sum_range_iterate_derivative_eq_iterate u c m hc0 _ hsum (n - m)
  rw [iterate_derivative_coe_polynomial] at hc'sum
  rw [Nat.add_sub_cancel' hmn] at hc'top hc'sum
  exact ⟨n - m, Nat.sub_le n m,
    exists_sum_fin_of_sum_range u n c' (hc'top ▸ hcm) _ hc'sum⟩

/-- In characteristic `p`, the `n`-th derivative of every power series vanishes for `n ≥ p`. -/
theorem iterate_derivative_charP_eq_zero_of_le (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ}
    (hn : p ≤ n) (u : K⟦X⟧) : (d⁄dX K)^[n] u = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Function.iterate_add_apply, iterate_derivative_charP_eq_zero p]

/-- The relation `u⁽ⁿ⁾ = 0`, written as `∑_{i ≤ n} pᵢ u⁽ⁱ⁾ = 0` with `p_n = 1` and the other
`pᵢ = 0`. -/
theorem sum_ite_last_mul_iterate_derivative (n : ℕ) (u : K⟦X⟧) :
    ∑ i : Fin (n + 1), ((if i = Fin.last n then 1 else 0 : K[X]) : K⟦X⟧) * (d⁄dX K)^[i] u =
      (d⁄dX K)^[n] u := by
  rw [Finset.sum_eq_single (Fin.last n) (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- In characteristic `p`, a power series whose `p`-th power is a polynomial is a
polynomial. -/
@[enumerative_combinatorics "lem_6_4_p190_exists_polynomial_of_pow_charP"]
theorem exists_polynomial_of_pow_charP (p : ℕ) [Fact p.Prime] [CharP K p] {w : K⟦X⟧}
    {A : K[X]} (h : w ^ p = (A : K⟦X⟧)) : ∃ B : K[X], w = (B : K⟦X⟧) := by
  classical
  have : CharP K⟦X⟧ p := charP_of_injective_algebraMap (algebraMap K K⟦X⟧).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨trunc (A.natDegree + 1) w, ?_⟩
  by_contra hne
  have hdvd : PowerSeries.X ^ (A.natDegree + 1) ∣
      w - (trunc (A.natDegree + 1) w : K⟦X⟧) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hm, sub_self]
  obtain ⟨v, hv⟩ := hdvd
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [mul_zero, sub_eq_zero] at hv
    exact hne hv
  have key : PowerSeries.X ^ ((A.natDegree + 1) * p) * v ^ p =
      ((A - trunc (A.natDegree + 1) w ^ p : K[X]) : K⟦X⟧) := by
    rw [pow_mul, ← mul_pow, ← hv, sub_pow_char, h, Polynomial.coe_sub, Polynomial.coe_pow]
  obtain ⟨j, hj⟩ := exists_coeff_ne_zero_iff_ne_zero.2 (pow_ne_zero p hv0)
  have hcoeff := congrArg (PowerSeries.coeff ((A.natDegree + 1) * p + j)) key
  rw [PowerSeries.coeff_X_pow_mul', if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    Polynomial.coeff_coe] at hcoeff
  apply hj
  rw [hcoeff]
  apply coeff_eq_zero_of_natDegree_lt
  have hB := natDegree_trunc_lt w A.natDegree
  have h1 : (trunc (A.natDegree + 1) w ^ p).natDegree < (A.natDegree + 1) * p :=
    (natDegree_pow_le).trans_lt (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right hB hp)
  have h2 : A.natDegree < (A.natDegree + 1) * p :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ hp)
  exact (natDegree_sub_le _ _).trans_lt (max_lt h2 h1) |>.trans_le (Nat.le_add_right _ _)

/-- In characteristic `p`, if `u` is algebraic of degree `d ≤ p`, then `u' ∈ K(x, u)`. -/
@[enumerative_combinatorics "lem_6_4_p190_derivative_mem_adjoin_of_charP"]
theorem IsAlgebraicSeries.derivative_mem_adjoin_of_charP (p : ℕ) [Fact p.Prime] [CharP K p]
    {u : K⟦X⟧} (hu : IsAlgebraicSeries u) (hd : algebraicDegree u ≤ p) :
    (HahnSeries.ofPowerSeries ℤ K (d⁄dX K u) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} := by
  obtain ⟨P, hP0, hPd, hPu⟩ := hu.exists_natDegree_eq_algebraicDegree
  have hm : P.natDegree ≤ p := hPd.trans_le hd
  by_cases hP' : aeval u (derivative P) = 0
  swap
  · exact derivative_mem_adjoin_of_aeval_derivative_ne_zero hPu hP'
  have hder := derivative_eq_zero_of_aeval_derivative_eq_zero hP0 hPd hPu hP'
  have hcoeff : ∀ n, 0 < n → n < p → P.coeff n = 0 := by
    intro n hn hnp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
    have := congrArg (fun Q => Polynomial.coeff Q k) hder
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at this
    have hk : ((k + 1 : ℕ) : K[X]) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K[X] p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega)
    push_cast at hk
    exact (mul_eq_zero.1 this).resolve_right hk
  have hPeq : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff p) * Polynomial.X ^ p := by
    ext n : 1
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rcases Nat.lt_trichotomy n p with hn | rfl | hn
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [(Fact.out : p.Prime).ne_zero.symm]
      · rw [hcoeff n hn0 hn, if_neg hn0.ne', if_neg hn.ne, mul_zero, add_zero]
    · rw [if_neg (Fact.out : n.Prime).ne_zero, if_pos rfl, mul_one, zero_add]
    · rw [coeff_eq_zero_of_natDegree_lt (hm.trans_lt hn), if_neg (by omega), if_neg hn.ne',
        mul_zero, add_zero]
  set a := P.coeff 0
  set b := P.coeff p
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, map_zero, zero_mul, add_zero] at hPeq
    rw [hPeq, aeval_C_eq_coe, Polynomial.coe_eq_zero_iff] at hPu
    exact hP0 (by rw [hPeq, hPu, map_zero])
  have hrel : (a : K⟦X⟧) + (b : K⟦X⟧) * u ^ p = 0 := by
    rwa [hPeq, map_add, map_mul, aeval_C_eq_coe, aeval_C_eq_coe, map_pow, aeval_X] at hPu
  have hpow : ((b : K⟦X⟧) * u) ^ p = ((-(b ^ (p - 1) * a) : K[X]) : K⟦X⟧) := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero (Fact.out : p.Prime).ne_zero
    rw [Polynomial.coe_neg, Polynomial.coe_mul, Polynomial.coe_pow, hq, Nat.add_sub_cancel,
      eq_neg_iff_add_eq_zero, mul_pow, pow_succ, mul_assoc, ← mul_add, ← hq, add_comm, hrel,
      mul_zero]
  obtain ⟨B, hB⟩ := exists_polynomial_of_pow_charP p hpow
  have hd' : (b : K⟦X⟧) * d⁄dX K u + u * (derivative b : K⟦X⟧) = (derivative B : K⟦X⟧) := by
    rw [← derivative_coe, ← derivative_coe, ← hB, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hbne : HahnSeries.ofPowerSeries ℤ K (b : K⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2
      (by rwa [Ne, Polynomial.coe_eq_zero_iff])
  have key : HahnSeries.ofPowerSeries ℤ K (d⁄dX K u) =
      (HahnSeries.ofPowerSeries ℤ K (derivative B : K⟦X⟧) -
        HahnSeries.ofPowerSeries ℤ K u * HahnSeries.ofPowerSeries ℤ K (derivative b : K⟦X⟧)) /
        HahnSeries.ofPowerSeries ℤ K (b : K⟦X⟧) := by
    rw [eq_div_iff hbne, ← hd', map_add, map_mul, map_mul]
    ring
  rw [key]
  exact div_mem (sub_mem (ofPowerSeries_coe_mem_adjoin u _)
    (mul_mem (IntermediateField.mem_adjoin_simple_self _ _) (ofPowerSeries_coe_mem_adjoin u _)))
    (ofPowerSeries_coe_mem_adjoin u _)

/-- In characteristic `p`, every derivative of an algebraic series `u` of degree at most `p`
lies in `K(x, u)`. -/
theorem IsAlgebraicSeries.iterate_derivative_mem_adjoin_of_charP_le (p : ℕ) [Fact p.Prime]
    [CharP K p] {u : K⟦X⟧} (hu : IsAlgebraicSeries u) (hd : algebraicDegree u ≤ p) (k : ℕ) :
    (HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[k] u) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)} :=
  iterate_derivative_mem_adjoin_of_derivative_mem (hu.derivative_mem_adjoin_of_charP p hd) k

/-- `exists_polynomial_relation` with the degree given as a separate natural number `n`. -/
theorem IsAlgebraicSeries.exists_polynomial_relation_of_eq {u : K⟦X⟧} (hu : IsAlgebraicSeries u)
    {n : ℕ} (hn : algebraicDegree u = n) (w : Fin (n + 1) → K⟦X⟧)
    (hw : ∀ j, (HahnSeries.ofPowerSeries ℤ K (w j) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) :
    ∃ p : Fin (n + 1) → K[X], p ≠ 0 ∧ ∑ j, (p j : K⟦X⟧) * w j = 0 := by
  subst hn
  exact hu.exists_polynomial_relation w hw

/-- If all derivatives of an algebraic series `u` of degree `d` lie in `K(x, u)`, then `u`
satisfies a linear differential equation of exact order `d` with zero right side. -/
theorem IsAlgebraicSeries.exists_eq_zero_order_algebraicDegree_of_forall_mem {u : K⟦X⟧}
    (hu : IsAlgebraicSeries u)
    (hmem : ∀ k : ℕ, (HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[k] u) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) :
    ∃ p : Fin (algebraicDegree u + 1) → K[X], p (Fin.last _) ≠ 0 ∧
      ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u = 0 := by
  obtain ⟨c, hc0, hc⟩ :=
    hu.exists_polynomial_relation (fun j => (d⁄dX K)^[j] u) fun j => hmem j
  obtain ⟨k, -, s, hs, hsum⟩ := exists_sum_iterate_derivative_eq_order (u := u) _ c hc0 0
    (by simpa using hc)
  exact ⟨s, hs, by simpa using hsum⟩

/-- If all derivatives of an algebraic series `u` of degree `m + 1` lie in `K(x, u)`, then `u`
satisfies a linear differential equation of exact order `m` with polynomial right side. -/
theorem IsAlgebraicSeries.exists_eq_polynomial_order_of_forall_mem {u : K⟦X⟧}
    (hu : IsAlgebraicSeries u) {m : ℕ} (hm : algebraicDegree u = m + 1)
    (hmem : ∀ k : ℕ, (HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[k] u) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K u : LaurentSeries K)}) :
    ∃ (q : Fin (m + 1) → K[X]) (r : K[X]), q (Fin.last m) ≠ 0 ∧
      ∑ i, (q i : K⟦X⟧) * (d⁄dX K)^[i] u = (r : K⟦X⟧) := by
  obtain ⟨c, hc0, hc⟩ := hu.exists_polynomial_relation_of_eq hm
    (Fin.cons 1 fun j : Fin (m + 1) => (d⁄dX K)^[j] u) fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simpa using hmem i
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, mul_one, Fin.cons_succ] at hc
  have hp : (fun i : Fin (m + 1) => c i.succ) ≠ 0 := by
    intro h0
    have hsucc : ∀ i : Fin (m + 1), c i.succ = 0 := congrFun h0
    simp only [hsucc, Polynomial.coe_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Polynomial.coe_eq_zero_iff] at hc
    exact hc0 (funext fun j => Fin.cases hc hsucc j)
  obtain ⟨k, -, s, hs, hsum⟩ := exists_sum_iterate_derivative_eq_order (u := u) m _ hp (-c 0)
    (by rwa [Polynomial.coe_neg, eq_neg_iff_add_eq_zero, add_comm])
  exact ⟨s, _, hs, hsum⟩

/-- **Theorem 6.4.6** (order `d`). If `u ∈ K[[x]]` is algebraic of degree `d`, then `u`
satisfies an equation `p_d u⁽ᵈ⁾ + ⋯ + p₁u' + p₀u = 0` (6.31) with `pᵢ ∈ K[x]` and `p_d ≠ 0`. -/
@[enumerative_combinatorics "thm_6_4_6b"]
theorem IsAlgebraicSeries.exists_eq_zero_order_algebraicDegree {u : K⟦X⟧}
    (hu : IsAlgebraicSeries u) :
    ∃ p : Fin (algebraicDegree u + 1) → K[X], p (Fin.last _) ≠ 0 ∧
      ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u = 0 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    rcases le_or_gt p (algebraicDegree u) with hd | hd
    · refine ⟨fun i => if i = Fin.last _ then 1 else 0, by simp, ?_⟩
      rw [sum_ite_last_mul_iterate_derivative]
      exact iterate_derivative_charP_eq_zero_of_le p hd u
    · exact hu.exists_eq_zero_order_algebraicDegree_of_forall_mem
        (hu.iterate_derivative_mem_adjoin_of_charP_le p hd.le)
  · have : CharZero K := CharP.charP_to_charZero K
    exact hu.exists_eq_zero_order_algebraicDegree_of_forall_mem
      (iterate_derivative_mem_adjoin hu)

/-- **Theorem 6.4.6.** An algebraic series `u ∈ K[[x]]` is D-finite. -/
@[enumerative_combinatorics "thm_6_4_6a"]
theorem IsAlgebraicSeries.isDFinite {u : K⟦X⟧} (hu : IsAlgebraicSeries u) : IsDFinite u :=
  ⟨_, hu.exists_eq_zero_order_algebraicDegree⟩

/-- **Theorem 6.4.6** (order `d - 1`). If `u ∈ K[[x]]` is algebraic of degree `d = m + 1`, then
`u` satisfies an equation `q_m u⁽ᵐ⁾ + ⋯ + q₁u' + q₀u = q` (6.32) with `qᵢ, q ∈ K[x]` and
`q_m ≠ 0`. -/
@[enumerative_combinatorics "thm_6_4_6c"]
theorem IsAlgebraicSeries.exists_eq_polynomial_order_algebraicDegree_sub_one {u : K⟦X⟧}
    (hu : IsAlgebraicSeries u) {m : ℕ} (hm : algebraicDegree u = m + 1) :
    ∃ (q : Fin (m + 1) → K[X]) (r : K[X]), q (Fin.last m) ≠ 0 ∧
      ∑ i, (q i : K⟦X⟧) * (d⁄dX K)^[i] u = (r : K⟦X⟧) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    rcases le_or_gt p m with hd | hd
    · refine ⟨fun i => if i = Fin.last _ then 1 else 0, 0, by simp, ?_⟩
      rw [sum_ite_last_mul_iterate_derivative, Polynomial.coe_zero]
      exact iterate_derivative_charP_eq_zero_of_le p hd u
    · exact hu.exists_eq_polynomial_order_of_forall_mem hm
        (hu.iterate_derivative_mem_adjoin_of_charP_le p (by omega))
  · have : CharZero K := CharP.charP_to_charZero K
    exact hu.exists_eq_polynomial_order_of_forall_mem hm (iterate_derivative_mem_adjoin hu)

/-- The derivative of `K[[x]]` maps the subalgebra `K[v', v'', …]` into itself. -/
theorem derivative_mem_adjoin_range_iterate_derivative {v w : K⟦X⟧}
    (hw : w ∈ Algebra.adjoin K (Set.range fun k : ℕ => (d⁄dX K)^[k + 1] v)) :
    d⁄dX K w ∈ Algebra.adjoin K (Set.range fun k : ℕ => (d⁄dX K)^[k + 1] v) := by
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Algebra.subset_adjoin ⟨k + 1, ?_⟩
    exact Function.iterate_succ_apply' (d⁄dX K) (k + 1) v
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

/-- Re-indexing a sum `∑_{j ≤ n} (f_j w_j + g_j w_{j+1})` as a single sum `∑_{j ≤ n+1} e_j w_j`. -/
theorem sum_range_mul_add_mul_succ {R : Type*} [CommSemiring R] (f g w : ℕ → R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (f j * w j + g j * w (j + 1)) =
      ∑ j ∈ Finset.range (n + 2),
        ((if j < n + 1 then f j else 0) + (if j = 0 then 0 else g (j - 1))) * w j := by
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ _ (n + 1)]
    simp only [lt_irrefl, if_false, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (Finset.mem_range.mp hj)]
  · rw [Finset.sum_range_succ' _ (n + 1)]
    simp

/-- Iterating the chain rule and Leibniz's rule (the proof of Theorem 6.4.10, p. 192): for
`v ∈ K[[x]]` with `v(0) = 0`, the `i`-th derivative of `u(v(x))` is a combination
`∑_{j ≤ i} c_j u⁽ʲ⁾(v(x))` with coefficients `c_j ∈ K[v', v'', …]`. -/
@[enumerative_combinatorics "lem_6_4_p192_iterate_derivative_subst"]
theorem iterate_derivative_subst_mem_span (u v : K⟦X⟧) (hv : constantCoeff v = 0) (i : ℕ) :
    ∃ c : ℕ → K⟦X⟧, (∀ j, c j ∈ Algebra.adjoin K (Set.range fun k : ℕ => (d⁄dX K)^[k + 1] v)) ∧
      (d⁄dX K)^[i] (PowerSeries.subst v u) =
        ∑ j ∈ Finset.range (i + 1), c j * PowerSeries.subst v ((d⁄dX K)^[j] u) := by
  have hs : HasSubst v := HasSubst.of_constantCoeff_zero' hv
  have hv' : d⁄dX K v ∈ Algebra.adjoin K (Set.range fun k : ℕ => (d⁄dX K)^[k + 1] v) :=
    Algebra.subset_adjoin ⟨0, rfl⟩
  induction i with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0, fun j => ?_, by simp⟩
    dsimp only
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | succ i ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨fun j => (if j < i + 1 then d⁄dX K (c j) else 0) +
      (if j = 0 then 0 else c (j - 1) * d⁄dX K v), fun j => add_mem ?_ ?_, ?_⟩
    · split_ifs
      · exact derivative_mem_adjoin_range_iterate_derivative (hc j)
      · exact zero_mem _
    · split_ifs
      · exact zero_mem _
      · exact mul_mem (hc _) hv'
    · rw [Function.iterate_succ_apply', h, map_sum,
        ← sum_range_mul_add_mul_succ (fun j => d⁄dX K (c j)) (fun j => c j * d⁄dX K v)
          (fun j => PowerSeries.subst v ((d⁄dX K)^[j] u))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, derivative_subst hs, ← Function.iterate_succ_apply' (d⁄dX K),
        smul_eq_mul, smul_eq_mul]
      ring

/-- A nonzero polynomial evaluated at a nonzero power series with zero constant term is
nonzero. -/
theorem aeval_ne_zero_of_constantCoeff_eq_zero {v : K⟦X⟧} (hv : constantCoeff v = 0)
    (hv0 : v ≠ 0) {q : K[X]} (hq : q ≠ 0) : aeval v q ≠ 0 := by
  obtain ⟨r, hr, hdvd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  rw [map_zero, sub_zero] at hr hdvd
  rw [hr, map_mul, map_pow, aeval_X]
  refine mul_ne_zero (pow_ne_zero _ hv0) fun h => hdvd ?_
  rw [Polynomial.X_dvd_iff]
  have h1 := congrArg PowerSeries.constantCoeff h
  have hid : (PowerSeries.constantCoeff (R := K)).comp (algebraMap K K⟦X⟧) = RingHom.id K := by
    ext; simp
  rw [map_zero, aeval_def, hom_eval₂, hv, hid] at h1
  simpa [coeff_zero_eq_eval_zero] using h1

/-- Polynomials in `v` lie in `K(x, v)`: `ι(q(v)) ∈ K(x, v)` for `q ∈ K[x]`. -/
theorem ofPowerSeries_aeval_polynomial_mem_adjoin (v : K⟦X⟧) (q : K[X]) :
    (HahnSeries.ofPowerSeries ℤ K (aeval v q) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K v : LaurentSeries K)} := by
  rw [← Polynomial.aeval_map_algebraMap K[X]]
  exact ofPowerSeries_aeval_mem (IntermediateField.mem_adjoin_simple_self _ _) _

/-- Differentiating a linear differential equation `∑_{i ≤ d} pᵢ u⁽ⁱ⁾ = 0` with polynomial
coefficients `n - d` times gives one of order `n` with the same top coefficient `p_d`. -/
theorem exists_sum_range_iterate_derivative_eq_zero {u : K⟦X⟧} {d : ℕ} {p : Fin (d + 1) → K[X]}
    (hp : ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u = 0) {n : ℕ} (hn : d ≤ n) :
    ∃ c : ℕ → K[X], c n = p (Fin.last d) ∧
      ∑ i ∈ Finset.range (n + 1), (c i : K⟦X⟧) * (d⁄dX K)^[i] u = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun i => if h : i < d + 1 then p ⟨i, h⟩ else 0, by simp [Fin.last], ?_⟩
    rw [← hp, ← Fin.sum_univ_eq_sum_range (fun i => ((if h : i < d + 1 then p ⟨i, h⟩ else 0 :
      K[X]) : K⟦X⟧) * (d⁄dX K)^[i] u)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Fin.is_le x]
  | succ n hn ih =>
    obtain ⟨c, hcn, hc⟩ := ih
    refine ⟨fun j => (if j < n + 1 then derivative (c j) else 0) + (if j = 0 then 0 else c (j - 1)),
      by simp [hcn], ?_⟩
    have h1 := congrArg (d⁄dX K) hc
    rw [map_sum, map_zero] at h1
    rw [← h1]
    have h2 : ∀ j, d⁄dX K ((c j : K⟦X⟧) * (d⁄dX K)^[j] u) =
        ((derivative (c j) : K[X]) : K⟦X⟧) * (d⁄dX K)^[j] u +
          (c j : K⟦X⟧) * (d⁄dX K)^[j + 1] u := by
      intro j
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Function.iterate_succ_apply',
        PowerSeries.derivative_coe]
      ring
    simp only [h2]
    rw [sum_range_mul_add_mul_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    split_ifs <;> simp

/-- The transport along `x ↦ v` in the proof of Theorem 6.4.10 (p. 193): if `v(0) = 0`,
`v ≠ 0`, and the derivatives of `u` span a finite-dimensional `K(x)`-subspace of `K((x))`, then
the `u⁽ʲ⁾(v(x))` span a finite-dimensional (finitely generated) `K(x, v)`-subspace of
`K((x))`. -/
@[enumerative_combinatorics "lem_6_4_p193_finiteDimensional_span_subst"]
theorem finiteDimensional_span_subst {u v : K⟦X⟧} (hv : constantCoeff v = 0) (hv0 : v ≠ 0)
    (hu : FiniteDimensional (RatFunc K) (derivSpan u)) :
    (Submodule.span
      (IntermediateField.adjoin (RatFunc K) {(HahnSeries.ofPowerSeries ℤ K v : LaurentSeries K)})
      (Set.range fun j : ℕ =>
        (HahnSeries.ofPowerSeries ℤ K (PowerSeries.subst v ((d⁄dX K)^[j] u)) :
          LaurentSeries K))).FG := by
  obtain ⟨d, p, hpd, hp⟩ := ((tfae_isDFinite u).out 0 1).mp hu
  have hs : HasSubst v := HasSubst.of_constantCoeff_zero' hv
  set F := IntermediateField.adjoin (RatFunc K)
    {(HahnSeries.ofPowerSeries ℤ K v : LaurentSeries K)}
  set f : ℕ → LaurentSeries K := fun j =>
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.subst v ((d⁄dX K)^[j] u)) with hf
  let φ : K⟦X⟧ →+* LaurentSeries K :=
    (HahnSeries.ofPowerSeries ℤ K).comp (substAlgHom (R := K) hs).toRingHom
  have hφ : ∀ w, φ w = HahnSeries.ofPowerSeries ℤ K (PowerSeries.subst v w) := fun w => by
    simp [φ, coe_substAlgHom]
  have hφq : ∀ q : K[X], φ q ∈ F := fun q => by
    rw [hφ, subst_coe hs]
    exact ofPowerSeries_aeval_polynomial_mem_adjoin v q
  have hPne : φ (p (Fin.last d)) ≠ 0 := by
    rw [hφ, subst_coe hs]
    intro h
    exact aeval_ne_zero_of_constantCoeff_eq_zero hv hv0 hpd
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h.trans (map_zero _).symm))
  have hall : ∀ n, f n ∈ Submodule.span F (f '' Set.Iio d) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    by_cases hn : n < d
    · exact Submodule.subset_span ⟨n, hn, rfl⟩
    · obtain ⟨c, hcn, hc⟩ := exists_sum_range_iterate_derivative_eq_zero hp (not_lt.mp hn)
      rw [Finset.sum_range_succ, hcn] at hc
      have h2 := congrArg φ hc
      simp only [map_add, map_sum, map_mul, map_zero] at h2
      have hfn : f n = (φ (p (Fin.last d)))⁻¹ * -∑ i ∈ Finset.range n, φ (c i) * f i := by
        rw [eq_inv_mul_iff_mul_eq₀ hPne]
        simp only [hf, ← hφ]
        linear_combination h2
      rw [hfn]
      have hsum : -∑ i ∈ Finset.range n, φ (c i) * f i ∈ Submodule.span F (f '' Set.Iio d) :=
        neg_mem (Submodule.sum_mem _ fun i hi =>
          Submodule.smul_mem _ (⟨φ (c i), hφq _⟩ : F) (ih i (Finset.mem_range.mp hi)))
      exact Submodule.smul_mem _ (⟨(φ (p (Fin.last d)))⁻¹, inv_mem (hφq _)⟩ : F) hsum
  exact Submodule.fg_def.mpr ⟨f '' Set.Iio d, (Set.finite_Iio d).image f,
    le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hall))⟩

/-- Substituting `0` into a power series gives its constant coefficient. -/
theorem subst_zero_eq_C_constantCoeff (u : K⟦X⟧) :
    PowerSeries.subst (0 : K⟦X⟧) u = PowerSeries.C (constantCoeff u) := by
  ext n
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)),
    finsum_eq_single _ 0 (fun d hd => by simp [zero_pow hd])]
  simp [PowerSeries.coeff_C]

/-- A power series with vanishing derivative is D-finite (`p₀ = 0`, `p₁ = 1`). -/
theorem isDFinite_of_derivative_eq_zero {y : K⟦X⟧} (h : d⁄dX K y = 0) : IsDFinite y := by
  refine ⟨1, fun i => if i = Fin.last 1 then 1 else 0, by simp, ?_⟩
  simp [Fin.sum_univ_two, h]

/-- In characteristic `p`, every power series is D-finite (`p_p = 1`, since `y⁽ᵖ⁾ = 0`). -/
theorem isDFinite_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] (y : K⟦X⟧) : IsDFinite y := by
  refine ⟨p, fun i => if i = Fin.last p then 1 else 0, by simp, ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp [Fin.castSucc_ne_last, iterate_derivative_charP_eq_zero]

/-- If `K` has characteristic `0` and `v` is algebraic, then every element `c` of the
`K`-subalgebra generated by the derivatives `v⁽ᵏ⁺¹⁾` lies in `K(x, v)` inside `K((x))`. -/
theorem ofPowerSeries_mem_adjoin_of_mem_adjoin_derivatives [CharZero K] {v : K⟦X⟧}
    (hv : IsAlgebraicSeries v) {c : K⟦X⟧}
    (hc : c ∈ Algebra.adjoin K (Set.range fun k : ℕ => (d⁄dX K)^[k + 1] v)) :
    (HahnSeries.ofPowerSeries ℤ K c : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K)
        {(HahnSeries.ofPowerSeries ℤ K v : LaurentSeries K)} := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact iterate_derivative_mem_adjoin hv (k + 1)
  | algebraMap r =>
    have hr : algebraMap K K⟦X⟧ r = ((Polynomial.C r : K[X]) : K⟦X⟧) := by
      rw [Polynomial.coe_C]; rfl
    rw [hr, RatFunc.coe_coe]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- **Theorem 6.4.10.** If `u ∈ K[[x]]` is D-finite and `v ∈ K[[x]]` is algebraic with
`v(0) = 0`, then `u(v(x))` is D-finite. -/
@[enumerative_combinatorics "thm_6_4_10"]
theorem IsDFinite.subst {u v : K⟦X⟧} (hu : IsDFinite u) (hv : IsAlgebraicSeries v)
    (hv0 : constantCoeff v = 0) : IsDFinite (PowerSeries.subst v u) := by
  by_cases hvz : v = 0
  · subst hvz
    apply isDFinite_of_derivative_eq_zero
    rw [subst_zero_eq_C_constantCoeff, PowerSeries.derivative_C]
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hpp | rfl
  · have := Fact.mk hpp
    exact isDFinite_of_charP p _
  have := CharP.charP_to_charZero K
  set E := IntermediateField.adjoin (RatFunc K)
    {(HahnSeries.ofPowerSeries ℤ K v : LaurentSeries K)}
  have : FiniteDimensional (RatFunc K) E := by
    obtain ⟨P, hP0, hP⟩ := hv
    exact IntermediateField.adjoin.finiteDimensional
      (isIntegral_ofPowerSeries_of_aeval_eq_zero hP0 hP)
  have hdu : FiniteDimensional (RatFunc K) (derivSpan u) := (tfae_isDFinite u).out 1 0 |>.mp hu
  set M := Submodule.span E (Set.range fun j : ℕ =>
    (HahnSeries.ofPowerSeries ℤ K (PowerSeries.subst v ((d⁄dX K)^[j] u)) : LaurentSeries K))
  have hMfg : M.FG := finiteDimensional_span_subst hv0 hvz hdu
  have hMfg' : (M.restrictScalars (RatFunc K)).FG := hMfg.restrictScalars
  have hle : derivSpan (PowerSeries.subst v u) ≤ M.restrictScalars (RatFunc K) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc, heq⟩ := iterate_derivative_subst_mem_span u v hv0 i
    change HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[i] (PowerSeries.subst v u)) ∈ M
    rw [heq, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_mul]
    have hcj := ofPowerSeries_mem_adjoin_of_mem_adjoin_derivatives hv (hc j)
    have : (HahnSeries.ofPowerSeries ℤ K (c j) : LaurentSeries K) *
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.subst v ((d⁄dX K)^[j] u)) =
        (⟨_, hcj⟩ : E) • HahnSeries.ofPowerSeries ℤ K (PowerSeries.subst v ((d⁄dX K)^[j] u)) :=
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : FiniteDimensional (RatFunc K) (M.restrictScalars (RatFunc K)) :=
    (Submodule.fg_iff_finiteDimensional _).mp hMfg'
  have hfd : FiniteDimensional (RatFunc K) (derivSpan (PowerSeries.subst v u)) :=
    Submodule.finiteDimensional_of_le hle
  exact (tfae_isDFinite _).out 0 1 |>.mp hfd

/-! ### Witnesses: the hypotheses of these results can hold -/

/-- `v = x` is algebraic (`P = y - x`) with `v(0) = 0`: the hypotheses on `v` in
Theorem 6.4.10, and the hypothesis of Theorem 6.4.6, can hold. -/
@[enumerative_combinatorics "lem_6_4_p190_algebraic_witness"]
theorem isAlgebraicSeries_X_and_constantCoeff_X :
    IsAlgebraicSeries (X : K⟦X⟧) ∧ constantCoeff (X : K⟦X⟧) = 0 := by
  refine ⟨⟨Polynomial.X - Polynomial.C Polynomial.X, X_sub_C_ne_zero _, ?_⟩, by simp⟩
  simp only [map_sub, aeval_X, aeval_C, sub_eq_zero]
  exact Polynomial.coe_X.symm

end EnumerativeCombinatorics
