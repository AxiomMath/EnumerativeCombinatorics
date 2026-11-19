/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Inverse

/-!
# Proper algebraic systems and algebraic series

Section 6.6 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 202-204:
every proper algebraic system `zᵢ = pᵢ(X, Z)` has a unique solution in `K⟨⟨X⟩⟩` (Proposition
6.6.3), and the constant series are algebraic (Definition 6.6.4(a)).

The objects of Sections 6.6 and 6.7 — proper algebraic systems and their solutions (Definition
6.6.1), algebraic series, supports and rational and algebraic languages (Definition 6.6.4), the
language `Δ` of Example 6.6.8, the Hadamard product, and the specialization `S(X, X⁻¹)` of
Section 6.7 — are in `EnumerativeCombinatorics.Definitions`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open NCPowerSeries

variable {X K ι : Type*} [CommRing K]

namespace NCPowerSeries

/-- The series of a single letter `x` has zero constant term. -/
theorem constantCoeff_ofLetter (x : X) : constantCoeff (ofLetter x : NCPowerSeries X K) = 0 := by
  classical
  change (if (1 : FreeMonoid X) = FreeMonoid.of x then (1 : K) else 0) = 0
  rw [if_neg (FreeMonoid.of_ne_one x).symm]

/-- If two pairs of series agree on all words of length `< n`, so do their products. -/
theorem coeff_mul_eq_of_forall_length_lt {S S' T T' : NCPowerSeries X K} {n : ℕ}
    (hS : ∀ v : FreeMonoid X, v.length < n → coeff v S = coeff v S')
    (hT : ∀ v : FreeMonoid X, v.length < n → coeff v T = coeff v T')
    {w : FreeMonoid X} (hw : w.length < n) : coeff w (S * T) = coeff w (S' * T') := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have h := congrArg FreeMonoid.length (mem_splits.mp hq)
  rw [FreeMonoid.length_mul] at h
  rw [hS _ (by omega), hT _ (by omega)]

/-- If two pairs of series without constant term agree on all words of length `< n`, their
products agree on all words of length `≤ n`. -/
theorem coeff_mul_eq_of_forall_length_lt_of_constantCoeff {S S' T T' : NCPowerSeries X K}
    {n : ℕ} (hS : ∀ v : FreeMonoid X, v.length < n → coeff v S = coeff v S')
    (hT : ∀ v : FreeMonoid X, v.length < n → coeff v T = coeff v T')
    (hS0 : constantCoeff S = 0) (hS0' : constantCoeff S' = 0)
    (hT0 : constantCoeff T = 0) (hT0' : constantCoeff T' = 0)
    {w : FreeMonoid X} (hw : w.length ≤ n) : coeff w (S * T) = coeff w (S' * T') := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have h := congrArg FreeMonoid.length (mem_splits.mp hq)
  rw [FreeMonoid.length_mul] at h
  by_cases ha : q.1 = 1
  · rw [ha]
    change constantCoeff S * _ = constantCoeff S' * _
    rw [hS0, hS0', zero_mul, zero_mul]
  by_cases hb : q.2 = 1
  · rw [hb]
    change _ * constantCoeff T = _ * constantCoeff T'
    rw [hT0, hT0', mul_zero, mul_zero]
  have ha' : q.1.length ≠ 0 := fun h => ha (FreeMonoid.length_eq_zero.mp h)
  have hb' : q.2.length ≠ 0 := fun h => hb (FreeMonoid.length_eq_zero.mp h)
  rw [hS _ (by omega), hT _ (by omega)]

end NCPowerSeries

/-- The images of a word `u` under the letter substitutions `zⱼ ↦ Rⱼ` and `zⱼ ↦ R'ⱼ` agree on
words of length `< m` when the `Rⱼ` and `R'ⱼ` do, and have no constant term when `u ≠ 1`. -/
theorem coeff_lift_eq_of_forall_length_lt {R R' : ι → NCPowerSeries X K}
    (hR : ∀ j, constantCoeff (R j) = 0) (hR' : ∀ j, constantCoeff (R' j) = 0) {m : ℕ}
    (h : ∀ j (v : FreeMonoid X), v.length < m → coeff v (R j) = coeff v (R' j))
    (u : FreeMonoid (X ⊕ ι)) :
    (∀ v : FreeMonoid X, v.length < m → coeff v (FreeMonoid.lift (Sum.elim ofLetter R) u) =
      coeff v (FreeMonoid.lift (Sum.elim ofLetter R') u)) ∧
    (u ≠ 1 → constantCoeff (FreeMonoid.lift (Sum.elim ofLetter R) u) = 0 ∧
      constantCoeff (FreeMonoid.lift (Sum.elim ofLetter R') u) = 0) := by
  have hletter : ∀ a : X ⊕ ι,
      (∀ v : FreeMonoid X, v.length < m → coeff v (Sum.elim ofLetter R a) =
        coeff v (Sum.elim ofLetter R' a)) ∧
      constantCoeff (Sum.elim ofLetter R a) = 0 ∧ constantCoeff (Sum.elim ofLetter R' a) = 0 := by
    rintro (x | j)
    · exact ⟨fun _ _ => rfl, constantCoeff_ofLetter x, constantCoeff_ofLetter x⟩
    · exact ⟨h j, hR j, hR' j⟩
  induction u using FreeMonoid.inductionOn' with
  | one => exact ⟨fun _ _ => by simp, fun h1 => absurd rfl h1⟩
  | of_mul a u ih =>
    simp only [map_mul, FreeMonoid.lift_eval_of]
    obtain ⟨ha, ha0, ha0'⟩ := hletter a
    exact ⟨fun v hv => coeff_mul_eq_of_forall_length_lt ha ih.1 hv,
      fun _ => ⟨by rw [ha0, zero_mul], by rw [ha0', zero_mul]⟩⟩

/-- Substituting series without constant term into a proper algebraic system gives series
without constant term (Step 0 of the proof of Proposition 6.6.3). -/
theorem constantCoeff_substNC_eq_zero {p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))}
    (hp : IsProperAlgebraicSystem p) {R : ι → NCPowerSeries X K}
    (hR : ∀ j, constantCoeff (R j) = 0) (i : ι) : constantCoeff (substNC R (p i)) = 0 := by
  change coeff 1 (substNC R (p i)) = 0
  unfold substNC
  rw [MonoidAlgebra.lift_apply, Finsupp.sum, coeff_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [coeff_smul]
  by_cases h1 : u = 1
  · rw [h1, (hp i).1, zero_mul]
  · rw [show coeff 1 (FreeMonoid.lift (Sum.elim ofLetter R) u) = 0 from
      ((coeff_lift_eq_of_forall_length_lt hR hR (m := 0)
        (fun _ _ h => absurd h (Nat.not_lt_zero _)) u).2 h1).1, mul_zero]

/-- For a proper algebraic system `(pᵢ)` and two families `R`, `R'` of series with zero constant
terms whose coefficients agree on all words of length `< m`, the substituted polynomials
`pᵢ(X, Z)_{zⱼ = Rⱼ}` and `pᵢ(X, Z)_{zⱼ = R'ⱼ}` agree on all words of length `≤ m` (the step of
the successive approximation in the proof of Proposition 6.6.3, p. 203). -/
@[enumerative_combinatorics "lem_6_6_p203_coeff_subst_agree"]
theorem coeff_substNC_eq_of_forall_length_lt {p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))}
    (hp : IsProperAlgebraicSystem p) {R R' : ι → NCPowerSeries X K}
    (hR : ∀ j, constantCoeff (R j) = 0) (hR' : ∀ j, constantCoeff (R' j) = 0) {m : ℕ}
    (h : ∀ j (v : FreeMonoid X), v.length < m → coeff v (R j) = coeff v (R' j))
    (i : ι) {w : FreeMonoid X} (hw : w.length ≤ m) :
    coeff w (substNC R (p i)) = coeff w (substNC R' (p i)) := by
  unfold substNC
  rw [MonoidAlgebra.lift_apply, MonoidAlgebra.lift_apply, Finsupp.sum,
    Finsupp.sum, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [coeff_smul, coeff_smul]
  congr 1
  rw [Finsupp.mem_support_iff] at hu
  induction u using FreeMonoid.casesOn with
  | one => exact absurd (hp i).1 hu
  | of_mul a u =>
    by_cases hu1 : u = 1
    · subst hu1
      rcases a with x | j
      · rfl
      · rw [mul_one] at hu
        exact absurd ((hp i).2 j) hu
    · simp only [map_mul, FreeMonoid.lift_eval_of]
      obtain ⟨h1, h2⟩ := coeff_lift_eq_of_forall_length_lt hR hR' h u
      obtain ⟨h3, h4⟩ := coeff_lift_eq_of_forall_length_lt hR hR' h (FreeMonoid.of a)
      simp only [FreeMonoid.lift_eval_of] at h3 h4
      exact coeff_mul_eq_of_forall_length_lt_of_constantCoeff h3 h1
        (h4 (FreeMonoid.of_ne_one a)).1 (h4 (FreeMonoid.of_ne_one a)).2 (h2 hu1).1 (h2 hu1).2
        hw

/-- A proper algebraic system has at most one solution. -/
theorem eq_of_isAlgSystemSolution {p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))}
    (hp : IsProperAlgebraicSystem p) {R R' : ι → NCPowerSeries X K}
    (hR : IsAlgSystemSolution p R) (hR' : IsAlgSystemSolution p R') : R = R' := by
  have key : ∀ m j (v : FreeMonoid X), v.length < m → coeff v (R j) = coeff v (R' j) := by
    intro m
    induction m with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro j v hv
      rw [(hR j).2, (hR' j).2]
      exact coeff_substNC_eq_of_forall_length_lt hp (fun l => (hR l).1) (fun l => (hR' l).1)
        ih j (Nat.lt_succ_iff.mp hv)
  funext j
  ext v
  exact key _ j v (Nat.lt_succ_self _)

/-- **Proposition 6.6.3.** Every proper algebraic system `(p₁, …, pₙ)` has a unique solution
`R = (R₁, …, Rₙ) ∈ K⟨⟨X⟩⟩ⁿ` (p. 203). Stated for unknowns indexed by any type `ι` and
coefficients in any commutative ring. -/
@[enumerative_combinatorics "prop_6_6_3"]
theorem existsUnique_isAlgSystemSolution (p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι)))
    (hp : IsProperAlgebraicSystem p) : ∃! R, IsAlgSystemSolution p R := by
  -- the successive approximations `R⁽⁰⁾ = 0`, `R⁽ᵏ⁺¹⁾ⱼ = pⱼ(X, Z)_{zₗ = R⁽ᵏ⁾ₗ}`
  let A : ℕ → ι → NCPowerSeries X K := fun k =>
    Nat.rec (fun _ => 0) (fun _ Rk j => substNC Rk (p j)) k
  have hA0 : ∀ k j, constantCoeff (A k j) = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact constantCoeff_substNC_eq_zero hp ih
  have hstep : ∀ k j (v : FreeMonoid X), v.length < k →
      coeff v (A (k + 1) j) = coeff v (A k j) := by
    intro k
    induction k with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro j v hv
      exact coeff_substNC_eq_of_forall_length_lt hp (hA0 (k + 1)) (hA0 k) ih j
        (Nat.lt_succ_iff.mp hv)
  have hstable : ∀ (v : FreeMonoid X) j k, v.length + 1 ≤ k →
      coeff v (A k j) = coeff v (A (v.length + 1) j) := by
    intro v j k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hstep k j v (by omega), ih]
  -- existence: the limit of the approximations
  let R : ι → NCPowerSeries X K := fun j v => coeff v (A (v.length + 1) j)
  have hRc : ∀ j (v : FreeMonoid X), coeff v (R j) = coeff v (A (v.length + 1) j) :=
    fun _ _ => rfl
  have hR0 : ∀ j, constantCoeff (R j) = 0 := fun j => hA0 1 j
  refine ⟨R, fun i => ⟨hR0 i, ?_⟩,
    fun R' hR' => eq_of_isAlgSystemSolution hp hR' fun i => ⟨hR0 i, ?_⟩⟩ <;>
  · ext w
    rw [hRc, coeff_substNC_eq_of_forall_length_lt hp hR0 (hA0 (w.length + 1))
      (fun j v hv => (hRc j v).trans (hstable v j (w.length + 1) (by omega)).symm) i
      (Nat.le_succ _)]
    exact (hstable w i (w.length + 2) (by omega)).symm

/-- Every constant series `c ∈ K ⊆ K⟨⟨X⟩⟩` is algebraic: `c - ⟨c, 1⟩ = 0` is the component of
the solution `R₁ = 0` of the proper algebraic system `z₁ = 0` (Definition 6.6.4(a), p. 204). -/
@[enumerative_combinatorics "lem_6_6_p204_algebraic_witness"]
theorem isAlgebraicNC_algebraMap (c : K) :
    IsAlgebraicNC (algebraMap K (NCPowerSeries X K) c) := by
  refine ⟨1, fun _ => 0, fun _ => 0, 0, fun _ => ⟨rfl, fun _ => rfl⟩,
    fun _ => ⟨map_zero _, (map_zero _).symm⟩, ?_⟩
  have h : constantCoeff (algebraMap K (NCPowerSeries X K) c) = c := by
    change coeff 1 (c • (1 : NCPowerSeries X K)) = c
    rw [coeff_smul, coeff_one, if_pos rfl, mul_one]
  rw [h, sub_self]

end EnumerativeCombinatorics
