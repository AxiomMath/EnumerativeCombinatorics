/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Polyhedral.SolutionReciprocity
public import EnumerativeCombinatorics.Polyhedral.CompletelyFundamental
public import EnumerativeCombinatorics.RationalSeries.Reciprocity
public import EnumerativeCombinatorics.RationalSeries.Quasipolynomial
public import EnumerativeCombinatorics.RationalSeries.PolynomialFunction

/-!
# Reciprocity for level counts of a positive monoid

The algebraic core of the proof of Theorem 4.6.9 of Stanley, *Enumerative Combinatorics* Vol. 1,
p. 568. Let `E = E_Φ` be a positive monoid, `a ∈ ℤ^ι` a weight whose level sets
`{α ∈ E : a · α = r}` are finite, `g(r)` and `ḡ(r)` the numbers of elements of `E` and of
`Ē = E ∩ ℙ^ι` of level `r`. If a quasipolynomial `q : ℤ → ℚ` agrees with `g` on `ℙ`, then
`ḡ(n) = (-1)^{d + 1} q(-n)` for `n ∈ ℙ`, `d = dim C`. The proof combines the specialized
reciprocity `Ḡ(λ) = (-1)^d G(1/λ)` with Proposition 4.2.3 applied to `q`.

We also record that the level sets of the weight `e_{t₀}` are finite as soon as the level `0`
contains only `0`, and that an integral polytope is a rational polytope.

## Main results

* `posLevelCount_eq_neg_one_pow_mul_of_isQuasipolynomialInt`: `ḡ(n) = (-1)^{d+1} q(-n)`.
* `finite_levelSet_single_of_ncard_eq_one`: finiteness of the level sets of `α ↦ α t₀`.
* `IsIntegralPolytope.isRationalPolytope`: an integral polytope is rational.

## References

* R. P. Stanley, *Enumerative Combinatorics* Vol. 1, 2nd ed., Section 4.6.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

/-- Two rational functions with the same Laurent expansion are equal. -/
theorem ratFunc_eq_of_coe_eq {K : Type*} [Field K] {r s : RatFunc K}
    (h : (r : LaurentSeries K) = s) : r = s := by
  by_contra hne
  have hrs : r - s ≠ 0 := sub_ne_zero.2 hne
  have h1 : ((((r - s) * (r - s)⁻¹ : RatFunc K)) : LaurentSeries K) = 1 := by
    rw [mul_inv_cancel₀ hrs, map_one]
  rw [map_mul, map_sub, h, sub_self, zero_mul] at h1
  exact zero_ne_one h1

/-- The Laurent expansion of a polynomial, seen as a rational function, is the polynomial. -/
theorem coe_algebraMap_polynomial {K : Type*} [Field K] (p : K[X]) :
    ((algebraMap K[X] (RatFunc K) p : RatFunc K) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K) :=
  (RatFunc.coe_coe p).symm

/-- If `F Q = P` in `ℤ[[x]]` with `Q(0) = 1`, then the image of `F` in `ℚ[[x]]` is the expansion
of the rational function `P / Q`. -/
theorem isExpansion_map_of_mul_eq {F : PowerSeries ℤ} {P Q : ℤ[X]} (hQ : Q.coeff 0 = 1)
    (h : F * (Q : PowerSeries ℤ) = (P : PowerSeries ℤ)) :
    IsExpansion (PowerSeries.map (Int.castRingHom ℚ) F)
      (algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) /
        algebraMap ℚ[X] (RatFunc ℚ) (Q.map (Int.castRingHom ℚ))) := by
  unfold IsExpansion
  have hQ0 : (Q.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) h0
    simp [hQ] at this
  have h' := congrArg (PowerSeries.map (Int.castRingHom ℚ)) h
  rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at h'
  rw [map_div₀, coe_algebraMap_polynomial, coe_algebraMap_polynomial, eq_div_iff, ← map_mul, h']
  rw [Ne, ← map_zero (HahnSeries.ofPowerSeries ℤ ℚ), HahnSeries.ofPowerSeries_injective.eq_iff]
  exact_mod_cast hQ0

/-- **Reciprocity for level counts.** Let `E_Φ` be positive and `a ∈ ℤ^ι` a weight whose level
sets in `E_Φ` are finite, with some positive level `r` attained. If a quasipolynomial
`q : ℤ → ℚ` agrees with `g(n) = levelCount Φ a n` for `n ∈ ℙ`, then the number `ḡ(n)` of
positive solutions of level `n` is `(-1)^{d+1} q(-n)` for `n ∈ ℙ`, where `d = dim C`. -/
theorem posLevelCount_eq_neg_one_pow_mul_of_isQuasipolynomialInt {ι κ : Type*} [Fintype ι]
    {Φ : Matrix κ ι ℤ} (hE : IsPositiveMonoid Φ) {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ a r) {N : ℕ} {q : ℤ → ℚ}
    (hq : IsQuasipolynomialInt N q) (hqg : ∀ n : ℕ, 0 < n → q n = levelCount Φ a n)
    {n : ℕ} (hn : 0 < n) :
    ({α : ι → ℕ | α ∈ posSolSet Φ ∧ ∑ i, a i * (α i : ℤ) = n}.ncard : ℚ) =
      (-1) ^ (solDim Φ + 1) * q (-(n : ℤ)) := by
  classical
  obtain ⟨N₁, h₁⟩ := exists_isPresentation_setGF_solMonoid Φ
  obtain ⟨N₂, h₂⟩ := exists_isPresentation_setGF_posSolSet Φ
  have hD := specRat_cfDenom_ne_zero hfin hpos
  obtain ⟨P, Q, hQ, hGQ, hPQ⟩ := levelGF_eq_specRat hfin hpos h₁ hD
  obtain ⟨P', Q', hQ', hGQ', hPQ'⟩ := posSolSet_levelSeries_eq_specRat hfin hpos h₂ hD
  have hrec := specRat_posSolSet_div_eq hE h₁ h₂ hD hD
  set R := specRat a N₁ / specRat a (cfDenom (solMonoid Φ : Set (ι → ℕ)))
  have hinv : ratFuncInvX R =
      specRat (-a) N₁ / specRat (-a) (cfDenom (solMonoid Φ : Set (ι → ℕ))) := by
    rw [map_div₀, ratFuncInvX_specRat, ratFuncInvX_specRat]
  rw [← hinv] at hrec
  have hG := isExpansion_map_of_mul_eq hQ hGQ
  rw [hPQ] at hG
  have hGb := isExpansion_map_of_mul_eq hQ' hGQ'
  rw [hPQ', hrec] at hGb
  -- the recurrence satisfied by `q` on `ℤ`
  obtain ⟨hN, p, hp⟩ := hq
  set c' := (range N).sup fun i => (p i).natDegree
  have hmod : ∀ m : ℕ, ((m : ℤ) % (N : ℤ)).toNat = m % N := fun m => by
    rw [← Int.natCast_mod, Int.toNat_natCast]
  have hdeg : IsQuasipolynomialDegLE N c' (fun m : ℕ => q m) :=
    ⟨hN, p, fun i hi => Finset.le_sup (f := fun i => (p i).natDegree) (mem_range.2 hi),
      fun m => by dsimp only; rw [hp, hmod]; simp⟩
  have hQ0 : ((1 - X ^ N : ℚ[X]) ^ (c' + 1)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [zero_pow hN.ne']
  obtain ⟨ρ, hρ, hρ'⟩ := exists_isExpansion_mk_and_isExpansion_negSeries_neg_ratFuncInvX hQ0
    (satisfiesRecurrenceInt_one_sub_X_pow_pow_of_isQuasipolynomialDegLE hdeg ⟨hN, p, hp⟩
      fun _ => rfl)
  -- `ρ` and `R` differ by a constant
  set c : ℚ := q 0 - levelCount Φ a 0
  have hCc : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C c) = (c : LaurentSeries ℚ) := by
    rw [HahnSeries.ofPowerSeries_C, ← map_ratCast (HahnSeries.C (Γ := ℤ) (R := ℚ)) c,
      Rat.cast_id]
  have hser : PowerSeries.mk (fun m : ℕ => q m) =
      PowerSeries.map (Int.castRingHom ℚ) (levelGF Φ a) + PowerSeries.C c := by
    ext m
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_map, levelGF, PowerSeries.coeff_mk,
      PowerSeries.coeff_C]
    split_ifs with hm
    · subst hm
      simp [c]
    · simp [hqg m (Nat.pos_of_ne_zero hm)]
  have hρR : ρ = R + (c : RatFunc ℚ) := by
    apply ratFunc_eq_of_coe_eq
    unfold IsExpansion at hρ hG
    rw [← hρ, hser, map_add, hG, map_add, hCc, map_ratCast]
  unfold IsExpansion at hρ' hGb
  rw [hρR, map_add, map_ratCast] at hρ'
  -- compare the series
  have hkey : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk fun r : ℕ =>
        ({α : ι → ℕ | α ∈ posSolSet Φ ∧ ∑ i, a i * (α i : ℤ) = r}.ncard : ℤ)) =
      PowerSeries.C ((-1) ^ solDim Φ) * (-negSeries q - PowerSeries.C c) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [hGb, map_mul, map_mul, map_pow, map_neg, map_one, map_sub, map_neg, hρ', hCc,
      HahnSeries.ofPowerSeries_C, map_neg, map_add, map_ratCast]
    simp
  have hcoeff := congrArg (PowerSeries.coeff n) hkey
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub, map_neg,
    PowerSeries.coeff_C, if_neg hn.ne', negSeries, PowerSeries.coeff_mk, if_neg hn.ne'] at hcoeff
  simp only [eq_intCast, Int.cast_natCast, sub_zero] at hcoeff
  rw [hcoeff, pow_succ]
  ring

/-- The level of `α` for the weight `e_{t₀}` is the coordinate `α t₀`. -/
theorem sum_single_one_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (t₀ : ι) (α : ι → ℕ) :
    ∑ i, (Pi.single t₀ 1 : ι → ℤ) i * (α i : ℤ) = α t₀ := by
  simp [Pi.single_apply]

/-- If the only solution `α ∈ E_Φ` with `α t₀ = 0` is `α = 0` (expressed as `g(0) = 1` for the
weight `e_{t₀}`), then every level set `{α ∈ E_Φ : α t₀ = r}` is finite: it is an antichain of
`ℕ^ι`, since `α ≤ α'` at the same level gives a solution `α' - α` of level `0`. -/
theorem finite_levelSet_single_of_levelCount_zero_eq_one {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] {Φ : Matrix κ ι ℤ} {t₀ : ι}
    (h0 : levelCount Φ (Pi.single t₀ 1) 0 = 1) (r : ℕ) :
    {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, (Pi.single t₀ 1 : ι → ℤ) i * (α i : ℤ) = r}.Finite := by
  have hzero : ∀ β ∈ solMonoid Φ, β t₀ = 0 → β = 0 := by
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.1 h0
    have hmem : ∀ β ∈ solMonoid Φ, β t₀ = 0 → β = b := fun β hβ ht => by
      have : β ∈ {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, (Pi.single t₀ 1 : ι → ℤ) i * (α i : ℤ) =
          ((0 : ℕ) : ℤ)} := ⟨hβ, by rw [sum_single_one_mul, ht]⟩
      rw [hb] at this
      exact this
    intro β hβ ht
    rw [hmem β hβ ht, hmem 0 (solMonoid Φ).zero_mem rfl]
  apply WellQuasiOrderedLE.finite_of_isAntichain
  rintro α ⟨hα, hαr⟩ α' ⟨hα', hα'r⟩ hne hle
  rw [sum_single_one_mul] at hαr hα'r
  have hsub : α' - α ∈ solMonoid Φ := by
    change Φ.mulVec (fun i => ((α' - α) i : ℤ)) = 0
    have : (fun i => ((α' - α) i : ℤ)) = (fun i => (α' i : ℤ)) - fun i => (α i : ℤ) := by
      funext i
      simp [Nat.cast_sub (hle i)]
    rw [this, Matrix.mulVec_sub]
    change Φ.mulVec (fun i => (α' i : ℤ)) - Φ.mulVec (fun i => (α i : ℤ)) = 0
    rw [show Φ.mulVec (fun i => (α' i : ℤ)) = 0 from hα', show Φ.mulVec (fun i => (α i : ℤ)) = 0
      from hα, sub_zero]
  have h := hzero _ hsub (by simp only [Pi.sub_apply]; omega)
  exact hne (le_antisymm hle (tsub_eq_zero_iff_le.1 h))

/-- The convex hull of finitely many integral points is the convex hull of the same points seen
as rational points. -/
theorem convexHull_intVec_eq_convexHull_ratVec_image {ι : Type*} [DecidableEq (ι → ℚ)]
    (s : Finset (ι → ℤ)) :
    convexHull ℝ (intVec '' (s : Set (ι → ℤ))) =
      convexHull ℝ (ratVec '' ((s.image fun z i => (z i : ℚ) : Finset (ι → ℚ)) : Set (ι → ℚ))) := by
  congr 1
  ext x
  simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, by funext i; simp [ratVec, intVec]⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by funext i; simp [ratVec, intVec]⟩

/-- An integral convex polytope is a rational convex polytope. -/
theorem IsIntegralPolytope.isRationalPolytope {ι : Type*} {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) : IsRationalPolytope P := by
  classical
  obtain ⟨s, rfl⟩ := hP
  exact ⟨_, convexHull_intVec_eq_convexHull_ratVec_image s⟩

/-- An integral vector has denominator `1`. -/
theorem vecDen_intCast {ι : Type*} [Fintype ι] (z : ι → ℤ) :
    vecDen (fun i => (z i : ℚ)) = 1 := by
  unfold vecDen
  simp only [Rat.den_intCast]
  exact Nat.dvd_one.1 (Finset.lcm_dvd fun _ _ => dvd_refl 1)

/-- The vertices of `conv s` belong to `s`. -/
theorem polytopeVertices_subset {ι : Type*} (s : Finset (ι → ℚ)) :
    polytopeVertices s ⊆ s := by
  classical
  intro a ha
  rw [polytopeVertices, Finset.mem_filter] at ha
  exact ha.1

/-- For an integral polytope, the denominator `∏_{α ∈ V} (1 - λ^{den α})` is `(1 - λ)^{#V}`. -/
theorem ehrhartDenominator_image_intCast {ι : Type*} [Fintype ι] [DecidableEq (ι → ℚ)]
    (s : Finset (ι → ℤ)) :
    ehrhartDenominator (s.image fun z i => (z i : ℚ)) =
      (1 - X) ^ (polytopeVertices (s.image fun z i => (z i : ℚ))).card := by
  unfold ehrhartDenominator
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun a ha => ?_
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (polytopeVertices_subset _ ha)
  rw [vecDen_intCast, pow_one]

/-- The multiplicity of the root `1` of `(1 - λ)^j` is `j`. -/
theorem rootMultiplicity_one_one_sub_X_pow {K : Type*} [Field K] (j : ℕ) :
    ((1 - X : K[X]) ^ j).rootMultiplicity 1 = j := by
  have hX : (1 - X : K[X]) ^ j = C ((-1) ^ j) * (X - C 1) ^ j := by
    rw [show (1 - X : K[X]) = -(X - C 1) by simp, neg_pow, map_pow, map_neg, map_one]
  rw [hX, rootMultiplicity_mul (mul_ne_zero (by simp) (pow_ne_zero _ (X_sub_C_ne_zero 1))),
    rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, zero_add]

/-- Reducing `F (1 - λ)^v = N₀` with `deg N₀ < v` to lowest terms: there are `j` and `N₁` with
`deg N₁ < j`, `N₁(1) ≠ 0`, `N₁` coprime to `(1 - λ)^j` and `F (1 - λ)^j = N₁`. -/
theorem exists_reduced_of_mul_one_sub_X_pow {K : Type*} [Field K] {F : PowerSeries K}
    {N₀ : K[X]} {v : ℕ} (hF : F ≠ 0) (h : F * (((1 - X) ^ v : K[X]) : PowerSeries K) = N₀)
    (hdeg : N₀.natDegree < v) :
    ∃ (j : ℕ) (N₁ : K[X]), N₁.natDegree < j ∧ N₁.eval 1 ≠ 0 ∧ IsCoprime N₁ ((1 - X) ^ j) ∧
      F * (((1 - X) ^ j : K[X]) : PowerSeries K) = N₁ := by
  have hX : (1 - X : K[X]) = -(X - C 1) := by simp
  have hpow0 : ∀ m : ℕ, ((1 - X) ^ m : K[X]) ≠ 0 := fun m =>
    pow_ne_zero _ (by rw [hX, neg_ne_zero]; exact X_sub_C_ne_zero 1)
  have hcoe0 : ∀ p : K[X], p ≠ 0 → (p : PowerSeries K) ≠ 0 := fun p hp h0 =>
    hp (Polynomial.coe_eq_zero_iff.1 h0)
  have hN₀ : N₀ ≠ 0 := by
    rintro rfl
    rw [Polynomial.coe_zero] at h
    exact (mul_ne_zero hF (hcoe0 _ (hpow0 v))) h
  obtain ⟨q, hq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd N₀ hN₀ 1
  set k := N₀.rootMultiplicity 1
  have hq0 : q ≠ 0 := by rintro rfl; exact hN₀ (by rw [hq, mul_zero])
  have hdegN₀ : N₀.natDegree = k + q.natDegree := by
    rw [hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero 1)) hq0, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hsq : ((-1 : K[X]) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  refine ⟨v - k, (-1) ^ k * q, ?_, ?_, ?_, ?_⟩
  · rcases neg_one_pow_eq_or K[X] k with h1 | h1 <;> simp only [h1, one_mul, neg_one_mul,
      natDegree_neg] <;> omega
  · simp only [eval_mul, eval_pow, eval_neg, eval_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (fun h0 => hndvd (dvd_iff_isRoot.2 h0))
  · refine IsCoprime.mul_left (isCoprime_one_left.neg_left.pow_left) ?_
    have h1 : IsCoprime (X - C 1) q := (irreducible_X_sub_C 1).coprime_iff_not_dvd.2 hndvd
    rw [hX]
    exact (h1.neg_left.pow_left).symm
  · apply mul_right_cancel₀ (hcoe0 _ (hpow0 k))
    rw [mul_assoc, ← Polynomial.coe_mul, ← pow_add, Nat.sub_add_cancel (by omega), h,
      ← Polynomial.coe_mul]
    congr 1
    rw [hq, hX, neg_pow (X - C 1)]
    linear_combination (-(X - C 1) ^ k * q) * hsq

end EnumerativeCombinatorics
