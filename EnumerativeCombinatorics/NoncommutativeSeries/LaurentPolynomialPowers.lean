/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Inverse
public import EnumerativeCombinatorics.NoncommutativeSeries.DiagonalSpecialization
public import EnumerativeCombinatorics.NoncommutativeSeries.Diagonal

/-!
# Powers of noncommutative Laurent polynomials

Section 6.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 210: for a
noncommutative Laurent polynomial `P ∈ K[F_k]` and `u ∈ F_k`, the series `y = ∑ₙ ([u]Pⁿ) tⁿ` is
the coefficient `[u](1 - tP)⁻¹`, read through a lift `P̃ ∈ K⟨X, Y⟩` of `P` (each `x_a⁻¹` written
`y_a`), and is algebraic (Corollary 6.7.2). The second proof of Theorem 6.3.3 (p. 211) is in
`EnumerativeCombinatorics.NoncommutativeSeries.DiagonalSpecialization`.

The alphabet `X ∪ Y` is `α ⊕ α`, Laurent monomials are elements of `FreeGroup α`, `K[F_k]` is
Mathlib's group algebra `MonoidAlgebra K (FreeGroup α)`, and `K⟨X, Y⟩` is
`MonoidAlgebra K (FreeMonoid (α ⊕ α))`, mapped onto `K[F_k]` by `y_a ↦ x_a⁻¹`
(`MonoidAlgebra.mapDomainRingHom` along `wordToFreeGroup`). The polynomial `P̃` is read in
`K(t)⟨⟨X, Y⟩⟩` through `K ⊆ K(t)` (`MonoidAlgebra.mapRingHom`) and `ofMonoidAlgebra`, the
inverse `(1 - tP̃)⁻¹` is `Ring.inverse`, and `K(t) ⊆ K((t))` is the scoped algebra
`RatFunc K → LaurentSeries K`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open NCPowerSeries

open scoped RatFunc

noncomputable section

section Helpers

variable {X L M : Type*} [CommRing L] [CommRing M]

/-- The coefficient of a word in a polynomial read as a series is its coefficient in the monoid
algebra. -/
theorem NCPowerSeries.coeff_ofMonoidAlgebra (f : MonoidAlgebra L (FreeMonoid X))
    (w : FreeMonoid X) :
    coeff w (ofMonoidAlgebra f) = f.coeff w := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp [coeff_zero]
  | add f g hf hg => rw [map_add, coeff_add, hf, hg, MonoidAlgebra.coeff_add, Finsupp.add_apply]
  | single v c =>
    rw [ofMonoidAlgebra, MonoidAlgebra.lift_single, coeff_smul]
    simp [coeff, ofWordHom, ofWord, MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]

private theorem map_coeff_one (f : L →+* M) (w : FreeMonoid X) :
    f (coeff w (1 : NCPowerSeries X L)) = coeff w (1 : NCPowerSeries X M) := by
  classical
  rw [coeff_one, coeff_one]
  split_ifs <;> simp

end Helpers

section Resolvent

variable {α K : Type*} [Field K]

/-- Every noncommutative Laurent polynomial `P ∈ K[F_k]` has a lift `P̃ ∈ K⟨X, Y⟩`: a polynomial
in the letters `x_a`, `y_a` that becomes `P` when each `y_a` is replaced by `x_a⁻¹` (p. 210). -/
@[enumerative_combinatorics "lem_6_7_p210_resolvent_spec_witness"]
theorem exists_mapDomainRingHom_wordToFreeGroup_eq (P : MonoidAlgebra K (FreeGroup α)) :
    ∃ P' : MonoidAlgebra K (FreeMonoid (α ⊕ α)),
      MonoidAlgebra.mapDomainRingHom K wordToFreeGroup P' = P := by
  induction P using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨f', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hg
    exact ⟨f' + g', map_add _ _ _⟩
  | single g c =>
    obtain ⟨w, rfl⟩ := wordToFreeGroup_surjective g
    exact ⟨MonoidAlgebra.single w c, by simp⟩

/-- For `P̃ ∈ K⟨X, Y⟩`, the series `(1 - tP̃)⁻¹ ∈ K(t)⟨⟨X, Y⟩⟩` is rational (proof of
Corollary 6.7.2, p. 210). -/
@[enumerative_combinatorics "lem_6_7_p210_resolvent_rational"]
theorem isRational_ringInverse_one_sub_X_smul (P' : MonoidAlgebra K (FreeMonoid (α ⊕ α))) :
    (Ring.inverse (1 - (RatFunc.X : RatFunc K) • ofMonoidAlgebra
      (MonoidAlgebra.mapRingHom _ (algebraMap K (RatFunc K)) P'))).IsRational := by
  set f := MonoidAlgebra.mapRingHom _ (algebraMap K (RatFunc K)) P'
  have hf : ofMonoidAlgebra f ∈ (polynomials : Subalgebra (RatFunc K) _) := by
    change (Function.support (ofMonoidAlgebra f)).Finite
    exact f.coeff.support.finite_toSet.subset fun w hw =>
      Finsupp.mem_support_iff.mpr (by rwa [← coeff_ofMonoidAlgebra])
  exact IsRational.inverse <| polynomials_le_ratSubalgebra <|
    sub_mem (one_mem _) (Subalgebra.smul_mem _ hf _)

/-- The coefficients of `1 - tP̃ ∈ K(t)⟨⟨X, Y⟩⟩`, read in `K((t))`. -/
theorem algebraMap_coeff_one_sub_X_smul (P' : MonoidAlgebra K (FreeMonoid (α ⊕ α)))
    (v : FreeMonoid (α ⊕ α)) :
    algebraMap (RatFunc K) (LaurentSeries K) (coeff v (1 - (RatFunc.X : RatFunc K) •
      ofMonoidAlgebra (MonoidAlgebra.mapRingHom _ (algebraMap K (RatFunc K)) P'))) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (coeff v (1 : NCPowerSeries (α ⊕ α) K)) -
        PowerSeries.X * PowerSeries.C (coeff v (ofMonoidAlgebra P'))) := by
  have h1 : coeff v (1 - (RatFunc.X : RatFunc K) • ofMonoidAlgebra
      (MonoidAlgebra.mapRingHom _ (algebraMap K (RatFunc K)) P')) =
      coeff v (1 : NCPowerSeries (α ⊕ α) (RatFunc K)) -
        RatFunc.X * algebraMap K (RatFunc K) (P'.coeff v) := by
    rw [← MonoidAlgebra.coeff_mapRingHom, ← coeff_ofMonoidAlgebra, ← coeff_smul]
    rfl
  -- A constant of `K(x)` read in `K((x))` is the constant power series.
  have hC : ∀ c : K, algebraMap (RatFunc K) (LaurentSeries K) (algebraMap K (RatFunc K) c) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c) := fun c => by
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
      ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
    change HahnSeries.ofPowerSeries ℤ K ((Polynomial.C c : Polynomial K) : PowerSeries K) = _
    rw [Polynomial.coe_C]
  rw [h1, map_sub, map_mul, map_sub, map_mul, map_coeff_one,
    ← RingHom.comp_apply (HahnSeries.ofPowerSeries ℤ K) PowerSeries.C, map_coeff_one,
    coeff_ofMonoidAlgebra, RatFunc.coe_X, hC,
    HahnSeries.ofPowerSeries_X]

/-- The series `1 - tP̃ ∈ K(t)⟨⟨X, Y⟩⟩` is invertible. -/
theorem isUnit_one_sub_X_smul (P' : MonoidAlgebra K (FreeMonoid (α ⊕ α))) :
    IsUnit (1 - (RatFunc.X : RatFunc K) • ofMonoidAlgebra
      (MonoidAlgebra.mapRingHom _ (algebraMap K (RatFunc K)) P')) := by
  classical
  have hDcoeff := algebraMap_coeff_one_sub_X_smul P'
  set D : NCPowerSeries (α ⊕ α) (RatFunc K) := 1 - (RatFunc.X : RatFunc K) • ofMonoidAlgebra
    (MonoidAlgebra.mapRingHom _ (algebraMap K (RatFunc K)) P')
  rw [isUnit_iff_constantCoeff_ne_zero]
  intro h
  have h' := congrArg (fun x => (algebraMap (RatFunc K) (LaurentSeries K) x).coeff 0) h
  simp only [map_zero, HahnSeries.coeff_zero] at h'
  rw [show constantCoeff D = coeff 1 D from rfl, hDcoeff, PowerSeries.coeff_coe] at h'
  simp [coeff_one] at h'

/-- The coefficient `⟨(1 - tP̃)⁻¹, w⟩`, read in `K((t))`, is `∑ₙ ⟨P̃ⁿ, w⟩ tⁿ`. -/
theorem algebraMap_coeff_ringInverse_one_sub_X_smul (P' : MonoidAlgebra K (FreeMonoid (α ⊕ α)))
    (w : FreeMonoid (α ⊕ α)) :
    algebraMap (RatFunc K) (LaurentSeries K) (coeff w (Ring.inverse (1 - (RatFunc.X : RatFunc K) •
      ofMonoidAlgebra (MonoidAlgebra.mapRingHom _ (algebraMap K (RatFunc K)) P')))) =
      HahnSeries.ofPowerSeries ℤ K
        (PowerSeries.mk fun n => coeff w (ofMonoidAlgebra P' ^ n)) := by
  classical
  have hDcoeff := algebraMap_coeff_one_sub_X_smul P'
  have hunit := isUnit_one_sub_X_smul P'
  set Q : NCPowerSeries (α ⊕ α) K := ofMonoidAlgebra P'
  set D : NCPowerSeries (α ⊕ α) (RatFunc K) := 1 - (RatFunc.X : RatFunc K) • ofMonoidAlgebra
    (MonoidAlgebra.mapRingHom _ (algebraMap K (RatFunc K)) P')
  set j := algebraMap (RatFunc K) (LaurentSeries K)
  set ι := HahnSeries.ofPowerSeries ℤ K
  set G : FreeMonoid (α ⊕ α) → PowerSeries K :=
    fun w => PowerSeries.mk fun n => coeff w (Q ^ n) with hG
  let g : NCPowerSeries (α ⊕ α) (LaurentSeries K) := fun w => ι (G w)
  let ψD : NCPowerSeries (α ⊕ α) (LaurentSeries K) := fun w => j (coeff w D)
  let ψE : NCPowerSeries (α ⊕ α) (LaurentSeries K) := fun w => j (coeff w (Ring.inverse D))
  have h1 : g * ψD = 1 := by
    refine NCPowerSeries.ext fun w => ?_
    rw [coeff_mul, ← map_coeff_one (ι.comp PowerSeries.C), RingHom.comp_apply]
    change ∑ p ∈ splits w, ι (G p.1) * j (coeff p.2 D) = _
    simp only [hDcoeff, ← map_mul, ← map_sum]
    congr 1
    ext n
    simp only [map_sum, mul_sub, mul_left_comm _ PowerSeries.X, map_sub,
      Finset.sum_sub_distrib, PowerSeries.coeff_mul_C, PowerSeries.coeff_C]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, Finset.sum_const_zero, sub_zero, hG,
        PowerSeries.coeff_mk, if_true]
      rw [← coeff_mul, pow_zero, mul_one]
    | succ n =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C, hG,
        PowerSeries.coeff_mk, Nat.add_one_ne_zero, if_false]
      rw [← coeff_mul, ← coeff_mul, mul_one, ← pow_succ, sub_self]
  have h2 : ψD * ψE = 1 := by
    refine NCPowerSeries.ext fun w => ?_
    rw [← map_coeff_one j, ← Ring.mul_inverse_cancel D hunit, coeff_mul, coeff_mul, map_sum]
    simp only [map_mul]
    rfl
  have : ψE = g := by rw [← one_mul ψE, ← h1, mul_assoc, h2, mul_one]
  exact congrFun this w

/-- `y = [u](1 - tP)⁻¹` (proof of Corollary 6.7.2, p. 210). Let `P ∈ K[F_k]`, let
`P̃ ∈ K⟨X, Y⟩` be a lift of `P` (replacing each `y_a` by `x_a⁻¹` gives `P`), and let `u ∈ F_k`.
Then the coefficients `⟨(1 - tP̃)⁻¹, w⟩ ∈ K(t) ⊆ K((t))` of the words `w` with `w(X, X⁻¹) = u`
form a summable family of Laurent series, whose sum is `y = ∑_{n ≥ 0} ([u]Pⁿ) tⁿ`. -/
@[enumerative_combinatorics "lem_6_7_p210_resolvent_spec"]
theorem exists_summableFamily_wordsOver_ringInverse_one_sub_X_smul
    (P : MonoidAlgebra K (FreeGroup α)) (P' : MonoidAlgebra K (FreeMonoid (α ⊕ α)))
    (hP' : MonoidAlgebra.mapDomainRingHom K wordToFreeGroup P' = P) (u : FreeGroup α) :
    ∃ F : HahnSeries.SummableFamily ℤ K (wordsOver u),
      (∀ w, F w = algebraMap (RatFunc K) (LaurentSeries K)
        (coeff w.1 (Ring.inverse (1 - (RatFunc.X : RatFunc K) • ofMonoidAlgebra
          (MonoidAlgebra.mapRingHom _ (algebraMap K (RatFunc K)) P'))))) ∧
      F.hsum = HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk fun n => (P ^ n).coeff u) := by
  classical
  set Q : NCPowerSeries (α ⊕ α) K := ofMonoidAlgebra P' with hQ
  set ι := HahnSeries.ofPowerSeries ℤ K with hι
  -- `G w = ∑ₙ ⟨P̃ⁿ, w⟩ tⁿ`, the expected expansion of `⟨(1 - tP̃)⁻¹, w⟩`.
  set G : FreeMonoid (α ⊕ α) → PowerSeries K :=
    fun w => PowerSeries.mk fun n => coeff w (Q ^ n) with hG
  have hQpow : ∀ (n : ℕ) w, coeff w (Q ^ n) = (P' ^ n).coeff w := fun n w => by
    rw [hQ, ← map_pow, coeff_ofMonoidAlgebra]
  -- A Laurent series coming from a power series has support in `ℕ`.
  have hsupp : ∀ x : PowerSeries K, (ι x).support ⊆ Set.Ici 0 := fun x n hn => by
    rw [HahnSeries.mem_support, hι, PowerSeries.coeff_coe] at hn
    by_contra h
    exact hn (if_pos (by simpa using h))
  -- Step 2: summability.
  let F : HahnSeries.SummableFamily ℤ K (wordsOver u) :=
    HahnSeries.SummableFamily.mk (fun w => ι (G w.1))
      ((Set.IsWF.isPWO (BddBelow.wellFoundedOn_lt bddBelow_Ici)).mono
        (Set.iUnion_subset fun w => hsupp _))
      (fun n => by
        refine (((P' ^ n.natAbs).coeff.support.finite_toSet).preimage
          Subtype.val_injective.injOn).subset fun w hw => ?_
        simp only [hι, PowerSeries.coeff_coe] at hw
        split_ifs at hw
        · exact absurd rfl hw
        · have hw' : PowerSeries.coeff n.natAbs (G w.1) ≠ 0 := hw
          exact Finsupp.mem_support_iff.mpr (by simpa [hG, hQpow] using hw'))
  refine ⟨F, fun w => (algebraMap_coeff_ringInverse_one_sub_X_smul P' w.1).symm, ?_⟩
  -- Step 3: the sum.
  ext n
  rw [HahnSeries.SummableFamily.coeff_hsum]
  change ∑ᶠ w : wordsOver u, (ι (G w.1)).coeff n = _
  simp only [hι, PowerSeries.coeff_coe]
  split_ifs with hn
  · simp
  · simp only [hG, PowerSeries.coeff_mk, hQpow]
    -- The coefficient of `u` in `mapDomain f v` is the sum of the coefficients of `v` over the
    -- fibre of `f` above `u`.
    have hfibre : ∀ v : FreeMonoid (α ⊕ α) →₀ K, Finsupp.mapDomain wordToFreeGroup v u =
        ∑ a ∈ v.support with wordToFreeGroup a = u, v a := fun v => by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ => by rw [Finsupp.single_apply]
    rw [← hP', ← map_pow, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coeff_mapDomain,
      hfibre, ← Finset.sum_subtype_eq_sum_filter]
    exact finsum_eq_sum_of_support_subset _ fun w hw =>
      Finset.mem_subtype.mpr (Finsupp.mem_support_iff.mpr hw)

/-- **Corollary 6.7.2** (p. 210). Let `P` be a noncommutative Laurent polynomial over `K` in the
variables `X = (x_1, …, x_k)`, i.e. `P ∈ K[F_k]`, the group algebra of the free group, and let
`u ∈ F_k` be a noncommutative Laurent monomial. Then the power series
`y = ∑_{n ≥ 0} ([u]Pⁿ) tⁿ ∈ K[[t]]` is algebraic (Definition 6.1.1). The `k` generators are any
finite type `α`. -/
@[enumerative_combinatorics "cor_6_7_2"]
theorem isAlgebraicSeries_mk_coeff_pow [Finite α] (P : MonoidAlgebra K (FreeGroup α))
    (u : FreeGroup α) : IsAlgebraicSeries (PowerSeries.mk fun n => (P ^ n).coeff u) := by
  obtain ⟨P', hP'⟩ := exists_mapDomainRingHom_wordToFreeGroup_eq P
  obtain ⟨F, hF, hsum⟩ := exists_summableFamily_wordsOver_ringInverse_one_sub_X_smul P P' hP' u
  have h := hsum ▸ isAlgebraic_hsum_wordsOver (isRational_ringInverse_one_sub_X_smul P') u F hF
  -- The image of `y` in `K((x))` is algebraic over `K(x)`: clear denominators, then use that
  -- `K[[x]] → K((x))` is an injective `K[x]`-algebra homomorphism.
  rw [← IsFractionRing.isAlgebraic_iff (Polynomial K) (RatFunc K) (LaurentSeries K)] at h
  let f : PowerSeries K →ₐ[Polynomial K] LaurentSeries K :=
    { HahnSeries.ofPowerSeries ℤ K with commutes' := fun _ => rfl }
  exact (isAlgebraic_algHom_iff f HahnSeries.ofPowerSeries_injective).mp h

end Resolvent

end

end EnumerativeCombinatorics
