/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.PowerSeries.Basic
public import EnumerativeCombinatorics.PowerSeries.ExpSubstMul
public import Mathlib.Analysis.Normed.Field.Lemmas
public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse
public import EnumerativeCombinatorics.Polyhedral.MagicSquare

/-!
# The exponential of a substituted power series

Facts about `exp` composed with a power series of zero constant coefficient, used for the
exponential forms of the Cauchy kernels (Stanley, *Enumerative Combinatorics* Vol. 2,
Proposition 7.7.4). The exponential of a series `S` with zero constant coefficient is
`(PowerSeries.exp ℚ).subst S`, and infinite sums and products converge coefficientwise
(`MvPowerSeries.WithPiTopology`).

## Main results

* `EnumerativeCombinatorics.one_sub_X_mul_exp_subst_sum_X_pow_div`:
  `(1 - t) exp (∑_{n ≥ 1} t^n / n) = 1` in `ℚ[[t]]`.
* `EnumerativeCombinatorics.exp_subst_log_eq_one_add_X`: `exp (log (1 + t)) = 1 + t`.
* `EnumerativeCombinatorics.exp_subst_add_of_constantCoeff_eq_zero`,
  `EnumerativeCombinatorics.exp_subst_sum`: `exp` turns sums into products.
* `EnumerativeCombinatorics.hasProd_exp_subst_of_hasSum`: `exp` of a convergent sum is the
  convergent product of the `exp`s.

## Power series auxiliaries for Theorem 3.21.11

Facts about exponentials `(exp A).subst g` of power series `g` with zero constant coefficient
over a `ℚ`-algebra `A` (the law `e^g e^h = e^{g + h}` and commutation with rescaling), a
fibrewise count of a finite set, and the uniqueness of solutions of `H(x) = M(x) H(qx)` over
`ℚ⟦q⟧`.

## Exponentials of power series

Coefficient maps commute with `exp`, and
`(1 - x)^{-1/2} e^{cx} = exp(cx + ½ ∑_{n ≥ 1} xⁿ / n)` (Stanley, *Enumerative Combinatorics*
Vol. 2, pp. 52-53).

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### `exp (∑ t^n / n) = (1 - t)⁻¹` and `exp (∑ (-1)^{n-1} t^n / n) = 1 + t` -/

section OneVariable

open PowerSeries

/-- `(1 - t) exp (∑_{n ≥ 1} t^n / n) = 1` in `ℚ[[t]]`: with `F = exp L`, `L' = (1 - t)⁻¹` gives
`((1 - t) F)' = -F + (1 - t) F L' = 0`, and `(1 - t) F` has constant coefficient `1`. -/
theorem one_sub_X_mul_exp_subst_sum_X_pow_div :
    (1 - X) * (exp ℚ).subst (mk fun n => if n = 0 then (0 : ℚ) else (n : ℚ)⁻¹) = 1 := by
  let L : PowerSeries ℚ := mk fun n => if n = 0 then (0 : ℚ) else (n : ℚ)⁻¹
  have hL : HasSubst L := HasSubst.of_constantCoeff_zero' (by simp [L])
  have hDL : derivative ℚ L = mk 1 := by
    ext n
    simp only [L, coeff_derivative, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.cast_add, Nat.cast_one, Pi.one_apply]
    exact inv_mul_cancel₀ (by positivity)
  let E : PowerSeries ℚ := (exp ℚ).subst L
  have hDE : derivative ℚ E = E * mk 1 := by
    simp only [E, derivative_subst hL, derivative_exp, hDL]
  have hgeom : (1 - X : PowerSeries ℚ) * mk 1 = 1 :=
    (mul_comm _ _).trans (mk_one_mul_one_sub_eq_one ℚ)
  change (1 - X) * E = 1
  apply derivative.ext
  · rw [Derivation.leibniz, hDE]
    simp only [map_sub, derivative_one, derivative_X, zero_sub, smul_eq_mul]
    linear_combination E * hgeom
  · rw [map_mul]
    simp only [map_sub, map_one, constantCoeff_X, sub_zero, one_mul]
    change constantCoeff ((exp ℚ).subst L) = 1
    rw [← coeff_zero_eq_constantCoeff, coeff_subst' hL,
      finsum_eq_single _ 0 (fun d hd => by simp [L, hd])]
    simp

/-- `exp (log (1 + t)) = 1 + t` in `ℚ[[t]]`, where `log (1 + t) = ∑_{n ≥ 1} (-1)^{n-1} t^n / n`:
`F = exp (log (1 + t))` satisfies `(1 + t) F' = F` and `F(0) = 1`, and the recursion
`(n + 1) F_{n+1} + n F_n = F_n` for its coefficients forces `F = 1 + t`. -/
theorem exp_subst_log_eq_one_add_X : (exp ℚ).subst (log ℚ) = 1 + X := by
  have hlog : derivative ℚ (log ℚ) * (1 + X) = 1 := by
    rw [deriv_log, mul_add, mul_one]
    ext n
    cases n <;> simp [pow_succ]
  let f := (exp ℚ).subst (log ℚ)
  have hderiv : derivative ℚ f * (1 + X) = f := by
    dsimp [f]
    rw [derivative_subst HasSubst.log, derivative_exp, mul_assoc, hlog, mul_one]
  have hconst : constantCoeff f = 1 := by
    change MvPowerSeries.constantCoeff ((exp ℚ).subst (log ℚ)) = 1
    have hlog0 : MvPowerSeries.constantCoeff (log ℚ) = 0 := by
      rw [← constantCoeff_eq, constantCoeff_log]
    rw [constantCoeff_subst HasSubst.log]
    simp_rw [map_pow, hlog0]
    rw [finsum_eq_single _ 0]
    · simp
    · intro d hd
      simp [zero_pow hd]
  have hrec : derivative ℚ f + derivative ℚ f * X = f := by
    simpa [mul_add] using hderiv
  change f = 1 + X
  ext n
  induction n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using hconst
  | succ n ih =>
    have hn := congrArg (coeff n) hrec
    rcases n with _ | n
    · rw [map_add, coeff_derivative, coeff_zero_mul_X, add_zero] at hn
      simp only [zero_add, Nat.cast_zero, mul_one, coeff_zero_eq_constantCoeff_apply,
        hconst] at hn
      simp only [zero_add, map_add, coeff_one, one_ne_zero, ↓reduceIte, coeff_X, hn]
    · simp only [map_add, coeff_derivative, coeff_succ_mul_X] at hn
      rw [ih] at hn
      simp only [Nat.cast_add, Nat.cast_one, map_add, coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, coeff_X, Nat.add_eq_right, zero_add, ite_mul, one_mul, zero_mul,
        and_self, add_zero] at hn ⊢
      have hpos : (0 : ℚ) < n + 1 + 1 := by positivity
      rcases n with _ | n
      · norm_num at hn
        linarith
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero] at hn
        exact (mul_eq_zero.1 hn).resolve_right hpos.ne'

end OneVariable

open MvPowerSeries Finsupp Filter
open scoped MvPowerSeries.WithPiTopology

/-! ### The exponential of a substituted series -/

section Exp

variable {σ : Type*}

/-- A family of power series converges coefficientwise exactly when each of its coefficient
families converges. -/
theorem hasSum_iff_hasSum_coeff {ι R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ι → MvPowerSeries σ R} {S : MvPowerSeries σ R} :
    HasSum f S ↔ ∀ d, HasSum (fun i => coeff d (f i)) (coeff d S) := by
  simp only [HasSum, WithPiTopology.tendsto_iff_coeff_tendsto, map_sum]

/-- A family of power series each of whose coefficients is nonzero for finitely many indices only
is summable. -/
theorem summable_of_finite_coeff_ne_zero {ι R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ι → MvPowerSeries σ R} (hf : ∀ d, {i | coeff d (f i) ≠ 0}.Finite) : Summable f :=
  ⟨show MvPowerSeries σ R from fun d => ∑ i ∈ (hf d).toFinset, coeff d (f i),
    hasSum_iff_hasSum_coeff.2 fun d =>
      hasSum_sum_of_ne_finset_zero fun i hi => by simpa using hi⟩

/-- `exp (X₀ + X₁) = exp X₀ * exp X₁` in `ℚ[[X₀, X₁]]`: both sides have coefficient
`1 / (e₀! e₁!)` at `X₀^{e₀} X₁^{e₁}`. -/
theorem exp_subst_X_zero_add_X_one :
    (PowerSeries.exp ℚ).subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) =
      (PowerSeries.exp ℚ).subst (X 0 : MvPowerSeries (Fin 2) ℚ) *
        (PowerSeries.exp ℚ).subst (X 1 : MvPowerSeries (Fin 2) ℚ) := by
  ext e
  rw [PowerSeries.coeff_subst_X_zero_add_X_one, PowerSeries.coeff_subst_X_zero_subst_mul_X_one]
  simp only [PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]
  rw [← Nat.add_choose_mul_factorial_mul_factorial (e 0) (e 1)]
  have h : (((e 0 + e 1).choose (e 0)) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  push_cast
  rw [← Nat.choose_symm_add]
  field_simp

/-- `exp (a + b) = exp a * exp b` for series `a`, `b` with zero constant coefficient: substitute
`(a, b)` for `(X₀, X₁)` in `exp_subst_X_zero_add_X_one`. -/
theorem exp_subst_add_of_constantCoeff_eq_zero (a b : MvPowerSeries σ ℚ)
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (PowerSeries.exp ℚ).subst (a + b) =
      (PowerSeries.exp ℚ).subst a * (PowerSeries.exp ℚ).subst b := by
  have hab : HasSubst ![a, b] :=
    hasSubst_of_constantCoeff_zero fun i => by fin_cases i <;> simp [ha, hb]
  have key := congrArg (subst ![a, b]) exp_subst_X_zero_add_X_one
  rw [subst_mul hab] at key
  simp only [PowerSeries.subst] at key ⊢
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp)) hab,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp)) hab,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp)) hab] at key
  simpa [subst_add hab, subst_X hab] using key

/-- `exp (∑_{i ∈ s} f i) = ∏_{i ∈ s} exp (f i)` for series with zero constant coefficient. -/
theorem exp_subst_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ ℚ)
    (hf : ∀ i, constantCoeff (f i) = 0) :
    (PowerSeries.exp ℚ).subst (∑ i ∈ s, f i) = ∏ i ∈ s, (PowerSeries.exp ℚ).subst (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.subst_zero_eq_C_constantCoeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      exp_subst_add_of_constantCoeff_eq_zero _ _ (hf i) (by simp [map_sum, hf]), ih]

/-- The coefficient of a monomial `m` in `exp a` only depends on the coefficients of `a` at the
monomials dividing `m`. -/
theorem coeff_exp_subst_eq_of_coeff_eq {a b : MvPowerSeries σ ℚ} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) {m : σ →₀ ℕ} (h : ∀ e ≤ m, coeff e a = coeff e b) :
    coeff m ((PowerSeries.exp ℚ).subst a) = coeff m ((PowerSeries.exp ℚ).subst b) := by
  classical
  have hab : constantCoeff (a - b) = 0 := by simp [ha, hb]
  obtain ⟨g, hg⟩ : PowerSeries.X ∣ PowerSeries.exp ℚ - 1 :=
    PowerSeries.X_dvd_iff.2 (by simp)
  have hexp : (PowerSeries.exp ℚ).subst (a - b) = 1 + (a - b) * g.subst (a - b) := by
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero hab
    rw [← PowerSeries.coe_substAlgHom hs, eq_add_of_sub_eq hg, map_add, map_mul, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs, add_comm]
  rw [show a = b + (a - b) by ring, exp_subst_add_of_constantCoeff_eq_zero _ _ hb hab, hexp,
    mul_add, mul_one, map_add, add_eq_left, mul_left_comm, coeff_mul, Finset.sum_eq_zero]
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [map_sub, h p.1 (hp ▸ le_self_add), sub_self, zero_mul]

/-- If `∑ f = S` coefficientwise, every `f i` has zero constant coefficient and each coefficient
of `f i` is nonzero for finitely many `i` only, then `∏ exp (f i) = exp S`. -/
theorem hasProd_exp_subst_of_hasSum {ι : Type*} {f : ι → MvPowerSeries σ ℚ}
    {S : MvPowerSeries σ ℚ} (hf0 : ∀ i, constantCoeff (f i) = 0)
    (hfin : ∀ d, {i | coeff d (f i) ≠ 0}.Finite) (hS : HasSum f S) :
    HasProd (fun i => (PowerSeries.exp ℚ).subst (f i)) ((PowerSeries.exp ℚ).subst S) := by
  classical
  have hS' := hasSum_iff_hasSum_coeff.1 hS
  -- each coefficient of `S` is the finite sum of the corresponding coefficients
  have hcoeff : ∀ d, coeff d S = ∑ i ∈ (hfin d).toFinset, coeff d (f i) := fun d =>
    (hS' d).unique (hasSum_sum_of_ne_finset_zero fun i hi => by simpa using hi)
  have hS0 : constantCoeff S = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hcoeff]
    exact Finset.sum_eq_zero fun i _ => by rw [coeff_zero_eq_constantCoeff_apply, hf0]
  simp only [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro m
  refine tendsto_atTop_of_eventually_const (i₀ := (Finset.Iic m).biUnion fun e =>
    (hfin e).toFinset) fun F hF => ?_
  rw [← exp_subst_sum F f hf0]
  refine coeff_exp_subst_eq_of_coeff_eq (by simp [map_sum, hf0]) hS0 fun e he => ?_
  rw [map_sum, hcoeff]
  refine (Finset.sum_subset (fun i hi => hF ?_) fun i _ hi => by simpa using hi).symm
  exact Finset.mem_biUnion.2 ⟨e, Finset.mem_Iic.2 he, hi⟩

/-- Substituting `w` (with zero constant coefficient) into `∑_{n ≥ 0} c_n t^{n+1}` gives the
coefficientwise sum `∑_{n ≥ 0} c_n w^{n+1}`. -/
theorem hasSum_smul_pow_subst (c : ℕ → ℚ) {w : MvPowerSeries σ ℚ} (hw : constantCoeff w = 0) :
    HasSum (fun n => c n • w ^ (n + 1))
      ((PowerSeries.mk fun n => if n = 0 then 0 else c (n - 1)).subst w) := by
  refine hasSum_iff_hasSum_coeff.2 fun d => ?_
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hw
  set φ : ℕ → ℚ := fun k =>
    PowerSeries.coeff k (PowerSeries.mk fun n => if n = 0 then 0 else c (n - 1)) • coeff d (w ^ k)
  have hφ : HasSum φ (∑ᶠ k, φ k) := by
    have hfin := PowerSeries.coeff_subst_finite hs
      (PowerSeries.mk fun n => if n = 0 then 0 else c (n - 1)) d
    rw [finsum_eq_sum φ hfin]
    exact hasSum_sum_of_ne_finset_zero fun k hk =>
      Function.notMem_support.1 fun h => hk (hfin.mem_toFinset.2 h)
  rw [PowerSeries.coeff_subst hs]
  simpa [φ] using (hasSum_nat_add_iff' (f := φ) 1).2 hφ

end Exp

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset PowerSeries

/-- Specializing the coefficients commutes with the exponential (proof of Corollary 5.5.9,
p. 52): for a `ℚ`-algebra map `φ : K → L` and `G` with `G(0) = 0`, `φ_* (exp G) = exp (φ_* G)`. -/
@[enumerative_combinatorics "lem_5_5_p52_map_exp"]
theorem map_exp_subst {K L : Type*} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]
    (φ : K →ₐ[ℚ] L) {G : PowerSeries K} (hG : constantCoeff G = 0) :
    PowerSeries.map (φ : K →+* L) ((PowerSeries.exp K).subst G) =
      (PowerSeries.exp L).subst (PowerSeries.map (φ : K →+* L) G) := by
  have h := map_subst (HasSubst.of_constantCoeff_zero' hG) (h := (φ : K →+* L)) (exp K)
  rw [map_exp] at h
  exact h

/-- Substituting into the constant series `1` gives `1`. -/
theorem subst_one_eq_one {R : Type*} [CommRing R] {a : PowerSeries R} (ha : HasSubst a) :
    (1 : PowerSeries R).subst a = 1 := by
  rw [← coe_substAlgHom ha, map_one]

/-- `exp 0 = 1`. -/
theorem exp_subst_zero {K : Type*} [CommRing K] [Algebra ℚ K] :
    (exp K).subst (0 : PowerSeries K) = 1 :=
  exp_subst_eq_of_derivative_mul_eq 1 0 (by simp) (by simp) (by simp)

/-- `(1 - x)^{-1/2}` squared, times `1 - x`, is `1`. -/
theorem binomialPow_neg_half_neg_X_sq_mul_one_sub_X :
    binomialPow (-1 / 2 : ℚ) (-X : PowerSeries ℚ) * binomialPow (-1 / 2 : ℚ) (-X) * (1 - X) =
      1 := by
  have h0 : constantCoeff (-X : PowerSeries ℚ) = 0 := by simp
  have hs : HasSubst (-X : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero' h0
  have h1 : binomialPow (1 : ℚ) (-X : PowerSeries ℚ) = 1 - X := by
    rw [binomialPow, show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, binomialSeries_nat, pow_one,
      subst_add hs, subst_X hs, subst_one_eq_one hs, sub_eq_add_neg]
  rw [← binomialPow_add _ h0, ← h1, ← binomialPow_add _ h0]
  norm_num
  rw [binomialPow, binomialSeries_zero, subst_one_eq_one hs]

/-- The series `∑_{n ≥ 1} xⁿ / n` has derivative `∑_{n ≥ 0} xⁿ`. -/
theorem derivative_cycleSeries_one :
    d⁄dX ℚ (cycleSeries fun _ => (1 : ℚ)) = PowerSeries.mk 1 := by
  ext n
  rw [coeff_derivative, cycleSeries, coeff_mk, coeff_mk]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_one, Pi.one_apply]
  push_cast
  have : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

/-- `exp (∑_{n ≥ 1} xⁿ / n) · (1 - x) = 1`. -/
theorem exp_subst_cycleSeries_one_mul_one_sub_X :
    (exp ℚ).subst (cycleSeries fun _ => (1 : ℚ)) * (1 - X) = 1 := by
  have hL : constantCoeff (cycleSeries fun _ => (1 : ℚ)) = 0 := by
    simp [cycleSeries, ← coeff_zero_eq_constantCoeff_apply]
  have hL' : constantCoeff (-cycleSeries fun _ => (1 : ℚ)) = 0 := by simp [hL]
  have hneg : (exp ℚ).subst (-cycleSeries fun _ => (1 : ℚ)) = 1 - X := by
    refine exp_subst_eq_of_derivative_mul_eq _ _ (by simp) hL' ?_
    rw [map_neg, derivative_cycleSeries_one, neg_mul, mk_one_mul_one_sub_eq_one]
    simp
  rw [← hneg, exp_subst_mul_exp_subst_eq_exp_subst_add hL hL', add_neg_cancel, exp_subst_zero]

/-- Two power series over `ℚ` with constant term `1` and equal squares are equal. -/
theorem eq_of_mul_self_eq_of_constantCoeff_eq_one {A B : PowerSeries ℚ}
    (hA : constantCoeff A = 1) (hB : constantCoeff B = 1) (h : A * A = B * B) : A = B := by
  have hsum : A + B ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    rw [map_add, hA, hB, map_zero] at this
    norm_num at this
  have hprod : (A - B) * (A + B) = 0 := by
    rw [mul_comm, ← mul_self_sub_mul_self, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum)

/-- In `ℚ[[x]]`, `(1 - x)^{-1/2} e^{cx} = exp(cx + ½ ∑_{n ≥ 1} xⁿ / n)` (p. 53). -/
@[enumerative_combinatorics "lem_5_5_p53_binom_exp"]
theorem binomialPow_neg_X_mul_rescale_exp (c : ℚ) :
    binomialPow (-1 / 2 : ℚ) (-X : PowerSeries ℚ) * rescale c (exp ℚ) =
      (exp ℚ).subst (c • X + (1 / 2 : ℚ) • cycleSeries fun _ => (1 : ℚ)) := by
  have hL : constantCoeff (cycleSeries fun _ => (1 : ℚ)) = 0 := by
    simp [cycleSeries, ← coeff_zero_eq_constantCoeff_apply]
  have hhalf : constantCoeff ((1 / 2 : ℚ) • cycleSeries fun _ => (1 : ℚ)) = 0 := by
    simp [hL]
  have hcX : constantCoeff (c • X : PowerSeries ℚ) = 0 := by simp
  have hB : binomialPow (-1 / 2 : ℚ) (-X : PowerSeries ℚ) =
      (exp ℚ).subst ((1 / 2 : ℚ) • cycleSeries fun _ => (1 : ℚ)) := by
    refine eq_of_mul_self_eq_of_constantCoeff_eq_one ?_ (constantCoeff_exp_subst _ hhalf) ?_
    · have h0 : constantCoeff (-X : PowerSeries ℚ) = 0 := by simp
      have h := constantCoeff_subst (R := ℚ) (HasSubst.of_constantCoeff_zero' h0)
        (binomialSeries ℚ (-1 / 2 : ℚ))
      change constantCoeff (binomialPow (-1 / 2 : ℚ) (-X : PowerSeries ℚ)) = _ at h
      rw [h, finsum_eq_single _ 0]
      · simp
      · intro d hd
        change coeff d (binomialSeries ℚ (-1 / 2 : ℚ)) • constantCoeff ((-X : PowerSeries ℚ) ^ d)
          = 0
        simp [map_pow, h0, zero_pow hd]
    · refine mul_right_cancel₀ (b := (1 - X : PowerSeries ℚ)) ?_ ?_
      · intro h
        have := congrArg constantCoeff h
        simp at this
      · rw [binomialPow_neg_half_neg_X_sq_mul_one_sub_X,
          exp_subst_mul_exp_subst_eq_exp_subst_add hhalf hhalf, ← add_smul]
        norm_num
        exact exp_subst_cycleSeries_one_mul_one_sub_X.symm
  rw [hB, rescale_eq_subst, ← exp_subst_mul_exp_subst_eq_exp_subst_add hcX hhalf, mul_comm]

end EnumerativeCombinatorics
