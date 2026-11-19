/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Specializing generating functions along a level

Let `E ⊆ ℕ^ι` be a submonoid and `a ∈ ℤ^ι`, with levels `L(α) = ∑ᵢ aᵢ αᵢ`, such that every level
set `{α ∈ E : L(α) = r}`, `r ∈ ℕ`, is finite and `L(β) > 0` for `0 ≠ β ∈ E`. A power series `F`
whose support lies in `E` then specializes to the one-variable series
`∑_r (∑_{α ∈ E, L(α) = r} [x^α] F) λ^r`, and this specialization is compatible with multiplication
by polynomials supported in `E`; on such a polynomial it is the substitution `xᵢ ↦ λ^{aᵢ}`.
Applied to a presentation `F · D₀ = N₀` of `F = G(x)`, `G ⊆ E`, this computes the level series
`∑_r #{α ∈ G : L(α) = r} λ^r` as the rational function `N(λ^a) / D(λ^a)` (Stanley,
*Enumerative Combinatorics* Vol. 1, Lemma 4.5.17, p. 559).

## Main definitions

* `levelSpecSeries`: the specialization of a power series supported in `E` along the level `L`.
* `levelSpecPoly`: the specialization of a polynomial supported in `E`, as a polynomial in `λ`.

## Main results

* `pos_level_of_levelCount_pos`: under the hypotheses of Lemma 4.5.17, `L(β) > 0` for
  `0 ≠ β ∈ E`.
* `exists_levelSpec_presentation`: the level series of `G ⊆ E` is `N(λ^a) / D(λ^a)` for every
  presentation `(N, D)` of `G(x)` with `D(λ^a) ≠ 0`.
* `specRat_eq_levelSpecPoly`: on a polynomial supported in `E`, `xᵢ ↦ λ^{aᵢ}` gives a polynomial
  in `λ`.
* `cfDenom_levelSpec_supp_and_constantCoeff`: `D(x) = ∏_{β ∈ CF(E)} (1 - x^β)` is supported in
  `E` and has constant term `1`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Polynomial Finsupp

variable {ι : Type*} [Fintype ι]

/-- The specialization `∑_r (∑_{α ∈ E, L(α) = r} [x^α] F) λ^r` of a power series `F` along the
level `L(α) = ∑ᵢ aᵢ αᵢ`, for a set `E` with finite level sets. -/
noncomputable def levelSpecSeries (E : Set (ι → ℕ)) (a : ι → ℤ)
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ E ∧ ∑ i, a i * (α i : ℤ) = r}.Finite) :
    MvPowerSeries ι ℤ →+ PowerSeries ℤ where
  toFun F := PowerSeries.mk fun r =>
    ∑ α ∈ (hfin r).toFinset, MvPowerSeries.coeff (equivFunOnFinite.symm α) F
  map_zero' := by ext; simp
  map_add' F G := by ext; simp [Finset.sum_add_distrib]

/-- The specialization `xᵢ ↦ λ^{aᵢ}` of a polynomial, as a polynomial in `λ` (meaningful for a
polynomial whose monomials have nonnegative levels). -/
noncomputable def levelSpecPoly (a : ι → ℤ) (p : MvPolynomial ι ℤ) : ℤ[X] :=
  ∑ d ∈ p.support, C (p.coeff d) * X ^ (∑ i, a i * (d i : ℤ)).toNat

/-- The coefficient of `λ^r` in `levelSpecSeries E a hfin F` is the sum of the coefficients of
`F` at the exponents `α ∈ E` of level `r`. -/
theorem coeff_levelSpecSeries (E : Set (ι → ℕ)) (a : ι → ℤ)
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ E ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (F : MvPowerSeries ι ℤ) (r : ℕ) :
    PowerSeries.coeff r (levelSpecSeries E a hfin F) =
      ∑ α ∈ (hfin r).toFinset, MvPowerSeries.coeff (equivFunOnFinite.symm α) F := by
  simp [levelSpecSeries]

omit [Fintype ι] in
/-- A product of power series supported in a submonoid `E` is supported in `E`. -/
theorem levelSpec_mul_supp {E : AddSubmonoid (ι → ℕ)} {F G : MvPowerSeries ι ℤ}
    (hF : ∀ d, MvPowerSeries.coeff d F ≠ 0 → ⇑d ∈ E)
    (hG : ∀ d, MvPowerSeries.coeff d G ≠ 0 → ⇑d ∈ E) :
    ∀ d, MvPowerSeries.coeff d (F * G) ≠ 0 → ⇑d ∈ E := by
  classical
  intro d hd
  rw [MvPowerSeries.coeff_mul] at hd
  obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, Finsupp.coe_add]
  exact E.add_mem (hF _ (left_ne_zero_of_mul hp0)) (hG _ (right_ne_zero_of_mul hp0))

/-- Multiplying by a monomial `c x^β` with `β ∈ E` multiplies the specialization by
`c λ^{L(β)}`. -/
theorem levelSpecSeries_mul_monomial {E : AddSubmonoid (ι → ℕ)} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ E ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hnn : ∀ α ∈ E, 0 ≤ ∑ i, a i * (α i : ℤ)) {F : MvPowerSeries ι ℤ}
    (hF : ∀ d, MvPowerSeries.coeff d F ≠ 0 → ⇑d ∈ E) {β : ι →₀ ℕ} (hβ : ⇑β ∈ E) (c : ℤ) :
    levelSpecSeries E a hfin (F * MvPowerSeries.monomial β c) =
      levelSpecSeries E a hfin F *
        (PowerSeries.C c * PowerSeries.X ^ (∑ i, a i * (β i : ℤ)).toNat) := by
  classical
  set n := (∑ i, a i * (β i : ℤ)).toNat with hn
  have hLβ : ∑ i, a i * (β i : ℤ) = n := (Int.toNat_of_nonneg (hnn _ hβ)).symm
  -- the level of `δ - β` when the `δ`-term is nonzero
  have key : ∀ δ : ι → ℕ, β ≤ equivFunOnFinite.symm δ →
      MvPowerSeries.coeff (equivFunOnFinite.symm δ - β) F ≠ 0 →
      (δ - ⇑β) ∈ E ∧ ∑ i, a i * ((δ - ⇑β) i : ℤ) + n = ∑ i, a i * (δ i : ℤ) := by
    intro δ hle hne
    have hcoe : ⇑(equivFunOnFinite.symm δ - β) = δ - ⇑β := by
      ext i
      simp
    refine ⟨hcoe ▸ hF _ hne, ?_⟩
    rw [← hLβ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : β i ≤ δ i := by simpa using hle i
    simp only [Pi.sub_apply, Nat.cast_sub hi]
    ring
  ext r
  rw [coeff_levelSpecSeries, ← mul_assoc, mul_comm _ (PowerSeries.C c), mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  simp_rw [MvPowerSeries.coeff_mul_monomial]
  split_ifs with hnr
  · rw [coeff_levelSpecSeries, Finset.mul_sum]
    symm
    refine Finset.sum_bij_ne_zero (fun α _ _ => α + ⇑β) ?_ ?_ ?_ ?_
    · intro α hα _
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hα ⊢
      refine ⟨E.add_mem hα.1 hβ, ?_⟩
      simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib, hα.2, hLβ]
      push_cast [hnr]
      ring
    · intro α _ _ α' _ _ h
      exact add_right_cancel h
    · intro δ hδ hne
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hδ
      split_ifs at hne with hle
      swap
      · exact absurd rfl hne
      obtain ⟨hmem, hL⟩ := key δ hle (left_ne_zero_of_mul hne)
      refine ⟨δ - ⇑β, ?_, ?_, ?_⟩
      · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨hmem, ?_⟩
        push_cast [hnr]
        linarith [hδ.2]
      · have hcoe : equivFunOnFinite.symm (δ - ⇑β) = equivFunOnFinite.symm δ - β := by
          ext i; simp
        rw [hcoe, mul_comm]
        simpa using hne
      · ext i
        have hi : β i ≤ δ i := by simpa using hle i
        simp [Nat.sub_add_cancel hi]
    · intro α _ _
      have hcoe : equivFunOnFinite.symm (α + ⇑β) = equivFunOnFinite.symm α + β := by
        ext i; simp
      rw [hcoe, if_pos le_add_self, add_tsub_cancel_right, mul_comm]
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun δ hδ => ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hδ
    split_ifs with hle
    · by_contra hne
      obtain ⟨hmem, hL⟩ := key δ hle (left_ne_zero_of_mul hne)
      have := hnn _ hmem
      have : (r : ℤ) < n := by exact_mod_cast not_le.mp hnr
      linarith [hδ.2]
    · rfl

/-- Multiplying by a polynomial `p` supported in `E` multiplies the specialization by the
specialization of `p`. -/
theorem levelSpecSeries_mul_coe {E : AddSubmonoid (ι → ℕ)} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ E ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hnn : ∀ α ∈ E, 0 ≤ ∑ i, a i * (α i : ℤ)) {F : MvPowerSeries ι ℤ}
    (hF : ∀ d, MvPowerSeries.coeff d F ≠ 0 → ⇑d ∈ E) {p : MvPolynomial ι ℤ}
    (hp : ∀ d ∈ p.support, ⇑d ∈ E) :
    levelSpecSeries E a hfin (F * (p : MvPowerSeries ι ℤ)) =
      levelSpecSeries E a hfin F * (levelSpecPoly a p : PowerSeries ℤ) := by
  conv_lhs => rw [p.as_sum]
  rw [levelSpecPoly, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, Finset.mul_sum,
    map_sum, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial,
    levelSpecSeries_mul_monomial hfin hnn hF (hp d hd), Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]

/-- The specialization of `1` is `1`. -/
theorem levelSpecSeries_one {E : AddSubmonoid (ι → ℕ)} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ E ∧ ∑ i, a i * (α i : ℤ) = r}.Finite) :
    levelSpecSeries E a hfin 1 = 1 := by
  classical
  ext r
  rw [coeff_levelSpecSeries, PowerSeries.coeff_one]
  have h0 : ∀ α : ι → ℕ, (equivFunOnFinite.symm α = 0) ↔ α = 0 := fun α => by
    simp [← Finsupp.coe_eq_zero]
  simp_rw [MvPowerSeries.coeff_one, h0]
  rw [Finset.sum_ite_eq']
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Pi.zero_apply, Nat.cast_zero, mul_zero,
    Finset.sum_const_zero]
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, if_false]
    rw [if_neg]
    exact fun h => hr (by exact_mod_cast h.2.symm)

/-- On a polynomial supported in `E`, the specialization is `levelSpecPoly`. -/
theorem levelSpecSeries_coe {E : AddSubmonoid (ι → ℕ)} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ E ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hnn : ∀ α ∈ E, 0 ≤ ∑ i, a i * (α i : ℤ)) {p : MvPolynomial ι ℤ}
    (hp : ∀ d ∈ p.support, ⇑d ∈ E) :
    levelSpecSeries E a hfin (p : MvPowerSeries ι ℤ) = (levelSpecPoly a p : PowerSeries ℤ) := by
  classical
  have h1 : ∀ d, MvPowerSeries.coeff d (1 : MvPowerSeries ι ℤ) ≠ 0 → ⇑d ∈ E := by
    intro d hd
    obtain rfl : d = 0 := by simpa [MvPowerSeries.coeff_one] using hd
    simp
  rw [← one_mul (p : MvPowerSeries ι ℤ), levelSpecSeries_mul_coe hfin hnn h1 hp,
    levelSpecSeries_one, one_mul]

/-- `x^β ↦ λ^{L(β)}` under the specialization `xᵢ ↦ λ^{aᵢ}`. -/
theorem specRat_monomial_levelSpec (a : ι → ℤ) (d : ι →₀ ℕ) (c : ℤ) :
    specRat a (MvPolynomial.monomial d c) =
      (c : RatFunc ℚ) * RatFunc.X ^ (∑ i, a i * (d i : ℤ)) := by
  classical
  rw [specRat, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    eq_intCast]
  congr 1
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ RatFunc.X_ne_zero,
      ← zpow_natCast, ← zpow_mul]

/-- On a polynomial supported in `E` (all of whose monomials have nonnegative level), the
specialization `xᵢ ↦ λ^{aᵢ}` is the polynomial `levelSpecPoly a p`. -/
theorem specRat_eq_levelSpecPoly {E : AddSubmonoid (ι → ℕ)} {a : ι → ℤ}
    (hnn : ∀ α ∈ E, 0 ≤ ∑ i, a i * (α i : ℤ)) {p : MvPolynomial ι ℤ}
    (hp : ∀ d ∈ p.support, ⇑d ∈ E) :
    specRat a p = algebraMap ℚ[X] (RatFunc ℚ) ((levelSpecPoly a p).map (Int.castRingHom ℚ)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, levelSpecPoly, Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := Int.toNat_of_nonneg (hnn _ (hp d hd))
  rw [specRat_monomial_levelSpec]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
    map_pow, RatFunc.algebraMap_X]
  rw [← zpow_natCast, h]
  congr 1
  rw [RatFunc.algebraMap_C]
  simp

/-- If `L(β) > 0` for `0 ≠ β ∈ E`, the constant term of `levelSpecPoly a p` is that of `p`. -/
theorem coeff_zero_levelSpecPoly {E : AddSubmonoid (ι → ℕ)} {a : ι → ℤ}
    (hpos : ∀ β ∈ E, β ≠ 0 → 0 < ∑ i, a i * (β i : ℤ)) {p : MvPolynomial ι ℤ}
    (hp : ∀ d ∈ p.support, ⇑d ∈ E) :
    (levelSpecPoly a p).coeff 0 = p.coeff 0 := by
  classical
  rw [levelSpecPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  have h : ∀ d ∈ p.support,
      (if 0 = (∑ i, a i * (d i : ℤ)).toNat then p.coeff d else 0) =
        if d = 0 then p.coeff d else 0 := by
    intro d hd
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hlt := hpos _ (hp d hd) (fun h => hd0 (by ext i; simpa using congrFun h i))
      rw [if_neg hd0, if_neg]
      omega
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with h0
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h0).symm

/-- The specialization of the generating function of `G ⊆ E` is the level series of `G`. -/
theorem levelSpecSeries_setGF {E : AddSubmonoid (ι → ℕ)} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ E ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    {G : Set (ι → ℕ)} (hG : G ⊆ E) :
    levelSpecSeries E a hfin (setGF G) =
      PowerSeries.mk fun r : ℕ => ({α : ι → ℕ | α ∈ G ∧ ∑ i, a i * (α i : ℤ) = r}.ncard : ℤ) := by
  classical
  ext r
  rw [coeff_levelSpecSeries, PowerSeries.coeff_mk]
  have hset : {α : ι → ℕ | α ∈ G ∧ ∑ i, a i * (α i : ℤ) = r} =
      ↑((hfin r).toFinset.filter (· ∈ G)) := by
    ext α
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨⟨hG h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  change (if ⇑(equivFunOnFinite.symm α) ∈ G then 1 else 0) = _
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  by_cases h : α ∈ G <;> simp [h]

/-- Lemma 4.5.17, Step 1: if the level set `{α ∈ E : L(α) = 0}` is finite and some level `r > 0`
is attained in `E`, then `L(β) > 0` for every `0 ≠ β ∈ E`. -/
theorem pos_level_of_levelCount_pos {E : AddSubmonoid (ι → ℕ)} {a : ι → ℤ}
    (hfin0 : {α : ι → ℕ | α ∈ E ∧ ∑ i, a i * (α i : ℤ) = 0}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < {α : ι → ℕ | α ∈ E ∧ ∑ i, a i * (α i : ℤ) = r}.ncard) :
    ∀ β ∈ E, β ≠ 0 → 0 < ∑ i, a i * (β i : ℤ) := by
  obtain ⟨r₀, hr₀, hcard⟩ := hpos
  obtain ⟨α, hαE, hαL⟩ := Set.nonempty_of_ncard_ne_zero hcard.ne'
  intro β hβE hβ0
  by_contra hs
  push Not at hs
  set s := ∑ i, a i * (β i : ℤ) with hs_def
  set γ : ι → ℕ := (-s).toNat • α + r₀ • β with hγ
  have hγE : γ ∈ E := E.add_mem (E.nsmul_mem hαE _) (E.nsmul_mem hβE _)
  have hγL : ∑ i, a i * (γ i : ℤ) = 0 := by
    have h1 : ((-s).toNat : ℤ) = -s := Int.toNat_of_nonneg (by linarith)
    have : ∑ i, a i * (γ i : ℤ) =
        ((-s).toNat : ℤ) * ∑ i, a i * (α i : ℤ) + (r₀ : ℤ) * s := by
      rw [hs_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
      ring
    rw [this, hαL, h1]
    ring
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := Function.ne_iff.mp hβ0
  have hγj : 0 < γ j := by
    simp only [hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : 0 < r₀ * β j := Nat.mul_pos hr₀ (Nat.pos_of_ne_zero hj)
    omega
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => t • γ) ?_ ?_ hfin0
  · intro t t' h
    have := congrFun h j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact Nat.eq_of_mul_eq_mul_right hγj this
  · intro t
    refine ⟨E.nsmul_mem hγE t, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    have : ∑ i, a i * ((t : ℤ) * (γ i : ℤ)) = (t : ℤ) * ∑ i, a i * (γ i : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hγL, mul_zero]

omit [Fintype ι] in
/-- A product of polynomials supported in a submonoid `E` is supported in `E`. -/
theorem levelSpec_poly_mul_supp {E : AddSubmonoid (ι → ℕ)} {p q : MvPolynomial ι ℤ}
    (hp : ∀ d ∈ p.support, ⇑d ∈ E) (hq : ∀ d ∈ q.support, ⇑d ∈ E) :
    ∀ d ∈ (p * q).support, ⇑d ∈ E := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hd)
  rw [Finsupp.coe_add]
  exact E.add_mem (hp x hx) (hq y hy)

/-- For a submonoid `E` with finitely many completely fundamental elements, the denominator
`D(x) = ∏_{β ∈ CF(E)} (1 - x^β)` is supported in `E` and has constant term `1`. -/
theorem cfDenom_levelSpec_supp_and_constantCoeff {E : AddSubmonoid (ι → ℕ)}
    (hfinite : (cfSet (E : Set (ι → ℕ))).Finite) :
    (∀ d ∈ (cfDenom (E : Set (ι → ℕ))).support, ⇑d ∈ E) ∧
      MvPolynomial.constantCoeff (cfDenom (E : Set (ι → ℕ))) = 1 := by
  classical
  rw [cfDenom, finprod_mem_eq_finite_toFinset_prod _ hfinite]
  refine ⟨?_, ?_⟩
  · refine Finset.prod_induction _ (fun q : MvPolynomial ι ℤ => ∀ d ∈ q.support, ⇑d ∈ E)
      (fun p q hp hq => levelSpec_poly_mul_supp hp hq) ?_ ?_
    · intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h
      · rw [← h, Finsupp.coe_zero]; exact E.zero_mem
      · exact absurd rfl hd
    · intro β hβ d hd
      rw [Set.Finite.mem_toFinset] at hβ
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_one, monoVec,
        MvPolynomial.coeff_monomial] at hd
      by_cases h0 : 0 = d
      · rw [← h0, Finsupp.coe_zero]; exact E.zero_mem
      · rw [if_neg h0] at hd
        split_ifs at hd with h1
        · rw [← h1, Finsupp.coe_equivFunOnFinite_symm]; exact hβ.1
        · exact absurd (sub_zero (0 : ℤ)) hd
  · rw [map_prod]
    refine Finset.prod_eq_one fun β hβ => ?_
    rw [Set.Finite.mem_toFinset] at hβ
    have hne : equivFunOnFinite.symm β ≠ 0 := fun h =>
      hβ.2.1 (by funext i; simpa using DFunLike.congr_fun h i)
    rw [map_sub, map_one, monoVec, MvPolynomial.constantCoeff_monomial, if_neg hne, sub_zero]

/-- A polynomial with constant term `1` stays nonzero in `ℚ(λ)`. -/
theorem algebraMap_map_ne_zero_of_coeff_zero_levelSpec {Q : ℤ[X]} (hQ : Q.coeff 0 = 1) :
    algebraMap ℚ[X] (RatFunc ℚ) (Q.map (Int.castRingHom ℚ)) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))]
  intro h
  have := congrArg (Polynomial.coeff · 0) h
  simp [Polynomial.coeff_map, hQ] at this

/-- Lemma 4.5.17 (i) for a subset `G ⊆ E`: if `L(β) > 0` for `0 ≠ β ∈ E`, the level sets of `E`
are finite, and `G(x)` has a presentation `(N₀, D₀)` with `D₀` supported in `E`, then for every
presentation `(N, D)` of `G(x)` with `D(λ^a) ≠ 0`, the level series `∑_r #{α ∈ G : L(α) = r} λ^r`
is the expansion of `N(λ^a) / D(λ^a)`. -/
theorem exists_levelSpec_presentation {E : AddSubmonoid (ι → ℕ)} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ E ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hpos : ∀ β ∈ E, β ≠ 0 → 0 < ∑ i, a i * (β i : ℤ)) {G : Set (ι → ℕ)} (hG : G ⊆ E)
    {N₀ D₀ : MvPolynomial ι ℤ} (h₀ : IsPresentation (setGF G) N₀ D₀)
    (hD₀ : ∀ d ∈ D₀.support, ⇑d ∈ E) {N D : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF G) N D) (hD : specRat a D ≠ 0) :
    ∃ P Q : ℤ[X], Q.coeff 0 = 1 ∧
      PowerSeries.mk (fun r : ℕ =>
          ({α : ι → ℕ | α ∈ G ∧ ∑ i, a i * (α i : ℤ) = r}.ncard : ℤ)) *
          (Q : PowerSeries ℤ) = (P : PowerSeries ℤ) ∧
      algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) /
          algebraMap ℚ[X] (RatFunc ℚ) (Q.map (Int.castRingHom ℚ)) =
        specRat a N / specRat a D := by
  classical
  have hnn : ∀ α ∈ E, 0 ≤ ∑ i, a i * (α i : ℤ) := fun α hα => by
    by_cases h0 : α = 0
    · simp [h0]
    · exact (hpos α hα h0).le
  have hGs : ∀ d, MvPowerSeries.coeff d (setGF G) ≠ 0 → ⇑d ∈ E := by
    intro d hd
    change (if ⇑d ∈ G then (1 : ℤ) else 0) ≠ 0 at hd
    split_ifs at hd with h'
    · exact hG h'
    · exact absurd rfl hd
  have hD₀s : ∀ d, MvPowerSeries.coeff d (D₀ : MvPowerSeries ι ℤ) ≠ 0 → ⇑d ∈ E := fun d hd =>
    hD₀ d (by rwa [MvPolynomial.coeff_coe, ← MvPolynomial.mem_support_iff] at hd)
  have hN₀ : ∀ d ∈ N₀.support, ⇑d ∈ E := by
    intro d hd
    refine levelSpec_mul_supp hGs hD₀s d ?_
    rwa [h₀.2, MvPolynomial.coeff_coe, ← MvPolynomial.mem_support_iff]
  have hQ : (levelSpecPoly a D₀).coeff 0 = 1 := by
    rw [coeff_zero_levelSpecPoly hpos hD₀, ← MvPolynomial.constantCoeff_eq, h₀.1]
  refine ⟨levelSpecPoly a N₀, levelSpecPoly a D₀, hQ, ?_, ?_⟩
  · rw [← levelSpecSeries_setGF hfin hG, ← levelSpecSeries_mul_coe hfin hnn hGs hD₀, h₀.2,
      levelSpecSeries_coe hfin hnn hN₀]
  · rw [← specRat_eq_levelSpecPoly hnn hN₀, ← specRat_eq_levelSpecPoly hnn hD₀,
      div_eq_div_iff (by
        rw [specRat_eq_levelSpecPoly hnn hD₀]
        exact algebraMap_map_ne_zero_of_coeff_zero_levelSpec hQ) hD]
    have hmul : N * D₀ = N₀ * D := by
      rw [← MvPolynomial.coe_inj, MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← h.2, ← h₀.2]
      ring
    have := congrArg (specRat a) hmul
    rw [map_mul, map_mul] at this
    rw [← this]

end EnumerativeCombinatorics
