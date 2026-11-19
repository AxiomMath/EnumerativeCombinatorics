/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# The denominator `D(x)` in lowest terms

## Weights of exponents of a product of polynomials

For an additive weight `ℓ : ℕ^σ → ℤ` and nonzero polynomials `A, B` over a domain, the largest
weight of an exponent of `A * B` is the sum of the largest weights of the exponents of `A` and of
`B`. This is the tool behind the irreducibility of `1 - x^γ` for a primitive `γ ∈ ℕ^ι`
(Stanley, *Enumerative Combinatorics* Vol. 1, p. 556): every exponent of a factor of `1 - x^γ`
has weight `0` for every weight vanishing at `γ`, hence is a multiple of `γ`.

### Main results

* `exists_mem_support_mul_eq_sup'_add_sup'`: the largest weight of an exponent of `A * B` is the
  sum of those of `A` and `B`.
* `weight_eq_zero_of_mem_support_of_mul_eq`: if every exponent of `A * B` has weight `0` and both
  factors have a nonzero constant term, then every exponent of `A` has weight `0`.
* `dvd_of_mul_eq_mul_of_forall_ne_smul`: if `γ` is not a proper multiple of an integer vector and
  `γⱼ e = eⱼ γ`, then `γⱼ ∣ eⱼ`.

## The denominator `D(x)` in lowest terms

The argument of Stanley, *Enumerative Combinatorics* Vol. 1, Theorem 4.5.11 (p. 556), that the
denominator `D(x) = ∏_{β ∈ CF(E)} (1 - x^β)` of a presentation of `E(x)` (or of `Ē(x)`) divides
the denominator of every presentation.

Let `γ ∈ CF(E)` and suppose `1 - x^γ` does not divide `D'`, where `G(x) D' = N'`. Cancelling the
prime `1 - x^γ` from `G(x) D = N` gives `G(x) D₁ = N₁` with `D₁ = ∏_{β ≠ γ} (1 - x^β)`. Every
`β ∈ CF(E)` other than `γ` has a coordinate outside `supp γ`, so for the weight
`ℓ(e) = ∑_{i ∉ supp γ} eᵢ` every nonconstant exponent of `D₁` has positive weight. Then `G(x)`
has only finitely many nonzero coefficients of each bounded weight, which fails as soon as `G`
contains a ray `δ + ℕγ` (all of whose points have weight `ℓ(δ)`).

### Main results

* `finite_setOf_coeff_ne_zero_weight_lt_of_mul_eq`: if `F D = N` with `D` of constant term `1`
  whose nonconstant exponents have positive weight, then `F` has finitely many nonzero
  coefficients of weight `< j`.
* `ne_smul_of_mem_cfSet_solMonoid`: an element of `CF(E)` is not `n β'` with `n > 1`.
* `eq_of_mem_cfSet_solMonoid_of_forall_eq_zero`: two elements `β, γ` of `CF(E)` with
  `supp β ⊆ supp γ` are equal.
* `cfDenom_dvd_of_isPresentation_of_add_smul_mem`: the divisibility `D ∣ D'` for any set `G` having
  a presentation with denominator `D` and containing a ray `δ + ℕγ` for each `γ ∈ CF(E)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial

section Weights

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- For an additive weight `ℓ` and nonzero polynomials `A, B` over a domain, some exponent of
`A * B` has weight `max ℓ(supp A) + max ℓ(supp B)`. -/
theorem exists_mem_support_mul_eq_sup'_add_sup' (ℓ : (σ →₀ ℕ) →+ ℤ) {A B : MvPolynomial σ R}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ e ∈ (A * B).support, ℓ e = A.support.sup' (support_nonempty.2 hA) ℓ +
      B.support.sup' (support_nonempty.2 hB) ℓ := by
  classical
  set MA := A.support.sup' (support_nonempty.2 hA) ℓ
  set MB := B.support.sup' (support_nonempty.2 hB) ℓ
  -- the parts of `A` and `B` of maximal weight
  have top : ∀ (P : MvPolynomial σ R) (M : ℤ), ∃ P' : MvPolynomial σ R,
      ∀ m, coeff m P' = if ℓ m = M then coeff m P else 0 := by
    intro P M
    refine ⟨∑ e ∈ P.support.filter (fun e => ℓ e = M), monomial e (coeff e P), fun m => ?_⟩
    simp only [coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    by_cases h : ℓ m = M <;> by_cases h' : coeff m P = 0 <;> simp [h, h']
  obtain ⟨A', cA⟩ := top A MA
  obtain ⟨B', cB⟩ := top B MB
  have ne : ∀ (P P' : MvPolynomial σ R) (hP : P ≠ 0),
      (∀ m, coeff m P' =
        if ℓ m = P.support.sup' (support_nonempty.2 hP) ℓ then coeff m P else 0) →
      P' ≠ 0 := by
    intro P P' hP hc h
    obtain ⟨e, he, hle⟩ := Finset.exists_mem_eq_sup' (support_nonempty.2 hP) ℓ
    have := hc e
    rw [h, coeff_zero, if_pos hle.symm] at this
    exact (mem_support_iff.1 he) this.symm
  obtain ⟨e, he⟩ := support_nonempty.2 (mul_ne_zero (ne A A' hA cA) (ne B B' hB cB))
  have hwt : ℓ e = MA + MB := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A' B' he)
    have h1 := cA a
    have h2 := cB b
    rw [mem_support_iff] at ha hb
    split_ifs at h1 with k1
    · split_ifs at h2 with k2
      · rw [map_add, k1, k2]
      · exact absurd h2 hb
    · exact absurd h1 ha
  refine ⟨e, ?_, hwt⟩
  have : coeff e (A * B) = coeff e (A' * B') := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [cA, cB]
    by_cases h1 : coeff p.1 A = 0
    · simp [h1]
    by_cases h2 : coeff p.2 B = 0
    · simp [h2]
    have l1 : ℓ p.1 ≤ MA := Finset.le_sup' ℓ (mem_support_iff.2 h1)
    have l2 : ℓ p.2 ≤ MB := Finset.le_sup' ℓ (mem_support_iff.2 h2)
    have : ℓ p.1 + ℓ p.2 = MA + MB := by rw [← map_add, hp, hwt]
    rw [if_pos (by omega), if_pos (by omega)]
  rw [mem_support_iff, this]
  exact mem_support_iff.1 he

/-- If every exponent of `A * B` has weight `0` for an additive weight `ℓ`, and `A` and `B` have
nonzero constant terms, then every exponent of `A` has weight `0`. -/
theorem weight_eq_zero_of_mem_support_of_mul_eq (ℓ : (σ →₀ ℕ) →+ ℤ) {A B : MvPolynomial σ R}
    (hAB : ∀ e ∈ (A * B).support, ℓ e = 0) (hA0 : (0 : σ →₀ ℕ) ∈ A.support)
    (hB0 : (0 : σ →₀ ℕ) ∈ B.support) {e : σ →₀ ℕ} (he : e ∈ A.support) : ℓ e = 0 := by
  have hA : A ≠ 0 := support_nonempty.1 ⟨_, hA0⟩
  have hB : B ≠ 0 := support_nonempty.1 ⟨_, hB0⟩
  -- the largest weight of an exponent of `A`, for `ℓ` and for `-ℓ`, is `0`
  have key : ∀ ℓ' : (σ →₀ ℕ) →+ ℤ, (∀ e ∈ (A * B).support, ℓ' e = 0) →
      ∀ e ∈ A.support, ℓ' e ≤ 0 := by
    intro ℓ' h e he
    obtain ⟨e', he', hwt⟩ := exists_mem_support_mul_eq_sup'_add_sup' ℓ' hA hB
    have h1 : ℓ' 0 ≤ A.support.sup' (support_nonempty.2 hA) ℓ' := Finset.le_sup' ℓ' hA0
    have h2 : ℓ' 0 ≤ B.support.sup' (support_nonempty.2 hB) ℓ' := Finset.le_sup' ℓ' hB0
    have h3 : ℓ' e ≤ A.support.sup' (support_nonempty.2 hA) ℓ' := Finset.le_sup' ℓ' he
    rw [map_zero] at h1 h2
    rw [h e' he'] at hwt
    omega
  have h1 := key ℓ hAB e he
  have h2 := key (-ℓ) (fun e he => by simp [hAB e he]) e he
  simp only [AddMonoidHom.neg_apply, Left.neg_nonpos_iff] at h2
  omega

end Weights

/-- If `γ ∈ ℕ^ι` is not of the form `nγ'` with `n > 1`, `γⱼ ≠ 0` and `γⱼ eᵢ = γᵢ eⱼ` for all `i`,
then `γⱼ ∣ eⱼ` (so `e = (eⱼ / γⱼ) γ`). -/
theorem dvd_of_mul_eq_mul_of_forall_ne_smul {ι : Type*} {γ e : ι → ℕ}
    (hγ : ∀ n : ℕ, 1 < n → ∀ γ' : ι → ℕ, γ ≠ n • γ') {j : ι} (hj : γ j ≠ 0)
    (h : ∀ i, γ j * e i = γ i * e j) : γ j ∣ e j := by
  set g := Nat.gcd (γ j) (e j)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hj)
  set a := γ j / g
  set b := e j / g
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have ha : γ j = a * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hb : e j = b * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  clear_value a b g
  have hdvd : ∀ i, a ∣ γ i := by
    intro i
    have : a * e i = γ i * b := by
      apply Nat.eq_of_mul_eq_mul_right hg
      calc a * e i * g = γ j * e i := by rw [ha]; ring
        _ = γ i * e j := h i
        _ = γ i * b * g := by rw [hb]; ring
    exact hcop.dvd_of_dvd_mul_right ⟨e i, by rw [← this]⟩
  have ha1 : a = 1 := by
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at ha
      exact hj ha
    by_contra hne
    refine hγ a (by omega) (fun i => γ i / a) (funext fun i => ?_)
    simp [Nat.mul_div_cancel' (hdvd i)]
  rw [ha, hb, ha1, one_mul]
  exact Dvd.intro_left b rfl

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open MvPolynomial

/-- If `F D = N` for polynomials `N, D` with `D` of constant term `1` all of whose nonconstant
exponents have positive weight `ℓ`, then `F` has only finitely many nonzero coefficients of
weight `< j`, for every `j`. -/
theorem finite_setOf_coeff_ne_zero_weight_lt_of_mul_eq {σ R : Type*} [CommSemiring R]
    (ℓ : (σ →₀ ℕ) →+ ℕ) {F : MvPowerSeries σ R} {N D : MvPolynomial σ R}
    (h : F * (D : MvPowerSeries σ R) = N) (hD0 : coeff 0 D = 1)
    (hD : ∀ b ∈ D.support, b ≠ 0 → 1 ≤ ℓ b) (j : ℕ) :
    {e | MvPowerSeries.coeff e F ≠ 0 ∧ ℓ e < j}.Finite := by
  classical
  induction j with
  | zero => simp
  | succ j ih =>
    refine (N.support.finite_toSet.union (Set.Finite.biUnion D.support.finite_toSet
      fun b _ => ih.image (b + ·))).subset ?_
    rintro e ⟨he, hlt⟩
    by_cases hN : coeff e N = 0
    · right
      have hc : MvPowerSeries.coeff e (F * (D : MvPowerSeries σ R)) = 0 := by
        rwa [h, coeff_coe]
      rw [MvPowerSeries.coeff_mul] at hc
      have hmem : (e, 0) ∈ Finset.HasAntidiagonal.antidiagonal e := by simp
      rw [← Finset.add_sum_erase _ _ hmem, coeff_coe, hD0, mul_one] at hc
      obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (s := (Finset.HasAntidiagonal.antidiagonal e).erase (e, 0))
        (f := fun p => MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 (D : MvPowerSeries σ R))
        fun h0 => he (by rwa [h0, add_zero] at hc)
      obtain ⟨hpne', hpmem⟩ := Finset.mem_erase.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpmem
      have h1 : MvPowerSeries.coeff p.1 F ≠ 0 := left_ne_zero_of_mul hpne
      have h2 : coeff p.2 D ≠ 0 := by simpa only [coeff_coe] using right_ne_zero_of_mul hpne
      have hb0 : p.2 ≠ 0 := fun h0 => hpne' (Prod.ext (by rwa [h0, add_zero] at hpmem) h0)
      have hb := hD p.2 (mem_support_iff.2 h2) hb0
      have hl : ℓ p.1 + ℓ p.2 = ℓ e := by rw [← map_add, hpmem]
      simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      exact ⟨p.2, mem_support_iff.2 h2, p.1, ⟨h1, by omega⟩, (add_comm _ _).trans hpmem⟩
    · left
      exact mem_support_iff.2 hN

/-- The constant term of `1 - x^β` is `1` for `β ≠ 0`. -/
theorem constantCoeff_one_sub_monoVec {ι : Type*} [Fintype ι] {β : ι → ℕ} (hβ : β ≠ 0) :
    constantCoeff (1 - monoVec β) = 1 := by
  classical
  have : Finsupp.equivFunOnFinite.symm β ≠ 0 := fun h => hβ (by simpa using congrArg (⇑) h)
  rw [map_sub, map_one, monoVec, constantCoeff_monomial, if_neg this, sub_zero]

/-- The exponents of `1 - x^β` are `0` and `β`. -/
theorem eq_zero_or_eq_of_mem_support_one_sub_monoVec {ι : Type*} [Fintype ι] {β : ι → ℕ}
    {e : ι →₀ ℕ} (he : e ∈ (1 - monoVec β).support) :
    e = 0 ∨ e = Finsupp.equivFunOnFinite.symm β := by
  classical
  rw [mem_support_iff, monoVec, coeff_sub, coeff_one, coeff_monomial] at he
  by_contra h
  push Not at h
  exact he (by rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2), sub_zero])

section CF

variable {ι κ : Type*} [Fintype ι] {Φ : Matrix κ ι ℤ}

/-- An element `β` of `CF(E)` is not of the form `nβ'` with `n > 1` and `β' ∈ ℕ^ι`. -/
theorem ne_smul_of_mem_cfSet_solMonoid {β : ι → ℕ}
    (hβ : β ∈ cfSet (solMonoid Φ : Set (ι → ℕ))) (n : ℕ) (hn : 1 < n) (β' : ι → ℕ) :
    β ≠ n • β' := by
  rintro rfl
  obtain ⟨hmem, hne, hcf⟩ := hβ
  have hβ' : β' ∈ solMonoid Φ := by
    change Φ.mulVec (fun i => ((n • β') i : ℤ)) = 0 at hmem
    change Φ.mulVec (fun i => (β' i : ℤ)) = 0
    have : (fun i => ((n • β') i : ℤ)) = (n : ℤ) • fun i => (β' i : ℤ) := by
      ext i
      simp
    rw [this, Matrix.mulVec_smul] at hmem
    exact (smul_eq_zero.1 hmem).resolve_left (by exact_mod_cast (by omega : n ≠ 0))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, hi, h1, h2⟩ := hcf 1 one_pos β' hβ' (m • β') (nsmul_mem hβ' _)
    (by rw [one_smul, succ_nsmul'])
  interval_cases i
  · apply hne
    rw [h1, zero_smul, smul_zero]
  · rw [Nat.sub_self, zero_smul, smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · omega
    · exact hne (by rw [h2, smul_zero])

/-- Two elements `β, γ` of `CF(E)` with `supp β ⊆ supp γ` are equal. -/
theorem eq_of_mem_cfSet_solMonoid_of_forall_eq_zero {β γ : ι → ℕ}
    (hβ : β ∈ cfSet (solMonoid Φ : Set (ι → ℕ))) (hγ : γ ∈ cfSet (solMonoid Φ : Set (ι → ℕ)))
    (hsupp : ∀ i, γ i = 0 → β i = 0) : β = γ := by
  classical
  set N := ∑ i, β i
  have hle : ∀ i, β i ≤ N * γ i := by
    intro i
    by_cases h : γ i = 0
    · simp [hsupp i h]
    · calc β i ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ ≤ N * γ i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
  have hNpos : 0 < N := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ.2.1
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  set α' : ι → ℕ := fun i => N * γ i - β i
  have hα' : α' ∈ solMonoid Φ := by
    have hβm : Φ.mulVec (fun i => (β i : ℤ)) = 0 := hβ.1
    have hγm : Φ.mulVec (fun i => (γ i : ℤ)) = 0 := hγ.1
    change Φ.mulVec (fun i => (α' i : ℤ)) = 0
    have : (fun i => (α' i : ℤ)) = (N : ℤ) • (fun i => (γ i : ℤ)) - fun i => (β i : ℤ) := by
      ext i
      simp [α', Nat.cast_sub (hle i)]
    rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, hβm, hγm, smul_zero, sub_zero]
  have hsum : N • γ = β + α' := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, α']
    have := hle i
    omega
  obtain ⟨i, -, h1, -⟩ := hγ.2.2 N hNpos β hβ.1 α' hα' hsum
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hβ.2.1 (by rw [h1, zero_smul])
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  obtain ⟨i', hi', h1', -⟩ := hβ.2.2 1 one_pos γ hγ.1 (m • γ) (nsmul_mem hγ.1 _)
    (by rw [one_smul, h1, succ_nsmul'])
  interval_cases i'
  · exact absurd (by rw [h1', zero_smul]) hγ.2.1
  · rw [h1', one_smul]

/-- An element `β ≠ γ` of `CF(E)` has a nonzero coordinate outside `supp γ`. -/
theorem one_le_sum_filter_eq_zero_of_mem_cfSet_solMonoid {β γ : ι → ℕ}
    (hβ : β ∈ cfSet (solMonoid Φ : Set (ι → ℕ))) (hγ : γ ∈ cfSet (solMonoid Φ : Set (ι → ℕ)))
    (hne : β ≠ γ) : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i => γ i = 0), β i := by
  classical
  refine Nat.one_le_iff_ne_zero.2 fun h0 => hne ?_
  exact eq_of_mem_cfSet_solMonoid_of_forall_eq_zero hβ hγ fun i hi =>
    (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

/-- If `β ≠ β'` are nonzero and `1 - x^β`, `1 - x^{β'}` are both irreducible, then `1 - x^β`
does not divide `1 - x^{β'}`. -/
theorem not_dvd_one_sub_monoVec_of_ne {β β' : ι → ℕ} (hβ : β ≠ 0) (hβ' : β' ≠ 0)
    (hirr : Irreducible (1 - monoVec β)) (hirr' : Irreducible (1 - monoVec β')) (hne : β ≠ β') :
    ¬(1 - monoVec β) ∣ (1 - monoVec β') := by
  intro h
  obtain ⟨u, hu⟩ := hirr.associated_of_dvd hirr' h
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have hc := congrArg constantCoeff hu
  rw [map_mul, constantCoeff_one_sub_monoVec hβ, constantCoeff_one_sub_monoVec hβ', one_mul, hr,
    constantCoeff_C] at hc
  rw [hr, hc, C_1, mul_one, sub_right_inj, monoVec, monoVec] at hu
  apply hne
  have := monomial_left_injective (σ := ι) (R := ℤ) one_ne_zero hu
  simpa using congrArg (⇑) this

/-- If every `β ∈ t` has positive weight `ℓ`, then the only exponent of weight `0` of
`∏_{β ∈ t} (1 - x^β)` is `0`. -/
theorem eq_zero_of_mem_support_prod_one_sub_monoVec (ℓ : (ι →₀ ℕ) →+ ℕ) {t : Finset (ι → ℕ)}
    (ht : ∀ β ∈ t, 1 ≤ ℓ (Finsupp.equivFunOnFinite.symm β)) :
    ∀ b ∈ (∏ β ∈ t, (1 - monoVec β)).support, ℓ b = 0 → b = 0 := by
  classical
  refine Finset.prod_induction _ (fun P : MvPolynomial ι ℤ => ∀ b ∈ P.support, ℓ b = 0 → b = 0)
    ?_ ?_ ?_
  · intro P Q hP hQ b hb hb0
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.1 (support_mul P Q hb)
    rw [map_add, Nat.add_eq_zero_iff] at hb0
    rw [hP b₁ hb₁ hb0.1, hQ b₂ hb₂ hb0.2, add_zero]
  · intro b hb _
    by_contra hne
    rw [mem_support_iff, coeff_one, if_neg (Ne.symm hne)] at hb
    exact hb rfl
  · intro β hβ b hb hb0
    rcases eq_zero_or_eq_of_mem_support_one_sub_monoVec hb with rfl | rfl
    · rfl
    · have := ht β hβ
      omega

/-- The constant term of `∏_{β ∈ t} (1 - x^β)` is `1` when no `β ∈ t` is `0`. -/
theorem coeff_zero_prod_one_sub_monoVec {t : Finset (ι → ℕ)} (ht : ∀ β ∈ t, β ≠ 0) :
    coeff 0 (∏ β ∈ t, (1 - monoVec β)) = 1 := by
  rw [← constantCoeff_eq, map_prod]
  exact Finset.prod_eq_one fun β hβ => constantCoeff_one_sub_monoVec (ht β hβ)

/-- For `β ≠ 0`, `1 - x^β` is a unit of the power series ring. -/
theorem isUnit_coe_one_sub_monoVec {β : ι → ℕ} (hβ : β ≠ 0) :
    IsUnit ((1 - monoVec β : MvPolynomial ι ℤ) : MvPowerSeries ι ℤ) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_coe, ← constantCoeff_eq, constantCoeff_one_sub_monoVec hβ]
  exact isUnit_one

omit [Fintype ι] in
/-- If `G(x) D = N` with `D` of constant term `1` whose nonconstant exponents have positive weight
`ℓ`, then `G` contains no ray `δ + ℕγ` with `γ ≠ 0` of weight `0`. -/
theorem not_forall_add_smul_mem_of_setGF_mul_eq [Finite ι] {G : Set (ι → ℕ)} (ℓ : (ι →₀ ℕ) →+ ℕ)
    {N D : MvPolynomial ι ℤ} (h : setGF G * (D : MvPowerSeries ι ℤ) = N) (hD0 : coeff 0 D = 1)
    (hD : ∀ b ∈ D.support, ℓ b = 0 → b = 0) {δ γ : ι → ℕ} (hγ : γ ≠ 0)
    (hℓγ : ℓ (Finsupp.equivFunOnFinite.symm γ) = 0) : ¬∀ k : ℕ, δ + k • γ ∈ G := by
  classical
  intro hray
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ =>
      Finsupp.equivFunOnFinite.symm (δ + k • γ)) ?_ ?_
    (finite_setOf_coeff_ne_zero_weight_lt_of_mul_eq ℓ h hD0
      (fun b hb hb0 => Nat.one_le_iff_ne_zero.2 fun h0 => hb0 (hD b hb h0))
      (ℓ (Finsupp.equivFunOnFinite.symm δ) + 1))
  · intro k k' hk
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hγ
    have := congrArg (fun d : ι →₀ ℕ => d i) hk
    simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at this
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) (by omega)
  · intro k
    refine ⟨?_, ?_⟩
    · change setGF G _ ≠ 0
      simp only [setGF]
      split_ifs with hm
      · exact one_ne_zero
      · exact absurd (by simpa using hray k) hm
    · have : Finsupp.equivFunOnFinite.symm (δ + k • γ) =
          Finsupp.equivFunOnFinite.symm δ + k • Finsupp.equivFunOnFinite.symm γ := by
        ext
        simp
      rw [this, map_add, map_nsmul, hℓγ, smul_zero, add_zero]
      exact Nat.lt_succ_self _

/-- **The denominator in lowest terms.** Let `G ⊆ ℕ^ι` have a presentation with denominator
`D = cfDenom E`, and contain a ray `δ + ℕγ` for every `γ ∈ CF(E)`. If `CF(E)` is finite and each
`1 - x^β`, `β ∈ CF(E)`, is irreducible, then `D` divides the denominator of every presentation
of `G(x)`. -/
theorem cfDenom_dvd_of_isPresentation_of_add_smul_mem {G : Set (ι → ℕ)}
    (hfin : (cfSet (solMonoid Φ : Set (ι → ℕ))).Finite)
    (hirr : ∀ β ∈ cfSet (solMonoid Φ : Set (ι → ℕ)), Irreducible (1 - monoVec β))
    (hN : ∃ N, IsPresentation (setGF G) N (cfDenom (solMonoid Φ : Set (ι → ℕ))))
    (hG : ∀ γ ∈ cfSet (solMonoid Φ : Set (ι → ℕ)), ∃ δ : ι → ℕ, ∀ k : ℕ, δ + k • γ ∈ G)
    {N' D' : MvPolynomial ι ℤ} (h : IsPresentation (setGF G) N' D') :
    cfDenom (solMonoid Φ : Set (ι → ℕ)) ∣ D' := by
  classical
  set S := cfSet (solMonoid Φ : Set (ι → ℕ))
  set s := hfin.toFinset
  have hs : ∀ β, β ∈ s ↔ β ∈ S := fun β => Set.Finite.mem_toFinset hfin
  have hD : cfDenom (solMonoid Φ : Set (ι → ℕ)) = ∏ β ∈ s, (1 - monoVec β) :=
    finprod_mem_eq_finite_toFinset_prod _ hfin
  obtain ⟨N, -, hEN⟩ := hN
  obtain ⟨-, hEN'⟩ := h
  have hpoly : N * D' = N' * cfDenom (solMonoid Φ : Set (ι → ℕ)) := by
    apply MvPolynomial.coe_injective
    rw [coe_mul, coe_mul, ← hEN, ← hEN', mul_right_comm]
  have hdvd : ∀ γ ∈ s, (1 - monoVec γ) ∣ D' := by
    intro γ hγs
    have hγ := (hs γ).1 hγs
    by_contra hnd
    obtain ⟨N₁, rfl⟩ : (1 - monoVec γ) ∣ N := by
      refine ((hirr γ hγ).prime.dvd_or_dvd ?_).resolve_right hnd
      rw [hpoly, hD]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hγs) _
    set D₁ := ∏ β ∈ s.erase γ, (1 - monoVec β)
    have hD₁ : cfDenom (solMonoid Φ : Set (ι → ℕ)) = (1 - monoVec γ) * D₁ := by
      rw [hD]
      exact (Finset.mul_prod_erase _ _ hγs).symm
    have hED₁ : setGF G * (D₁ : MvPowerSeries ι ℤ) = N₁ := by
      apply (isUnit_coe_one_sub_monoVec hγ.2.1).mul_left_cancel
      rw [← coe_mul, ← mul_assoc, mul_comm _ (setGF G), mul_assoc, ← coe_mul, ← hD₁, hEN]
    set T := Finset.univ.filter fun i => γ i = 0
    set ℓ : (ι →₀ ℕ) →+ ℕ := ∑ i ∈ T, Finsupp.applyAddHom i
    have hℓ : ∀ e, ℓ e = ∑ i ∈ T, e i := fun e => by
      simp [ℓ]
    obtain ⟨δ, hδ⟩ := hG γ hγ
    refine not_forall_add_smul_mem_of_setGF_mul_eq ℓ hED₁
      (coeff_zero_prod_one_sub_monoVec fun β hβ => ((hs β).1 (Finset.mem_of_mem_erase hβ)).2.1)
      (eq_zero_of_mem_support_prod_one_sub_monoVec ℓ fun β hβ => ?_) hγ.2.1 ?_ hδ
    · obtain ⟨hβγ, hβs⟩ := Finset.mem_erase.1 hβ
      rw [hℓ]
      simpa only [Finsupp.coe_equivFunOnFinite_symm] using
        one_le_sum_filter_eq_zero_of_mem_cfSet_solMonoid ((hs β).1 hβs) hγ hβγ
    · rw [hℓ]
      exact Finset.sum_eq_zero fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  rw [hD]
  refine Finset.prod_dvd_of_isRelPrime ?_ hdvd
  intro β hβ β' hβ' hne
  have hβS := (hs β).1 hβ
  have hβ'S := (hs β').1 hβ'
  exact (hirr β hβS).isRelPrime_iff_not_dvd.2
    (not_dvd_one_sub_monoVec_of_ne hβS.2.1 hβ'S.2.1 (hirr β hβS) (hirr β' hβ'S) hne)

end CF

end EnumerativeCombinatorics
