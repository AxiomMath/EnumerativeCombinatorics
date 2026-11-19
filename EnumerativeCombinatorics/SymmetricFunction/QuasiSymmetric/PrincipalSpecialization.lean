/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PPartition.SkewSchurFundamental
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.PrincipalSpecializationFin
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.DescentSymmetry
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.StablePrincipalSpecialization

/-!
# Principal specializations of skew Schur functions (Section 7.19)

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 364,
Proposition 7.19.12: with `N = |λ/μ|`,
`s_{λ/μ}(1, q, …, q^{m-1}) = ∑_T q^{maj(T)} [m + N - 1 - d(T), N]_q`, where `T` ranges over the
standard Young tableaux of shape `λ/μ`.

By Theorem 7.19.7, `s_{λ/μ} = ∑_T L_{co(D(T))}`. The specialization `ps_m` is additive on this
finite sum, since each `L_α` has only finitely many monomials in `x_0, …, x_{m-1}`. The formula
`L_α(1, q, …, q^{m-1}) = q^{e(α)} [m + N - 1 - #S_α, N]_q` gives
`∑_T q^{comaj(T)} [m + N - 1 - d(T), N]_q`, `comaj(T) = ∑_{i ∈ D(T)} (N - i)`. Finally, the
reflection `S ↦ N - S` of the subsets of `[N - 1]` preserves the number of tableaux with
`D(T) = S` (the step `c_α = c_{α*}` of the proof of Proposition 7.19.11), turns `comaj` into
`maj` and preserves the number of descents.

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 363-364.
Let `N = |λ/μ|`. By Theorem 7.19.7, `s_{λ/μ} = ∑_T L_{co(T)}`, and by Lemma 7.19.10,
`L_{co(T)}(1, q, q², …) = q^{comaj(T)} / ((1 - q) ⋯ (1 - q^N))`, where
`comaj(T) = ∑_{i ∈ D(T)} (N - i)`. Since `D(T) = S` and `D(T) = N - S` are equally frequent,
`∑_T q^{comaj(T)} = ∑_T q^{maj(T)}`, which is Proposition 7.19.11.

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 362-364:
the number of standard tableaux of shape `λ/μ` with a descent at `i` does not depend on `i`, and
the principal specializations `L_α(1, q, q², …)`, `s_{λ/μ}(1, q, q², …)` and
`s_{λ/μ}(1, q, …, q^{m-1})`.

Throughout, `N = |λ/μ|` is `(lam.cells \ mu.cells).card`. The denominators
`(1 - q)(1 - q²) ⋯ (1 - q^N)` are multiplied out, as `bracketFactorial PowerSeries.X N`, and the
bold binomial coefficient of Proposition 7.19.12 is the `q`-binomial coefficient `qBinom`.

## Main results

* `EnumerativeCombinatorics.principalSpecializationFin_sum`: `ps_m` of a finite sum of
  series, each with finitely many monomials in `x_0, …, x_{m-1}`.
* `EnumerativeCombinatorics.principalSpecializationFin_skewSchurFun_of_reflect`:
  Proposition 7.19.12, from the reflection symmetry of the descent sets.

* `EnumerativeCombinatorics.principalSpecialization_sum_of_finite`: `ps` is additive on finite sums
  of series with finitely many terms of each weight.
* `EnumerativeCombinatorics.sum_pow_sytComaj_eq_sum_pow_sytMaj`:
  `∑_T q^{comaj(T)} = ∑_T q^{maj(T)}`, the last step of Proposition 7.19.11.

* `EnumerativeCombinatorics.card_filter_mem_skewSytDescentSet_eq`: Proposition 7.19.9.
* `EnumerativeCombinatorics.principalSpecialization_fundamentalQSym_mul_bracketFactorial`:
  Lemma 7.19.10, `L_α(1, q, q², …) = q^{e(α)} / ((1 - q) ⋯ (1 - qⁿ))`.
* `EnumerativeCombinatorics.card_filter_skewSytDescentSet_eq_image_tsub`: `D(T) = S` and
  `D(T) = N - S` are equally frequent, the step `c_α = c_{α*}` of the proof of 7.19.11.
* `EnumerativeCombinatorics.principalSpecialization_skewSchurFun_mul_bracketFactorial`:
  Proposition 7.19.11, `s_{λ/μ}(1, q, q², …) = ∑_T q^{maj(T)} / ((1 - q) ⋯ (1 - q^N))`.
* `EnumerativeCombinatorics.principalSpecializationFin_fundamentalQSym`:
  `L_α(1, q, …, q^{m-1}) = q^{e(α)} [m - #S_α + n - 1, n]_q`.
* `EnumerativeCombinatorics.principalSpecializationFin_skewSchurFun`: Proposition 7.19.12.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable (R : Type*) [CommRing R] {lam mu : YoungDiagram}

/-- `ps_m` is additive on a finite sum of series, each having finitely many nonzero coefficients
on monomials in `x_0, …, x_{m-1}`. -/
theorem principalSpecializationFin_sum {ι : Type*} (s : Finset ι) (m : ℕ)
    (f : ι → MvPowerSeries ℕ R)
    (hf : ∀ i ∈ s, (Function.support fun d : ℕ →₀ ℕ =>
      if ∀ x ∈ d.support, x < m then
        Polynomial.monomial (d.sum fun x e => x * e) (MvPowerSeries.coeff d (f i))
      else 0).Finite) :
    principalSpecializationFin R m (∑ i ∈ s, f i) =
      ∑ i ∈ s, principalSpecializationFin R m (f i) := by
  unfold principalSpecializationFin
  rw [← finsum_sum_comm s _ hf]
  refine finsum_congr fun d => ?_
  split_ifs <;> simp [map_sum]

/-- `L_α` has only finitely many monomials in `x_0, …, x_{m-1}`. -/
theorem finite_support_principalSpecializationFin_fundamentalQSym {n : ℕ} (α : Composition n)
    (m : ℕ) :
    (Function.support fun d : ℕ →₀ ℕ =>
      if ∀ x ∈ d.support, x < m then
        Polynomial.monomial (d.sum fun x e => x * e)
          (MvPowerSeries.coeff d (fundamentalQSym R α))
      else 0).Finite := by
  classical
  refine (((Fintype.piFinset fun _ : Fin n => range m).image funContent).finite_toSet).subset ?_
  intro d hd
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hd
  obtain ⟨hm, hc⟩ := hd
  have hne : Nat.card {i : Fin n → ℕ // (Monotone i ∧ ∀ a b : Fin n, b.val = a.val + 1 →
      a.val + 1 ∈ partialSumSet α → i a < i b) ∧ funContent i = d} ≠ 0 := by
    intro h0
    apply hc
    change Polynomial.monomial _ ((Nat.card _ : ℕ) : R) = 0
    rw [h0, Nat.cast_zero, monomial_zero_right]
  obtain ⟨⟨i, -, rfl⟩, -⟩ := Nat.card_ne_zero.1 hne
  simp only [coe_image, Set.mem_image, mem_coe, Fintype.mem_piFinset, mem_range]
  exact ⟨i, fun t => hm _ (mem_support_funContent i t), rfl⟩

private theorem injOn_tsub {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (N - 1)) :
    Set.InjOn (N - ·) (S : Set ℕ) := by
  intro x hx y hy hxy
  have := mem_Icc.1 (hS hx)
  have := mem_Icc.1 (hS hy)
  simp only at hxy
  omega

/-- If the subsets `D i ⊆ [N - 1]` take each value `S` exactly as often as its reflection
`N - S`, then any function of `D i` has the same sum as that function of `N - D i`. -/
theorem sum_comp_image_tsub {ι M : Type*} [Fintype ι] [AddCommMonoid M] (N : ℕ)
    (D : ι → Finset ℕ) (hD : ∀ i, D i ⊆ Icc 1 (N - 1))
    (hrefl : ∀ S ⊆ Icc 1 (N - 1), #{i | D i = S} = #{i | D i = S.image (N - ·)})
    (F : Finset ℕ → M) :
    ∑ i, F ((D i).image (N - ·)) = ∑ i, F (D i) := by
  classical
  set P := (Icc 1 (N - 1)).powerset
  have hfib : ∀ g : Finset ℕ → M, ∑ i, g (D i) = ∑ S ∈ P, #{i | D i = S} • g S := by
    intro g
    rw [← sum_fiberwise_of_maps_to (g := D) (t := P) (fun i _ => mem_powerset.2 (hD i))]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const]
  rw [hfib (fun S => F (S.image (N - ·))), hfib]
  refine sum_nbij' (fun S => S.image (N - ·)) (fun S => S.image (N - ·))
    (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_)
  · exact mem_powerset.2 (image_tsub_subset_Icc (mem_powerset.1 hS))
  · exact mem_powerset.2 (image_tsub_subset_Icc (mem_powerset.1 hS))
  · exact image_tsub_image_tsub (mem_powerset.1 hS)
  · exact image_tsub_image_tsub (mem_powerset.1 hS)
  · rw [hrefl S (mem_powerset.1 hS)]

/-- Proposition 7.19.12 (p. 364), from the reflection symmetry of the descent sets: if, for every
`S ⊆ [N - 1]`, as many standard tableaux `T` of shape `λ/μ` have `D(T) = S` as have
`D(T) = N - S`, then `s_{λ/μ}(1, q, …, q^{m-1}) = ∑_T q^{maj(T)} [m + N - 1 - d(T), N]_q`. -/
theorem principalSpecializationFin_skewSchurFun_of_reflect (h : mu ≤ lam) (m : ℕ)
    (hrefl : ∀ S ⊆ Icc 1 ((lam.cells \ mu.cells).card - 1),
      #{T : SkewStandardYoungTableau lam mu | skewSytDescentSet T = S} =
        #{T : SkewStandardYoungTableau lam mu |
          skewSytDescentSet T = S.image ((lam.cells \ mu.cells).card - ·)}) :
    principalSpecializationFin R m (skewSchurFun R lam mu) =
      ∑ T : SkewStandardYoungTableau lam mu,
        qBinom R (m + (lam.cells \ mu.cells).card - 1 - sytDes T) (lam.cells \ mu.cells).card *
          Polynomial.X ^ sytMaj T := by
  set N := (lam.cells \ mu.cells).card
  rw [skewSchurFun_eq_sum_fundamentalQSym R h, principalSpecializationFin_sum R _ m _
    (fun T _ => finite_support_principalSpecializationFin_fundamentalQSym R _ m)]
  have hterm : ∀ T : SkewStandardYoungTableau lam mu,
      principalSpecializationFin R m (fundamentalQSym R (compOfSet N (skewSytDescentSet T))) =
        (fun S : Finset ℕ => qBinom R (m + N - 1 - #S) N * Polynomial.X ^ (∑ i ∈ S, i))
          ((skewSytDescentSet T).image (N - ·)) := by
    intro T
    have hD : skewSytDescentSet T ⊆ Icc 1 (N - 1) := skewSytDescentSet_subset_Icc T
    rw [principalSpecializationFin_fundamentalQSym, partialSumSet_compOfSet hD, mul_comm]
    dsimp only
    rw [card_image_of_injOn (injOn_tsub hD), sum_image (injOn_tsub hD)]
  rw [sum_congr rfl fun T _ => hterm T]
  exact sum_comp_image_tsub N _ skewSytDescentSet_subset_Icc hrefl
    (fun S : Finset ℕ => qBinom R (m + N - 1 - #S) N * Polynomial.X ^ (∑ i ∈ S, i))

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open Finset

variable (R : Type*) [CommRing R] {lam mu : YoungDiagram}

/-- The principal specialization of a finite sum is the sum of the principal specializations,
when every summand has, in each weight, finitely many nonzero coefficients. -/
theorem principalSpecialization_sum_of_finite {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries ℕ R) (hf : ∀ i ∈ s, ∀ k, (Function.support fun d : ℕ →₀ ℕ =>
      if (d.sum fun j e => j * e) = k then MvPowerSeries.coeff d (f i) else 0).Finite) :
    principalSpecialization R (∑ i ∈ s, f i) = ∑ i ∈ s, principalSpecialization R (f i) := by
  ext k
  simp only [principalSpecialization, map_sum, PowerSeries.coeff_mk]
  rw [← finsum_sum_comm s _ fun i hi => hf i hi k]
  refine finsum_congr fun d => ?_
  split_ifs <;> simp

/-- In each weight, `L_α` has finitely many nonzero coefficients. -/
theorem finite_support_principalSpecialization_fundamentalQSym {n : ℕ} (α : Composition n)
    (k : ℕ) : (Function.support fun d : ℕ →₀ ℕ =>
      if (d.sum fun j e => j * e) = k then
        MvPowerSeries.coeff d (fundamentalQSym R α) else 0).Finite := by
  refine ((fundamentalSeqs α k).image funContent).finite_toSet.subset ?_
  intro d hd
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hd
  obtain ⟨hk, hd⟩ := hd
  have hne : Nat.card {i : Fin n → ℕ // (Monotone i ∧
      ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b) ∧
        funContent i = d} ≠ 0 := by
    intro h0
    apply hd
    change ((Nat.card _ : ℕ) : R) = 0
    rw [h0, Nat.cast_zero]
  obtain ⟨⟨i, hi, hc⟩⟩ := (Nat.card_ne_zero.1 hne).1
  refine mem_coe.2 (mem_image.2 ⟨i, mem_fundamentalSeqs.2 ⟨hi, ?_⟩, hc⟩)
  rw [← sum_funContent_mul, hc, hk]

/-- A sum over standard tableaux of a function of the descent set, grouped by descent set. -/
theorem sum_skewSytDescentSet_eq_sum_powerset {M : Type*} [AddCommMonoid M]
    (φ : Finset ℕ → M) :
    ∑ T : SkewStandardYoungTableau lam mu, φ (skewSytDescentSet T) =
      ∑ S ∈ (Icc 1 ((lam.cells \ mu.cells).card - 1)).powerset,
        #{T : SkewStandardYoungTableau lam mu | skewSytDescentSet T = S} • φ S := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (g := skewSytDescentSet)
    (t := (Icc 1 ((lam.cells \ mu.cells).card - 1)).powerset)
    fun T _ => mem_powerset.2 (skewSytDescentSet_subset_Icc T)]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2], sum_const]

/-- `∑_T q^{comaj(T)} = ∑_T q^{maj(T)}`, where `comaj(T) = ∑_{i ∈ D(T)} (N - i)`. -/
theorem sum_pow_sytComaj_eq_sum_pow_sytMaj {M : Type*} [CommSemiring M] (h : mu ≤ lam)
    (x : M) :
    ∑ T : SkewStandardYoungTableau lam mu,
        x ^ ∑ i ∈ skewSytDescentSet T, ((lam.cells \ mu.cells).card - i) =
      ∑ T : SkewStandardYoungTableau lam mu, x ^ sytMaj T := by
  unfold sytMaj
  rw [sum_skewSytDescentSet_eq_sum_powerset (fun S => x ^ ∑ i ∈ S, (#(lam.cells \ mu.cells) - i)),
    sum_skewSytDescentSet_eq_sum_powerset (fun S => x ^ ∑ i ∈ S, i)]
  symm
  refine sum_nbij' (fun S => S.image (#(lam.cells \ mu.cells) - ·))
    (fun S => S.image (#(lam.cells \ mu.cells) - ·)) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_powerset.2 (image_tsub_subset_Icc (mem_powerset.1 hS))
  · intro S hS
    exact mem_powerset.2 (image_tsub_subset_Icc (mem_powerset.1 hS))
  · intro S hS
    exact image_tsub_image_tsub (mem_powerset.1 hS)
  · intro S hS
    exact image_tsub_image_tsub (mem_powerset.1 hS)
  · intro S hS
    have hS' := mem_powerset.1 hS
    rw [← card_filter_skewSytDescentSet_eq_image_tsub h S hS', sum_image]
    · congr 2
      refine sum_congr rfl fun a ha => ?_
      have := mem_Icc.1 (hS' ha)
      omega
    intro a ha b hb hab
    have := mem_Icc.1 (hS' ha)
    have := mem_Icc.1 (hS' hb)
    simp only at hab
    omega

/-- `D(T) = S_{co(T)}`. -/
theorem partialSumSet_compOfSet_skewSytDescentSet (T : SkewStandardYoungTableau lam mu) :
    partialSumSet (compOfSet (lam.cells \ mu.cells).card (skewSytDescentSet T)) =
      skewSytDescentSet T :=
  partialSumSet_compOfSet (skewSytDescentSet_subset_Icc T)

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open Finset

variable (R : Type*) [CommRing R] {lam mu : YoungDiagram}

/-! ### Descents of standard tableaux of skew shape (p. 362) -/

/-- Proposition 7.19.9 (p. 362): let `|λ/μ| = N`. For `1 ≤ i ≤ N - 1`, the number `d_i(λ/μ)` of
standard Young tableaux `T` of shape `λ/μ` with `i ∈ D(T)` is independent of `i`. -/
@[enumerative_combinatorics "prop_7_19_9"]
theorem card_filter_mem_skewSytDescentSet_eq (h : mu ≤ lam) {i j : ℕ}
    (hi : i ∈ Icc 1 ((lam.cells \ mu.cells).card - 1))
    (hj : j ∈ Icc 1 ((lam.cells \ mu.cells).card - 1)) :
    #{T : SkewStandardYoungTableau lam mu | i ∈ skewSytDescentSet T} =
      #{T : SkewStandardYoungTableau lam mu | j ∈ skewSytDescentSet T} := by
  rw [mem_Icc] at hi hj
  have key : ∀ k, 1 ≤ k → k ≤ (lam.cells \ mu.cells).card - 1 →
      #{T : SkewStandardYoungTableau lam mu | k ∉ skewSytDescentSet T} =
        #{T : SkewStandardYoungTableau lam mu | 1 ∉ skewSytDescentSet T} := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rfl
    | succ k hk ih =>
      intro hkN
      rw [← card_filter_not_mem_skewSytDescentSet_eq h hk hkN, ih (by omega)]
  have hi' := card_filter_add_card_filter_not
    (s := (univ : Finset (SkewStandardYoungTableau lam mu))) fun T => i ∈ skewSytDescentSet T
  have hj' := card_filter_add_card_filter_not
    (s := (univ : Finset (SkewStandardYoungTableau lam mu))) fun T => j ∈ skewSytDescentSet T
  have := key i hi.1 hi.2
  have := key j hj.1 hj.2
  omega

/-! ### The stable principal specialization (pp. 363-364) -/

/-- Lemma 7.19.10 (p. 363): for `α ∈ Comp(n)`,
`L_α(1, q, q², …) = q^{e(α)} / ((1 - q)(1 - q²) ⋯ (1 - qⁿ))`, where `e(α) = ∑_{i ∈ S_α} (n - i)`;
the denominator is multiplied out. -/
@[enumerative_combinatorics "lem_7_19_10"]
theorem principalSpecialization_fundamentalQSym_mul_bracketFactorial {n : ℕ}
    (α : Composition n) :
    principalSpecialization R (fundamentalQSym R α) *
        bracketFactorial (PowerSeries.X : PowerSeries R) n =
      PowerSeries.X ^ (∑ i ∈ partialSumSet α, (n - i)) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    (powerSeries_antitoneTuplesSum_mul_prod n)
  rw [map_mul, map_prod, map_one] at h
  have hmk : PowerSeries.map (Int.castRingHom R)
      (PowerSeries.mk fun t => (#(antitoneTuplesSum n t) : ℤ)) =
        PowerSeries.mk fun t => (#(antitoneTuplesSum n t) : R) := by
    ext t
    simp
  simp only [hmk, map_sub, map_one, map_pow, PowerSeries.map_X] at h
  rw [principalSpecialization_fundamentalQSym, bracketFactorial, mul_assoc, h, mul_one]

/-- Proposition 7.19.11 (p. 363): let `|λ/μ| = N`. Then
`s_{λ/μ}(1, q, q², …) = ∑_T q^{maj(T)} / ((1 - q)(1 - q²) ⋯ (1 - q^N))`, where `T` ranges over
all standard Young tableaux of shape `λ/μ`; the denominator is multiplied out. -/
@[enumerative_combinatorics "prop_7_19_11"]
theorem principalSpecialization_skewSchurFun_mul_bracketFactorial (h : mu ≤ lam) :
    principalSpecialization R (skewSchurFun R lam mu) *
        bracketFactorial (PowerSeries.X : PowerSeries R) (lam.cells \ mu.cells).card =
      ∑ T : SkewStandardYoungTableau lam mu, PowerSeries.X ^ sytMaj T := by
  rw [skewSchurFun_eq_sum_fundamentalQSym R h, principalSpecialization_sum_of_finite R _ _
    fun _ _ k => finite_support_principalSpecialization_fundamentalQSym R _ k, sum_mul,
    ← sum_pow_sytComaj_eq_sum_pow_sytMaj h]
  refine sum_congr rfl fun T _ => ?_
  rw [principalSpecialization_fundamentalQSym_mul_bracketFactorial,
    partialSumSet_compOfSet_skewSytDescentSet]

/-! ### The principal specialization `ps_m` (p. 364) -/

/-- Proposition 7.19.12 (p. 364): let `|λ/μ| = N`. Then
`s_{λ/μ}(1, q, …, q^{m-1}) = ∑_T [m - d(T) + N - 1, N]_q q^{maj(T)}`, where `T` ranges over all
standard Young tableaux of shape `λ/μ` and `d(T) = #D(T)`. The bold binomial coefficient is the
`q`-binomial coefficient. In `ℕ` the top `m + N - 1 - d(T)` is the book's `m - d(T) + N - 1`
(`d(T) ≤ N - 1` for `N ≥ 1`; for `N = 0` both binomials are `1`). -/
@[enumerative_combinatorics "prop_7_19_12"]
theorem principalSpecializationFin_skewSchurFun (h : mu ≤ lam) (m : ℕ) :
    principalSpecializationFin R m (skewSchurFun R lam mu) =
      ∑ T : SkewStandardYoungTableau lam mu,
        qBinom R (m + (lam.cells \ mu.cells).card - 1 - sytDes T) (lam.cells \ mu.cells).card *
          Polynomial.X ^ sytMaj T :=
  principalSpecializationFin_skewSchurFun_of_reflect R h m
    (card_filter_skewSytDescentSet_eq_image_tsub h)

end EnumerativeCombinatorics
