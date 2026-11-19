/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic

/-!
# Specializing the variables of a multivariate Laurent series to one

Proposition 6.1.12 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 168:
if `y = f(x₁, …, x_k) ∈ K(x)((x₁, …, x_k))` is algebraic over `K(x)(x₁, …, x_k)` and `f(1, …, 1)`
is well defined (`EnumerativeCombinatorics.HasEvalOne`), then `f(1, …, 1)` is algebraic over
`K(x)`. It is stated here for an arbitrary field `K`, and "algebraic over `K(x)(x₁, …, x_k)`" is
written with a nonzero polynomial relation over `K(x)[x₁, …, x_k]`, as in (6.14).

Also stated:

* the form with coefficients in `K((x))` that the book's induction on `k` passes through
  (`isAlgebraic_of_summable_coeff`), with the embedding `mvPolynomialToMvLaurent`;
* the form for multivariate power series over `K(x)` used in the proof of Theorem 6.7.1
  (`isAlgebraic_hsum_of_mvPowerSeries`);
* a witness that the hypotheses of Proposition 6.1.12 can hold.
-/

@[expose] public section

/-!
## Specializing variables to one preserves algebraicity

The machinery behind Proposition 6.1.12 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 168 (`EnumerativeCombinatorics.isAlgebraic_of_hasEvalOne` and its forms):
if `y = f(x₁, …, x_k)` is a Laurent series in `x₁, …, x_k` with coefficients in `K((x))`, algebraic
over `K(x)(x₁, …, x_k)`, and `f(1, …, 1)` is well defined, then `f(1, …, 1)` is algebraic over
`K(x)`.

## Main results

* `EnumerativeCombinatorics.exists_eval₂_hsum_eq_zero`: if `y` has summable
  coefficients `s` and satisfies a nonzero polynomial relation over `F[x_i : i ∈ σ]`, then
  `s.hsum` is a root of a nonzero polynomial over `F`.
* `EnumerativeCombinatorics.mvPowerSeriesToHahn`: multivariate power series as
  Hahn series over `σ → ℤ`.

## Implementation notes

As in the book, the variables are specialized to `1` one at a time. For a Hahn series `f` over an
ordered monoid `Γ` with coefficients in the Hahn series `HahnSeries Λ K` whose coefficient family
is summable, and a monotone additive map `π : Γ →+ Γ'`, the series `π_* f` with coefficients
`(π_* f)_b = ∑_{π a = b} f_a` is defined; on the subring of series with summable coefficients,
`f ↦ π_* f` is a ring homomorphism (`pushSummableHom`) preserving the total sum of the
coefficients. Specializing `x_j = 1` is `π_*` for the map setting the `j`-th exponent to `0`. If
`P(y) = 0`, one first divides `P` by the largest power of `x_j - 1` dividing it (the series
`x_j - 1` is not a zero divisor), so that `P` with `x_j = 1` is still nonzero. After all variables
are specialized the series is a constant `z`, and a nonzero coefficient of the remaining relation
gives a nonzero polynomial over `K(x)` vanishing at `z`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

namespace EnumerativeCombinatorics

open HahnSeries

/-! ### Regrouping finite sums -/

section Finsum

variable {ι κ M : Type*} [AddCommMonoid M]

/-- Regrouping a finitely supported sum along the fibres of a map `p`, restricted to the fibres
over a set `Q`. -/
theorem finsum_ite_fiber (F : ι → M) (hF : (Function.support F).Finite) (p : ι → κ)
    (Q : κ → Prop) [DecidablePred Q] [DecidableEq κ] :
    ∑ᶠ k, (if Q k then ∑ᶠ i, (if p i = k then F i else 0) else 0) =
      ∑ᶠ i, if Q (p i) then F i else 0 := by
  set T := hF.toFinset
  have hin : ∀ k, ∑ᶠ i, (if p i = k then F i else 0) = ∑ i ∈ T with p i = k, F i := by
    intro k
    rw [finsum_eq_sum_of_support_subset (s := T), Finset.sum_filter]
    intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hi
    simpa [T] using hi.2
  rw [finsum_eq_sum_of_support_subset (s := T.image p),
    finsum_eq_sum_of_support_subset (s := T)]
  · simp_rw [hin]
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := T.image p) (g := p)
      (fun i hi => Finset.mem_image_of_mem p hi)]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2, if_pos hk]
    · symm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2, if_neg hk]
  · intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hi
    simpa [T] using hi.2
  · intro k hk
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
    obtain ⟨-, hk⟩ := hk
    rw [hin] at hk
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [Finset.mem_filter] at hi
    simpa [← hi.2] using Finset.mem_image_of_mem p hi.1

/-- Regrouping a finitely supported sum along the fibres of a map `p`. -/
theorem finsum_fiber (F : ι → M) (hF : (Function.support F).Finite) (p : ι → κ)
    [DecidableEq κ] :
    ∑ᶠ k, ∑ᶠ i, (if p i = k then F i else 0) = ∑ᶠ i, F i := by
  simpa using finsum_ite_fiber F hF p (fun _ => True)

/-- A nonzero finite sum has a nonzero term. -/
theorem exists_ne_zero_of_finsum_ne_zero {F : ι → M} (h : ∑ᶠ i, F i ≠ 0) : ∃ i, F i ≠ 0 := by
  by_contra! h'
  exact h (finsum_eq_zero_of_forall_eq_zero h')

end Finsum

/-! ### Series whose coefficients form a summable family -/

section Summable

variable {Γ Γ' Λ K : Type*}
  [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [AddCommMonoid Γ'] [PartialOrder Γ'] [IsOrderedCancelAddMonoid Γ']
  [AddCommMonoid Λ] [PartialOrder Λ] [IsOrderedCancelAddMonoid Λ] [CommRing K]

/-- The coefficients of a Hahn series with coefficients in `HahnSeries Λ K` form a summable
family. -/
def HasSummableCoeff (f : HahnSeries Γ (HahnSeries Λ K)) : Prop :=
  ∃ s : SummableFamily Λ K Γ, ∀ a, s a = f.coeff a

omit [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ] [AddCommMonoid Λ]
  [IsOrderedCancelAddMonoid Λ] in
/-- A monomial `single a r` has summable coefficients. -/
theorem hasSummableCoeff_single (a : Γ) (r : HahnSeries Λ K) :
    HasSummableCoeff (single a r) := by
  classical
  exact ⟨SummableFamily.single a r, fun b => by
    simp [SummableFamily.single_toFun, coeff_single, Pi.single_apply]⟩

/-- The coefficient of `f * g` at `a`, coefficientwise, as a sum over pairs adding to `a`. -/
theorem coeff_coeff_mul [DecidableEq Γ] (f g : HahnSeries Γ (HahnSeries Λ K)) (a : Γ) (n : Λ) :
    ((f * g).coeff a).coeff n =
      ∑ᶠ q : Γ × Γ, if q.1 + q.2 = a then (f.coeff q.1 * g.coeff q.2).coeff n else 0 := by
  rw [coeff_mul, coeff_sum]
  symm
  refine (finsum_eq_sum_of_support_subset _ ?_).trans (Finset.sum_congr rfl fun q hq => ?_)
  · intro q hq
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hq
    obtain ⟨hqa, hq⟩ := hq
    simp only [Finset.mem_coe, Finset.mem_antidiagonal, mem_support]
    refine ⟨fun h => hq ?_, fun h => hq ?_, hqa⟩
    · rw [h, zero_mul, coeff_zero]
    · rw [h, mul_zero, coeff_zero]
  · rw [if_pos (Finset.mem_antidiagonal.1 hq).2.2]

/-- The product of two series with summable coefficients has summable coefficients. -/
theorem HasSummableCoeff.mul {f g : HahnSeries Γ (HahnSeries Λ K)} (hf : HasSummableCoeff f)
    (hg : HasSummableCoeff g) : HasSummableCoeff (f * g) := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  have key : ∀ a n, ((f * g).coeff a).coeff n ≠ 0 →
      ∃ q : Γ × Γ, q.1 + q.2 = a ∧ (s q.1 * t q.2).coeff n ≠ 0 := by
    intro a n h
    rw [coeff_coeff_mul] at h
    obtain ⟨q, hq⟩ := exists_ne_zero_of_finsum_ne_zero h
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hq
    exact ⟨q, hq.1, by rw [hs, ht]; exact hq.2⟩
  refine ⟨⟨fun a => (f * g).coeff a, ?_, ?_⟩, fun a => rfl⟩
  · refine (SummableFamily.isPWO_iUnion_support_prod_mul s.isPWO_iUnion_support
      t.isPWO_iUnion_support).mono ?_
    intro n hn
    simp only [Set.mem_iUnion, mem_support] at hn ⊢
    obtain ⟨a, ha⟩ := hn
    obtain ⟨q, -, hq⟩ := key a n ha
    exact ⟨q, fun h => hq (by rw [h])⟩
  · intro n
    refine ((Set.finite_coe_iff.1 (SummableFamily.finite_co_support_prod_mul s t n)).image
      (fun q => q.1 + q.2)).subset ?_
    intro a ha
    obtain ⟨q, hq, hq'⟩ := key a n ha
    exact ⟨q, hq', hq⟩

variable (Γ Λ K) in
/-- The subring of Hahn series over `Γ` with coefficients in `HahnSeries Λ K` whose coefficients
form a summable family. -/
def summableSubring : Subring (HahnSeries Γ (HahnSeries Λ K)) where
  carrier := {f | HasSummableCoeff f}
  mul_mem' := HasSummableCoeff.mul
  one_mem' := by
    rw [← single_zero_one]
    exact hasSummableCoeff_single 0 1
  add_mem' := by
    rintro f g ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s + t, fun a => by simp [hs, ht]⟩
  zero_mem' := ⟨0, fun a => by simp⟩
  neg_mem' := by
    rintro f ⟨s, hs⟩
    exact ⟨-s, fun a => by simp [hs]⟩

/-- A series lies in `summableSubring` if and only if its coefficients are summable. -/
theorem mem_summableSubring {f : HahnSeries Γ (HahnSeries Λ K)} :
    f ∈ summableSubring Γ Λ K ↔ HasSummableCoeff f := Iff.rfl

/-- A monomial `single a r` lies in `summableSubring`. -/
theorem single_mem_summableSubring (a : Γ) (r : HahnSeries Λ K) :
    single a r ∈ summableSubring Γ Λ K :=
  hasSummableCoeff_single a r

/-! ### Pushing forward along a monotone additive map -/

variable (π : Γ →+ Γ') (hπ : Monotone π)

/-- The pushforward of a Hahn series `f` whose coefficients form the summable family `s`: the
coefficient of `f` at `a` is moved to `π a`, and coefficients landing at the same point are added.
-/
noncomputable def pushSummableSeries (f : HahnSeries Γ (HahnSeries Λ K)) (s : SummableFamily Λ K Γ)
    (hs : ∀ a, s a = f.coeff a) : HahnSeries Γ' (HahnSeries Λ K) := by
  classical
  exact
  { coeff := fun b => (s.smulFamily fun a => if π a = b then (1 : K) else 0).hsum
    isPWO_support' := (f.isPWO_support.image_of_monotone hπ).mono fun b hb => by
      by_contra h
      apply hb
      ext n
      rw [SummableFamily.coeff_hsum, coeff_zero]
      refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
      rw [SummableFamily.smulFamily_toFun]
      split_ifs with hab
      · have : f.coeff a = 0 := by
          by_contra ha
          exact h ⟨a, ha, hab⟩
        rw [hs, this, smul_zero, coeff_zero]
      · rw [zero_smul, coeff_zero] }

omit [IsOrderedCancelAddMonoid Γ] [IsOrderedCancelAddMonoid Γ'] [AddCommMonoid Λ]
  [IsOrderedCancelAddMonoid Λ] in
/-- The `n`-th coefficient of the coefficient of `pushSummableSeries π hπ f s hs` at `b` is the
sum of the `n`-th coefficients of the coefficients of `f` at the points `a` with `π a = b`. -/
theorem coeff_coeff_pushSummableSeries (f : HahnSeries Γ (HahnSeries Λ K))
    (s : SummableFamily Λ K Γ) (hs : ∀ a, s a = f.coeff a) (b : Γ') (n : Λ) [DecidableEq Γ'] :
    ((pushSummableSeries π hπ f s hs).coeff b).coeff n =
      ∑ᶠ a, if π a = b then (f.coeff a).coeff n else 0 := by
  simp only [pushSummableSeries, SummableFamily.coeff_hsum, SummableFamily.smulFamily_toFun]
  refine finsum_congr fun a => ?_
  split_ifs <;> simp [hs]

/-- The pushforward `π_* f` of a series with summable coefficients. -/
noncomputable def pushSummable (f : summableSubring Γ Λ K) : HahnSeries Γ' (HahnSeries Λ K) :=
  pushSummableSeries π hπ f f.2.choose f.2.choose_spec

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The `n`-th coefficient of the coefficient of `pushSummable π hπ f` at `b` is the sum of the
`n`-th coefficients of the coefficients of `f` at the points `a` with `π a = b`. -/
theorem coeff_coeff_pushSummable (f : summableSubring Γ Λ K) (b : Γ') (n : Λ) [DecidableEq Γ'] :
    ((pushSummable π hπ f).coeff b).coeff n =
      ∑ᶠ a, if π a = b then ((f : HahnSeries Γ (HahnSeries Λ K)).coeff a).coeff n else 0 :=
  coeff_coeff_pushSummableSeries π hπ _ _ _ b n

/-- For a series with summable coefficients, only finitely many of its coefficients have a
nonzero `n`-th coefficient. -/
theorem finite_support_coeff_coeff (f : summableSubring Γ Λ K) (n : Λ) :
    (Function.support fun a => ((f : HahnSeries Γ (HahnSeries Λ K)).coeff a).coeff n).Finite := by
  obtain ⟨s, hs⟩ := f.2
  refine (s.finite_co_support' n).subset fun a ha => ?_
  change (s a).coeff n ≠ 0
  rw [hs]
  exact ha

omit [PartialOrder Γ'] [IsOrderedCancelAddMonoid Γ'] in
/-- For a series with summable coefficients, only finitely many `a` with `π a = b` have a
coefficient with nonzero `n`-th coefficient. -/
theorem finite_support_ite_coeff_coeff [DecidableEq Γ'] (f : summableSubring Γ Λ K) (b : Γ')
    (n : Λ) :
    (Function.support fun a =>
      if π a = b then ((f : HahnSeries Γ (HahnSeries Λ K)).coeff a).coeff n else 0).Finite :=
  (finite_support_coeff_coeff f n).subset fun a ha => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at ha
    exact ha.2

omit [IsOrderedCancelAddMonoid Γ'] in
/-- If the coefficient of `pushSummable π hπ f` at `b` is nonzero, then `f` has a nonzero
coefficient at some `a` with `π a = b`. -/
theorem exists_of_coeff_pushSummable_ne_zero {f : summableSubring Γ Λ K} {b : Γ'}
    (h : (pushSummable π hπ f).coeff b ≠ 0) :
    ∃ a, π a = b ∧ (f : HahnSeries Γ (HahnSeries Λ K)).coeff a ≠ 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ((pushSummable π hπ f).coeff b).coeff n ≠ 0 := by
    by_contra! h'
    exact h (by ext n; simpa using h' n)
  rw [coeff_coeff_pushSummable] at hn
  obtain ⟨a, ha⟩ := exists_ne_zero_of_finsum_ne_zero hn
  simp only [ne_eq, ite_eq_right_iff, not_forall] at ha
  exact ⟨a, ha.1, fun h0 => ha.2 (by rw [h0, coeff_zero])⟩

/-- The pushforward of a series with summable coefficients has summable coefficients. -/
theorem pushSummable_mem (f : summableSubring Γ Λ K) :
    pushSummable π hπ f ∈ summableSubring Γ' Λ K := by
  classical
  obtain ⟨s, hs⟩ := f.2
  have key : ∀ b n, ((pushSummable π hπ f).coeff b).coeff n ≠ 0 →
      ∃ a, π a = b ∧ (s a).coeff n ≠ 0 := by
    intro b n h
    rw [coeff_coeff_pushSummable] at h
    obtain ⟨a, ha⟩ := exists_ne_zero_of_finsum_ne_zero h
    simp only [ne_eq, ite_eq_right_iff, not_forall] at ha
    exact ⟨a, ha.1, by rw [hs]; exact ha.2⟩
  refine ⟨⟨fun b => (pushSummable π hπ f).coeff b, ?_, ?_⟩, fun b => rfl⟩
  · refine s.isPWO_iUnion_support.mono ?_
    intro n hn
    simp only [Set.mem_iUnion, mem_support] at hn ⊢
    obtain ⟨b, hb⟩ := hn
    obtain ⟨a, -, ha⟩ := key b n hb
    exact ⟨a, ha⟩
  · intro n
    refine ((s.finite_co_support' n).image π).subset ?_
    intro b hb
    obtain ⟨a, hab, ha⟩ := key b n hb
    exact ⟨a, ha, hab⟩

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The pushforward preserves the sum of all coefficients. -/
theorem hsum_eq_of_pushSummable (f : summableSubring Γ Λ K) (s : SummableFamily Λ K Γ)
    (hs : ∀ a, s a = (f : HahnSeries Γ (HahnSeries Λ K)).coeff a) (s' : SummableFamily Λ K Γ')
    (hs' : ∀ b, s' b = (pushSummable π hπ f).coeff b) : s'.hsum = s.hsum := by
  classical
  ext n
  rw [SummableFamily.coeff_hsum, SummableFamily.coeff_hsum]
  simp_rw [hs', coeff_coeff_pushSummable, hs]
  exact finsum_fiber _ (finite_support_coeff_coeff f n) π

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The pushforward of `0` is `0`. -/
theorem pushSummable_zero : pushSummable π hπ (0 : summableSubring Γ Λ K) = 0 := by
  classical
  ext b n
  rw [coeff_coeff_pushSummable]
  simp

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The pushforward is additive. -/
theorem pushSummable_add (f g : summableSubring Γ Λ K) :
    pushSummable π hπ (f + g) = pushSummable π hπ f + pushSummable π hπ g := by
  classical
  ext b n
  rw [coeff_coeff_pushSummable, coeff_add, coeff_add, coeff_coeff_pushSummable,
    coeff_coeff_pushSummable,
    ← finsum_add_distrib (finite_support_ite_coeff_coeff π f b n)
      (finite_support_ite_coeff_coeff π g b n)]
  refine finsum_congr fun a => ?_
  split_ifs <;> simp

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The pushforward of `1` is `1`. -/
theorem pushSummable_one : pushSummable π hπ (1 : summableSubring Γ Λ K) = 1 := by
  classical
  ext b n
  rw [coeff_coeff_pushSummable, finsum_eq_single _ 0]
  · by_cases hb : b = 0
    · subst hb
      simp
    · simp [hb, Ne.symm hb]
  · intro a ha
    simp [ha]

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The pushforward of the monomial `single a r` is `single (π a) r`. -/
theorem pushSummable_single (a : Γ) (r : HahnSeries Λ K) :
    pushSummable π hπ ⟨single a r, single_mem_summableSubring a r⟩ = single (π a) r := by
  classical
  ext b n
  rw [coeff_coeff_pushSummable, finsum_eq_single _ a]
  · by_cases hb : π a = b
    · simp [hb]
    · simp [hb, Ne.symm hb]
  · intro a' ha'
    simp [ha']

/-- The pushforward is multiplicative. -/
theorem pushSummable_mul (f g : summableSubring Γ Λ K) :
    pushSummable π hπ (f * g) = pushSummable π hπ f * pushSummable π hπ g := by
  classical
  obtain ⟨s, hs⟩ := f.2
  obtain ⟨t, ht⟩ := g.2
  have hF : ∀ n, (Function.support fun q : Γ × Γ =>
      ((f : HahnSeries Γ (HahnSeries Λ K)).coeff q.1 *
        (g : HahnSeries Γ (HahnSeries Λ K)).coeff q.2).coeff n).Finite := fun n =>
    (Set.finite_coe_iff.1 (SummableFamily.finite_co_support_prod_mul s t n)).subset
      fun q hq => by simpa [hs, ht] using hq
  have hB : ∀ c d n, ((pushSummable π hπ f).coeff c * (pushSummable π hπ g).coeff d).coeff n =
      ∑ᶠ q : Γ × Γ, if (π q.1, π q.2) = (c, d) then
        ((f : HahnSeries Γ (HahnSeries Λ K)).coeff q.1 *
          (g : HahnSeries Γ (HahnSeries Λ K)).coeff q.2).coeff n else 0 := by
    intro c d n
    simp only [pushSummable, pushSummableSeries]
    rw [← SummableFamily.hsum_mul, SummableFamily.coeff_hsum]
    refine finsum_congr fun q => ?_
    simp only [SummableFamily.mul_toFun, SummableFamily.smulFamily_toFun, Prod.mk.injEq]
    by_cases h1 : π q.1 = c <;> by_cases h2 : π q.2 = d <;>
      simp [h1, h2, f.2.choose_spec, g.2.choose_spec]
  ext b n
  rw [coeff_coeff_pushSummable, coeff_coeff_mul]
  simp_rw [Subring.coe_mul, coeff_coeff_mul, hB]
  have e1 := finsum_ite_fiber _ (hF n) (fun q : Γ × Γ => q.1 + q.2) (fun a => π a = b)
  have e2 := finsum_ite_fiber _ (hF n) (fun q : Γ × Γ => (π q.1, π q.2))
    (fun x : Γ' × Γ' => x.1 + x.2 = b)
  beta_reduce at e1 e2
  rw [e1, e2]
  simp [map_add]

/-- The pushforward `f ↦ π_* f` as a ring homomorphism on series with summable coefficients. -/
noncomputable def pushSummableHom : summableSubring Γ Λ K →+* HahnSeries Γ' (HahnSeries Λ K) where
  toFun := pushSummable π hπ
  map_one' := pushSummable_one π hπ
  map_mul' := pushSummable_mul π hπ
  map_zero' := pushSummable_zero π hπ
  map_add' := pushSummable_add π hπ

/-- `pushSummableHom π hπ` is given by `pushSummable π hπ`. -/
theorem pushSummableHom_apply (f : summableSubring Γ Λ K) :
    pushSummableHom π hπ f = pushSummable π hπ f := rfl

omit [IsOrderedCancelAddMonoid Γ'] in
/-- If `f` is the monomial `single a r`, then its pushforward is `single (π a) r`. -/
theorem pushSummable_of_eq_single {f : summableSubring Γ Λ K} {a : Γ} {r : HahnSeries Λ K}
    (h : (f : HahnSeries Γ (HahnSeries Λ K)) = single a r) :
    pushSummable π hπ f = single (π a) r := by
  obtain ⟨f, hf⟩ := f
  simp only at h
  subst h
  exact pushSummable_single π hπ a r

end Summable

/-! ### Multivariate power series as Hahn series -/

section PowerSeries

variable {σ : Type*}

/-- The embedding of exponents `σ →₀ ℕ` into `σ → ℤ`. -/
def finsuppToInt : (σ →₀ ℕ) →+ (σ → ℤ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- `finsuppToInt m` takes the value `m i` at `i`. -/
theorem finsuppToInt_apply (m : σ →₀ ℕ) (i : σ) : finsuppToInt m i = m i := rfl

/-- `finsuppToInt` is injective. -/
theorem finsuppToInt_injective : Function.Injective (finsuppToInt (σ := σ)) := by
  intro m m' h
  ext i
  simpa [finsuppToInt_apply] using congrFun h i

/-- `finsuppToInt` preserves and reflects the pointwise order. -/
theorem finsuppToInt_le_iff (m m' : σ →₀ ℕ) : finsuppToInt m ≤ finsuppToInt m' ↔ m ≤ m' := by
  rw [Finsupp.le_def, Pi.le_def]
  simp [finsuppToInt_apply]

/-- `finsuppToInt` sends the exponent `Finsupp.single i 1` to `Pi.single i 1`. -/
theorem finsuppToInt_single [DecidableEq σ] (i : σ) :
    finsuppToInt (Finsupp.single i 1) = Pi.single i 1 := by
  ext k
  by_cases h : k = i
  · subst h
    simp [finsuppToInt_apply]
  · simp [finsuppToInt_apply, h]

variable (σ) in
/-- Multivariate power series as Hahn series over `σ → ℤ`. -/
noncomputable def mvPowerSeriesToHahn [Finite σ] (R : Type*) [CommRing R] :
    MvPowerSeries σ R →+* HahnSeries (σ → ℤ) R :=
  (embDomainRingHom finsuppToInt finsuppToInt_injective finsuppToInt_le_iff).comp
    toMvPowerSeries.symm.toRingHom

variable [Finite σ] {R : Type*} [CommRing R]

/-- `mvPowerSeriesToHahn σ R` is injective. -/
theorem mvPowerSeriesToHahn_injective : Function.Injective (mvPowerSeriesToHahn σ R) :=
  embDomain_injective.comp toMvPowerSeries.symm.injective

/-- The coefficient of `mvPowerSeriesToHahn σ R f` at `finsuppToInt m` is the coefficient of `f`
at `m`. -/
theorem coeff_mvPowerSeriesToHahn_finsuppToInt (f : MvPowerSeries σ R) (m : σ →₀ ℕ) :
    (mvPowerSeriesToHahn σ R f).coeff (finsuppToInt m) = MvPowerSeries.coeff m f :=
  (embDomain_coeff (f := ⟨⟨finsuppToInt, finsuppToInt_injective⟩, finsuppToInt_le_iff _ _⟩)
    (a := m)).trans coeff_toMvPowerSeries_symm

/-- The coefficient of `mvPowerSeriesToHahn σ R f` vanishes at exponents with a negative entry,
those outside the range of `finsuppToInt`. -/
theorem coeff_mvPowerSeriesToHahn_of_notMem (f : MvPowerSeries σ R) {a : σ → ℤ}
    (ha : a ∉ Set.range (finsuppToInt (σ := σ))) : (mvPowerSeriesToHahn σ R f).coeff a = 0 :=
  embDomain_of_notMem_range (f :=⟨⟨finsuppToInt, finsuppToInt_injective⟩, finsuppToInt_le_iff _ _⟩)
    ha

/-- `mvPowerSeriesToHahn` sends constants to constants. -/
theorem mvPowerSeriesToHahn_C (r : R) :
    mvPowerSeriesToHahn σ R (MvPowerSeries.C r) = HahnSeries.C r := by
  classical
  have h : toMvPowerSeries.symm (MvPowerSeries.C r : MvPowerSeries σ R) = single 0 r := by
    ext n
    rw [coeff_toMvPowerSeries_symm, MvPowerSeries.coeff_C, coeff_single]
    split_ifs <;> rfl
  simp only [mvPowerSeriesToHahn, RingHom.comp_apply, embDomainRingHom_apply]
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h, embDomain_single, C_apply]
  simp

/-- `mvPowerSeriesToHahn` sends the variable `X i` to the monomial with exponent
`Pi.single i 1`. -/
theorem mvPowerSeriesToHahn_X [DecidableEq σ] (i : σ) :
    mvPowerSeriesToHahn σ R (MvPowerSeries.X i) = single (Pi.single i 1) 1 := by
  have h : toMvPowerSeries.symm (MvPowerSeries.X i : MvPowerSeries σ R) =
      single (Finsupp.single i 1) 1 := by
    ext n
    rw [coeff_toMvPowerSeries_symm, MvPowerSeries.coeff_X, coeff_single]
    split_ifs <;> rfl
  simp only [mvPowerSeriesToHahn, RingHom.comp_apply, embDomainRingHom_apply]
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h, embDomain_single]
  exact congrArg (fun a => single a (1 : R)) (finsuppToInt_single i)

end PowerSeries

/-! ### Specializing one variable to one -/

section Specialize

open scoped Polynomial

variable {σ Λ K F : Type*} [DecidableEq σ]
  [AddCommMonoid Λ] [PartialOrder Λ] [IsOrderedCancelAddMonoid Λ] [CommRing K] [Field F]
  (φ₀ : F →+* HahnSeries Λ K)

/-- The embedding `F[x_i : i ∈ σ] → (HahnSeries Λ K)((x_i : i ∈ σ))`, a coefficient `c` going to
`φ₀ c` and `x_i` to the monomial with exponent `e_i`. -/
noncomputable def mvPolynomialToHahn :
    MvPolynomial σ F →+* HahnSeries (σ → ℤ) (HahnSeries Λ K) :=
  MvPolynomial.eval₂Hom (HahnSeries.C.comp φ₀) fun i => single (Pi.single i 1) 1

/-- The image of a polynomial under `mvPolynomialToHahn` has summable coefficients. -/
theorem mvPolynomialToHahn_mem (p : MvPolynomial σ F) :
    mvPolynomialToHahn φ₀ p ∈ summableSubring (σ → ℤ) Λ K := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [mvPolynomialToHahn, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, C_apply]
    exact single_mem_summableSubring _ _
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    simp only [mvPolynomialToHahn, MvPolynomial.eval₂Hom_X']
    exact single_mem_summableSubring _ _

/-- `mvPolynomialToHahn` with values in the subring of series with summable coefficients. -/
noncomputable def mvPolynomialToSummable :
    MvPolynomial σ F →+* summableSubring (σ → ℤ) Λ K :=
  (mvPolynomialToHahn φ₀).codRestrict _ (mvPolynomialToHahn_mem φ₀)

variable (σ) in
/-- Setting the `j`-th exponent to `0`. -/
def updateZero (j : σ) : (σ → ℤ) →+ (σ → ℤ) where
  toFun a := Function.update a j 0
  map_zero' := by
    ext i
    by_cases h : i = j <;> simp [h]
  map_add' a b := by
    ext i
    by_cases h : i = j <;> simp [h]

/-- `updateZero σ j a` is `a` with its `j`-th entry replaced by `0`. -/
theorem updateZero_apply (j : σ) (a : σ → ℤ) : updateZero σ j a = Function.update a j 0 := rfl

/-- `updateZero σ j` is monotone. -/
theorem monotone_updateZero (j : σ) : Monotone (updateZero σ j) := by
  intro a b hab i
  by_cases h : i = j <;> simp [updateZero_apply, h, hab i]

variable (F) in
/-- The substitution `x_j ↦ 1` on polynomials. -/
noncomputable def evalOneAt (j : σ) : MvPolynomial σ F →+* MvPolynomial σ F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Function.update MvPolynomial.X j 1)

/-- Specializing `x_j = 1` commutes with the embedding of polynomials. -/
theorem pushSummableHom_comp_mvPolynomialToSummable (j : σ) :
    (pushSummableHom (updateZero σ j) (monotone_updateZero j)).comp (mvPolynomialToSummable φ₀) =
      (mvPolynomialToHahn φ₀).comp (evalOneAt F j) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, pushSummableHom_apply,
      pushSummable_of_eq_single _ _ (a := 0) (r := φ₀ r)]
    · simp [evalOneAt, mvPolynomialToHahn, C_apply]
    · simp [mvPolynomialToSummable, mvPolynomialToHahn, C_apply]
  · rw [RingHom.comp_apply, pushSummableHom_apply,
      pushSummable_of_eq_single _ _ (a := (Pi.single i 1 : σ → ℤ)) (r := 1)]
    · by_cases h : i = j
      · subst h
        have : Function.update (Pi.single i 1 : σ → ℤ) i 0 = 0 := by
          ext k
          by_cases hk : k = i <;> simp [hk]
        simp [evalOneAt, updateZero_apply, this]
      · have : Function.update (Pi.single i 1 : σ → ℤ) j 0 = (Pi.single i 1 : σ → ℤ) := by
          ext k
          by_cases hk : k = j <;> simp [hk, Ne.symm h]
        simp [evalOneAt, updateZero_apply, mvPolynomialToHahn, Function.update_of_ne h, this]
    · simp [mvPolynomialToSummable, mvPolynomialToHahn]

/-- The series `x_j - 1` is not a zero divisor. -/
theorem eq_zero_of_single_sub_one_mul_eq_zero {R : Type*} [Ring R] (j : σ)
    {h : HahnSeries (σ → ℤ) R} (H : (single (Pi.single j (1 : ℤ)) (1 : R) - 1) * h = 0) :
    h = 0 := by
  have hsh : ∀ a, h.coeff (a + Pi.single j 1) = h.coeff a := by
    intro a
    have := congrArg (fun x => x.coeff (a + Pi.single j 1)) H
    simp only [sub_mul, one_mul, coeff_sub, coeff_single_mul_add, coeff_zero] at this
    exact (sub_eq_zero.1 this).symm
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, h.coeff a ≠ 0 := by
    by_contra! h'
    exact hne (by ext a; simpa using h' a)
  have hdown : ∀ m : ℕ, h.coeff (a - (m : ℤ) • Pi.single j 1) ≠ 0 := by
    intro m
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      rw [← hsh]
      convert ih using 2
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  obtain ⟨m, k, hmk, hle⟩ := Set.PartiallyWellOrderedOn.exists_lt h.isPWO_support
    (f := fun m : ℕ => a - (m : ℤ) • Pi.single j 1) hdown
  have := hle j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    sub_le_sub_iff_left, Nat.cast_le] at this
  omega

/-- No power of the series `x_j - 1` is a zero divisor. -/
theorem eq_zero_of_single_sub_one_pow_mul_eq_zero {R : Type*} [Ring R] (j : σ) (m : ℕ)
    {h : HahnSeries (σ → ℤ) R} (H : (single (Pi.single j (1 : ℤ)) (1 : R) - 1) ^ m * h = 0) :
    h = 0 := by
  induction m generalizing h with
  | zero => simpa using H
  | succ m ih =>
    rw [pow_succ, mul_assoc] at H
    exact eq_zero_of_single_sub_one_mul_eq_zero j (ih H)

/-- `x_j - 1` divides `q - q(x_j = 1)` for every polynomial `q`. -/
theorem X_sub_one_dvd_sub_evalOneAt (j : σ) (q : MvPolynomial σ F) :
    (MvPolynomial.X j - 1) ∣ q - evalOneAt F j q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [evalOneAt]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul]
    have e : p * MvPolynomial.X i - evalOneAt F j p * evalOneAt F j (MvPolynomial.X i) =
        (p - evalOneAt F j p) * MvPolynomial.X i +
          evalOneAt F j p * (MvPolynomial.X i - evalOneAt F j (MvPolynomial.X i)) := by ring
    rw [e]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    by_cases h : i = j
    · subst h
      simp [evalOneAt]
    · simp [evalOneAt, Function.update_of_ne h]

/-- The key step (p. 168): if `y` has summable coefficients and satisfies a nonzero polynomial
relation over `F[x_i : i ∈ σ]`, then so does its specialization `x_j = 1`. -/
theorem exists_eval₂_pushSummable_eq_zero (j : σ) (y : summableSubring (σ → ℤ) Λ K)
    {P : (MvPolynomial σ F)[X]} (hP : P ≠ 0)
    (hPy : P.eval₂ (mvPolynomialToHahn φ₀) (y : HahnSeries (σ → ℤ) (HahnSeries Λ K)) = 0) :
    ∃ Q : (MvPolynomial σ F)[X], Q ≠ 0 ∧
      Q.eval₂ (mvPolynomialToHahn φ₀) (pushSummableHom (updateZero σ j) (monotone_updateZero j) y) =
        0 := by
  have hc : ¬IsUnit (Polynomial.C (MvPolynomial.X j - 1 : MvPolynomial σ F)) := by
    rw [Polynomial.isUnit_C]
    intro hu
    have := hu.map (MvPolynomial.eval fun _ : σ => (1 : F))
    simp at this
  obtain ⟨m, Q, hQ, rfl⟩ := WfDvdMonoid.max_power_factor' hP hc
  have hQy : Q.eval₂ (mvPolynomialToHahn φ₀) (y : HahnSeries (σ → ℤ) (HahnSeries Λ K)) = 0 := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C] at hPy
    refine eq_zero_of_single_sub_one_pow_mul_eq_zero j m ?_
    simpa [mvPolynomialToHahn] using hPy
  refine ⟨Q.map (evalOneAt F j), ?_, ?_⟩
  · intro h0
    apply hQ
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun p => p.coeff i) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    simpa [this] using X_sub_one_dvd_sub_evalOneAt j (Q.coeff i)
  · have h1 : Q.eval₂ (mvPolynomialToSummable φ₀) y = 0 := by
      apply Subtype.ext
      have : (summableSubring (σ → ℤ) Λ K).subtype (Q.eval₂ (mvPolynomialToSummable φ₀) y) =
          Q.eval₂ (mvPolynomialToHahn φ₀) (y : HahnSeries (σ → ℤ) (HahnSeries Λ K)) := by
        rw [Polynomial.hom_eval₂]
        rfl
      exact this.trans hQy
    have := congrArg (pushSummableHom (updateZero σ j) (monotone_updateZero j)) h1
    rwa [Polynomial.hom_eval₂, map_zero, pushSummableHom_comp_mvPolynomialToSummable,
      ← Polynomial.eval₂_map] at this

/-- A relation `P(c) = 0` for a constant series `c` gives a nonzero polynomial over `F` vanishing
at `c`. -/
theorem exists_eval₂_eq_zero_of_eval₂_C_eq_zero [Finite σ] {P : (MvPolynomial σ F)[X]}
    (hP : P ≠ 0) {w : HahnSeries Λ K}
    (h : P.eval₂ (mvPolynomialToHahn φ₀) (HahnSeries.C w) = 0) :
    ∃ q : F[X], q ≠ 0 ∧ q.eval₂ φ₀ w = 0 := by
  let κ := (mvPowerSeriesToHahn σ (HahnSeries Λ K)).comp
    (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ))
  have hκ : Function.Injective κ :=
    mvPowerSeriesToHahn_injective.comp (MvPolynomial.coe_injective σ _)
  have hι : mvPolynomialToHahn φ₀ = κ.comp (MvPolynomial.map φ₀) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [κ, mvPolynomialToHahn, mvPowerSeriesToHahn_C]
    · simp [κ, mvPolynomialToHahn, mvPowerSeriesToHahn_X]
  have hCw : κ (MvPolynomial.C w) = HahnSeries.C w := by
    simp [κ, mvPowerSeriesToHahn_C]
  have h' : P.eval₂ (MvPolynomial.map φ₀) (MvPolynomial.C w) = 0 := by
    apply hκ
    rw [map_zero, Polynomial.hom_eval₂, ← hι, hCw, h]
  obtain ⟨i0, hi0⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra! h0
    exact hP (Polynomial.ext fun i => by simpa using h0 i)
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hi0
  refine ⟨∑ i ∈ P.support, Polynomial.monomial i (MvPolynomial.coeff m (P.coeff i)), ?_, ?_⟩
  · intro h0
    have := congrArg (fun q => q.coeff i0) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, hi0, not_false_eq_true,
      if_true] at this
    exact hm this
  · rw [Polynomial.eval₂_finsetSum]
    simp_rw [Polynomial.eval₂_monomial]
    have := congrArg (MvPolynomial.coeff m) h'
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, MvPolynomial.coeff_sum] at this
    have hcm : ∀ (p : MvPolynomial σ (HahnSeries Λ K)) (a : HahnSeries Λ K),
        MvPolynomial.coeff m (p * MvPolynomial.C a) = MvPolynomial.coeff m p * a := fun p a => by
      rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
    simpa only [← MvPolynomial.C_pow, hcm, MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
      using this

/-- Specializing the variables in a finite set `S` to `1` preserves the existence of a nonzero
polynomial relation, the summability of the coefficients and their sum. -/
theorem exists_specialize_finset {y : HahnSeries (σ → ℤ) (HahnSeries Λ K)}
    (s : SummableFamily Λ K (σ → ℤ)) (hs : ∀ a, s a = y.coeff a) {P : (MvPolynomial σ F)[X]}
    (hP : P ≠ 0) (hPy : P.eval₂ (mvPolynomialToHahn φ₀) y = 0) (S : Finset σ) :
    ∃ y' : summableSubring (σ → ℤ) Λ K, ∃ s' : SummableFamily Λ K (σ → ℤ),
      (∀ a, s' a = (y' : HahnSeries (σ → ℤ) (HahnSeries Λ K)).coeff a) ∧ s'.hsum = s.hsum ∧
      (∀ a, (y' : HahnSeries (σ → ℤ) (HahnSeries Λ K)).coeff a ≠ 0 → ∀ i ∈ S, a i = 0) ∧
      ∃ P' : (MvPolynomial σ F)[X], P' ≠ 0 ∧
        P'.eval₂ (mvPolynomialToHahn φ₀) (y' : HahnSeries (σ → ℤ) (HahnSeries Λ K)) = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨y, s, hs⟩, s, hs, rfl, by simp, P, hP, hPy⟩
  | insert j S hj ih =>
    obtain ⟨y', s', hs', hsum, hsupp, P', hP', hP'y⟩ := ih
    obtain ⟨Q, hQ, hQy⟩ := exists_eval₂_pushSummable_eq_zero φ₀ j y' hP' hP'y
    obtain ⟨t, ht⟩ := pushSummable_mem (updateZero σ j) (monotone_updateZero j) y'
    refine ⟨⟨_, pushSummable_mem (updateZero σ j) (monotone_updateZero j) y'⟩, t, ht, ?_, ?_, Q, hQ,
      hQy⟩
    · rw [hsum_eq_of_pushSummable _ _ y' s' hs' t ht, hsum]
    · intro b hb i hi
      obtain ⟨a, rfl, ha⟩ :=
        exists_of_coeff_pushSummable_ne_zero (updateZero σ j) (monotone_updateZero j) hb
      by_cases hij : i = j
      · subst hij
        simp [updateZero_apply]
      · simp [updateZero_apply, Function.update_of_ne hij,
          hsupp a ha i ((Finset.mem_insert.1 hi).resolve_left hij)]

/-- If `y` has summable coefficients `s` and satisfies a nonzero polynomial relation over
`F[x_i : i ∈ σ]`, then `s.hsum` is a root of a nonzero polynomial over `F`. -/
theorem exists_eval₂_hsum_eq_zero [Finite σ] {y : HahnSeries (σ → ℤ) (HahnSeries Λ K)}
    (s : SummableFamily Λ K (σ → ℤ)) (hs : ∀ a, s a = y.coeff a) {P : (MvPolynomial σ F)[X]}
    (hP : P ≠ 0) (hPy : P.eval₂ (mvPolynomialToHahn φ₀) y = 0) :
    ∃ q : F[X], q ≠ 0 ∧ q.eval₂ φ₀ s.hsum = 0 := by
  have := Fintype.ofFinite σ
  obtain ⟨y', s', hs', hsum, hsupp, P', hP', hP'y⟩ :=
    exists_specialize_finset φ₀ s hs hP hPy Finset.univ
  have hzero : ∀ a, a ≠ 0 → (y' : HahnSeries (σ → ℤ) (HahnSeries Λ K)).coeff a = 0 := by
    intro a ha
    by_contra h
    exact ha (funext fun i => hsupp a h i (Finset.mem_univ i))
  have hy' : (y' : HahnSeries (σ → ℤ) (HahnSeries Λ K)) =
      HahnSeries.C ((y' : HahnSeries (σ → ℤ) (HahnSeries Λ K)).coeff 0) := by
    refine HahnSeries.ext (funext fun a => ?_)
    rw [C_apply, coeff_single]
    split_ifs with h
    · rw [h]
    · exact hzero a h
  have hw : s.hsum = (y' : HahnSeries (σ → ℤ) (HahnSeries Λ K)).coeff 0 := by
    rw [← hsum]
    ext n
    rw [SummableFamily.coeff_hsum, finsum_eq_single _ 0, hs']
    intro a ha
    rw [hs', hzero a ha, coeff_zero]
  rw [hw]
  rw [hy'] at hP'y
  exact exists_eval₂_eq_zero_of_eval₂_C_eq_zero φ₀ hP' hP'y

end Specialize

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

open scoped RatFunc

variable {K : Type*} [Field K]

/-! ### Proposition 6.1.12 -/

/-- **Proposition 6.1.12** (p. 168), for any field `K`. Let `y = ∑_α c_α(x) x₁^{α₁} ⋯ x_k^{α_k}` be
a Laurent series in `x₁, …, x_k` with coefficients in `K(x)` (6.13) such that `f(1, …, 1)` is well
defined and equal to `z ∈ K((x))`, and suppose `y` is algebraic over `K(x)(x₁, …, x_k)`: there is a
nonzero polynomial `P` with coefficients in `K(x)[x₁, …, x_k]` with `P(y) = 0`. Then
`z = f(1, …, 1)` is algebraic over `K(x)`. -/
@[enumerative_combinatorics "prop_6_1_12"]
theorem isAlgebraic_of_hasEvalOne {k : ℕ} {y : HahnSeries (Fin k → ℤ) (RatFunc K)}
    {z : LaurentSeries K} (hz : HasEvalOne y z)
    (hy : ∃ P : (MvPolynomial (Fin k) (RatFunc K))[X], P ≠ 0 ∧
      P.eval₂ (mvPolynomialToLaurent K k) y = 0) :
    IsAlgebraic (RatFunc K) z := by
  obtain ⟨s, hs, rfl⟩ := hz
  obtain ⟨P, hP, hPy⟩ := hy
  let φ₀ := algebraMap (RatFunc K) (LaurentSeries K)
  let M : HahnSeries (Fin k → ℤ) (RatFunc K) →+* HahnSeries (Fin k → ℤ) (LaurentSeries K) :=
    { toFun := fun x => x.map φ₀
      map_one' := HahnSeries.map_one φ₀.toMonoidWithZeroHom
      map_mul' := fun x y => HahnSeries.map_mul φ₀.toNonUnitalRingHom
      map_zero' := HahnSeries.map_zero φ₀.toZeroHom
      map_add' := fun x y => HahnSeries.map_add φ₀.toAddMonoidHom }
  have hM : (MvPolynomial.eval₂Hom (HahnSeries.C.comp φ₀)
      fun i => HahnSeries.single (Pi.single i 1) 1) = M.comp (mvPolynomialToLaurent K k) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [mvPolynomialToLaurent, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      exact (HahnSeries.map_C r φ₀).symm
    · simp only [mvPolynomialToLaurent, MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
      exact ((HahnSeries.map_single φ₀.toZeroHom).trans (by simp)).symm
  have hPy' : P.eval₂ (mvPolynomialToHahn φ₀) (M y) = 0 := by
    change P.eval₂ (MvPolynomial.eval₂Hom (HahnSeries.C.comp φ₀)
      fun i => HahnSeries.single (Pi.single i 1) 1) (M y) = 0
    rw [hM, ← Polynomial.hom_eval₂, hPy, map_zero]
  obtain ⟨q, hq, hqz⟩ := exists_eval₂_hsum_eq_zero φ₀ (y := M y) s
    (fun α => (hs α).trans rfl) hP hPy'
  exact ⟨q, hq, by rwa [Polynomial.aeval_def]⟩

/-- The hypotheses of Proposition 6.1.12 can hold: `y = 0` is algebraic (it is a root of `P = X`)
and `f(1, …, 1) = 0` is well defined. -/
@[enumerative_combinatorics "lem_6_1_p168_eval_one_witness"]
theorem exists_hasEvalOne_isAlgebraic (k : ℕ) :
    ∃ (y : HahnSeries (Fin k → ℤ) (RatFunc K)) (z : LaurentSeries K), HasEvalOne y z ∧
      ∃ P : (MvPolynomial (Fin k) (RatFunc K))[X], P ≠ 0 ∧
        P.eval₂ (mvPolynomialToLaurent K k) y = 0 :=
  ⟨0, 0, ⟨0, fun _ => by simp, by simp⟩, X, X_ne_zero, by simp⟩

/-! ### Coefficients in `K((x))` -/

variable (K) in
/-- The embedding `K(x)[x₁, …, x_k] → K((x))((x₁, …, x_k))`, the polynomial ring into the Laurent
series in `x₁, …, x_k` with coefficients in `K((x))`: a coefficient `c ∈ K(x)` goes to its Laurent
expansion and `xᵢ` to the monomial with exponent `eᵢ`. -/
noncomputable def mvPolynomialToMvLaurent (k : ℕ) :
    MvPolynomial (Fin k) (RatFunc K) →+* HahnSeries (Fin k → ℤ) (LaurentSeries K) :=
  MvPolynomial.eval₂Hom (HahnSeries.C.comp (algebraMap (RatFunc K) (LaurentSeries K)))
    fun i => HahnSeries.single (Pi.single i 1) 1

/-- The form of Proposition 6.1.12 with coefficients in `K((x))` (p. 168), through which the book's
induction on `k` runs. Let `y = ∑_α c_α x₁^{α₁} ⋯ x_k^{α_k}` be a Laurent series in `x₁, …, x_k`
with coefficients `c_α ∈ K((x))` such that the family `(c_α)_α` is summable with sum `z`, and
suppose there is a nonzero polynomial `P` with coefficients in `K(x)[x₁, …, x_k]` with `P(y) = 0`.
Then `z` is algebraic over `K(x)`. -/
@[enumerative_combinatorics "lem_6_1_p168_eval_one_general"]
theorem isAlgebraic_of_summable_coeff {k : ℕ} {y : HahnSeries (Fin k → ℤ) (LaurentSeries K)}
    (s : HahnSeries.SummableFamily ℤ K (Fin k → ℤ)) (hs : ∀ α, s α = y.coeff α)
    (hy : ∃ P : (MvPolynomial (Fin k) (RatFunc K))[X], P ≠ 0 ∧
      P.eval₂ (mvPolynomialToMvLaurent K k) y = 0) :
    IsAlgebraic (RatFunc K) s.hsum := by
  obtain ⟨P, hP, hPy⟩ := hy
  obtain ⟨q, hq, hqz⟩ := exists_eval₂_hsum_eq_zero
    (algebraMap (RatFunc K) (LaurentSeries K)) s hs hP hPy
  exact ⟨q, hq, by rwa [Polynomial.aeval_def]⟩

/-! ### Multivariate power series -/

/-- Proposition 6.1.12 for multivariate power series (the form used in the proof of Theorem 6.7.1,
p. 210). Let `σ` be a finite set of variables and `y ∈ K(x)[[σ]]` a power series with coefficients
in `K(x)` that is algebraic over `K(x)[σ]`. If the family of the coefficients of `y`, regarded as
Laurent series in `x`, is summable (so that `y` evaluated at all variables equal to `1` is well
defined), then its sum is algebraic over `K(x)`. -/
@[enumerative_combinatorics "lem_6_1_p168_eval_one_powerSeries"]
theorem isAlgebraic_hsum_of_mvPowerSeries {σ : Type*} [Finite σ]
    {y : MvPowerSeries σ (RatFunc K)} (hy : IsAlgebraic (MvPolynomial σ (RatFunc K)) y)
    (F : HahnSeries.SummableFamily ℤ K (σ →₀ ℕ))
    (hF : ∀ α, F α = ((MvPowerSeries.coeff α y : RatFunc K) : LaurentSeries K)) :
    IsAlgebraic (RatFunc K) F.hsum := by
  classical
  obtain ⟨p, hp, hpy⟩ := hy
  let φ₀ := algebraMap (RatFunc K) (LaurentSeries K)
  let Θ := (mvPowerSeriesToHahn σ (LaurentSeries K)).comp (MvPowerSeries.map φ₀)
  let E : (σ →₀ ℕ) ↪ (σ → ℤ) :=
    ⟨finsuppToInt, finsuppToInt_injective⟩
  have hs : ∀ a, (F.embDomain E) a = (Θ y).coeff a := by
    intro a
    by_cases ha : a ∈ Set.range E
    · obtain ⟨m, rfl⟩ := ha
      rw [HahnSeries.SummableFamily.embDomain_image, hF]
      exact (coeff_mvPowerSeriesToHahn_finsuppToInt _ m).trans
        (MvPowerSeries.coeff_map φ₀ m y) |>.symm
    · rw [HahnSeries.SummableFamily.embDomain_of_notMem_range _ _ ha]
      exact (coeff_mvPowerSeriesToHahn_of_notMem _ ha).symm
  have hΘ : Θ.comp (algebraMap (MvPolynomial σ (RatFunc K)) (MvPowerSeries σ (RatFunc K))) =
      mvPolynomialToHahn φ₀ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · change mvPowerSeriesToHahn σ _ (MvPowerSeries.map φ₀
          ((MvPolynomial.C r : MvPolynomial σ (RatFunc K)) : MvPowerSeries σ (RatFunc K))) = _
      rw [MvPolynomial.coe_C, MvPowerSeries.map_C, mvPowerSeriesToHahn_C]
      simp [mvPolynomialToHahn]
    · change mvPowerSeriesToHahn σ _ (MvPowerSeries.map φ₀
          ((MvPolynomial.X i : MvPolynomial σ (RatFunc K)) : MvPowerSeries σ (RatFunc K))) = _
      rw [MvPolynomial.coe_X, MvPowerSeries.map_X, mvPowerSeriesToHahn_X]
      simp [mvPolynomialToHahn]
  have hPy : p.eval₂ (mvPolynomialToHahn φ₀) (Θ y) = 0 := by
    rw [← hΘ, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpy, map_zero]
  obtain ⟨q, hq, hqz⟩ := exists_eval₂_hsum_eq_zero φ₀ (F.embDomain E) hs hp hPy
  rw [HahnSeries.SummableFamily.hsum_embDomain] at hqz
  exact ⟨q, hq, by rwa [Polynomial.aeval_def]⟩

end EnumerativeCombinatorics
