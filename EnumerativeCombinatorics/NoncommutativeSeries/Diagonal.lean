/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.EvalOne
public import EnumerativeCombinatorics.NoncommutativeSeries.FreeGroupIdentitySeries
public import EnumerativeCombinatorics.NoncommutativeSeries.Hadamard
public import EnumerativeCombinatorics.NoncommutativeSeries.Jacobian

/-!
# Noncommutative diagonals (Theorem 6.7.1)

Section 6.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 209-210: for a
rational series `S(x₁, …, x_k, y₁, …, y_k)` with coefficients in `K(t)` ((6.52)), the coefficient
`[u]S(X, X⁻¹)` of a noncommutative Laurent monomial `u` in the specialization `yᵢ ↦ xᵢ⁻¹`, when it
exists in `K((t))`, is algebraic over `K(t)` (Theorem 6.7.1).

The alphabet `X ∪ Y` is `α ⊕ α` (`Sum.inl a` is `x_a`, `Sum.inr a` is `y_a`), Laurent monomials
are elements of `FreeGroup α`, `K(t) ⊆ K((t))` is the scoped algebra `RatFunc K → LaurentSeries K`,
and the coefficient `[u]S(X, X⁻¹)` is the sum `F.hsum` of a summable family `F` of Laurent series
indexed by the words `w` with `w(X, X⁻¹) = u`, with `F w = ⟨S, w⟩`.

The proof reduces to `u = 1` (`T = w₀ S` for a word `w₀` with `w₀(X, X⁻¹) = u⁻¹`), writes
`[1]S(X, X⁻¹)` as the sum of all coefficients of `φ(S ⊙ Δ)`, and applies Proposition 6.6.12,
Example 6.6.8, Theorem 6.6.10 and the power-series form of Proposition 6.1.12.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open NCPowerSeries

open scoped RatFunc

noncomputable section

variable {α K : Type*} [Field K]

/-- Every polynomial `S ∈ K(t)⟨X, Y⟩` has a well-defined specialization `S(X, X⁻¹)`: each fibre
`{w : w(X, X⁻¹) = u}` carries only finitely many nonzero coefficients, so the family is summable
(p. 209). In particular `IsLaurentSpecializable` is satisfiable. -/
@[enumerative_combinatorics "lem_6_7_p209_laurent_specializable_witness"]
theorem isLaurentSpecializable_of_mem_polynomials {S : NCPowerSeries (α ⊕ α) (RatFunc K)}
    (hS : S ∈ (polynomials : Subalgebra (RatFunc K) (NCPowerSeries (α ⊕ α) (RatFunc K)))) :
    IsLaurentSpecializable S := by
  intro u
  have hfin : (Function.support fun w : wordsOver u =>
      algebraMap (RatFunc K) (LaurentSeries K) (coeff w.1 S)).Finite :=
    (hS.preimage Subtype.val_injective.injOn).subset fun w hw h => hw (by simp [coeff, h])
  exact ⟨HahnSeries.SummableFamily.ofFinsupp (Finsupp.ofSupportFinite _ hfin), fun w => rfl⟩

/-- Every noncommutative Laurent monomial `u` is `w(X, X⁻¹)` for some word `w` in the letters
`x_a`, `y_a`: `w ↦ w(X, X⁻¹)` is onto the free group (used to read `T = u⁻¹S`, p. 210). -/
@[enumerative_combinatorics "lem_6_7_p210_word_surjective"]
theorem wordToFreeGroup_surjective : Function.Surjective (wordToFreeGroup (α := α)) := by
  intro u
  induction u using FreeGroup.induction_on with
  | C1 => exact ⟨1, map_one _⟩
  | of a => exact ⟨FreeMonoid.of (Sum.inl a), by simp [wordToFreeGroup, letterToFreeGroup]⟩
  | inv_of a _ =>
    exact ⟨FreeMonoid.of (Sum.inr a), by simp [wordToFreeGroup, letterToFreeGroup]⟩
  | mul u v hu hv =>
    obtain ⟨w, rfl⟩ := hu
    obtain ⟨w', rfl⟩ := hv
    exact ⟨w * w', map_mul _ _ _⟩

/-- A word times a rational series is rational: `T = w₀ S` is rational when `S` is (p. 210,
"`T` is clearly rational when `S` is"). -/
@[enumerative_combinatorics "lem_6_7_p210_rational_word_mul"]
theorem NCPowerSeries.IsRational.ofWord_mul {X L : Type*} [Field L] {S : NCPowerSeries X L}
    (hS : S.IsRational) (w₀ : FreeMonoid X) : (ofWord w₀ * S).IsRational := by
  have hw₀ : (ofWord w₀ : NCPowerSeries X L) ∈ (polynomials : Subalgebra L _) :=
    (Set.finite_singleton w₀).subset fun w hw => by
      by_contra h
      exact hw (if_neg h)
  exact Subalgebra.mul_mem _ (polynomials_le_ratSubalgebra hw₀) hS

/-- The coefficient of `w₀ v` in `w₀ S` is the coefficient of `v` in `S`. -/
theorem NCPowerSeries.coeff_mul_ofWord_mul {X L : Type*} [Semiring L] (S : NCPowerSeries X L)
    (w₀ v : FreeMonoid X) : coeff (w₀ * v) (ofWord w₀ * S) = coeff v S := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (w₀, v)]
  · change (if w₀ = w₀ then (1 : L) else 0) * coeff v S = coeff v S
    rw [if_pos rfl, one_mul]
  · rintro ⟨a, b⟩ hp hne
    replace hp : a * b = w₀ * v := mem_splits.mp hp
    have ha : a ≠ w₀ := by
      rintro rfl
      exact hne (by rw [mul_left_cancel hp])
    change (if a = w₀ then (1 : L) else 0) * coeff b S = 0
    rw [if_neg ha, zero_mul]
  · exact fun h => (h (mem_splits.mpr rfl)).elim

/-- The coefficient in `w₀ S` of a word that does not start with `w₀` is `0`. -/
theorem NCPowerSeries.coeff_ofWord_mul_of_forall_ne {X L : Type*} [Semiring L]
    (S : NCPowerSeries X L) {w₀ w : FreeMonoid X} (h : ∀ v, w ≠ w₀ * v) :
    coeff w (ofWord w₀ * S) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mem_splits] at hp
  have ha : p.1 ≠ w₀ := by
    rintro ha
    exact h p.2 (by rw [← hp, ha])
  change (if p.1 = w₀ then (1 : L) else 0) * coeff p.2 S = 0
  rw [if_neg ha, zero_mul]

/-- Summing a summable family over the finite fibres of a map `c` (the fibre over `k` given as
the finite set `t k`) gives a summable family with the same sum. -/
theorem _root_.HahnSeries.SummableFamily.exists_sum_fiber {Γ R ι κ : Type*} [PartialOrder Γ]
    [AddCommMonoid R] (H : HahnSeries.SummableFamily Γ R ι) (c : ι → κ) (t : κ → Finset ι)
    (ht : ∀ i k, i ∈ t k ↔ c i = k) :
    ∃ G : HahnSeries.SummableFamily Γ R κ, (∀ k, G k = ∑ i ∈ t k, H i) ∧ G.hsum = H.hsum := by
  classical
  have hcoeff : ∀ k g, (∑ i ∈ t k, H i).coeff g = ∑ i ∈ t k, (H i).coeff g := fun k g =>
    HahnSeries.coeff_sum ..
  refine ⟨⟨fun k => ∑ i ∈ t k, H i, ?_, fun g => ?_⟩, fun k => rfl, ?_⟩
  · refine H.isPWO_iUnion_support.mono (Set.iUnion_subset fun k x hx => ?_)
    rw [HahnSeries.mem_support, hcoeff] at hx
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  · refine ((H.finite_co_support g).image c).subset fun k hk => ?_
    rw [Set.mem_ofPred_eq, hcoeff] at hk
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    exact ⟨i, hne, (ht i k).1 hi⟩
  · ext g
    simp only [HahnSeries.SummableFamily.coeff_hsum, HahnSeries.SummableFamily.coe_mk, hcoeff]
    have hfin : (Function.support fun i => (H i).coeff g).Finite := H.finite_co_support g
    set s := hfin.toFinset
    have hs : ∀ i, i ∈ s ↔ (H i).coeff g ≠ 0 := fun i => by
      simp [s, Set.Finite.mem_toFinset]
    rw [finsum_eq_sum_of_support_subset (s := s.image c), finsum_eq_sum_of_support_subset
      (s := s), ← Finset.sum_fiberwise_of_maps_to (g := c) (t := s.image c)
      (fun i hi => Finset.mem_image_of_mem c hi)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      refine (Finset.sum_subset (fun i hi => ?_) fun i hi hi' => ?_).symm
      · exact (ht i k).2 (Finset.mem_filter.1 hi).2
      · by_contra hne
        exact hi' (Finset.mem_filter.2 ⟨(hs i).2 hne, (ht i k).1 hi⟩)
    · exact fun i hi => (hs i).2 hi
    · intro k hk
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      exact Finset.mem_image.2 ⟨i, (hs i).2 hne, (ht i k).1 hi⟩

/-- The shift `[u]S(X, X⁻¹) = [1]T(X, X⁻¹)` with `T = u⁻¹S` (p. 210), read with `u⁻¹` a word
`w₀` with `w₀(X, X⁻¹) = u⁻¹` and `T = w₀ S`: a summable family of the coefficients of `S` over
the words above `u` gives a summable family of the coefficients of `w₀ S` over the words above
`1`, with the same sum. -/
@[enumerative_combinatorics "lem_6_7_p210_shift_to_one"]
theorem exists_summableFamily_wordsOver_one_ofWord_mul (S : NCPowerSeries (α ⊕ α) (RatFunc K))
    {u : FreeGroup α} {w₀ : FreeMonoid (α ⊕ α)} (hw₀ : wordToFreeGroup w₀ = u⁻¹)
    (F : HahnSeries.SummableFamily ℤ K (wordsOver u))
    (hF : ∀ w, F w = algebraMap (RatFunc K) (LaurentSeries K) (coeff w.1 S)) :
    ∃ G : HahnSeries.SummableFamily ℤ K (wordsOver (1 : FreeGroup α)),
      (∀ w, G w = algebraMap (RatFunc K) (LaurentSeries K) (coeff w.1 (ofWord w₀ * S))) ∧
        G.hsum = F.hsum := by
  let e : wordsOver u ↪ wordsOver (1 : FreeGroup α) :=
    ⟨fun v => ⟨w₀ * v.1, by rw [map_mul, hw₀, v.2, inv_mul_cancel]⟩, fun v v' h =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h))⟩
  refine ⟨F.embDomain e, fun w => ?_, F.hsum_embDomain e⟩
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    rw [HahnSeries.SummableFamily.embDomain_image, hF]
    exact congrArg _ (coeff_mul_ofWord_mul S w₀ v.1).symm
  · rw [HahnSeries.SummableFamily.embDomain_of_notMem_range _ _ hw,
      coeff_ofWord_mul_of_forall_ne, map_zero]
    intro v hv
    have h1 := w.2
    rw [hv, map_mul, hw₀] at h1
    exact hw ⟨⟨v, (inv_mul_eq_one.mp h1).symm⟩, Subtype.ext hv.symm⟩

/-- `[1]S(X, X⁻¹)` is the sum of all coefficients of the Hadamard product `S ⊙ Δ` (p. 210): a
summable family of the coefficients of `S` over the words above `1` gives a summable family of
the coefficients of `S ⊙ Δ` over all words, with the same sum. -/
@[enumerative_combinatorics "lem_6_7_p210_hadamard_coeff_sum"]
theorem exists_summableFamily_coeff_hadamard (S : NCPowerSeries (α ⊕ α) (RatFunc K))
    (F : HahnSeries.SummableFamily ℤ K (wordsOver (1 : FreeGroup α)))
    (hF : ∀ w, F w = algebraMap (RatFunc K) (LaurentSeries K) (coeff w.1 S)) :
    ∃ H : HahnSeries.SummableFamily ℤ K (FreeMonoid (α ⊕ α)),
      (∀ w, H w = algebraMap (RatFunc K) (LaurentSeries K)
        (coeff w (S.hadamard (ofLanguage (RatFunc K) (freeGroupIdentityLanguage α))))) ∧
        H.hsum = F.hsum := by
  classical
  let e : wordsOver (1 : FreeGroup α) ↪ FreeMonoid (α ⊕ α) := Function.Embedding.subtype _
  refine ⟨F.embDomain e, fun w => ?_, F.hsum_embDomain e⟩
  have hcoeff : coeff w (S.hadamard (ofLanguage (RatFunc K) (freeGroupIdentityLanguage α))) =
      coeff w S * if wordToFreeGroup w = 1 then 1 else 0 := by
    have hmem : w.toList ∈ freeGroupIdentityLanguage α ↔ wordToFreeGroup w = 1 := by
      change wordToFreeGroup (FreeMonoid.ofList w.toList) = 1 ↔ _
      rw [FreeMonoid.ofList_toList]
    change coeff w S * (if w.toList ∈ freeGroupIdentityLanguage α then 1 else 0) = _
    simp only [hmem]
  rw [hcoeff]
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    have hv : wordToFreeGroup (e v) = 1 := v.2
    rw [HahnSeries.SummableFamily.embDomain_image, hF, if_pos hv, mul_one]
    rfl
  · rw [HahnSeries.SummableFamily.embDomain_of_notMem_range _ _ hw, if_neg, mul_zero, map_zero]
    exact fun h => hw ⟨⟨w, h⟩, rfl⟩

/-- The sum of all coefficients of a series `T ∈ K(t)⟨⟨X⟩⟩` is also the sum of all coefficients
of its abelianization `φ(T)` (p. 210): a summable family of the coefficients `⟨T, w⟩` over the
words gives a summable family of the coefficients of `φ(T)` over the monomials, with the same
sum. -/
@[enumerative_combinatorics "lem_6_7_p210_abelianize_coeff_sum"]
theorem exists_summableFamily_coeff_abelianize {X : Type*} (T : NCPowerSeries X (RatFunc K))
    (H : HahnSeries.SummableFamily ℤ K (FreeMonoid X))
    (hH : ∀ w, H w = algebraMap (RatFunc K) (LaurentSeries K) (coeff w T)) :
    ∃ G : HahnSeries.SummableFamily ℤ K (X →₀ ℕ),
      (∀ n, G n = algebraMap (RatFunc K) (LaurentSeries K) (MvPowerSeries.coeff n (abelianize T)))
        ∧ G.hsum = H.hsum := by
  obtain ⟨G, hG, hGH⟩ := H.exists_sum_fiber content wordsWithContent
    fun _ _ => mem_wordsWithContent
  refine ⟨G, fun n => ?_, hGH⟩
  rw [hG, MvPowerSeries.coeff_apply]
  simp only [abelianize, map_sum, hH]

/-- `[1]S(X, X⁻¹)` is the sum of all coefficients of the abelianization `φ(S ⊙ Δ)` (p. 210): a
summable family of the coefficients of `S` over the words above `1` gives a summable family of
the coefficients of `φ(S ⊙ Δ) ∈ K(t)[[X, Y]]` over the monomials, with the same sum. This is the
input of the power-series form of Proposition 6.1.12. -/
@[enumerative_combinatorics "lem_6_7_p210_fiber_sum_eq_coeff_sum"]
theorem exists_summableFamily_coeff_abelianize_hadamard (S : NCPowerSeries (α ⊕ α) (RatFunc K))
    (F : HahnSeries.SummableFamily ℤ K (wordsOver (1 : FreeGroup α)))
    (hF : ∀ w, F w = algebraMap (RatFunc K) (LaurentSeries K) (coeff w.1 S)) :
    ∃ G : HahnSeries.SummableFamily ℤ K ((α ⊕ α) →₀ ℕ),
      (∀ n, G n = algebraMap (RatFunc K) (LaurentSeries K) (MvPowerSeries.coeff n
        (abelianize (S.hadamard (ofLanguage (RatFunc K) (freeGroupIdentityLanguage α)))))) ∧
        G.hsum = F.hsum := by
  obtain ⟨H, hH, hHF⟩ := exists_summableFamily_coeff_hadamard S F hF
  obtain ⟨G, hG, hGH⟩ := exists_summableFamily_coeff_abelianize _ H hH
  exact ⟨G, hG, hGH.trans hHF⟩

/-- **Theorem 6.7.1** (p. 210). Let `S ∈ K(t)_rat⟨⟨X, Y⟩⟩` ((6.52)) and let `u` be a noncommutative
Laurent monomial in `X`. If the coefficient `[u]S(X, X⁻¹) ∈ K((t))` is well defined, that is, the
coefficients `⟨S, w⟩` of the words `w` with `w(X, X⁻¹) = u` form a summable family `F` in `K((t))`,
then its sum `[u]S(X, X⁻¹)` is algebraic over `K(t)`. (The book assumes well-definedness at every
`u`, `IsLaurentSpecializable S`; only the given `u` is needed.) -/
@[enumerative_combinatorics "thm_6_7_1"]
theorem isAlgebraic_hsum_wordsOver [Finite α] {S : NCPowerSeries (α ⊕ α) (RatFunc K)}
    (hS : S.IsRational) (u : FreeGroup α) (F : HahnSeries.SummableFamily ℤ K (wordsOver u))
    (hF : ∀ w, F w = algebraMap (RatFunc K) (LaurentSeries K) (coeff w.1 S)) :
    IsAlgebraic (RatFunc K) F.hsum := by
  obtain ⟨w₀, hw₀⟩ := wordToFreeGroup_surjective (α := α) u⁻¹
  obtain ⟨G, hG, hGF⟩ := exists_summableFamily_wordsOver_one_ofWord_mul S hw₀ F hF
  obtain ⟨G', hG', hG'G⟩ := exists_summableFamily_coeff_abelianize_hadamard _ G hG
  have hT : IsAlgebraicNC ((ofWord w₀ * S).hadamard
      (ofLanguage (RatFunc K) (freeGroupIdentityLanguage α))) :=
    isAlgebraicNC_hadamard (hS.ofWord_mul w₀)
      (isAlgebraicNC_ofLanguage_freeGroupIdentityLanguage (RatFunc K) α)
  rw [← hGF, ← hG'G]
  exact isAlgebraic_hsum_of_mvPowerSeries (isAlgebraic_abelianize hT) G' hG'

end

end EnumerativeCombinatorics
