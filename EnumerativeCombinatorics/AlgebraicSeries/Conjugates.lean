/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Puiseux.Field
public import EnumerativeCombinatorics.AlgebraicSeries.Puiseux.Rotation
public import EnumerativeCombinatorics.AlgebraicSeries.FractionalPowerSeriesRoots
public import EnumerativeCombinatorics.AlgebraicSeries.Puiseux.IsAlgClosed

/-!
# Conjugate fractional series and fractional-power-series roots

The results of pp. 162-164 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
Section 6.1, under the standing assumption of p. 162 (`K` algebraically closed of characteristic
zero) where the book makes it:

* the rotation `x^{1/N} ↦ ξ x^{1/N}`, `ξ^N = 1`, is a ring automorphism of `K((x^{1/N}))` fixing
  `K((x))` (the key step of the sketch of the proof of Proposition 6.1.6, p. 163), and the rotated
  series `∑ aₙ ξ^{jn} x^{n/N}`, `0 ≤ j < N`, of a root with least denominator `N` are `N` distinct
  roots;
* Proposition 6.1.6: a root of an irreducible `P ∈ K((x))[y]` of degree `d` has least denominator
  `d`, and its conjugates are `∑ aₙ ζ^{jn} x^{n/d}`, `0 ≤ j < d`;
* Corollary 6.1.7: the conjugates over `K(x)` of a fractional series algebraic of degree `d` over
  `K(x)` split into cycles of lengths `c₁ + ⋯ + c_r = d`;
* Proposition 6.1.8: the number of fractional-power-series roots (with multiplicity) of
  `F₀ + F₁ y + ⋯ + F_d y^d`, `Fᵢ ∈ K^fra[[x]]`, is `max {j : F_j(0) ≠ 0}`.

A series of `K((x^{1/N}))` is written `laurentToPuiseux K N f` with `f ∈ K((x))`, so that the
coefficient of `x^{n/N}` is the coefficient of `xⁿ` in `f`; the conjugates of the roots of `P` are
`conjugates P`, the multiset of roots of `P` in `K^fra((x))`.
-/

@[expose] public section

/-!
## The degree of a series of `K((x^{1/N}))` over `K((x))`

A series of `K((x^{1/N}))` has degree at most `N` over `K((x))`: the bound used for the least
denominator in Proposition 6.1.6 of Stanley, *Enumerative Combinatorics* Vol. 2, pp. 162-163.

## Main results

* `EnumerativeCombinatorics.natDegree_minpoly_le_of_mem_range_laurentToPuiseux`: a series of
  `K((x^{1/N}))` has degree at most `N` over `K((x))`.

## Implementation notes

The bound `[K((x))(η) : K((x))] ≤ N` for `η ∈ K((x^{1/N}))` comes from the decomposition
`f = ∑_{r < N} xʳ f_r(x^N)` of a Laurent series by the residue of its exponents modulo `N`
(`sum_expand_laurentSlice_mul_single`): the image of `K((x))` in `K((x^{1/N}))` is spanned
over `K((x))` by `1, x^{1/N}, …, x^{(N-1)/N}`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

variable {K : Type*} [Field K]

/-! ### The image of `K((x))` in `K((x^{1/N}))` -/

/-- The substitution `x ↦ x^N` is the embedding of exponents `n ↦ N n`. -/
theorem laurentExpand_eq_embDomain (N : ℕ+) (g : LaurentSeries K) :
    laurentExpand K N g = HahnSeries.embDomain (intMulOrderEmbedding N) g :=
  rfl

/-- The image of `K((x))` in `K((x^{1/N}))` is spanned over `K((x))` by the `N` series
`x^{r/N}`, `0 ≤ r < N`. -/
theorem laurentToPuiseux_mem_span (N : ℕ+) (f : LaurentSeries K) :
    laurentToPuiseux K N f ∈ Submodule.span (LaurentSeries K)
      (Set.range fun r : Fin N => laurentToPuiseux K N (HahnSeries.single (r : ℤ) (1 : K))) := by
  rw [← sum_expand_laurentSlice_mul_single N f, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [map_mul, ← laurentExpand_eq_embDomain, laurentToPuiseux_laurentExpand,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- The image of `K((x))` in `K((x^{1/N}))`, a `K((x))`-subalgebra of `K^fra((x))`. -/
noncomputable def laurentToPuiseuxSubalgebra (N : ℕ+) :
    Subalgebra (LaurentSeries K) (PuiseuxSeries K) where
  carrier := Set.range (laurentToPuiseux K N)
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ a b⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ a b⟩
  algebraMap_mem' g :=
    ⟨laurentExpand K N g, laurentToPuiseux_laurentExpand N g⟩

/-- A series of `K((x^{1/N}))` that is integral over `K((x))` has degree at most `N`. -/
theorem natDegree_minpoly_le_of_mem_range_laurentToPuiseux {N : ℕ+} {η : PuiseuxSeries K}
    (hη : η ∈ Set.range (laurentToPuiseux K N)) :
    (minpoly (LaurentSeries K) η).natDegree ≤ N := by
  set S := laurentToPuiseuxSubalgebra (K := K) N
  set M := Submodule.span (LaurentSeries K)
      (Set.range fun r : Fin N => laurentToPuiseux K N (HahnSeries.single (r : ℤ) (1 : K)))
  have hSM : Subalgebra.toSubmodule S ≤ M := by
    rintro _ ⟨f, rfl⟩
    exact laurentToPuiseux_mem_span N f
  have hMfin : Module.Finite (LaurentSeries K) M := Module.Finite.span_of_finite _
    (Set.finite_range _)
  have hMrank : Module.finrank (LaurentSeries K) M ≤ N := by
    have := finrank_range_le_card (R := LaurentSeries K)
      (fun r : Fin N => laurentToPuiseux K N (HahnSeries.single (r : ℤ) (1 : K)))
    rwa [Fintype.card_fin] at this
  have hSfin : Module.Finite (LaurentSeries K) (Subalgebra.toSubmodule S) :=
    Module.Finite.of_injective (Submodule.inclusion hSM) (Submodule.inclusion_injective hSM)
  have : Module.Finite (LaurentSeries K) S := hSfin
  have hSrank : Module.finrank (LaurentSeries K) S ≤ N :=
    (Submodule.finrank_mono hSM).trans hMrank
  have hmin := minpoly.natDegree_le (A := LaurentSeries K) (B := S) ⟨η, hη⟩
  rw [← minpoly.algHom_eq S.val Subtype.val_injective] at hmin
  exact hmin.trans hSrank

/-- Summing `g` over the entries of `s.toList` gives the sum of `g` over the multiset `s`. -/
theorem sum_getElem_toList {α M : Type*} [AddCommMonoid M] (s : Multiset α) (g : α → M) :
    ∑ j : Fin s.toList.length, g s.toList[j] = (s.map g).sum := by
  rw [← List.sum_ofFn]
  simp only [Fin.getElem_fin]
  rw [List.ofFn_getElem_eq_map, ← Multiset.sum_coe, ← Multiset.map_coe,
    Multiset.coe_toList]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

open scoped RatFunc

variable {K : Type*} [Field K]

/-- The rotation `x^{1/N} ↦ ξ x^{1/N}` (p. 163, the sketch of the proof of Proposition 6.1.6):
for `ξ ∈ K` with `ξ^N = 1`, the map `∑ aₙ x^{n/N} ↦ ∑ aₙ ξⁿ x^{n/N}` of `K((x^{1/N}))` (read in
`K((x))` through `laurentToPuiseux K N`) is a ring automorphism, and it fixes every element of
`K((x)) ⊆ K((x^{1/N}))`. -/
@[enumerative_combinatorics "lem_6_1_p163_rotation_aut"]
theorem exists_ringEquiv_eq_laurentRescale {N : ℕ+} {ξ : K} (hξ : ξ ^ (N : ℕ) = 1) :
    ∃ σ : LaurentSeries K ≃+* LaurentSeries K, (∀ f, σ f = laurentRescale ξ f) ∧
      ∀ f g : LaurentSeries K,
        laurentToPuiseux K N f = algebraMap (LaurentSeries K) (PuiseuxSeries K) g → σ f = f := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp at hξ
  refine ⟨laurentRescaleRingEquiv hξ0, fun f => rfl, fun f g hfg => ?_⟩
  rw [laurentRescaleRingEquiv_apply]
  refine laurentRescale_eq_self fun n hn => ?_
  obtain ⟨k, rfl⟩ := dvd_of_laurentToRoot_eq (congrArg Subtype.val hfg) hn
  rw [zpow_mul, zpow_natCast, hξ, one_zpow]

/-- Rotating a root `f(x^{1/N})` of `P ∈ K((x))[y]` by `x^{1/N} ↦ c x^{1/N}`, `c^N = 1`, gives a
root. -/
theorem aeval_laurentToPuiseux_laurentRescale {P : (LaurentSeries K)[X]} {N : ℕ+}
    {f : LaurentSeries K} (hf : aeval (laurentToPuiseux K N f) P = 0) {c : K}
    (hc : c ^ (N : ℕ) = 1) : aeval (laurentToPuiseux K N (laurentRescale c f)) P = 0 := by
  obtain ⟨σ, hσ, hfix⟩ := exists_ringEquiv_eq_laurentRescale hc
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = P.map (laurentExpand K N) := ⟨_, rfl⟩
  have hPQ : P.map (algebraMap (LaurentSeries K) (PuiseuxSeries K)) =
      Q.map (laurentToPuiseux K N) := by
    rw [hQdef, Polynomial.map_map]
    refine congrArg P.map (RingHom.ext fun p => ?_)
    exact (laurentToPuiseux_laurentExpand N p).symm
  have hQ : Q.eval f = 0 := by
    apply (laurentToPuiseux K N).injective
    rw [map_zero, ← Polynomial.eval_map_apply, ← hPQ, eval_map_algebraMap, hf]
  have hQσ : Q.map σ.toRingHom = Q := by
    rw [hQdef, Polynomial.map_map]
    exact congrArg P.map
      (RingHom.ext fun p => hfix _ p (laurentToPuiseux_laurentExpand N p))
  rw [← hσ, ← eval_map_algebraMap, hPQ, Polynomial.eval_map_apply, ← hQσ,
    show σ f = σ.toRingHom f from rfl, Polynomial.eval_map_apply, hQ, map_zero, map_zero]

/-- The rotated roots (p. 163, the sketch of the proof of Proposition 6.1.6): let
`P ∈ K((x))[y]` be nonzero and `η = ∑ aₙ x^{n/N}` (the image of `f = ∑ aₙ xⁿ ∈ K((x))`) a root of
`P` lying in no `K((x^{1/M}))` with `M < N`, and let `ξ` be a primitive `N`-th root of unity. Then
the `N` series `ηⱼ* = ∑ aₙ ξ^{jn} x^{n/N}`, `0 ≤ j < N`, are pairwise distinct roots of `P`: their
multiset is contained in the multiset of roots of `P` in `K^fra((x))`. -/
@[enumerative_combinatorics "lem_6_1_p163_rotated_roots"]
theorem map_range_laurentRescale_le_conjugates {P : (LaurentSeries K)[X]} (hP : P ≠ 0) {N : ℕ+}
    {f : LaurentSeries K} (hf : aeval (laurentToPuiseux K N f) P = 0)
    (hmin : ∀ M : ℕ+, M < N → laurentToPuiseux K N f ∉ Set.range (laurentToPuiseux K M))
    {ξ : K} (hξ : IsPrimitiveRoot ξ N) :
    (Multiset.range N).map (fun j => laurentToPuiseux K N (laurentRescale (ξ ^ j) f)) ≤
      conjugates P := by
  have hP' : P.map (algebraMap (LaurentSeries K) (PuiseuxSeries K)) ≠ 0 :=
    Polynomial.map_ne_zero hP
  have hnodup : ((Multiset.range N).map
      (fun j => laurentToPuiseux K N (laurentRescale (ξ ^ j) f))).Nodup := by
    refine Multiset.Nodup.map_on (fun j hj k hk hjk => ?_) (Multiset.nodup_range _)
    exact eq_of_laurentRescale_pow_eq hmin hξ (Multiset.mem_range.mp hj)
      (Multiset.mem_range.mp hk) ((laurentToPuiseux K N).injective hjk)
  rw [Multiset.le_iff_subset hnodup]
  intro η hη
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hη
  rw [conjugates, mem_roots hP', IsRoot, eval_map_algebraMap]
  refine aeval_laurentToPuiseux_laurentRescale hf ?_
  rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]

/-- Proposition 6.1.6, first conclusion (p. 162): let `K` be algebraically closed of
characteristic zero and `P ∈ K((x))[y]` irreducible of degree `d`. If `η ∈ K^fra((x))` satisfies
`P(η) = 0`, then the least `N ≥ 1` such that `η = ∑_{n ≥ n₀} aₙ x^{n/N}` (i.e. `η ∈ K((x^{1/N}))`)
is `d`. -/
@[enumerative_combinatorics "prop_6_1_6a"]
theorem isLeast_denom_of_irreducible [IsAlgClosed K] [CharZero K] {P : (LaurentSeries K)[X]}
    (hP : Irreducible P) {η : PuiseuxSeries K} (hη : aeval η P = 0) :
    IsLeast {N : ℕ | ∃ hN : 0 < N, η ∈ Set.range (laurentToPuiseux K ⟨N, hN⟩)} P.natDegree := by
  classical
  have hne : ∃ N : ℕ, ∃ hN : 0 < N, η ∈ Set.range (laurentToPuiseux K ⟨N, hN⟩) := by
    obtain ⟨N, f, hf⟩ := (mem_puiseuxSubfield_iff K η).1 η.2
    exact ⟨N, N.pos, f, Subtype.ext hf⟩
  obtain ⟨hN0, f, hf⟩ := Nat.find_spec hne
  have hle : ∀ M : ℕ, (∃ hM : 0 < M, η ∈ Set.range (laurentToPuiseux K ⟨M, hM⟩)) →
      Nat.find hne ≤ M := fun M hM => Nat.find_min' hne hM
  set N : ℕ+ := ⟨Nat.find hne, hN0⟩ with hNdef
  have hfη : aeval (laurentToPuiseux K N f) P = 0 := by rwa [hf]
  have hmin : ∀ M : ℕ+, M < N → laurentToPuiseux K N f ∉ Set.range (laurentToPuiseux K M) := by
    intro M hM hmem
    rw [hf] at hmem
    exact absurd hM (not_lt.2 (hle M ⟨M.pos, hmem⟩))
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (N : ℕ)
  have hrot := map_range_laurentRescale_le_conjugates hP.ne_zero hfη hmin hξ
  have h1 : Nat.find hne ≤ P.natDegree := by
    have := Multiset.card_le_card hrot
    simp only [Multiset.card_map, Multiset.card_range] at this
    exact this.trans ((card_roots' _).trans natDegree_map_le)
  have h2 : P.natDegree ≤ Nat.find hne := by
    have hc : (P * Polynomial.C P.leadingCoeff⁻¹).natDegree = P.natDegree :=
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hP.ne_zero))
    rw [← hc, minpoly.eq_of_irreducible hP hη]
    exact natDegree_minpoly_le_of_mem_range_laurentToPuiseux (N := N) ⟨f, hf⟩
  rw [le_antisymm h2 h1]
  exact ⟨⟨hN0, f, hf⟩, hle⟩

/-- Proposition 6.1.6, second conclusion (p. 162): let `K` be algebraically closed of
characteristic zero, `P ∈ K((x))[y]` irreducible of degree `d`, and `η = ∑_{n ≥ n₀} aₙ x^{n/d}`
(the image of `η' = ∑ aₙ xⁿ ∈ K((x))`) a root of `P`. Then for every primitive `d`-th root of
unity `ζ ∈ K`, the `d` conjugates of `η` (the roots of `P` in `K^fra((x))`, with multiplicity) are
`ηⱼ = ∑_{n ≥ n₀} aₙ ζ^{jn} x^{n/d}`, `0 ≤ j < d`. -/
@[enumerative_combinatorics "prop_6_1_6b"]
theorem conjugates_eq_of_irreducible [IsAlgClosed K] [CharZero K] {P : (LaurentSeries K)[X]}
    (hP : Irreducible P) {d : ℕ+} (hd : P.natDegree = d) (η' : LaurentSeries K)
    (hη : aeval (laurentToPuiseux K d η') P = 0) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    conjugates P =
      (Multiset.range d).map fun j => laurentToPuiseux K d (laurentRescale (ζ ^ j) η') := by
  have hmin : ∀ M : ℕ+, M < d → laurentToPuiseux K d η' ∉ Set.range (laurentToPuiseux K M) := by
    intro M hM hmem
    have := (isLeast_denom_of_irreducible hP hη).2 ⟨M.pos, hmem⟩
    rw [hd] at this
    exact absurd hM (not_lt.2 this)
  have hle := map_range_laurentRescale_le_conjugates hP.ne_zero hη hmin hζ
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  simp only [Multiset.card_map, Multiset.card_range]
  exact (card_roots' _).trans (natDegree_map_le.trans hd.le)

/-- Corollary 6.1.7 (pp. 163-164): let `K` be algebraically closed of characteristic zero and
`η ∈ K^fra((x))` algebraic of degree `d` over `K(x)`. Then there are positive integers
`c₁, …, c_r` with `c₁ + ⋯ + c_r = d` and fractional Laurent series
`ηⱼ = ∑_{n ≥ n₀} a_{j,n} x^{n/cⱼ}` (the images of `η'ⱼ = ∑ a_{j,n} xⁿ ∈ K((x))`), `1 ≤ j ≤ r`, such
that for every choice of primitive `cⱼ`-th roots of unity `ζ_{cⱼ}`, the `d` conjugates of `η` over
`K(x)` (the roots in `K^fra((x))` of its minimal polynomial over `K(x)`, with multiplicity) are
`∑_{n ≥ n₀} a_{j,n} ζ_{cⱼ}^{kn} x^{n/cⱼ}`, `1 ≤ j ≤ r`, `0 ≤ k < cⱼ`. -/
@[enumerative_combinatorics "cor_6_1_7"]
theorem exists_conjugates_eq_sum [IsAlgClosed K] [CharZero K] {η : PuiseuxSeries K} {d : ℕ}
    (hη : IsAlgebraic (RatFunc K) η) (hd : (minpoly (RatFunc K) η).natDegree = d) :
    ∃ (r : ℕ) (c : Fin r → ℕ+) (η' : Fin r → LaurentSeries K), ∑ j, (c j : ℕ) = d ∧
      ∀ ζ : Fin r → K, (∀ j, IsPrimitiveRoot (ζ j) (c j)) →
        ((minpoly (RatFunc K) η).map (algebraMap (RatFunc K) (PuiseuxSeries K))).roots =
          ∑ j, (Multiset.range (c j)).map fun k =>
            laurentToPuiseux K (c j) (laurentRescale (ζ j ^ k) (η' j)) := by
  classical
  have hQm : (minpoly (RatFunc K) η).Monic := minpoly.monic hη.isIntegral
  set Q' := (minpoly (RatFunc K) η).map (algebraMap (RatFunc K) (LaurentSeries K)) with hQ'
  have hQ'm : Q'.Monic := hQm.map _
  have hmap : (minpoly (RatFunc K) η).map (algebraMap (RatFunc K) (PuiseuxSeries K)) =
      Q'.map (algebraMap (LaurentSeries K) (PuiseuxSeries K)) := by
    rw [hQ', Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  set s := UniqueFactorizationMonoid.normalizedFactors Q' with hs
  have hirr : ∀ F ∈ s, Irreducible F := fun F hF =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor F hF
  have hdeg : ∀ F ∈ s, ((Nat.toPNat' F.natDegree : ℕ+) : ℕ) = F.natDegree := fun F hF => by
    rw [Nat.toPNat'_coe, if_pos (hirr F hF).natDegree_pos]
  have hroot : ∀ F : (LaurentSeries K)[X], ∃ η' : LaurentSeries K,
      F ∈ s → aeval (laurentToPuiseux K (Nat.toPNat' F.natDegree) η') F = 0 := by
    intro F
    by_cases hF : F ∈ s
    · obtain ⟨θ, hθ⟩ := exists_aeval_puiseuxSeries_eq_zero K
        (natDegree_pos_iff_degree_pos.1 (hirr F hF).natDegree_pos)
      obtain ⟨⟨_, f, hf⟩, -⟩ := isLeast_denom_of_irreducible (hirr F hF) hθ
      refine ⟨f, fun _ => ?_⟩
      have he : Nat.toPNat' F.natDegree = ⟨F.natDegree, (hirr F hF).natDegree_pos⟩ :=
        PNat.eq (hdeg F hF)
      rwa [he, hf]
    · exact ⟨0, fun h => absurd h hF⟩
  choose g hg using hroot
  have hmem : ∀ j : Fin s.toList.length, s.toList[j] ∈ s := fun j =>
    Multiset.mem_toList.1 (List.getElem_mem _)
  refine ⟨s.toList.length, fun j => Nat.toPNat' s.toList[j].natDegree, fun j => g s.toList[j],
    ?_, fun ζ hζ => ?_⟩
  · rw [Finset.sum_congr rfl fun j _ => hdeg _ (hmem j),
      sum_getElem_toList s Polynomial.natDegree,
      ← natDegree_multiset_prod _ (UniqueFactorizationMonoid.zero_notMem_normalizedFactors _),
      natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
        (UniqueFactorizationMonoid.prod_normalizedFactors hQ'm.ne_zero)),
      hQ', natDegree_map, hd]
  · have hA := (UniqueFactorizationMonoid.prod_normalizedFactors hQ'm.ne_zero).map
      (mapRingHom (algebraMap (LaurentSeries K) (PuiseuxSeries K)))
    simp only [coe_mapRingHom] at hA
    rw [Finset.sum_congr rfl fun j _ => (conjugates_eq_of_irreducible (hirr _ (hmem j))
        (hdeg _ (hmem j)).symm (g s.toList[j]) (hg _ (hmem j)) (hζ j)).symm,
      sum_getElem_toList s conjugates, hmap, ← hA.roots_eq,
      Polynomial.map_multiset_prod, roots_multiset_prod, Multiset.bind_map]
    · rfl
    · rw [Multiset.mem_map]
      rintro ⟨F, hF, hF0⟩
      exact UniqueFactorizationMonoid.zero_notMem_normalizedFactors Q'
        ((Polynomial.map_eq_zero_iff
          (algebraMap (LaurentSeries K) (PuiseuxSeries K)).injective).1 hF0 ▸ hF)

open Classical in
/-- Proposition 6.1.8 (p. 164), in the book's general form "(or even `K^fra[[x]]`)": let `K` be
algebraically closed of characteristic zero and `P(y) = F₀ + F₁ y + ⋯ + F_d y^d` with every
`Fᵢ ∈ K^fra[[x]]`, and `F_j(0) ≠ 0` (the coefficient of `x⁰` in `F_j`) for at least one `j`. Then
the number `m` of roots of `P` in `K^fra((x))` that are fractional power series, counted with
multiplicity, is `m = max {j : F_j(0) ≠ 0}`. (Counted without multiplicity the statement is
false: `P = y²` has the one root `0`, while `max {j : F_j(0) ≠ 0} = 2`.) The case `Fᵢ ∈ K[[x]]` is
`P.map (powerSeriesToPuiseux K)`. -/
@[enumerative_combinatorics "prop_6_1_8"]
theorem isGreatest_countP_isFracPowerSeries_roots [IsAlgClosed K] [CharZero K]
    (P : (PuiseuxSeries K)[X]) (hP : ∀ i, IsFracPowerSeries (P.coeff i))
    (h0 : ∃ j, ((P.coeff j : PuiseuxSeries K) : HahnSeries ℚ K).coeff 0 ≠ 0) :
    IsGreatest {j | ((P.coeff j : PuiseuxSeries K) : HahnSeries ℚ K).coeff 0 ≠ 0}
      (P.roots.countP IsFracPowerSeries) := by
  have := puiseuxSeries_isAlgClosed K
  obtain ⟨j₀, hj₀⟩ := h0
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hj₀
  have ha : puiseuxOrderVal K P.leadingCoeff ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact leadingCoeff_ne_zero.mpr hP0
  obtain ⟨c, hle, hN, hlt⟩ := isMinCoeffIndex_C_mul_prod ha P.roots
  rw [C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree] at hle hN hlt
  have hcount : P.roots.countP IsFracPowerSeries =
      P.roots.countP fun η => 0 ≤ puiseuxOrderVal K η :=
    Multiset.countP_congr rfl fun η _ =>
      propext (isFracPowerSeries_iff η)
  have hval : ∀ j, (P.coeff j : HahnSeries ℚ K).coeff 0 ≠ 0 ↔
      puiseuxOrderVal K (P.coeff j) = (0 : ℚ) :=
    fun j => coeff_zero_ne_zero_iff (hP j)
  have hc : c = 0 := by
    have h1 : (c : WithTop ℚ) ≤ (0 : ℚ) := (hval j₀).mp hj₀ ▸ hle j₀
    have h2 : ((0 : ℚ) : WithTop ℚ) ≤ c := by
      rw [← hN]
      exact_mod_cast (isFracPowerSeries_iff _).mp (hP _)
    exact_mod_cast le_antisymm h1 h2
  subst hc
  rw [hcount]
  refine ⟨(hval _).mpr hN, fun j hj => ?_⟩
  by_contra hlt'
  exact (hlt j (not_le.mp hlt')).ne ((hval j).mp hj).symm

end EnumerativeCombinatorics
