/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.KrullDimension
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Order.Atoms
public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.Definitions

/-!
# The Möbius algebra, the characteristic polynomial, and Möbius functions of lattices (Section 3.9)

For a finite lattice `L` and a commutative ring `K`, the Möbius algebra `A(L, K)` is the monoid
algebra of `(L, ⊓, ⊤)` over `K`. It maps to the algebra `L → K` of functions on `L` by sending `t`
to the indicator function of `{u | u ≤ t}`. The characteristic polynomial of a finite poset with
`0̂` is `χ_P(x) = ∑_t μ(0̂, t) x ^ (n - ρ(t))`.

The elements `δ_t` of the Möbius algebra `A(L, K)` form a basis of orthogonal idempotents
(Theorem 3.9.2). The consequences are Weisner's theorem (Corollary 3.9.3), the Crosscut Theorem
(Corollary 3.9.4) and its dual, and Corollary 3.9.5. Möbius function values are stated in `ℤ`
(Mathlib's `IncidenceAlgebra.mu ℤ`).

A finite lattice is a lattice with `[BoundedOrder L] [LocallyFiniteOrder L]` (then
`L = [0̂, 1̂]` is finite), with `[Fintype L]` added where a statement sums over all of `L`, or
`[Finite L]` where no Möbius function occurs.

## Main definitions

* `moebiusIndicatorHom K`: the monoid hom from `MeetMonoid L` to `L → K` sending `t` to the
  indicator function of `{u | u ≤ t}`.
* `moebiusTheta K`: the `K`-algebra map `A(L, K) → (L → K)` extending `moebiusIndicatorHom K`.
* `posetCharPoly P n`: the characteristic polynomial `χ_P(x) = ∑_t μ(0̂, t) x ^ (n - ρ(t))`.

## Implementation notes

The coefficient ring `K` is an arbitrary commutative ring rather than a field.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial IncidenceAlgebra

namespace MeetMonoid

variable {L : Type*}

/-- `ofMeet` is a left inverse of `toMeet`. -/
@[simp] lemma ofMeet_toMeet (a : L) : ofMeet (toMeet a) = a := rfl

/-- `toMeet` is a left inverse of `ofMeet`. -/
@[simp] lemma toMeet_ofMeet (a : MeetMonoid L) : toMeet (ofMeet a) = a := rfl

/-- Equality on `MeetMonoid L` is decidable when it is on `L`. -/
instance instDecidableEq [DecidableEq L] : DecidableEq (MeetMonoid L) := ‹DecidableEq L›

/-- `MeetMonoid L` is finite when `L` is. -/
instance instFintype [Fintype L] : Fintype (MeetMonoid L) := ‹Fintype L›

variable [SemilatticeInf L] [OrderTop L]

/-- The product of `toMeet a` and `toMeet b` is `toMeet (a ⊓ b)`. -/
@[simp] lemma toMeet_mul_toMeet (a b : L) : toMeet a * toMeet b = toMeet (a ⊓ b) := rfl

/-- `ofMeet` sends a product to the meet of the factors. -/
@[simp] lemma ofMeet_mul (a b : MeetMonoid L) : ofMeet (a * b) = ofMeet a ⊓ ofMeet b := rfl

/-- `toMeet ⊤` is the identity of `MeetMonoid L`. -/
@[simp] lemma toMeet_top : toMeet (⊤ : L) = 1 := rfl

/-- The identity of `MeetMonoid L` is `⊤`. -/
@[simp] lemma ofMeet_one : ofMeet (1 : MeetMonoid L) = ⊤ := rfl

end MeetMonoid

open MeetMonoid

variable {L : Type*} [Lattice L] [BoundedOrder L] (K : Type*) [CommRing K]

variable [Fintype L] [DecidableEq L] [DecidableLE L] [LocallyFiniteOrder L]

/-- The monoid hom `t ↦ t'` from `(L, ⊓, ⊤)` to `L → K`, where `t'` is the indicator function of
`{u | u ≤ t}`. -/
noncomputable def moebiusIndicatorHom : MeetMonoid L →* (L → K) where
  toFun t u := if u ≤ ofMeet t then 1 else 0
  map_one' := by ext u; simp
  map_mul' s t := by
    ext u
    simp only [ofMeet_mul, le_inf_iff, Pi.mul_apply]
    split_ifs <;> simp_all

/-- The `K`-algebra map `θ : A(L, K) → K ^ L` extending `moebiusIndicatorHom K`, sending `t` to
the indicator function of `{u | u ≤ t}`. -/
noncomputable def moebiusTheta : MoebiusAlgebra L K →ₐ[K] (L → K) :=
  MonoidAlgebra.lift K (L → K) (MeetMonoid L) (moebiusIndicatorHom K)

/-- The characteristic polynomial of a finite poset `P` with `0̂`, of rank `n`:
`χ_P(x) = ∑_{t ∈ P} μ(0̂, t) x ^ (n - ρ(t))`, with `ρ = posetRank`. -/
@[enumerative_combinatorics "def_3_10_p319_char_poly"]
noncomputable def posetCharPoly (P : Type*) [PartialOrder P] [OrderBot P] [Fintype P]
    [DecidableEq P] [LocallyFiniteOrder P] (n : ℕ) : ℤ[X] :=
  ∑ t : P, C (mu ℤ ⊥ t) * X ^ (n - posetRank t)

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset IncidenceAlgebra MeetMonoid

variable {L : Type*} [Lattice L] [BoundedOrder L] (K : Type*) [CommRing K]

/-- (3.29): `t = ∑_{s ≤ t} δ_s` in the Möbius algebra. -/
@[enumerative_combinatorics "lem_3_9_p314_of_eq_sum_delta"]
theorem moebiusOf_eq_sum_moebiusDelta [Fintype L] [DecidableEq L] [DecidableLE L]
    [LocallyFiniteOrder L] (t : L) :
    moebiusOf K t = ∑ s with s ≤ t, moebiusDelta K s := by
  simp only [moebiusDelta]
  rw [Finset.sum_comm' (s' := fun r => Icc r t) (t' := {r | r ≤ t}) fun s r => by
    simp only [mem_filter, mem_univ, true_and, mem_Icc]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨⟨h₂, h₁⟩, h₂.trans h₁⟩, fun ⟨⟨h₁, h₂⟩, _⟩ => ⟨h₂, h₁⟩⟩]
  simp_rw [← Finset.sum_smul, sum_Icc_mu_right, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

/-- The elements `δ_t`, `t ∈ L`, form a `K`-basis of the Möbius algebra `A(L, K)`. -/
@[enumerative_combinatorics "lem_3_9_p314_delta_basis"]
theorem exists_basis_moebiusDelta [Fintype L] [DecidableEq L] [DecidableLE L]
    [LocallyFiniteOrder L] :
    ∃ b : Module.Basis L K (MoebiusAlgebra L K), ∀ t, b t = moebiusDelta K t := by
  let B := MonoidAlgebra.basis (MeetMonoid L) K
  let φ : MoebiusAlgebra L K →ₗ[K] MoebiusAlgebra L K :=
    B.constr K (fun m => moebiusDelta K (ofMeet m))
  have hφ : ∀ m, φ (B m) = moebiusDelta K (ofMeet m) := fun m => B.constr_basis K _ m
  -- `φ` is onto: each basis element `t` is `∑_{s ≤ t} δ_s` by (3.29).
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← B.span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [show B m = moebiusOf K (ofMeet m) by simp [B, moebiusOf],
      moebiusOf_eq_sum_moebiusDelta K (ofMeet m)]
    exact Submodule.sum_mem _ fun s _ => ⟨B (toMeet s), hφ _⟩
  -- A surjective endomorphism of a finite free module over a commutative ring is injective.
  have hbij : Function.Bijective φ :=
    ⟨OrzechProperty.injective_of_surjective_endomorphism φ hsurj, hsurj⟩
  refine ⟨(B.map (LinearEquiv.ofBijective φ hbij)).reindex ofMeet, fun t => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, LinearEquiv.ofBijective_apply, hφ,
    Equiv.apply_symm_apply]

/-- The algebra map `θ` sends the basis element `t` to `t'`, the indicator function of
`{u | u ≤ t}`. -/
@[enumerative_combinatorics "lem_3_9_p314_theta_of"]
theorem moebiusTheta_moebiusOf [DecidableLE L] (t : L) :
    moebiusTheta K (moebiusOf K t) = fun u => if u ≤ t then 1 else 0 := by
  simp only [moebiusTheta, moebiusOf, MonoidAlgebra.lift_single, one_smul]
  rfl

/-- The algebra map `θ` sends `δ_t` to the unit vector at `t`. -/
theorem moebiusTheta_moebiusDelta [Fintype L] [DecidableEq L] [DecidableLE L]
    [LocallyFiniteOrder L] (t : L) :
    moebiusTheta K (moebiusDelta K t) = Pi.single t 1 := by
  ext u
  simp only [moebiusDelta, map_sum, map_smul, moebiusTheta_moebiusOf, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_filter, Pi.single_apply, ← sum_Icc_mu_left]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  simp [and_comm]

/-- **Theorem 3.9.2.** For a finite lattice `L`, the `K`-linear map `θ : A(L, K) → K ^ L` with
`θ(δ_t) = δ'_t` (the unit vector at `t`) is an isomorphism of `K`-algebras. -/
@[enumerative_combinatorics "thm_3_9_2"]
theorem exists_algEquiv_moebiusDelta [Fintype L] [DecidableEq L] [DecidableLE L]
    [LocallyFiniteOrder L] :
    ∃ θ : MoebiusAlgebra L K ≃ₐ[K] (L → K), ∀ t, θ (moebiusDelta K t) = Pi.single t 1 := by
  obtain ⟨b, hb⟩ := exists_basis_moebiusDelta (L := L) K
  have h : (moebiusTheta K).toLinearMap =
      (b.equiv (Pi.basisFun K L) (Equiv.refl L)).toLinearMap := by
    refine b.ext fun t => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, AlgHom.toLinearMap_apply, hb,
      moebiusTheta_moebiusDelta]
    simp
  have hbij : Function.Bijective (moebiusTheta K (L := L)) := by
    have : ⇑(moebiusTheta K (L := L)) = ⇑(b.equiv (Pi.basisFun K L) (Equiv.refl L)) :=
      congrArg DFunLike.coe h
    rw [this]
    exact LinearEquiv.bijective _
  exact ⟨AlgEquiv.ofBijective _ hbij, moebiusTheta_moebiusDelta K⟩

/-- (3.31): `a · δ_1̂ = ∑_t μ(t, 1̂) (a ⊓ t)` in the Möbius algebra. -/
@[enumerative_combinatorics "lem_3_9_p315_weisner_expand"]
theorem moebiusOf_mul_moebiusDelta_top [Fintype L] [DecidableEq L] [DecidableLE L]
    [LocallyFiniteOrder L] (a : L) :
    moebiusOf K a * moebiusDelta K (⊤ : L) = ∑ t : L, mu K t ⊤ • moebiusOf K (a ⊓ t) := by
  simp only [moebiusDelta, le_top, Finset.filter_true, Finset.mul_sum, mul_smul_comm,
    moebiusOf, MonoidAlgebra.single_mul_single, toMeet_mul_toMeet, mul_one]

/-- (3.30): `a · δ_1̂ = 0` in the Möbius algebra when `a ≠ 1̂`. -/
@[enumerative_combinatorics "lem_3_9_p315_weisner_coeff"]
theorem moebiusOf_mul_moebiusDelta_top_eq_zero [Fintype L] [DecidableEq L] [DecidableLE L]
    [LocallyFiniteOrder L] {a : L} (ha : a ≠ ⊤) :
    moebiusOf K a * moebiusDelta K (⊤ : L) = 0 := by
  obtain ⟨θ, hθ⟩ := exists_algEquiv_moebiusDelta K (L := L)
  apply θ.injective
  rw [map_mul, map_zero, moebiusOf_eq_sum_moebiusDelta, map_sum, hθ, Finset.sum_mul]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' : s ≠ ⊤ := fun h => ha (top_le_iff.mp (h ▸ (Finset.mem_filter.mp hs).2))
  rw [hθ, ← Pi.single_mul_left, Pi.single_apply, if_neg hs', mul_zero, Pi.single_zero]

/-- **Corollary 3.9.3** (Weisner's theorem). If `a ≠ 1̂` in a finite lattice, then
`∑_{t : t ⊓ a = 0̂} μ(t, 1̂) = 0`. (The book's "at least two elements" follows from `a ≠ 1̂`.) -/
@[enumerative_combinatorics "cor_3_9_3"]
theorem sum_mu_top_of_inf_eq_bot [Fintype L] [DecidableEq L] [LocallyFiniteOrder L] {a : L}
    (ha : a ≠ ⊤) :
    ∑ t with t ⊓ a = ⊥, mu ℤ t (⊤ : L) = 0 := by
  classical
  have h := congrArg (fun f : MoebiusAlgebra L ℤ => f.coeff (toMeet ⊥))
    ((moebiusOf_mul_moebiusDelta_top ℤ a).symm.trans
      (moebiusOf_mul_moebiusDelta_top_eq_zero ℤ ha))
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, moebiusOf,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_filter]
  convert h using 2 with t
  simp only [toMeet.apply_eq_iff_eq, inf_comm]

/-- Grouping the subsets of `X` satisfying `p` by cardinality:
`∑_k (-1) ^ k #{Y ⊆ X | #Y = k, p Y} = ∑_{Y ⊆ X, p Y} (-1) ^ #Y`. -/
theorem sum_range_neg_one_pow_mul_card_filter_powersetCard {α : Type*} (X : Finset α)
    (p : Finset α → Prop) [DecidablePred p] :
    ∑ k ∈ range (#X + 1), (-1 : ℤ) ^ k * (#{Y ∈ X.powersetCard k | p Y} : ℤ) =
      ∑ Y ∈ X.powerset with p Y, (-1 : ℤ) ^ #Y := by
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (#X + 1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [powersetCard_eq_filter, filter_filter, filter_filter,
      sum_congr rfl (g := fun _ => (-1 : ℤ) ^ k) (fun Y hY => by rw [(mem_filter.1 hY).2.2]),
      sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    exact filter_congr fun _ _ => and_comm
  · intro Y hY
    simpa [Nat.lt_succ_iff] using card_le_card (mem_powerset.1 (mem_filter.1 hY).1)

/-- The Crosscut Theorem in subset form: if `1̂ ∉ X` and every `s ≠ 1̂` lies below some element
of `X`, then `μ(0̂, 1̂) = ∑_{Y ⊆ X, ⋀ Y = 0̂} (-1) ^ #Y`. -/
theorem mu_bot_top_eq_sum_powerset_inf [DecidableEq L] [LocallyFiniteOrder L] (X : Finset L)
    (hX : ⊤ ∉ X) (hcov : ∀ s, s ≠ ⊤ → ∃ t ∈ X, s ≤ t) :
    mu ℤ (⊥ : L) ⊤ = ∑ Y ∈ X.powerset with Y.inf id = ⊥, (-1 : ℤ) ^ #Y := by
  classical
  have key := moebius_inversion_top (𝕜 := ℤ)
    (fun x => ∑ Y ∈ X.powerset with Y.inf id = x, (-1 : ℤ) ^ #Y)
    (fun x => if x = ⊤ then 1 else 0) (fun x => by
      rw [sum_fiberwise_eq_sum_filter]
      have : {Y ∈ X.powerset | Y.inf id ∈ Ici x} = ({t ∈ X | x ≤ t} : Finset L).powerset := by
        ext Y
        simp only [mem_filter, mem_powerset, mem_Ici, Finset.le_inf_iff, id, subset_iff]
        exact ⟨fun ⟨h1, h2⟩ b hb => ⟨h1 hb, h2 b hb⟩,
          fun h => ⟨fun b hb => (h hb).1, fun b hb => (h hb).2⟩⟩
      rw [this, sum_powerset_neg_one_pow_card]
      by_cases hx : x = ⊤
      · subst hx
        rw [if_pos rfl, if_pos]
        refine filter_eq_empty_iff.2 fun t ht h => hX ?_
        rwa [top_le_iff.1 h] at ht
      · rw [if_neg hx, if_neg]
        obtain ⟨t, ht, hxt⟩ := hcov x hx
        exact ne_empty_of_mem (mem_filter.2 ⟨ht, hxt⟩)) ⊥
  rw [key]
  simp

/-- The dual Crosscut Theorem in subset form: if `0̂ ∉ X` and every `s ≠ 0̂` lies above some
element of `X`, then `μ(0̂, 1̂) = ∑_{Y ⊆ X, ⋁ Y = 1̂} (-1) ^ #Y`. -/
theorem mu_bot_top_eq_sum_powerset_sup [DecidableEq L] [LocallyFiniteOrder L] (X : Finset L)
    (hX : ⊥ ∉ X) (hcov : ∀ s, s ≠ ⊥ → ∃ t ∈ X, t ≤ s) :
    mu ℤ (⊥ : L) ⊤ = ∑ Y ∈ X.powerset with Y.sup id = ⊤, (-1 : ℤ) ^ #Y := by
  classical
  have key := moebius_inversion_bot (𝕜 := ℤ)
    (fun x => ∑ Y ∈ X.powerset with Y.sup id = x, (-1 : ℤ) ^ #Y)
    (fun x => if x = ⊥ then 1 else 0) (fun x => by
      rw [sum_fiberwise_eq_sum_filter]
      have : {Y ∈ X.powerset | Y.sup id ∈ Iic x} = ({t ∈ X | t ≤ x} : Finset L).powerset := by
        ext Y
        simp only [mem_filter, mem_powerset, mem_Iic, Finset.sup_le_iff, id, subset_iff]
        exact ⟨fun ⟨h1, h2⟩ b hb => ⟨h1 hb, h2 b hb⟩,
          fun h => ⟨fun b hb => (h hb).1, fun b hb => (h hb).2⟩⟩
      rw [this, sum_powerset_neg_one_pow_card]
      by_cases hx : x = ⊥
      · subst hx
        rw [if_pos rfl, if_pos]
        refine filter_eq_empty_iff.2 fun t ht h => hX ?_
        rwa [le_bot_iff.1 h] at ht
      · rw [if_neg hx, if_neg]
        obtain ⟨t, ht, hxt⟩ := hcov x hx
        exact ne_empty_of_mem (mem_filter.2 ⟨ht, hxt⟩)) ⊤
  rw [key]
  simp

/-- **Corollary 3.9.4** (the Crosscut Theorem, (3.32)). Let `X ⊆ L` with `1̂ ∉ X` such that every
`s ≠ 1̂` lies below some element of `X`. Then `μ(0̂, 1̂) = ∑_k (-1) ^ k N_k`, where `N_k` is the
number of `k`-element subsets of `X` with meet `0̂`. -/
@[enumerative_combinatorics "cor_3_9_4"]
theorem mu_bot_top_eq_sum_crosscut [DecidableEq L] [LocallyFiniteOrder L] (X : Finset L)
    (hX : ⊤ ∉ X)
    (hcov : ∀ s, s ≠ ⊤ → ∃ t ∈ X, s ≤ t) :
    mu ℤ (⊥ : L) ⊤ =
      ∑ k ∈ range (#X + 1), (-1) ^ k * (#{Y ∈ X.powersetCard k | Y.inf id = ⊥} : ℤ) := by
  rw [sum_range_neg_one_pow_mul_card_filter_powersetCard]
  exact mu_bot_top_eq_sum_powerset_inf X hX hcov

/-- The dual Crosscut Theorem: if `0̂ ∉ X` and every `s ≠ 0̂` lies above some element of `X`, then
`μ(0̂, 1̂) = ∑_k (-1) ^ k` times the number of `k`-element subsets of `X` with join `1̂`. -/
@[enumerative_combinatorics "lem_3_9_p315_crosscut_dual"]
theorem mu_bot_top_eq_sum_crosscut_dual [DecidableEq L] [LocallyFiniteOrder L] (X : Finset L)
    (hX : ⊥ ∉ X)
    (hcov : ∀ s, s ≠ ⊥ → ∃ t ∈ X, t ≤ s) :
    mu ℤ (⊥ : L) ⊤ =
      ∑ k ∈ range (#X + 1), (-1) ^ k * (#{Y ∈ X.powersetCard k | Y.sup id = ⊤} : ℤ) := by
  rw [sum_range_neg_one_pow_mul_card_filter_powersetCard]
  exact mu_bot_top_eq_sum_powerset_sup X hX hcov

/-- For `X ⊆ L` with `1̂ ∉ X`: every `s ≠ 1̂` lies below some element of `X` if and only if `X`
contains every coatom of `L`. -/
@[enumerative_combinatorics "lem_3_9_p316_crosscut_coatoms"]
theorem crosscut_iff_coatoms_subset [Finite L] (X : Finset L) (hX : ⊤ ∉ X) :
    (∀ s, s ≠ ⊤ → ∃ t ∈ X, s ≤ t) ↔ ∀ t, IsCoatom t → t ∈ X := by
  have : IsCoatomic L := Finite.to_isCoatomic
  refine ⟨fun hcov t ht => ?_, fun hX' s hs => ?_⟩
  · obtain ⟨u, huX, htu⟩ := hcov t ht.1
    exact ((ht.le_iff.mp htu).resolve_left fun h => hX (h ▸ huX)) ▸ huX
  · obtain ⟨a, ha, hsa⟩ := (eq_top_or_exists_le_coatom s).resolve_left hs
    exact ⟨a, hX' a ha, hsa⟩

open Classical in
/-- **Corollary 3.9.5.** If `0̂` is not the meet of the coatoms of a finite lattice `L`, then
`μ(0̂, 1̂) = 0`. -/
@[enumerative_combinatorics "cor_3_9_5a"]
theorem mu_bot_top_eq_zero_of_inf_coatoms_ne_bot [Fintype L] [DecidableEq L] [LocallyFiniteOrder L]
    (h : ({t | IsCoatom t} : Finset L).inf id ≠ ⊥) : mu ℤ (⊥ : L) ⊤ = 0 := by
  set X : Finset L := {t | IsCoatom t}
  have hX : ⊤ ∉ X := by simpa [X] using fun h : IsCoatom (⊤ : L) => h.1 rfl
  have hcov : ∀ s, s ≠ ⊤ → ∃ t ∈ X, s ≤ t :=
    (crosscut_iff_coatoms_subset X hX).mpr fun t ht => by simpa [X] using ht
  rw [mu_bot_top_eq_sum_crosscut X hX hcov]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.card_eq_zero.mpr, Nat.cast_zero, mul_zero]
  refine Finset.filter_eq_empty_iff.mpr fun Y hY hY' => h (eq_bot_iff.mpr ?_)
  exact hY' ▸ Finset.inf_mono (Finset.mem_powersetCard.mp hY).1

open Classical in
/-- **Corollary 3.9.5**, dual form. If `1̂` is not the join of the atoms of a finite lattice `L`,
then `μ(0̂, 1̂) = 0`. -/
@[enumerative_combinatorics "cor_3_9_5b"]
theorem mu_bot_top_eq_zero_of_sup_atoms_ne_top [Fintype L] [DecidableEq L] [LocallyFiniteOrder L]
    (h : ({t | IsAtom t} : Finset L).sup id ≠ ⊤) : mu ℤ (⊥ : L) ⊤ = 0 := by
  have : IsAtomic L := Finite.to_isAtomic
  set X : Finset L := {t | IsAtom t}
  have hX : ⊥ ∉ X := by simpa [X] using fun h : IsAtom (⊥ : L) => h.1 rfl
  have hcov : ∀ s, s ≠ ⊥ → ∃ t ∈ X, t ≤ s := fun s hs => by
    obtain ⟨a, ha, has⟩ := (eq_bot_or_exists_atom_le s).resolve_left hs
    exact ⟨a, by simpa [X] using ha, has⟩
  rw [mu_bot_top_eq_sum_crosscut_dual X hX hcov]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.card_eq_zero.mpr, Nat.cast_zero, mul_zero]
  refine Finset.filter_eq_empty_iff.mpr fun Y hY hY' => h (eq_top_iff.mpr ?_)
  exact hY' ▸ Finset.sup_mono (Finset.mem_powersetCard.mp hY).1

end EnumerativeCombinatorics
