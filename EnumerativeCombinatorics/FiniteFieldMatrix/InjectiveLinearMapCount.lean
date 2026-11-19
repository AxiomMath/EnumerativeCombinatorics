/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Counting injective maps out of `⨁_a R ⧸ (f ^ λ_a)`

Let `R` be a principal ideal domain, `f ∈ R` irreducible with `R ⧸ (f ^ e)` finite of cardinality
`Q ^ e` for every `e`, and `W` a finite `R`-module. We count the injective `R`-linear maps
`⨁_a R ⧸ (f ^ λ_a) → W` in terms of the cardinalities of the `f ^ r`-torsion submodules of `W`.
Taking `W = ⨁_a R ⧸ (f ^ λ_a)` itself counts its automorphisms, which is the content of
Theorem 1.10.7 of Stanley's *Enumerative Combinatorics*, Vol. 1.

## Main results

* `EnumerativeCombinatorics.card_injective_pi`: the number of injective
  linear maps `⨁_a R ⧸ (f ^ λ_a) → W` is `injectiveCountFormula Q T n λ`, where `T r` is the
  cardinality of the `f ^ r`-torsion of `W`.
* `EnumerativeCombinatorics.card_torsionBy_quot`: the `f ^ r`-torsion of
  `R ⧸ (f ^ μ)` has `Q ^ min μ r` elements.

## Implementation notes

The count proceeds by adding the summands one at a time, the newly added summand `R ⧸ (f ^ e)`
having the smallest exponent. A map `R ⧸ (f ^ e) × N → W` is the pair of `w = φ (1, 0)`, killed by
`f ^ e`, and an injective `ψ : N → W`; it is injective iff `f ^ (e - 1) • w` avoids the image under
`ψ` of the socle of `N`. Since every element of the socle of `N` is divisible by `f ^ (e - 1)`,
that image lies in `f ^ (e - 1) • W`, which gives the number of admissible `w` without any linear
algebra over the residue field.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 1][stanley2012], Theorem 1.10.7.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Submodule Finset Function

variable {R : Type*} [CommRing R]

section Quot

/-- Scalar multiplication on `R ⧸ I` is multiplication of representatives. -/
lemma smul_idealQuotientMk (I : Ideal R) (r c : R) :
    r • (Ideal.Quotient.mk I c) = Ideal.Quotient.mk I (r * c) := by
  simp [Algebra.smul_def]

/-- For `μ ≤ r`, `f ^ r` kills every element of `R ⧸ (f ^ μ)`. -/
lemma pow_smul_quot_eq_zero (f : R) {μ r : ℕ} (h : μ ≤ r) (x : R ⧸ Ideal.span {f ^ μ}) :
    f ^ r • x = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [smul_idealQuotientMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact (pow_dvd_pow f h).mul_right c

variable [IsDomain R] {f : R}

/-- In `R ⧸ (f ^ μ)` with `r ≤ μ`, an element is killed by `f ^ r` iff it is a multiple of
`f ^ (μ - r)`. -/
lemma pow_smul_eq_zero_iff (hf : f ≠ 0) {μ r : ℕ} (hr : r ≤ μ) (c : R) :
    f ^ r • Ideal.Quotient.mk (Ideal.span {f ^ μ}) c = 0 ↔ f ^ (μ - r) ∣ c := by
  rw [smul_idealQuotientMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    ← pow_mul_pow_sub f hr]
  exact mul_dvd_mul_iff_left (pow_ne_zero r hf)

/-- For `1 ≤ e ≤ μ`, every element of `R ⧸ (f ^ μ)` killed by `f` is a multiple of
`f ^ (e - 1)`. -/
lemma exists_eq_pow_smul_of_smul_eq_zero (hf : f ≠ 0) {μ e : ℕ} (he : 1 ≤ e) (heμ : e ≤ μ)
    (x : R ⧸ Ideal.span {f ^ μ}) (hx : f • x = 0) : ∃ z, x = f ^ (e - 1) • z := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  have : f ^ 1 • Ideal.Quotient.mk (Ideal.span {f ^ μ}) c = 0 := by rwa [pow_one]
  rw [pow_smul_eq_zero_iff hf (by omega)] at this
  obtain ⟨d, rfl⟩ := this
  refine ⟨Ideal.Quotient.mk _ (f ^ (μ - e) * d), ?_⟩
  rw [smul_idealQuotientMk, ← mul_assoc, ← pow_add]
  congr 3
  omega

/-- The `f ^ r`-torsion of `R ⧸ (f ^ μ)` has `Q ^ min μ r` elements. -/
lemma card_torsionBy_quot (hf : f ≠ 0) (Q : ℕ)
    (hQ : ∀ e, Nat.card (R ⧸ Ideal.span {f ^ e}) = Q ^ e) (μ r : ℕ) :
    Nat.card (torsionBy R (R ⧸ Ideal.span {f ^ μ}) (f ^ r)) = Q ^ min μ r := by
  rcases le_total μ r with h | h
  · have htop : torsionBy R (R ⧸ Ideal.span {f ^ μ}) (f ^ r) = ⊤ := by
      ext x
      simp only [mem_torsionBy_iff, mem_top, iff_true]
      exact pow_smul_quot_eq_zero f h x
    rw [htop, min_eq_left h, ← hQ μ]
    exact Nat.card_congr Submodule.topEquiv.toEquiv
  · let g : R →ₗ[R] R ⧸ Ideal.span {f ^ μ} :=
      (Ideal.span {f ^ μ}).mkQ ∘ₗ LinearMap.mulLeft R (f ^ (μ - r))
    have hg : ∀ y, g y = Ideal.Quotient.mk _ (f ^ (μ - r) * y) := fun y => rfl
    have hrange : LinearMap.range g = torsionBy R _ (f ^ r) := by
      ext x
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [mem_torsionBy_iff, pow_smul_eq_zero_iff hf h, LinearMap.mem_range]
      constructor
      · rintro ⟨y, hy⟩
        rw [hg, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
        simpa using dvd_sub (dvd_mul_right (f ^ (μ - r)) y)
          ((pow_dvd_pow f (by omega : μ - r ≤ μ)).trans hy)
      · rintro ⟨y, rfl⟩
        exact ⟨y, rfl⟩
    have hker : LinearMap.ker g = Ideal.span {f ^ r} := by
      ext y
      rw [LinearMap.mem_ker, hg, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        Ideal.mem_span_singleton, ← pow_sub_mul_pow f h]
      exact mul_dvd_mul_iff_left (pow_ne_zero _ hf)
    rw [← hrange, ← Nat.card_congr g.quotKerEquivRange.toEquiv, min_eq_right h, ← hQ r, hker]

end Quot

section Pi

/-- The `c`-torsion of a finite product of modules has as many elements as the product of the
`c`-torsion submodules of the factors. -/
lemma card_torsionBy_pi {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (c : R) :
    Nat.card (torsionBy R (Π i, M i) c) = ∏ i, Nat.card (torsionBy R (M i) c) := by
  rw [← Nat.card_pi]
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight ?_).trans
    (Equiv.subtypePiEquivPi (p := fun i (y : M i) => y ∈ torsionBy R (M i) c))
  intro x
  simp [mem_torsionBy_iff, funext_iff]

/-- If every exponent `p i` is positive, the `f`-torsion of `Π i, R ⧸ (f ^ p i)` has
`Q ^ |ι|` elements. -/
lemma card_torsionBy_pi_quot [IsDomain R] {f : R} (hf : f ≠ 0) (Q : ℕ)
    (hQ : ∀ e, Nat.card (R ⧸ Ideal.span {f ^ e}) = Q ^ e) {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, 1 ≤ p i) :
    Nat.card (torsionBy R (Π i, R ⧸ Ideal.span {f ^ p i}) f) = Q ^ Fintype.card ι := by
  rw [card_torsionBy_pi]
  have : ∀ i, Nat.card (torsionBy R (R ⧸ Ideal.span {f ^ p i}) f) = Q := fun i => by
    have := card_torsionBy_quot hf Q hQ (p i) 1
    rwa [pow_one, min_eq_right (hp i), pow_one] at this
  rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ]

end Pi

section General

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A linear map out of an `f`-power torsion module is injective as soon as it is injective on the
`f`-torsion. -/
lemma injective_of_torsionBy (f : R) (hM : ∀ x : M, ∃ k : ℕ, f ^ k • x = 0) (φ : M →ₗ[R] N)
    (h : ∀ x : M, f • x = 0 → φ x = 0 → x = 0) : Injective φ := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  have hk : f ^ Nat.find (hM x) • x = 0 := Nat.find_spec (hM x)
  have hk0 : Nat.find (hM x) ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_smul] at hk
    exact hne hk
  have hmin : ¬ f ^ (Nat.find (hM x) - 1) • x = 0 := Nat.find_min (hM x) (by omega)
  refine hmin (h _ ?_ ?_)
  · rwa [smul_smul, mul_pow_sub_one hk0]
  · rw [map_smul, hx, smul_zero]

/-- If a submodule `S` lies in the range of `g`, then the preimage of `S` under `g` has
`|S| * |ker g|` elements. -/
lemma card_comap_of_le_range [Finite M] (g : M →ₗ[R] N) (S : Submodule R N)
    (hS : S ≤ LinearMap.range g) :
    Nat.card (S.comap g) = Nat.card S * Nat.card (LinearMap.ker g) := by
  let g' : S.comap g →ₗ[R] S := g.restrict (fun x hx => hx)
  have hsurj : Surjective g' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hS hy
    exact ⟨⟨x, hy⟩, rfl⟩
  have hker : Nat.card (LinearMap.ker g') = Nat.card (LinearMap.ker g) :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1,
          LinearMap.mem_ker.2 (congrArg Subtype.val (LinearMap.mem_ker.1 x.2))⟩
        invFun := fun y => ⟨⟨y.1, by
          rw [Submodule.mem_comap, LinearMap.mem_ker.1 y.2]
          exact S.zero_mem⟩, by
          rw [LinearMap.mem_ker]
          ext
          simp [g']⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker g'),
    Nat.card_congr (g'.quotKerEquivOfSurjective hsurj).toEquiv, hker, mul_comm]

/-- A subsingleton module admits exactly one injective linear map into `N`. -/
lemma card_injective_of_subsingleton [Subsingleton M] :
    Nat.card {φ : M →ₗ[R] N // Injective φ} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, fun x y _ => Subsingleton.elim x y⟩,
    fun φ => Subtype.ext (LinearMap.ext fun x => ?_)⟩
  rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Linearly equivalent modules admit equally many injective linear maps into `N`. -/
lemma card_injective_congr {P P' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup P']
    [Module R P'] (E : P ≃ₗ[R] P') :
    Nat.card {φ : P →ₗ[R] N // Injective φ} = Nat.card {φ : P' →ₗ[R] N // Injective φ} :=
  Nat.card_congr
    { toFun := fun φ => ⟨φ.1 ∘ₗ E.symm.toLinearMap, φ.2.comp E.symm.injective⟩
      invFun := fun φ => ⟨φ.1 ∘ₗ E.toLinearMap, φ.2.comp E.injective⟩
      left_inv := fun φ => Subtype.ext (LinearMap.ext fun _ => by simp)
      right_inv := fun φ => Subtype.ext (LinearMap.ext fun _ => by simp) }

/-- The linear automorphisms of a finite module are exactly its injective linear endomorphisms. -/
lemma card_linearEquiv_eq [Finite M] :
    Nat.card (M ≃ₗ[R] M) = Nat.card {φ : M →ₗ[R] M // Injective φ} :=
  Nat.card_congr
    { toFun := fun e => ⟨e.toLinearMap, e.injective⟩
      invFun := fun φ => LinearEquiv.ofBijective φ.1 (Finite.injective_iff_bijective.1 φ.2)
      left_inv := fun _ => LinearEquiv.ext fun _ => rfl
      right_inv := fun _ => Subtype.ext (LinearMap.ext fun _ => rfl) }

/-- There are finitely many linear maps between finite modules. -/
lemma finite_linearMap [Finite M] [Finite N] : Finite (M →ₗ[R] N) :=
  Finite.of_injective _ DFunLike.coe_injective

end General

section Step

variable {N W : Type*} [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]

/-- The map `R ⧸ (f ^ e) → W` sending `1` to `w`. -/
noncomputable def liftQuotSpanPow (f : R) (e : ℕ) (w : W) (hw : f ^ e • w = 0) :
    (R ⧸ Ideal.span {f ^ e}) →ₗ[R] W :=
  Submodule.liftQSpanSingleton (f ^ e) (LinearMap.toSpanSingleton R W w) (by simpa using hw)

/-- `liftQuotSpanPow f e w hw` sends the class of `c` to `c • w`. -/
lemma liftQuotSpanPow_mk (f : R) (e : ℕ) (w : W) (hw : f ^ e • w = 0) (c : R) :
    liftQuotSpanPow f e w hw (Ideal.Quotient.mk _ c) = c • w := by
  rw [← Ideal.Quotient.mk_eq_mk]
  exact Submodule.liftQSpanSingleton_apply _ _ _ _

/-- A linear map `φ : R ⧸ (f ^ e) × N → W` satisfies `f ^ e • φ (1, 0) = 0`. -/
lemma pow_smul_apply_one_zero (f : R) (e : ℕ) (φ : (R ⧸ Ideal.span {f ^ e}) × N →ₗ[R] W) :
    f ^ e • φ (1, 0) = 0 := by
  rw [← map_smul, Prod.smul_mk, smul_zero]
  have : f ^ e • (1 : R ⧸ Ideal.span {f ^ e}) = 0 := pow_smul_quot_eq_zero f le_rfl 1
  rw [this, Prod.mk_zero_zero, map_zero]

/-- A linear map `φ : R ⧸ (f ^ e) × N → W` is recovered from `φ (1, 0)` and its restriction
to `N`. -/
lemma liftQuotSpanPow_coprod_eq (f : R) (e : ℕ) (φ : (R ⧸ Ideal.span {f ^ e}) × N →ₗ[R] W) :
    (liftQuotSpanPow f e (φ (1, 0)) (pow_smul_apply_one_zero f e φ)).coprod
      (φ ∘ₗ LinearMap.inr R _ N) = φ := by
  refine LinearMap.ext fun ⟨x, n⟩ => ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.coprod_apply, liftQuotSpanPow_mk, LinearMap.comp_apply, LinearMap.inr_apply,
    ← map_smul, ← map_add, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  refine congrArg φ (Prod.ext ?_ rfl)
  exact (smul_idealQuotientMk _ c 1).trans (by rw [mul_one])

variable [IsDomain R] [IsPrincipalIdealRing R] {f : R}

omit [IsPrincipalIdealRing R] in
/-- If the map `R ⧸ (f ^ e) × N → W` given by `w` and `ψ` is injective, then so is `ψ`, and
`f ^ (e - 1) • w` is not in the image under `ψ` of the `f`-torsion of `N`. -/
lemma injective_and_notMem_of_injective_coprod (hf : Irreducible f) {e : ℕ} (he : 1 ≤ e)
    (w : W) (hw : f ^ e • w = 0) (ψ : N →ₗ[R] W)
    (hinj : Injective ((liftQuotSpanPow f e w hw).coprod ψ)) :
    Injective ψ ∧ f ^ (e - 1) • w ∉ (torsionBy R N f).map ψ := by
  refine ⟨fun x y hxy => congrArg Prod.snd (@hinj (0, x) (0, y) (by simpa using hxy)), ?_⟩
  rintro ⟨n, -, hn'⟩
  have h0 := @hinj (Ideal.Quotient.mk _ (f ^ (e - 1)), -n) 0 (by
    rw [map_zero, LinearMap.coprod_apply, liftQuotSpanPow_mk, map_neg, hn', add_neg_cancel])
  have := congrArg Prod.fst h0
  simp only [Prod.fst_zero] at this
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    pow_dvd_pow_iff hf.ne_zero hf.not_isUnit] at this
  omega

/-- For `N` an `f`-power torsion module, the map `R ⧸ (f ^ e) × N → W` given by `w` and `ψ` is
injective if `ψ` is injective and `f ^ (e - 1) • w` is not in the image under `ψ` of the
`f`-torsion of `N`. -/
lemma injective_coprod_of_injective (hf : Irreducible f) {e : ℕ} (he : 1 ≤ e) (w : W)
    (hw : f ^ e • w = 0) (ψ : N →ₗ[R] W) (hNt : ∀ x : N, ∃ k : ℕ, f ^ k • x = 0)
    (hψ : Injective ψ) (hw' : f ^ (e - 1) • w ∉ (torsionBy R N f).map ψ) :
    Injective ((liftQuotSpanPow f e w hw).coprod ψ) := by
  apply injective_of_torsionBy f
  · rintro ⟨x, n⟩
    obtain ⟨k, hk⟩ := hNt n
    refine ⟨e + k, ?_⟩
    ext
    · simp only [Prod.smul_fst, Prod.fst_zero]
      exact pow_smul_quot_eq_zero f (by omega) x
    · simp only [Prod.smul_snd, Prod.snd_zero]
      rw [pow_add, mul_smul, hk, smul_zero]
  rintro ⟨x, n⟩ hfx hφ
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hfx1 : f ^ 1 • Ideal.Quotient.mk (Ideal.span {f ^ e}) c = 0 := by
    rw [pow_one]
    exact congrArg Prod.fst hfx
  have hfn : f • n = 0 := congrArg Prod.snd hfx
  rw [pow_smul_eq_zero_iff hf.ne_zero he] at hfx1
  obtain ⟨c', rfl⟩ := hfx1
  rw [LinearMap.coprod_apply, liftQuotSpanPow_mk] at hφ
  by_cases hdvd : f ∣ c'
  · have hx0 : Ideal.Quotient.mk (Ideal.span {f ^ e}) (f ^ (e - 1) * c') = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨d, rfl⟩ := hdvd
      exact ⟨d, by rw [← mul_assoc, pow_sub_one_mul (by omega : e ≠ 0)]⟩
    have hw0 : (f ^ (e - 1) * c') • w = 0 := by
      rw [← liftQuotSpanPow_mk f e w hw, hx0, map_zero]
    rw [hw0, zero_add] at hφ
    have : n = 0 := hψ (by rw [hφ, map_zero])
    simp [hx0, this]
  · exfalso
    obtain ⟨u, v, huv⟩ := hf.coprime_iff_not_dvd.2 hdvd
    apply hw'
    refine ⟨-(v • n), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_torsionBy_iff, smul_neg, smul_comm, hfn, smul_zero, neg_zero]
    · have hψn : ψ n = -((f ^ (e - 1) * c') • w) := eq_neg_of_add_eq_zero_right hφ
      have hfe : f ^ e = f * f ^ (e - 1) := (mul_pow_sub_one (by omega : e ≠ 0) f).symm
      have hsplit : f ^ (e - 1) = u * f ^ e + v * (f ^ (e - 1) * c') := by
        rw [hfe]
        linear_combination (-(f ^ (e - 1))) * huv
      calc ψ (-(v • n)) = (v * (f ^ (e - 1) * c')) • w := by
              rw [map_neg, map_smul, hψn, smul_neg, neg_neg, smul_smul]
        _ = f ^ (e - 1) • w := by
              conv_rhs => rw [hsplit]
              rw [add_smul, mul_smul u, hw, smul_zero, zero_add]

/-- For `N` an `f`-power torsion module, the map `R ⧸ (f ^ e) × N → W` given by `w` and `ψ` is
injective iff `ψ` is injective and `f ^ (e - 1) • w` is not in the image under `ψ` of the
`f`-torsion of `N`. -/
lemma injective_coprod_iff (hf : Irreducible f) {e : ℕ} (he : 1 ≤ e) (w : W)
    (hw : f ^ e • w = 0) (ψ : N →ₗ[R] W) (hNt : ∀ x : N, ∃ k : ℕ, f ^ k • x = 0) :
    Injective ((liftQuotSpanPow f e w hw).coprod ψ) ↔
      Injective ψ ∧ f ^ (e - 1) • w ∉ (torsionBy R N f).map ψ :=
  ⟨injective_and_notMem_of_injective_coprod hf he w hw ψ,
    fun h => injective_coprod_of_injective hf he w hw ψ hNt h.1 h.2⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- If `ψ : N → W` is injective, every element of the `f`-torsion of `N` is divisible by
`f ^ (e - 1)`, and that torsion has `Q ^ k` elements, then the number of `w` killed by `f ^ e`
with `f ^ (e - 1) • w` outside the image of the `f`-torsion of `N` is
`|W[f ^ e]| - Q ^ k * |W[f ^ (e - 1)]|`. -/
lemma natCard_pow_smul_eq_zero_and_notMem_map {e : ℕ} (he : 1 ≤ e) [Finite W] (ψ : N →ₗ[R] W)
    (hψ : Injective ψ) (hNs : ∀ x : N, f • x = 0 → ∃ z : N, x = f ^ (e - 1) • z)
    (Q k : ℕ) (hNc : Nat.card (torsionBy R N f) = Q ^ k) :
    Nat.card {w : W // f ^ e • w = 0 ∧ f ^ (e - 1) • w ∉ (torsionBy R N f).map ψ} =
      Nat.card (torsionBy R W (f ^ e)) - Q ^ k * Nat.card (torsionBy R W (f ^ (e - 1))) := by
  set S := (torsionBy R N f).map ψ
  let g : W →ₗ[R] W := LinearMap.lsmul R W (f ^ (e - 1))
  have hgker : LinearMap.ker g = torsionBy R W (f ^ (e - 1)) := by
    ext w
    simp [g]
  have hSf : ∀ s ∈ S, f • s = 0 := by
    rintro s ⟨n, hn, rfl⟩
    rw [SetLike.mem_coe, mem_torsionBy_iff] at hn
    rw [← map_smul, hn, map_zero]
  have hfe : ∀ w : W, f ^ e • w = f • f ^ (e - 1) • w := fun w => by
    rw [smul_smul, mul_pow_sub_one (by omega : e ≠ 0)]
  have hle : S.comap g ≤ torsionBy R W (f ^ e) := by
    intro w hw
    rw [mem_torsionBy_iff, hfe]
    exact hSf _ hw
  have hSr : S ≤ LinearMap.range g := by
    rintro s ⟨n, hn, rfl⟩
    rw [SetLike.mem_coe, mem_torsionBy_iff] at hn
    obtain ⟨z, rfl⟩ := hNs n hn
    exact ⟨ψ z, by simp [g]⟩
  have hSc : Nat.card S = Q ^ k := by
    rw [← hNc]
    exact (Nat.card_congr (Submodule.equivMapOfInjective ψ hψ _).toEquiv).symm
  have hset : {w : W | f ^ e • w = 0 ∧ f ^ (e - 1) • w ∉ S} =
      (torsionBy R W (f ^ e) : Set W) \ (S.comap g : Set W) := by
    ext w
    simp [g]
  have := Set.ncard_sdiff (s := (S.comap g : Set W)) (t := (torsionBy R W (f ^ e) : Set W)) hle
    (Set.toFinite _)
  rw [← hset] at this
  rw [← Nat.card_coe_set_eq] at this
  change Nat.card {w : W // f ^ e • w = 0 ∧ f ^ (e - 1) • w ∉ S} = _ at this
  rw [this, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  change Nat.card (torsionBy R W (f ^ e)) - Nat.card (S.comap g) = _
  rw [card_comap_of_le_range g S hSr, hSc, hgker]

/-- One step of the count: adding a summand `R ⧸ (f ^ e)` whose exponent is at most those of
`N`. -/
theorem card_injective_prod (hf : Irreducible f) (Q : ℕ) {e : ℕ} (he : 1 ≤ e)
    [Finite N] [Finite W] [Finite (R ⧸ Ideal.span {f ^ e})]
    (hNt : ∀ x : N, ∃ k : ℕ, f ^ k • x = 0)
    (hNs : ∀ x : N, f • x = 0 → ∃ z : N, x = f ^ (e - 1) • z)
    (k : ℕ) (hNc : Nat.card (torsionBy R N f) = Q ^ k) :
    Nat.card {φ : (R ⧸ Ideal.span {f ^ e}) × N →ₗ[R] W // Injective φ} =
      Nat.card {ψ : N →ₗ[R] W // Injective ψ} *
        (Nat.card (torsionBy R W (f ^ e)) - Q ^ k * Nat.card (torsionBy R W (f ^ (e - 1)))) := by
  classical
  have : Finite (N →ₗ[R] W) := finite_linearMap
  set A := R ⧸ Ideal.span {f ^ e}
  have h1 : ∀ φ : A × N →ₗ[R] W, f ^ e • φ (1, 0) = 0 := pow_smul_apply_one_zero f e
  have heq : ∀ φ : A × N →ₗ[R] W,
      (liftQuotSpanPow f e (φ (1, 0)) (h1 φ)).coprod (φ ∘ₗ LinearMap.inr R A N) = φ :=
    liftQuotSpanPow_coprod_eq f e
  have hinj : ∀ φ : {φ : A × N →ₗ[R] W // Injective φ},
      Injective (φ.1 ∘ₗ LinearMap.inr R A N) ∧
        f ^ (e - 1) • φ.1 (1, 0) ∉ (torsionBy R N f).map (φ.1 ∘ₗ LinearMap.inr R A N) :=
    fun φ => injective_and_notMem_of_injective_coprod hf he _ (h1 φ.1) _ (by rw [heq]; exact φ.2)
  let E : {φ : A × N →ₗ[R] W // Injective φ} ≃
      Σ ψ : {ψ : N →ₗ[R] W // Injective ψ},
        {w : W // f ^ e • w = 0 ∧ f ^ (e - 1) • w ∉ (torsionBy R N f).map ψ.1} :=
    { toFun := fun φ => ⟨⟨φ.1 ∘ₗ LinearMap.inr R A N, (hinj φ).1⟩,
        ⟨φ.1 (1, 0), h1 φ.1, (hinj φ).2⟩⟩
      invFun := fun p => ⟨(liftQuotSpanPow f e p.2.1 p.2.2.1).coprod p.1.1,
        (injective_coprod_iff hf he _ _ _ hNt).2 ⟨p.1.2, p.2.2.2⟩⟩
      left_inv := fun φ => Subtype.ext (heq φ.1)
      right_inv := by
        rintro ⟨⟨ψ, hψ⟩, ⟨w, hw1, hw2⟩⟩
        have hc : ((liftQuotSpanPow f e w hw1).coprod ψ) ∘ₗ LinearMap.inr R A N = ψ :=
          LinearMap.coprod_inr _ _
        have hw : ((liftQuotSpanPow f e w hw1).coprod ψ) (1, 0) = w := by
          rw [LinearMap.coprod_apply, map_zero, add_zero,
            show (1 : A) = Ideal.Quotient.mk _ 1 from rfl, liftQuotSpanPow_mk, one_smul]
        simp only
        congr 1
        · exact Subtype.ext hc
        · rw [Subtype.heq_iff_coe_eq]
          · exact hw
          · intro x
            rw [hc] }
  have : Fintype {ψ : N →ₗ[R] W // Injective ψ} := Fintype.ofFinite _
  rw [Nat.card_congr E, Nat.card_sigma]
  simp_rw [fun ψ : {ψ : N →ₗ[R] W // Injective ψ} =>
    natCard_pow_smul_eq_zero_and_notMem_map he ψ.1 ψ.2 hNs Q k hNc]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card]

end Step

section Induction

/-- The number of injective linear maps `⨁_a R ⧸ (f ^ p a) → W`, where `Q ^ e` is the cardinality
of `R ⧸ (f ^ e)`, `T r` that of the `f ^ r`-torsion of `W`, and `n` bounds the exponents `p a`. -/
def injectiveCountFormula (Q : ℕ) (T : ℕ → ℕ) (n : ℕ) {ι : Type*} [Fintype ι] (p : ι → ℕ) : ℕ :=
  ∏ i ∈ Icc 1 n, ∏ j ∈ range #{a | p a = i}, (T i - Q ^ (#{a | i < p a} + j) * T (i - 1))

/-- The number of `a` satisfying `P` is the number of `a ≠ a0` satisfying `P`, plus one if `a0`
satisfies `P`. -/
lemma card_filter_eq_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (a0 : ι) (P : ι → Prop)
    [DecidablePred P] :
    #{a | P a} = #{a : {a // a ≠ a0} | P a} + if P a0 then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_eq_add_sum_subtype_ne _ a0, add_comm]

/-- Removing an index `a0` of minimal exponent `p a0 ∈ [1, n]` splits off from
`injectiveCountFormula Q T n p` the factor `T (p a0) - Q ^ m * T (p a0 - 1)`, where `m` is the
number of remaining indices. -/
lemma injectiveCountFormula_eq_mul (Q : ℕ) (T : ℕ → ℕ) (n : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (p : ι → ℕ) (a0 : ι) (hmin : ∀ a, p a0 ≤ p a) (hn : 1 ≤ p a0 ∧ p a0 ≤ n) :
    injectiveCountFormula Q T n p = injectiveCountFormula Q T n (fun a : {a // a ≠ a0} => p a) *
      (T (p a0) - Q ^ Fintype.card {a // a ≠ a0} * T (p a0 - 1)) := by
  unfold injectiveCountFormula
  have key : ∀ i ∈ Icc 1 n,
      ∏ j ∈ range #{a | p a = i}, (T i - Q ^ (#{a | i < p a} + j) * T (i - 1)) =
        (∏ j ∈ range #{a : {a // a ≠ a0} | p a = i},
          (T i - Q ^ (#{a : {a // a ≠ a0} | i < p a} + j) * T (i - 1))) *
        if p a0 = i then T (p a0) - Q ^ Fintype.card {a // a ≠ a0} * T (p a0 - 1) else 1 := by
    intro i _
    rw [card_filter_eq_subtype_ne a0 (fun a => p a = i),
      card_filter_eq_subtype_ne a0 (fun a => i < p a)]
    by_cases hie : p a0 = i
    · subst hie
      have hcard : #{a : {a // a ≠ a0} | p a0 < p a} + #{a : {a // a ≠ a0} | p a = p a0} =
          Fintype.card {a // a ≠ a0} := by
        rw [← Finset.card_union_of_disjoint, ← Finset.filter_or, Finset.card_univ.symm]
        · congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := hmin a
          omega
        · rw [Finset.disjoint_filter]
          intro a _ h1 h2
          omega
      simp only [if_true, lt_irrefl, if_false, add_zero]
      rw [Finset.prod_range_succ, hcard]
    · by_cases h : i < p a0
      · have h0 : #{a : {a // a ≠ a0} | p a = i} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a _
          have := hmin a
          omega
        simp [hie, h0]
      · simp [hie, h]
  rw [Finset.prod_congr rfl key, Finset.prod_mul_distrib, Finset.prod_ite_eq,
    if_pos (Finset.mem_Icc.2 hn)]

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- The number of injective linear maps `⨁_a R ⧸ (f ^ p a) → W` is
`injectiveCountFormula Q T n p`. -/
theorem card_injective_pi {f : R} (hf : Irreducible f) (Q : ℕ)
    [∀ e, Finite (R ⧸ Ideal.span {f ^ e})]
    (hQ : ∀ e, Nat.card (R ⧸ Ideal.span {f ^ e}) = Q ^ e)
    (W : Type*) [AddCommGroup W] [Module R W] [Finite W] (T : ℕ → ℕ)
    (hT : ∀ r, Nat.card (torsionBy R W (f ^ r)) = T r) (n : ℕ) :
    ∀ (m : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = m → ∀ (p : ι → ℕ), (∀ a, 1 ≤ p a) →
      (∀ a, p a ≤ n) →
      Nat.card {φ : (Π a, R ⧸ Ideal.span {f ^ p a}) →ₗ[R] W // Injective φ} =
        injectiveCountFormula Q T n p := by
  intro m
  induction m with
  | zero =>
    intro ι _ hι p _ _
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hι
    rw [card_injective_of_subsingleton]
    simp [injectiveCountFormula]
  | succ m ih =>
    intro ι _ hι p hp1 hpn
    classical
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨a0, ha0⟩ := Finite.exists_min p
    have hι' : Fintype.card {a // a ≠ a0} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hι]
      rfl
    let φ : ι → Type _ := fun a => R ⧸ Ideal.span {f ^ p a}
    let E : (Π a, φ a) ≃ₗ[R] φ a0 × (Π b : {a // a ≠ a0}, φ b) :=
      (LinearEquiv.piCongrLeft R φ (Equiv.optionSubtypeNe a0)).symm ≪≫ₗ
        LinearEquiv.piOptionEquivProd R
    have hNt : ∀ x : (Π b : {a // a ≠ a0}, φ b), ∃ k : ℕ, f ^ k • x = 0 :=
      fun x => ⟨n, funext fun b => pow_smul_quot_eq_zero f (hpn b) (x b)⟩
    have hNs : ∀ x : (Π b : {a // a ≠ a0}, φ b), f • x = 0 →
        ∃ z, x = f ^ (p a0 - 1) • z := by
      intro x hx
      choose z hz using fun b : {a // a ≠ a0} =>
        exists_eq_pow_smul_of_smul_eq_zero hf.ne_zero (hp1 a0) (ha0 b) (x b) (congrFun hx b)
      exact ⟨z, funext hz⟩
    have hNc : Nat.card (torsionBy R (Π b : {a // a ≠ a0}, φ b) f) = Q ^ m := by
      rw [← hι']
      exact card_torsionBy_pi_quot hf.ne_zero Q hQ (fun b : {a // a ≠ a0} => p b) fun b => hp1 b
    calc Nat.card {φ' : (Π a, R ⧸ Ideal.span {f ^ p a}) →ₗ[R] W // Injective φ'}
        = Nat.card {φ' : φ a0 × (Π b : {a // a ≠ a0}, φ b) →ₗ[R] W // Injective φ'} :=
          card_injective_congr E
      _ = Nat.card {ψ : (Π b : {a // a ≠ a0}, φ b) →ₗ[R] W // Injective ψ} *
            (T (p a0) - Q ^ m * T (p a0 - 1)) := by
          rw [← hT, ← hT]
          exact card_injective_prod hf Q (hp1 a0) hNt hNs m hNc
      _ = injectiveCountFormula Q T n (fun b : {a // a ≠ a0} => p b) *
            (T (p a0) - Q ^ m * T (p a0 - 1)) :=
          congrArg (· * _) (ih {a // a ≠ a0} hι' (fun b => p b) (fun b => hp1 b) (fun b => hpn b))
      _ = injectiveCountFormula Q T n p := by
          rw [injectiveCountFormula_eq_mul Q T n p a0 ha0 ⟨hp1 a0, hpn a0⟩, hι']

end Induction

section Combinatorics

/-- The number of `a` with `i ≤ p a` is the number with `i < p a` plus the number with
`p a = i`. -/
lemma card_filter_le_eq_card_filter_lt_add {ι : Type*} [Fintype ι] (p : ι → ℕ) (i : ℕ) :
    #{a | i ≤ p a} = #{a | i < p a} + #{a | p a = i} := by
  classical
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_filter]
    intro a _ h1 h2
    omega

/-- `∑ a, min (p a) r = ∑_{j = 1}^{r} #{a | j ≤ p a}`. -/
lemma sum_min_eq_sum_card_filter {ι : Type*} [Fintype ι] (p : ι → ℕ) (r : ℕ) :
    ∑ a, min (p a) r = ∑ j ∈ Icc 1 r, #{a | j ≤ p a} := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.card_filter]
  have : (Icc 1 r).filter (· ≤ p a) = Icc 1 (min (p a) r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [this, Nat.card_Icc]
  omega

/-- Reindexing `∏_{j < c} u (B + j)` as `∏_{j = 1}^{c} u (B + c - j)`. -/
lemma prod_range_add_eq_prod_Icc_add_sub (u : ℕ → ℕ) (B c : ℕ) :
    ∏ j ∈ range c, u (B + j) = ∏ j ∈ Icc 1 c, u (B + c - j) := by
  rw [← Finset.prod_range_reflect (fun j => u (B + j)) c,
    show Icc 1 c = Ico 1 (c + 1) from rfl, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  omega

end Combinatorics

section Polynomial

open Polynomial

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- For `F` finite and `f` monic, `F[X] ⧸ (f ^ e)` is finite. -/
lemma finite_quot_pow [Finite F] (f : F[X]) (hf : f.Monic) (e : ℕ) :
    Finite (F[X] ⧸ Ideal.span {f ^ e}) := by
  have := (AdjoinRoot.powerBasis' (hf.pow e)).finite
  exact (Module.finite_of_finite F : Finite (AdjoinRoot (f ^ e)))

/-- For `f` monic over the finite field `F`, `F[X] ⧸ (f ^ e)` has `(|F| ^ deg f) ^ e` elements. -/
lemma card_quot_pow (f : F[X]) (hf : f.Monic) (e : ℕ) :
    Nat.card (F[X] ⧸ Ideal.span {f ^ e}) = (Fintype.card F ^ f.natDegree) ^ e := by
  have := (AdjoinRoot.powerBasis' (hf.pow e)).finite
  change Nat.card (AdjoinRoot (f ^ e)) = _
  rw [Module.natCard_eq_pow_finrank (K := F), (AdjoinRoot.powerBasis' (hf.pow e)).finrank,
    AdjoinRoot.powerBasis'_dim, natDegree_pow, Nat.card_eq_fintype_card, ← pow_mul, mul_comm]

end Polynomial

end EnumerativeCombinatorics
