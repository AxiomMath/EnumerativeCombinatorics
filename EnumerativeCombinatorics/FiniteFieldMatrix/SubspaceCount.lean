/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

/-!
# Subspaces of a vector space over a finite field

Proposition 1.7.2 of Stanley, *Enumerative Combinatorics* Vol. 1 (p. 64): the number of
`k`-dimensional subspaces of `F_q ^ n` is the q-binomial coefficient `(n k)` evaluated at `q`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

/-- Peeling off the `i = 0` factor of `∏_{i ≤ k} (x ^ (m + 1) - x ^ i)`. -/
theorem prod_range_succ_pow_sub_pow {R : Type*} [CommRing R] (x : R) (m k : ℕ) :
    ∏ i ∈ range (k + 1), (x ^ (m + 1) - x ^ i) =
      (x ^ (m + 1) - 1) * x ^ k * ∏ i ∈ range k, (x ^ m - x ^ i) := by
  rw [prod_range_succ', pow_zero, mul_comm, mul_assoc]
  congr 1
  rw [prod_congr rfl (fun i _ => (show x ^ (m + 1) - x ^ (i + 1) = x * (x ^ m - x ^ i) by ring)),
    prod_mul_distrib, prod_const, card_range]

/-- The polynomial identity behind Proposition 1.7.2:
`∏_{i<k} (q ^ n - q ^ i) = (n k) ∏_{i<k} (q ^ k - q ^ i)` in `ℤ[q]`. -/
@[enumerative_combinatorics "lem_1_7_p64_qbinom_prod"]
theorem prod_X_pow_sub_X_pow_eq_qBinom_mul (n k : ℕ) :
    ∏ i ∈ range k, ((X : ℤ[X]) ^ n - X ^ i) =
      qBinom ℤ n k * ∏ i ∈ range k, ((X : ℤ[X]) ^ k - X ^ i) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qBinom]
    | succ k => simp [qBinom, prod_range_succ']
  | succ n ih =>
    cases k with
    | zero => simp [qBinom]
    | succ k =>
      rw [prod_range_succ_pow_sub_pow, qBinom, add_mul, ← ih (k + 1), prod_range_succ_pow_sub_pow,
        prod_range_succ (fun i => (X : ℤ[X]) ^ n - X ^ i) k,
        show X ^ (n - k) * qBinom ℤ n k * ((X ^ (k + 1) - 1) * X ^ k *
          ∏ i ∈ range k, ((X : ℤ[X]) ^ k - X ^ i)) = X ^ (n - k) * (X ^ (k + 1) - 1) * X ^ k *
          (qBinom ℤ n k * ∏ i ∈ range k, ((X : ℤ[X]) ^ k - X ^ i)) by ring, ← ih k]
      rcases le_or_gt k n with hkn | hkn
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
        simp only [Nat.add_sub_cancel_left]
        ring
      · simp [prod_eq_zero (f := fun i => (X : ℤ[X]) ^ n - X ^ i) (mem_range.2 hkn) (sub_self _)]

/-- `qBinom` commutes with mapping the coefficients along a ring homomorphism. -/
@[simp]
theorem qBinom_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n k : ℕ) :
    (qBinom R n k).map f = qBinom S n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinom]
  | succ n ih => cases k <;> simp [qBinom, ih]

/-- The number of linearly independent `k`-tuples in `V` is the number of `k`-dimensional
subspaces of `V` times the number of linearly independent `k`-tuples in `Fin k → F`. -/
theorem card_finrank_mul_card_linearIndependent (F : Type*) [Field F]
    (V : Type*) [AddCommGroup V] [Module F V] [Finite V] (k : ℕ) :
    Nat.card {W : Submodule F V // Module.finrank F W = k} *
        Nat.card {s : Fin k → Fin k → F // LinearIndependent F s} =
      Nat.card {s : Fin k → V // LinearIndependent F s} := by
  classical
  have : Module.Finite F V := Module.Finite.of_finite
  let S := {W : Submodule F V // Module.finrank F W = k}
  let L := {s : Fin k → V // LinearIndependent F s}
  let f : L → S := fun s => ⟨Submodule.span F (Set.range s.1), by
    rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩
  have hfib (W : S) : Nat.card {x : L // f x = W} =
      Nat.card {s : Fin k → Fin k → F // LinearIndependent F s} := by
    have e1 : {x : L // f x = W} ≃ {s : Fin k → W.1 // LinearIndependent F s} :=
      { toFun := fun x => ⟨fun i => ⟨x.1.1 i,
            (congrArg Subtype.val x.2).le (Submodule.subset_span ⟨i, rfl⟩)⟩,
          LinearIndependent.of_comp W.1.subtype x.1.2⟩
        invFun := fun s => ⟨⟨W.1.subtype ∘ s.1, s.2.map' _ (Submodule.ker_subtype _)⟩,
          Subtype.ext <| Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (s.1 i).2))
            ((finrank_span_eq_card (s.2.map' _ (Submodule.ker_subtype _))).trans
              ((Fintype.card_fin k).trans W.2.symm))⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun s => by ext; rfl }
    have e2 : W.1 ≃ₗ[F] (Fin k → F) := LinearEquiv.ofFinrankEq _ _ (by simpa using W.2)
    rw [Nat.card_congr e1]
    exact Nat.card_congr
      { toFun := fun s => ⟨e2 ∘ s.1, s.2.map' _ e2.ker⟩
        invFun := fun s => ⟨e2.symm ∘ s.1, s.2.map' _ e2.symm.ker⟩
        left_inv := fun s => by ext; simp
        right_inv := fun s => by ext; simp }
  have : Fintype S := Fintype.ofFinite S
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp_rw [hfib]
  rw [sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- **Proposition 1.7.2.** The number of `k`-dimensional subspaces of `F_q ^ n` is `(n k)`
evaluated at `q = #F_q`. -/
@[enumerative_combinatorics "prop_1_7_2"]
theorem card_finrank_eq_qBinom_eval (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    Nat.card {W : Submodule F (Fin n → F) // Module.finrank F W = k} =
      (qBinom ℕ n k).eval (Fintype.card F) := by
  classical
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hcast (m : ℕ) (hm : k ≤ m) : ((∏ i ∈ range k, (q ^ m - q ^ i) : ℕ) : ℤ) =
      ∏ i ∈ range k, ((q : ℤ) ^ m - (q : ℤ) ^ i) := by
    rw [Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq.le ((mem_range.1 hi).le.trans hm))]
    push_cast
    rfl
  have key : (Nat.card {W : Submodule F (Fin n → F) // Module.finrank F W = k} : ℤ) *
      ∏ i ∈ range k, ((q : ℤ) ^ k - (q : ℤ) ^ i) =
      ∏ i ∈ range k, ((q : ℤ) ^ n - (q : ℤ) ^ i) := by
    rcases le_or_gt k n with hkn | hkn
    · have h := card_finrank_mul_card_linearIndependent F (Fin n → F) k
      rw [card_linearIndependent (by simp), card_linearIndependent (by simpa using hkn)] at h
      simp only [Module.finrank_fin_fun] at h
      rw [Fin.prod_univ_eq_prod_range (fun i => q ^ k - q ^ i),
        Fin.prod_univ_eq_prod_range (fun i => q ^ n - q ^ i)] at h
      rw [← hcast k le_rfl, ← hcast n hkn]
      exact_mod_cast h
    · have : IsEmpty {W : Submodule F (Fin n → F) // Module.finrank F W = k} := by
        refine ⟨fun W => ?_⟩
        have := W.1.finrank_le
        simp only [W.2, Module.finrank_fin_fun] at this
        omega
      rw [Nat.card_of_isEmpty,
        prod_eq_zero (f := fun i => (q : ℤ) ^ n - (q : ℤ) ^ i) (mem_range.2 hkn) (sub_self _)]
      simp
  have hpoly := congrArg (eval (q : ℤ)) (prod_X_pow_sub_X_pow_eq_qBinom_mul n k)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_mul] at hpoly
  rw [← qBinom_map (Nat.castRingHom ℤ), eval_natCast_map] at hpoly
  have hc : ∏ i ∈ range k, ((q : ℤ) ^ k - (q : ℤ) ^ i) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2
      (ne_of_gt (pow_lt_pow_right₀ (by exact_mod_cast hq) (mem_range.1 hi)))
  have := mul_right_cancel₀ hc (key.trans hpoly)
  exact Nat.cast_injective (R := ℤ) (by simpa using this)

end EnumerativeCombinatorics
