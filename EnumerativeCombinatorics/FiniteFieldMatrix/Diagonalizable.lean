/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.FiniteFieldMatrix.CycleIndicator

/-!
# Diagonalizable matrices over a finite field (Corollary 1.10.6)

The generating function `∑_n d_n x^n / γ(n) = (∑_k x^k / γ(k))^q` for the number `d_n` of
diagonalizable `M ∈ Mat(n, q)`, obtained by specializing the cycle indicator of Theorem 1.10.4
(Stanley, *Enumerative Combinatorics* Vol. 1, Section 1.10, pp. 95-96).

## Main definitions

* `linearMonicIrreducible`: The monic linear polynomial `z - a`, as an element of `I(F)`.
* `diagSpecialization`: The specialization of the cycle indicator detecting diagonalizability.

## Main results

* `isDiagonalizable_iff_orbitType`: A matrix is diagonalizable iff every nonempty part of its
  orbit type has a linear polynomial and all parts equal to `1`.
* `diagonalizable_genFun`: The generating function `∑_n d_n x^n / γ(n) = (∑_k x^k / γ(k))^q`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable (F : Type*) [Field F]

section DiagonalizableProof

variable {F}

/-- For a diagonal matrix with entries `d`, the partition `Φ(f)` has all parts `1`, and their
number is the number of `j` with `f(d j) = 0`, divided by `deg f`. -/
theorem orbitType_diagonal_parts {n : ℕ} (d : Fin n → F) (f : MonicIrreducible F) :
    (orbitType (Matrix.diagonal d) f).2.parts =
      Multiset.replicate
        (Nat.card {j // (f : F[X]).eval (d j) = 0} / (f : F[X]).natDegree) 1 := by
  classical
  have haeval : aeval (Matrix.diagonal d) (f : F[X]) =
      Matrix.diagonal fun j => (f : F[X]).eval (d j) := by
    rw [show Matrix.diagonal d = Matrix.diagonalAlgHom F d from rfl,
      Polynomial.aeval_algHom_apply]
    simp [Polynomial.aeval_pi]
  have hr : ∀ i, ((aeval (Matrix.diagonal d) (f : F[X])) ^ i).rank =
      if i = 0 then n else Nat.card {j // (f : F[X]).eval (d j) ≠ 0} := by
    intro i
    rw [haeval, Matrix.diagonal_pow, Matrix.rank_diagonal, Nat.card_eq_fintype_card]
    split_ifs with hi
    · simp [hi]
    · exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp [pow_ne_zero_iff hi])
  have hcard : Nat.card {j // (f : F[X]).eval (d j) = 0} +
      Nat.card {j // (f : F[X]).eval (d j) ≠ 0} = n := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_fin]
    have := Fintype.card_subtype_le (fun j : Fin n => (f : F[X]).eval (d j) = 0)
    rw [Fintype.card_fin] at this
    omega
  unfold orbitType
  dsimp only
  have hs : ∀ i ∈ Icc 1 n, Multiset.replicate
      ((((aeval (Matrix.diagonal d) (f : F[X])) ^ (i - 1)).rank -
          ((aeval (Matrix.diagonal d) (f : F[X])) ^ i).rank -
        (((aeval (Matrix.diagonal d) (f : F[X])) ^ i).rank -
          ((aeval (Matrix.diagonal d) (f : F[X])) ^ (i + 1)).rank)) / (f : F[X]).natDegree) i =
      if i = 1 then Multiset.replicate
        (Nat.card {j // (f : F[X]).eval (d j) = 0} / (f : F[X]).natDegree) 1 else 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [hr, hr, hr]
    by_cases h1 : i = 1
    · subst h1
      rw [if_pos rfl, if_pos rfl, if_neg one_ne_zero, if_neg (by omega)]
      congr 2
      omega
    · rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  rw [Finset.sum_congr rfl hs, Finset.sum_ite_eq']
  split_ifs with h1
  · simp only [Nat.Partition.ofMultiset, Nat.Partition.ofSums]
    rw [if_pos h1]
    exact Multiset.filter_eq_self.2 fun x hx => by simp [Multiset.eq_of_mem_replicate hx]
  · obtain rfl : n = 0 := by simpa using h1
    simp [Nat.Partition.ofMultiset, Nat.Partition.ofSums]

/-- The monic linear polynomial `z - a`, as an element of `I(F)`. -/
noncomputable def linearMonicIrreducible (a : F) : MonicIrreducible F :=
  ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩

/-- The map `a ↦ z - a` into `I(F)` is injective. -/
theorem linearMonicIrreducible_injective :
    Function.Injective (linearMonicIrreducible (F := F)) := fun _ _ h =>
  C_injective (sub_right_injective (congrArg Subtype.val h))

/-- The polynomial `z - a` has degree `1`. -/
theorem natDegree_linearMonicIrreducible (a : F) :
    ((linearMonicIrreducible a : MonicIrreducible F) : F[X]).natDegree = 1 :=
  natDegree_X_sub_C a

/-- A monic irreducible `f` of degree `1` equals `z - a` with `a = -f(0)`. -/
theorem eq_linearMonicIrreducible_of_natDegree_eq_one (f : MonicIrreducible F)
    (h : (f : F[X]).natDegree = 1) : f = linearMonicIrreducible (-(f : F[X]).coeff 0) := by
  apply Subtype.ext
  change (f : F[X]) = X - C (-(f : F[X]).coeff 0)
  rw [map_neg, sub_neg_eq_add]
  exact f.2.1.eq_X_add_C h

/-- A monic irreducible `f` with `f(a) = 0` equals `z - a`. -/
theorem eq_linearMonicIrreducible_of_eval_eq_zero (f : MonicIrreducible F) {a : F}
    (h : (f : F[X]).eval a = 0) : f = linearMonicIrreducible a := by
  obtain ⟨b, rfl⟩ : ∃ b, f = linearMonicIrreducible b :=
    ⟨_, eq_linearMonicIrreducible_of_natDegree_eq_one f
      (natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root f.2.2 h))⟩
  simp only [linearMonicIrreducible, eval_sub, eval_X, eval_C, sub_eq_zero] at h
  rw [h]

/-- In a diagonalizable matrix, every nonempty part `Φ_M(f)` has `deg f = 1` and all parts `1`. -/
theorem natDegree_eq_one_and_parts_of_isDiagonalizable {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hM : IsDiagonalizable M) (f : MonicIrreducible F) (hf : (orbitType M f).1 ≠ 0) :
    (f : F[X]).natDegree = 1 ∧
      (orbitType M f).2.parts = Multiset.replicate (orbitType M f).1 1 := by
  obtain ⟨d, hd⟩ := hM
  rw [(isConj_iff_orbitType_eq M _).1 hd] at hf ⊢
  have hp := orbitType_diagonal_parts d f
  have h1 : (orbitType (Matrix.diagonal d) f).1 =
      Nat.card {j // (f : F[X]).eval (d j) = 0} / (f : F[X]).natDegree := by
    rw [← (orbitType (Matrix.diagonal d) f).2.parts_sum, hp]
    simp
  refine ⟨?_, by rw [hp, h1]⟩
  rcases Nat.eq_zero_or_pos (Nat.card {j // (f : F[X]).eval (d j) = 0}) with h0 | h0
  · exact absurd (by rw [h1, h0, Nat.zero_div]) hf
  · obtain ⟨⟨⟨j, hj⟩⟩, -⟩ := Nat.card_pos_iff.1 h0
    rw [eq_linearMonicIrreducible_of_eval_eq_zero f hj]
    exact natDegree_linearMonicIrreducible _

/-- A matrix whose nonempty parts `Φ_M(f)` all have `deg f = 1` and all parts `1` is
diagonalizable. -/
theorem isDiagonalizable_of_orbitType [Finite F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (h : ∀ f : MonicIrreducible F, (orbitType M f).1 ≠ 0 →
      (f : F[X]).natDegree = 1 ∧
        (orbitType M f).2.parts = Multiset.replicate (orbitType M f).1 1) :
    IsDiagonalizable M := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨-, hsum⟩ := orbitType_fst_finite_and_finsum M
  let m : F → ℕ := fun a => (orbitType M (linearMonicIrreducible a)).1
  have hm : ∑ a, m a = n := by
    rw [← hsum, finsum_eq_sum_of_support_subset (s := univ.image linearMonicIrreducible) _ ?_,
      Finset.sum_image (fun a _ b _ h => linearMonicIrreducible_injective h)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [natDegree_linearMonicIrreducible, mul_one]
    · intro f hf
      have hf' : (orbitType M f).1 ≠ 0 := fun h0 => hf (show _ * _ = 0 by rw [h0, zero_mul])
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact ⟨_, (eq_linearMonicIrreducible_of_natDegree_eq_one f (h f hf').1).symm⟩
  have hcardσ : Fintype.card (Σ a : F, Fin (m a)) = n := by simp [hm]
  let e := Fintype.equivFinOfCardEq hcardσ
  let d : Fin n → F := fun j => (e.symm j).1
  refine ⟨d, (isConj_iff_orbitType_eq M _).2 (funext fun f => par_ext ?_)⟩
  rw [orbitType_diagonal_parts]
  have key : Nat.card {j // (f : F[X]).eval (d j) = 0} / (f : F[X]).natDegree =
      (orbitType M f).1 := by
    by_cases hlin : ∃ a, f = linearMonicIrreducible a
    · obtain ⟨a, rfl⟩ := hlin
      rw [natDegree_linearMonicIrreducible, Nat.div_one]
      calc Nat.card {j // ((linearMonicIrreducible a : MonicIrreducible F) : F[X]).eval (d j) = 0}
          = Nat.card {j // (e.symm j).1 = a} :=
            Nat.card_congr (Equiv.subtypeEquivRight fun j => by
              simp [linearMonicIrreducible, sub_eq_zero, d])
        _ = Nat.card {x : Σ a : F, Fin (m a) // x.1 = a} :=
            Nat.card_congr (e.symm.subtypeEquiv fun j => Iff.rfl)
        _ = m a := by
            rw [Nat.card_congr (Equiv.sigmaSubtype a), Nat.card_eq_fintype_card,
              Fintype.card_fin]
    · rw [Nat.card_eq_zero.2 (.inl ⟨fun ⟨j, hj⟩ =>
        hlin ⟨_, eq_linearMonicIrreducible_of_eval_eq_zero f hj⟩⟩), Nat.zero_div]
      by_contra hne
      exact hlin ⟨_, eq_linearMonicIrreducible_of_natDegree_eq_one f (h f (Ne.symm hne)).1⟩
  rw [key]
  by_cases h0 : (orbitType M f).1 = 0
  · rw [parts_eq_zero_of_fst_eq_zero h0, h0, Multiset.replicate_zero]
  · exact (h f h0).2

/-- `M` is diagonalizable iff every nonempty part `Φ_M(f)` has `deg f = 1` and all parts `1`. -/
theorem isDiagonalizable_iff_orbitType [Finite F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    IsDiagonalizable M ↔ ∀ f : MonicIrreducible F, (orbitType M f).1 ≠ 0 →
      (f : F[X]).natDegree = 1 ∧
        (orbitType M f).2.parts = Multiset.replicate (orbitType M f).1 1 :=
  ⟨natDegree_eq_one_and_parts_of_isDiagonalizable, isDiagonalizable_of_orbitType⟩

/-- The specialization `t_{f,λ} = 1` if `deg f = 1` and all parts of `λ` are `1`, else `0`. -/
noncomputable def diagSpecialization : MonicIrreducible F × Par → ℚ := fun p =>
  if (p.1 : F[X]).natDegree = 1 ∧ p.2.2.parts = Multiset.replicate p.2.1 1 then 1 else 0

/-- Evaluating the cycle variable of `(f, λ)` at `t` gives `1` if `λ` is a partition of `0`, and
`t (f, λ)` otherwise. -/
theorem aeval_cycleVar {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (f : MonicIrreducible F) (l : Par) :
    MvPolynomial.aeval t (cycleVar F f l) = if l.1 = 0 then 1 else t (f, l) := by
  unfold cycleVar
  split_ifs <;> simp

open Classical in
/-- Under `diagSpecialization`, the cycle monomial of `M` evaluates to `1` if `M` is
diagonalizable and to `0` otherwise. -/
theorem aeval_cycleMonomial_diagSpecialization [Finite F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    MvPolynomial.aeval (diagSpecialization (F := F)) (cycleMonomial F M) =
      if IsDiagonalizable M then 1 else 0 := by
  classical
  obtain ⟨hfin, -⟩ := orbitType_fst_finite_and_finsum M
  unfold cycleMonomial
  rw [map_finprod _ (hfin.subset fun f hf => fun h => hf (cycleVar_of_fst_eq_zero _ _ h))]
  simp only [aeval_cycleVar]
  split_ifs with hM
  · rw [isDiagonalizable_iff_orbitType] at hM
    rw [finprod_congr (g := fun _ => (1 : ℚ)) ?_, finprod_one]
    intro f
    split_ifs with h0
    · rfl
    · rw [diagSpecialization, if_pos (hM f h0)]
  · rw [isDiagonalizable_iff_orbitType] at hM
    by_contra hne
    apply hM
    intro f hf0
    by_contra hf
    refine hne (finprod_eq_zero _ f ?_ ?_)
    · rw [if_neg hf0, diagSpecialization, if_neg hf]
    · exact hfin.subset fun g hg h => hg (by simp [h])

/-- Under `diagSpecialization`, the factor of `z - a` in the cycle indicator product is
`∑_k x^k / γ(k)`, where `γ(k) = #GL(k, F)`. -/
theorem cycleFactor_diagSpecialization_linear [Finite F] (a : F) :
    cycleFactor (diagSpecialization (F := F)) (linearMonicIrreducible a) =
      PowerSeries.mk fun k => (1 : ℚ) / Nat.card (GL (Fin k) F) := by
  have hsum : ∀ j, ∑ l : j.Partition,
      cycleWeight diagSpecialization (linearMonicIrreducible a) ⟨j, l⟩ =
        (1 : ℚ) / Nat.card (GL (Fin j) F) := by
    intro j
    let l0 : j.Partition := Nat.Partition.ofSums j (Multiset.replicate j 1) (by simp)
    have hl0 : l0.parts = Multiset.replicate j 1 := by
      change Multiset.filter (fun x => x ≠ 0) (Multiset.replicate j 1) = _
      exact Multiset.filter_eq_self.2 fun x hx => by simp [Multiset.eq_of_mem_replicate hx]
    rw [Finset.sum_eq_single l0]
    · have hc : centralizerCount F (linearMonicIrreducible a) ⟨j, l0⟩ =
          Nat.card (GL (Fin j) F) := by
        rw [← centralizerCount_X_sub_C_replicate F a j]
        exact congrArg _ (par_ext rfl)
      simp only [cycleWeight, hc, aeval_cycleVar]
      split_ifs with hj
      · simp
      · simp [diagSpecialization, natDegree_linearMonicIrreducible, hl0]
    · intro l _ hl
      simp only [cycleWeight, aeval_cycleVar]
      split_ifs with hj
      · exact absurd (by subst hj; exact Subsingleton.elim _ _) hl
      · rw [diagSpecialization, if_neg, smul_zero]
        rintro ⟨-, h⟩
        exact hl (Nat.Partition.ext (h.trans hl0.symm))
    · exact fun h => absurd (Finset.mem_univ _) h
  ext m
  rw [cycleFactor, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    if_pos (by rw [natDegree_linearMonicIrreducible]; exact one_dvd m), hsum,
    natDegree_linearMonicIrreducible, Nat.div_one]

/-- Under `diagSpecialization`, the factor of a monic irreducible `f` with `deg f ≠ 1` in the
cycle indicator product is `1`. -/
theorem cycleFactor_diagSpecialization_of_natDegree_ne_one (f : MonicIrreducible F)
    (hf : (f : F[X]).natDegree ≠ 1) : cycleFactor (diagSpecialization (F := F)) f = 1 := by
  ext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [coeff_zero_cycleFactor, PowerSeries.coeff_one, if_pos rfl]
  · rw [PowerSeries.coeff_one, if_neg hm.ne', cycleFactor, PowerSeries.coeff_mk]
    split_ifs with hdm
    · refine Finset.sum_eq_zero fun l _ => ?_
      have hpos : m / (f : F[X]).natDegree ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hm hdm) f.2.2.natDegree_pos).ne'
      simp [cycleWeight, aeval_cycleVar, hpos, diagSpecialization, hf]
    · rfl

end DiagonalizableProof

/-- With `d_n` the number of diagonalizable `M ∈ Mat(n, q)`,
`∑_n d_n x^n / γ(n) = (∑_k x^k / γ(k))^q`. -/
@[enumerative_combinatorics "cor_1_10_6"]
theorem diagonalizable_genFun [Fintype F] :
    (PowerSeries.mk fun n => (Nat.card {M : Matrix (Fin n) (Fin n) F // IsDiagonalizable M} : ℚ) /
        Nat.card (GL (Fin n) F)) =
      (PowerSeries.mk fun k => (1 : ℚ) / Nat.card (GL (Fin k) F)) ^ Fintype.card F := by
  classical
  have hZ : ∀ n, MvPolynomial.aeval (diagSpecialization (F := F)) (matrixCycleIndicator F n) =
      (Nat.card {M : Matrix (Fin n) (Fin n) F // IsDiagonalizable M} : ℚ) /
        Nat.card (GL (Fin n) F) := by
    intro n
    rw [matrixCycleIndicator, map_smul, map_sum]
    simp only [aeval_cycleMonomial_diagSpecialization]
    have hc : Nat.card {M : Matrix (Fin n) (Fin n) F // IsDiagonalizable M} =
        (univ.filter fun M : Matrix (Fin n) (Fin n) F => IsDiagonalizable M).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.sum_boole, hc, smul_eq_mul]
    ring
  have key : (PowerSeries.mk fun n =>
      MvPolynomial.aeval (diagSpecialization (F := F)) (matrixCycleIndicator F n)) =
        ∏ f ∈ univ.image (linearMonicIrreducible (F := F)), cycleFactor diagSpecialization f := by
    open PowerSeries.WithPiTopology in
    exact (hasProd_matrixCycleIndicator F ℚ diagSpecialization).unique
      (hasProd_prod_of_ne_finset_one fun f hf =>
        cycleFactor_diagSpecialization_of_natDegree_ne_one f fun h =>
          hf (Finset.mem_image.2 ⟨_, Finset.mem_univ _,
            (eq_linearMonicIrreducible_of_natDegree_eq_one f h).symm⟩))
  rw [Finset.prod_image (fun a _ b _ h => linearMonicIrreducible_injective h)] at key
  simp only [cycleFactor_diagSpecialization_linear, Finset.prod_const, Finset.card_univ] at key
  rw [← key]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hZ]

end EnumerativeCombinatorics
