/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Powerset
public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.InclusionExclusion.SubsetIntervalSum

/-!
# The Principle of Inclusion-Exclusion (Sections 2.1-2.2)

Inclusion-Exclusion from Sections 2.1-2.2 of Stanley, *Enumerative Combinatorics* Vol. 1:

* the dual transforms `φ̃`, `ψ̃` of Theorem 2.1.1 and the intersection sums `S_k` of (2.6);
* Theorem 2.1.1 (the inverse of `φ f (T) = ∑_{Y ⊇ T} f(Y)`), its dual, the relations (2.3)-(2.5)
  and (2.8) between the weighted counts `f_=`, `f_≥`, `f_≤`, and the standard form (2.7) of
  Inclusion-Exclusion;
* the case where `f_=(T)` depends only on `#T`, the binomial inversion (2.9) ⇔ (2.10), and
  Proposition 2.2.2 (`a(n) = Δ^n b(0)`).

The weighted counts `f_=`, `f_≥`, `f_≤`, the transforms `φ`, `ψ` and the index sequence of
Proposition 2.2.6 are in `EnumerativeCombinatorics.Definitions`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### The duals of the maps `φ`, `ψ` of Theorem 2.1.1 (p. 225) -/

section SubsetSums

variable {S K : Type*} [Fintype S] [DecidableEq S]

/-- `φ̃ f (T) = ∑_{Y ⊆ T} f(Y)` (the dual form, p. 225). -/
@[enumerative_combinatorics "def_2_1_p225_subset_sum"]
def subsetSum [AddCommMonoid K] (f : Finset S → K) (T : Finset S) : K :=
  ∑ Y with Y ⊆ T, f Y

/-- `ψ̃ f (T) = ∑_{Y ⊆ T} (-1)^{#(T - Y)} f(Y)`, the inverse of `φ̃` (p. 225). -/
@[enumerative_combinatorics "def_2_1_p225_subset_alt_sum"]
def subsetAltSum [AddCommGroup K] (f : Finset S → K) (T : Finset S) : K :=
  ∑ Y with Y ⊆ T, (-1 : ℤ) ^ #(T \ Y) • f Y

end SubsetSums

/-! ### The intersection sums `S_k` (p. 225) -/

section IntersectionSums

variable {ι α G : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [AddCommMonoid G]

/-- `S_k = ∑_{#T = k} w(A_T)` (equation (2.6)), where `A_T = ⋂_{i ∈ T} A_i` (with
`A_∅ = A`, the whole of the finite type `α`) and `w(A_T) = ∑_{x ∈ A_T} w(x)`. -/
@[enumerative_combinatorics "def_2_1_p225_intersection_sum"]
def intersectionSum (A : ι → Finset α) (w : α → G) (k : ℕ) : G :=
  ∑ T ∈ (univ : Finset ι).powersetCard k, ∑ x ∈ T.inf A, w x

end IntersectionSums

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

section Transforms

variable {S K : Type*} [Fintype S] [DecidableEq S] [AddCommGroup K]

/-- Exchange of the sums over `T ⊆ Y` and `Y ⊆ Z`. -/
private lemma sum_superset_sum_superset {M : Type*} [AddCommMonoid M] (T : Finset S)
    (g : Finset S → Finset S → M) :
    ∑ Y with T ⊆ Y, ∑ Z with Y ⊆ Z, g Y Z =
      ∑ Z with T ⊆ Z, ∑ Y with T ⊆ Y ∧ Y ⊆ Z, g Y Z := by
  refine Finset.sum_comm' fun Y Z => ?_
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h, h.1.trans h.2⟩, fun h => h.1⟩

/-- Exchange of the sums over `Y ⊆ T` and `Z ⊆ Y`. -/
private lemma sum_subset_sum_subset {M : Type*} [AddCommMonoid M] (T : Finset S)
    (g : Finset S → Finset S → M) :
    ∑ Y with Y ⊆ T, ∑ Z with Z ⊆ Y, g Y Z =
      ∑ Z with Z ⊆ T, ∑ Y with Z ⊆ Y ∧ Y ⊆ T, g Y Z := by
  refine Finset.sum_comm' fun Y Z => ?_
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h => ⟨h.1.2, h.1.1⟩⟩

/-- **Theorem 2.1.1.** The map `φ f (T) = ∑_{Y ⊇ T} f(Y)` on functions `2^S → K` is invertible,
with inverse `ψ f (T) = ∑_{Y ⊇ T} (-1)^{#(Y - T)} f(Y)`: `ψ` is a two-sided inverse of `φ`. -/
@[enumerative_combinatorics "thm_2_1_1"]
theorem supersetAltSum_leftInverse_and_rightInverse :
    Function.LeftInverse (supersetAltSum (S := S) (K := K)) supersetSum ∧
      Function.RightInverse (supersetAltSum (S := S) (K := K)) supersetSum := by
  refine ⟨fun f => funext fun T => ?_, fun f => funext fun T => ?_⟩
  · simp only [supersetAltSum, supersetSum, smul_sum]
    rw [sum_superset_sum_superset T (fun Y Z => (-1 : ℤ) ^ #(Y \ T) • f Z)]
    simp_rw [← sum_smul]
    rw [sum_eq_single_of_mem T (by simp)]
    · rw [sum_Icc_neg_one_pow_card_sdiff_left subset_rfl _ (by simp), if_pos rfl, one_smul]
    · intro Z hZ hZT
      rw [sum_Icc_neg_one_pow_card_sdiff_left (mem_filter.1 hZ).2 _ (by simp),
        if_neg (Ne.symm hZT), zero_smul]
  · simp only [supersetAltSum, supersetSum]
    rw [sum_superset_sum_superset T (fun Y Z => (-1 : ℤ) ^ #(Z \ Y) • f Z)]
    simp_rw [← sum_smul]
    rw [sum_eq_single_of_mem T (by simp)]
    · rw [sum_Icc_neg_one_pow_card_sdiff_right subset_rfl _ (by simp), if_pos rfl, one_smul]
    · intro Z hZ hZT
      rw [sum_Icc_neg_one_pow_card_sdiff_right (mem_filter.1 hZ).2 _ (by simp),
        if_neg (Ne.symm hZT), zero_smul]

/-- **The dual form of Theorem 2.1.1** (p. 225). The map `φ̃ f (T) = ∑_{Y ⊆ T} f(Y)` is
invertible, with inverse `ψ̃ f (T) = ∑_{Y ⊆ T} (-1)^{#(T - Y)} f(Y)`. -/
@[enumerative_combinatorics "lem_2_1_p225_dual"]
theorem subsetAltSum_leftInverse_and_rightInverse :
    Function.LeftInverse (subsetAltSum (S := S) (K := K)) subsetSum ∧
      Function.RightInverse (subsetAltSum (S := S) (K := K)) subsetSum := by
  refine ⟨fun f => funext fun T => ?_, fun f => funext fun T => ?_⟩
  · simp only [subsetAltSum, subsetSum, smul_sum]
    rw [sum_subset_sum_subset T (fun Y Z => (-1 : ℤ) ^ #(T \ Y) • f Z)]
    simp_rw [← sum_smul]
    rw [sum_eq_single_of_mem T (by simp)]
    · rw [sum_Icc_neg_one_pow_card_sdiff_right subset_rfl _ (by simp), if_pos rfl, one_smul]
    · intro Z hZ hZT
      rw [sum_Icc_neg_one_pow_card_sdiff_right (mem_filter.1 hZ).2 _ (by simp),
        if_neg hZT, zero_smul]
  · simp only [subsetAltSum, subsetSum]
    rw [sum_subset_sum_subset T (fun Y Z => (-1 : ℤ) ^ #(Y \ Z) • f Z)]
    simp_rw [← sum_smul]
    rw [sum_eq_single_of_mem T (by simp)]
    · rw [sum_Icc_neg_one_pow_card_sdiff_left subset_rfl _ (by simp), if_pos rfl, one_smul]
    · intro Z hZ hZT
      rw [sum_Icc_neg_one_pow_card_sdiff_left (mem_filter.1 hZ).2 _ (by simp),
        if_neg hZT, zero_smul]

end Transforms

section Sieve

variable {A S G : Type*} [Fintype A] [Fintype S] [DecidableEq S]

/-- **Equation (2.3).** `f_≥(T) = ∑_{Y ⊇ T} f_=(Y)`. -/
@[enumerative_combinatorics "lem_2_1_p224_f_ge_eq_sum"]
theorem weightAtLeast_eq_sum_weightExact [AddCommMonoid G] (P : A → Finset S) (w : A → G)
    (T : Finset S) :
    weightAtLeast P w T = ∑ Y with T ⊆ Y, weightExact P w Y := by
  simp only [weightAtLeast, weightExact]
  rw [← sum_fiberwise_of_maps_to (g := P) (t := {Y | T ⊆ Y}) (fun x hx => by simpa using hx)]
  refine sum_congr rfl fun Y hY => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and] at hY ⊢
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩

/-- **Equation (2.4).** `f_=(T) = ∑_{Y ⊇ T} (-1)^{#(Y - T)} f_≥(Y)`. -/
@[enumerative_combinatorics "lem_2_1_p224_f_eq_alt_sum"]
theorem weightExact_eq_sum_weightAtLeast [AddCommGroup G] (P : A → Finset S) (w : A → G)
    (T : Finset S) :
    weightExact P w T = ∑ Y with T ⊆ Y, (-1 : ℤ) ^ #(Y \ T) • weightAtLeast P w Y := by
  rw [show weightAtLeast P w = supersetSum (weightExact P w) from
    funext (weightAtLeast_eq_sum_weightExact P w)]
  exact (congrFun (supersetAltSum_leftInverse_and_rightInverse.1 (weightExact P w)) T).symm

/-- **Equation (2.5).** The weighted number of objects having none of the properties is
`f_=(∅) = ∑_{Y ⊆ S} (-1)^{#Y} f_≥(Y)`. -/
@[enumerative_combinatorics "lem_2_1_p224_none"]
theorem weightExact_empty_eq_sum [AddCommGroup G] (P : A → Finset S) (w : A → G) :
    weightExact P w ∅ = ∑ Y : Finset S, (-1 : ℤ) ^ #Y • weightAtLeast P w Y := by
  simpa using weightExact_eq_sum_weightAtLeast P w ∅

/-- **Equation (2.8), first half.** `f_≤(T) = ∑_{Y ⊆ T} f_=(Y)`. -/
@[enumerative_combinatorics "lem_2_1_p225_f_le_eq_sum"]
theorem weightAtMost_eq_sum_weightExact [AddCommMonoid G] (P : A → Finset S) (w : A → G)
    (T : Finset S) :
    weightAtMost P w T = ∑ Y with Y ⊆ T, weightExact P w Y := by
  simp only [weightAtMost, weightExact]
  rw [← sum_fiberwise_of_maps_to (g := P) (t := {Y | Y ⊆ T}) (fun x hx => by simpa using hx)]
  refine sum_congr rfl fun Y hY => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and] at hY ⊢
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩

/-- **Equation (2.8), second half.** `f_=(T) = ∑_{Y ⊆ T} (-1)^{#(T - Y)} f_≤(Y)`. -/
@[enumerative_combinatorics "lem_2_1_p225_f_eq_alt_sum_le"]
theorem weightExact_eq_sum_weightAtMost [AddCommGroup G] (P : A → Finset S) (w : A → G)
    (T : Finset S) :
    weightExact P w T = ∑ Y with Y ⊆ T, (-1 : ℤ) ^ #(T \ Y) • weightAtMost P w Y := by
  rw [show weightAtMost P w = subsetSum (weightExact P w) from
    funext (weightAtMost_eq_sum_weightExact P w)]
  exact (congrFun (subsetAltSum_leftInverse_and_rightInverse.1 (weightExact P w)) T).symm

end Sieve

section Standard

variable {ι α G : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [AddCommGroup G]

/-- **Equation (2.7).** For subsets `A_i` (`i ∈ ι`, `#ι = n`) of a finite set `α`, the weighted
number of elements lying in none of the `A_i` is `S_0 - S_1 + S_2 - ⋯ + (-1)^n S_n`. -/
@[enumerative_combinatorics "lem_2_1_p225_sieve"]
theorem sum_notMem_eq_sum_intersectionSum (A : ι → Finset α) (w : α → G) :
    ∑ x with ∀ i, x ∉ A i, w x =
      ∑ k ∈ range (Fintype.card ι + 1), (-1 : ℤ) ^ k • intersectionSum A w k := by
  classical
  have hL : weightExact (fun x => ({i | x ∈ A i} : Finset ι)) w ∅ =
      ∑ x with ∀ i, x ∉ A i, w x := by
    simp only [weightExact]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp [filter_eq_empty_iff]
  have hR : ∀ Y : Finset ι, weightAtLeast (fun x => ({i | x ∈ A i} : Finset ι)) w Y =
      ∑ x ∈ Y.inf A, w x := by
    intro Y
    simp only [weightAtLeast]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp [mem_inf, subset_iff]
  rw [← hL, weightExact_empty_eq_sum]
  simp_rw [hR]
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (Fintype.card ι + 1))
    (fun Y _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ Y)))]
  refine sum_congr rfl fun k _ => ?_
  rw [intersectionSum, smul_sum]
  refine sum_congr (Finset.ext fun Y => by simp [mem_powersetCard]) fun Y hY => ?_
  rw [(mem_powersetCard.1 hY).2]

end Standard

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- **The symmetric case** (p. 226). If `f_=(T) = a(n - #T)` for every `T ⊆ S`, where `n = #S`,
then `f_≥(T) = b(n - #T)` with `b(m) = ∑_{i=0}^{m} C(m, i) a(i)`. -/
@[enumerative_combinatorics "lem_2_1_p226_symmetric"]
theorem weightAtLeast_eq_sum_choose_of_weightExact_eq {A S G : Type*} [Fintype A] [Fintype S]
    [DecidableEq S] [AddCommMonoid G] (P : A → Finset S) (w : A → G) (a : ℕ → G)
    (ha : ∀ T, weightExact P w T = a (Fintype.card S - #T)) (T : Finset S) :
    weightAtLeast P w T =
      ∑ i ∈ range (Fintype.card S - #T + 1), (Fintype.card S - #T).choose i • a i := by
  classical
  have key : weightAtLeast P w T = ∑ Y with T ⊆ Y, weightExact P w Y := by
    unfold weightAtLeast weightExact
    rw [← Finset.sum_fiberwise_of_maps_to (s := {x | T ⊆ P x}) (t := {Y | T ⊆ Y}) (g := P)
      (fun x hx => by simpa using hx)]
    refine Finset.sum_congr rfl fun Y hY => ?_
    rw [Finset.mem_filter] at hY
    rw [Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hY.2, h⟩⟩
  rw [key, ← Finset.card_compl, ← Finset.sum_powerset_apply_card]
  refine Finset.sum_nbij' (fun Y => Yᶜ) (fun Z => Zᶜ) ?_ ?_ (fun Y _ => by simp)
    (fun Z _ => by simp) (fun Y _ => by rw [ha, Finset.card_compl])
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
    simpa [Finset.mem_powerset] using hY
  · intro Z hZ
    simp only [Finset.mem_powerset] at hZ
    simpa [Finset.subset_compl_comm] using hZ

/-- A lower-triangular system with unit diagonal: if `∑_{i ≤ m} C(m, i) a(i)` and
`∑_{i ≤ m} C(m, i) c(i)` agree for all `m ≤ n`, then `a(m) = c(m)` for all `m ≤ n`. -/
theorem eq_of_forall_sum_choose_smul_eq {G : Type*} [AddCancelCommMonoid G] (a c : ℕ → G) (n : ℕ)
    (h : ∀ m ≤ n, ∑ i ∈ range (m + 1), m.choose i • a i = ∑ i ∈ range (m + 1), m.choose i • c i) :
    ∀ m ≤ n, a m = c m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hm' := h m hm
    rw [sum_range_succ, sum_range_succ, Nat.choose_self, one_smul, one_smul,
      sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi) (by grind)]] at hm'
    exact add_left_cancel hm'

/-- **Binomial inversion, (2.9) ⇔ (2.10)** (p. 226). For `a, b : ℕ → G` and `n ∈ ℕ`,
`b(m) = ∑_{i=0}^{m} C(m, i) a(i)` for all `m ≤ n` if and only if
`a(m) = ∑_{i=0}^{m} C(m, i) (-1)^{m-i} b(i)` for all `m ≤ n`. -/
@[enumerative_combinatorics "lem_2_1_p226_binomial_inversion"]
theorem forall_eq_sum_choose_iff {G : Type*} [AddCommGroup G] (a b : ℕ → G) (n : ℕ) :
    (∀ m ≤ n, b m = ∑ i ∈ range (m + 1), m.choose i • a i) ↔
      ∀ m ≤ n, a m = ∑ i ∈ range (m + 1), ((-1 : ℤ) ^ (m - i) * m.choose i) • b i := by
  have hd : ∀ m, (fwdDiff 1)^[m] b 0 =
      ∑ i ∈ range (m + 1), ((-1 : ℤ) ^ (m - i) * m.choose i) • b i := fun m => by
    rw [fwdDiff_iter_eq_sum_shift]
    simp
  have hs : ∀ m, b m = ∑ i ∈ range (m + 1), m.choose i • (fwdDiff 1)^[i] b 0 := fun m => by
    simpa using shift_eq_sum_fwdDiff_iter (1 : ℕ) b m 0
  refine ⟨fun h m hm => ?_, fun h m hm => ?_⟩
  · rw [← hd]
    exact eq_of_forall_sum_choose_smul_eq a (fun i => (fwdDiff 1)^[i] b 0) n
      (fun m hm => by rw [← h m hm, ← hs]) m hm
  · rw [hs m]
    exact sum_congr rfl fun i hi => by rw [h i (by grind), hd]

/-- **Proposition 2.2.2.** For each `n`, let `B n` be a finite set whose elements may have any of
`n` properties (indexed by `Fin n`; `P n x` is the set of properties of `x`). Suppose that the
number of `x ∈ B n` lacking at most the properties in `T` (that is, having at least the
properties outside `T`) is `g(#T)` for one function `g`, for every `n` and every `T`. Then the
number `a(n)` of `x ∈ B n` having none of the properties is `Δ^n b(0)`, where `b(n) = #B n`. -/
@[enumerative_combinatorics "prop_2_2_2"]
theorem card_filter_eq_empty_eq_fwdDiff_iter {B : ℕ → Type*} [∀ n, Fintype (B n)]
    (P : (n : ℕ) → B n → Finset (Fin n)) (g : ℕ → ℕ)
    (hg : ∀ n (T : Finset (Fin n)), #{x | univ \ T ⊆ P n x} = g #T) (n : ℕ) :
    (#{x | P n x = ∅} : ℤ) = (fwdDiff 1)^[n] (fun m => (Fintype.card (B m) : ℤ)) 0 := by
  classical
  have hb : ∀ m, (Fintype.card (B m) : ℤ) = g m := fun m => by
    simpa using congrArg (Nat.cast (R := ℤ)) (hg m univ)
  have hY : ∀ Y : Finset (Fin n), #{x | Y ⊆ P n x} = g (n - #Y) := fun Y => by
    simpa [Finset.sdiff_sdiff_eq_self (subset_univ Y), ← compl_eq_univ_sdiff, card_compl]
      using hg n (univ \ Y)
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [smul_eq_mul, mul_one, zero_add, hb]
  calc (#{x | P n x = ∅} : ℤ)
      = ∑ x, ∑ Y ∈ (P n x).powerset, (-1 : ℤ) ^ #Y := by
        simp [sum_powerset_neg_one_pow_card, sum_boole]
    _ = ∑ x, ∑ Y : Finset (Fin n), if Y ⊆ P n x then (-1 : ℤ) ^ #Y else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter]
        congr 1
        ext Y
        simp
    _ = ∑ Y : Finset (Fin n), ∑ x, if Y ⊆ P n x then (-1 : ℤ) ^ #Y else 0 := sum_comm
    _ = ∑ Y : Finset (Fin n), (-1 : ℤ) ^ #Y * g (n - #Y) := by
        refine sum_congr rfl fun Y _ => ?_
        rw [← sum_filter, sum_const, hY, nsmul_eq_mul, mul_comm]
    _ = ∑ T : Finset (Fin n), (-1 : ℤ) ^ (n - #T) * g #T := by
        refine Fintype.sum_bijective compl compl_bijective _ _ fun T => ?_
        have hT : #T ≤ n := by simpa using card_le_univ T
        rw [card_compl, Fintype.card_fin, Nat.sub_sub_self hT]
    _ = _ := by
        have h := sum_powerset_apply_card (fun k => (-1 : ℤ) ^ (n - k) * (g k : ℤ))
          (x := (univ : Finset (Fin n)))
        rw [powerset_univ, card_univ, Fintype.card_fin] at h
        rw [h]
        refine sum_congr rfl fun k _ => ?_
        rw [nsmul_eq_mul]
        ring

end EnumerativeCombinatorics
