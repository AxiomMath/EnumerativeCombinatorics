/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Data.Multiset.Interval
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Definitions

/-!
# Multisets and multinomial coefficients (Section 1.2)

The number of submultisets of a multiset, the generating function `(1 - x) ^ (-n)` of the
multichoose numbers, and the reciprocity `((n k)) = (-1) ^ k (-n choose k)`; then the book's
multinomial coefficient, the number of ways of assigning the elements of a set to categories with
prescribed category sizes, its agreement with Mathlib's `Nat.multinomial`, the count (1.22) of the
permutations of a multiset, and the product formula (1.24), from Section 1.2 of Stanley,
*Enumerative Combinatorics* Vol. 1. Multisets are Mathlib's `Multiset`, the `k`-multisets on a
finite type `α` are `Sym α k`, and `((n k))` is `Nat.multichoose n k`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

universe u

section Multisets

open PowerSeries

/-- A multiset `M` has `∏ (ν x + 1)` submultisets, `ν x` the multiplicity of `x` in `M`. -/
@[enumerative_combinatorics "lem_1_2_p25_card_submultisets"]
theorem card_toFinset_powerset {α : Type*} [DecidableEq α] (M : Multiset α) :
    M.powerset.toFinset.card = ∏ x ∈ M.toFinset, (M.count x + 1) := by
  rw [← Multiset.card_Iic]
  congr 1
  ext s
  simp

/-- Equation (1.20): `∑ ((n k)) x ^ k` is the inverse of `(1 - x) ^ n`. -/
@[enumerative_combinatorics "lem_1_2_p26_multiset_gf"]
theorem mk_multichoose_mul_one_sub_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.mk (fun k => (n.multichoose k : R)) * (1 - X) ^ n = 1 := by
  cases n with
  | zero =>
    ext k
    cases k <;> simp [coeff_one]
  | succ d =>
    have h : (fun k => (((d + 1).multichoose k : ℕ) : R)) =
        fun k => (((d + k).choose d : ℕ) : R) := by
      funext k
      rw [Nat.multichoose_eq, Nat.add_right_comm, Nat.add_sub_cancel, Nat.choose_symm_add]
    rw [h]
    exact mk_add_choose_mul_one_sub_pow_eq_one R d

/-- Equation (1.21), reciprocity: `((n k)) = (-1) ^ k * (-n choose k)`. -/
@[enumerative_combinatorics "lem_1_2_p26_reciprocity"]
theorem multichoose_eq_neg_one_pow_mul_choose_neg (n k : ℕ) :
    (n.multichoose k : ℤ) = (-1) ^ k * Ring.choose (-(n : ℤ)) k := by
  rw [Ring.choose_neg, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  cases k with
  | zero => simp
  | succ j =>
    have h : (n : ℤ) + ((j + 1 : ℕ) : ℤ) - 1 = ((n + j : ℕ) : ℤ) := by push_cast; ring
    rw [h, Ring.choose_natCast, Nat.multichoose_eq, Nat.add_succ_sub_one]

end Multisets

/-! ### Multinomial coefficients -/

section Multinomial

open Finset

/-- Filtering a subtype `{s // s ∉ A}` by a predicate that already forces `s ∉ A` counts the
same elements as filtering the ambient type. -/
theorem card_filter_subtype_notMem {S : Type*} [Fintype S] [DecidableEq S] (A : Finset S)
    (q : S → Prop) [DecidablePred q] (hq : ∀ s, q s → s ∉ A) :
    #(univ.filter fun s : {s // s ∉ A} => q s.1) = #(univ.filter q) := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext s
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨x, hx, hxs⟩ => hxs ▸ hx, fun hs => ⟨⟨s, hq s hs⟩, hs, rfl⟩⟩

/-- The number of maps `f : S → β` with `f s ∈ t` for all `s`, whose fibres over `t` have
sizes `a`, is `Nat.multinomial t a`, provided `#S = ∑ b ∈ t, a b`. -/
theorem card_filter_mapsTo_fiber_eq_multinomial {β : Type*} [Fintype β] [DecidableEq β]
    (t : Finset β) :
    ∀ (S : Type u) [Fintype S] [DecidableEq S] (a : β → ℕ), Fintype.card S = ∑ b ∈ t, a b →
      #(univ.filter fun f : S → β =>
          (∀ s, f s ∈ t) ∧ ∀ b ∈ t, #(univ.filter fun s => f s = b) = a b) =
        Nat.multinomial t a := by
  induction t using Finset.induction_on with
  | empty =>
    intro S _ _ a hS
    have : IsEmpty S := Fintype.card_eq_zero_iff.mp (by simpa using hS)
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
      Nat.multinomial_empty]
    rw [filter_true_of_mem fun _ _ => trivial, card_univ, Fintype.card_unique]
  | insert b t hb ih =>
    intro S _ _ a hS
    rw [sum_insert hb] at hS
    rw [Nat.multinomial_insert hb, ← hS]
    set F := univ.filter fun f : S → β =>
      (∀ s, f s ∈ insert b t) ∧ ∀ c ∈ insert b t, #(univ.filter fun s => f s = c) = a c
    have hmaps : ∀ f ∈ F, (univ.filter fun s => f s = b) ∈ powersetCard (a b) (univ : Finset S) :=
      fun f hf => mem_powersetCard.mpr
        ⟨subset_univ _, (mem_filter.mp hf).2.2 b (mem_insert_self _ _)⟩
    rw [card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ A ∈ powersetCard (a b) (univ : Finset S),
        #(F.filter fun f => (univ.filter fun s => f s = b) = A) = Nat.multinomial t a := by
      intro A hA
      have hAcard : #A = a b := (mem_powersetCard.mp hA).2
      have hcard : Fintype.card {s // s ∉ A} = ∑ c ∈ t, a c := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hAcard]
        omega
      rw [← ih {s // s ∉ A} a hcard]
      have hA : ∀ f : S → β, (univ.filter fun s => f s = b) = A ↔ ∀ s, f s = b ↔ s ∈ A := by
        intro f
        simp [Finset.ext_iff]
      refine card_bij' (fun f _ s => f s.1) (fun g _ s => if h : s ∈ A then b else g ⟨s, h⟩)
        ?_ ?_ ?_ ?_
      · intro f hf
        simp only [F, mem_filter, mem_univ, true_and, hA] at hf ⊢
        obtain ⟨⟨hft, hfc⟩, hfA⟩ := hf
        have hne : ∀ s : {s // s ∉ A}, f s.1 ≠ b := fun s h => s.2 ((hfA s.1).mp h)
        refine ⟨fun s => ?_, fun c hc => ?_⟩
        · exact (mem_insert.mp (hft s.1)).resolve_left (hne s)
        · rw [card_filter_subtype_notMem A (fun s => f s = c)
            (fun s hs hsA => hb (((hfA s).mpr hsA) ▸ hs ▸ hc))]
          exact hfc c (mem_insert_of_mem hc)
      · intro g hg
        simp only [F, mem_filter, mem_univ, true_and, hA] at hg ⊢
        obtain ⟨hgt, hgc⟩ := hg
        have hgb : ∀ s, g s ≠ b := fun s h => hb (h ▸ hgt s)
        have hfb : ∀ s, (if h : s ∈ A then b else g ⟨s, h⟩) = b ↔ s ∈ A := by
          intro s
          by_cases hs : s ∈ A
          · simp [hs]
          · simp [hs, hgb]
        refine ⟨⟨fun s => ?_, fun c hc => ?_⟩, hfb⟩
        · by_cases hs : s ∈ A
          · simp [hs]
          · simp [hs, hgt]
        · rcases mem_insert.mp hc with rfl | hc
          · rw [filter_congr fun s _ => hfb s, filter_mem_eq_inter, univ_inter, hAcard]
          · have hcb : c ≠ b := fun h => hb (h ▸ hc)
            rw [← card_filter_subtype_notMem A _
              (fun s hs hsA => by simp [hsA] at hs; exact hcb hs.symm)]
            rw [← hgc c hc]
            congr 1
            ext s
            simp [s.2]
      · intro f hf
        simp only [F, mem_filter, hA] at hf
        funext s
        by_cases hs : s ∈ A
        · simp [hs, (hf.2 s).mpr hs]
        · simp [hs]
      · intro g _
        funext s
        simp [s.2]
    rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- The multinomial coefficient as the book defines it: the number of ways of assigning each
element of `S` to one of the categories `b : β` so that exactly `a b` elements go to category
`b`. -/
@[enumerative_combinatorics "def_1_2_p27_multinomial"]
def numCategoryAssignments (S : Type*) [Fintype S] [DecidableEq S] {β : Type*} [Fintype β]
    [DecidableEq β] (a : β → ℕ) : ℕ :=
  #(univ.filter fun f : S → β => ∀ b, #(univ.filter fun s => f s = b) = a b)

/-- Equation (1.23): when the category sizes sum to `n = #S`, the book's multinomial coefficient
is `n! / (a₁! ⋯ a_m!)`, which is Mathlib's `Nat.multinomial`. -/
@[enumerative_combinatorics "lem_1_2_p27_multinomial_factorial"]
theorem numCategoryAssignments_eq_multinomial (S : Type*) [Fintype S] [DecidableEq S]
    {β : Type*} [Fintype β] [DecidableEq β] (a : β → ℕ) (h : Fintype.card S = ∑ b, a b) :
    numCategoryAssignments S a = Nat.multinomial univ a := by
  rw [numCategoryAssignments, ← card_filter_mapsTo_fiber_eq_multinomial univ S a h]
  simp

/-- `Nat.multinomial` over `Fin (m + 1)` splits off the category `0`. -/
theorem multinomial_univ_fin_succ {m : ℕ} (a : Fin (m + 1) → ℕ) :
    Nat.multinomial univ a =
      (a 0 + ∑ i : Fin m, a i.succ).choose (a 0) * Nat.multinomial univ (a ∘ Fin.succ) := by
  rw [Fin.univ_succ, Nat.multinomial_cons, sum_map]
  congr 1
  simp only [Nat.multinomial, sum_map, prod_map]
  rfl

/-- Equation (1.24) for `Nat.multinomial`: if `n = a₀ + ⋯ + a_{m-1}`, then
`Nat.multinomial univ a = ∏ i, (n - ∑ j < i, a j).choose (a i)`. -/
theorem multinomial_univ_fin_eq_prod_choose :
    ∀ {m : ℕ} (a : Fin m → ℕ) (n : ℕ), n = ∑ i, a i →
      Nat.multinomial univ a = ∏ i : Fin m, (n - ∑ j ∈ univ.filter (· < i), a j).choose (a i)
  | 0, a, n, _ => by simp
  | m + 1, a, n, hn => by
    rw [Fin.sum_univ_succ] at hn
    rw [multinomial_univ_fin_succ, Fin.prod_univ_succ,
      multinomial_univ_fin_eq_prod_choose (a ∘ Fin.succ) (n - a 0) (by simp [hn])]
    have hsum : ∀ i : Fin m, ∑ j ∈ univ.filter (· < i.succ), a j =
        a 0 + ∑ j ∈ univ.filter (· < i), a j.succ := by
      intro i
      rw [sum_filter, sum_filter, Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff, Fin.succ_pos]
    have h0 : ∑ j ∈ univ.filter (· < (0 : Fin (m + 1))), a j = 0 := by
      rw [sum_eq_zero]
      intro j hj
      simp at hj
    simp only [hsum, h0, Nat.sub_zero, Nat.sub_add_eq, Function.comp_apply, hn]

/-- Equation (1.24): `(n; a₁, …, a_m) = (n choose a₁) (n - a₁ choose a₂) ⋯
(n - a₁ - ⋯ - a_{m-1} choose a_m)`, for the book's multinomial coefficient, `n = #S`. -/
@[enumerative_combinatorics "lem_1_2_p28_multinomial_choose_prod"]
theorem numCategoryAssignments_eq_prod_choose (S : Type*) [Fintype S] [DecidableEq S] {m : ℕ}
    (a : Fin m → ℕ) (h : Fintype.card S = ∑ i, a i) :
    numCategoryAssignments S a =
      ∏ i : Fin m, (Fintype.card S - ∑ j ∈ univ.filter (· < i), a j).choose (a i) := by
  rw [numCategoryAssignments_eq_multinomial S a h,
    multinomial_univ_fin_eq_prod_choose a _ h]

/-- Equation (1.22): the multiset with `m b` copies of each `b` has `Nat.multinomial univ m`
permutations. -/
@[enumerative_combinatorics "lem_1_2_p27_card_multiset_perms"]
theorem card_wordsOf {α : Type*} [DecidableEq α] [Fintype α] (m : α → ℕ) :
    #(wordsOf m) = Nat.multinomial univ m :=
  numCategoryAssignments_eq_multinomial (Fin (∑ a, m a)) m (Fintype.card_fin _)

end Multinomial

end EnumerativeCombinatorics
