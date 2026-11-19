/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.DescentSet
public import EnumerativeCombinatorics.PowerSeries.CoeffEGF
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Data.Int.Star
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Rat.Star
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The exponential generating function of the Euler numbers

Section 1.6.1 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 54-56): the recurrence (1.55)
`2 E_{n+1} = ∑ (n choose k) E_k E_{n-k}`, Proposition 1.6.1 `∑ E_n xⁿ / n! = sec x + tan x`, its
even and odd parts (1.53)-(1.54), and the generalization (1.59) to permutations with descent set
`{k, 2k, 3k, …} ∩ [n - 1]`.

`sec x` and `tan x` are the formal power series `1 / cos x` and `sin x / cos x` over `ℚ`.

## Main definitions

* `secSeries`, `tanSeries`: the formal power series `sec x` and `tan x`.
* `AltList b l`: the list `l` alternates, starting with a descent if `b` and an ascent otherwise.
* `wordsOn X`: the words on a finite set `X ⊆ ℕ` (lists using each element of `X` once).

## Main results

* `two_mul_eulerNumber_succ`: the recurrence (1.55).
* `egf_eulerNumber`: Proposition 1.6.1.
* `egf_eulerNumber_even`, `egf_eulerNumber_odd`: equations (1.53) and (1.54).
* `egf_betaDes_multiples`: equation (1.59).

## Implementation notes

For (1.55), words on subsets of `ℕ` are lists; `card_filter_altList_wordsOn` shows that a set of
size `k` carries `E_k` alternating and `E_k` reverse alternating words, and
`card_filter_altList_or_eq_sum` splits a word on `{0, …, n}` at its largest letter `n`. The left
part is taken as it stands rather than reversed: it is alternating or reverse alternating
according to the parity of its length, which leaves the count `E_k` unchanged.

Proposition 1.6.1 follows by uniqueness of the solution of `2 F' = F ^ 2 + 1` with `F(0) = 1`
(`eq_of_isTanODE`). The even and odd parts use the substitution `x ↦ -x`
(`PowerSeries.rescale (-1)`).

For (1.59), instead of expanding the inverse as a geometric series over compositions, the identity
`F · ∑ (-1)ⁿ x^{kn} / (kn)! = 1` is checked coefficientwise: splitting off the largest element of
`T` in the multinomial formula (1.35) gives `α_n(T) = (n choose t) α_t(T - {t})`, and
inclusion-exclusion (1.34) then yields
`∑_{j=0}^{N} (-1)^{N-j} (kN choose kj) f_k(kj) = 0` for `N ≥ 1`
(`sum_neg_one_pow_mul_choose_mul_betaDes`).

## References

* R. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Section 1.6.1.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

/-- One step of an alternating word: a descent `x > y` if `b`, an ascent `x < y` otherwise. -/
def altStep (b : Bool) (x y : ℕ) : Prop := if b then y < x else x < y

/-- `AltList b l`: the steps of `l` alternate, the first being a descent if `b` and an ascent
otherwise. -/
def AltList : Bool → List ℕ → Prop
  | _, [] => True
  | _, [_] => True
  | b, x :: y :: t => altStep b x y ∧ AltList (!b) (y :: t)

/-- `altStep b x y` is decidable. -/
instance (b : Bool) (x y : ℕ) : Decidable (altStep b x y) := by
  unfold altStep
  infer_instance

/-- `AltList b l` is decidable. -/
instance instDecidableAltList : ∀ (b : Bool) (l : List ℕ), Decidable (AltList b l)
  | _, [] => isTrue trivial
  | _, [_] => isTrue trivial
  | b, x :: y :: t =>
    haveI := instDecidableAltList (!b) (y :: t)
    inferInstanceAs (Decidable (altStep b x y ∧ AltList (!b) (y :: t)))

/-- The type of the step at position `i` of an `AltList b` word. -/
def flagAt (b : Bool) (i : ℕ) : Bool := if Even i then b else !b

/-- The step at position `0` has type `b`. -/
@[simp]
theorem flagAt_zero (b : Bool) : flagAt b 0 = b := by simp [flagAt]

/-- `flagAt b (i + 1) = flagAt (!b) i`. -/
@[simp]
theorem flagAt_succ (b : Bool) (i : ℕ) : flagAt b (i + 1) = flagAt (!b) i := by
  by_cases h : Even i <;> simp [flagAt, h, Nat.even_add_one]

/-- `a :: l` satisfies `AltList b` iff its first step `a, y` is an `altStep b` and `l` satisfies
`AltList (!b)`. -/
theorem altList_cons (b : Bool) (a : ℕ) (l : List ℕ) :
    AltList b (a :: l) ↔ (∀ y ∈ l.head?, altStep b a y) ∧ AltList (!b) l := by
  cases l with
  | nil => simp [AltList]
  | cons y t => simp [AltList]

/-- `AltList b l` holds iff the step at each position `i` of `l` is an `altStep (flagAt b i)`. -/
theorem altList_iff_getElem (b : Bool) (l : List ℕ) :
    AltList b l ↔ ∀ i (h : i + 1 < l.length), altStep (flagAt b i) l[i] l[i + 1] := by
  induction l generalizing b with
  | nil => simp [AltList]
  | cons a l ih =>
    rw [altList_cons, ih]
    constructor
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero =>
        cases l with
        | nil => simp at hi
        | cons y t => simpa [flagAt_zero] using h0
      | succ j =>
        simp only [List.getElem_cons_succ, flagAt_succ]
        exact h1 j (by simpa using hi)
    · intro h
      refine ⟨?_, fun j hj => ?_⟩
      · cases l with
        | nil => simp
        | cons y t => simpa [flagAt_zero] using h 0 (by simp)
      · have := h (j + 1) (by simpa using hj)
        simpa [flagAt_succ] using this

/-- If every letter of `s` and `t` is less than `x`, then `s ++ x :: t` satisfies `AltList b` iff
`s` satisfies `AltList b`, `t` satisfies `AltList false`, and, unless both are empty, the step at
position `#s` is a descent. -/
theorem altList_append_cons_of_lt {s t : List ℕ} {x : ℕ} (hs : ∀ y ∈ s, y < x)
    (ht : ∀ y ∈ t, y < x) (b : Bool) :
    AltList b (s ++ x :: t) ↔
      AltList b s ∧ AltList false t ∧ (s ≠ [] ∨ t ≠ [] → flagAt b s.length = true) := by
  induction s generalizing b with
  | nil =>
    rw [List.nil_append, altList_cons]
    cases t with
    | nil => simp [AltList]
    | cons y t' =>
      have hy : y < x := ht y (by simp)
      cases b <;> simp [altStep, hy, flagAt_zero, AltList, not_lt_of_gt hy]
  | cons a s ih =>
    have hs' : ∀ y ∈ s, y < x := fun y hy => hs y (by simp [hy])
    have ha : a < x := hs a (by simp)
    rw [List.cons_append, altList_cons, ih hs', altList_cons, List.length_cons, flagAt_succ]
    cases s with
    | nil =>
      cases b <;> simp [altStep, ha, not_lt_of_gt ha, AltList, flagAt_zero]
    | cons c s' =>
      simp only [List.cons_append, List.head?_cons, ne_eq, reduceCtorEq, not_false_eq_true,
        true_or, forall_const]
      tauto

/-- The words on a finite set `X ⊆ ℕ`: the lists containing each element of `X` exactly once and
nothing else. -/
def wordsOn (X : Finset ℕ) : Finset (List ℕ) := X.val.lists.toFinset

/-- A list is a word on `X` iff it has no duplicates and its set of letters is `X`. -/
@[simp]
theorem mem_wordsOn {X : Finset ℕ} {l : List ℕ} :
    l ∈ wordsOn X ↔ l.Nodup ∧ l.toFinset = X := by
  rw [wordsOn, Multiset.mem_toFinset, Multiset.mem_lists_iff]
  constructor
  · intro h
    have hn : l.Nodup := by
      have := X.nodup
      rw [h] at this
      exact Multiset.coe_nodup.mp this
    refine ⟨hn, ?_⟩
    ext a
    rw [List.mem_toFinset, ← Finset.mem_val, h]
    simp
  · rintro ⟨hn, rfl⟩
    rw [List.toFinset_val, hn.dedup]
    rfl

/-- `List.ofFn g` satisfies `AltList b` iff `g i, g (i + 1)` is an `altStep (flagAt b i)` for
every `i`. -/
theorem altList_ofFn_iff (b : Bool) {k : ℕ} (g : Fin k → ℕ) :
    AltList b (List.ofFn g) ↔
      ∀ i j : Fin k, j.val = i.val + 1 → altStep (flagAt b i) (g i) (g j) := by
  rw [altList_iff_getElem]
  constructor
  · intro h i j hij
    have := h i (by simp; omega)
    simp only [List.getElem_ofFn] at this
    convert this using 3
  · intro h i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl

/-- An order embedding `Fin k ↪o ℕ` preserves `altStep`. -/
theorem altStep_orderEmbedding_iff {k : ℕ} (μ : Fin k ↪o ℕ) (c : Bool) (x y : Fin k) :
    altStep c (μ x) (μ y) ↔ altStep c x y := by
  cases c <;> simp only [altStep, μ.lt_iff_lt, Fin.lt_def]

/-- The number of permutations `σ` of `Fin k` such that `σ i, σ (i + 1)` is an
`altStep (flagAt b i)` for every `i` is `E_k`. -/
theorem card_filter_altStep (b : Bool) (k : ℕ) :
    #(univ.filter fun σ : Equiv.Perm (Fin k) =>
      ∀ i j : Fin k, j.val = i.val + 1 → altStep (flagAt b i) (σ i) (σ j)) = eulerNumber k := by
  have hne : ∀ (σ : Equiv.Perm (Fin k)) (i j : Fin k), j.val = i.val + 1 →
      (σ i < σ j ↔ ¬ σ j < σ i) := by
    intro σ i j hij
    have : σ i ≠ σ j := σ.injective.ne (by rintro rfl; omega)
    exact ⟨not_lt_of_gt, fun h => lt_of_le_of_ne (not_lt.mp h) this⟩
  cases b
  · unfold eulerNumber
    refine (Finset.card_equiv (Equiv.mulLeft (Fin.revPerm (n := k))) ?_).symm
    intro σ
    simp only [mem_filter, mem_univ, true_and]
    unfold IsAlternating
    simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply]
    refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun hij => ?_
    have hi := (σ i).isLt
    have hj := (σ j).isLt
    have k1 : σ j < σ i ↔ k - ((σ i : ℕ) + 1) < k - ((σ j : ℕ) + 1) := by
      rw [Fin.lt_def]
      omega
    have hneq : (σ i : ℕ) ≠ σ j := Fin.val_injective.ne (σ.injective.ne (by rintro rfl; omega))
    have k2 : σ i ≤ σ j ↔ k - ((σ j : ℕ) + 1) < k - ((σ i : ℕ) + 1) := by
      rw [Fin.le_iff_val_le_val]
      omega
    by_cases he : Even i.val <;>
      simp only [he, true_iff, false_iff, not_lt, altStep, flagAt, ↓reduceIte,
        Bool.false_eq_true, Bool.not_false, Fin.val_rev] <;>
      first | exact k1 | exact k2
  · unfold eulerNumber
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    unfold IsAlternating
    refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun hij => ?_
    by_cases he : Even i.val
    · simp [flagAt, altStep, he]
    · simp [flagAt, altStep, he, hne σ i j hij]

/-- The number of words on a finite set `X ⊆ ℕ` satisfying `AltList b` is `E_{#X}`. -/
theorem card_filter_altList_wordsOn (X : Finset ℕ) (b : Bool) :
    #((wordsOn X).filter (AltList b)) = eulerNumber #X := by
  classical
  set k := #X
  have h : #X = k := rfl
  let μ := X.orderEmbOfFin h
  rw [← card_filter_altStep b k]
  symm
  refine Finset.card_bij (fun σ _ => List.ofFn fun i => μ (σ i)) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    have hnd : (List.ofFn fun i => μ (σ i)).Nodup :=
      List.nodup_ofFn.mpr fun i j hij => σ.injective (μ.injective hij)
    rw [mem_filter, mem_wordsOn, altList_ofFn_iff]
    refine ⟨⟨hnd, ?_⟩, ?_⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro a ha
        simp only [List.mem_toFinset, List.mem_ofFn] at ha
        obtain ⟨i, rfl⟩ := ha
        exact X.orderEmbOfFin_mem h _
      · rw [List.toFinset_card_of_nodup hnd]
        simp [h]
    · intro i j hij
      exact (altStep_orderEmbedding_iff μ _ _ _).mpr (hσ i j hij)
  · intro σ₁ _ σ₂ _ hσ
    exact Equiv.ext fun i => μ.injective (congrFun (List.ofFn_injective hσ) i)
  · intro l hl
    rw [mem_filter, mem_wordsOn] at hl
    obtain ⟨⟨hn, hX⟩, ha⟩ := hl
    have hlen : l.length = k := by rw [← List.toFinset_card_of_nodup hn, hX]
    have hmem : ∀ i : Fin k, l[i.val]'(by omega) ∈ X := fun i => by
      have : l[i.val]'(by omega) ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      rwa [hX] at this
    let f : Fin k → Fin k := fun i => (X.orderIsoOfFin h).symm ⟨l[i.val]'(by omega), hmem i⟩
    have hf : ∀ i, μ (f i) = l[i.val]'(by omega) := fun i => by
      simp only [f, μ]
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    have finj : Function.Injective f := fun i j hij => by
      have := congrArg μ hij
      rw [hf, hf] at this
      exact Fin.ext ((hn.getElem_inj_iff).mp this)
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj)
    have hl' : List.ofFn (fun i => μ (σ i)) = l :=
      List.ext_getElem (by simp [hlen]) (fun i h1 h2 => by simp [σ, hf])
    refine ⟨σ, ?_, hl'⟩
    rw [mem_filter]
    refine ⟨mem_univ _, fun i j hij => ?_⟩
    rw [← hl', altList_ofFn_iff] at ha
    exact (altStep_orderEmbedding_iff μ _ _ _).mp (ha i j hij)

/-- `flagAt (flagAt true m) m = true`. -/
theorem flagAt_flagAt_true_self (m : ℕ) : flagAt (flagAt true m) m = true := by
  by_cases h : Even m <;> simp [flagAt, h]

/-- If `flagAt b m = true`, then `b = flagAt true m`. -/
theorem eq_flagAt_true_of_flagAt_eq_true {b : Bool} {m : ℕ} (h : flagAt b m = true) :
    b = flagAt true m := by
  by_cases he : Even m <;> cases b <;> simp_all [flagAt]

/-- A word on `X` has length `#X`. -/
theorem length_eq_card_of_mem_wordsOn {X : Finset ℕ} {l : List ℕ} (h : l ∈ wordsOn X) :
    l.length = #X := by
  rw [mem_wordsOn] at h
  rw [← h.2, List.toFinset_card_of_nodup h.1]

/-- Inserting `n` between a word on `S ⊆ range n` and a word on `range n \ S` gives a word on
`range (n + 1)`. -/
theorem append_cons_mem_wordsOn_range {n : ℕ} {S : Finset ℕ} {s t : List ℕ} (hS : S ⊆ range n)
    (hsw : s ∈ wordsOn S) (htw : t ∈ wordsOn (range n \ S)) :
    s ++ n :: t ∈ wordsOn (range (n + 1)) := by
  rw [mem_wordsOn] at hsw htw ⊢
  obtain ⟨hsn, hsX⟩ := hsw
  obtain ⟨htn, htX⟩ := htw
  have es : ∀ a, a ∈ s ↔ a ∈ S := fun a => by rw [← hsX, List.mem_toFinset]
  have et : ∀ a, a ∈ t ↔ a ∈ range n \ S := fun a => by rw [← htX, List.mem_toFinset]
  have hs : ∀ y ∈ s, y < n := fun y hy => mem_range.mp (hS ((es y).mp hy))
  have ht : ∀ y ∈ t, y < n := fun y hy => mem_range.mp (mem_sdiff.mp ((et y).mp hy)).1
  refine ⟨?_, ?_⟩
  · rw [List.nodup_middle, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hsn, htn, ?_⟩
    · simp only [List.mem_append, not_or]
      exact ⟨fun h => lt_irrefl _ (hs n h), fun h => lt_irrefl _ (ht n h)⟩
    · intro a ha b hb hab
      subst hab
      exact (mem_sdiff.mp ((et a).mp hb)).2 ((es a).mp ha)
  · ext a
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, es, et, mem_sdiff,
      mem_range]
    constructor
    · rintro (h | rfl | ⟨h, -⟩)
      · exact Nat.lt_succ_of_lt (mem_range.mp (hS h))
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h
    · intro h
      by_cases haS : a ∈ S
      · exact Or.inl haS
      · rcases (by omega : a < n ∨ a = n) with h | h
        · exact Or.inr (Or.inr ⟨h, haS⟩)
        · exact Or.inr (Or.inl h)

/-- A word on `range (n + 1)` splits at `n` as `s ++ n :: t`, where `s` and `t` have entries
below `n` and `t` is a word on the complement of the entries of `s`. -/
theorem exists_append_cons_of_mem_wordsOn_range {n : ℕ} {l : List ℕ}
    (hl : l ∈ wordsOn (range (n + 1))) :
    ∃ s t, l = s ++ n :: t ∧ (∀ y ∈ s, y < n) ∧ (∀ y ∈ t, y < n) ∧
      s ∈ wordsOn s.toFinset ∧ t ∈ wordsOn (range n \ s.toFinset) := by
  rw [mem_wordsOn] at hl
  obtain ⟨hln, hlX⟩ := hl
  have el : ∀ a, a ∈ l ↔ a < n + 1 := fun a => by
    rw [← List.mem_toFinset, hlX, mem_range]
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ((el n).mpr (Nat.lt_succ_self n))
  rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hln
  obtain ⟨⟨hns, hnt⟩, hst⟩ := hln
  rw [List.nodup_append] at hst
  obtain ⟨hsn, htn, hdisj⟩ := hst
  have hs : ∀ y ∈ s, y < n := fun y hy => by
    have := (el y).mp (by simp [hy])
    have : y ≠ n := fun h => hns (h ▸ hy)
    omega
  have ht : ∀ y ∈ t, y < n := fun y hy => by
    have := (el y).mp (by simp [hy])
    have : y ≠ n := fun h => hnt (h ▸ hy)
    omega
  refine ⟨s, t, rfl, hs, ht, mem_wordsOn.mpr ⟨hsn, rfl⟩, mem_wordsOn.mpr ⟨htn, ?_⟩⟩
  ext a
  simp only [List.mem_toFinset, mem_sdiff, mem_range]
  constructor
  · intro ha
    exact ⟨ht a ha, fun has => hdisj a has a ha rfl⟩
  · rintro ⟨ha, has⟩
    have := (el a).mpr (by omega)
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h | rfl | h
    · exact absurd h has
    · omega
    · exact h

/-- For `n ≥ 1`, the number of alternating or reverse alternating words on `{0, …, n}` is the sum
over `S ⊆ {0, …, n - 1}` of the number of words on `S` satisfying `AltList (flagAt true #S)` times
the number of words on the complement of `S` satisfying `AltList false`. -/
theorem card_filter_altList_or_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    #((wordsOn (range (n + 1))).filter fun l => AltList true l ∨ AltList false l) =
      ∑ S ∈ (range n).powerset, #((wordsOn S).filter (AltList (flagAt true #S))) *
        #((wordsOn (range n \ S)).filter (AltList false)) := by
  simp_rw [← card_product]
  rw [← card_sigma]
  symm
  refine Finset.card_bij (fun p _ => p.2.1 ++ n :: p.2.2) ?_ ?_ ?_
  · rintro ⟨S, s, t⟩ hp
    simp only [mem_sigma, mem_powerset, mem_product, mem_filter] at hp
    obtain ⟨hS, ⟨hsw, hsa⟩, ⟨htw, hta⟩⟩ := hp
    refine mem_filter.mpr ⟨append_cons_mem_wordsOn_range hS hsw htw, ?_⟩
    have hs : ∀ y ∈ s, y < n := fun y hy =>
      mem_range.mp (hS (by rwa [← (mem_wordsOn.mp hsw).2, List.mem_toFinset]))
    have ht : ∀ y ∈ t, y < n := fun y hy => mem_range.mp (mem_sdiff.mp
      (show y ∈ range n \ S by rwa [← (mem_wordsOn.mp htw).2, List.mem_toFinset])).1
    have key : AltList (flagAt true #S) (s ++ n :: t) := by
      rw [altList_append_cons_of_lt hs ht]
      exact ⟨hsa, hta, fun _ => by
        rw [length_eq_card_of_mem_wordsOn hsw]
        exact flagAt_flagAt_true_self _⟩
    cases h : flagAt true #S <;> rw [h] at key
    exacts [Or.inr key, Or.inl key]
  · rintro ⟨S, s, t⟩ hp ⟨S', s', t'⟩ hp' heq
    simp only [mem_sigma, mem_powerset, mem_product, mem_filter, mem_wordsOn] at hp hp'
    have hns : n ∉ s := fun h => by
      have := hp.1 (hp.2.1.1.2 ▸ List.mem_toFinset.mpr h)
      simp at this
    have hnt : n ∉ t := fun h => by
      have := (hp.2.2.1.2 ▸ List.mem_toFinset.mpr h : n ∈ range n \ S)
      simp at this
    obtain ⟨rfl, -, rfl⟩ := (List.append_cons_inj_of_notMem hns hnt).mp heq
    obtain rfl := hp.2.1.1.2.symm.trans hp'.2.1.1.2
    rfl
  · intro l hl
    obtain ⟨hlw, hla⟩ := mem_filter.mp hl
    have hlen : l.length = n + 1 := by rw [length_eq_card_of_mem_wordsOn hlw, card_range]
    obtain ⟨s, t, rfl, hs, ht, hsw, htw⟩ := exists_append_cons_of_mem_wordsOn_range hlw
    have hne : s ≠ [] ∨ t ≠ [] := by
      by_contra! h
      obtain ⟨rfl, rfl⟩ := h
      simp at hlen
      omega
    obtain ⟨b, hb⟩ : ∃ b, AltList b (s ++ n :: t) := hla.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
    rw [altList_append_cons_of_lt hs ht] at hb
    obtain ⟨hsa, hta, hfl⟩ := hb
    have hb' := eq_flagAt_true_of_flagAt_eq_true (hfl hne)
    refine ⟨⟨s.toFinset, s, t⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_powerset, mem_product, mem_filter]
    refine ⟨fun a ha => mem_range.mpr (hs a (List.mem_toFinset.mp ha)), ⟨hsw, ?_⟩, htw, hta⟩
    rwa [← length_eq_card_of_mem_wordsOn hsw, ← hb']

/-- Equation (1.55): `2 E_{n+1} = ∑_{k=0}^{n} (n choose k) E_k E_{n-k}` for `n ≥ 1`. -/
@[enumerative_combinatorics "lem_1_6_p54_euler_recurrence"]
theorem two_mul_eulerNumber_succ {n : ℕ} (hn : 1 ≤ n) :
    2 * eulerNumber (n + 1) =
      ∑ k ∈ range (n + 1), n.choose k * eulerNumber k * eulerNumber (n - k) := by
  have hdisj : Disjoint ((wordsOn (range (n + 1))).filter (AltList true))
      ((wordsOn (range (n + 1))).filter (AltList false)) := by
    rw [disjoint_filter]
    intro l hl h1 h2
    have hlen := length_eq_card_of_mem_wordsOn hl
    rw [card_range] at hlen
    match l, hlen with
    | [_], h => simp at h; omega
    | x :: y :: t, _ =>
      simp only [AltList, altStep] at h1 h2
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false] at h1 h2
      exact lt_asymm h1.1 h2.1
  have hL := card_filter_altList_or_eq_sum n hn
  rw [filter_or, card_union_eq_card_add_card.mpr hdisj, card_filter_altList_wordsOn,
    card_filter_altList_wordsOn, card_range] at hL
  rw [two_mul, hL]
  simp_rw [card_filter_altList_wordsOn]
  have : ∀ S ∈ (range n).powerset, eulerNumber #S * eulerNumber #(range n \ S) =
      eulerNumber #S * eulerNumber (n - #S) := by
    intro S hS
    rw [card_sdiff_of_subset (mem_powerset.mp hS), card_range]
  rw [sum_congr rfl this,
    sum_powerset_apply_card (fun m => eulerNumber m * eulerNumber (n - m)), card_range]
  simp [smul_eq_mul, mul_assoc]

/-- The derivative of `sin x` over `ℚ` is `cos x`. -/
theorem derivative_sin_rat : d⁄dX ℚ (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [sin, cos, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  rcases Nat.even_or_odd n with h | h
  · have h1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using h
    have h2 : (n + 1) / 2 = n / 2 := by obtain ⟨m, rfl⟩ := h; omega
    rw [if_neg h1, if_pos h, h2, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    push_cast
    ring
  · have h1 : Even (n + 1) := by simpa [Nat.even_add_one] using h
    rw [if_pos h1, if_neg (Nat.not_even_iff_odd.mpr h), zero_mul]

/-- The derivative of `cos x` over `ℚ` is `-sin x`. -/
theorem derivative_cos_rat : d⁄dX ℚ (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [sin, cos, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  rcases Nat.even_or_odd n with h | h
  · have h1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using h
    rw [if_neg h1, if_pos h, zero_mul, neg_zero]
  · have h1 : Even (n + 1) := by simpa [Nat.even_add_one] using h
    have h2 : (n + 1) / 2 = n / 2 + 1 := by obtain ⟨m, rfl⟩ := h; omega
    rw [if_pos h1, if_neg (Nat.not_even_iff_odd.mpr h), h2, Nat.factorial_succ, Nat.cast_mul,
      pow_succ]
    field_simp
    push_cast
    ring

/-- The constant coefficient of `cos x` over `ℚ` is `1`. -/
@[simp]
theorem constantCoeff_cos_rat : constantCoeff (cos ℚ) = 1 := by
  simp [cos, ← coeff_zero_eq_constantCoeff_apply]

/-- The constant coefficient of `sin x` over `ℚ` is `0`. -/
@[simp]
theorem constantCoeff_sin_rat : constantCoeff (sin ℚ) = 0 := by
  simp [sin, ← coeff_zero_eq_constantCoeff_apply]

/-- `sin² x + cos² x = 1` for the formal power series over `ℚ`. -/
theorem sin_rat_sq_add_cos_rat_sq : sin ℚ ^ 2 + cos ℚ ^ 2 = 1 := by
  apply derivative.ext
  · rw [map_add, derivative_pow, derivative_pow, derivative_sin_rat, derivative_cos_rat,
      derivative_one]
    ring
  · rw [map_add, map_pow, map_pow, constantCoeff_sin_rat, constantCoeff_cos_rat, map_one]
    norm_num

/-- `cos x · sec x = 1`. -/
theorem cos_mul_secSeries : cos ℚ * secSeries = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_cos_rat]; exact one_ne_zero)

/-- The derivative of `sec x` is `sec² x · sin x`. -/
theorem derivative_secSeries : d⁄dX ℚ secSeries = secSeries ^ 2 * sin ℚ := by
  have h := congrArg (d⁄dX ℚ) cos_mul_secSeries
  rw [Derivation.leibniz, derivative_cos_rat, derivative_one, smul_eq_mul, smul_eq_mul] at h
  have h1 := cos_mul_secSeries
  linear_combination secSeries * h - d⁄dX ℚ secSeries * h1

/-- The power series `F` solves `2 F' = F ^ 2 + 1`. -/
def IsTanODE (F : PowerSeries ℚ) : Prop := (2 : ℚ) • d⁄dX ℚ F = F ^ 2 + 1

/-- `sec x + tan x` solves `2 F' = F ^ 2 + 1`. -/
theorem isTanODE_sec_add_tan : IsTanODE (secSeries + tanSeries) := by
  unfold IsTanODE tanSeries
  rw [map_add, Derivation.leibniz, derivative_secSeries, derivative_sin_rat, smul_eq_mul,
    smul_eq_mul, two_smul]
  have h1 := cos_mul_secSeries
  have h2 := sin_rat_sq_add_cos_rat_sq
  linear_combination (1 - secSeries * cos ℚ) * h1 + secSeries ^ 2 * h2

/-- If `2 F' = F ^ 2 + 1`, then the coefficient of `x^{n+1}` in `F` is determined by those of
`x^0, …, x^n`. -/
theorem coeff_succ_of_isTanODE {F : PowerSeries ℚ} (hF : IsTanODE F) (n : ℕ) :
    coeff (n + 1) F = (∑ p ∈ antidiagonal n, coeff p.1 F * coeff p.2 F +
      if n = 0 then 1 else 0) / (2 * (n + 1)) := by
  have h := congrArg (coeff n) hF
  rw [coeff_smul, coeff_derivative, map_add, pow_two, coeff_mul, coeff_one, smul_eq_mul] at h
  rw [← h]
  field_simp

/-- Two solutions of `2 F' = F ^ 2 + 1` with the same constant coefficient are equal. -/
theorem eq_of_isTanODE {F G : PowerSeries ℚ} (hF : IsTanODE F) (hG : IsTanODE G)
    (h0 : constantCoeff F = constantCoeff G) : F = G := by
  ext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simpa using h0
    | succ n =>
      rw [coeff_succ_of_isTanODE hF, coeff_succ_of_isTanODE hG]
      congr 2
      refine sum_congr rfl fun p hp => ?_
      have := mem_antidiagonal.mp hp
      rw [ih p.1 (by omega), ih p.2 (by omega)]

/-- `E_0 = 1`. -/
@[simp]
theorem eulerNumber_zero : eulerNumber 0 = 1 := by decide

/-- `E_1 = 1`. -/
@[simp]
theorem eulerNumber_one : eulerNumber 1 = 1 := by decide

/-- `∑ E_n xⁿ / n!` solves `2 F' = F ^ 2 + 1`. -/
theorem isTanODE_egf_eulerNumber : IsTanODE (egf fun n => (eulerNumber n : ℚ)) := by
  unfold IsTanODE
  ext n
  rw [coeff_smul, coeff_derivative, map_add, pow_two, coeff_mul, coeff_one, coeff_egf,
    Algebra.algebraMap_self_apply, one_div_mul_eq_div, smul_eq_mul]
  simp_rw [coeff_egf, Algebra.algebraMap_self_apply, one_div_mul_eq_div]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (eulerNumber i : ℚ) / i.factorial * ((eulerNumber j : ℚ) / j.factorial))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eulerNumber_zero, eulerNumber_one]
    norm_num
  · rw [if_neg (by omega), add_zero]
    have key : ∀ k ∈ range (n + 1), (eulerNumber k : ℚ) / k.factorial *
        ((eulerNumber (n - k) : ℚ) / (n - k).factorial) =
        (n.choose k * eulerNumber k * eulerNumber (n - k) : ℕ) / n.factorial := by
      intro k hk
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      push_cast
      rw [Nat.cast_choose ℚ hk']
      field_simp
    rw [sum_congr rfl key, ← sum_div, ← Nat.cast_sum, ← two_mul_eulerNumber_succ hn,
      Nat.factorial_succ]
    push_cast
    field_simp

/-- Proposition 1.6.1: `∑_{n ≥ 0} E_n xⁿ / n! = sec x + tan x`. -/
@[enumerative_combinatorics "prop_1_6_1"]
theorem egf_eulerNumber : egf (fun n => (eulerNumber n : ℚ)) = secSeries + tanSeries := by
  refine eq_of_isTanODE isTanODE_egf_eulerNumber isTanODE_sec_add_tan ?_
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_egf,
    Algebra.algebraMap_self_apply, one_div_mul_eq_div, map_add, tanSeries,
    coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_sin_rat, secSeries, constantCoeff_inv, constantCoeff_cos_rat]
  simp [eulerNumber_zero]

/-- `cos (-x) = cos x`. -/
theorem rescale_neg_one_cos_rat : rescale (-1 : ℚ) (cos ℚ) = cos ℚ := by
  ext n
  rw [coeff_rescale]
  simp only [cos, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with h
  · rw [h.neg_one_pow, one_mul]
  · rw [mul_zero]

/-- `sin (-x) = -sin x`. -/
theorem rescale_neg_one_sin_rat : rescale (-1 : ℚ) (sin ℚ) = -sin ℚ := by
  ext n
  rw [coeff_rescale, map_neg]
  simp only [sin, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with h
  · rw [mul_zero, neg_zero]
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, neg_one_mul]

/-- `sec (-x) = sec x`. -/
theorem rescale_neg_one_secSeries : rescale (-1 : ℚ) secSeries = secSeries := by
  rw [secSeries,
    PowerSeries.eq_inv_iff_mul_eq_one (by rw [constantCoeff_cos_rat]; exact one_ne_zero),
    ← secSeries]
  conv_lhs => rw [← rescale_neg_one_cos_rat]
  rw [← map_mul, mul_comm, cos_mul_secSeries, map_one]

/-- `tan (-x) = -tan x`. -/
theorem rescale_neg_one_tanSeries : rescale (-1 : ℚ) tanSeries = -tanSeries := by
  rw [tanSeries, map_mul, rescale_neg_one_sin_rat, rescale_neg_one_secSeries, neg_mul]

/-- The odd coefficients of `sec x` vanish. -/
theorem coeff_secSeries_of_odd {n : ℕ} (hn : Odd n) : coeff n secSeries = 0 := by
  have h := congrArg (coeff n) rescale_neg_one_secSeries
  rw [coeff_rescale, hn.neg_one_pow] at h
  linarith

/-- The even coefficients of `tan x` vanish. -/
theorem coeff_tanSeries_of_even {n : ℕ} (hn : Even n) : coeff n tanSeries = 0 := by
  have h := congrArg (coeff n) rescale_neg_one_tanSeries
  rw [coeff_rescale, hn.neg_one_pow, map_neg] at h
  linarith

/-- Equation (1.53): `∑_{n ≥ 0} E_{2n} x^{2n} / (2n)! = sec x`. -/
@[enumerative_combinatorics "cor_1_6_p54_secant"]
theorem egf_eulerNumber_even :
    egf (fun n => if Even n then (eulerNumber n : ℚ) else 0) = secSeries := by
  ext n
  have h := congrArg (coeff n) egf_eulerNumber
  rw [coeff_egf, Algebra.algebraMap_self_apply, one_div_mul_eq_div, map_add] at h
  rw [coeff_egf, Algebra.algebraMap_self_apply, one_div_mul_eq_div]
  split_ifs with hn
  · rw [h, coeff_tanSeries_of_even hn, add_zero]
  · rw [zero_div, coeff_secSeries_of_odd (Nat.not_even_iff_odd.mp hn)]

/-- Equation (1.54): `∑_{n ≥ 0} E_{2n+1} x^{2n+1} / (2n+1)! = tan x`. -/
@[enumerative_combinatorics "cor_1_6_p54_tangent"]
theorem egf_eulerNumber_odd :
    egf (fun n => if Odd n then (eulerNumber n : ℚ) else 0) = tanSeries := by
  ext n
  have h := congrArg (coeff n) egf_eulerNumber
  rw [coeff_egf, Algebra.algebraMap_self_apply, one_div_mul_eq_div, map_add] at h
  rw [coeff_egf, Algebra.algebraMap_self_apply, one_div_mul_eq_div]
  split_ifs with hn
  · rw [h, coeff_secSeries_of_odd hn, zero_add]
  · rw [zero_div, coeff_tanSeries_of_even (Nat.not_odd_iff_even.mp hn)]

/-- The part of `s ∈ T ∪ {n}` in the multinomial formula (1.35) for `α_n(T)`: `s` minus the
largest element of `T ∪ {0}` below `s`. -/
def alphaPart (T : Finset ℕ) (s : ℕ) : ℕ := s - ((insert 0 T).filter (· < s)).sup id

/-- Inserting into `T` an element `a ≥ s` does not change the part of `s`. -/
theorem alphaPart_insert_of_le {T : Finset ℕ} {a s : ℕ} (h : s ≤ a) :
    alphaPart (insert a T) s = alphaPart T s := by
  unfold alphaPart
  rw [Finset.insert_comm, filter_insert, if_neg (not_lt.mpr h)]

/-- If every element of `T` is less than `a`, then the largest element of `T ∪ {0}` below `a` is
the largest element of `T`. -/
theorem sup_filter_lt_insert_zero {T : Finset ℕ} {a : ℕ} (h : ∀ x ∈ T, x < a) :
    ((insert 0 T).filter (· < a)).sup id = T.sup id := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : T = ∅ := eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero _ (h x hx)
    subst this
    simp
  · rw [filter_true_of_mem (fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · exact h x hx), sup_insert]
    simp

/-- The parts of the elements of `T` sum to the largest element of `T`. -/
theorem sum_alphaPart (T : Finset ℕ) : ∑ s ∈ T, alphaPart T s = T.sup id := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl _ (hlt a h)
    rw [sum_insert haT, alphaPart_insert_of_le le_rfl,
      sum_congr rfl fun s hs => alphaPart_insert_of_le (hlt s hs).le, ih, sup_insert]
    unfold alphaPart
    rw [sup_filter_lt_insert_zero hlt]
    have : T.sup id ≤ a := Finset.sup_le fun x hx => (hlt x hx).le
    simp only [id]
    omega

/-- The multinomial formula (1.35): for `T ⊆ [n - 1]`, `α_n(T)` is the multinomial coefficient
of the parts `alphaPart T s`, `s ∈ T ∪ {n}`. -/
theorem alphaDes_eq_multinomial_alphaPart (n : ℕ) (T : Finset ℕ) (hT : T ⊆ Icc 1 (n - 1)) :
    alphaDes n T = Nat.multinomial (insert n T) (alphaPart T) :=
  alphaDes_eq_multinomial n T hT

/-- `α_n(∅) = 1`. -/
@[simp]
theorem alphaDes_empty (n : ℕ) : alphaDes n ∅ = 1 := by
  rw [alphaDes_eq_multinomial_alphaPart n ∅ (empty_subset _), insert_empty,
    Nat.multinomial_singleton]

/-- If `t` is the largest element of `T ⊆ [n - 1]`, then `α_n(T) = (n choose t) α_t(T - {t})`. -/
theorem alphaDes_eq_choose_mul (n : ℕ) {T : Finset ℕ} (hT : T ⊆ Icc 1 (n - 1)) {t : ℕ}
    (ht : t ∈ T) (hmax : ∀ x ∈ T, x ≤ t) :
    alphaDes n T = n.choose t * alphaDes t (T.erase t) := by
  have htn : t < n := by have := mem_Icc.mp (hT ht); omega
  have hTn : ∀ x ∈ T, x < n := fun x hx => by have := mem_Icc.mp (hT hx); omega
  have hsub : T.erase t ⊆ Icc 1 (t - 1) := fun x hx => by
    obtain ⟨hxt, hx⟩ := mem_erase.mp hx
    have := mem_Icc.mp (hT hx)
    have := hmax x hx
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsup : T.sup id = t :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := id) ht)
  rw [alphaDes_eq_multinomial_alphaPart n T hT, alphaDes_eq_multinomial_alphaPart t _ hsub,
    Nat.multinomial_insert (fun h => lt_irrefl _ (hTn n h)), sum_alphaPart, hsup]
  have hpn : alphaPart T n = n - t := by
    unfold alphaPart
    rw [sup_filter_lt_insert_zero hTn, hsup]
  rw [hpn, Nat.sub_add_cancel htn.le, Nat.choose_symm htn.le]
  congr 1
  conv_lhs => rw [← insert_erase ht]
  refine Nat.multinomial_congr fun s hs => ?_
  have hs' : s ≤ t := by
    rcases mem_insert.mp hs with rfl | hs
    · exact le_rfl
    · exact hmax s (mem_of_mem_erase hs)
  exact alphaPart_insert_of_le hs'

/-- The set `{k, 2k, 3k, …} ∩ [m - 1]`. -/
def multiplesBelow (k m : ℕ) : Finset ℕ := (Icc 1 (m - 1)).filter (k ∣ ·)

/-- `x ∈ multiplesBelow k m` iff `1 ≤ x < m` and `k ∣ x`. -/
@[simp]
theorem mem_multiplesBelow {k m x : ℕ} : x ∈ multiplesBelow k m ↔ 1 ≤ x ∧ x < m ∧ k ∣ x := by
  unfold multiplesBelow
  rw [mem_filter, mem_Icc]
  omega

/-- `multiplesBelow k 0` is empty. -/
@[simp]
theorem multiplesBelow_zero (k : ℕ) : multiplesBelow k 0 = ∅ := by
  ext x
  simp [mem_multiplesBelow]

/-- `multiplesBelow k k` is empty. -/
@[simp]
theorem multiplesBelow_self (k : ℕ) : multiplesBelow k k = ∅ := by
  ext x
  simp only [mem_multiplesBelow, notMem_empty, iff_false, not_and]
  intro h1 h2 hd
  exact absurd (Nat.le_of_dvd h1 hd) (by omega)

/-- For `k, M ≥ 1`, the multiples of `k` below `k(M + 1)` are those below `kM` together with
`kM`. -/
theorem multiplesBelow_succ {k : ℕ} (hk : 1 ≤ k) {M : ℕ} (hM : 1 ≤ M) :
    multiplesBelow k (k * (M + 1)) = insert (k * M) (multiplesBelow k (k * M)) := by
  ext x
  simp only [mem_insert, mem_multiplesBelow]
  constructor
  · rintro ⟨h1, h2, ⟨q, rfl⟩⟩
    by_cases hq : q < M
    · exact Or.inr ⟨h1, Nat.mul_lt_mul_of_pos_left hq (by omega), ⟨q, rfl⟩⟩
    · have : q < M + 1 := Nat.lt_of_mul_lt_mul_left h2
      left
      congr 1
      omega
  · rintro (rfl | ⟨h1, h2, hd⟩)
    · refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_, dvd_mul_right _ _⟩
      nlinarith
    · exact ⟨h1, lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ (by omega)), hd⟩

/-- `m ∉ multiplesBelow k m`. -/
@[simp]
theorem notMem_multiplesBelow_self (k m : ℕ) : m ∉ multiplesBelow k m := by
  simp [mem_multiplesBelow]

/-- The alternating sum `∑_{T ⊆ {k, …, (M - 1)k}} (-1)^{#(S - T)} α_n(T)`. -/
def periodicAltSum (k n M : ℕ) : ℤ :=
  ∑ T ∈ (multiplesBelow k (k * M)).powerset,
    (-1) ^ (multiplesBelow k (k * M) \ T).card * (alphaDes n T : ℤ)

/-- `periodicAltSum k n 1 = 1`. -/
@[simp]
theorem periodicAltSum_one (k n : ℕ) : periodicAltSum k n 1 = 1 := by
  simp [periodicAltSum, mul_one, multiplesBelow_self, alphaDes_empty]

/-- For `k, M ≥ 1` and `k(M + 1) ≤ n`, `periodicAltSum k n (M + 1)` is
`-periodicAltSum k n M + (n choose kM) β_{kM}({k, 2k, …} ∩ [kM - 1])`. -/
theorem periodicAltSum_succ {k : ℕ} (hk : 1 ≤ k) {n M : ℕ} (hM : 1 ≤ M) (hn : k * (M + 1) ≤ n) :
    periodicAltSum k n (M + 1) = -periodicAltSum k n M +
      n.choose (k * M) * betaDes (k * M) (multiplesBelow k (k * M)) := by
  set S := multiplesBelow k (k * M) with hS
  have ha : k * M ∉ S := notMem_multiplesBelow_self k _
  have hSlt : ∀ x ∈ S, x < k * M := fun x hx => (mem_multiplesBelow.mp hx).2.1
  unfold periodicAltSum
  rw [multiplesBelow_succ hk hM, ← hS, sum_powerset_insert ha, betaDes_eq_sum_alphaDes,
    mul_sum]
  congr 1
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun T hT => ?_
    have haT : k * M ∉ T := fun h => ha (mem_powerset.mp hT h)
    rw [insert_sdiff_of_notMem _ haT, card_insert_of_notMem (fun h => ha (mem_sdiff.mp h).1),
      pow_succ]
    ring
  · refine sum_congr rfl fun T hT => ?_
    have hTS := mem_powerset.mp hT
    have haT : k * M ∉ T := fun h => ha (hTS h)
    rw [insert_sdiff_insert, sdiff_insert_of_notMem ha]
    have hsub : insert (k * M) T ⊆ Icc 1 (n - 1) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
        have : k * M < k * (M + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · have := mem_multiplesBelow.mp (hTS hx)
        refine mem_Icc.mpr ⟨this.1, ?_⟩
        have : k * M < k * (M + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
    rw [alphaDes_eq_choose_mul n hsub (mem_insert_self _ _) (fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (hSlt x (hTS hx)).le), erase_insert haT]
    push_cast
    ring

/-- For `k, M ≥ 1` and `kM ≤ n`, `periodicAltSum k n M` is
`-∑_{j=0}^{M-1} (-1)^{M-j} (n choose kj) β_{kj}({k, 2k, …} ∩ [kj - 1])`. -/
theorem periodicAltSum_eq {k : ℕ} (hk : 1 ≤ k) {n M : ℕ} (hM : 1 ≤ M) (hn : k * M ≤ n) :
    periodicAltSum k n M = -∑ j ∈ range M, (-1) ^ (M - j) * (n.choose (k * j) : ℤ) *
      betaDes (k * j) (multiplesBelow k (k * j)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [periodicAltSum_one]
    simp only [range_one, Int.reduceNeg, sum_singleton, tsub_zero, pow_one, mul_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, multiplesBelow_zero, neg_mul, one_mul, neg_neg]
    decide
  | succ M hM ih =>
    have hkM : k * M ≤ n := le_trans (Nat.mul_le_mul_left _ (by omega)) hn
    rw [periodicAltSum_succ hk hM hn, ih hkM, sum_range_succ, Nat.add_sub_cancel_left, pow_one]
    have : ∑ x ∈ range M, (-1 : ℤ) ^ (M + 1 - x) * (n.choose (k * x) : ℤ) *
        betaDes (k * x) (multiplesBelow k (k * x)) =
        -∑ x ∈ range M, (-1 : ℤ) ^ (M - x) * (n.choose (k * x) : ℤ) *
        betaDes (k * x) (multiplesBelow k (k * x)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [show M + 1 - x = (M - x) + 1 by have := mem_range.mp hx; omega, pow_succ]
      ring
    rw [this]
    ring

/-- For `k, N ≥ 1`, with `f_k(m)` the number of permutations of `[m]` with descent set
`{k, 2k, …} ∩ [m - 1]`, `∑_{j=0}^{N} (-1)^{N-j} (kN choose kj) f_k(kj) = 0`. -/
theorem sum_neg_one_pow_mul_choose_mul_betaDes {k : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ range (N + 1), (-1 : ℤ) ^ (N - j) * ((k * N).choose (k * j) : ℤ) *
      betaDes (k * j) (multiplesBelow k (k * j)) = 0 := by
  have h := betaDes_eq_sum_alphaDes (k * N) (multiplesBelow k (k * N))
  rw [show (∑ T ∈ (multiplesBelow k (k * N)).powerset,
      (-1 : ℤ) ^ (multiplesBelow k (k * N) \ T).card * (alphaDes (k * N) T : ℤ)) =
      periodicAltSum k (k * N) N from rfl, periodicAltSum_eq hk hN le_rfl] at h
  rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, one_mul, h]
  ring

/-- If `φ (a, b)` vanishes unless `k ∣ a` and `k ∣ b`, then the sum of `φ` over the antidiagonal
of `kN` is `∑_{j=0}^{N} φ (kj, k(N - j))`. -/
theorem sum_antidiagonal_mul_eq_sum_range {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 1 ≤ k)
    (φ : ℕ × ℕ → M) (hφ : ∀ a b, ¬ (k ∣ a ∧ k ∣ b) → φ (a, b) = 0) (N : ℕ) :
    ∑ p ∈ antidiagonal (k * N), φ p = ∑ j ∈ range (N + 1), φ (k * j, k * (N - j)) := by
  have hinj : Set.InjOn (fun j => (k * j, k * (N - j))) (range (N + 1)) := by
    intro i _ j _ hij
    have := congrArg Prod.fst hij
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  rw [← sum_image (f := φ) (fun i hi j hj hij => hinj hi hj hij)]
  symm
  refine sum_subset ?_ ?_
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    rw [HasAntidiagonal.mem_antidiagonal, ← mul_add]
    congr 1
    have := mem_range.mp hj
    omega
  · rintro ⟨a, b⟩ hp hp'
    apply hφ
    rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
    apply hp'
    rw [HasAntidiagonal.mem_antidiagonal, ← mul_add] at hp
    have hab : a' + b' = N := Nat.eq_of_mul_eq_mul_left (by omega) hp
    refine mem_image.mpr ⟨a', mem_range.mpr (by omega), ?_⟩
    simp only [Prod.mk.injEq, true_and]
    congr 1
    omega

/-- If `φ (a, b)` vanishes unless `k ∣ a` and `k ∣ b`, then the sum of `φ` over the antidiagonal
of `m` vanishes when `k ∤ m`. -/
theorem sum_antidiagonal_eq_zero_of_not_dvd {M : Type*} [AddCommMonoid M] {k : ℕ}
    (φ : ℕ × ℕ → M) (hφ : ∀ a b, ¬ (k ∣ a ∧ k ∣ b) → φ (a, b) = 0) {m : ℕ} (hm : ¬ k ∣ m) :
    ∑ p ∈ antidiagonal m, φ p = 0 := by
  refine sum_eq_zero fun p hp => ?_
  apply hφ
  rintro ⟨ha, hb⟩
  exact hm (HasAntidiagonal.mem_antidiagonal.mp hp ▸ dvd_add ha hb)

/-- Equation (1.59) (and (1.57), its case `k = 1`): with `f_k(m)` the number of permutations of
`[m]` with descent set `{k, 2k, 3k, …} ∩ [m - 1]`,
`∑_{n ≥ 0} f_k(kn) x^{kn} / (kn)! = 1 / ∑_{n ≥ 0} (-1)ⁿ x^{kn} / (kn)!`. -/
@[enumerative_combinatorics "lem_1_6_p55_periodic_descents"]
theorem egf_betaDes_multiples {k : ℕ} (hk : 1 ≤ k) :
    egf (fun m => if k ∣ m then (betaDes m ((Icc 1 (m - 1)).filter (k ∣ ·)) : ℚ) else 0) =
      (egf fun m => if k ∣ m then (-1 : ℚ) ^ (m / k) else 0)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf, Algebra.algebraMap_self_apply,
      one_div_mul_eq_div]
    simp)]
  ext m
  rw [coeff_mul, coeff_one]
  simp_rw [coeff_egf, Algebra.algebraMap_self_apply, one_div_mul_eq_div]
  set φ : ℕ × ℕ → ℚ := fun p =>
    (if k ∣ p.1 then (betaDes p.1 ((Icc 1 (p.1 - 1)).filter (k ∣ ·)) : ℚ) else 0) /
      p.1.factorial * ((if k ∣ p.2 then (-1 : ℚ) ^ (p.2 / k) else 0) / p.2.factorial) with hφdef
  have hφ : ∀ a b, ¬ (k ∣ a ∧ k ∣ b) → φ (a, b) = 0 := by
    intro a b h
    rw [not_and_or] at h
    rcases h with h | h <;> simp [hφdef, h]
  change ∑ p ∈ antidiagonal m, φ p = _
  by_cases hm : k ∣ m
  · obtain ⟨N, rfl⟩ := hm
    rw [sum_antidiagonal_mul_eq_sum_range hk φ hφ N]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [zero_add, range_one, hφdef, zero_tsub, mul_zero, dvd_mul_right, ↓reduceIte,
        dvd_zero, Nat.zero_div, pow_zero, Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero,
        not_false_eq_true, div_self, mul_one, sum_singleton, Order.lt_one_iff, Icc_eq_empty_of_lt,
        filter_empty, div_one, Rat.natCast_eq_one_iff]
      decide
    · rw [if_neg (by positivity)]
      have hterm : ∀ j ∈ range (N + 1), φ (k * j, k * (N - j)) =
          ((-1 : ℤ) ^ (N - j) * ((k * N).choose (k * j) : ℤ) *
            betaDes (k * j) (multiplesBelow k (k * j)) : ℤ) / (k * N).factorial := by
        intro j hj
        have hjN : j ≤ N := by have := mem_range.mp hj; omega
        have hkj : k * j ≤ k * N := Nat.mul_le_mul_left _ hjN
        have hsub : k * (N - j) = k * N - k * j := Nat.mul_sub _ _ _
        simp only [hφdef, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
        push_cast
        rw [Nat.cast_choose ℚ hkj, ← hsub]
        unfold multiplesBelow
        field_simp
      rw [sum_congr rfl hterm, ← sum_div, ← Int.cast_sum,
        sum_neg_one_pow_mul_choose_mul_betaDes hk hN]
      simp
  · rw [sum_antidiagonal_eq_zero_of_not_dvd φ hφ hm, if_neg (by rintro rfl; exact hm (dvd_zero k))]

end EnumerativeCombinatorics
