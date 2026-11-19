/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import Mathlib.Data.List.GetD

/-!
# Consecutive letters of the fundamental word

Structural facts about the standard form `standardForm w` of a permutation `w` of `Fin n`
(Section 1.3 of Stanley, *Enumerative Combinatorics* Vol. 1): inside a cycle `(m, w m, w² m, …)`
each letter is `w` of the previous one, `w` sends the last letter of a cycle back to its largest
element `m`, and each cycle's letters are smaller than the first letter of every later cycle.
Consequently the fundamental word `ŵ` has a descent at `i` exactly when `w(ŵ(i)) < ŵ(i)`.

## Main results

* `EnumerativeCombinatorics.fundamentalWord_succ_cases`: two consecutive letters `x, y` of `ŵ`
  satisfy either `y = w x`, or `x ≤ w x` and `x < y`.
* `EnumerativeCombinatorics.exists_descent_fundamentalWord_iff`: `ŵ` has a descent at `i` if and
  only if `w(ŵ(i)) < ŵ(i)`.
-/
public section

namespace List

variable {α : Type*}

/-- Two consecutive letters of a concatenation of nonempty lists either sit at consecutive
positions of one list, or the first one ends a list and the second one starts the next. -/
theorem flatten_getElem_cases {L : List (List α)} (hL : ∀ l ∈ L, l ≠ []) {i : ℕ}
    (hi : i < L.flatten.length) :
    (∃ l ∈ L, ∃ k, ∃ hk : k + 1 < l.length, ∃ h : i + 1 < L.flatten.length,
        L.flatten[i] = l[k] ∧ L.flatten[i + 1] = l[k + 1]) ∨
      ∃ j, ∃ hj : j < L.length, L.flatten[i] = L[j].getLast (hL _ (getElem_mem hj)) ∧
        ∀ h : i + 1 < L.flatten.length, ∃ hj' : j + 1 < L.length,
          L.flatten[i + 1] = L[j + 1].head (hL _ (getElem_mem hj')) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons l L ih =>
    have hL' : ∀ l ∈ L, l ≠ [] := fun l' h => hL l' (mem_cons_of_mem _ h)
    have hlen : (l :: L).flatten.length = l.length + L.flatten.length := by
      rw [flatten_cons, length_append]
    rcases lt_trichotomy (i + 1) l.length with h | h | h
    · refine Or.inl ⟨l, mem_cons_self, i, h, by omega, ?_, ?_⟩
      · simp only [flatten_cons]
        rw [getElem_append_left (by omega)]
      · simp only [flatten_cons]
        rw [getElem_append_left h]
    · refine Or.inr ⟨0, by simp, ?_, fun h' => ?_⟩
      · simp only [flatten_cons, getElem_cons_zero]
        rw [getElem_append_left (by omega), getLast_eq_getElem]
        congr 1
        omega
      · obtain ⟨l', L', rfl⟩ : ∃ l' L', L = l' :: L' := by
          refine exists_cons_of_ne_nil ?_
          rintro rfl
          simp only [flatten_cons, flatten_nil, append_nil] at h'
          omega
        refine ⟨by simp, ?_⟩
        simp only [flatten_cons, getElem_cons_succ, getElem_cons_zero]
        rw [getElem_append_right (by omega), head_eq_getElem]
        simp only [h, Nat.sub_self]
        rw [getElem_append_left]
    · have hshift : ∀ (t : ℕ) (ht : l.length ≤ t) (ht' : t < (l :: L).flatten.length),
          (l :: L).flatten[t] = L.flatten[t - l.length]'(by omega) := by
        intro t ht ht'
        simp only [flatten_cons]
        rw [getElem_append_right ht]
      rcases ih hL' (by omega : i - l.length < L.flatten.length) with
        ⟨l', hl', k, hk, h', h1, h2⟩ | ⟨j, hj, h1, h2⟩
      · refine Or.inl ⟨l', mem_cons_of_mem _ hl', k, hk, by omega, ?_, ?_⟩
        · rw [hshift i (by omega), h1]
        · rw [hshift (i + 1) (by omega), ← h2]
          congr 1
          omega
      · refine Or.inr ⟨j + 1, by simpa using hj, ?_, fun h' => ?_⟩
        · rw [hshift i (by omega), h1]
          simp
        · obtain ⟨hj', h3⟩ := h2 (by omega)
          refine ⟨by simpa using hj', ?_⟩
          rw [hshift (i + 1) (by omega)]
          simp only [getElem_cons_succ]
          rw [← h3]
          congr 1
          omega

end List

namespace EnumerativeCombinatorics

open Finset Function

variable {n : ℕ} (w : Equiv.Perm (Fin n))

/-- Every point of a finite type has positive minimal period under a permutation. -/
theorem minimalPeriod_perm_pos {α : Type*} [Finite α] (v : Equiv.Perm α) (m : α) :
    0 < minimalPeriod v m :=
  minimalPeriod_pos_of_mem_periodicPts (v.injective.mem_periodicPts m)

/-- `y` lies in the cycle of `m` if and only if `y = (w ^ k) m` for some `k` less than the minimal
period of `m`. -/
theorem sameCycle_iff_exists_pow_lt_minimalPeriod (m y : Fin n) :
    w.SameCycle m y ↔ ∃ k < minimalPeriod w m, (w ^ k) m = y := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    refine ⟨i % minimalPeriod w m, Nat.mod_lt _ (minimalPeriod_perm_pos w m), ?_⟩
    rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow, iterate_mod_minimalPeriod_eq]
  · rintro ⟨k, -, rfl⟩
    exact Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)

/-- The cycle of `w` through `m` has as many elements as the minimal period of `m`. -/
theorem card_filter_sameCycle_eq_minimalPeriod (m : Fin n) :
    #(univ.filter fun y => w.SameCycle m y) = minimalPeriod w m := by
  have : (univ.filter fun y => w.SameCycle m y) =
      (range (minimalPeriod w m)).image fun k => (w ^ k) m := by
    ext y
    simp [sameCycle_iff_exists_pow_lt_minimalPeriod]
  rw [this, card_image_of_injOn, card_range]
  intro a ha b hb
  simpa only [Equiv.Perm.iterate_eq_pow] using
    iterate_injOn_Iio_minimalPeriod (f := w) (x := m) (by simpa using ha) (by simpa using hb)

/-- The standard form, with each cycle's length written as the minimal period of its largest
element. -/
theorem standardForm_eq_map :
    standardForm w =
      ((List.finRange n).filter fun m => decide (∀ y, w.SameCycle m y → y ≤ m)).map fun m =>
        (List.range (minimalPeriod w m)).map fun k => (w ^ k) m := by
  simp only [standardForm, card_filter_sameCycle_eq_minimalPeriod]

/-- Every cycle of the standard form is nonempty. -/
theorem ne_nil_of_mem_standardForm {l : List (Fin n)} (hl : l ∈ standardForm w) : l ≠ [] := by
  rw [standardForm_eq_map] at hl
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hl
  simpa using (minimalPeriod_perm_pos w m).ne'

/-- Every element of `Fin n` occurs in the concatenation of the cycles of the standard form. -/
theorem mem_flatten_standardForm (x : Fin n) : x ∈ (standardForm w).flatten := by
  have hne : (univ.filter fun y => w.SameCycle x y).Nonempty :=
    ⟨x, by simpa using Equiv.Perm.SameCycle.refl w x⟩
  set m := (univ.filter fun y => w.SameCycle x y).max' hne
  have hm : w.SameCycle x m := by
    simpa using (univ.filter fun y => w.SameCycle x y).max'_mem hne
  rw [standardForm_eq_map, List.mem_flatten]
  refine ⟨_, List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange m, ?_⟩), ?_⟩
  · simp only [decide_eq_true_eq]
    intro y hy
    exact le_max' _ _ (by simpa using hm.trans hy)
  · obtain ⟨k, hk, hkx⟩ := (sameCycle_iff_exists_pow_lt_minimalPeriod w m x).mp hm.symm
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, hkx⟩

/-- The concatenation of the cycles of the standard form has no repeated letters. -/
theorem nodup_flatten_standardForm : (standardForm w).flatten.Nodup := by
  rw [standardForm_eq_map, List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro m _
    refine List.Nodup.map_on (fun a ha b hb => ?_) List.nodup_range
    simpa only [Equiv.Perm.iterate_eq_pow] using
      iterate_injOn_Iio_minimalPeriod (f := w) (x := m) (by simpa using ha) (by simpa using hb)
  · rw [List.pairwise_map]
    refine ((List.nodup_finRange n).filter _).imp_of_mem fun {a b} ha hb hab => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    rw [List.disjoint_left]
    intro x hxa hxb
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hxa
    obtain ⟨k', -, hk'⟩ := List.mem_map.mp hxb
    have hab' : w.SameCycle a b :=
      (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl w a)).trans
        (hk' ▸ (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl w b))).symm
    exact hab (le_antisymm (hb.2 a hab'.symm) (ha.2 b hab'))

/-- The concatenation of the cycles of the standard form has length `n`. -/
theorem length_flatten_standardForm : (standardForm w).flatten.length = n := by
  rw [← List.toFinset_card_of_nodup (nodup_flatten_standardForm w)]
  have : (standardForm w).flatten.toFinset = univ := by
    ext x
    simpa using mem_flatten_standardForm w x
  rw [this, card_univ, Fintype.card_fin]

/-- Inside a cycle `(m, w m, w² m, …)` of the standard form, each letter is `w` of the previous
one. -/
theorem getElem_succ_of_mem_standardForm {l : List (Fin n)} (hl : l ∈ standardForm w) {k : ℕ}
    (hk : k + 1 < l.length) : l[k + 1] = w l[k] := by
  rw [standardForm_eq_map] at hl
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hl
  simp [pow_succ', Equiv.Perm.mul_apply]

/-- A cycle `(m, w m, …, w^{p-1} m)` of the standard form starts with its largest element, and `w`
sends its last letter back to its first. -/
theorem head_of_mem_standardForm {l : List (Fin n)} (hl : l ∈ standardForm w) (h : l ≠ []) :
    w (l.getLast h) = l.head h ∧ ∀ x ∈ l, x ≤ l.head h := by
  rw [standardForm_eq_map] at hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  simp only [List.mem_filter, decide_eq_true_eq] at hm
  have hp := minimalPeriod_perm_pos w m
  refine ⟨?_, ?_⟩
  · rw [List.getLast_eq_getElem, List.head_eq_getElem]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, pow_zero,
      Equiv.Perm.one_apply]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hp,
      ← Equiv.Perm.iterate_eq_pow, iterate_minimalPeriod]
  · rw [List.head_eq_getElem]
    simp only [List.getElem_map, List.getElem_range, pow_zero, Equiv.Perm.one_apply]
    rintro _ hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact hm.2 _ (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl w m))

/-- The cycles of the standard form are listed in increasing order of their largest elements, so
each letter is smaller than the first letter of every later cycle. -/
theorem pairwise_standardForm :
    (standardForm w).Pairwise fun l l' => ∀ x ∈ l, ∀ h : l' ≠ [], x < l'.head h := by
  rw [standardForm_eq_map, List.pairwise_map]
  refine ((List.pairwise_lt_finRange n).filter _).imp_of_mem fun {a b} ha _ hab x hx h => ?_
  simp only [List.mem_filter, decide_eq_true_eq] at ha
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  rw [List.head_eq_getElem]
  simp only [List.getElem_map, List.getElem_range, pow_zero, Equiv.Perm.one_apply]
  exact lt_of_le_of_lt
    (ha.2 _ (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl w a))) hab

/-- The `i`-th letter of `ŵ` is the `i`-th letter of the concatenation of the cycles of the
standard form. -/
theorem fundamentalWord_eq_getElem (i : Fin n) :
    fundamentalWord w i = (standardForm w).flatten[i.val]'(by
      rw [length_flatten_standardForm]
      exact i.isLt) :=
  List.getD_eq_getElem _ _ _

/-- Two consecutive letters `x, y` of `ŵ`: either `y = w x` (they lie in one cycle), or `x` ends a
cycle, so `x ≤ w x`, and `y` starts a later cycle, so `x < y`. The last letter `x` of `ŵ` ends a
cycle, so `x ≤ w x`. -/
theorem fundamentalWord_succ_cases (i : Fin n) :
    (∃ j : Fin n, j.val = i.val + 1 ∧ fundamentalWord w j = w (fundamentalWord w i)) ∨
      (fundamentalWord w i ≤ w (fundamentalWord w i) ∧
        ∀ j : Fin n, j.val = i.val + 1 → fundamentalWord w i < fundamentalWord w j) := by
  have hlen := length_flatten_standardForm w
  have hne : ∀ l ∈ standardForm w, l ≠ [] := fun _ => ne_nil_of_mem_standardForm w
  rcases List.flatten_getElem_cases hne (by omega : i.val < (standardForm w).flatten.length) with
    ⟨l, hl, k, hk, h', h1, h2⟩ | ⟨jj, hjj, h1, h2⟩
  · refine Or.inl ⟨⟨i.val + 1, by omega⟩, rfl, ?_⟩
    rw [fundamentalWord_eq_getElem, fundamentalWord_eq_getElem]
    simp only [h1, h2]
    exact getElem_succ_of_mem_standardForm w hl hk
  · have hmem := List.getElem_mem hjj
    obtain ⟨hw, hle⟩ := head_of_mem_standardForm w hmem (hne _ hmem)
    have hx : fundamentalWord w i = (standardForm w)[jj].getLast (hne _ hmem) :=
      (fundamentalWord_eq_getElem w i).trans h1
    refine Or.inr ⟨?_, fun j hj => ?_⟩
    · rw [hx, hw]
      exact hle _ (List.getLast_mem _)
    · obtain ⟨hjj', h3⟩ := h2 (by omega)
      have hlt := List.pairwise_iff_getElem.mp (pairwise_standardForm w) jj (jj + 1) hjj hjj'
        (Nat.lt_succ_self jj)
      rw [hx, fundamentalWord_eq_getElem]
      simp only [hj, h3]
      exact hlt _ (List.getLast_mem _) _

/-- `ŵ` has a descent at `i` exactly when `w` moves `ŵ(i)` down. -/
theorem exists_descent_fundamentalWord_iff (i : Fin n) :
    (∃ j : Fin n, j.val = i.val + 1 ∧ fundamentalWord w j < fundamentalWord w i) ↔
      w (fundamentalWord w i) < fundamentalWord w i := by
  rcases fundamentalWord_succ_cases w i with ⟨j, hj, hwj⟩ | ⟨hle, hlt⟩
  · refine ⟨fun ⟨j', hj', h⟩ => ?_, fun h => ⟨j, hj, hwj ▸ h⟩⟩
    obtain rfl : j' = j := Fin.ext (by omega)
    exact hwj ▸ h
  · exact ⟨fun ⟨j, hj, h⟩ => absurd (hlt j hj) (lt_asymm h), fun h => absurd hle (not_le.mpr h)⟩

end EnumerativeCombinatorics
