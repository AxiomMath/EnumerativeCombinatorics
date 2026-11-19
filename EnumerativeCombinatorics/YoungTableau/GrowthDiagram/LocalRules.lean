/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.RowInsertion

/-!
# Basic properties of growth diagrams

Section 7.13 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 328-330.
The growth diagram of a permutation `w ∈ 𝔖_n` labels the corners `(i, j)` of the quarter plane
by partitions `ν(i, j)` (as row-length vectors `ℕ →₀ ℕ`): the bottom row and the left column are
labelled `∅`, and every other corner by the local rules (L1)-(L4) from the three other corners of
the square below and to the left of it.

We prove, for any function satisfying these recursion equations, that every label is a partition,
that the labels weakly grow up columns and along rows, each step adding at most one cell, that
`|ν(i, j)|` counts the `X`'s to the left of and below `(i, j)`, and that the growth diagram of
`w⁻¹` is the transpose of that of `w`.

## Main definitions

* `EnumerativeCombinatorics.IsGrowthDiagram`: a function `ℕ → ℕ → (ℕ →₀ ℕ)` satisfying
  the recursion equations of the growth diagram of `w`, for the local rules
  `EnumerativeCombinatorics.localRule` and the `X`'s `EnumerativeCombinatorics.hasX`.

## Main results

* `EnumerativeCombinatorics.IsGrowthDiagram.spec`: every label is a partition of the
  number of `X`'s to the left of and below its corner, and the labels grow up columns and along
  rows.
* `EnumerativeCombinatorics.localRule_comm`,
  `EnumerativeCombinatorics.hasX_inv`: the symmetries behind `𝒢_{w⁻¹} = 𝒢_wᵗ`.

## Implementation notes

All results are stated for an arbitrary `g` with `IsGrowthDiagram w g`; they hold for every
corner, also beyond the `n × n` array, where there are no `X`'s.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finsupp

noncomputable section

/-- A function `g : ℕ → ℕ → (ℕ →₀ ℕ)` satisfies the recursion equations of the growth diagram of
`w` (pp. 327-328): the bottom row and the left column are labelled `0`, and every other corner by
the local rules. -/
structure IsGrowthDiagram {n : ℕ} (w : Equiv.Perm (Fin n)) (g : ℕ → ℕ → (ℕ →₀ ℕ)) : Prop where
  zero_left : ∀ j, g 0 j = 0
  succ_zero : ∀ i, g (i + 1) 0 = 0
  succ_succ : ∀ i j,
    g (i + 1) (j + 1) = localRule (g i j) (g (i + 1) j) (g i (j + 1)) (hasX w i j)

/-- The local rules are symmetric in the upper left and lower right corners. -/
theorem localRule_comm (lam mu nu : ℕ →₀ ℕ) (x : Bool) :
    localRule lam mu nu x = localRule lam nu mu x := by
  unfold localRule
  by_cases h : mu = nu
  · subst h
    rfl
  · simp [h, Ne.symm h, sup_comm]

/-- The `X`'s of `w⁻¹` are those of `w` reflected in the diagonal. -/
theorem hasX_inv {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) : hasX w⁻¹ i j = hasX w j i := by
  unfold hasX
  by_cases hj : j < n <;> by_cases hi : i < n
  · simp only [hj, hi, dite_true, decide_eq_decide]
    constructor <;> intro h
    · rw [← Fin.ext (b := ⟨i, hi⟩) h]
      simp
    · rw [← Fin.ext (b := ⟨j, hj⟩) h]
      simp
  · simp only [hj, hi, dite_true, dite_false, decide_eq_false_iff_not]
    have := (w⁻¹ ⟨j, hj⟩).isLt
    omega
  · simp only [hj, hi, dite_true, dite_false, Bool.false_eq, decide_eq_false_iff_not]
    have := (w ⟨i, hi⟩).isLt
    omega
  · simp [hj, hi]

/-- A finitely supported function `ℕ →₀ ℕ` of degree at most one is `0` or a single cell. -/
theorem eq_zero_or_eq_single_of_degree_le_one {d : ℕ →₀ ℕ} (hd : d.degree ≤ 1) :
    d = 0 ∨ ∃ r, d = single r 1 := by
  refine or_iff_not_imp_left.mpr fun h0 => ?_
  obtain ⟨r, hr⟩ := Finsupp.ne_iff.mp h0
  have hsplit := Finsupp.single_add_erase r d
  have hdeg : d r + (d.erase r).degree ≤ 1 := by
    rw [← hsplit] at hd
    simpa using hd
  have hr1 : d r = 1 := by
    simp at hr
    omega
  have he : (d.erase r).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at he
  exact ⟨r, by rw [← hsplit, he, hr1, add_zero]⟩

/-- Adding a cell at the end of a row `k` of a partition whose row `k` is strictly shorter than
the rows above it gives a partition. -/
theorem antitone_add_single {f : ℕ →₀ ℕ} (hf : Antitone f) (k : ℕ) (hk : ∀ a < k, f k < f a) :
    Antitone ⇑(f + single k 1 : ℕ →₀ ℕ) := by
  intro a b hab
  have hfab := hf hab
  simp only [coe_add, Pi.add_apply, single_apply]
  split_ifs <;> (try subst_vars) <;> first | omega | (have := hk a (by omega); omega)

/-- The local rules applied to the labels of three corners of a square of a growth diagram, in
the configuration the growth diagram guarantees: the label of the fourth corner is a partition
containing the labels of its two neighbours, and its size is determined. -/
theorem localRule_spec {lam mu nu : ℕ →₀ ℕ} {x : Bool} (hlam : Antitone lam) (hmu : Antitone mu)
    (hnu : Antitone nu) (hlm : lam ≤ mu) (hln : lam ≤ nu) (hm1 : mu.degree ≤ lam.degree + 1)
    (hn1 : nu.degree ≤ lam.degree + 1)
    (hx : x = true → mu.degree = lam.degree ∧ nu.degree = lam.degree) :
    Antitone (localRule lam mu nu x) ∧ mu ≤ localRule lam mu nu x ∧
      nu ≤ localRule lam mu nu x ∧
      (localRule lam mu nu x).degree + lam.degree = mu.degree + nu.degree + if x then 1 else 0 := by
  obtain ⟨dm, rfl⟩ : ∃ d, mu = lam + d := ⟨mu - lam, (add_tsub_cancel_of_le hlm).symm⟩
  obtain ⟨dn, rfl⟩ : ∃ d, nu = lam + d := ⟨nu - lam, (add_tsub_cancel_of_le hln).symm⟩
  simp only [map_add] at hm1 hn1 hx ⊢
  have hdm := eq_zero_or_eq_single_of_degree_le_one (d := dm) (by omega)
  have hdn := eq_zero_or_eq_single_of_degree_le_one (d := dn) (by omega)
  rcases hdm with rfl | ⟨r, rfl⟩ <;> rcases hdn with rfl | ⟨s, rfl⟩
  · cases x
    · simp [localRule, hlam]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [localRule] using antitone_add_single hlam 0 (by simp)
      · simp [localRule]
      · simp [localRule]
      · simp [localRule]
        omega
  · cases x
    · have hne : lam + 0 ≠ lam + single s 1 := fun h => by
        simpa using congrArg (fun f => f s) h
      simp only [localRule, Bool.false_eq_true, if_false, hne]
      rw [sup_of_le_right (by simp)]
      simp only [add_zero] at hnu ⊢
      refine ⟨hnu, le_self_add, le_rfl, ?_⟩
      simp
      omega
    · simp at hx
  · cases x
    · have hne : lam + single r 1 ≠ lam + 0 := fun h => by
        simpa using congrArg (fun f => f r) h
      simp only [localRule, Bool.false_eq_true, if_false, hne]
      rw [sup_of_le_left (by simp)]
      simp only [add_zero] at hmu ⊢
      refine ⟨hmu, le_rfl, le_self_add, ?_⟩
      simp
    · simp at hx
  · cases x
    · by_cases hrs : r = s
      · subst hrs
        simp only [localRule, Bool.false_eq_true, if_false, if_true, add_tsub_cancel_left,
          mapDomain_single]
        refine ⟨antitone_add_single hmu (r + 1) fun a ha => ?_, le_self_add, le_self_add, ?_⟩
        · have h1 := hmu (Nat.le_of_lt_succ ha)
          have h2 := hlam (Nat.le_add_right r 1)
          simp only [coe_add, Pi.add_apply, single_apply] at h1 h2 ⊢
          split_ifs at h1 ⊢ <;> omega
        · simp
          omega
      · have hne : lam + single r 1 ≠ lam + single s 1 := fun h => by
          simpa [single_apply, hrs] using congrArg (fun f => f r) h
        have hsup : (lam + single r 1) ⊔ (lam + single s 1) =
            lam + single r 1 + single s 1 := by
          ext a
          simp only [sup_apply, coe_add, Pi.add_apply, single_apply]
          split_ifs <;> omega
        simp only [localRule, Bool.false_eq_true, if_false, hne, hsup]
        refine ⟨?_, le_self_add, ?_, ?_⟩
        · intro a b hab
          rw [← hsup]
          simp only [sup_apply]
          exact sup_le_sup (hmu hab) (hnu hab)
        · rw [← hsup]
          exact le_sup_right
        · simp
          omega
    · simp at hx

/-- The indicator of an `X` in a square, as a sum over the columns of the array. -/
theorem ite_hasX_eq_sum {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    (if hasX w i j then 1 else 0) =
      ∑ k : Fin n, if (k : ℕ) = j ∧ (w k : ℕ) = i then 1 else 0 := by
  unfold hasX
  by_cases hj : j < n
  · simp only [hj, dite_true, decide_eq_true_eq]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      simp [Fin.val_ne_of_ne hk]
    · simp
  · simp only [hj, dite_false, Bool.false_eq_true, if_false]
    exact (Finset.sum_eq_zero fun k _ => if_neg (by omega)).symm

/-- Inclusion-exclusion for the numbers of `X`'s to the left of and below the four corners of a
square. -/
theorem card_filter_succ_succ {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    (Finset.univ.filter fun k : Fin n => (k : ℕ) < j + 1 ∧ (w k : ℕ) < i + 1).card +
        (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).card =
      (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i + 1).card +
        (Finset.univ.filter fun k : Fin n => (k : ℕ) < j + 1 ∧ (w k : ℕ) < i).card +
        if hasX w i j then 1 else 0 := by
  simp only [Finset.card_filter, ite_hasX_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> omega

/-- Moving a corner up by one adds at most one `X` to its left and below. -/
theorem card_filter_succ_left_le {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i + 1).card ≤
      (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).card + 1 := by
  calc _ ≤ (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).card +
        (Finset.univ.filter fun k : Fin n => (w k : ℕ) = i).card := by
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro k _
        split_ifs <;> omega
    _ ≤ _ := by
        gcongr
        apply Finset.card_le_one.mpr
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact w.injective (Fin.ext (ha.trans hb.symm))

/-- Moving a corner right by one adds at most one `X` to its left and below. -/
theorem card_filter_succ_right_le {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    (Finset.univ.filter fun k : Fin n => (k : ℕ) < j + 1 ∧ (w k : ℕ) < i).card ≤
      (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).card + 1 := by
  calc _ ≤ (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).card +
        (Finset.univ.filter fun k : Fin n => (k : ℕ) = j).card := by
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro k _
        split_ifs <;> omega
    _ ≤ _ := by
        gcongr
        apply Finset.card_le_one.mpr
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (ha.trans hb.symm)

/-- If the square with lower left corner `(i, j)` holds an `X`, there is no other `X` in its row
or column, so the corners `(i + 1, j)` and `(i, j + 1)` have as many `X`'s to their left and
below as `(i, j)`. -/
theorem card_filter_eq_of_hasX {n : ℕ} {w : Equiv.Perm (Fin n)} {i j : ℕ}
    (h : hasX w i j = true) :
    (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i + 1).card =
        (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).card ∧
      (Finset.univ.filter fun k : Fin n => (k : ℕ) < j + 1 ∧ (w k : ℕ) < i).card =
        (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).card := by
  unfold hasX at h
  split_ifs at h with hj
  simp only [decide_eq_true_eq] at h
  constructor
  · congr 1
    apply Finset.filter_congr
    intro k _
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    have : (w k : ℕ) ≠ i := fun e => by
      have := congrArg Fin.val (w.injective (Fin.ext (e.trans h.symm)))
      simp only at this
      omega
    omega
  · congr 1
    apply Finset.filter_congr
    intro k _
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | h1
    · exact h1
    · obtain rfl : k = ⟨j, hj⟩ := Fin.ext h1
      omega

variable {n : ℕ} {w : Equiv.Perm (Fin n)} {g : ℕ → ℕ → (ℕ →₀ ℕ)}

/-- The invariant of a growth diagram, proved by induction on the corners: every label is a
partition of the number of `X`'s to the left of and below its corner, and contains the labels
of the corners below it and to its left. -/
theorem IsGrowthDiagram.spec (hg : IsGrowthDiagram w g) (i j : ℕ) :
    Antitone (g i j) ∧
      (g i j).degree = (Finset.univ.filter fun k : Fin n => (k : ℕ) < j ∧ (w k : ℕ) < i).card ∧
      (∀ i', i = i' + 1 → g i' j ≤ g i j) ∧ (∀ j', j = j' + 1 → g i j' ≤ g i j) := by
  induction i generalizing j with
  | zero =>
    rw [hg.zero_left]
    refine ⟨fun _ _ _ => le_rfl, by simp, fun i' h => by omega, fun j' _ => ?_⟩
    rw [hg.zero_left]
  | succ i ih =>
    induction j with
    | zero =>
      rw [hg.succ_zero]
      refine ⟨fun _ _ _ => le_rfl, by simp, fun i' h => ?_, fun j' h => by omega⟩
      obtain rfl : i' = i := by omega
      rcases i' with _ | i'
      · rw [hg.zero_left]
      · rw [hg.succ_zero]
    | succ j ihj =>
      obtain ⟨hA, hD, -, -⟩ := ih j
      obtain ⟨hA2, hD2, -, hle2⟩ := ih (j + 1)
      obtain ⟨hA1, hD1, hle1, -⟩ := ihj
      have key := localRule_spec (x := hasX w i j) hA hA1 hA2 (hle1 i rfl) (hle2 j rfl)
        (by rw [hD1, hD]; exact card_filter_succ_left_le w i j)
        (by rw [hD2, hD]; exact card_filter_succ_right_le w i j)
        (fun hx => by rw [hD, hD1, hD2]; exact card_filter_eq_of_hasX hx)
      rw [hg.succ_succ]
      refine ⟨key.1, ?_, fun i' h => ?_, fun j' h => ?_⟩
      · have hdeg := key.2.2.2
        rw [hD, hD1, hD2] at hdeg
        have := card_filter_succ_succ w i j
        omega
      · obtain rfl : i' = i := by omega
        exact key.2.2.1
      · obtain rfl : j' = j := by omega
        exact key.2.1

end

end EnumerativeCombinatorics
