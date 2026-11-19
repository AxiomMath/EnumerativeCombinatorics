/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Basic
public import EnumerativeCombinatorics.YoungTableau.SkewTableau
public import EnumerativeCombinatorics.Counting.CompositionSubset
public import EnumerativeCombinatorics.Permutation.CompatibleFunction
public import EnumerativeCombinatorics.PPartition.GeneratingFunction

/-!
# Reverse compatible functions and reverse `(P, ω)`-partitions

A function `f : [n] → C` into a chain is reverse `π`-compatible exactly when `toDual ∘ f` is
`π`-compatible in the sense of Chapter 1, so every `f` is reverse compatible with a unique
permutation. The reverse `π`-compatible functions `[n] → ℕ`, read along `π`, are the index
sequences of the fundamental quasisymmetric function `L_{co(π)}`, which gives
`∑_{f ∈ S^r_π} x^f = L_{co(π)}` (Lemma 7.19.3). The fundamental theorem of reverse
`(P, ω)`-partitions (Theorem 7.19.4) splits the reverse `(P, ω)`-partitions over the
Jordan–Hölder set, and summing gives `K_{P,ω} = ∑_{π ∈ 𝓛(P,ω)} L_{co(π)}` (Corollary 7.19.5).

## Main results

* `EnumerativeCombinatorics.isReverseCompatible_iff_isCompatible_toDual`: reverse
  compatibility as compatibility of `toDual ∘ f`.
* `EnumerativeCombinatorics.isReverseCompatible_iff_comp`: reverse `π`-compatibility read
  along `π`, the index condition of `L_{co(π)}`.
* `EnumerativeCombinatorics.antitone_and_iff_existsUnique_isCompatible`: Lemma 3.15.3 for
  functions into an arbitrary chain.
* `EnumerativeCombinatorics.natCard_funContent_eq`: the coefficients of `∑_{f ∈ A} x^f`.

## Implementation notes

Lemma 3.15.3 extends to functions into an arbitrary chain by replacing each value with its
rank among the values, and Theorem 7.19.4 is that extension applied to `toDual ∘ σ`, which
turns the order-reversing conditions of a `(P, ω)`-partition into the order-preserving
conditions of a reverse one.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

noncomputable section

section

/-! ### The content `x^f` -/

/-- `x^{f ∘ e} = x^f` for a bijection `e`. -/
theorem funContent_comp_equiv {X Y : Type*} [Fintype X] [Fintype Y] (f : Y → ℕ) (e : X ≃ Y) :
    funContent (f ∘ e) = funContent f := by
  simpa [funContent] using Equiv.sum_comp e (fun y => Finsupp.single (f y) 1)

/-- Every value of `f` occurs in the support of `x^f`. -/
theorem mem_support_funContent {X : Type*} [Fintype X] (f : X → ℕ) (t : X) :
    f t ∈ (funContent f).support := by
  rw [Finsupp.mem_support_iff, funContent, Finsupp.finsetSum_apply]
  exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t, Finset.mem_univ t, by simp⟩).ne'

/-- There are finitely many `f : X → ℕ` with a given content `x^f = x^d`. -/
theorem finite_setOf_funContent_eq {X : Type*} [Fintype X] (d : ℕ →₀ ℕ) :
    {f : X → ℕ | funContent f = d}.Finite := by
  classical
  refine Set.Finite.of_finite_image (f := fun f t => f t) ?_ (fun _ _ _ _ h => h)
  refine (Set.Finite.pi' (t := fun _ : X => (d.support : Set ℕ)) fun _ => d.support.finite_toSet)
    |>.subset ?_
  rintro _ ⟨f, hf, rfl⟩ t
  exact hf ▸ mem_support_funContent f t

/-- The coefficient `[x^d] ∑_{f ∈ A} x^f`, as the size of a finset. -/
theorem natCard_funContent_eq {X : Type*} [Fintype X] (A : Set (X → ℕ)) (d : ℕ →₀ ℕ)
    [DecidablePred (· ∈ A)] :
    Nat.card {f : X → ℕ // f ∈ A ∧ funContent f = d} =
      ((finite_setOf_funContent_eq d).toFinset.filter (· ∈ A)).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f => ?_)
  simp [and_comm]

/-! ### Reverse compatible functions -/

/-- `f` is reverse `π`-compatible if and only if `toDual ∘ f` is `π`-compatible. -/
theorem isReverseCompatible_iff_isCompatible_toDual {n : ℕ} {β : Type*} [LinearOrder β]
    (π : Equiv.Perm (Fin n)) (f : Fin n → β) :
    IsReverseCompatible π f ↔ IsCompatible π (OrderDual.toDual ∘ f) :=
  Iff.rfl

/-- A function on `Fin n` is monotone if and only if it is monotone on adjacent positions. -/
theorem monotone_iff_adjacent {n : ℕ} {β : Type*} [Preorder β] (g : Fin n → β) :
    Monotone g ↔ ∀ a b : Fin n, b.val = a.val + 1 → g a ≤ g b := by
  cases n with
  | zero => exact iff_of_true (fun a => a.elim0) fun a => a.elim0
  | succ n =>
    rw [Fin.monotone_iff_le_succ, forall_adjacent_iff (P := fun a b => g a ≤ g b)]

/-- `f` is reverse `π`-compatible if and only if `f ∘ π` is monotone and strictly increases at
the descents of `π`. -/
theorem isReverseCompatible_iff_comp {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin n → ℕ) :
    IsReverseCompatible π f ↔ Monotone (f ∘ π) ∧
      ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet (descentComp π) →
        (f ∘ π) a < (f ∘ π) b := by
  rw [monotone_iff_adjacent, partialSumSet_descentComp, IsReverseCompatible]
  refine and_congr Iff.rfl (forall₂_congr fun a b => forall_congr' fun hab => ?_)
  rw [succ_mem_descentSet_iff _ hab]
  rfl

/-! ### Reverse `(P, ω)`-partitions -/

section ReversePOmega

variable (R : Type*) [CommRing R] {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
  [DecidableLE α] {p : ℕ}

omit [DecidableEq α] in
/-- Lemma 3.15.3 for functions into an arbitrary chain `β`: `g` is order-reversing, strictly at
the descents of `ω`, if and only if `g ∘ ω⁻¹` is `w`-compatible for a unique `w ∈ 𝓛(P, ω)`.
It follows from the case `β = ℕ`, `isPOmegaPartition_iff_existsUnique_mem_compatSet`, applied to
the rank function `a ↦ #{b | g b < g a}`, which compares elements as `g` does. -/
theorem antitone_and_iff_existsUnique_isCompatible {β : Type*} [LinearOrder β] (ω : α ≃ Fin p)
    (g : α → β) :
    (Antitone g ∧ ∀ s t, s < t → ω t < ω s → g t < g s) ↔
      ∃! w, w ∈ jordanHolderSet ω ∧ IsCompatible w (g ∘ ω.symm) := by
  set h : α → ℕ := fun a => #{b | g b < g a}
  have hlt : ∀ a b, h a < h b ↔ g a < g b := by
    intro a b
    refine ⟨fun hab => not_le.1 fun hba => hab.not_ge (Finset.card_le_card fun c hc => ?_),
      fun hab => Finset.card_lt_card ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.trans_le hba
    · refine Finset.ssubset_iff_of_subset (fun c hc => ?_) |>.2 ⟨a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hc.trans hab
      · simpa using hab
      · simp
  have hle : ∀ a b, h a ≤ h b ↔ g a ≤ g b := fun a b => by rw [← not_lt, ← not_lt, hlt]
  have key : (Antitone g ∧ ∀ s t, s < t → ω t < ω s → g t < g s) ↔ IsPOmegaPartition ω h := by
    simp only [IsPOmegaPartition, Antitone, hle, hlt]
  rw [key, isPOmegaPartition_iff_existsUnique_mem_compatSet]
  simp only [compatSet, Set.mem_ofPred_eq, IsCompatible, Function.comp_apply, hle, hlt]

end ReversePOmega

end

end

end EnumerativeCombinatorics
