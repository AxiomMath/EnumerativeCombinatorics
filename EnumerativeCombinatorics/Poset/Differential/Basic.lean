/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Poset.Eulerian.ToricH
public import EnumerativeCombinatorics.Poset.Graded

/-!
# Differential posets: definitions and basic API (Section 3.21)

The vocabulary of Section 3.21 of Stanley, *Enumerative Combinatorics* Vol. 1: `r`-differential
posets, the up and down operators `U`, `D` on the space `K̂P = α → K` of all formal linear
combinations of elements of `P`, the pairing `K̂P × KP → K`, the levels `P_n`, the counts `e(t)`,
`κ_ℓ`, `α(0 → n)`, `δ_n`, `α(n → n + k)`, the exponential `e^{ax}` of an element of a
noncommutative `ℚ`-algebra, the action of an operator-valued power series on `K̂P`, the
level-restricted operators `U_i`, `D_i`, and the Hasse diagram `P_{j-1,j}` of two consecutive
levels. All but the pairing and the level-restricted operators are in
`EnumerativeCombinatorics.Definitions`. This file adds those two, coefficient formulas for
`U` and `D`, and basic facts about ranks in a locally finite graded poset with `0̂`.

The book's `KP` (finite combinations) is `α →₀ K` and `K̂P` is `α → K`. The vector
`X̄ = ∑_{t ∈ X} t` is `Set.indicator X 1`; in particular `P̄ = 1`. A Hasse walk is a walk in
Mathlib's `SimpleGraph.hasse α`.

## Main results

* `upOp_apply`: the coefficient of `t` in `U f` is `∑_{s ⋖ t} f s`.
* `posetRank_eq_zero_iff_eq_bot`: an element has rank `0` if and only if it is `0̂`.
* `IsGraded.exists_covBy_of_posetRank_eq_succ`: an element of rank `n + 1` covers an element of
  rank `n`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section Operators

variable (K : Type*) [CommRing K] (α : Type*) [PartialOrder α]

variable {K α}

/-- The pairing `K̂P × KP → K`, `⟨s, t⟩ = δ_{st}` (p. 382): `⟨∑ aₜ t, ∑ bₜ t⟩ = ∑ aₜ bₜ`. -/
@[enumerative_combinatorics "def_3_21_p382_pairing"]
noncomputable def pairing (f : α → K) (g : α →₀ K) : K := g.sum fun t c => f t * c

end Operators

section Levels

variable (K : Type*) [CommRing K] (α : Type*) [PartialOrder α]

/-- `Uᵢ : K Pᵢ → K Pᵢ₊₁`, the restriction of `U` to the level `Pᵢ` (p. 389). -/
@[enumerative_combinatorics "def_3_21_p389_level_up"]
noncomputable def levelUp (i : ℕ) : (rankLevel α i → K) →ₗ[K] (rankLevel α (i + 1) → K) :=
  LinearMap.funLeft K K (Subtype.val : rankLevel α (i + 1) → α) ∘ₗ upOp K α ∘ₗ
    Function.ExtendByZero.linearMap K (Subtype.val : rankLevel α i → α)

/-- `Dᵢ₊₁ : K Pᵢ₊₁ → K Pᵢ`, the restriction of `D` to the level `Pᵢ₊₁` (p. 389). -/
@[enumerative_combinatorics "def_3_21_p389_level_down"]
noncomputable def levelDown (i : ℕ) : (rankLevel α (i + 1) → K) →ₗ[K] (rankLevel α i → K) :=
  LinearMap.funLeft K K (Subtype.val : rankLevel α i → α) ∘ₗ downOp K α ∘ₗ
    Function.ExtendByZero.linearMap K (Subtype.val : rankLevel α (i + 1) → α)

end Levels

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

section Operators

variable {K : Type*} [CommRing K] {α : Type*} [PartialOrder α]

/-- The coefficient of `t` in `U f` is `∑_{s ⋖ t} f s` when `t` covers finitely many elements. -/
theorem upOp_apply_of_finite (f : α → K) {t : α} (h : {s : α | s ⋖ t}.Finite) :
    upOp K α f t = ∑ s ∈ h.toFinset, f s := by
  simp [upOp, dif_pos h]

/-- The coefficient of `t` in `D f` is `∑_{u ⋗ t} f u` when `t` is covered by finitely many
elements. -/
theorem downOp_apply_of_finite (f : α → K) {t : α} (h : {u : α | t ⋖ u}.Finite) :
    downOp K α f t = ∑ u ∈ h.toFinset, f u := by
  simp [downOp, dif_pos h]

variable [OrderBot α] [LocallyFiniteOrder α]

/-- In a locally finite poset with `0̂`, every element covers finitely many elements. -/
theorem finite_setOf_covBy_left (t : α) : {s : α | s ⋖ t}.Finite :=
  (Set.finite_Iic t).subset fun _ hs => hs.le

/-- The coefficient of `t` in `U f` is `∑_{s ⋖ t} f s`. -/
theorem upOp_apply (f : α → K) (t : α) :
    upOp K α f t = ∑ s ∈ (finite_setOf_covBy_left t).toFinset, f s :=
  upOp_apply_of_finite f _

end Operators

section Rank

variable {α : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α]

/-- In a locally finite poset with `0̂`, every element has finite height. -/
theorem height_ne_top_of_locallyFiniteOrder (t : α) : Order.height t ≠ ⊤ := by
  have := (Set.finite_Iic t).fintype
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card (Set.Iic t)))
    (Order.height_le fun p hp => ?_)
  let q : LTSeries (Set.Iic t) :=
    ⟨p.length, fun i => ⟨p i, (p.monotone (Fin.le_last i)).trans hp.le⟩, p.step⟩
  exact_mod_cast q.length_lt_card.le

/-- In a locally finite poset with `0̂`, an element has rank `0` if and only if it is `0̂`. -/
theorem posetRank_eq_zero_iff_eq_bot {t : α} : posetRank t = 0 ↔ t = ⊥ := by
  refine ⟨fun h => ?_, fun h => h ▸ posetRank_bot⟩
  rcases ENat.toNat_eq_zero.1 h with h | h
  · exact (Order.height_eq_zero.1 h).eq_bot
  · exact absurd h (height_ne_top_of_locallyFiniteOrder t)

/-- In a locally finite poset with `0̂`, every element other than `0̂` covers some element. -/
theorem exists_covBy_of_ne_bot {t : α} (ht : t ≠ ⊥) : ∃ s, s ⋖ t :=
  (exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 ht)).imp fun _ h => h.2

/-- In a locally finite graded poset with `0̂`, an element of rank `n + 1` covers some element of
rank `n`. -/
theorem IsGraded.exists_covBy_of_posetRank_eq_succ (hgr : IsGraded α) {t : α} {n : ℕ}
    (ht : posetRank t = n + 1) : ∃ s, s ⋖ t ∧ posetRank s = n := by
  obtain ⟨s, hs⟩ := exists_covBy_of_ne_bot (t := t) fun h => by simp [h] at ht
  exact ⟨s, hs, by have := hgr.posetRank_covBy hs; omega⟩

end Rank

end EnumerativeCombinatorics
