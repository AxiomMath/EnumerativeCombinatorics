/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Differential.Basic

/-!
# Differential posets: counting saturated chains with `U` and `D` (Section 3.21)

The coefficients of `Uᵏ` and `Dᵏ` applied to the indicator of a set count saturated chains
`c 0 ⋖ c 1 ⋖ ⋯ ⋖ c k`: chains ending at `t` that start in the set for `U`, and chains starting
at `t` that end in the set for `D`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {α : Type*} [PartialOrder α]

section Up

/-- The chains `c 0 ⋖ ⋯ ⋖ c (k + 1) = t` with `P (c 0)`, sorted by their element `c k`, are the
chains `c 0 ⋖ ⋯ ⋖ c k = s` with `P (c 0)` over the lower covers `s` of `t`. -/
def chainUpFiberEquiv (P : α → Prop) (k : ℕ) {t : α} (hs : {s : α | s ⋖ t}.Finite)
    (s : hs.toFinset) :
    {c : {c : Fin (k + 2) → α // P (c 0) ∧ c (Fin.last (k + 1)) = t ∧
        ∀ i : Fin (k + 1), c i.castSucc ⋖ c i.succ} //
      (⟨c.1 (Fin.last k).castSucc, by
        simpa [← c.2.2.1] using c.2.2.2 (Fin.last k)⟩ : hs.toFinset) = s} ≃
      {c : Fin (k + 1) → α // P (c 0) ∧ c (Fin.last k) = s ∧
        ∀ i : Fin k, c i.castSucc ⋖ c i.succ} where
  toFun c := ⟨Fin.init c.1.1, c.1.2.1, congrArg Subtype.val c.2, fun i => by
      have := c.1.2.2.2 i.castSucc
      rw [Fin.succ_castSucc] at this
      exact this⟩
  invFun c := ⟨⟨Fin.snoc c.1 t, by
      refine ⟨?_, Fin.snoc_last _ _, fun i => ?_⟩
      · rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc]
        exact c.2.1
      · induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, c.2.2.1]
          exact hs.mem_toFinset.1 s.2
        | cast j =>
          rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact c.2.2.2 j⟩,
    Subtype.ext (by
      change Fin.snoc (α := fun _ => α) c.1 t (Fin.last k).castSucc = s
      rw [Fin.snoc_castSucc]
      exact c.2.2.1)⟩
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    change Fin.snoc (α := fun _ => α) (Fin.init c.1.1) t = c.1.1
    conv_rhs => rw [← Fin.snoc_init_self c.1.1, c.1.2.2.1]
  right_inv c := by
    apply Subtype.ext
    exact Fin.init_snoc (α := fun _ => α) _ _

/-- Splitting off the last step: the chains of `k + 1` covers ending at `t` with `P (c 0)` are
finite, and their number is the sum over the lower covers `s` of `t` of the counts ending at
`s`. -/
theorem finite_and_card_chainUp (P : α → Prop) (k : ℕ) {t : α}
    (hs : {s : α | s ⋖ t}.Finite)
    (hfin : ∀ s : α, Finite {c : Fin (k + 1) → α // P (c 0) ∧ c (Fin.last k) = s ∧
        ∀ i : Fin k, c i.castSucc ⋖ c i.succ}) :
    Finite {c : Fin (k + 2) → α // P (c 0) ∧ c (Fin.last (k + 1)) = t ∧
        ∀ i : Fin (k + 1), c i.castSucc ⋖ c i.succ} ∧
      Nat.card {c : Fin (k + 2) → α // P (c 0) ∧ c (Fin.last (k + 1)) = t ∧
          ∀ i : Fin (k + 1), c i.castSucc ⋖ c i.succ} =
        ∑ s ∈ hs.toFinset, Nat.card {c : Fin (k + 1) → α // P (c 0) ∧ c (Fin.last k) = s ∧
          ∀ i : Fin k, c i.castSucc ⋖ c i.succ} := by
  set f := fun c : {c : Fin (k + 2) → α // P (c 0) ∧ c (Fin.last (k + 1)) = t ∧
      ∀ i : Fin (k + 1), c i.castSucc ⋖ c i.succ} =>
    (⟨c.1 (Fin.last k).castSucc, by
      simpa [← c.2.2.1] using c.2.2.2 (Fin.last k)⟩ : hs.toFinset)
  have e := (Equiv.sigmaFiberEquiv f).symm
  have : ∀ s, Finite {c // f c = s} := fun s =>
    Finite.of_equiv _ (chainUpFiberEquiv P k hs s).symm
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort hs.toFinset]
  exact Finset.sum_congr rfl fun s _ => Nat.card_congr (chainUpFiberEquiv P k hs s)

/-- The one-element chains `c 0 = t` with `P (c 0)`: a subsingleton, with one element iff
`P t`. -/
theorem finite_and_card_chain_zero (P : α → Prop) [DecidablePred P] (t : α) :
    Finite {c : Fin 1 → α // P (c 0) ∧ c (Fin.last 0) = t ∧
        ∀ i : Fin 0, c i.castSucc ⋖ c i.succ} ∧
      Nat.card {c : Fin 1 → α // P (c 0) ∧ c (Fin.last 0) = t ∧
          ∀ i : Fin 0, c i.castSucc ⋖ c i.succ} = if P t then 1 else 0 := by
  have hsub : Subsingleton {c : Fin 1 → α // P (c 0) ∧ c (Fin.last 0) = t ∧
      ∀ i : Fin 0, c i.castSucc ⋖ c i.succ} :=
    ⟨fun c d => Subtype.ext <| funext fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact c.2.2.1.trans d.2.2.1.symm⟩
  refine ⟨Finite.of_subsingleton, ?_⟩
  split_ifs with hP
  · exact Nat.card_eq_one_iff_unique.2 ⟨hsub, ⟨⟨fun _ => t, hP, rfl, fun i => i.elim0⟩⟩⟩
  · have : IsEmpty {c : Fin 1 → α // P (c 0) ∧ c (Fin.last 0) = t ∧
        ∀ i : Fin 0, c i.castSucc ⋖ c i.succ} :=
      ⟨fun c => hP (c.2.2.1 ▸ c.2.1)⟩
    exact Nat.card_of_isEmpty

variable [OrderBot α] [LocallyFiniteOrder α] {K : Type*} [CommRing K]

/-- The coefficient of `t` in `Uᵏ` applied to the indicator of `P` is the number of saturated
chains `c 0 ⋖ ⋯ ⋖ c k = t` with `P (c 0)` (and there are finitely many). -/
theorem finite_and_upOp_pow_ite_apply (P : α → Prop) [DecidablePred P] (k : ℕ) (t : α) :
    Finite {c : Fin (k + 1) → α // P (c 0) ∧ c (Fin.last k) = t ∧
        ∀ i : Fin k, c i.castSucc ⋖ c i.succ} ∧
      ((upOp K α) ^ k) (fun s => if P s then 1 else 0) t =
        (Nat.card {c : Fin (k + 1) → α // P (c 0) ∧ c (Fin.last k) = t ∧
          ∀ i : Fin k, c i.castSucc ⋖ c i.succ} : K) := by
  induction k generalizing t with
  | zero =>
    obtain ⟨hf, hc⟩ := finite_and_card_chain_zero P t
    refine ⟨hf, ?_⟩
    rw [hc, pow_zero, Module.End.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    obtain ⟨hf, hc⟩ := finite_and_card_chainUp P k (finite_setOf_covBy_left t)
      fun s => (ih s).1
    refine ⟨hf, ?_⟩
    rw [hc, pow_succ', Module.End.mul_apply, upOp_apply, Nat.cast_sum]
    exact Finset.sum_congr rfl fun s _ => (ih s).2

/-- The coefficient of `t` in `Uᵏ` applied to the indicator of `P` is the number of saturated
chains `c 0 ⋖ ⋯ ⋖ c k = t` with `P (c 0)`. -/
theorem upOp_pow_ite_apply (P : α → Prop) [DecidablePred P] (k : ℕ) (t : α) :
    ((upOp K α) ^ k) (fun s => if P s then 1 else 0) t =
      (Nat.card {c : Fin (k + 1) → α // P (c 0) ∧ c (Fin.last k) = t ∧
        ∀ i : Fin k, c i.castSucc ⋖ c i.succ} : K) :=
  (finite_and_upOp_pow_ite_apply P k t).2

end Up

section Down

/-- The chains `s = c 0 ⋖ ⋯ ⋖ c (k + 1)` with `P (c (k + 1))`, sorted by their element `c 1`,
are the chains `u = c 0 ⋖ ⋯ ⋖ c k` with `P (c k)` over the upper covers `u` of `s`. -/
def chainDownFiberEquiv (P : α → Prop) (k : ℕ) {s : α} (hs : {u : α | s ⋖ u}.Finite)
    (u : hs.toFinset) :
    {c : {c : Fin (k + 2) → α // c 0 = s ∧ P (c (Fin.last (k + 1))) ∧
        ∀ i : Fin (k + 1), c i.castSucc ⋖ c i.succ} //
      (⟨c.1 (0 : Fin (k + 1)).succ, hs.mem_toFinset.2 (by
        have := c.2.2.2 0
        rwa [Fin.castSucc_zero, c.2.1] at this)⟩ : hs.toFinset) = u} ≃
      {c : Fin (k + 1) → α // c 0 = u ∧ P (c (Fin.last k)) ∧
        ∀ i : Fin k, c i.castSucc ⋖ c i.succ} where
  toFun c := ⟨Fin.tail c.1.1, congrArg Subtype.val c.2, by
      change P (c.1.1 (Fin.last k).succ)
      rw [Fin.succ_last]
      exact c.1.2.2.1, fun i => by
      have := c.1.2.2.2 i.succ
      rw [← Fin.succ_castSucc] at this
      exact this⟩
  invFun c := ⟨⟨Fin.cons s c.1, by
      refine ⟨Fin.cons_zero _ _, ?_, fun i => ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ]
        exact c.2.2.1
      · induction i using Fin.cases with
        | zero =>
          rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, c.2.1]
          exact hs.mem_toFinset.1 u.2
        | succ j =>
          rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
          exact c.2.2.2 j⟩,
    Subtype.ext (by
      change Fin.cons (α := fun _ => α) s c.1 (0 : Fin (k + 1)).succ = u
      rw [Fin.cons_succ]
      exact c.2.1)⟩
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    change Fin.cons (α := fun _ => α) s (Fin.tail c.1.1) = c.1.1
    conv_rhs => rw [← Fin.cons_self_tail c.1.1, c.1.2.1]
  right_inv c := by
    apply Subtype.ext
    exact Fin.tail_cons (α := fun _ => α) s c.1

/-- Splitting off the first step: the chains of `k + 1` covers starting at `s` with `P` at the
end are finite, and their number is the sum over the upper covers `u` of `s` of the counts
starting at `u`. -/
theorem finite_and_card_chainDown (P : α → Prop) (k : ℕ) {s : α}
    (hs : {u : α | s ⋖ u}.Finite)
    (hfin : ∀ u : α, Finite {c : Fin (k + 1) → α // c 0 = u ∧ P (c (Fin.last k)) ∧
        ∀ i : Fin k, c i.castSucc ⋖ c i.succ}) :
    Finite {c : Fin (k + 2) → α // c 0 = s ∧ P (c (Fin.last (k + 1))) ∧
        ∀ i : Fin (k + 1), c i.castSucc ⋖ c i.succ} ∧
      Nat.card {c : Fin (k + 2) → α // c 0 = s ∧ P (c (Fin.last (k + 1))) ∧
          ∀ i : Fin (k + 1), c i.castSucc ⋖ c i.succ} =
        ∑ u ∈ hs.toFinset, Nat.card {c : Fin (k + 1) → α // c 0 = u ∧ P (c (Fin.last k)) ∧
          ∀ i : Fin k, c i.castSucc ⋖ c i.succ} := by
  set f := fun c : {c : Fin (k + 2) → α // c 0 = s ∧ P (c (Fin.last (k + 1))) ∧
      ∀ i : Fin (k + 1), c i.castSucc ⋖ c i.succ} =>
    (⟨c.1 (0 : Fin (k + 1)).succ, hs.mem_toFinset.2 (by
        have := c.2.2.2 0
        rwa [Fin.castSucc_zero, c.2.1] at this)⟩ : hs.toFinset)
  have e := (Equiv.sigmaFiberEquiv f).symm
  have : ∀ u, Finite {c // f c = u} := fun u =>
    Finite.of_equiv _ (chainDownFiberEquiv P k hs u).symm
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort hs.toFinset]
  exact Finset.sum_congr rfl fun u _ => Nat.card_congr (chainDownFiberEquiv P k hs u)

variable {K : Type*} [CommRing K]

/-- If every element has finitely many upper covers, the coefficient of `s` in `Dᵏ` applied to
the indicator of `P` is the number of saturated chains `s = c 0 ⋖ ⋯ ⋖ c k` with `P (c k)` (and
there are finitely many). -/
theorem finite_and_downOp_pow_ite_apply (hfin : ∀ t : α, {u | t ⋖ u}.Finite) (P : α → Prop)
    [DecidablePred P] (k : ℕ) (s : α) :
    Finite {c : Fin (k + 1) → α // c 0 = s ∧ P (c (Fin.last k)) ∧
        ∀ i : Fin k, c i.castSucc ⋖ c i.succ} ∧
      ((downOp K α) ^ k) (fun u => if P u then 1 else 0) s =
        (Nat.card {c : Fin (k + 1) → α // c 0 = s ∧ P (c (Fin.last k)) ∧
          ∀ i : Fin k, c i.castSucc ⋖ c i.succ} : K) := by
  induction k generalizing s with
  | zero =>
    have e : {c : Fin 1 → α // c 0 = s ∧ P (c (Fin.last 0)) ∧
        ∀ i : Fin 0, c i.castSucc ⋖ c i.succ} ≃
        {c : Fin 1 → α // P (c 0) ∧ c (Fin.last 0) = s ∧
          ∀ i : Fin 0, c i.castSucc ⋖ c i.succ} :=
      Equiv.subtypeEquivRight fun c => ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩,
        fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
    obtain ⟨hf, hc⟩ := finite_and_card_chain_zero P s
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, hc, pow_zero, Module.End.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    obtain ⟨hf, hc⟩ := finite_and_card_chainDown P k (hfin s) fun u => (ih u).1
    refine ⟨hf, ?_⟩
    rw [hc, pow_succ', Module.End.mul_apply, downOp_apply_of_finite _ (hfin s), Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ => (ih u).2

/-- If every element has finitely many upper covers, the coefficient of `s` in `Dᵏ` applied to
the indicator of `P` is the number of saturated chains `s = c 0 ⋖ ⋯ ⋖ c k` with `P (c k)`. -/
theorem downOp_pow_ite_apply (hfin : ∀ t : α, {u | t ⋖ u}.Finite) (P : α → Prop)
    [DecidablePred P] (k : ℕ) (s : α) :
    ((downOp K α) ^ k) (fun u => if P u then 1 else 0) s =
      (Nat.card {c : Fin (k + 1) → α // c 0 = s ∧ P (c (Fin.last k)) ∧
        ∀ i : Fin k, c i.castSucc ⋖ c i.succ} : K) :=
  (finite_and_downOp_pow_ite_apply hfin P k s).2

end Down

/-- In a graded poset with `0̂`, a saturated chain `0̂ = c 0 ⋖ ⋯ ⋖ c k` ends at rank `k`. -/
theorem IsGraded.posetRank_last_of_chain [OrderBot α] [LocallyFiniteOrder α] (hgr : IsGraded α)
    {k : ℕ} (c : Fin (k + 1) → α) (h0 : c 0 = ⊥) (hc : ∀ i : Fin k, c i.castSucc ⋖ c i.succ) :
    posetRank (c (Fin.last k)) = k := by
  induction k with
  | zero => rw [show Fin.last 0 = 0 from rfl, h0, posetRank_bot]
  | succ k ih =>
    have := hgr.posetRank_covBy (hc (Fin.last k))
    rw [Fin.succ_last] at this
    rw [this]
    exact congrArg (· + 1) (ih (Fin.init c) h0 fun i => by
      have := hc i.castSucc
      rw [Fin.succ_castSucc] at this
      exact this)

end EnumerativeCombinatorics
