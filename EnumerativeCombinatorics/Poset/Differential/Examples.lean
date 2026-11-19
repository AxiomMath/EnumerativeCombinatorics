/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Differential.Basic
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramCover

/-!
# Examples of differential posets (Example 3.21.2)

The first examples of differential posets from Section 3.21 of Stanley, *Enumerative
Combinatorics* Vol. 1: the product of an `r`-differential and an `s`-differential poset is
`(r + s)`-differential, and Young's lattice is `1`-differential.

Young's lattice `Y = J_f(ℕ × ℕ)` of Example 3.4.4(b) is Mathlib's `YoungDiagram`, ordered by
inclusion of cells; it is order-isomorphic to the finite order ideals of `ℕ × ℕ`. Its locally
finite order structure is in `EnumerativeCombinatorics.Definitions`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section Prod

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- The elements covering `x` in a product: those raising one coordinate by a cover. -/
theorem setOf_prod_covBy (x : α × β) :
    {u | x ⋖ u} = (fun c => (c, x.2)) '' {c | x.1 ⋖ c} ∪ (fun d => (x.1, d)) '' {d | x.2 ⋖ d} := by
  ext ⟨c, d⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.covBy_iff, Prod.mk.injEq]
  aesop

/-- The elements covered by `x` in a product: those lowering one coordinate by a cover. -/
theorem setOf_covBy_prod (x : α × β) :
    {u | u ⋖ x} = (fun c => (c, x.2)) '' {c | c ⋖ x.1} ∪ (fun d => (x.1, d)) '' {d | d ⋖ x.2} := by
  ext ⟨c, d⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.covBy_iff, Prod.mk.injEq]
  aesop

/-- The number of elements covering `x` in a product is the sum over the two coordinates. -/
theorem encard_setOf_prod_covBy (x : α × β) :
    {u | x ⋖ u}.encard = {c | x.1 ⋖ c}.encard + {d | x.2 ⋖ d}.encard := by
  rw [setOf_prod_covBy, Set.encard_union_eq, (Prod.mk_left_injective x.2).encard_image,
    (Prod.mk_right_injective x.1).encard_image]
  rw [Set.disjoint_left]
  rintro _ ⟨c, hc, rfl⟩ ⟨d, -, h⟩
  exact hc.ne (congrArg Prod.fst h)

/-- The number of elements covered by `x` in a product is the sum over the two coordinates. -/
theorem encard_setOf_covBy_prod (x : α × β) :
    {u | u ⋖ x}.encard = {c | c ⋖ x.1}.encard + {d | d ⋖ x.2}.encard := by
  rw [setOf_covBy_prod, Set.encard_union_eq, (Prod.mk_left_injective x.2).encard_image,
    (Prod.mk_right_injective x.1).encard_image]
  rw [Set.disjoint_left]
  rintro _ ⟨c, hc, rfl⟩ ⟨d, -, h⟩
  exact hc.ne (congrArg Prod.fst h).symm

/-- A set made of `p` under `P` and `q` under `Q` has as many elements as the one with the two
conditions swapped, when they are not both true. -/
theorem encard_setOf_or_swap {γ : Type*} (p q : γ) (P Q : Prop) (h : ¬(P ∧ Q)) :
    {u | (u = p ∧ P) ∨ (u = q ∧ Q)}.encard = {u | (u = p ∧ Q) ∨ (u = q ∧ P)}.encard := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

/-- Common lower covers in a product of two elements with the same first coordinate. -/
theorem setOf_covBy_common_prod_of_fst_eq {s t : α × β} (h1 : s.1 = t.1) (h2 : s.2 ≠ t.2) :
    {u | u ⋖ s ∧ u ⋖ t} = (fun e => (s.1, e)) '' {e | e ⋖ s.2 ∧ e ⋖ t.2} := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  dsimp only at h1 h2 ⊢
  subst h1
  ext ⟨e, f⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk_covBy_mk_iff, Prod.mk.injEq]
  aesop (add safe forward CovBy.ne)

/-- Common upper covers in a product of two elements with the same first coordinate. -/
theorem setOf_common_covBy_prod_of_fst_eq {s t : α × β} (h1 : s.1 = t.1) (h2 : s.2 ≠ t.2) :
    {u | s ⋖ u ∧ t ⋖ u} = (fun e => (s.1, e)) '' {e | s.2 ⋖ e ∧ t.2 ⋖ e} := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  dsimp only at h1 h2 ⊢
  subst h1
  ext ⟨e, f⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk_covBy_mk_iff, Prod.mk.injEq]
  aesop (add safe forward CovBy.ne)

/-- Common lower covers in a product of two elements with the same second coordinate. -/
theorem setOf_covBy_common_prod_of_snd_eq {s t : α × β} (h1 : s.1 ≠ t.1) (h2 : s.2 = t.2) :
    {u | u ⋖ s ∧ u ⋖ t} = (fun e => (e, s.2)) '' {e | e ⋖ s.1 ∧ e ⋖ t.1} := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  dsimp only at h1 h2 ⊢
  subst h2
  ext ⟨e, f⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk_covBy_mk_iff, Prod.mk.injEq]
  aesop (add safe forward CovBy.ne)

/-- Common upper covers in a product of two elements with the same second coordinate. -/
theorem setOf_common_covBy_prod_of_snd_eq {s t : α × β} (h1 : s.1 ≠ t.1) (h2 : s.2 = t.2) :
    {u | s ⋖ u ∧ t ⋖ u} = (fun e => (e, s.2)) '' {e | s.1 ⋖ e ∧ t.1 ⋖ e} := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  dsimp only at h1 h2 ⊢
  subst h2
  ext ⟨e, f⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk_covBy_mk_iff, Prod.mk.injEq]
  aesop (add safe forward CovBy.ne)

/-- Common lower covers in a product of two elements differing in both coordinates: `(t₁, s₂)`
when `t₁ ⋖ s₁` and `s₂ ⋖ t₂`, and `(s₁, t₂)` when `s₁ ⋖ t₁` and `t₂ ⋖ s₂`. -/
theorem setOf_covBy_common_prod {s t : α × β} (h1 : s.1 ≠ t.1) (h2 : s.2 ≠ t.2) :
    {u | u ⋖ s ∧ u ⋖ t} = {u | (u = (t.1, s.2) ∧ (t.1 ⋖ s.1 ∧ s.2 ⋖ t.2)) ∨
      (u = (s.1, t.2) ∧ (s.1 ⋖ t.1 ∧ t.2 ⋖ s.2))} := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  dsimp only at h1 h2 ⊢
  ext ⟨e, f⟩
  simp only [Set.mem_ofPred_eq, Prod.mk_covBy_mk_iff, Prod.mk.injEq]
  aesop

/-- Common upper covers in a product of two elements differing in both coordinates: `(t₁, s₂)`
when `s₁ ⋖ t₁` and `t₂ ⋖ s₂`, and `(s₁, t₂)` when `t₁ ⋖ s₁` and `s₂ ⋖ t₂`. -/
theorem setOf_common_covBy_prod {s t : α × β} (h1 : s.1 ≠ t.1) (h2 : s.2 ≠ t.2) :
    {u | s ⋖ u ∧ t ⋖ u} = {u | (u = (t.1, s.2) ∧ (s.1 ⋖ t.1 ∧ t.2 ⋖ s.2)) ∨
      (u = (s.1, t.2) ∧ (t.1 ⋖ s.1 ∧ s.2 ⋖ t.2))} := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  dsimp only at h1 h2 ⊢
  ext ⟨e, f⟩
  simp only [Set.mem_ofPred_eq, Prod.mk_covBy_mk_iff, Prod.mk.injEq]
  aesop

variable [OrderBot α] [LocallyFiniteOrder α] [OrderBot β] [LocallyFiniteOrder β]

/-- In a product of graded locally finite posets with `0̂`, heights add. -/
theorem IsGraded.height_prod (hP : IsGraded α) (hQ : IsGraded β) (x : α × β) :
    Order.height x = Order.height x.1 + Order.height x.2 := by
  obtain ⟨a, b⟩ := x
  have key : Order.height (a, b) = ((posetRank a + posetRank b : ℕ) : ℕ∞) := by
    refine height_eq_of_covBy (fun y : α × β => posetRank y.1 + posetRank y.2) ?_ ?_ ?_
    · simp [posetRank, Order.height_bot]
    · rw [← Set.Iic_prod_Iic]
      exact (Set.finite_Iic a).prod (Set.finite_Iic b)
    · intro y z hyz _
      rcases Prod.covBy_iff.1 hyz with ⟨h, h'⟩ | ⟨h, h'⟩
      · simp only [hP.posetRank_covBy h, h']
        ring
      · simp only [hQ.posetRank_covBy h, h']
        ring
  rw [key, Nat.cast_add, posetRank, posetRank, ENat.natCast_toNat (hP.1 _),
    ENat.natCast_toNat (hQ.1 _)]

/-- A product of graded locally finite posets with `0̂` is graded. -/
theorem IsGraded.prod (hP : IsGraded α) (hQ : IsGraded β) : IsGraded (α × β) := by
  refine ⟨fun x => ?_, fun x y hxy => ?_⟩
  · rw [hP.height_prod hQ]
    exact WithTop.add_ne_top.2 ⟨hP.1 _, hQ.1 _⟩
  · rw [hP.height_prod hQ, hP.height_prod hQ]
    rcases Prod.covBy_iff.1 hxy with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [hP.2 _ _ h, h', add_right_comm]
    · rw [hQ.2 _ _ h, h', add_assoc]

end Prod

/-- Example 3.21.2(1): if `P` is `r`-differential and `Q` is `s`-differential, then `P × Q` is
`(r + s)`-differential. -/
@[enumerative_combinatorics "ex_3_21_2a"]
theorem IsDifferential.prod {α β : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α]
    [PartialOrder β] [OrderBot β] [LocallyFiniteOrder β] [DecidableLE (α × β)] {r s : ℕ}
    (hP : IsDifferential α r) (hQ : IsDifferential β s) : IsDifferential (α × β) (r + s) := by
  refine ⟨hP.pos.trans_le (Nat.le_add_right r s), hP.isGraded.prod hQ.isGraded, fun x => ?_,
    fun x y hxy => ?_⟩
  · rw [encard_setOf_prod_covBy, encard_setOf_covBy_prod, hP.card_up, hQ.card_up]
    push_cast
    ring
  · by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
      rw [setOf_covBy_common_prod_of_fst_eq h1 h2, setOf_common_covBy_prod_of_fst_eq h1 h2,
        (Prod.mk_right_injective x.1).encard_image, (Prod.mk_right_injective x.1).encard_image,
        hQ.card_common _ _ h2]
    by_cases h2 : x.2 = y.2
    · rw [setOf_covBy_common_prod_of_snd_eq h1 h2, setOf_common_covBy_prod_of_snd_eq h1 h2,
        (Prod.mk_left_injective x.2).encard_image, (Prod.mk_left_injective x.2).encard_image,
        hP.card_common _ _ h1]
    rw [setOf_covBy_common_prod h1 h2, setOf_common_covBy_prod h1 h2]
    exact encard_setOf_or_swap _ _ _ _ fun h => h.1.1.lt.asymm h.2.1.lt

/-- Example 3.21.2(2): Young's lattice `Y` is `1`-differential. -/
@[enumerative_combinatorics "ex_3_21_2b"]
theorem isDifferential_youngDiagram : IsDifferential YoungDiagram 1 := by
  have hcov : ∀ μ ν : YoungDiagram, μ ⋖ ν → ν.cells.card = μ.cells.card + 1 :=
    fun μ ν h => (YoungDiagram.covBy_iff_le_card.1 h).2
  have hheight : ∀ μ : YoungDiagram, Order.height μ = μ.cells.card := fun μ =>
    height_eq_of_covBy (fun ν => ν.cells.card) rfl (Set.finite_Iic μ)
      fun a b h _ => hcov a b h
  refine ⟨one_pos, ⟨fun μ => ?_, fun μ ν h => ?_⟩, fun μ => ?_, fun s t hst => ?_⟩
  · rw [hheight]
    exact ENat.natCast_ne_top _
  · rw [hheight, hheight, hcov μ ν h]
    push_cast
    rfl
  · rw [YoungDiagram.encard_setOf_covBy, YoungDiagram.encard_setOf_covBy_left,
      YoungDiagram.encard_addableRows, Nat.cast_one]
  · classical
    have hcard := Finset.card_union_add_card_inter s.cells t.cells
    have key : (s ⊓ t ⋖ s ∧ s ⊓ t ⋖ t) ↔ (s ⋖ s ⊔ t ∧ t ⋖ s ⊔ t) := by
      simp only [YoungDiagram.covBy_iff_le_card, inf_le_left, inf_le_right, le_sup_left,
        le_sup_right, true_and, YoungDiagram.cells_sup, YoungDiagram.cells_inf]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
    have e1 : {u | u ⋖ s ∧ u ⋖ t} = {x | x = s ⊓ t ∧ (s ⊓ t ⋖ s ∧ s ⊓ t ⋖ t)} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hu => ?_, fun ⟨hu, h⟩ => hu ▸ h⟩
      have := (CovBy.inf_eq_of_ne hu.1 hu.2 hst).symm
      exact ⟨this, this ▸ hu⟩
    have e2 : {u | s ⋖ u ∧ t ⋖ u} = {x | x = s ⊔ t ∧ (s ⋖ s ⊔ t ∧ t ⋖ s ⊔ t)} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hu => ?_, fun ⟨hu, h⟩ => hu ▸ h⟩
      have := (CovBy.sup_eq_of_ne hu.1 hu.2 hst).symm
      exact ⟨this, this ▸ hu⟩
    rw [e1, e2, ← key]
    by_cases h : s ⊓ t ⋖ s ∧ s ⊓ t ⋖ t <;> simp [h]

end EnumerativeCombinatorics
