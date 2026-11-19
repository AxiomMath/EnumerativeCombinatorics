/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Counting.SetPartition
public import EnumerativeCombinatorics.ExponentialFormula.KerPartition
public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Sym.Card

/-!
# The Twelvefold Way (Section 1.9)

Functions `f : N → X` between finite sets, counted up to three notions of equivalence: with the
balls `N` indistinguishable (`f ∘ u = g`), with the boxes `X` indistinguishable (`v ∘ f = g`), or
both (`v ∘ f ∘ u = g`), for bijections `u` of `N` and `v` of `X`. The number of inequivalent
functions is the cardinality of the quotient; the number of inequivalent injective (surjective)
functions is the number of classes all of whose elements are injective (surjective).

Entries 1 and 2 are Mathlib's `Fintype.card_fun` and `Fintype.card_embedding_eq`; entry 3 is
`EnumerativeCombinatorics.card_surjective`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {N X : Type*}

/-- The three notions of equivalence are equivalence relations. -/
@[enumerative_combinatorics "lem_1_9_p81_compatible"]
theorem equivalence_ballsEquiv_boxesEquiv_bothEquiv :
    Equivalence (BallsEquiv (N := N) (X := X)) ∧ Equivalence (BoxesEquiv (N := N) (X := X)) ∧
      Equivalence (BothEquiv (N := N) (X := X)) := by
  refine ⟨⟨fun _ => ⟨1, fun _ => rfl⟩, ?_, ?_⟩, ⟨fun _ => ⟨1, fun _ => rfl⟩, ?_, ?_⟩,
    ⟨fun _ => ⟨1, 1, fun _ => rfl⟩, ?_, ?_⟩⟩
  · rintro f g ⟨u, hu⟩
    exact ⟨u⁻¹, fun a => by simp [← hu]⟩
  · rintro f g h ⟨u, hu⟩ ⟨w, hw⟩
    exact ⟨u * w, fun a => by rw [Equiv.Perm.mul_apply, hu, hw]⟩
  · rintro f g ⟨v, hv⟩
    exact ⟨v⁻¹, fun a => by simp [← hv]⟩
  · rintro f g h ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨w * v, fun a => by rw [Equiv.Perm.mul_apply, hv, hw]⟩
  · rintro f g ⟨u, v, huv⟩
    exact ⟨u⁻¹, v⁻¹, fun a => by simp [← huv]⟩
  · rintro f g h ⟨u, v, huv⟩ ⟨w, v', hw⟩
    exact ⟨u * w, v' * v, fun a => by simp only [Equiv.Perm.mul_apply, huv, hw]⟩

/-- Injectivity is preserved by `BothEquiv`. -/
@[enumerative_combinatorics "lem_1_9_p81_injective_compatible"]
theorem BothEquiv.injective_iff {f g : N → X} (h : BothEquiv f g) :
    Function.Injective f ↔ Function.Injective g := by
  have key : ∀ {f g : N → X}, BothEquiv f g → Function.Injective f → Function.Injective g := by
    rintro f g ⟨u, v, huv⟩ hf a b hab
    rw [← huv, ← huv] at hab
    exact u.injective (hf (v.injective hab))
  exact ⟨key h, key (equivalence_ballsEquiv_boxesEquiv_bothEquiv.2.2.symm h)⟩

/-- Surjectivity is preserved by `BothEquiv`. -/
@[enumerative_combinatorics "lem_1_9_p81_surjective_compatible"]
theorem BothEquiv.surjective_iff {f g : N → X} (h : BothEquiv f g) :
    Function.Surjective f ↔ Function.Surjective g := by
  have key : ∀ {f g : N → X}, BothEquiv f g → Function.Surjective f → Function.Surjective g := by
    rintro f g ⟨u, v, huv⟩ hf x
    obtain ⟨a, ha⟩ := hf (v⁻¹ x)
    exact ⟨u⁻¹ a, by simp [← huv, ha]⟩
  exact ⟨key h, key (equivalence_ballsEquiv_boxesEquiv_bothEquiv.2.2.symm h)⟩

variable [Fintype N] [Fintype X]

/-! ### Balls indistinguishable (entries 4-6) -/

omit [Fintype X] in
/-- Two functions on a finite type with the same multiset of values differ by a permutation of
the domain. -/
theorem exists_perm_comp_eq_of_map_univ_eq {β : Type*} {p q : N → β}
    (h : Multiset.map p univ.val = Multiset.map q univ.val) :
    ∃ σ : Equiv.Perm N, ∀ a, p (σ a) = q a := by
  classical
  have key : ∀ c, Fintype.card {a // q a = c} = Fintype.card {a // p a = c} := by
    intro c
    have := congrArg (Multiset.count c) h
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using this.symm
  exact ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (key c)),
    Equiv.ofFiberEquiv_map _⟩

omit [Fintype X] in
/-- With `N` indistinguishable, `f` and `g` are equivalent if and only if they put the same number
of balls in each box: the multisets `{f a : a ∈ N}` and `{g a : a ∈ N}` agree. -/
@[enumerative_combinatorics "lem_1_9_p87_balls_equiv_iff"]
theorem ballsEquiv_iff {f g : N → X} :
    BallsEquiv f g ↔ Multiset.map f univ.val = Multiset.map g univ.val := by
  constructor
  · rintro ⟨u, hu⟩
    rw [show g = f ∘ u from funext fun a => (hu a).symm, ← Multiset.map_map]
    congr 1
    simp
  · exact exists_perm_comp_eq_of_map_univ_eq

omit [Fintype X] in
/-- Classes of functions `N → X` up to permutations of `N` correspond to multisets of size `#N`
on `X`, the class of `f` going to the multiset of its values. -/
theorem exists_quotBallsEquiv_equiv_sym :
    ∃ e : Quot (BallsEquiv (N := N) (X := X)) ≃ Sym X (Fintype.card N),
      ∀ f, (e (Quot.mk _ f) : Multiset X) = Multiset.map f univ.val := by
  let φ : Quot (BallsEquiv (N := N) (X := X)) → Sym X (Fintype.card N) :=
    Quot.lift (fun f => ⟨Multiset.map f univ.val, by simp⟩) fun _ _ h =>
      Subtype.ext (ballsEquiv_iff.1 h)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨f⟩ ⟨g⟩ h
      exact Quot.sound (ballsEquiv_iff.2 (congrArg Subtype.val h))
    · rintro ⟨s, hs⟩
      obtain ⟨l, rfl⟩ := Quot.exists_rep s
      have hl : l.length = Fintype.card N := by simpa using hs
      let e : N ≃ Fin l.length := (Fintype.equivFin N).trans (finCongr hl.symm)
      refine ⟨Quot.mk _ (l.get ∘ e), Subtype.ext ?_⟩
      change Multiset.map (l.get ∘ e) univ.val = (l : Multiset X)
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_get]
  exact ⟨Equiv.ofBijective φ hφ, fun _ => rfl⟩

omit [Fintype N] [Fintype X] in
/-- If `P f ↔ Q (e ⟦f⟧)`, the classes all of whose members satisfy `P` are counted by
`{y // Q y}`. -/
theorem card_subtype_quotBallsEquiv {Y : Type*}
    (e : Quot (BallsEquiv (N := N) (X := X)) ≃ Y) {P : (N → X) → Prop} {Q : Y → Prop}
    (hPQ : ∀ f, P f ↔ Q (e (Quot.mk _ f))) :
    Nat.card {q : Quot (BallsEquiv (N := N) (X := X)) // ∀ f, Quot.mk _ f = q → P f} =
      Nat.card {y // Q y} := by
  refine Nat.card_congr (e.subtypeEquiv fun q => ?_)
  induction q using Quot.ind with
  | mk f₀ => exact ⟨fun h => (hPQ f₀).1 (h f₀ rfl), fun h f hf => by rwa [hPQ, hf]⟩

/-- Entry 4: there are `((x n))` functions `N → X` up to permutations of `N`. -/
@[enumerative_combinatorics "lem_1_9_tw04"]
theorem card_quot_ballsEquiv :
    Nat.card (Quot (BallsEquiv (N := N) (X := X))) =
      Nat.multichoose (Fintype.card X) (Fintype.card N) := by
  classical
  obtain ⟨e, -⟩ := exists_quotBallsEquiv_equiv_sym (N := N) (X := X)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose]

/-- Entry 5: there are `(x choose n)` injective functions `N → X` up to permutations of `N`. -/
@[enumerative_combinatorics "lem_1_9_tw05"]
theorem card_quot_ballsEquiv_injective :
    Nat.card {q : Quot (BallsEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Injective f} =
      (Fintype.card X).choose (Fintype.card N) := by
  obtain ⟨e, he⟩ := exists_quotBallsEquiv_equiv_sym (N := N) (X := X)
  rw [card_subtype_quotBallsEquiv e (Q := fun s => (s : Multiset X).Nodup)
    (fun f => by rw [he, Fintype.nodup_map_univ_iff_injective])]
  let E : {s : Sym X (Fintype.card N) // (s : Multiset X).Nodup} ≃
      {t : Finset X // t.card = Fintype.card N} :=
    { toFun := fun s => ⟨⟨s.1.1, s.2⟩, s.1.2⟩
      invFun := fun t => ⟨⟨t.1.1, t.2⟩, t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_finset_len]

/-- Entry 6: there are `((x, n - x))` surjective functions `N → X` up to permutations of `N`
(and none when `n < x`). -/
@[enumerative_combinatorics "lem_1_9_tw06"]
theorem card_quot_ballsEquiv_surjective :
    Nat.card {q : Quot (BallsEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Surjective f} =
      if Fintype.card X ≤ Fintype.card N then
        Nat.multichoose (Fintype.card X) (Fintype.card N - Fintype.card X)
      else 0 := by
  classical
  obtain ⟨e, he⟩ := exists_quotBallsEquiv_equiv_sym (N := N) (X := X)
  rw [card_subtype_quotBallsEquiv e (Q := fun s => ∀ x, x ∈ (s : Multiset X))
    (fun f => by simp [he, Function.Surjective])]
  have hle : ∀ s : Multiset X, (∀ x, x ∈ s) → (univ : Finset X).val ≤ s := fun s hs =>
    (Multiset.le_iff_subset univ.nodup).2 fun x _ => hs x
  split_ifs with h
  · let E : {s : Sym X (Fintype.card N) // ∀ x, x ∈ (s : Multiset X)} ≃
        Sym X (Fintype.card N - Fintype.card X) :=
      { toFun := fun s => ⟨(s.1 : Multiset X) - univ.val, by
          simp [Multiset.card_sub (hle _ s.2)]⟩
        invFun := fun t => ⟨⟨t.1 + univ.val, by simp [h]⟩, fun x => by simp⟩
        left_inv := fun s => Subtype.ext (Subtype.ext (Multiset.sub_add_cancel (hle _ s.2)))
        right_inv := fun t => Subtype.ext Multiset.add_sub_cancel_right }
    rw [Nat.card_congr E, Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose]
  · refine Nat.card_eq_zero.2 (Or.inl ⟨fun s => h ?_⟩)
    simpa [s.1.2] using Multiset.card_le_card (hle _ s.2)

/-! ### Boxes indistinguishable (entries 7-9) -/

omit [Fintype N] [Fintype X] in
/-- With `X` indistinguishable, `f` and `g` are equivalent if and only if they have the same
coimage: `f a = f a'` exactly when `g a = g a'`. -/
@[enumerative_combinatorics "lem_1_9_p87_boxes_equiv_iff"]
theorem boxesEquiv_iff [Finite X] {f g : N → X} :
    BoxesEquiv f g ↔ ∀ a a', f a = f a' ↔ g a = g a' := by
  classical
  constructor
  · rintro ⟨v, hv⟩ a a'
    rw [← hv, ← hv, v.injective.eq_iff]
  · intro h
    have hc : ∀ a, f (Set.mem_range_self (f := f) a).choose = f a := fun a =>
      (Set.mem_range_self (f := f) a).choose_spec
    let e : Set.range f ≃ Set.range g := Equiv.ofBijective
      (fun y => ⟨g y.2.choose, _, rfl⟩) (by
        constructor
        · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ hab
          ext
          exact (hc a).symm.trans (((h _ _).2 (congrArg Subtype.val hab)).trans (hc b))
        · rintro ⟨_, a, rfl⟩
          exact ⟨⟨f a, a, rfl⟩, Subtype.ext ((h _ _).1 (hc a))⟩)
    refine ⟨Equiv.extendSubtype e, fun a => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e (f a) ⟨a, rfl⟩]
    exact (h _ _).1 (hc a)

/-- The parts of a finpartition of `s` are the parts of the elements of `s`. -/
theorem _root_.Finpartition.parts_eq_image_part {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) : P.parts = s.image P.part := by
  ext t
  simp only [mem_image]
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts ht
    exact ⟨a, P.le ht ha, (P.part_eq_iff_mem ht).2 ha⟩
  · rintro ⟨a, ha, rfl⟩
    exact P.part_mem.2 ha

private theorem card_image_eq_card_image_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {F : α → β} {G : α → γ} (s : Finset α) (h : ∀ a b, F a = F b ↔ G a = G b) :
    #(s.image F) = #(s.image G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert, image_insert]
    by_cases hF : F a ∈ s.image F
    · have hG : G a ∈ s.image G := by
        obtain ⟨b, hb, hb'⟩ := mem_image.1 hF
        exact mem_image.2 ⟨b, hb, (h b a).1 hb'⟩
      rw [insert_eq_of_mem hF, insert_eq_of_mem hG, ih]
    · have hG : G a ∉ s.image G := by
        rintro hG
        obtain ⟨b, hb, hb'⟩ := mem_image.1 hG
        exact hF (mem_image.2 ⟨b, hb, (h b a).2 hb'⟩)
      rw [card_insert_of_notMem hF, card_insert_of_notMem hG, ih]

private theorem card_quot_subtype_eq_card_image {α β : Type*} {r : α → α → Prop} (Φ : α → β)
    (h : ∀ a b, r a b ↔ Φ a = Φ b) (p : α → Prop) (hp : ∀ a b, Φ a = Φ b → (p a ↔ p b)) :
    Nat.card {q : Quot r // ∀ f, Quot.mk _ f = q → p f} = Nat.card (Φ '' {a | p a}) := by
  let L : Quot r → β := Quot.lift Φ (fun a b hab => (h a b).1 hab)
  refine Nat.card_congr (Equiv.ofBijective (fun q => ⟨L q.1, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨a, ha⟩ := Quot.exists_rep q.1
    exact ⟨a, q.2 a ha, by rw [← ha]⟩
  · rintro ⟨q1, h1⟩ ⟨q2, h2⟩ heq
    obtain ⟨a, rfl⟩ := Quot.exists_rep q1
    obtain ⟨b, rfl⟩ := Quot.exists_rep q2
    exact Subtype.ext (Quot.sound ((h a b).2 (congrArg Subtype.val heq)))
  · rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨Quot.mk _ a, fun f hf => (hp f a (congrArg L hf)).2 ha⟩, rfl⟩

section

variable [DecidableEq N] [DecidableEq X]

open EnumerativeCombinatorics.Finpartition (kerPartition mem_part_kerPartition)

omit [Fintype X] in
private theorem mem_part_kerPartition_univ_iff {f : N → X} {a b : N} :
    b ∈ (kerPartition f univ).part a ↔ f a = f b := by
  simp [mem_part_kerPartition]

omit [Fintype X] in
private theorem kerPartition_univ_eq_iff {f g : N → X} :
    kerPartition f univ = kerPartition g univ ↔ ∀ a a', f a = f a' ↔ g a = g a' := by
  constructor
  · intro h a a'
    rw [← mem_part_kerPartition_univ_iff, ← mem_part_kerPartition_univ_iff, h]
  · intro h
    have : Setoid.ker f = Setoid.ker g := by
      ext a a'
      exact h a a'
    unfold kerPartition
    congr

omit [Fintype X] in
/-- The partition of `N` into the fibres of `f` has as many blocks as `f` has values. -/
theorem Finpartition.card_parts_kerPartition_univ (f : N → X) :
    #(kerPartition f univ).parts = #(univ.image f) := by
  rw [Finpartition.parts_eq_image_part]
  refine card_image_eq_card_image_of_iff _ fun a b => ?_
  rw [← Finpartition.mem_part_iff_part_eq_part _ (mem_univ _) (mem_univ _),
    mem_part_kerPartition_univ_iff, eq_comm]

private theorem exists_kerPartition_univ_eq (P : Finpartition (univ : Finset N))
    (hP : #P.parts ≤ Fintype.card X) : ∃ f : N → X, kerPartition f univ = P := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := P.parts) (β := X)
    (by simpa using hP)
  refine ⟨fun a => e ⟨P.part a, P.part_mem.2 (mem_univ a)⟩, Finpartition.ext ?_⟩
  have hpart : ∀ a,
      (kerPartition (fun a => e ⟨P.part a, P.part_mem.2 (mem_univ a)⟩) univ).part a = P.part a := by
    intro a
    ext b
    rw [mem_part_kerPartition_univ_iff, e.injective.eq_iff, Subtype.mk.injEq,
      Finpartition.mem_part_iff_part_eq_part _ (mem_univ _) (mem_univ _), eq_comm]
  rw [Finpartition.parts_eq_image_part (kerPartition _ univ)]
  exact (congrArg (univ.image ·) (funext hpart)).trans (Finpartition.parts_eq_image_part P).symm

omit [DecidableEq N] in
private theorem card_boxesEquiv_classes_eq_sum_stirlingSecond (p : ℕ → Prop) [DecidablePred p] :
    Nat.card {q : Quot (BoxesEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → p #(univ.image f)} =
      ∑ k ∈ (range (Fintype.card X + 1)).filter p, Nat.stirlingSecond (Fintype.card N) k := by
  classical
  rw [card_quot_subtype_eq_card_image (kerPartition · univ)
      (fun f g => by rw [boxesEquiv_iff, kerPartition_univ_eq_iff]) _
      (fun f g h => by
        rw [← Finpartition.card_parts_kerPartition_univ,
          ← Finpartition.card_parts_kerPartition_univ, h])]
  have himage : (kerPartition · univ) '' {f : N → X | p #(univ.image f)} =
      {P | p #P.parts ∧ #P.parts ≤ Fintype.card X} := by
    ext P
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [Set.mem_ofPred, Finpartition.card_parts_kerPartition_univ]
      exact ⟨hf, card_le_univ _⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨f, rfl⟩ := exists_kerPartition_univ_eq P h2
      exact ⟨f, by rwa [Set.mem_ofPred, ← Finpartition.card_parts_kerPartition_univ], rfl⟩
  rw [himage, Nat.card_eq_card_toFinset, Set.toFinset_ofPred,
    card_eq_sum_card_fiberwise (f := fun P => #P.parts)
      (t := (range (Fintype.card X + 1)).filter p)]
  · refine sum_congr rfl fun k hk => ?_
    rw [← card_finpartition_parts_eq_stirlingSecond, filter_filter]
    congr 1
    refine filter_congr fun P _ => ?_
    rw [mem_filter, mem_range, Nat.lt_succ_iff] at hk
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨⟨hk.2, hk.1⟩, rfl⟩
  · intro P hP
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hP
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨Nat.lt_succ_of_le hP.2, hP.1⟩

end

/-- Entry 7: there are `S(n, 0) + ⋯ + S(n, x)` functions `N → X` up to permutations of `X`. -/
@[enumerative_combinatorics "lem_1_9_tw07"]
theorem card_quot_boxesEquiv :
    Nat.card (Quot (BoxesEquiv (N := N) (X := X))) =
      ∑ k ∈ range (Fintype.card X + 1), Nat.stirlingSecond (Fintype.card N) k := by
  classical
  have := card_boxesEquiv_classes_eq_sum_stirlingSecond (N := N) (X := X) (fun _ => True)
  rw [filter_true_of_mem fun _ _ => trivial] at this
  rw [← this]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ _ => trivial).symm

/-- Entry 8: there is one injective function `N → X` up to permutations of `X` if `n ≤ x`, and
none otherwise. -/
@[enumerative_combinatorics "lem_1_9_tw08"]
theorem card_quot_boxesEquiv_injective :
    Nat.card {q : Quot (BoxesEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Injective f} =
      if Fintype.card N ≤ Fintype.card X then 1 else 0 := by
  classical
  have hinj : ∀ f : N → X, Function.Injective f ↔ #(univ.image f) = Fintype.card N := by
    intro f
    rw [← card_univ, card_image_iff, coe_univ, Set.injOn_univ]
  have := card_boxesEquiv_classes_eq_sum_stirlingSecond (N := N) (X := X) (· = Fintype.card N)
  simp only [filter_eq', mem_range, Nat.lt_succ_iff] at this
  rw [← Nat.card_congr (Equiv.subtypeEquivRight fun q => forall_congr' fun f =>
    imp_congr_right fun _ => hinj f).symm, this]
  split_ifs <;> simp [Nat.stirlingSecond_self]

/-- Entry 9: there are `S(n, x)` surjective functions `N → X` up to permutations of `X`. -/
@[enumerative_combinatorics "lem_1_9_tw09"]
theorem card_quot_boxesEquiv_surjective :
    Nat.card {q : Quot (BoxesEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Surjective f} =
      Nat.stirlingSecond (Fintype.card N) (Fintype.card X) := by
  classical
  have hsurj : ∀ f : N → X, Function.Surjective f ↔ #(univ.image f) = Fintype.card X := by
    intro f
    rw [card_eq_iff_eq_univ, eq_univ_iff_forall]
    simp [Function.Surjective]
  have := card_boxesEquiv_classes_eq_sum_stirlingSecond (N := N) (X := X) (· = Fintype.card X)
  rw [filter_eq', if_pos (self_mem_range_succ _), sum_singleton] at this
  rw [← this]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q => forall_congr' fun f =>
    imp_congr_right fun _ => hsurj f)

/-! ### Balls and boxes indistinguishable (entries 10-12) -/

/-- With `N` and `X` indistinguishable, `f` and `g` are equivalent if and only if the multisets of
their fiber sizes `{#f⁻¹(b) : b ∈ X}` and `{#g⁻¹(b) : b ∈ X}` agree. -/
@[enumerative_combinatorics "lem_1_9_p87_both_equiv_iff"]
theorem bothEquiv_iff [DecidableEq X] {f g : N → X} :
    BothEquiv f g ↔
      Multiset.map (fun b => #{a | f a = b}) univ.val =
        Multiset.map (fun b => #{a | g a = b}) univ.val := by
  constructor
  · rintro ⟨u, v, h⟩
    have hg : (fun b => #{a | g a = b}) = (fun b => #{a | f a = b}) ∘ v.symm := by
      funext b
      simp only [Function.comp_apply]
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (u.subtypeEquiv fun a => by
        rw [← h, ← Equiv.eq_symm_apply])
    rw [hg, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  · intro h
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_map_univ_eq h
    have key : ∀ c, Fintype.card {a // g a = c} = Fintype.card {a // σ.symm (f a) = c} := by
      intro c
      rw [Fintype.card_subtype, ← hσ c, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => by
        rw [Equiv.symm_apply_eq])
    exact ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (key c)), σ.symm,
      Equiv.ofFiberEquiv_map (g := fun a => σ.symm (f a)) _⟩

/-- Any fiber sizes summing to `#N` are realized by a function `N → X`. -/
theorem exists_card_fiber_eq [DecidableEq X] (c : X → ℕ)
    (hc : ∑ b, c b = Fintype.card N) : ∃ f : N → X, ∀ b, #{a | f a = b} = c b := by
  let e : N ≃ Σ b, Fin (c b) := Fintype.equivOfCardEq (by simp [hc])
  refine ⟨fun a => (e a).1, fun b => ?_⟩
  rw [← Fintype.card_subtype, Fintype.card_congr (e.subtypeEquiv (p := fun a => (e a).1 = b)
    (q := fun s => s.1 = b) fun a => Iff.rfl), Fintype.card_congr (Equiv.sigmaSubtype b),
    Fintype.card_fin]

omit [Fintype N] in
/-- A multiset of cardinality `#X` is the multiset of values of a function on `X`. -/
theorem exists_map_univ_eq {α : Type*} (m : Multiset α) (hm : m.card = Fintype.card X) :
    ∃ c : X → α, Multiset.map c univ.val = m := by
  let e : X ≃ Fin m.toList.length := Fintype.equivFinOfCardEq (by simp [hm])
  refine ⟨fun b => m.toList.get (e b), ?_⟩
  change Multiset.map (m.toList.get ∘ e) univ.val = m
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv,
    Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

/-- Splitting off the zeros of a multiset of naturals. -/
theorem filter_ne_zero_add_replicate (m : Multiset ℕ) :
    m.filter (· ≠ 0) + Multiset.replicate (m.card - (m.filter (· ≠ 0)).card) 0 = m := by
  conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) m]
  congr 1
  symm
  rw [Multiset.eq_replicate]
  refine ⟨?_, fun b hb => by simpa using (Multiset.mem_filter.mp hb).2⟩
  conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) m]
  simp

/-- Dropping zeros does not change the sum. -/
theorem sum_filter_ne_zero (m : Multiset ℕ) : (m.filter (· ≠ 0)).sum = m.sum := by
  conv_rhs => rw [← filter_ne_zero_add_replicate m]
  simp

/-- The fiber sizes of `f : N → X` sum to `#N`. -/
theorem sum_map_card_fiber_eq_card [DecidableEq X] (f : N → X) :
    (Multiset.map (fun b => #{a | f a = b}) univ.val).sum = Fintype.card N := by
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp)).symm

/-- The partition of `#N` formed by the nonzero fiber sizes of `f`. -/
def fiberPartition [DecidableEq X] (f : N → X) : Nat.Partition (Fintype.card N) where
  parts := (Multiset.map (fun b => #{a | f a = b}) univ.val).filter (· ≠ 0)
  parts_pos hi := Nat.pos_of_ne_zero (Multiset.mem_filter.mp hi).2
  parts_sum := by rw [sum_filter_ne_zero, sum_map_card_fiber_eq_card]

/-- The parts of `fiberPartition f` are the nonzero fiber sizes of `f`. -/
@[simp]
theorem fiberPartition_parts [DecidableEq X] (f : N → X) :
    (fiberPartition f).parts = (Multiset.map (fun b => #{a | f a = b}) univ.val).filter (· ≠ 0) :=
  rfl

/-- `fiberPartition f` has at most `#X` parts. -/
theorem card_fiberPartition_parts_le [DecidableEq X] (f : N → X) :
    (fiberPartition f).parts.card ≤ Fintype.card X :=
  (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)

/-- `BothEquiv` classes are determined by the nonzero fiber sizes. -/
theorem bothEquiv_iff_fiberPartition_eq [DecidableEq X] {f g : N → X} :
    BothEquiv f g ↔ fiberPartition f = fiberPartition g := by
  rw [bothEquiv_iff]
  refine ⟨fun h => Nat.Partition.ext (by simp only [fiberPartition_parts, h]), fun h => ?_⟩
  have h' := congrArg Nat.Partition.parts h
  simp only [fiberPartition_parts] at h'
  rw [← filter_ne_zero_add_replicate (Multiset.map (fun b => #{a | f a = b}) univ.val),
    ← filter_ne_zero_add_replicate (Multiset.map (fun b => #{a | g a = b}) univ.val), h']
  simp

/-- Every partition of `#N` into at most `#X` parts is `fiberPartition f` for some `f`. -/
theorem exists_fiberPartition_eq [DecidableEq X] (l : Nat.Partition (Fintype.card N))
    (hl : l.parts.card ≤ Fintype.card X) : ∃ f : N → X, fiberPartition f = l := by
  obtain ⟨c, hc⟩ := exists_map_univ_eq (X := X)
    (l.parts + Multiset.replicate (Fintype.card X - l.parts.card) 0) (by simp; omega)
  obtain ⟨f, hf⟩ := exists_card_fiber_eq (N := N) c (by
    simpa [l.parts_sum] using congrArg Multiset.sum hc)
  refine ⟨f, Nat.Partition.ext ?_⟩
  simp only [fiberPartition_parts, funext hf, hc, Multiset.filter_add]
  rw [Multiset.filter_eq_self.mpr fun a ha => (l.parts_pos ha).ne',
    Multiset.filter_eq_nil.mpr fun a ha => by simp [Multiset.eq_of_mem_replicate ha], add_zero]

/-- The classes of `BothEquiv` correspond to the partitions of `#N` into at most `#X` parts. -/
noncomputable def quotBothEquivEquiv [DecidableEq X] :
    Quot (BothEquiv (N := N) (X := X)) ≃
      {l : Nat.Partition (Fintype.card N) // l.parts.card ≤ Fintype.card X} :=
  Equiv.ofBijective
    (Quot.lift (fun f => ⟨fiberPartition f, card_fiberPartition_parts_le f⟩)
      fun _ _ h => Subtype.ext (bothEquiv_iff_fiberPartition_eq.mp h))
    ⟨by
      rintro ⟨f⟩ ⟨g⟩ h
      exact Quot.sound (bothEquiv_iff_fiberPartition_eq.mpr (congrArg Subtype.val h)),
    by
      rintro ⟨l, hl⟩
      obtain ⟨f, hf⟩ := exists_fiberPartition_eq (N := N) l hl
      exact ⟨Quot.mk _ f, Subtype.ext hf⟩⟩

/-- `quotBothEquivEquiv` sends the class of `f` to the partition `fiberPartition f`. -/
@[simp]
theorem quotBothEquivEquiv_mk [DecidableEq X] (f : N → X) :
    (quotBothEquivEquiv (Quot.mk _ f) : Nat.Partition (Fintype.card N)) = fiberPartition f :=
  rfl

/-- Counting classes all of whose members satisfy a property read off `fiberPartition`. -/
theorem card_subtype_quotBothEquiv [DecidableEq X] {P : (N → X) → Prop}
    {Q : Nat.Partition (Fintype.card N) → Prop} (hPQ : ∀ f, P f ↔ Q (fiberPartition f)) :
    Nat.card {q : Quot (BothEquiv (N := N) (X := X)) // ∀ f, Quot.mk _ f = q → P f} =
      Nat.card {l : Nat.Partition (Fintype.card N) //
        l.parts.card ≤ Fintype.card X ∧ Q l} := by
  refine Nat.card_congr ((quotBothEquivEquiv.subtypeEquiv (q := fun l => Q l.1) ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _))
  rintro ⟨g⟩
  rw [quotBothEquivEquiv_mk]
  exact ⟨fun h => (hPQ g).mp (h g rfl), fun h f hf => by
    rwa [hPQ, ← quotBothEquivEquiv_mk, hf, quotBothEquivEquiv_mk]⟩

/-- Entry 10: there are `p_0(n) + ⋯ + p_x(n)` functions `N → X` up to permutations of `N` and of
`X`. -/
@[enumerative_combinatorics "lem_1_9_tw10"]
theorem card_quot_bothEquiv :
    Nat.card (Quot (BothEquiv (N := N) (X := X))) =
      ∑ k ∈ range (Fintype.card X + 1), numPartitionsParts (Fintype.card N) k := by
  classical
  rw [Nat.card_congr quotBothEquivEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := fun l => l.parts.card) (t := range (Fintype.card X + 1))
      (fun l hl => by simp at hl ⊢; omega)]
  refine sum_congr rfl fun k hk => ?_
  rw [numPartitionsParts, filter_filter]
  congr 1
  refine filter_congr fun l _ => ?_
  simp only [mem_range] at hk
  grind

/-- A partition of `n` has all parts at most `1` iff it is `1 + ⋯ + 1`. -/
theorem partition_forall_le_one_iff {n : ℕ} (l : Nat.Partition n) :
    (∀ k ∈ l.parts, k ≤ 1) ↔ l.parts = Multiset.replicate n 1 := by
  constructor
  · intro h
    have h1 : l.parts = Multiset.replicate l.parts.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, fun k hk => le_antisymm (h k hk) (l.parts_pos hk)⟩
    have hn := l.parts_sum
    rw [h1] at hn
    simp only [Multiset.sum_replicate, smul_eq_mul, mul_one] at hn
    rwa [hn] at h1
  · intro h k hk
    rw [h] at hk
    exact (Multiset.eq_of_mem_replicate hk).le

/-- Entry 11: there is one injective function `N → X` up to permutations of `N` and of `X` if
`n ≤ x`, and none otherwise. -/
@[enumerative_combinatorics "lem_1_9_tw11"]
theorem card_quot_bothEquiv_injective :
    Nat.card {q : Quot (BothEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Injective f} =
      if Fintype.card N ≤ Fintype.card X then 1 else 0 := by
  classical
  rw [card_subtype_quotBothEquiv (Q := fun l => ∀ k ∈ l.parts, k ≤ 1) fun f => ?_]
  · simp only [partition_forall_le_one_iff]
    split_ifs with hnx
    · rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨⟨Multiset.replicate _ 1, fun hi => by simp [Multiset.eq_of_mem_replicate hi],
        by simp⟩, by simpa using hnx, rfl⟩, fun l => Subtype.ext (Nat.Partition.ext l.2.2)⟩
    · rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun l => hnx (by simpa [l.2.2] using l.2.1)⟩
  · simp only [fiberPartition_parts, Multiset.mem_filter, Multiset.mem_map, mem_univ_val, true_and]
    constructor
    · rintro hf _ ⟨⟨b, rfl⟩, -⟩
      rw [card_le_one]
      intro a ha a' ha'
      simp only [mem_filter, mem_univ, true_and] at ha ha'
      exact hf (ha.trans ha'.symm)
    · intro h a a' haa
      have := h _ ⟨⟨f a, rfl⟩, card_ne_zero.mpr ⟨a, by simp⟩⟩
      rw [card_le_one] at this
      exact this a (by simp) a' (by simp [haa])

/-- Entry 12: there are `p_x(n)` surjective functions `N → X` up to permutations of `N` and of
`X`. -/
@[enumerative_combinatorics "lem_1_9_tw12"]
theorem card_quot_bothEquiv_surjective :
    Nat.card {q : Quot (BothEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Surjective f} =
      numPartitionsParts (Fintype.card N) (Fintype.card X) := by
  classical
  rw [card_subtype_quotBothEquiv (Q := fun l => l.parts.card = Fintype.card X) fun f => ?_]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, numPartitionsParts]
    congr 1
    exact filter_congr fun l _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  · simp only [fiberPartition_parts]
    have hc : (Multiset.map (fun b => #{a | f a = b}) univ.val).card = Fintype.card X := by simp
    rw [← hc]
    constructor
    · intro hf
      rw [Multiset.filter_eq_self.mpr]
      simp only [Multiset.mem_map, mem_univ_val, true_and]
      rintro _ ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := hf b
      exact card_ne_zero.mpr ⟨a, by simp [ha]⟩
    · intro h b
      have h' := Multiset.filter_eq_self.mp
        (Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) h.ge) _
        (Multiset.mem_map_of_mem _ (mem_univ_val b))
      obtain ⟨a, ha⟩ := card_ne_zero.mp h'
      exact ⟨a, (mem_filter.mp ha).2⟩

end EnumerativeCombinatorics
