/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Attr

/-!
# Basic concepts of posets (Sections 3.1-3.2)

The poset vocabulary used throughout Chapter 3 of Stanley, *Enumerative Combinatorics* Vol. 1:
saturated chains, graded posets and their rank, length and rank-generating functions, chain and
multichain counts, the poset `P̂` with a new `0̂` and `1̂`, relatively complemented and geometric
lattices, finite order ideals, linear extensions and order-preserving maps, the order complex and
its reduced Euler characteristic, Eulerian posets, the zeta and order polynomials, rank-selected
subposets with their flag `f`- and `h`-vectors, and the Jordan–Hölder set. These definitions are
in `EnumerativeCombinatorics.Definitions`. This file adds the embedding `P ↪ P̂`, the
interval structures on the posets of Example 3.1.1, and bridges between the book's basic poset
vocabulary and Mathlib's, with the API of `Hat α` (Section 3.1, pp. 278-280).

## Main definitions

* `finOrderIsoIcc n`: the chain **n** of Example 3.1.1(a), `Fin n ≃o [1, n]`, `i ↦ i + 1`.
* `finsetCongrOrderIso e`: the isomorphism `B_S ≅ B_T` induced by a bijection `S ≃ T`.
* `Hat.iooBotTopOrderIso`: the open interval `(0̂, 1̂)` of `P̂` is `P`.

## Main results

* `finpartition_le_iff`: the order on `Π_S` is refinement (Example 3.1.1(d)).
* `nonempty_orderIso_finset_of_card_eq`: `#S = #T ⇒ B_S ≅ B_T`.
* `nonempty_locallyFiniteOrder_iff`: locally finite means every interval is finite.
* `covBy_iff_lt_and_Icc_eq`: `s ⋖ t ↔ s < t ∧ [s,t] = {s,t}`.
* `IsMaxChain.isSaturatedChain`: maximal chains are saturated.
* `isSaturatedChain_range_iff`: a finite chain is saturated iff consecutive elements are covers.
* `encard_range_eq_length_add_one`: a chain of length `ℓ` has `ℓ + 1` elements.
-/

@[expose] public section

namespace EnumerativeCombinatorics

namespace Hat

variable (α : Type*)

/-- The embedding `P ↪ P̂`. -/
def embed [PartialOrder α] : α ↪o Hat α :=
  WithTop.coeOrderHom.trans WithBot.coeOrderHom

end Hat

/-! ### Interval structures on the posets of Example 3.1.1 -/

section Instances

open Classical in
/-- The lower sets of a finite poset form a locally finite order. -/
noncomputable instance instLocallyFiniteOrderLowerSet (α : Type*) [PartialOrder α] [Fintype α] :
    LocallyFiniteOrder (LowerSet α) := Fintype.toLocallyFiniteOrder

open Classical in
/-- The subspaces of `F ^ n` over a finite field `F` form a locally finite order. -/
noncomputable instance instLocallyFiniteOrderSubmodule (F : Type*) [Field F] [Finite F] (n : ℕ) :
    LocallyFiniteOrder (Submodule F (Fin n → F)) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _

/-- The partitions of a finite set `S`, ordered by refinement, form a bounded order. -/
instance instBoundedOrderFinpartition {β : Type*} [DecidableEq β] (S : Finset β) :
    BoundedOrder (Finpartition S) :=
  { (inferInstance : OrderTop (Finpartition S)), (inferInstance : OrderBot (Finpartition S)) with }

end Instances

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- Example 3.1.1(a): the chain **n**, the set `[n] = {1, …, n} ⊆ ℕ` with its usual order, is
`Fin n`; the element `t ∈ [n]` corresponds to `t - 1 : Fin n`. -/
@[enumerative_combinatorics "ex_3_1_1a"]
def finOrderIsoIcc (n : ℕ) : Fin n ≃o Set.Icc (1 : ℕ) n where
  toFun i := ⟨i.val + 1, by simp⟩
  invFun t := ⟨t.val - 1, by have := t.2.1; have := t.2.2; omega⟩
  left_inv i := by
    ext
    simp
  right_inv t := by
    ext
    have := t.2.1
    simp only
    omega
  map_rel_iff' {i j} := by
    change i.val + 1 ≤ j.val + 1 ↔ i ≤ j
    rw [Fin.le_iff_val_le_val]
    omega

/-- Example 3.1.1(d): partitions of `S` are ordered by refinement, `π ≤ σ` iff every block of `π`
is contained in a block of `σ`. -/
@[enumerative_combinatorics "ex_3_1_1d"]
theorem finpartition_le_iff {β : Type*} [DecidableEq β] {S : Finset β} (P Q : Finpartition S) :
    P ≤ Q ↔ ∀ b ∈ P.parts, ∃ c ∈ Q.parts, b ⊆ c :=
  Iff.rfl

/-- The isomorphism `B_S ≅ B_T` of Boolean algebras induced by a bijection `e : S ≃ T`. -/
def finsetCongrOrderIso {S T : Type*} (e : S ≃ T) : Finset S ≃o Finset T where
  toEquiv := e.finsetCongr
  map_rel_iff' {s t} := by
    simp only [Equiv.finsetCongr_apply]
    exact Finset.map_subset_map

/-- If `#S = #T` then `B_S ≅ B_T`. -/
@[enumerative_combinatorics "lem_3_1_p279_boolean_iso"]
theorem nonempty_orderIso_finset_of_card_eq {S T : Type*} [Fintype S] [Fintype T]
    (h : Fintype.card S = Fintype.card T) : Nonempty (Finset S ≃o Finset T) := by
  classical
  exact ⟨finsetCongrOrderIso (Fintype.equivOfCardEq h)⟩

/-- A poset is locally finite (it admits a `LocallyFiniteOrder` structure) iff every interval
`[s,t]` is finite. -/
@[enumerative_combinatorics "def_3_1_p279_locally_finite"]
theorem nonempty_locallyFiniteOrder_iff {α : Type*} [PartialOrder α] :
    Nonempty (LocallyFiniteOrder α) ↔ ∀ s t : α, (Set.Icc s t).Finite :=
  ⟨fun ⟨_⟩ s t => Set.finite_Icc s t, fun h => ⟨.ofFiniteIcc h⟩⟩

section Chains

variable {α : Type*} [PartialOrder α]

/-- `t` covers `s` iff `s < t` and the interval `[s,t]` is `{s,t}`. -/
@[enumerative_combinatorics "lem_3_1_p279_covby_iff_Icc"]
theorem covBy_iff_lt_and_Icc_eq {s t : α} : s ⋖ t ↔ s < t ∧ Set.Icc s t = {s, t} := by
  refine ⟨fun h => ⟨h.lt, h.Icc_eq⟩, fun ⟨hlt, hI⟩ => ⟨hlt, fun c hsc hct => ?_⟩⟩
  have hc : c ∈ Set.Icc s t := ⟨hsc.le, hct.le⟩
  rw [hI] at hc
  rcases hc with rfl | rfl
  · exact hsc.ne rfl
  · exact hct.ne rfl

/-- Every maximal chain is saturated. -/
@[enumerative_combinatorics "lem_3_1_p280_max_saturated"]
theorem IsMaxChain.isSaturatedChain {C : Set α} (h : IsMaxChain (· ≤ ·) C) :
    IsSaturatedChain C := by
  refine ⟨h.1, fun u hu _ _ _ _ _ _ hc => hu ?_⟩
  rw [h.2 hc (Set.subset_insert u C)]
  exact Set.mem_insert u C

/-- In a saturated finite chain `t₀ < t₁ < ⋯ < tₙ`, each `tᵢ` covers `tᵢ₋₁`. -/
theorem covBy_of_isSaturatedChain_range (p : LTSeries α) (h : IsSaturatedChain (Set.range p))
    (i : Fin p.length) : p i.castSucc ⋖ p i.succ := by
  refine ⟨p.step i, fun u h1 h2 => ?_⟩
  have hnot : u ∉ Set.range p := by
    rintro ⟨j, rfl⟩
    exact (Fin.castSucc_lt_iff_succ_le.1 (p.strictMono.lt_iff_lt.1 h1)).not_gt
      (p.strictMono.lt_iff_lt.1 h2)
  refine h.2 u hnot _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ h1 h2 ?_
  refine (p.strictMono.monotone.isChain_range).insert fun b hb _ => ?_
  obtain ⟨j, rfl⟩ := hb
  rcases le_or_gt j i.castSucc with hj | hj
  · exact Or.inr ((p.strictMono.monotone hj).trans h1.le)
  · exact Or.inl (h2.le.trans (p.strictMono.monotone (Fin.castSucc_lt_iff_succ_le.1 hj)))

/-- A finite chain `t₀ < t₁ < ⋯ < tₙ` with `tᵢ₋₁ ⋖ tᵢ` for `1 ≤ i ≤ n` is saturated. -/
theorem isSaturatedChain_range_of_covBy (p : LTSeries α)
    (h : ∀ i : Fin p.length, p i.castSucc ⋖ p i.succ) : IsSaturatedChain (Set.range p) := by
  refine ⟨p.strictMono.monotone.isChain_range, ?_⟩
  rintro u hu _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hi hj hc
  have hcmp : ∀ k, p k < u ∨ u < p k := by
    intro k
    have hne : p k ≠ u := fun e => hu ⟨k, e⟩
    rcases hc (Set.mem_insert_of_mem _ ⟨k, rfl⟩) (Set.mem_insert u _) hne with h' | h'
    · exact Or.inl (lt_of_le_of_ne h' hne)
    · exact Or.inr (lt_of_le_of_ne h' hne.symm)
  have key : ∀ k (hk : k ≤ p.length), p ⟨k, by omega⟩ < u := by
    intro k
    induction k with
    | zero =>
      intro _
      exact lt_of_le_of_lt (p.strictMono.monotone (Fin.zero_le i)) hi
    | succ k ih =>
      intro hk
      rcases hcmp ⟨k + 1, by omega⟩ with h' | h'
      · exact h'
      · exact absurd h' ((h ⟨k, by omega⟩).2 (ih (by omega)))
  exact lt_asymm hj
    (lt_of_le_of_lt (p.strictMono.monotone (Fin.le_last j)) (key p.length le_rfl))

/-- A finite chain `t₀ < t₁ < ⋯ < tₙ` is saturated iff `tᵢ₋₁ ⋖ tᵢ` for `1 ≤ i ≤ n`. -/
@[enumerative_combinatorics "lem_3_1_p280_saturated_iff_covby"]
theorem isSaturatedChain_range_iff (p : LTSeries α) :
    IsSaturatedChain (Set.range p) ↔ ∀ i : Fin p.length, p i.castSucc ⋖ p i.succ :=
  ⟨covBy_of_isSaturatedChain_range p, isSaturatedChain_range_of_covBy p⟩

/-- The length of a finite chain is one less than its number of elements: a chain
`t₀ < ⋯ < tₗ` of length `ℓ` has `ℓ + 1` elements. -/
@[enumerative_combinatorics "def_3_1_p280_chain_length"]
theorem encard_range_eq_length_add_one (p : LTSeries α) :
    (Set.range p).encard = p.length + 1 := by
  rw [← Set.image_univ, p.strictMono.injective.encard_image, Set.encard_univ]
  simp

end Chains

/-! ### API for `Hat α` -/

namespace Hat

variable {α : Type*} [PartialOrder α]

/-- The embedding of `P` into `P̂` is injective. -/
theorem embed_injective : Function.Injective (embed α) :=
  (embed α).injective

/-- The embedding of `P` into `P̂` preserves and reflects `≤`. -/
@[simp]
theorem embed_le_embed {a b : α} : embed α a ≤ embed α b ↔ a ≤ b :=
  (embed α).le_iff_le

/-- The embedding of `P` into `P̂` preserves and reflects `<`. -/
@[simp]
theorem embed_lt_embed {a b : α} : embed α a < embed α b ↔ a < b :=
  (embed α).lt_iff_lt

/-- The bottom element `0̂` of `P̂` lies strictly below every element of `P`. -/
@[simp]
theorem bot_lt_embed (a : α) : (⊥ : Hat α) < embed α a :=
  WithBot.bot_lt_coe (a : WithTop α)

/-- Every element of `P` lies strictly below the top element `1̂` of `P̂`. -/
@[simp]
theorem embed_lt_top (a : α) : embed α a < (⊤ : Hat α) :=
  (WithBot.coe_lt_coe.2 (WithTop.coe_lt_top a) :
    ((a : WithTop α) : WithBot (WithTop α)) < ((⊤ : WithTop α) : WithBot (WithTop α)))

/-- No element of `P` is the bottom element `0̂` of `P̂`. -/
@[simp]
theorem embed_ne_bot (a : α) : embed α a ≠ ⊥ :=
  (bot_lt_embed a).ne'

/-- No element of `P` is the top element `1̂` of `P̂`. -/
@[simp]
theorem embed_ne_top (a : α) : embed α a ≠ ⊤ :=
  (embed_lt_top a).ne

/-- The elements `0̂` and `1̂` of `P̂` are distinct. -/
@[simp]
theorem bot_ne_top : (⊥ : Hat α) ≠ ⊤ :=
  (WithBot.bot_ne_coe :
    (⊥ : WithBot (WithTop α)) ≠ ((⊤ : WithTop α) : WithBot (WithTop α)))

/-- Every element of `P̂` is `0̂`, `1̂`, or an element of `P`. -/
theorem eq_bot_or_eq_top_or_exists_eq_embed (x : Hat α) :
    x = ⊥ ∨ x = ⊤ ∨ ∃ a, x = embed α a := by
  rcases x with _ | _ | a
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨a, rfl⟩)]

/-- Elimination principle for `P̂`. -/
@[elab_as_elim]
theorem induction {motive : Hat α → Prop} (bot : motive ⊥) (top : motive ⊤)
    (embed : ∀ a, motive (embed α a)) (x : Hat α) : motive x := by
  rcases eq_bot_or_eq_top_or_exists_eq_embed x with rfl | rfl | ⟨a, rfl⟩
  exacts [bot, top, embed a]

omit [PartialOrder α] in
/-- If `P` is finite, then `P̂` has two more elements than `P`. -/
theorem card_eq [Fintype α] : Fintype.card (Hat α) = Fintype.card α + 2 :=
  (Fintype.card_option (α := Option α)).trans (by rw [Fintype.card_option])

/-- The open interval `(0̂, 1̂)` of `P̂` is the image of `P`. -/
theorem Ioo_bot_top : Set.Ioo (⊥ : Hat α) ⊤ = Set.range (embed α) := by
  change Set.Ioo (⊥ : WithBot (WithTop α)) ⊤ =
    Set.range fun a : α => ((a : WithTop α) : WithBot (WithTop α))
  ext x
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe y =>
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe a => simpa using WithBot.coe_lt_coe.2 (WithTop.coe_lt_top a)

/-- The open interval `(0̂, 1̂)` of `P̂` is isomorphic to `P`. -/
noncomputable def iooBotTopOrderIso : Set.Ioo (⊥ : Hat α) ⊤ ≃o α :=
  (OrderIso.setCongr _ _ Ioo_bot_top).trans (OrderEmbedding.orderIso (f := embed α)).symm

/-- `iooBotTopOrderIso` sends `x ∈ (0̂, 1̂)` to the element of `P` that `x` embeds. -/
@[simp]
theorem embed_iooBotTopOrderIso (x : Set.Ioo (⊥ : Hat α) ⊤) :
    embed α (iooBotTopOrderIso x) = x := by
  obtain ⟨y, hy⟩ := x
  obtain ⟨a, rfl⟩ : y ∈ Set.range (embed α) := by rwa [← Ioo_bot_top]
  simp only [iooBotTopOrderIso, OrderIso.trans_apply, OrderIso.setCongr_apply]
  exact congrArg (embed α) ((OrderEmbedding.orderIso (f := embed α)).symm_apply_apply a)

/-- For `a, b ∈ P`, the closed interval `[a, b]` of `P̂` is the image of the interval `[a, b]`
of `P`. -/
theorem Icc_embed_embed (a b : α) :
    Set.Icc (embed α a) (embed α b) = embed α '' Set.Icc a b := by
  ext x
  rcases eq_bot_or_eq_top_or_exists_eq_embed x with rfl | rfl | ⟨c, rfl⟩
  · simp [(bot_lt_embed a).not_ge]
  · simp [(embed_lt_top b).not_ge]
  · simp [embed_injective.eq_iff]

end Hat

/-! ### Finiteness of the sets counted by `multichainCount`, `chainCount` and `numMaxChains` -/

section Finiteness

variable {α : Type*} [PartialOrder α]

/-- In a locally finite poset there are finitely many multichains
`s = f 0 ≤ f 1 ≤ ⋯ ≤ f k = u`. -/
theorem finite_multichainCount [LocallyFiniteOrder α] (s u : α) (k : ℕ) :
    Finite {f : Fin (k + 1) → α // Monotone f ∧ f 0 = s ∧ f (Fin.last k) = u} := by
  refine Finite.of_injective
    (fun f : {f : Fin (k + 1) → α // Monotone f ∧ f 0 = s ∧ f (Fin.last k) = u} =>
      fun i : Fin (k + 1) => (⟨f.1 i, ?_, ?_⟩ : Set.Icc s u)) ?_
  · simpa [f.2.2.1] using f.2.1 (Fin.zero_le i)
  · simpa [f.2.2.2] using f.2.1 (Fin.le_last i)
  · intro f g hfg
    ext i
    exact congrArg (fun x => x.1) (congrFun hfg i)

/-- In a locally finite poset there are finitely many chains `s = f 0 < f 1 < ⋯ < f k = u`. -/
theorem finite_chainCount [LocallyFiniteOrder α] (s u : α) (k : ℕ) :
    Finite {f : Fin (k + 1) → α // StrictMono f ∧ f 0 = s ∧ f (Fin.last k) = u} := by
  have := finite_multichainCount s u k
  refine Finite.of_injective
    (fun f : {f : Fin (k + 1) → α // StrictMono f ∧ f 0 = s ∧ f (Fin.last k) = u} =>
      (⟨f.1, f.2.1.monotone, f.2.2⟩ :
        {f : Fin (k + 1) → α // Monotone f ∧ f 0 = s ∧ f (Fin.last k) = u})) ?_
  intro f g hfg
  exact Subtype.ext (congrArg (fun x => x.1) hfg)

/-- A finite poset has finitely many maximal chains. -/
theorem finite_numMaxChains [Finite α] : Finite {C : Set α // IsMaxChain (· ≤ ·) C} :=
  inferInstance

end Finiteness

end EnumerativeCombinatorics
