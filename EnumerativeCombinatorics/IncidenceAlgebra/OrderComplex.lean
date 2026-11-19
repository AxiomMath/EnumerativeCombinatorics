/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.IncidenceAlgebra.Basic

/-!
# Philip Hall's theorem and the order complex (Section 3.8, pp. 307-308)

Philip Hall's theorem expresses the Möbius function of an interval as an alternating sum of chain
counts; for a finite poset `P` with a new `0̂` and `1̂` adjoined this is `μ_P̂(0̂,1̂)`, which
equals the reduced Euler characteristic of the order complex `Δ(P)`, the simplicial complex of
chains of `P`.

Also from Section 3.8: abstract simplicial complexes (`IsSimplicialComplex`) and the ordinary
Euler characteristic (`ordinaryEulerChar`). The total number of chains of an interval
(Section 3.6), the reduced Euler characteristic, the order complex `Δ(P)`, Eulerian posets and
posets whose Möbius function alternates in sign are in `EnumerativeCombinatorics.Definitions`.
The incidence algebra, `ζ`, `δ` and the Möbius function `μ` are Mathlib's `IncidenceAlgebra`,
`IncidenceAlgebra.zeta`, `1` and `IncidenceAlgebra.mu`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- An abstract simplicial complex on the vertex set `V`: a collection `Δ` of finite subsets of
`V` containing every singleton and closed under taking subsets (so `∅ ∈ Δ` unless `Δ = ∅`). -/
@[enumerative_combinatorics "def_3_8_p307_simplicial_complex"]
def IsSimplicialComplex {V : Type*} (Δ : Set (Finset V)) : Prop :=
  (∀ v : V, ({v} : Finset V) ∈ Δ) ∧ ∀ F ∈ Δ, ∀ G : Finset V, G ⊆ F → G ∈ Δ

/-- The ordinary Euler characteristic `χ(Δ)`: the sum of `(-1) ^ (#F + 1) = (-1) ^ dim F` over the
nonempty faces `F` of `Δ` (p. 308, Note). So `χ(∅) = 0`, and `χ(Δ) = χ̃(Δ) + 1` when `∅ ∈ Δ`. -/
@[enumerative_combinatorics "def_3_8_p308_euler_char"]
def ordinaryEulerChar {V : Type*} (Δ : Finset (Finset V)) : ℤ :=
  ∑ F ∈ Δ with F.Nonempty, (-1) ^ (#F + 1)

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset IncidenceAlgebra

/-- `(-(ζ - 1))^k(s,u) = (-1)^k c_k(s,u)`, with `c_k(s,u)` the number of chains of length `k`
from `s` to `u`. -/
theorem neg_zeta_sub_one_pow_apply {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLE α] (k : ℕ) (s u : α) :
    ((-(zeta ℤ - 1)) ^ k : IncidenceAlgebra ℤ α) s u = (-1) ^ k * (chainCount s u k : ℤ) := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_pow, hk.neg_one_pow, one_mul, zeta_sub_one_pow_apply]
  · rw [hk.neg_pow, hk.neg_one_pow, IncidenceAlgebra.neg_apply, zeta_sub_one_pow_apply,
      neg_one_mul]

-- The locked statement keeps the book's hypothesis `s ≤ t`, which the proof does not need:
-- for `s ≰ t` both sides vanish.
set_option linter.unusedVariables false in
/-- Philip Hall's theorem for an interval: in a locally finite poset, for `s ≤ t`,
`μ(s,t) = ∑_{i ≥ 0} (-1)^i c_i`, where `c_i` is the number of chains `s = t₀ < ⋯ < tᵢ = t` of
length `i` (a chain of `[s,t]` has at most `#[s,t]` elements, so the sum stops at `#[s,t] - 1`). -/
@[enumerative_combinatorics "lem_3_8_p307_hall_interval"]
theorem mu_eq_sum_chainCount {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (s t : α) (h : s ≤ t) :
    mu ℤ s t = ∑ i ∈ range #(Icc s t), (-1) ^ i * (chainCount s t i : ℤ) := by
  classical
  set x : IncidenceAlgebra ℤ α := -(zeta ℤ - 1) with hx
  set N := #(Icc s t)
  have key : (∑ k ∈ range N, x ^ k) * zeta ℤ = 1 - x ^ N := by
    have := geom_sum_mul_neg x N
    rwa [hx, sub_neg_eq_add, add_sub_cancel] at this
  have hG : ∑ k ∈ range N, x ^ k = mu ℤ - x ^ N * mu ℤ := by
    calc ∑ k ∈ range N, x ^ k = (∑ k ∈ range N, x ^ k) * (zeta ℤ * mu ℤ) := by
          rw [zeta_mul_mu, mul_one]
      _ = mu ℤ - x ^ N * mu ℤ := by rw [← mul_assoc, key, sub_mul, one_mul]
  have hzero : (x ^ N * mu ℤ : IncidenceAlgebra ℤ α) s t = 0 := by
    rw [mul_apply]
    refine sum_eq_zero fun u hu => ?_
    have hle : #(Icc s u) ≤ N := card_le_card (Icc_subset_Icc_right (mem_Icc.1 hu).2)
    rw [hx, neg_zeta_sub_one_pow_apply]
    have : chainCount s u N = 0 := by
      have h0 := zeta_sub_one_pow_apply_eq_zero (𝕜 := ℤ) hle
      rw [zeta_sub_one_pow_apply] at h0
      exact_mod_cast h0
    simp [this]
  have hmu : mu ℤ s t = (∑ k ∈ range N, x ^ k) s t := by
    rw [hG, IncidenceAlgebra.sub_apply, hzero, sub_zero]
  rw [hmu, incidenceAlgebra_sum_apply]
  exact sum_congr rfl fun k _ => neg_zeta_sub_one_pow_apply k s t

/-- Philip Hall's theorem (Proposition 3.8.5, (3.21)): for a finite poset `P`, with `P̂` the poset
`P` with a new `0̂` and `1̂` adjoined and `cᵢ` the number of chains `0̂ = t₀ < ⋯ < tᵢ = 1̂`
of length `i` in `P̂`, `μ_P̂(0̂,1̂) = c₀ - c₁ + c₂ - c₃ + ⋯` (here `c₀ = 0`, `c₁ = 1`, and `cᵢ = 0`
for `i ≥ #P + 2`). -/
@[enumerative_combinatorics "prop_3_8_5"]
theorem mu_hat_bot_top_eq_sum_chainCount {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] :
    mu ℤ (⊥ : Hat P) ⊤ =
      ∑ i ∈ range (Fintype.card P + 2), (-1) ^ i * (chainCount (⊥ : Hat P) ⊤ i : ℤ) := by
  rw [mu_eq_sum_chainCount _ _ bot_le]
  congr 2
  rw [Icc_bot_top, card_univ]
  exact (Fintype.card_option (α := WithTop P)).trans
    (congrArg (· + 1) (Fintype.card_option (α := P)))

/-- The order complex `Δ(P)` of a finite poset, whose faces are the chains of `P`, is an
(abstract) simplicial complex on the vertex set `P`. -/
@[enumerative_combinatorics "lem_3_8_p308_order_complex_simplicial"]
theorem orderComplex_isSimplicialComplex {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableLE P] : IsSimplicialComplex (orderComplex P : Set (Finset P)) := by
  refine ⟨fun v => ?_, fun F hF G hG => ?_⟩
  · simp [orderComplex]
  · simp only [orderComplex, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hF ⊢
    exact fun x hx y hy => hF x (hG hx) y (hG hy)

/-- In a partial order, a strictly monotone map `Fin n → β` is determined by its image: `f i` is
the element of the image with exactly `i` elements of the image below it. -/
theorem strictMono_eq_of_image_univ_eq {β : Type*} [PartialOrder β] [DecidableEq β] {n : ℕ}
    {f g : Fin n → β} (hf : StrictMono f) (hg : StrictMono g)
    (h : univ.image f = univ.image g) : f = g := by
  classical
  have rank : ∀ {f : Fin n → β}, StrictMono f → ∀ i, #((univ.image f).filter (· < f i)) = i := by
    intro f hf i
    rw [filter_image, card_image_of_injective _ hf.injective]
    simp only [hf.lt_iff_lt]
    rw [filter_gt_eq_Iio, Fin.card_Iio]
  funext i
  obtain ⟨k, -, hk⟩ := mem_image.1 (h ▸ mem_image_of_mem f (mem_univ i))
  have h1 := rank hg k
  rw [← h, hk, rank hf i] at h1
  rw [← hk, Fin.ext h1.symm]

/-- In a partial order, a chain `C` (a finset of pairwise comparable elements) with `n` elements
is the image of a strictly monotone map `Fin n → β`. -/
theorem exists_strictMono_image_univ_eq {β : Type*} [PartialOrder β] [DecidableEq β] :
    ∀ (n : ℕ) (C : Finset β), (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) → #C = n →
      ∃ f : Fin n → β, StrictMono f ∧ univ.image f = C := by
  intro n
  induction n with
  | zero =>
    intro C _ hC
    exact ⟨Fin.elim0, fun a => a.elim0, by simp [card_eq_zero.1 hC]⟩
  | succ n ih =>
    intro C hch hC
    have hne : C.Nonempty := card_pos.1 (by omega)
    obtain ⟨m, hmC, hmax⟩ := Finset.exists_maximal hne
    have hlt : ∀ x ∈ C.erase m, x < m := by
      intro x hx
      obtain ⟨hxm, hxC⟩ := mem_erase.1 hx
      rcases hch x hxC m hmC with hle | hle
      · exact lt_of_le_of_ne hle hxm
      · exact absurd (le_antisymm (hmax hxC hle) hle) hxm
    obtain ⟨g, hg, hgim⟩ := ih (C.erase m)
      (fun x hx y hy => hch x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
      (by rw [card_erase_of_mem hmC, hC, Nat.add_sub_cancel])
    have hgC : ∀ i, g i < m := fun i => hlt _ (hgim ▸ mem_image_of_mem g (mem_univ i))
    refine ⟨Fin.snoc (α := fun _ => β) g m, fun a b hab => ?_, ?_⟩
    · induction b using Fin.lastCases with
      | last =>
        induction a using Fin.lastCases with
        | last => exact absurd hab (lt_irrefl _)
        | cast a => simpa using hgC a
      | cast b =>
        induction a using Fin.lastCases with
        | last => exact absurd hab (not_lt.2 (Fin.castSucc_lt_last b).le)
        | cast a => simpa using hg (Fin.castSucc_lt_castSucc_iff.1 hab)
    · ext x
      simp only [mem_image, mem_univ, true_and, Fin.exists_fin_succ', Fin.snoc_castSucc,
        Fin.snoc_last]
      have : (∃ i, g i = x) ↔ x ∈ C.erase m := by
        rw [← hgim]
        simp
      rw [this, mem_erase]
      grind

namespace Hat

variable {P : Type*} [PartialOrder P] [DecidableEq (Hat P)]

/-- The finset of `P̂` obtained from a finset `F` of `P` by adjoining `0̂` and `1̂`. -/
def withBotTop (F : Finset P) : Finset (Hat P) :=
  insert ⊥ (insert ⊤ (F.map (embed P).toEmbedding))

/-- The elements of `withBotTop F` are `0̂`, `1̂` and the elements of `F`. -/
theorem mem_withBotTop {F : Finset P} {x : Hat P} :
    x ∈ withBotTop F ↔ x = ⊥ ∨ x = ⊤ ∨ ∃ p ∈ F, embed P p = x := by
  simp [withBotTop]

/-- The bottom `0̂` lies in `withBotTop F`. -/
theorem bot_mem_withBotTop (F : Finset P) : (⊥ : Hat P) ∈ withBotTop F :=
  mem_insert_self _ _

/-- The top `1̂` lies in `withBotTop F`. -/
theorem top_mem_withBotTop (F : Finset P) : (⊤ : Hat P) ∈ withBotTop F :=
  mem_insert_of_mem (mem_insert_self _ _)

/-- An element of `P` lies in `withBotTop F` exactly when it lies in `F`. -/
theorem embed_mem_withBotTop {F : Finset P} {p : P} : embed P p ∈ withBotTop F ↔ p ∈ F := by
  rw [mem_withBotTop]
  simp [embed_ne_bot, embed_ne_top, (embed P).injective.eq_iff]

/-- `withBotTop F` has two more elements than `F`. -/
theorem card_withBotTop (F : Finset P) : #(withBotTop F) = #F + 2 := by
  rw [withBotTop, card_insert_of_notMem, card_insert_of_notMem, card_map]
  · simp [embed_ne_top]
  · simp [bot_ne_top, embed_ne_bot]

/-- Adjoining `0̂` and `1̂` to a chain of `P` gives a chain of `P̂`. -/
theorem withBotTop_chain {F : Finset P} (hF : ∀ x ∈ F, ∀ y ∈ F, x ≤ y ∨ y ≤ x) :
    ∀ x ∈ withBotTop F, ∀ y ∈ withBotTop F, x ≤ y ∨ y ≤ x := by
  intro x hx y hy
  rw [mem_withBotTop] at hx hy
  rcases hx with rfl | rfl | ⟨p, hp, rfl⟩
  · exact Or.inl bot_le
  · exact Or.inr le_top
  rcases hy with rfl | rfl | ⟨q, hq, rfl⟩
  · exact Or.inr bot_le
  · exact Or.inl le_top
  simpa using hF p hp q hq

end Hat

/-- For a finite poset `P` and `i ∈ ℕ`, the chains `0̂ = t₀ < ⋯ < tᵢ = 1̂` of length `i` in `P̂`
correspond to the chains `{t₁, …, t_{i-1}}` of `P` with `i - 1` elements (the faces of `Δ(P)`
of dimension `i - 2`). -/
theorem chainCount_hat_bot_top {P : Type*} [PartialOrder P] [Fintype P] [DecidableLE P]
    (i : ℕ) : chainCount (⊥ : Hat P) ⊤ i = #{F ∈ orderComplex P | #F + 1 = i} := by
  classical
  let Φ : {f : Fin (i + 1) → Hat P // StrictMono f ∧ f 0 = ⊥ ∧ f (Fin.last i) = ⊤} →
      Finset P := fun f => univ.filter fun p => Hat.embed P p ∈ univ.image f.1
  have hΦ : ∀ f, univ.image f.1 = Hat.withBotTop (Φ f) := by
    intro f
    ext x
    rcases Hat.eq_bot_or_eq_top_or_exists_eq_embed x with rfl | rfl | ⟨p, rfl⟩
    · simp only [Hat.mem_withBotTop, true_or, iff_true]
      exact mem_image.2 ⟨0, mem_univ _, f.2.2.1⟩
    · simp only [Hat.mem_withBotTop, true_or, or_true, iff_true]
      exact mem_image.2 ⟨_, mem_univ _, f.2.2.2⟩
    · rw [Hat.embed_mem_withBotTop]
      simp [Φ]
  have hmem : ∀ f, Φ f ∈ {F ∈ orderComplex P | #F + 1 = i} := by
    intro f
    simp only [mem_filter, orderComplex, mem_univ, true_and]
    constructor
    · intro p hp q hq
      simp only [Φ, mem_filter, mem_univ, true_and, mem_image] at hp hq
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      rw [← (Hat.embed P).le_iff_le, ← (Hat.embed P).le_iff_le, ← ha, ← hb]
      exact (le_total a b).imp (fun h => f.2.1.monotone h) (fun h => f.2.1.monotone h)
    · have h1 := card_image_of_injective univ f.2.1.injective
      rw [hΦ, Hat.card_withBotTop, card_univ, Fintype.card_fin] at h1
      omega
  rw [chainCount]
  refine (Nat.card_eq_of_bijective
    (fun f => (⟨Φ f, hmem f⟩ : {F // F ∈ {F ∈ orderComplex P | #F + 1 = i}})) ⟨?_, ?_⟩).trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
  · intro f g hfg
    simp only [Subtype.mk.injEq] at hfg
    exact Subtype.ext (strictMono_eq_of_image_univ_eq f.2.1 g.2.1 (by rw [hΦ, hΦ, hfg]))
  · rintro ⟨F, hF⟩
    simp only [mem_filter, orderComplex, mem_univ, true_and] at hF
    obtain ⟨f, hf, hfim⟩ :=
      exists_strictMono_image_univ_eq (i + 1) (Hat.withBotTop F) (Hat.withBotTop_chain hF.1)
        (by rw [Hat.card_withBotTop, ← hF.2])
    have hb : f 0 = ⊥ := by
      obtain ⟨k, -, hk⟩ := mem_image.1 (hfim ▸ Hat.bot_mem_withBotTop F)
      exact le_bot_iff.1 (hk ▸ hf.monotone (Fin.zero_le k))
    have ht : f (Fin.last i) = ⊤ := by
      obtain ⟨k, -, hk⟩ := mem_image.1 (hfim ▸ Hat.top_mem_withBotTop F)
      exact top_le_iff.1 (hk ▸ hf.monotone (Fin.le_last k))
    refine ⟨⟨f, hf, hb, ht⟩, Subtype.ext ?_⟩
    ext p
    simp only [Φ, mem_filter, mem_univ, true_and]
    rw [hfim, Hat.embed_mem_withBotTop]

/-- Proposition 3.8.6: for a finite poset `P`, `μ_P̂(0̂,1̂)` equals the reduced Euler
characteristic `χ̃(Δ(P))` of the order complex of `P`. -/
@[enumerative_combinatorics "prop_3_8_6"]
theorem mu_hat_bot_top_eq_reducedEulerChar {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] :
    mu ℤ (⊥ : Hat P) ⊤ = reducedEulerChar (orderComplex P) := by
  rw [mu_hat_bot_top_eq_sum_chainCount, reducedEulerChar]
  simp_rw [chainCount_hat_bot_top]
  calc ∑ i ∈ range (Fintype.card P + 2), (-1) ^ i * (#{F ∈ orderComplex P | #F + 1 = i} : ℤ)
      = ∑ i ∈ range (Fintype.card P + 2), ∑ F ∈ orderComplex P,
          if #F + 1 = i then (-1 : ℤ) ^ i else 0 := by
        refine sum_congr rfl fun i _ => ?_
        rw [card_filter]
        push_cast
        rw [mul_sum]
        exact sum_congr rfl fun F _ => by split_ifs <;> simp
    _ = ∑ F ∈ orderComplex P, ∑ i ∈ range (Fintype.card P + 2),
          if #F + 1 = i then (-1 : ℤ) ^ i else 0 := sum_comm
    _ = ∑ F ∈ orderComplex P, (-1) ^ (#F + 1) := by
        refine sum_congr rfl fun F _ => ?_
        rw [sum_ite_eq, if_pos]
        exact mem_range.2 (by have := card_le_univ F; omega)

/-- `μ_P̂(0̂,1̂)` is Mathlib's Euler characteristic `IncidenceAlgebra.eulerChar` of the bounded
order `P̂`. -/
@[enumerative_combinatorics "lem_3_8_p308_mu_hat_eulerChar"]
theorem mu_hat_bot_top_eq_incidenceAlgebra_eulerChar {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] : mu ℤ (⊥ : Hat P) ⊤ = IncidenceAlgebra.eulerChar ℤ (Hat P) :=
  rfl

end EnumerativeCombinatorics
