/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib
public import EnumerativeCombinatorics.Poset.Basic

/-!
# The Möbius inversion formula (Section 3.7)

The Möbius function `μ` of a locally finite poset is Mathlib's `IncidenceAlgebra.mu`, the inverse
of `ζ` (`IncidenceAlgebra.mu_mul_zeta`, `IncidenceAlgebra.zeta_mul_mu`), defined by the
recursion (3.15). This file states that its values are integers cast into the coefficient ring,
that `μ(s,u)` depends only on the isomorphism type of the interval `[s,u]`, that `μ` may be
computed inside the interval `[s,t]`, and the Möbius inversion formula (Proposition 3.7.1) with
its dual form (Proposition 3.7.2), both as equivalences.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset IncidenceAlgebra

variable {𝕜 α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

omit [DecidableEq α] in
/-- For `x ∈ [s,u)`, the interval `[s,x)` has fewer elements than `[s,u)`; this is the measure
along which the recursion defining `μ` descends. -/
theorem card_Ico_lt_card_Ico_of_mem {s u x : α} (hx : x ∈ Ico s u) :
    #(Ico s x) < #(Ico s u) := by
  rw [mem_Ico] at hx
  refine card_lt_card ((ssubset_iff_of_subset (Ico_subset_Ico_right hx.2.le)).2 ⟨x, ?_, ?_⟩)
  · simp [hx.1, hx.2]
  · simp

/-- Off the relation `≤`, the Möbius function vanishes. -/
theorem mu_eq_zero_of_not_le [AddCommGroup 𝕜] [One 𝕜] {a b : α} (h : ¬ a ≤ b) :
    mu 𝕜 a b = 0 :=
  apply_eq_zero_of_not_le h _

/-- Over any ring `𝕜`, the Möbius function takes integer values: `μ_𝕜(s,u)` is the image of
`μ_ℤ(s,u)` in `𝕜`. -/
@[enumerative_combinatorics "lem_3_7_p303_mu_intcast"]
theorem mu_intCast [Ring 𝕜] (s u : α) : mu 𝕜 s u = ((mu ℤ s u : ℤ) : 𝕜) := by
  induction h : #(Ico s u) using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rw [mu_apply, mu_apply (𝕜 := ℤ)]
    split_ifs
    · simp
    · push_cast
      congr 1
      refine sum_congr rfl fun x hx => ?_
      exact ih _ (h ▸ card_Ico_lt_card_Ico_of_mem hx) x rfl

omit [DecidableEq α] in
/-- An order isomorphism carries `[a,b)` onto `[e a, e b)`. -/
theorem map_Ico_orderIso {β : Type*} [PartialOrder β] [LocallyFiniteOrder β]
    (e : α ≃o β) (a b : α) :
    (Ico a b).map e.toEquiv.toEmbedding = Ico (e a) (e b) := by
  ext w
  simp only [mem_map_equiv, mem_Ico]
  rw [← e.le_iff_le, ← e.lt_iff_lt]
  simp

/-- The Möbius function is invariant under order isomorphisms of locally finite posets. -/
theorem mu_orderIso_apply [AddCommGroup 𝕜] [One 𝕜] {β : Type*} [PartialOrder β]
    [LocallyFiniteOrder β] [DecidableEq β] (e : α ≃o β) (a b : α) :
    mu 𝕜 (e a) (e b) = mu 𝕜 a b := by
  induction h : #(Ico a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    rw [mu_apply, mu_apply (a := a)]
    simp only [e.injective.eq_iff]
    split_ifs
    · rfl
    · rw [← map_Ico_orderIso e, sum_map]
      congr 1
      refine sum_congr rfl fun x hx => ?_
      exact ih _ (h ▸ card_Ico_lt_card_Ico_of_mem hx) x rfl

/-- The Möbius function of the subposet `[s,t]` agrees with that of `P`: for `x, y ∈ [s,t]`,
`μ_{[s,t]}(x,y) = μ_P(x,y)`. -/
@[enumerative_combinatorics "lem_3_7_p303_mu_interval"]
theorem mu_Icc_subtype [Ring 𝕜] [DecidableLE α] {s t : α} (x y : Set.Icc s t) :
    mu 𝕜 x y = mu 𝕜 (x : α) (y : α) := by
  induction h : #(Ico x y) using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rw [mu_apply, mu_apply (a := (x : α))]
    simp only [Subtype.ext_iff]
    split_ifs
    · rfl
    · rw [← map_subtype_embedding_Ico _ x y
        (fun _ _ _ hac hcb ha hb => ⟨ha.1.trans hac, hcb.trans hb.2⟩), sum_map]
      congr 1
      refine sum_congr rfl fun z hz => ?_
      exact ih _ (h ▸ card_Ico_lt_card_Ico_of_mem hz) z rfl

/-- For `s ≤ t`, `μ_P(s,t) = μ_{[s,t]}(0̂,1̂)`: the Möbius value of an interval is the Möbius
value between the bottom and top elements of the interval regarded as a poset. -/
@[enumerative_combinatorics "lem_3_7_p303_mu_interval_bot_top"]
theorem mu_Icc_bot_top [Ring 𝕜] [DecidableLE α] {s t : α} [Fact (s ≤ t)] :
    mu 𝕜 (⊥ : Set.Icc s t) ⊤ = mu 𝕜 s t := by
  simpa using mu_Icc_subtype (𝕜 := 𝕜) (⊥ : Set.Icc s t) ⊤

/-- `μ(s,u)` depends only on the poset `[s,u]`: an order isomorphism `[s,u] ≅ [s',u']`, with
`s, u` in `P` and `s', u'` in a possibly different locally finite poset `Q`, gives
`μ_P(s,u) = μ_Q(s',u')`. -/
@[enumerative_combinatorics "lem_3_7_p303_mu_congr"]
theorem mu_eq_of_orderIso [Ring 𝕜] {β : Type*} [PartialOrder β] [LocallyFiniteOrder β]
    [DecidableEq β] {s u : α} {s' u' : β} (e : Set.Icc s u ≃o Set.Icc s' u') :
    mu 𝕜 s u = mu 𝕜 s' u' := by
  classical
  by_cases hsu : s ≤ u
  · have hsu' : s' ≤ u' := by
      obtain ⟨_, h⟩ := e ⟨s, le_rfl, hsu⟩
      exact h.1.trans h.2
    have : Fact (s ≤ u) := ⟨hsu⟩
    have : Fact (s' ≤ u') := ⟨hsu'⟩
    rw [← mu_Icc_bot_top, ← mu_Icc_bot_top (s := s'), ← mu_orderIso_apply e, e.map_bot,
      e.map_top]
  · have hsu' : ¬ s' ≤ u' := fun h' => by
      obtain ⟨_, h⟩ := e.symm ⟨s', le_rfl, h'⟩
      exact hsu (h.1.trans h.2)
    rw [mu_eq_zero_of_not_le hsu, mu_eq_zero_of_not_le hsu']

/-- The identity `ζ * μ = 1` evaluated at `(u,t)`: `∑_{u ≤ s ≤ t} μ(s,t) = δ(u,t)`. -/
theorem sum_Icc_mu_left [Ring 𝕜] (u t : α) :
    ∑ s ∈ Icc u t, mu 𝕜 s t = if u = t then 1 else 0 :=
  IncidenceAlgebra.sum_Icc_mu_left u t

/-- The identity `μ * ζ = 1` evaluated at `(u,t)`: `∑_{u ≤ s ≤ t} μ(u,s) = δ(u,t)`. -/
theorem sum_Icc_mu_right [Ring 𝕜] (u t : α) :
    ∑ s ∈ Icc u t, mu 𝕜 u s = if u = t then 1 else 0 :=
  IncidenceAlgebra.sum_Icc_mu_right u t

/-- **Möbius inversion formula** (Proposition 3.7.1). Let `P` be a poset in which every
principal order ideal `Λ_t` is finite, and `f, g : P → 𝕜` with `𝕜` a ring. Then
`g(t) = ∑_{s ≤ t} f(s)` for all `t` if and only if `f(t) = ∑_{s ≤ t} g(s) μ(s,t)` for all `t`. -/
@[enumerative_combinatorics "prop_3_7_1"]
theorem moebius_inversion_Iic_iff [Ring 𝕜] [LocallyFiniteOrderBot α] (f g : α → 𝕜) :
    (∀ t, g t = ∑ s ∈ Iic t, f s) ↔ ∀ t, f t = ∑ s ∈ Iic t, g s * mu 𝕜 s t := by
  have swap : ∀ (t : α) (F : α → α → 𝕜),
      ∑ s ∈ Iic t, ∑ u ∈ Iic s, F s u = ∑ u ∈ Iic t, ∑ s ∈ Icc u t, F s u := fun t F =>
    sum_comm' fun s u => by
      simp only [mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2, h1⟩, h2.trans h1⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨h2, h1⟩⟩
  constructor
  · intro h t
    symm
    calc ∑ s ∈ Iic t, g s * mu 𝕜 s t
        = ∑ s ∈ Iic t, ∑ u ∈ Iic s, f u * mu 𝕜 s t := by simp_rw [h, sum_mul]
      _ = ∑ u ∈ Iic t, f u * (if u = t then 1 else 0) := by
        rw [swap]
        simp_rw [← mul_sum, sum_Icc_mu_left]
      _ = f t := by simp
  · intro h t
    symm
    calc ∑ s ∈ Iic t, f s
        = ∑ s ∈ Iic t, ∑ u ∈ Iic s, g u * mu 𝕜 u s := by
          simp_rw [sum_congr rfl fun s _ => h s]
      _ = ∑ u ∈ Iic t, g u * (if u = t then 1 else 0) := by
        rw [swap]
        simp_rw [← mul_sum, sum_Icc_mu_right]
      _ = g t := by simp

/-- **Möbius inversion formula, dual form** (Proposition 3.7.2). Let `P` be a poset in which
every principal dual order ideal `V_s` is finite, and `f, g : P → 𝕜` with `𝕜` a ring. Then
`g(s) = ∑_{t ≥ s} f(t)` for all `s` if and only if `f(s) = ∑_{t ≥ s} μ(s,t) g(t)` for all `s`. -/
@[enumerative_combinatorics "prop_3_7_2"]
theorem moebius_inversion_Ici_iff [Ring 𝕜] [LocallyFiniteOrderTop α] (f g : α → 𝕜) :
    (∀ s, g s = ∑ t ∈ Ici s, f t) ↔ ∀ s, f s = ∑ t ∈ Ici s, mu 𝕜 s t * g t := by
  have swap : ∀ (s : α) (F : α → α → 𝕜),
      ∑ t ∈ Ici s, ∑ u ∈ Ici t, F t u = ∑ u ∈ Ici s, ∑ t ∈ Icc s u, F t u := fun s F =>
    sum_comm' fun t u => by
      simp only [mem_Ici, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h1.trans h2⟩, fun ⟨h, _⟩ => h⟩
  constructor
  · intro h s
    symm
    calc ∑ t ∈ Ici s, mu 𝕜 s t * g t
        = ∑ t ∈ Ici s, ∑ u ∈ Ici t, mu 𝕜 s t * f u := by simp_rw [h, mul_sum]
      _ = ∑ u ∈ Ici s, (if s = u then 1 else 0) * f u := by
        rw [swap]
        simp_rw [← sum_mul, sum_Icc_mu_right]
      _ = f s := by simp
  · intro h s
    symm
    calc ∑ t ∈ Ici s, f t
        = ∑ t ∈ Ici s, ∑ u ∈ Ici t, mu 𝕜 t u * g u := by
          simp_rw [sum_congr rfl fun t _ => h t]
      _ = ∑ u ∈ Ici s, (if s = u then 1 else 0) * g u := by
        rw [swap]
        simp_rw [← sum_mul, sum_Icc_mu_left]
      _ = g s := by simp

end EnumerativeCombinatorics
