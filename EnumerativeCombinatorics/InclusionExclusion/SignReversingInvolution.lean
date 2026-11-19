/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Definitions

/-!
# Sign-reversing involutions (Section 2.6)

The bijective proof of the identity (2.30), the involution `τ` behind it, and the fixed-point count
(2.31) of a sign-reversing involution, from Section 2.6 of Stanley's *Enumerative Combinatorics*,
Vol. 1, with the sets `M`, `N`, `N'` and the maps `σ`, `τ` of that proof. Sign-reversing
involutions, the involution-principle map `g` of (2.32) and the sieve-equivalence map `h` of (2.33)
are in `EnumerativeCombinatorics.Definitions`.

Objects of the sieve have properties in a finite totally ordered set `S`; the properties of `x` are
`P x : Finset S`. A triple `(x, Y, Z)` is an element of `A × Finset S × Finset S`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section Triples

variable {A S : Type*} [Fintype A] [Fintype S] [LinearOrder S] (P : A → Finset S)

/-- The set `M` of objects having none of the properties. -/
@[enumerative_combinatorics "def_2_6_p242_no_property"]
def noPropertySet : Finset A := {x | P x = ∅}

/-- The set `N` of triples `(x, Y, Z)` such that `x` has exactly the properties `Z`, `Y ⊆ Z` and
`#Y` is odd. -/
@[enumerative_combinatorics "def_2_6_p242_odd_triples"]
def oddTriples : Finset (A × Finset S × Finset S) :=
  {t | P t.1 = t.2.2 ∧ t.2.1 ⊆ t.2.2 ∧ Odd t.2.1.card}

/-- The set `N'` of triples `(x, Y, Z)` such that `x` has exactly the properties `Z`, `Y ⊆ Z` and
`#Y` is even. -/
@[enumerative_combinatorics "def_2_6_p242_even_triples"]
def evenTriples : Finset (A × Finset S × Finset S) :=
  {t | P t.1 = t.2.2 ∧ t.2.1 ⊆ t.2.2 ∧ Even t.2.1.card}

/-- The map `σ : M ⊔ N → N'`: `σ x = (x, ∅, ∅)`, and on a triple `(x, Y, Z)` with `i = min Z` it
removes `i` from `Y` when `i ∈ Y` (that is, `min Y = min Z`) and inserts it otherwise. -/
@[enumerative_combinatorics "def_2_6_p242_sigma"]
def sieveSigma : A ⊕ (A × Finset S × Finset S) → A × Finset S × Finset S
  | .inl x => (x, ∅, ∅)
  | .inr t =>
    if h : t.2.2.Nonempty then
      if t.2.2.min' h ∈ t.2.1 then (t.1, t.2.1.erase (t.2.2.min' h), t.2.2)
      else (t.1, insert (t.2.2.min' h) t.2.1, t.2.2)
    else t

/-- The map `τ = σ ∪ σ⁻¹` on triples, `(x, ∅, ∅)` identified with `x ∈ M`: it toggles `min Z` in
`Y`, and fixes the triples with `Z = ∅`. -/
@[enumerative_combinatorics "def_2_6_p242_tau"]
def sieveTau (t : A × Finset S × Finset S) : A × Finset S × Finset S :=
  if h : t.2.2.Nonempty then
    if t.2.2.min' h ∈ t.2.1 then (t.1, t.2.1.erase (t.2.2.min' h), t.2.2)
    else (t.1, insert (t.2.2.min' h) t.2.1, t.2.2)
  else t

end Triples

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

section Triples

variable {A S : Type*} [Fintype A] [Fintype S] [LinearOrder S] (P : A → Finset S)

omit [Fintype A] [Fintype S] in
/-- On a triple `(x, Y, Z)`, `σ` keeps `x` and `Z`. -/
private lemma sieveSigma_inr_fst_snd_snd {t : A × Finset S × Finset S} :
    (sieveSigma (.inr t)).1 = t.1 ∧ (sieveSigma (.inr t)).2.2 = t.2.2 := by
  simp only [sieveSigma]
  split_ifs <;> simp

omit [Fintype A] [Fintype S] in
/-- On a triple `(x, Y, Z)` with `Z` nonempty, `σ` toggles `min Z` in `Y`: it keeps `Y ⊆ Z` and
flips the parity of `#Y`. -/
private lemma sieveSigma_inr_subset_even_iff {t : A × Finset S × Finset S} (hne : t.2.2.Nonempty)
    (hYZ : t.2.1 ⊆ t.2.2) :
    (sieveSigma (.inr t)).2.1 ⊆ t.2.2 ∧
      (Even (sieveSigma (.inr t)).2.1.card ↔ ¬ Even t.2.1.card) := by
  have hmin := t.2.2.min'_mem hne
  simp only [sieveSigma, dif_pos hne]
  split_ifs with hi
  · refine ⟨(erase_subset _ _).trans hYZ, ?_⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (card_pos.mpr ⟨_, hi⟩).ne'
    rw [card_erase_of_mem hi, hn, Nat.add_sub_cancel, Nat.even_add_one, not_not]
  · exact ⟨insert_subset hmin hYZ, by rw [card_insert_of_notMem hi, Nat.even_add_one]⟩

omit [Fintype A] [Fintype S] in
/-- `σ` applied twice to a triple with `Z` nonempty is the identity. -/
private lemma sieveSigma_inr_sieveSigma_inr {t : A × Finset S × Finset S} (hne : t.2.2.Nonempty) :
    sieveSigma (.inr (sieveSigma (.inr t))) = t := by
  obtain ⟨x, Y, Z⟩ := t
  simp only at hne
  by_cases hi : Z.min' hne ∈ Y
  · simp [sieveSigma, hne, hi, insert_erase hi]
  · simp [sieveSigma, hne, hi, erase_insert hi]

private lemma nonempty_of_mem_oddTriples {t : A × Finset S × Finset S} (ht : t ∈ oddTriples P) :
    t.2.2.Nonempty := by
  obtain ⟨-, hYZ, hodd⟩ := by simpa [oddTriples] using ht
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hodd.pos
  exact ⟨y, hYZ hy⟩

/-- `σ` is a bijection from `M ⊔ N` onto `N'`. -/
@[enumerative_combinatorics "lem_2_6_p242_sigma_bijective"]
theorem bijOn_sieveSigma :
    Set.BijOn (sieveSigma (A := A) (S := S))
      ↑((noPropertySet P).disjSum (oddTriples P)) ↑(evenTriples P) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | t) h
    · have h : P x = ∅ := by simpa [noPropertySet] using h
      simp [sieveSigma, evenTriples, h]
    · -- `σ` maps an odd triple to an even triple.
      have ht : t ∈ oddTriples P := by simpa using h
      obtain ⟨hP, hYZ, hodd⟩ := by simpa [oddTriples] using ht
      have hne := nonempty_of_mem_oddTriples P ht
      obtain ⟨h1, h3⟩ := sieveSigma_inr_fst_snd_snd (t := t)
      obtain ⟨hsub, hev⟩ := sieveSigma_inr_subset_even_iff hne hYZ
      refine mem_coe.2 ?_
      simp only [evenTriples, mem_filter, mem_univ, true_and, h1, h3]
      exact ⟨hP, hsub, hev.mpr (Nat.not_even_iff_odd.mpr hodd)⟩
  · have hne : ∀ t ∈ oddTriples P, t.2.2.Nonempty := fun _ => nonempty_of_mem_oddTriples P
    rintro (x | t) h (x' | t') h' he
    · simp only [sieveSigma, Prod.mk.injEq] at he
      rw [he.1]
    · have := congrArg (fun u => u.2.2) he
      simp only [sieveSigma_inr_fst_snd_snd.2] at this
      simp only [sieveSigma] at this
      exact absurd this.symm (hne t' (by simpa using h')).ne_empty
    · have := congrArg (fun u => u.2.2) he
      simp only [sieveSigma_inr_fst_snd_snd.2] at this
      simp only [sieveSigma] at this
      exact absurd this (hne t (by simpa using h)).ne_empty
    · rw [← sieveSigma_inr_sieveSigma_inr (hne t (by simpa using h)),
        ← sieveSigma_inr_sieveSigma_inr (hne t' (by simpa using h')), he]
  · intro t ht
    obtain ⟨hP, hYZ, hev⟩ := by simpa [evenTriples] using ht
    by_cases hne : t.2.2.Nonempty
    · obtain ⟨h1, h3⟩ := sieveSigma_inr_fst_snd_snd (t := t)
      obtain ⟨hsub, hev'⟩ := sieveSigma_inr_subset_even_iff hne hYZ
      refine ⟨.inr (sieveSigma (.inr t)), ?_, sieveSigma_inr_sieveSigma_inr hne⟩
      rw [mem_coe, inr_mem_disjSum]
      simp only [oddTriples, mem_filter, mem_univ, true_and, h1, h3]
      exact ⟨hP, hsub, Nat.not_even_iff_odd.mp fun h => hev'.mp h hev⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      have hY : t.2.1 = ∅ := subset_empty.mp (hne ▸ hYZ)
      refine ⟨.inl t.1, by simpa [noPropertySet, hP] using hne, ?_⟩
      obtain ⟨x, Y, Z⟩ := t
      simp_all [sieveSigma]

/-- Summing `f_≥(Y)` over the `Y` with `q #Y` is summing `w x` over the triples `(x, Y, P x)` with
`Y ⊆ P x` and `q #Y`. -/
private lemma sum_weightAtLeast_eq_sum_triples {G : Type*} [AddCommMonoid G] (w : A → G)
    (q : ℕ → Prop) [DecidablePred q] :
    ∑ Y : Finset S with q Y.card, weightAtLeast P w Y =
      ∑ t : A × Finset S × Finset S with P t.1 = t.2.2 ∧ t.2.1 ⊆ t.2.2 ∧ q t.2.1.card, w t.1 := by
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ite_and, sum_ite_eq, mem_univ, if_true, weightAtLeast,
    sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  split_ifs with h <;> simp

/-- Equation (2.30): `f_=(∅) + ∑_{#Y odd} f_≥(Y) = ∑_{#Y even} f_≥(Y)`, here for any weight `w`
(the book's counts are `w = 1`). -/
@[enumerative_combinatorics "lem_2_6_p242_eq_2_30"]
theorem sum_none_add_sum_odd_eq_sum_even {G : Type*} [AddCommMonoid G] (w : A → G) :
    weightExact P w ∅ + ∑ Y : Finset S with Odd Y.card, weightAtLeast P w Y =
      ∑ Y : Finset S with Even Y.card, weightAtLeast P w Y := by
  rw [sum_weightAtLeast_eq_sum_triples P w Odd, sum_weightAtLeast_eq_sum_triples P w Even]
  change ∑ x ∈ noPropertySet P, w x + ∑ t ∈ oddTriples P, w t.1 = ∑ t ∈ evenTriples P, w t.1
  rw [← sum_sumElim]
  have h := bijOn_sieveSigma P
  refine sum_nbij sieveSigma (fun a ha => h.mapsTo ha) h.injOn h.surjOn ?_
  rintro (x | t) -
  · rfl
  · exact congrArg w sieveSigma_inr_fst_snd_snd.1.symm

/-- A triple `(x, Y, Z)` lies in `N ∪ N'` if and only if `x` has exactly the properties `Z` and
`Y ⊆ Z`. -/
theorem mem_oddTriples_union_evenTriples [DecidableEq A] {t : A × Finset S × Finset S} :
    t ∈ oddTriples P ∪ evenTriples P ↔ P t.1 = t.2.2 ∧ t.2.1 ⊆ t.2.2 := by
  simp only [oddTriples, evenTriples, mem_union, mem_filter, mem_univ, true_and]
  have := Nat.even_or_odd t.2.1.card
  tauto

omit [Fintype A] [Fintype S] in
/-- A triple `(x, Y, Z)` is fixed by `τ` if and only if `Z = ∅`. -/
theorem sieveTau_eq_self_iff {t : A × Finset S × Finset S} :
    sieveTau t = t ↔ t.2.2 = ∅ := by
  obtain ⟨x, Y, Z⟩ := t
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp [sieveTau]
  · simp only [sieveTau, hZ, dite_true, hZ.ne_empty, iff_false]
    split_ifs with hm
    · simp [Prod.ext_iff, Finset.erase_eq_self, hm]
    · simp [Prod.ext_iff, Finset.insert_eq_self, hm]

/-- `τ` is a sign-reversing involution of `N ∪ N'`, the positive part being `N'`. -/
@[enumerative_combinatorics "lem_2_6_p242_tau"]
theorem isSignReversingInvolution_sieveTau [DecidableEq A] :
    IsSignReversingInvolution (oddTriples P ∪ evenTriples P) (fun t => Even t.2.1.card)
      (sieveTau (A := A) (S := S)) where
  mapsTo := by
    rintro ⟨x, Y, Z⟩ ht
    rw [mem_oddTriples_union_evenTriples] at ht ⊢
    obtain ⟨hP, hYZ⟩ := ht
    unfold sieveTau
    split_ifs with hZ hm
    · exact ⟨hP, (Y.erase_subset _).trans hYZ⟩
    · exact ⟨hP, insert_subset (Z.min'_mem hZ) hYZ⟩
    · exact ⟨hP, hYZ⟩
  involutive := by
    rintro ⟨x, Y, Z⟩ -
    unfold sieveTau
    split_ifs <;> simp_all [insert_erase]
  sign_reversing := by
    rintro ⟨x, Y, Z⟩ - hne
    unfold sieveTau at hne ⊢
    split_ifs at hne ⊢ with hZ hm
    · simp only [card_erase_of_mem hm]
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (card_pos.2 ⟨_, hm⟩).ne'
      rw [hn, Nat.add_sub_cancel, Nat.even_add_one, not_not]
    · simp only [card_insert_of_notMem hm, Nat.even_add_one]
    · exact absurd rfl hne
  fixed_pos := by
    rintro ⟨x, Y, Z⟩ ht hfix
    rw [mem_oddTriples_union_evenTriples] at ht
    rw [sieveTau_eq_self_iff] at hfix
    obtain ⟨-, hYZ⟩ := ht
    simp only at hfix hYZ ⊢
    rw [hfix, subset_empty] at hYZ
    simp [hYZ]

/-- The fixed points of `τ` in `N ∪ N'` are the triples `(x, ∅, ∅)` with `x ∈ M`. -/
@[enumerative_combinatorics "lem_2_6_p242_tau_fixed"]
theorem filter_sieveTau_eq_self [DecidableEq A] :
    {t ∈ oddTriples P ∪ evenTriples P | sieveTau t = t} =
      (noPropertySet P).image fun x => (x, (∅ : Finset S), (∅ : Finset S)) := by
  ext ⟨x, Y, Z⟩
  simp only [mem_filter, mem_oddTriples_union_evenTriples, sieveTau_eq_self_iff, mem_image,
    noPropertySet, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hP, hYZ⟩, rfl⟩
    exact ⟨x, hP, rfl, (subset_empty.1 hYZ).symm, rfl⟩
  · rintro ⟨y, hy, rfl, rfl, rfl⟩
    exact ⟨⟨hy, subset_rfl⟩, rfl⟩

end Triples

/-- Equation (2.31): for a sign-reversing involution `τ` of `X`, `#Fix(τ) = ∑_{x ∈ X} w(x)` with
`w = 1` on `X⁺` and `w = -1` on `X⁻`. -/
@[enumerative_combinatorics "lem_2_6_p243_card_fix"]
theorem IsSignReversingInvolution.card_fixed_eq_sum {ι : Type*} [DecidableEq ι] {X : Finset ι}
    {pos : ι → Prop} [DecidablePred pos] {τ : ι → ι} (h : IsSignReversingInvolution X pos τ) :
    (#{x ∈ X | τ x = x} : ℤ) = ∑ x ∈ X, if pos x then 1 else -1 := by
  rw [← sum_filter_add_sum_filter_not X (fun x => τ x = x)]
  have hfix : ∑ x ∈ X with τ x = x, (if pos x then (1 : ℤ) else -1) = #{x ∈ X | τ x = x} := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hxX, hτx⟩ := mem_filter.1 hx
    simp [h.fixed_pos x hxX hτx]
  have hrest : ∑ x ∈ X with ¬τ x = x, (if pos x then (1 : ℤ) else -1) = 0 := by
    refine sum_involution (fun x _ => τ x) (fun x hx => ?_) (fun x hx _ => (mem_filter.1 hx).2)
      (fun x hx => ?_) (fun x hx => h.involutive x (mem_filter.1 hx).1)
    · obtain ⟨hxX, hτx⟩ := mem_filter.1 hx
      by_cases hp : pos x <;> simp [hp, h.sign_reversing x hxX hτx]
    · obtain ⟨hxX, hτx⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨h.mapsTo x hxX, fun hc => hτx ?_⟩
      have hinv := h.involutive x hxX
      rwa [hc] at hinv
  rw [hfix, hrest, add_zero]

end EnumerativeCombinatorics
