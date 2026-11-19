/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.ModularLattice
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusAlgebra

/-!
# The Möbius function of a semimodular lattice (Section 3.10)

A finite semimodular lattice is a finite lattice satisfying condition (ii) of Proposition 3.3.2,
which is Mathlib's `IsWeakUpperModularLattice`. Its Möbius function alternates in sign
(Proposition 3.10.1), by induction on intervals using the dual of Weisner's theorem and (3.33).

A finite lattice is a lattice with `[BoundedOrder L] [LocallyFiniteOrder L]` (then `L = [0̂, 1̂]`
is finite), with `[Fintype L]` added where a statement sums over all of `L`, or `[Finite L]` where
no Möbius function occurs.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset IncidenceAlgebra

/-- Covers in the interval `[s, t]` are covers in the ambient order. -/
theorem _root_.Set.Icc.coe_covBy_coe_iff {M : Type*} [Preorder M] {s t : M} {x y : Set.Icc s t} :
    (x : M) ⋖ y ↔ x ⋖ y :=
  Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Icc s t))
    (by rw [OrderEmbedding.coe_subtype, Subtype.range_coe]; exact Set.ordConnected_Icc)

/-- In a weakly upper modular lattice with no infinite chains, `a ⊓ b ⋖ b` implies
`a ⋖ a ⊔ b`: the cover is pushed up a maximal chain from `a ⊓ b` to `a`. -/
theorem covBy_sup_of_inf_covBy_of_wellFounded {α : Type*} [Lattice α] [WellFoundedLT α]
    [WellFoundedGT α] [IsWeakUpperModularLattice α] {a b : α} (h : a ⊓ b ⋖ b) :
    a ⋖ a ⊔ b := by
  suffices H : ∀ m a b : α, a ⊓ b = m → m ⋖ b → a ⋖ a ⊔ b from H _ a b rfl h
  intro m
  induction m using WellFoundedGT.induction with
  | _ m ih =>
    intro a b hm h
    rcases (inf_le_left : a ⊓ b ≤ a).eq_or_lt with hma | hma
    · have hab : a ≤ b := hma ▸ inf_le_right
      rwa [sup_eq_right.2 hab, ← hma, hm]
    · rw [hm] at hma
      obtain ⟨c, hmc, hca⟩ := exists_covBy_le_of_lt hma
      have hcb : c ⊓ b = m :=
        le_antisymm (hm ▸ inf_le_inf_right b hca) (le_inf hmc.le (hm ▸ inf_le_right))
      have h1 : c ⋖ c ⊔ b :=
        covBy_sup_of_inf_covBy_of_inf_covBy_left (hcb ▸ hmc) (hcb ▸ h)
      have hab : ¬ b ≤ a := fun hba => h.ne (by rw [← hm, inf_eq_right.2 hba])
      have hac : a ⊓ (c ⊔ b) = c := by
        have hle : c ≤ a ⊓ (c ⊔ b) := le_inf hca le_sup_left
        rcases h1.eq_or_eq hle inf_le_right with h2 | h2
        · exact h2
        · exact absurd ((le_sup_right.trans h2.ge).trans inf_le_left) hab
      have := ih c hmc.lt a (c ⊔ b) hac (hac ▸ h1)
      rwa [← sup_assoc, sup_eq_left.2 hca] at this

/-- Every interval `[s, t]` of a semimodular lattice is a semimodular lattice: covers in the convex
sublattice `[s, t]` are covers in the whole lattice. -/
@[enumerative_combinatorics "lem_3_10_p317_interval_semimodular"]
theorem isWeakUpperModularLattice_Icc {M : Type*} [Lattice M] [IsWeakUpperModularLattice M]
    (s t : M) : IsWeakUpperModularLattice (Set.Icc s t) := by
  refine ⟨fun {a b} ha hb => ?_⟩
  rw [← Set.Icc.coe_covBy_coe_iff] at ha hb ⊢
  exact covBy_sup_of_inf_covBy_of_inf_covBy_left ha hb

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The dual form of Weisner's theorem (Corollary 3.9.3): if `a ≠ 0̂` in a finite lattice, then
`∑_{t : t ⊔ a = 1̂} μ(0̂, t) = 0`. -/
@[enumerative_combinatorics "lem_3_10_p317_weisner_dual"]
theorem sum_mu_bot_of_sup_eq_top [Fintype L] [DecidableEq L] [LocallyFiniteOrder L] {a : L}
    (ha : a ≠ ⊥) :
    ∑ t with t ⊔ a = ⊤, mu ℤ (⊥ : L) t = 0 := by
  refine Eq.trans ?_ (sum_mu_top_of_inf_eq_bot (L := Lᵒᵈ) (a := OrderDual.toDual a)
    (by simpa using ha))
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv OrderDual.toDual _ _ (fun t => ?_)
  rw [show (⊤ : Lᵒᵈ) = OrderDual.toDual (⊥ : L) from rfl, mu_toDual]
  exact if_congr (OrderDual.toDual_inj (a := t ⊔ a) (b := ⊤)).symm rfl rfl

/-- In a finite semimodular lattice, if `a` is an atom and `t ⊔ a = 1̂`, then either `t = 1̂`, or
`t ⊓ a = 0̂` and `t` is a coatom. -/
@[enumerative_combinatorics "lem_3_10_p317_atom_sup_coatom"]
theorem eq_top_or_isCoatom_of_sup_atom_eq_top [Finite L] [IsWeakUpperModularLattice L] {a t : L}
    (ha : IsAtom a) (h : t ⊔ a = ⊤) : t = ⊤ ∨ (t ⊓ a = ⊥ ∧ IsCoatom t) := by
  by_cases hat : a ≤ t
  · exact Or.inl (by rwa [sup_eq_left.2 hat] at h)
  · have hb : t ⊓ a = ⊥ :=
      (ha.le_iff.1 inf_le_right).resolve_right fun h' => hat (h' ▸ inf_le_left)
    refine Or.inr ⟨hb, covBy_top_iff.1 ?_⟩
    rw [← h]
    exact covBy_sup_of_inf_covBy_of_wellFounded (hb ▸ ha.bot_covBy)

/-- Along a chain `f 0 ≤ f 1 ≤ ⋯ ≤ f n`, `f` is monotone on `[0, n]`. -/
theorem le_of_le_succ_chain {M : Type*} [Preorder M] {f : ℕ → M} {n : ℕ}
    (hf : ∀ i < n, f i ≤ f (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hf j (by omega))

/-- Prepending `a ⋖ b` to a chain of covers from `b` to `t` of length `k` gives one from `a` to
`t` of length `k + 1`. -/
theorem exists_covBy_chain_cons {M : Type*} [Preorder M] {a b t : M} {k : ℕ} {h : ℕ → M}
    (hab : a ⋖ b) (h0 : h 0 = b) (hk : h k = t) (hh : ∀ i < k, h i ⋖ h (i + 1)) :
    ∃ g : ℕ → M, g 0 = a ∧ g (k + 1) = t ∧ ∀ i < k + 1, g i ⋖ g (i + 1) := by
  refine ⟨fun i => if i = 0 then a else h (i - 1), by simp, by simpa using hk, ?_⟩
  intro i hi
  rcases i with _ | i
  · simpa [h0] using hab
  · simpa using hh i (by omega)

/-- In a locally finite order, any `s ≤ t` are joined by a chain of covers. -/
theorem exists_covBy_chain {M : Type*} [PartialOrder M] [LocallyFiniteOrder M] {s t : M}
    (h : s ≤ t) : ∃ n, ∃ f : ℕ → M, f 0 = s ∧ f n = t ∧ ∀ i < n, f i ⋖ f (i + 1) := by
  induction hc : (Finset.Icc s t).card using Nat.strong_induction_on generalizing s with
  | _ k ih =>
  rcases h.eq_or_lt with rfl | hlt
  · exact ⟨0, fun _ => s, rfl, rfl, by simp⟩
  obtain ⟨u, hsu, hut⟩ := exists_covBy_le_of_lt hlt
  obtain ⟨n, f, h0, hn, hf⟩ :=
    ih _ (hc ▸ Finset.card_lt_card (Finset.Icc_ssubset_Icc_left h hsu.lt le_rfl)) hut rfl
  exact ⟨n + 1, exists_covBy_chain_cons hsu h0 hn hf⟩

/-- **Jordan–Dedekind chain condition.** In a weakly upper modular lattice with finite intervals,
any two chains of covers from `s` to `t` have the same length. -/
theorem covBy_chain_length_eq {M : Type*} [Lattice M] [LocallyFiniteOrder M]
    [IsWeakUpperModularLattice M] {s t : M} {n m : ℕ} {f g : ℕ → M} (hf0 : f 0 = s)
    (hfn : f n = t) (hf : ∀ i < n, f i ⋖ f (i + 1)) (hg0 : g 0 = s) (hgm : g m = t)
    (hg : ∀ i < m, g i ⋖ g (i + 1)) : n = m := by
  induction hc : (Finset.Icc s t).card using Nat.strong_induction_on
    generalizing s n m f g with
  | _ k ih =>
  have hst : s ≤ t := by
    rw [← hf0, ← hfn]
    exact le_of_le_succ_chain (fun i hi => (hf i hi).le) (Nat.zero_le n) le_rfl
  have hcard : ∀ u, s < u → (Finset.Icc u t).card < k := fun u hu =>
    hc ▸ Finset.card_lt_card (Finset.Icc_ssubset_Icc_left hst hu le_rfl)
  rcases n with _ | n <;> rcases m with _ | m
  · rfl
  · exfalso
    have h1 : g 1 ≤ g (m + 1) :=
      le_of_le_succ_chain (fun i hi => (hg i hi).le) (by omega) le_rfl
    have := (hg 0 (by omega)).lt
    exact lt_irrefl _ (this.trans_le (h1.trans (le_of_eq (by rw [hgm, ← hfn, hf0, hg0]))))
  · exfalso
    have h1 : f 1 ≤ f (n + 1) :=
      le_of_le_succ_chain (fun i hi => (hf i hi).le) (by omega) le_rfl
    have := (hf 0 (by omega)).lt
    exact lt_irrefl _ (this.trans_le (h1.trans (le_of_eq (by rw [hfn, ← hgm, hg0, hf0]))))
  · congr 1
    have hx : s ⋖ f 1 := hf0 ▸ hf 0 (by omega)
    have hy : s ⋖ g 1 := hg0 ▸ hg 0 (by omega)
    have hxt : f 1 ≤ t := hfn ▸ le_of_le_succ_chain (fun i hi => (hf i hi).le) (by omega) le_rfl
    have hyt : g 1 ≤ t := hgm ▸ le_of_le_succ_chain (fun i hi => (hg i hi).le) (by omega) le_rfl
    have hf' : ∀ i < n, f (i + 1) ⋖ f (i + 1 + 1) := fun i hi => hf (i + 1) (by omega)
    have hg' : ∀ i < m, g (i + 1) ⋖ g (i + 1 + 1) := fun i hi => hg (i + 1) (by omega)
    by_cases hxy : f 1 = g 1
    · exact ih _ (hcard _ hx.lt) (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) rfl hfn hf'
        hxy.symm hgm hg' rfl
    have hinf : f 1 ⊓ g 1 = s := by
      rcases hx.eq_or_eq (le_inf hx.le hy.le) inf_le_left with h | h
      · exact h
      · rcases hy.eq_or_eq hx.le (inf_eq_left.1 h) with h' | h'
        · exact absurd h' hx.lt.ne'
        · exact absurd h' hxy
    have hxz : f 1 ⋖ f 1 ⊔ g 1 :=
      IsWeakUpperModularLattice.covBy_sup_of_inf_covBy_covBy (hinf ▸ hx) (hinf ▸ hy)
    have hyz : g 1 ⋖ f 1 ⊔ g 1 := CovBy.sup_of_inf_of_inf_right (hinf ▸ hx) (hinf ▸ hy)
    obtain ⟨l, e, he0, hel, he⟩ := exists_covBy_chain (sup_le hxt hyt)
    obtain ⟨p, hp0, hpl, hp⟩ := exists_covBy_chain_cons hxz he0 hel he
    obtain ⟨q, hq0, hql, hq⟩ := exists_covBy_chain_cons hyz he0 hel he
    have h1 : n = l + 1 :=
      ih _ (hcard _ hx.lt) (f := fun i => f (i + 1)) rfl hfn hf' hp0 hpl hp rfl
    have h2 : m = l + 1 :=
      ih _ (hcard _ hy.lt) (f := fun i => g (i + 1)) rfl hgm hg' hq0 hql hq rfl
    omega

/-- In a weakly upper modular lattice with finite intervals, a strictly increasing chain
`q 0 < ⋯ < q k` inside `[s, t]` is no longer than any chain of covers from `s` to `t`. -/
theorem le_of_strictChain_of_covBy_chain {M : Type*} [Lattice M] [LocallyFiniteOrder M]
    [IsWeakUpperModularLattice M] {k : ℕ} {q : ℕ → M} (hq : ∀ i < k, q i < q (i + 1))
    {s t : M} {n : ℕ} {f : ℕ → M} (hs : s ≤ q 0) (ht : q k ≤ t) (hf0 : f 0 = s)
    (hfn : f n = t) (hf : ∀ i < n, f i ⋖ f (i + 1)) : k ≤ n := by
  induction k generalizing q s n f with
  | zero => exact Nat.zero_le n
  | succ k ih =>
    obtain ⟨u, hsu, hu⟩ := exists_covBy_le_of_lt (hs.trans_lt (hq 0 (by omega)))
    have hut : u ≤ t :=
      hu.trans ((le_of_le_succ_chain (fun i hi => (hq i hi).le) (by omega) le_rfl).trans ht)
    obtain ⟨l, g, hg0, hgl, hg⟩ := exists_covBy_chain hut
    obtain ⟨p, hp0, hpl, hp⟩ := exists_covBy_chain_cons hsu hg0 hgl hg
    have h1 : k ≤ l := ih (q := fun i => q (i + 1)) (fun i hi => hq (i + 1) (by omega)) hu ht
      hg0 hgl hg
    have h2 : n = l + 1 := covBy_chain_length_eq hf0 hfn hf hp0 hpl hp
    omega

/-- In a weakly upper modular lattice with finite intervals, the length of `[s, t]` is the length
of any chain of covers from `s` to `t`. -/
theorem intervalLength_eq_of_covBy_chain {M : Type*} [Lattice M] [LocallyFiniteOrder M]
    [IsWeakUpperModularLattice M] {s t : M} {n : ℕ} {f : ℕ → M} (hf0 : f 0 = s)
    (hfn : f n = t) (hf : ∀ i < n, f i ⋖ f (i + 1)) : intervalLength s t = n := by
  have hmem : ∀ i ≤ n, f i ∈ Set.Icc s t := fun i hi =>
    ⟨hf0 ▸ le_of_le_succ_chain (fun i hi => (hf i hi).le) (Nat.zero_le i) hi,
      hfn ▸ le_of_le_succ_chain (fun i hi => (hf i hi).le) hi le_rfl⟩
  have hk : Order.krullDim (Set.Icc s t) = n := by
    apply le_antisymm
    · refine iSup_le fun p => ?_
      let q : ℕ → M := fun i => if h : i ≤ p.length then (p ⟨i, by omega⟩).1 else t
      have hq : ∀ i < p.length, q i < q (i + 1) := fun i hi => by
        simp only [q, dif_pos hi.le, dif_pos (Nat.succ_le_of_lt hi)]
        exact p.step ⟨i, hi⟩
      exact_mod_cast le_of_strictChain_of_covBy_chain hq
        (by simp only [q, dif_pos (Nat.zero_le _)]; exact (p _).2.1)
        (by simp only [q, dif_pos le_rfl]; exact (p _).2.2) hf0 hfn hf
    · exact Order.LTSeries.length_le_krullDim
        (⟨n, fun i => ⟨f i, hmem i (by omega)⟩, fun i => (hf i i.2).lt⟩ : LTSeries (Set.Icc s t))
  simp [intervalLength, posetLength, hk]

/-- The length identity of the proof of Proposition 3.10.1: in a semimodular lattice with finite
intervals, if `s ≤ c ⋖ t` then `ℓ(s, c) + 1 = ℓ(s, t)`. -/
theorem intervalLength_add_one_of_covBy {M : Type*} [Lattice M] [LocallyFiniteOrder M]
    [IsWeakUpperModularLattice M] {s c t : M} (hsc : s ≤ c) (hct : c ⋖ t) :
    intervalLength s c + 1 = intervalLength s t := by
  obtain ⟨n, f, hf0, hfn, hf⟩ := exists_covBy_chain hsc
  have hg : ∀ i < n + 1, (fun i => if i ≤ n then f i else t) i ⋖
      (fun i => if i ≤ n then f i else t) (i + 1) := fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simpa [hi.le, Nat.succ_le_of_lt hi] using hf i hi
    · simpa [hfn] using hct
  rw [intervalLength_eq_of_covBy_chain hf0 hfn hf,
    intervalLength_eq_of_covBy_chain (f := fun i => if i ≤ n then f i else t) (by simpa using hf0)
      (by simp) hg]

open Classical in
/-- (3.33): in a finite semimodular lattice with an atom `a`,
`μ(0̂, 1̂) = -∑ μ(0̂, t)`, the sum over the coatoms `t` with `t ≱ a`. -/
@[enumerative_combinatorics "lem_3_10_p317_mu_coatoms"]
theorem mu_bot_top_eq_neg_sum_coatoms [Fintype L] [DecidableEq L] [LocallyFiniteOrder L]
    [IsWeakUpperModularLattice L] {a : L} (ha : IsAtom a) :
    mu ℤ (⊥ : L) ⊤ = -∑ t with IsCoatom t ∧ ¬ a ≤ t, mu ℤ (⊥ : L) t := by
  have h := sum_mu_bot_of_sup_eq_top (L := L) ha.ne_bot
  have hfilter : ({t | t ⊔ a = ⊤} : Finset L) =
      insert ⊤ ({t | IsCoatom t ∧ ¬ a ≤ t} : Finset L) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro ht
      rcases eq_top_or_isCoatom_of_sup_atom_eq_top ha ht with h1 | ⟨h2, h3⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h3, fun hat => ha.ne_bot ?_⟩
        rw [← h2, inf_eq_right.mpr hat]
    · rintro (rfl | ⟨h1, h2⟩)
      · exact top_sup_eq a
      · exact h1.lt_iff.mp (left_lt_sup.2 h2)
  have hnot : (⊤ : L) ∉ ({t | IsCoatom t ∧ ¬ a ≤ t} : Finset L) := fun h' =>
    (Finset.mem_filter.1 h').2.1.ne_top rfl
  rw [hfilter, Finset.sum_insert hnot] at h
  linarith

/-- The Möbius function of the interval `[s, t]`, regarded as a poset, agrees with that of the
ambient poset: `μ_{[s,t]}(x, y) = μ(x, y)`. Any locally finite order structure on `[s, t]` will do,
since its intervals are determined by the order. -/
theorem mu_Icc_coe {M : Type*} [PartialOrder M] [LocallyFiniteOrder M] [DecidableEq M] {s t : M}
    [LocallyFiniteOrder (Set.Icc s t)] [DecidableEq (Set.Icc s t)] (x y : Set.Icc s t) :
    mu ℤ x y = mu ℤ (x : M) y := by
  induction h : #(Ico (x : M) y) using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rw [mu_apply, mu_apply]
    by_cases hxy : x = y
    · simp [hxy]
    have hxy' : (x : M) ≠ y := fun h => hxy (Subtype.ext h)
    rw [if_neg hxy, if_neg hxy']
    congr 1
    refine Finset.sum_bij (fun z _ => (z : M)) ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_Ico] at hz ⊢
      exact ⟨Subtype.coe_le_coe.2 hz.1, Subtype.coe_lt_coe.2 hz.2⟩
    · intro z₁ _ z₂ _ h
      exact Subtype.ext h
    · intro w hw
      rw [mem_Ico] at hw
      refine ⟨⟨w, x.2.1.trans hw.1, hw.2.le.trans y.2.2⟩, ?_, rfl⟩
      rw [mem_Ico]
      exact ⟨Subtype.coe_le_coe.1 hw.1, Subtype.coe_lt_coe.1 hw.2⟩
    · intro z hz
      rw [mem_Ico] at hz
      refine ih _ ?_ z rfl
      rw [← h]
      refine Finset.card_lt_card ⟨Finset.Ico_subset_Ico_right
        (Subtype.coe_le_coe.2 hz.2.le), fun hsub => ?_⟩
      have hz' : (z : M) ∈ Ico (x : M) y :=
        mem_Ico.2 ⟨Subtype.coe_le_coe.2 hz.1, Subtype.coe_lt_coe.2 hz.2⟩
      exact lt_irrefl _ (mem_Ico.1 (hsub hz')).2

/-- An interval `[s, s]` has length `0`. -/
theorem intervalLength_self {M : Type*} [PartialOrder M] (s : M) : intervalLength s s = 0 := by
  have : Unique (Set.Icc s s) :=
    { default := ⟨s, le_rfl, le_rfl⟩
      uniq := fun x => Subtype.ext (le_antisymm x.2.2 x.2.1) }
  simp [intervalLength, posetLength, Order.krullDim_eq_zero_of_unique]

-- The locked statement keeps the section's `[BoundedOrder L]` (a finite lattice has `0̂` and `1̂`)
-- although the proof does not use it, so the unused-section-variable linter is silenced here.
set_option linter.unusedSectionVars false in
/-- **Proposition 3.10.1.** The Möbius function of a finite semimodular lattice alternates in
sign: `(-1) ^ ℓ(s, t) μ(s, t) ≥ 0` for all `s ≤ t`. -/
@[enumerative_combinatorics "prop_3_10_1"]
theorem mu_alternates_of_isWeakUpperModularLattice [DecidableEq L] [LocallyFiniteOrder L]
    [IsWeakUpperModularLattice L] : MobiusAlternates L := by
  classical
  intro s t hst
  induction h : #(Icc s t) using Nat.strong_induction_on generalizing t with
  | _ n ih =>
  rcases hst.eq_or_lt with rfl | hlt
  · simp [intervalLength_self]
  have : Fact (s ≤ t) := ⟨hst⟩
  have : IsWeakUpperModularLattice (Set.Icc s t) := isWeakUpperModularLattice_Icc s t
  have hne : (⊥ : Set.Icc s t) ≠ ⊤ := fun e => hlt.ne (by
    simpa using congrArg Subtype.val e)
  obtain ⟨a, ha, -⟩ := (Finite.to_isAtomic.eq_bot_or_exists_atom_le (⊤ : Set.Icc s t)).resolve_left
    hne.symm
  have h33 := mu_bot_top_eq_neg_sum_coatoms (L := Set.Icc s t) ha
  rw [mu_Icc_coe, Set.Icc.coe_bot, Set.Icc.coe_top] at h33
  rw [h33, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun c hc => ?_
  rw [Finset.mem_filter] at hc
  have hcov : (c : L) ⋖ t := by
    simpa using Set.Icc.coe_covBy_coe_iff.2 (covBy_top_iff.2 hc.2.1)
  have hlen := intervalLength_add_one_of_covBy c.2.1 hcov
  rw [mu_Icc_coe, Set.Icc.coe_bot, ← hlen, pow_succ]
  have hc' := ih #(Icc s (c : L)) (h ▸ Finset.card_lt_card
    (Finset.Icc_ssubset_Icc_right hst le_rfl hcov.lt)) c c.2.1 rfl
  nlinarith [hc']

end EnumerativeCombinatorics
