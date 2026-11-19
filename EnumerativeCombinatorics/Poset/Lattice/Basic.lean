/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.Poset.Graded

/-!
# Lattices (Section 3.3)

Lattices and semilattices as properties of a poset, Proposition 3.3.1 (a finite meet-semilattice
with `1̂` is a lattice), Proposition 3.3.2 (the two equivalent definitions of a finite semimodular
lattice), the rank characterisation (3.6) and the modular law (3.7) of finite modular lattices,
and Proposition 3.3.3 (a finite semimodular lattice is relatively complemented if and only if it
is atomic), from Section 3.3 of Stanley, *Enumerative Combinatorics* Vol. 1. Proposition 3.3.1 is
also given as a construction: the lattice structure on a finite meet-semilattice with `1̂`, and
the partition lattice `Π_S` it gives.

The book's semimodular lattices are Mathlib's `IsWeakUpperModularLattice`, its lower semimodular
lattices Mathlib's `IsWeakLowerModularLattice`, and its atomic lattices Mathlib's `IsAtomistic`.

The definitions `IsLatticePoset` (every pair of elements has a join and a meet) and
`IsMeetSemilatticePoset`, `IsJoinSemilatticePoset` (every pair has a meet, a join) are in
`EnumerativeCombinatorics.Definitions`.

## Main definitions

* `latticeOfFiniteSemilatticeInf`: the lattice of Proposition 3.3.1.
* `instLatticeFinpartition`: `Π_S` is a lattice.

## Main statements

* `isLatticePoset_of_finite_of_isMeetSemilatticePoset`: Proposition 3.3.1.
* `exists_isGradedOfRank_and_posetRank_inf_add_posetRank_sup_le_iff`: Proposition 3.3.2.
* `isWeakModular_iff_exists_isGradedOfRank_and_posetRank_add_eq`: (3.6).
* `isWeakModular_iff_forall_sup_inf_eq`: (3.7).
* `isRelativelyComplemented_iff_isAtomistic`: Proposition 3.3.3.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- **Proposition 3.3.1** (p. 286), as a structure: a finite meet-semilattice with a `1̂` is a
lattice, the join being `s ∨ t = ⋀ {u : u ≥ s, u ≥ t}`. It extends the given meet. -/
noncomputable abbrev latticeOfFiniteSemilatticeInf (α : Type*) [Finite α] [SemilatticeInf α]
    [OrderTop α] : Lattice α :=
  { ‹SemilatticeInf α› with
    sup := fun a b => by
      classical
      haveI := Fintype.ofFinite α
      exact ({u | a ≤ u ∧ b ≤ u} : Finset α).inf id
    le_sup_left := fun a b => by
      classical
      let := Fintype.ofFinite α
      exact Finset.le_inf fun u hu => (Finset.mem_filter.1 hu).2.1
    le_sup_right := fun a b => by
      classical
      let := Fintype.ofFinite α
      exact Finset.le_inf fun u hu => (Finset.mem_filter.1 hu).2.2
    sup_le := fun a b c hac hbc => by
      classical
      let := Fintype.ofFinite α
      exact Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ c, hac, hbc⟩) }

/-- The partition lattice `Π_S` (Mathlib has only its meet), via Proposition 3.3.1. -/
noncomputable instance instLatticeFinpartition {β : Type*} [DecidableEq β] (S : Finset β) :
    Lattice (Finpartition S) :=
  latticeOfFiniteSemilatticeInf _

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

variable {α : Type*}

section Poset

variable [PartialOrder α]

/-- Least upper bounds in `P` are greatest lower bounds in `P*` (p. 285): `u` is a least upper
bound of `A` in `P` if and only if it is a greatest lower bound of `A` in the dual `Pᵒᵈ`. -/
@[enumerative_combinatorics "lem_3_3_p285_dual_lub"]
theorem isLUB_iff_isGLB_toDual {A : Set α} {u : α} :
    IsLUB A u ↔ IsGLB (OrderDual.ofDual ⁻¹' A) (OrderDual.toDual u) :=
  Iff.rfl

/-- In a meet-semilattice every finite nonempty subset has a greatest lower bound (p. 286). -/
@[enumerative_combinatorics "lem_3_3_p286_finite_meet"]
theorem IsMeetSemilatticePoset.exists_isGLB (hP : IsMeetSemilatticePoset α) {A : Set α}
    (hA : A.Finite) (hne : A.Nonempty) : ∃ m, IsGLB A m := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert a s _ _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, by simp⟩
    obtain ⟨m, hm⟩ := ih hs
    obtain ⟨u, hu⟩ := hP a m
    refine ⟨u, ?_, fun b hb => hu.2 ?_⟩
    · rintro x (rfl | hx)
      · exact hu.1 (by simp)
      · exact (hu.1 (by simp)).trans (hm.1 hx)
    · rintro x (rfl | rfl)
      · exact hb (Set.mem_insert _ _)
      · exact hm.2 fun y hy => hb (Set.mem_insert_of_mem _ hy)

/-- In a finite poset, a maximal chain of the interval `[u,v]` can be listed as
`u = c₀ ⋖ c₁ ⋖ ⋯ ⋖ c_k = v`. -/
theorem exists_strictMono_covBy_of_isMaxChain_Icc [Finite α] {u v : α} (huv : u ≤ v) {C : Set α}
    (hC : C ⊆ Set.Icc u v) (hmax : IsMaxChain (· ≤ ·) (((↑) : Set.Icc u v → α) ⁻¹' C)) :
    ∃ (k : ℕ) (c : Fin (k + 1) → α), StrictMono c ∧ c 0 = u ∧ c (Fin.last k) = v ∧
      (∀ i : Fin k, c i.castSucc ⋖ c i.succ) ∧ Set.range c = C := by
  classical
  have hchain : IsChain (· ≤ ·) C := by
    intro x hx y hy hxy
    exact hmax.1 (show (⟨x, hC hx⟩ : Set.Icc u v) ∈ _ from hx)
      (show (⟨y, hC hy⟩ : Set.Icc u v) ∈ _ from hy) (fun h => hxy (congrArg (·.1) h))
  -- an element of `[u,v]` comparable with all of `C` lies in `C`, by maximality
  have hins : ∀ z (hz : z ∈ Set.Icc u v), (∀ x ∈ C, x ≤ z ∨ z ≤ x) → z ∈ C := by
    intro z hz hcomp
    have ht : IsChain (· ≤ ·) (insert (⟨z, hz⟩ : Set.Icc u v) ((↑) ⁻¹' C)) :=
      hmax.1.insert fun b hb _ => (hcomp b.1 hb).symm
    have := hmax.2 ht (Set.subset_insert _ _)
    exact (this ▸ Set.mem_insert _ _ : (⟨z, hz⟩ : Set.Icc u v) ∈ ((↑) ⁻¹' C : Set (Set.Icc u v)))
  have huC : u ∈ C := hins u ⟨le_rfl, huv⟩ fun x hx => Or.inr (hC hx).1
  have hvC : v ∈ C := hins v ⟨huv, le_rfl⟩ fun x hx => Or.inl (hC hx).2
  -- list the chain `C` in increasing order
  let : LinearOrder C := hchain.linearOrder
  have : Fintype C := Fintype.ofFinite C
  have hcard : Fintype.card C = Fintype.card C - 1 + 1 := by
    have : 0 < Fintype.card C := Fintype.card_pos_iff.2 ⟨⟨u, huC⟩⟩
    omega
  set k := Fintype.card C - 1
  let e : Fin (k + 1) ≃o C := Fintype.orderIsoFinOfCardEq C hcard
  let c : Fin (k + 1) → α := fun i => (e i).1
  have hmono : StrictMono c := fun i j hij => e.strictMono hij
  have hcC : ∀ i, c i ∈ C := fun i => (e i).2
  have hmemC : ∀ x (hx : x ∈ C), c (e.symm ⟨x, hx⟩) = x := fun x hx => by simp [c]
  refine ⟨k, c, hmono, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ (hC (hcC 0)).1
    rw [← hmemC u huC]
    exact hmono.monotone (Fin.zero_le _)
  · refine le_antisymm (hC (hcC _)).2 ?_
    rw [← hmemC v hvC]
    exact hmono.monotone (Fin.le_last _)
  · intro i
    refine ⟨hmono Fin.castSucc_lt_succ, fun z h1 h2 => ?_⟩
    have hz : z ∈ Set.Icc u v := ⟨(hC (hcC _)).1.trans h1.le, h2.le.trans (hC (hcC _)).2⟩
    have hzC : z ∈ C := hins z hz fun x hx => by
      rw [← hmemC x hx]
      rcases le_or_gt (e.symm ⟨x, hx⟩) i.castSucc with hj | hj
      · exact Or.inl ((hmono.monotone hj).trans h1.le)
      · rw [Fin.castSucc_lt_iff_succ_le] at hj
        exact Or.inr (h2.le.trans (hmono.monotone hj))
    rw [← hmemC z hzC] at h1 h2
    have a1 := hmono.lt_iff_lt.1 h1
    have a2 := hmono.lt_iff_lt.1 h2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at a1 a2
    omega
  · ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hcC i, fun hx => ⟨_, hmemC x hx⟩⟩

/-- A saturated chain `u = c₀ ⋖ c₁ ⋖ ⋯ ⋖ c_k = v` is a maximal chain of the interval `[u,v]`. -/
theorem isMaxChain_Icc_of_strictMono_covBy {u v : α} {k : ℕ} {c : Fin (k + 1) → α}
    (hmono : StrictMono c) (h0 : c 0 = u) (hlast : c (Fin.last k) = v)
    (hcov : ∀ i : Fin k, c i.castSucc ⋖ c i.succ) :
    IsMaxChain (· ≤ ·) (((↑) : Set.Icc u v → α) ⁻¹' Set.range c) := by
  refine ⟨?_, fun t ht hsub => Set.Subset.antisymm hsub fun z hz => ?_⟩
  · rintro ⟨x, hx⟩ ⟨i, rfl⟩ ⟨y, hy⟩ ⟨j, rfl⟩ _
    exact (le_total i j).imp (fun h => hmono.monotone h) (fun h => hmono.monotone h)
  by_contra hzC
  have hzC' : ∀ i, c i ≠ z.1 := fun i h => hzC ⟨i, h⟩
  have hcomp : ∀ i, c i ≤ z.1 ∨ z.1 ≤ c i := by
    intro i
    have hci : c i ∈ Set.Icc u v := ⟨h0 ▸ hmono.monotone (Fin.zero_le _),
      hlast ▸ hmono.monotone (Fin.le_last _)⟩
    exact ht (hsub (show (⟨c i, hci⟩ : Set.Icc u v) ∈ _ from ⟨i, rfl⟩)) hz
      (fun h => hzC' i (congrArg (·.1) h))
  -- `z` lies strictly above every `c i`, in particular above `c k = v`
  have key : ∀ i : Fin (k + 1), c i < z.1 := by
    intro i
    induction i using Fin.induction with
    | zero => exact lt_of_le_of_ne (h0 ▸ z.2.1) (hzC' 0)
    | succ i ih =>
      rcases hcomp i.succ with h | h
      · exact lt_of_le_of_ne h (hzC' _)
      · exact absurd (lt_of_le_of_ne h (Ne.symm (hzC' _))) ((hcov i).2 ih)
  exact (key (Fin.last k)).not_ge (hlast ▸ z.2.2)

/-- The maximal chains of an interval (p. 286): for `u ≤ v` in a finite poset, a subset `C` of
`[u,v]` is a maximal chain of the subposet `[u,v]` if and only if its elements can be listed as
`u = c₀ < c₁ < ⋯ < c_k = v` with `c_{i-1} ⋖ c_i` for `1 ≤ i ≤ k`. -/
@[enumerative_combinatorics "lem_3_3_p286_max_chain_Icc"]
theorem isMaxChain_Icc_iff [Finite α] {u v : α} (huv : u ≤ v) {C : Set α}
    (hC : C ⊆ Set.Icc u v) :
    IsMaxChain (· ≤ ·) (((↑) : Set.Icc u v → α) ⁻¹' C) ↔
      ∃ (k : ℕ) (c : Fin (k + 1) → α), StrictMono c ∧ c 0 = u ∧ c (Fin.last k) = v ∧
        (∀ i : Fin k, c i.castSucc ⋖ c i.succ) ∧ Set.range c = C :=
  ⟨exists_strictMono_covBy_of_isMaxChain_Icc huv hC, by
    rintro ⟨k, c, hmono, h0, hlast, hcov, rfl⟩
    exact isMaxChain_Icc_of_strictMono_covBy hmono h0 hlast hcov⟩

/-- In a finite preorder every element has finite height. -/
theorem height_lt_top_of_finite {β : Type*} [Preorder β] [Finite β] (x : β) :
    Order.height x < ⊤ := by
  refine lt_of_le_of_lt (Order.height_le (n := Nat.card β) fun p _ => ?_) (ENat.natCast_lt_top _)
  have := Nat.card_le_card_of_injective p.toFun p.strictMono.injective
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact_mod_cast (by omega : p.length ≤ Nat.card β)

/-- In a finite preorder every element has finite coheight. -/
theorem coheight_lt_top_of_finite {β : Type*} [Preorder β] [Finite β] (x : β) :
    Order.coheight x < ⊤ := by
  simpa using height_lt_top_of_finite (OrderDual.toDual x)

/-- In a finite poset every element has finite height. -/
theorem height_ne_top_of_finite_poset [Finite α] (x : α) : Order.height x ≠ ⊤ :=
  (height_lt_top_of_finite x).ne

/-- In a finite graded poset the rank is strictly increasing (p. 286): `s < t` implies
`ρ(s) < ρ(t)`. -/
@[enumerative_combinatorics "lem_3_3_p286_rank_lt"]
theorem posetRank_lt_posetRank_of_lt [Finite α] (hP : ∃ n, IsGradedOfRank α n) {s t : α}
    (hst : s < t) : posetRank s < posetRank t := by
  -- finiteness alone suffices; the grading is not needed
  obtain ⟨_, _⟩ := hP
  unfold posetRank
  have h1 := height_ne_top_of_finite_poset s
  have h2 := height_ne_top_of_finite_poset t
  have := Order.height_strictMono hst (lt_top_iff_ne_top.2 h1)
  lift Order.height s to ℕ using h1 with a
  lift Order.height t to ℕ using h2 with b
  simpa using this

/-- In a finite poset every element has finite coheight. -/
theorem coheight_ne_top_of_finite_poset [Finite α] (x : α) : Order.coheight x ≠ ⊤ :=
  (coheight_lt_top_of_finite x).ne

/-- In a finite poset graded of rank `n`, if `s ⩿ t` then a maximal chain through `s` and `t`
bounds `n + 1` by `height s + #{s, t} + coheight t`. -/
theorem IsGradedOfRank.le_height_add_encard_add_coheight [Finite α] {n : ℕ}
    (hP : IsGradedOfRank α n) {s t : α} (hst : s ⩿ t) :
    (n : ℕ∞) + 1 ≤ Order.height s + ({s, t} : Set α).encard + Order.coheight t := by
  obtain ⟨M, hM, hstM⟩ := (IsChain.pair (r := (· ≤ ·)) hst.le).exists_maxChain
  have hsM : s ∈ M := hstM (Set.mem_insert _ _)
  have htM : t ∈ M := hstM (Set.mem_insert_of_mem _ rfl)
  have hsub : M ⊆ (M ∩ Set.Iio s) ∪ {s, t} ∪ (M ∩ Set.Ioi t) := by
    intro c hc
    by_cases hcs : c = s
    · exact Or.inl (Or.inr (Or.inl hcs))
    by_cases hct : c = t
    · exact Or.inl (Or.inr (Or.inr hct))
    rcases hM.1 hc hsM hcs with h | h
    · exact Or.inl (Or.inl ⟨hc, lt_of_le_of_ne h hcs⟩)
    rcases hM.1 hc htM hct with h' | h'
    · exact absurd (lt_of_le_of_ne h' hct) (hst.2 (lt_of_le_of_ne h (Ne.symm hcs)))
    · exact Or.inr ⟨hc, lt_of_le_of_ne h' (Ne.symm hct)⟩
  have hlow : (M ∩ Set.Iio s).encard ≤ Order.height s :=
    encard_le_height_of_isChain_of_forall_lt (Set.toFinite _)
      (hM.1.mono Set.inter_subset_left) fun d hd => hd.2
  have hup : (M ∩ Set.Ioi t).encard ≤ Order.coheight t := by
    rw [← Order.height_toDual]
    exact encard_le_height_of_isChain_of_forall_lt (α := αᵒᵈ) (Set.toFinite _)
      (hM.1.mono Set.inter_subset_left).symm fun d hd => hd.2
  calc (n : ℕ∞) + 1 = M.encard := (hP M hM).symm
    _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ (M ∩ Set.Iio s ∪ {s, t}).encard + (M ∩ Set.Ioi t).encard := Set.encard_union_le _ _
    _ ≤ (M ∩ Set.Iio s).encard + ({s, t} : Set α).encard + (M ∩ Set.Ioi t).encard := by
      gcongr
      exact Set.encard_union_le _ _
    _ ≤ _ := by gcongr

/-- In a finite poset `P` graded of rank `n`, `ρ(s) + ρ*(s) = n` for every `s`, where
`ρ*(s) = coheight s` is the length of the longest chain starting at `s`. -/
theorem IsGradedOfRank.height_add_coheight [Finite α] {n : ℕ} (hP : IsGradedOfRank α n)
    (s : α) : Order.height s + Order.coheight s = n := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (height_ne_top_of_finite_poset s)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (coheight_ne_top_of_finite_poset s)
  obtain ⟨p, hpl, hpn⟩ := Order.exists_series_of_height_eq_coe s ha.symm
  obtain ⟨u, huh, hun⟩ := Order.exists_series_of_coheight_eq_coe s hb.symm
  rw [← ha, ← hb]
  apply le_antisymm
  · -- a longest chain ending at `s` followed by a longest chain starting at `s`
    let q := p.smash u (hpl.trans huh.symm)
    obtain ⟨M, hM, hqM⟩ := (LTSeries.strictMono q).monotone.isChain_range.exists_maxChain
    have h1 := ((LTSeries.strictMono q).injective.encard_range).trans (Set.encard_le_encard hqM)
    rw [hP M hM, ENat.card_eq_coe_fintype_card, Fintype.card_fin, RelSeries.smash_length,
      hpn, hun] at h1
    norm_cast at h1
    exact_mod_cast (by omega : a + b ≤ n)
  · -- a maximal chain through `s`
    have h := hP.le_height_add_encard_add_coheight (WCovBy.refl s)
    rw [Set.pair_eq_singleton, Set.encard_singleton, ← ha, ← hb] at h
    norm_cast at h
    exact_mod_cast (by omega : n ≤ a + b)

/-- Covers in a finite graded poset (p. 286): `s ⋖ t` if and only if `s < t` and
`ρ(t) = ρ(s) + 1`. -/
@[enumerative_combinatorics "lem_3_3_p286_covby_iff_rank"]
theorem covBy_iff_lt_and_posetRank_eq [Finite α] (hP : ∃ n, IsGradedOfRank α n) {s t : α} :
    s ⋖ t ↔ s < t ∧ posetRank t = posetRank s + 1 := by
  obtain ⟨n, hn⟩ := hP
  constructor
  · intro hst
    refine ⟨hst.lt, ?_⟩
    have hs := hn.height_add_coheight s
    have ht := hn.height_add_coheight t
    have h1 := Order.height_add_one_le hst.lt
    have h2 : (n : ℕ∞) + 1 ≤ Order.height s + 2 + Order.coheight t := by
      refine (hn.le_height_add_encard_add_coheight hst.wcovBy).trans ?_
      gcongr
      exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; rfl)
    unfold posetRank
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (height_ne_top_of_finite_poset s)
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (height_ne_top_of_finite_poset t)
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (coheight_ne_top_of_finite_poset s)
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (coheight_ne_top_of_finite_poset t)
    simp only [← ha, ← hb, ← hc, ← hd, ENat.toNat_natCast] at hs ht h1 h2 ⊢
    norm_cast at hs ht h1 h2
    omega
  · rintro ⟨hst, hr⟩
    refine ⟨hst, fun u hsu hut => ?_⟩
    have h1 := posetRank_lt_posetRank_of_lt ⟨n, hn⟩ hsu
    have h2 := posetRank_lt_posetRank_of_lt ⟨n, hn⟩ hut
    omega

/-- The dual of a finite poset graded of rank `n` is graded of rank `n` (p. 287). -/
@[enumerative_combinatorics "lem_3_3_p287_dual_graded"]
theorem IsGradedOfRank.orderDual [Finite α] {n : ℕ} (hP : IsGradedOfRank α n) :
    IsGradedOfRank αᵒᵈ n :=
  fun C hC => hP C hC.symm

/-- The rank function of the dual (p. 287): if `P` is finite and graded of rank `n`, then the rank
function `ρ*` of `P*` is `ρ*(s) = n - ρ(s)`. -/
@[enumerative_combinatorics "lem_3_3_p287_dual_rank"]
theorem IsGradedOfRank.posetRank_toDual [Finite α] {n : ℕ} (hP : IsGradedOfRank α n) (s : α) :
    posetRank (OrderDual.toDual s) = n - posetRank s := by
  have h := hP.height_add_coheight s
  unfold posetRank
  rw [Order.height_toDual]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (height_ne_top_of_finite_poset s)
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (coheight_ne_top_of_finite_poset s)
  rw [← ha, ← hc] at h
  rw [← ha, ← hc]
  simp only [ENat.toNat_natCast]
  norm_cast at h
  omega

/-- In a finite poset graded of rank `n`, every rank is at most `n`. -/
theorem IsGradedOfRank.posetRank_le [Finite α] {n : ℕ} (hP : IsGradedOfRank α n) (x : α) :
    posetRank x ≤ n := by
  have h := hP.orderDual.posetRank_toDual (OrderDual.toDual x)
  change posetRank x = _ at h
  omega

/-- Atoms below a nonzero element (p. 288): in a finite poset with a `0̂`, every `y ≠ 0̂` lies
above some atom. -/
@[enumerative_combinatorics "lem_3_3_p288_exists_atom_le"]
theorem exists_isAtom_le_of_ne_bot [Finite α] [OrderBot α] {y : α} (hy : y ≠ ⊥) :
    ∃ p, IsAtom p ∧ p ≤ y :=
  (eq_bot_or_exists_atom_le y).resolve_left hy

/-- The lattice structure of a poset that is a lattice, extending its order. -/
noncomputable abbrev IsLatticePoset.toLattice (h : IsLatticePoset α) : Lattice α :=
  Lattice.ofIsLUBofIsGLB (fun s t => (h s t).1.choose) (fun s t => (h s t).2.choose)
    (fun s t => (h s t).1.choose_spec) (fun s t => (h s t).2.choose_spec)

/-- **Proposition 3.3.1** (p. 286). A finite meet-semilattice with a `1̂` is a lattice. -/
@[enumerative_combinatorics "prop_3_3_1a"]
theorem isLatticePoset_of_finite_of_isMeetSemilatticePoset [Finite α]
    (hP : IsMeetSemilatticePoset α) (h1 : ∃ t : α, IsTop t) : IsLatticePoset α := by
  obtain ⟨t, ht⟩ := h1
  refine fun a b => ⟨?_, hP a b⟩
  -- the join is the meet of the (finite, nonempty) set of upper bounds
  obtain ⟨m, hm⟩ := hP.exists_isGLB (Set.toFinite (upperBounds {a, b}))
    ⟨t, fun x _ => ht x⟩
  exact ⟨m, isGLB_upperBounds.1 hm⟩

/-- **Proposition 3.3.1**, dual form (p. 286). A finite join-semilattice with a `0̂` is a
lattice. -/
@[enumerative_combinatorics "prop_3_3_1b"]
theorem isLatticePoset_of_finite_of_isJoinSemilatticePoset [Finite α]
    (hP : IsJoinSemilatticePoset α) (h0 : ∃ t : α, IsBot t) : IsLatticePoset α := by
  obtain ⟨t, ht⟩ := h0
  have h := isLatticePoset_of_finite_of_isMeetSemilatticePoset (α := αᵒᵈ)
    (fun s t => hP (OrderDual.ofDual s) (OrderDual.ofDual t)) ⟨OrderDual.toDual t, ht.toDual⟩
  exact fun s t => ⟨(h (OrderDual.toDual s) (OrderDual.toDual t)).2,
    (h (OrderDual.toDual s) (OrderDual.toDual t)).1⟩

end Poset

section Lattice

variable [Lattice α]

/-- The dual of a lattice (p. 285): `L*` is a lattice whose join is the meet of `L` and whose
meet is the join of `L`. -/
@[enumerative_combinatorics "lem_3_3_p285_dual_lattice"]
theorem isLatticePoset_orderDual_and_isLUB_toDual_inf :
    IsLatticePoset αᵒᵈ ∧ ∀ s t : α,
      IsLUB {OrderDual.toDual s, OrderDual.toDual t} (OrderDual.toDual (s ⊓ t)) ∧
        IsGLB {OrderDual.toDual s, OrderDual.toDual t} (OrderDual.toDual (s ⊔ t)) :=
  ⟨fun _ _ => ⟨⟨_, isLUB_pair⟩, ⟨_, isGLB_pair⟩⟩, fun _ _ => ⟨isLUB_pair, isGLB_pair⟩⟩

/-- In a lattice with a `0̂`, every finite subset has a least upper bound (p. 286). -/
@[enumerative_combinatorics "lem_3_3_p286_finite_join"]
theorem exists_isLUB_of_finite [OrderBot α] {A : Set α} (hA : A.Finite) : ∃ u, IsLUB A u :=
  ⟨hA.toFinset.sup id, by simpa using Finset.isLUB_sup_id (s := hA.toFinset)⟩

/-- A lattice is a lattice in the sense of `IsLatticePoset`. -/
theorem isLatticePoset_of_lattice : IsLatticePoset α :=
  fun s t => ⟨⟨s ⊔ t, isLUB_pair⟩, ⟨s ⊓ t, isGLB_pair⟩⟩

/-- Every finite nonempty lattice has a `0̂` and a `1̂` (p. 285). -/
@[enumerative_combinatorics "lem_3_3_p285_finite_bounded"]
theorem exists_isBot_and_exists_isTop_of_finite [Finite α] [Nonempty α] :
    (∃ b : α, IsBot b) ∧ ∃ t : α, IsTop t := by
  have := Fintype.ofFinite α
  exact ⟨⟨Finset.univ.inf' Finset.univ_nonempty id,
      fun x => Finset.inf'_le id (Finset.mem_univ x)⟩,
    ⟨Finset.univ.sup' Finset.univ_nonempty id,
      fun x => Finset.le_sup' id (Finset.mem_univ x)⟩⟩

/-- A finite semimodular lattice is upper modular (p. 287): if `a ∧ b ⋖ a`, then `b ⋖ a ∨ b`. -/
theorem IsWeakUpperModularLattice.covBy_sup_of_inf_covBy_of_finite [Finite α]
    [IsWeakUpperModularLattice α] {a b : α} (hab : a ⊓ b ⋖ a) : b ⋖ a ⊔ b := by
  have hnle : ¬ a ≤ b := fun hle => hab.lt.ne (inf_eq_left.2 hle)
  suffices ∀ u, a ⊓ b ≤ u → u ≤ b → u ⋖ a ⊔ u from this b inf_le_right le_rfl
  intro u
  induction u using WellFoundedLT.induction with
  | _ u ih =>
  intro hu hub
  rcases hu.eq_or_lt with rfl | hlt
  · rwa [sup_eq_left.2 inf_le_left]
  · obtain ⟨v, hv, hvu⟩ := exists_le_covBy_of_lt hlt
    have ihv := ih v hvu.lt hv (hvu.le.trans hub)
    have hne : a ⊔ v ≠ u := fun heq => hnle ((heq ▸ le_sup_left : a ≤ u).trans hub)
    have hinf : (a ⊔ v) ⊓ u = v := by
      rcases hvu.eq_or_eq (le_inf le_sup_right hvu.le) inf_le_right with h1 | h1
      · exact h1
      · have hle : u ≤ a ⊔ v := h1 ▸ inf_le_left
        exact absurd ((ihv.eq_or_eq hvu.le hle).resolve_left hvu.lt.ne').symm hne
    have := covBy_sup_of_inf_covBy_of_inf_covBy_right (a := a ⊔ v) (b := u)
      (by rw [hinf]; exact ihv) (by rw [hinf]; exact hvu)
    rwa [sup_assoc, sup_eq_right.2 hvu.le] at this

/-- **Jordan–Dedekind chain condition**, coheight form (p. 287): in a finite semimodular lattice
the coheight drops by exactly one along every cover, that is all maximal chains from an element
to the top have the same length. -/
theorem IsWeakUpperModularLattice.coheight_eq_coheight_add_one_of_covBy [Finite α]
    [IsWeakUpperModularLattice α] {a b : α} (hab : a ⋖ b) :
    Order.coheight a = Order.coheight b + 1 := by
  induction a using WellFoundedGT.induction generalizing b with
  | _ a ih =>
  refine le_antisymm ?_ (Order.coheight_add_one_le hab.lt)
  rw [Order.coheight_eq_iSup_gt_coheight]
  refine iSup₂_le fun c hc => ?_
  obtain ⟨s, has, hsc⟩ := exists_covBy_le_of_lt hc
  refine add_le_add_left ((Order.coheight_anti hsc).trans ?_) 1
  by_cases hsb : s = b
  · exact hsb ▸ le_rfl
  have hinf : s ⊓ b = a := by
    rcases has.eq_or_eq (le_inf has.le hab.le) inf_le_left with h1 | h1
    · exact h1
    · exact absurd ((hab.eq_or_eq has.le (h1 ▸ inf_le_right)).resolve_left has.lt.ne') hsb
  rw [ih s has.lt (covBy_sup_of_inf_covBy_of_inf_covBy_left (hinf ▸ has) (hinf ▸ hab)),
    ih b hab.lt (covBy_sup_of_inf_covBy_of_inf_covBy_right (hinf ▸ has) (hinf ▸ hab))]

/-- A finite nonempty semimodular lattice is graded (p. 287, the Jordan–Dedekind chain
condition). -/
theorem IsWeakUpperModularLattice.exists_isGradedOfRank_of_finite [Finite α] [Nonempty α]
    [IsWeakUpperModularLattice α] : ∃ n, IsGradedOfRank α n := by
  have : Fintype α := Fintype.ofFinite α
  let : BoundedOrder α := Fintype.toBoundedOrder α
  let c : α → ℕ := fun x => (Order.coheight x).toNat
  have hc : ∀ a b : α, a ⋖ b → c a = c b + 1 := fun a b h => by
    simp only [c, coheight_eq_coheight_add_one_of_covBy h]
    rw [ENat.toNat_add (coheight_lt_top_of_finite b).ne (by simp)]
    rfl
  have hc0 : ∀ x : α, c x ≤ c ⊥ := fun x =>
    ENat.toNat_le_toNat (Order.coheight_anti bot_le) (coheight_lt_top_of_finite _).ne
  exact ⟨_, isGradedOfRank_of_covBy (fun x => c ⊥ - c x) (by simp) fun a b h => by
    have := hc a b h
    have := hc0 a
    omega⟩

/-- The rank inequality of a finite graded semimodular lattice (p. 287):
`ρ(s ∧ t) + ρ(s ∨ t) ≤ ρ(s) + ρ(t)`. -/
theorem posetRank_inf_add_posetRank_sup_le_of_isWeakUpperModularLattice [Finite α]
    [IsWeakUpperModularLattice α] (hP : ∃ n, IsGradedOfRank α n) (s t : α) :
    posetRank (s ⊓ t) + posetRank (s ⊔ t) ≤ posetRank s + posetRank t := by
  induction s using WellFoundedLT.induction generalizing t with
  | _ s ih =>
  by_cases hst : s ≤ t
  · rw [inf_eq_left.2 hst, sup_eq_right.2 hst, add_comm]
  obtain ⟨s', hs', hs's⟩ :=
    exists_le_covBy_of_lt (inf_le_left.lt_of_ne fun h => hst (inf_eq_left.1 h) : s ⊓ t < s)
  have hinf : s' ⊓ t = s ⊓ t :=
    le_antisymm (inf_le_inf_right t hs's.le) (le_inf hs' inf_le_right)
  have ih' := ih s' hs's.lt t
  rw [hinf] at ih'
  have hρs := ((covBy_iff_lt_and_posetRank_eq hP).1 hs's).2
  have hsup : s ⊔ (s' ⊔ t) = s ⊔ t := by rw [← sup_assoc, sup_eq_left.2 hs's.le]
  rcases hs's.eq_or_eq (le_inf hs's.le le_sup_left) inf_le_left with h1 | h1
  · have hcov := IsWeakUpperModularLattice.covBy_sup_of_inf_covBy_of_finite (a := s)
      (b := s' ⊔ t) (by rw [h1]; exact hs's)
    rw [hsup] at hcov
    have := ((covBy_iff_lt_and_posetRank_eq hP).1 hcov).2
    omega
  · have : s' ⊔ t = s ⊔ t :=
      le_antisymm (sup_le_sup_right hs's.le t) (sup_le (inf_eq_left.1 h1) le_sup_right)
    rw [this] at ih'
    omega

/-- Condition (i) of Proposition 3.3.2 implies condition (ii): in a finite graded lattice with
`ρ(s ∧ t) + ρ(s ∨ t) ≤ ρ(s) + ρ(t)`, if `s` and `t` cover `s ∧ t` then `s ∨ t` covers `s`. -/
theorem covBy_sup_of_posetRank_inf_add_posetRank_sup_le [Finite α]
    (hP : ∃ n, IsGradedOfRank α n)
    (hρ : ∀ s t : α, posetRank (s ⊓ t) + posetRank (s ⊔ t) ≤ posetRank s + posetRank t)
    {s t : α} (hs : s ⊓ t ⋖ s) (ht : s ⊓ t ⋖ t) : s ⋖ s ⊔ t := by
  have h1 := ((covBy_iff_lt_and_posetRank_eq hP).1 hs).2
  have h2 := ((covBy_iff_lt_and_posetRank_eq hP).1 ht).2
  have hlt : s < s ⊔ t := le_sup_left.lt_of_ne fun h =>
    ht.lt.ne (inf_eq_right.2 (sup_eq_left.1 h.symm))
  have h3 := posetRank_lt_posetRank_of_lt hP hlt
  have h4 := hρ s t
  exact (covBy_iff_lt_and_posetRank_eq hP).2 ⟨hlt, by omega⟩

/-- **Proposition 3.3.2** (pp. 286-287). For a finite nonempty lattice `L`, the following are
equivalent: (i) `L` is graded and its rank function satisfies
`ρ(s) + ρ(t) ≥ ρ(s ∧ t) + ρ(s ∨ t)`; (ii) if `s` and `t` both cover `s ∧ t`, then `s ∨ t`
covers both `s` and `t`. -/
@[enumerative_combinatorics "prop_3_3_2"]
theorem exists_isGradedOfRank_and_posetRank_inf_add_posetRank_sup_le_iff [Finite α]
    [Nonempty α] :
    ((∃ n, IsGradedOfRank α n) ∧
        ∀ s t : α, posetRank (s ⊓ t) + posetRank (s ⊔ t) ≤ posetRank s + posetRank t) ↔
      ∀ s t : α, s ⊓ t ⋖ s → s ⊓ t ⋖ t → s ⋖ s ⊔ t ∧ t ⋖ s ⊔ t := by
  constructor
  · rintro ⟨hP, hρ⟩ s t hs ht
    refine ⟨covBy_sup_of_posetRank_inf_add_posetRank_sup_le hP hρ hs ht, ?_⟩
    have := covBy_sup_of_posetRank_inf_add_posetRank_sup_le hP hρ (s := t) (t := s)
      (by rwa [inf_comm]) (by rwa [inf_comm])
    rwa [sup_comm] at this
  · intro h
    have : IsWeakUpperModularLattice α := ⟨fun h1 h2 => (h _ _ h1 h2).1⟩
    have hP := IsWeakUpperModularLattice.exists_isGradedOfRank_of_finite (α := α)
    exact ⟨hP, posetRank_inf_add_posetRank_sup_le_of_isWeakUpperModularLattice hP⟩

/-- Semimodularity (p. 287): a finite lattice satisfies condition (ii) of Proposition 3.3.2 (the
book's definition, Mathlib's `IsWeakUpperModularLattice`) if and only if it is upper modular in
Mathlib's sense (`a ∧ b ⋖ a` implies `b ⋖ a ∨ b`). -/
@[enumerative_combinatorics "lem_3_3_p287_semimodular_iff"]
theorem isUpperModularLattice_iff_isWeakUpperModularLattice [Finite α] :
    IsUpperModularLattice α ↔ IsWeakUpperModularLattice α :=
  ⟨fun _ => inferInstance,
    fun _ => ⟨IsWeakUpperModularLattice.covBy_sup_of_inf_covBy_of_finite⟩⟩

/-- Lower semimodularity unfolded (p. 287): `L` is lower semimodular, that is its dual `L*` is
semimodular, if and only if for all `s, t`, `s ⋖ s ∨ t` and `t ⋖ s ∨ t` imply `s ∧ t ⋖ s` and
`s ∧ t ⋖ t`. -/
@[enumerative_combinatorics "lem_3_3_p287_lower_semimodular_iff"]
theorem isWeakUpperModularLattice_orderDual_iff :
    IsWeakUpperModularLattice αᵒᵈ ↔
      ∀ s t : α, s ⋖ s ⊔ t → t ⋖ s ⊔ t → s ⊓ t ⋖ s ∧ s ⊓ t ⋖ t := by
  constructor
  · intro _ s t h1 h2
    have e1 : OrderDual.toDual s ⊓ OrderDual.toDual t ⋖ OrderDual.toDual s :=
      toDual_covBy_toDual_iff.2 h1
    have e2 : OrderDual.toDual s ⊓ OrderDual.toDual t ⋖ OrderDual.toDual t :=
      toDual_covBy_toDual_iff.2 h2
    exact ⟨toDual_covBy_toDual_iff.1 (covBy_sup_of_inf_covBy_of_inf_covBy_left e1 e2),
      toDual_covBy_toDual_iff.1 (covBy_sup_of_inf_covBy_of_inf_covBy_right e1 e2)⟩
  · intro h
    have : IsWeakLowerModularLattice α := ⟨fun h1 h2 => (h _ _ h1 h2).1⟩
    infer_instance

/-- A finite nonempty lattice that is upper and lower semimodular is graded, and its rank function
satisfies `ρ(s) + ρ(t) = ρ(s ∧ t) + ρ(s ∨ t)`: the forward direction of (3.6). -/
theorem exists_isGradedOfRank_and_posetRank_add_eq_of_isWeakModular [Finite α] [Nonempty α]
    (hU : IsWeakUpperModularLattice α) (hL : IsWeakLowerModularLattice α) :
    (∃ n, IsGradedOfRank α n) ∧
      ∀ s t : α, posetRank s + posetRank t = posetRank (s ⊓ t) + posetRank (s ⊔ t) := by
  obtain ⟨⟨n, hn⟩, hle⟩ :=
    (exists_isGradedOfRank_and_posetRank_inf_add_posetRank_sup_le_iff (α := α)).2
      fun s t hs ht => ⟨hU.covBy_sup_of_inf_covBy_covBy hs ht, by
        rw [sup_comm]
        exact hU.covBy_sup_of_inf_covBy_covBy (by rwa [inf_comm]) (by rwa [inf_comm])⟩
  obtain ⟨-, hle'⟩ :=
    (exists_isGradedOfRank_and_posetRank_inf_add_posetRank_sup_le_iff (α := αᵒᵈ)).2
      fun s t hs ht => ⟨IsWeakUpperModularLattice.covBy_sup_of_inf_covBy_covBy hs ht, by
        rw [sup_comm]
        exact IsWeakUpperModularLattice.covBy_sup_of_inf_covBy_covBy (by rwa [inf_comm])
          (by rwa [inf_comm])⟩
  refine ⟨⟨n, hn⟩, fun s t => ?_⟩
  have h := hle' (OrderDual.toDual s) (OrderDual.toDual t)
  change posetRank (OrderDual.toDual (s ⊔ t)) + posetRank (OrderDual.toDual (s ⊓ t)) ≤
    posetRank (OrderDual.toDual s) + posetRank (OrderDual.toDual t) at h
  rw [hn.posetRank_toDual, hn.posetRank_toDual, hn.posetRank_toDual, hn.posetRank_toDual] at h
  have := hle s t
  have := hn.posetRank_le s
  have := hn.posetRank_le t
  have := hn.posetRank_le (s ⊓ t)
  have := hn.posetRank_le (s ⊔ t)
  omega

/-- A finite lattice that is upper and lower semimodular satisfies the modular law
`s ∨ (t ∧ u) = (s ∨ t) ∧ u` for `s ≤ u`: the forward direction of (3.7). -/
theorem sup_inf_eq_of_isWeakModular [Finite α] (hU : IsWeakUpperModularLattice α)
    (hL : IsWeakLowerModularLattice α) {s u : α} (t : α) (hsu : s ≤ u) :
    s ⊔ t ⊓ u = (s ⊔ t) ⊓ u := by
  have : Nonempty α := ⟨s⟩
  obtain ⟨hgr, hr⟩ := exists_isGradedOfRank_and_posetRank_add_eq_of_isWeakModular hU hL
  have hab : s ⊔ t ⊓ u ≤ (s ⊔ t) ⊓ u :=
    le_inf (sup_le_sup_left inf_le_left _) (sup_le hsu inf_le_right)
  refine hab.eq_of_not_lt fun hlt => (posetRank_lt_posetRank_of_lt hgr hlt).ne ?_
  have e1 : (s ⊔ t ⊓ u) ⊓ t = t ⊓ u :=
    le_antisymm (le_inf inf_le_right (inf_le_left.trans (sup_le hsu inf_le_right)))
      (le_inf le_sup_right inf_le_left)
  have e2 : (s ⊔ t) ⊓ u ⊓ t = t ⊓ u :=
    le_antisymm (le_inf inf_le_right (inf_le_left.trans inf_le_right))
      (le_inf (le_inf (inf_le_left.trans le_sup_right) inf_le_right) inf_le_left)
  have e3 : (s ⊔ t ⊓ u) ⊔ t = s ⊔ t :=
    le_antisymm (sup_le (sup_le le_sup_left (inf_le_left.trans le_sup_right)) le_sup_right)
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  have e4 : (s ⊔ t) ⊓ u ⊔ t = s ⊔ t :=
    le_antisymm (sup_le inf_le_left le_sup_right)
      (sup_le ((le_inf le_sup_left hsu).trans le_sup_left) le_sup_right)
  have h1 := hr (s ⊔ t ⊓ u) t
  have h2 := hr ((s ⊔ t) ⊓ u) t
  rw [e1, e3] at h1
  rw [e2, e4] at h2
  omega

/-- *Modular* lattices (p. 287): a finite lattice is modular in Mathlib's sense (the modular law)
if and only if it is both upper and lower semimodular, the book's definition. -/
@[enumerative_combinatorics "def_3_3_p287_modular"]
theorem isModularLattice_iff_isWeakUpperModularLattice_and_isWeakLowerModularLattice
    [Finite α] :
    IsModularLattice α ↔ IsWeakUpperModularLattice α ∧ IsWeakLowerModularLattice α :=
  ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun h =>
    ⟨fun y _ hxz => (sup_inf_eq_of_isWeakModular h.1 h.2 y hxz).ge⟩⟩

/-- **(3.6)** (p. 287). A finite nonempty lattice is modular (upper and lower semimodular) if and
only if it is graded and its rank function satisfies `ρ(s) + ρ(t) = ρ(s ∧ t) + ρ(s ∨ t)`. -/
@[enumerative_combinatorics "lem_3_3_p287_modular_rank"]
theorem isWeakModular_iff_exists_isGradedOfRank_and_posetRank_add_eq [Finite α] [Nonempty α] :
    IsWeakUpperModularLattice α ∧ IsWeakLowerModularLattice α ↔
      (∃ n, IsGradedOfRank α n) ∧
        ∀ s t : α, posetRank s + posetRank t = posetRank (s ⊓ t) + posetRank (s ⊔ t) := by
  refine ⟨fun h => exists_isGradedOfRank_and_posetRank_add_eq_of_isWeakModular h.1 h.2, ?_⟩
  rintro ⟨⟨n, hn⟩, heq⟩
  have hU := (exists_isGradedOfRank_and_posetRank_inf_add_posetRank_sup_le_iff (α := α)).1
    ⟨⟨n, hn⟩, fun s t => (heq s t).ge⟩
  have hD := (exists_isGradedOfRank_and_posetRank_inf_add_posetRank_sup_le_iff (α := αᵒᵈ)).1
    ⟨⟨n, hn.orderDual⟩, fun s t => by
      change posetRank (OrderDual.toDual (OrderDual.ofDual s ⊔ OrderDual.ofDual t)) +
          posetRank (OrderDual.toDual (OrderDual.ofDual s ⊓ OrderDual.ofDual t)) ≤
        posetRank (OrderDual.toDual (OrderDual.ofDual s)) +
          posetRank (OrderDual.toDual (OrderDual.ofDual t))
      rw [hn.posetRank_toDual, hn.posetRank_toDual, hn.posetRank_toDual, hn.posetRank_toDual]
      have := heq (OrderDual.ofDual s) (OrderDual.ofDual t)
      have := hn.posetRank_le (OrderDual.ofDual s)
      have := hn.posetRank_le (OrderDual.ofDual t)
      have := hn.posetRank_le (OrderDual.ofDual s ⊓ OrderDual.ofDual t)
      have := hn.posetRank_le (OrderDual.ofDual s ⊔ OrderDual.ofDual t)
      omega⟩
  refine ⟨⟨fun hs ht => (hU _ _ hs ht).1⟩, ⟨fun {a b} ha hb => ?_⟩⟩
  exact (hD (OrderDual.toDual a) (OrderDual.toDual b) ha.toDual hb.toDual).1.ofDual

/-- **(3.7)** (p. 287). A finite lattice is modular (upper and lower semimodular) if and only if
`s ∨ (t ∧ u) = (s ∨ t) ∧ u` for all `s, t, u` with `s ≤ u`. -/
@[enumerative_combinatorics "lem_3_3_p287_modular_law"]
theorem isWeakModular_iff_forall_sup_inf_eq [Finite α] :
    IsWeakUpperModularLattice α ∧ IsWeakLowerModularLattice α ↔
      ∀ s t u : α, s ≤ u → s ⊔ t ⊓ u = (s ⊔ t) ⊓ u := by
  refine ⟨fun h s t u hsu => sup_inf_eq_of_isWeakModular h.1 h.2 t hsu, fun h => ?_⟩
  have : IsModularLattice α := ⟨fun y _ hxz => (h _ y _ hxz).ge⟩
  exact ⟨inferInstance, inferInstance⟩

/-- In a finite semimodular lattice, joining an atom `p` not below `z` gives an element covering
`z`. -/
theorem covBy_sup_of_isAtom_of_not_le_of_isWeakUpperModularLattice [Finite α] [OrderBot α]
    [IsWeakUpperModularLattice α] {p : α} (hp : IsAtom p) (z : α) (hpz : ¬p ≤ z) :
    z ⋖ z ⊔ p := by
  induction z using WellFoundedLT.induction with
  | _ z ih =>
    rcases eq_bot_or_bot_lt z with rfl | hz
    · simpa using hp.bot_covBy
    obtain ⟨w, -, hwz⟩ := exists_le_covBy_of_lt hz
    have hw := ih w hwz.lt fun h => hpz (h.trans hwz.le)
    have hinf : z ⊓ (w ⊔ p) = w := by
      rcases hwz.eq_or_eq (le_inf hwz.le le_sup_left) inf_le_left with h | h
      · exact h
      · have hzle : z ≤ w ⊔ p := h ▸ inf_le_right
        rcases hw.eq_or_eq hwz.le hzle with h' | h'
        · exact absurd h' hwz.lt.ne'
        · exact absurd (h' ▸ le_sup_right) hpz
    have := IsWeakUpperModularLattice.covBy_sup_of_inf_covBy_covBy (a := z) (b := w ⊔ p)
      (by rw [hinf]; exact hwz) (by rw [hinf]; exact hw)
    rwa [← sup_assoc, sup_eq_left.mpr hwz.le] at this

/-- **Proposition 3.3.3** (p. 288). A finite semimodular lattice is relatively complemented if and
only if it is atomic. -/
@[enumerative_combinatorics "prop_3_3_3"]
theorem isRelativelyComplemented_iff_isAtomistic [Finite α] [OrderBot α]
    [IsWeakUpperModularLattice α] :
    IsRelativelyComplemented α ↔ IsAtomistic α := by
  constructor
  · intro h
    refine ⟨fun x => ⟨{a | IsAtom a ∧ a ≤ x}, ⟨fun a ha => ha.2, fun w hw => ?_⟩,
      fun a ha => ha.1⟩⟩
    obtain ⟨y, -, hyx, hvy, hvyx⟩ := h ⊥ x bot_le (x ⊓ w) bot_le inf_le_left
    rcases eq_bot_or_exists_atom_le y with rfl | ⟨p, hp, hpy⟩
    · rw [sup_bot_eq] at hvyx
      exact hvyx ▸ inf_le_right
    · have hpw : p ≤ w := hw ⟨hp, hpy.trans hyx⟩
      have : p ≤ x ⊓ w ⊓ y := le_inf (le_inf (hpy.trans hyx) hpw) hpy
      exact absurd (le_bot_iff.mp (hvy ▸ this)) hp.1
  · intro _ s u _ t hst htu
    obtain ⟨y, -, ⟨hsy, hyu, hty⟩, hmax⟩ := (Set.toFinite
      {y : α | s ≤ y ∧ y ≤ u ∧ t ⊓ y = s}).exists_le_maximal
      (a := s) ⟨le_rfl, hst.trans htu, inf_eq_right.mpr hst⟩
    refine ⟨y, hsy, hyu, hty, ?_⟩
    by_contra hne
    have hlt : t ⊔ y < u := lt_of_le_of_ne (sup_le htu hyu) hne
    obtain ⟨S, hS, hSat⟩ := IsAtomistic.isLUB_atoms u
    obtain ⟨p, hpS, hpty⟩ : ∃ p ∈ S, ¬p ≤ t ⊔ y := by
      by_contra hc
      push Not at hc
      exact hlt.not_ge (hS.2 hc)
    have hpu : p ≤ u := hS.1 hpS
    have hcov := covBy_sup_of_isAtom_of_not_le_of_isWeakUpperModularLattice (hSat p hpS) y
      fun h => hpty (h.trans le_sup_right)
    have hmem : y ⊔ p ∈ {y : α | s ≤ y ∧ y ≤ u ∧ t ⊓ y = s} := by
      refine ⟨hsy.trans le_sup_left, sup_le hyu hpu, ?_⟩
      by_contra hts
      have h2 : ¬t ⊓ (y ⊔ p) ≤ y := fun h =>
        hts (le_antisymm (hty ▸ le_inf inf_le_left h) (le_inf hst (hsy.trans le_sup_left)))
      have hle : y ⊔ t ⊓ (y ⊔ p) ≤ y ⊔ p := sup_le le_sup_left inf_le_right
      rcases hcov.eq_or_eq (le_sup_left : y ≤ y ⊔ t ⊓ (y ⊔ p)) hle with h4 | h4
      · exact h2 ((le_sup_right : t ⊓ (y ⊔ p) ≤ y ⊔ t ⊓ (y ⊔ p)).trans h4.le)
      · exact hpty (le_sup_right.trans
          (h4.symm.le.trans (sup_le le_sup_right (inf_le_left.trans le_sup_left))))
    exact hcov.lt.not_ge (hmax hmem le_sup_left)

end Lattice

/-- `B_n(q)` is modular (p. 287): the lattice of subspaces of `F^n`, `F` a finite field, is both
semimodular and lower semimodular. -/
@[enumerative_combinatorics "lem_3_3_p287_subspace_modular"]
theorem isWeakUpperModularLattice_and_isWeakLowerModularLattice_submodule (F : Type*) [Field F]
    [Finite F] (n : ℕ) :
    IsWeakUpperModularLattice (Submodule F (Fin n → F)) ∧
      IsWeakLowerModularLattice (Submodule F (Fin n → F)) :=
  ⟨inferInstance, inferInstance⟩

end EnumerativeCombinatorics
