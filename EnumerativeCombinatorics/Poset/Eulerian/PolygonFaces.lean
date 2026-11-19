/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Graded
public import EnumerativeCombinatorics.Poset.Eulerian.Basic
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusComputation

/-!
# Face lattices of polygons and small Eulerian posets

Stanley, *Enumerative Combinatorics* Vol. 1, Section 3.17, pp. 362-363: the face lattice `Q_m` of
an `m`-gon, the facts about it (`m ≥ 3`) and about the boolean algebra `B_2` used to compute their
`ab`-indices, together with general tools: the number of maximal chains of an antichain and of a
poset with two levels, and a criterion for a graded poset to be Eulerian in terms of alternating
sums `∑_{u ∈ [s,t]} (-1)^{ρ(u)}`.

## Main definitions

* `Polygon m`: the face lattice `Q_m` of an `m`-gon.

## Main results

* `numMaxChains_of_forall_not_lt`: an antichain with `k ≥ 1` elements has `k` maximal chains.
* `numMaxChains_eq_card_lt`: in a poset with no three-element chains and no isolated
  elements, maximal chains are the pairs `x < y`.
* `isEulerian_iff_forall_sum_Icc_neg_one_pow_eq_zero`: a graded poset with `0̂, 1̂` is Eulerian
  iff `∑_{u ∈ [s,t]} (-1)^{ρ(u)} = 0` for all `s < t`.
* `posetABIndex_of_posetRank_top_eq_two`, `posetABIndex_of_posetRank_top_eq_three`: the
  `ab`-index of a poset of rank `2` or `3` in terms of its flag `h`-vector.
* `Polygon.isGradedOfRank_three_and_posetRank`: `Q_m` is graded of rank `3`, with rank function
  `Polygon.faceRank`.
* `Polygon.isEulerian_of_three_le`: `Q_m` is Eulerian for `m ≥ 3`.
* `Polygon.flagF_singleton_one`, `Polygon.flagF_singleton_two`, `Polygon.flagF_pair_one_two`:
  `α_{Q_m}({1}) = α_{Q_m}({2}) = m` and `α_{Q_m}({1,2}) = 2m`.

## References

* [Stanley, *Enumerative Combinatorics, Vol. 1*][stanley2012]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Face lattices of polygons (Section 3.17, p. 362) -/

section Polygon

/-- The faces of an `m`-gon with vertices `Fin m`: `∅`, the vertices, the edges `{i, i + 1}` and
the whole polygon (faithful for `m ≥ 3`). -/
def polygonFaces (m : ℕ) [NeZero m] : Set (Finset (Fin m)) :=
  {s | s.card ≤ 1 ∨ s = univ ∨ ∃ i : Fin m, s = {i, i + 1}}

/-- `Q_m`, the face lattice of an `m`-gon (`0̂`, `m` vertices, `m` edges, `1̂`), ordered by
inclusion of vertex sets. -/
@[enumerative_combinatorics "def_3_17_p362_polygon"]
def Polygon (m : ℕ) [NeZero m] : Type := ↥(polygonFaces m)

namespace Polygon

variable (m : ℕ) [NeZero m]

/-- Faces of the polygon are ordered by inclusion of vertex sets. -/
instance : PartialOrder (Polygon m) := inferInstanceAs (PartialOrder ↥(polygonFaces m))

/-- The bottom face is `∅` and the top face is the whole polygon `univ`. -/
instance : BoundedOrder (Polygon m) where
  bot := ⟨∅, Or.inl (by simp)⟩
  bot_le x := Finset.empty_subset (x.1 : Finset (Fin m))
  top := ⟨univ, Or.inr (Or.inl rfl)⟩
  le_top x := Finset.subset_univ (x.1 : Finset (Fin m))

/-- Equality of faces of the polygon is decidable. -/
instance : DecidableEq (Polygon m) := inferInstanceAs (DecidableEq ↥(polygonFaces m))

/-- The face lattice of a polygon is finite. -/
noncomputable instance : Fintype (Polygon m) := by
  classical exact inferInstanceAs (Fintype ↥(polygonFaces m))

/-- The order on faces is decided by inclusion of vertex sets. -/
instance : DecidableLE (Polygon m) := fun x y =>
  inferInstanceAs (Decidable ((x.1 : Finset (Fin m)) ⊆ y.1))

open Classical in
/-- The face lattice of a polygon is locally finite. -/
noncomputable instance : LocallyFiniteOrder (Polygon m) := Fintype.toLocallyFiniteOrder

end Polygon

end Polygon

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset IncidenceAlgebra

/-! ### Maximal chains of antichains and of two-level posets -/

section MaxChains

variable {β : Type*} [PartialOrder β]

/-- In a nonempty poset, every maximal chain is nonempty. -/
theorem nonempty_of_isMaxChain [Nonempty β] {C : Set β} (hC : IsMaxChain (· ≤ ·) C) :
    C.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  obtain ⟨y⟩ := ‹Nonempty β›
  exact (Set.singleton_ne_empty y) (hC.2 IsChain.singleton (Set.empty_subset _)).symm

/-- The empty poset has exactly one maximal chain, the empty one. -/
theorem numMaxChains_of_isEmpty [IsEmpty β] : numMaxChains β = 1 := by
  have : Unique {C : Set β // IsMaxChain (· ≤ ·) C} :=
    { default := ⟨∅, IsChain.empty, fun D _ _ => (Set.eq_empty_of_isEmpty D).symm⟩
      uniq := fun C => Subtype.ext (Set.eq_empty_of_isEmpty _) }
  rw [numMaxChains, Nat.card_unique]

/-- A nonempty antichain has as many maximal chains as elements: they are the singletons. -/
theorem numMaxChains_of_forall_not_lt [Nonempty β] (h : ∀ x y : β, ¬ x < y) :
    numMaxChains β = Nat.card β := by
  have hle : ∀ x y : β, x ≤ y → x = y := fun x y hxy =>
    by_contra fun hne => h x y (lt_of_le_of_ne hxy hne)
  have hcomp : ∀ x y : β, (x ≤ y ∨ y ≤ x) → x = y := fun x y h' =>
    h'.elim (hle x y) fun h'' => (hle y x h'').symm
  have hmax : ∀ x : β, IsMaxChain (· ≤ ·) ({x} : Set β) := fun x =>
    ⟨IsChain.singleton, fun D hD hxD => by
      refine Set.Subset.antisymm hxD fun y hy => ?_
      have hx : x ∈ D := hxD rfl
      rcases eq_or_ne x y with rfl | hne
      · exact rfl
      · exact (hne (hcomp x y (hD hx hy hne))).elim⟩
  refine (Nat.card_eq_of_bijective (fun x : β => (⟨{x}, hmax x⟩ :
    {C : Set β // IsMaxChain (· ≤ ·) C})) ⟨fun x y hxy => ?_, fun C => ?_⟩).symm
  · simpa using congrArg Subtype.val hxy
  · obtain ⟨C, hC⟩ := C
    obtain ⟨x, hx⟩ := nonempty_of_isMaxChain hC
    exact ⟨x, Subtype.ext ((hmax x).2 hC.1 (Set.singleton_subset_iff.2 hx))⟩

/-- The two-element set `{x, y}` with `x < y` is a maximal chain when no element lies strictly
between, below or above both. -/
theorem isMaxChain_pair_of_lt (h3 : ∀ x y z : β, x < y → y < z → False) {x y : β}
    (hxy : x < y) : IsMaxChain (· ≤ ·) ({x, y} : Set β) := by
  refine ⟨?_, fun D hD hsub => Set.Subset.antisymm hsub fun z hz => ?_⟩
  · exact IsChain.pair hxy.le
  · have hx : x ∈ D := hsub (by simp)
    have hy : y ∈ D := hsub (by simp)
    by_contra hzn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzn
    rcases hD hz hx hzn.1 with h1 | h1 <;> rcases hD hz hy hzn.2 with h2 | h2
    · exact h3 _ _ _ (lt_of_le_of_ne h1 hzn.1) hxy
    · exact absurd (h2.trans h1) hxy.not_ge
    · exact h3 _ _ _ (lt_of_le_of_ne h1 (Ne.symm hzn.1)) (lt_of_le_of_ne h2 hzn.2)
    · exact h3 _ _ _ hxy (lt_of_le_of_ne h2 (Ne.symm hzn.2))

/-- In a nonempty poset without three-element chains in which every element is comparable to
another one, the maximal chains are the pairs `{x, y}` with `x < y`. -/
theorem numMaxChains_eq_card_lt [Nonempty β] (h3 : ∀ x y z : β, x < y → y < z → False)
    (hiso : ∀ x : β, ∃ y, x < y ∨ y < x) :
    numMaxChains β = Nat.card {p : β × β // p.1 < p.2} := by
  refine (Nat.card_eq_of_bijective (fun p : {p : β × β // p.1 < p.2} =>
    (⟨{p.1.1, p.1.2}, isMaxChain_pair_of_lt h3 p.2⟩ : {C : Set β // IsMaxChain (· ≤ ·) C}))
    ⟨fun p q hpq => ?_, fun C => ?_⟩).symm
  · obtain ⟨⟨a, b⟩, hab⟩ := p
    obtain ⟨⟨c, d⟩, hcd⟩ := q
    have hs : ({a, b} : Set β) = {c, d} := congrArg Subtype.val hpq
    have ha : a ∈ ({c, d} : Set β) := hs ▸ (by simp)
    have hb : b ∈ ({c, d} : Set β) := hs ▸ (by simp)
    have hc : c ∈ ({a, b} : Set β) := hs.symm ▸ (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    simp only at hab hcd
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · exact (lt_irrefl _ hab).elim
      · rfl
    · rcases hc with rfl | rfl
      · exact (lt_irrefl _ hcd).elim
      · exact (lt_asymm hab hcd).elim
  · obtain ⟨C, hC⟩ := C
    obtain ⟨x, hx⟩ := nonempty_of_isMaxChain hC
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ C, z ≠ x := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      obtain ⟨y, hy⟩ := hiso x
      have hins : IsChain (· ≤ ·) (insert y C) := hC.1.insert fun c hc _ => by
        rw [hall c hc]
        exact hy.elim (fun h => Or.inr h.le) fun h => Or.inl h.le
      have hyC : y ∈ C := by
        rw [hC.2 hins (Set.subset_insert y C)]
        exact Set.mem_insert _ _
      rw [hall y hyC] at hy
      exact hy.elim (lt_irrefl _) (lt_irrefl _)
    have key : ∀ a b : β, a ∈ C → b ∈ C → a < b →
        ∃ p : {p : β × β // p.1 < p.2},
          (⟨{p.1.1, p.1.2}, isMaxChain_pair_of_lt h3 p.2⟩ :
            {C : Set β // IsMaxChain (· ≤ ·) C}) = ⟨C, hC⟩ := by
      intro a b ha hb hab
      refine ⟨⟨(a, b), hab⟩, Subtype.ext ?_⟩
      exact (isMaxChain_pair_of_lt h3 hab).2 hC.1 (Set.insert_subset ha (by simpa using hb))
    rcases hC.1 hz hx hzx with h | h
    · exact key z x hz hx (lt_of_le_of_ne h hzx)
    · exact key x z hx hz (lt_of_le_of_ne h (Ne.symm hzx))

end MaxChains

/-! ### Eulerian posets via alternating sums -/

/-- A finite graded poset `P` with `0̂, 1̂` is Eulerian if and only if
`∑_{u ∈ [s,t]} (-1)^{ρ(u)} = 0` for all `s < t`. -/
theorem isEulerian_iff_forall_sum_Icc_neg_one_pow_eq_zero {α : Type*} [PartialOrder α]
    [Fintype α] [DecidableEq α] [LocallyFiniteOrder α] [BoundedOrder α] {n : ℕ}
    (hn : IsGradedOfRank α n) :
    IsEulerian α ↔ ∀ s t : α, s < t → ∑ u ∈ Icc s t, (-1 : ℤ) ^ posetRank u = 0 := by
  have hg : IsGraded α := (isGradedOfRank_iff.1 hn).2.1
  have hmono := hg.posetRank_strictMono.monotone
  have key : ∀ s t : α, s ≤ t →
      (-1 : ℤ) ^ intervalLength s t = (-1) ^ posetRank s * (-1) ^ posetRank t := by
    intro s t hst
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hmono hst)
    rw [intervalLength_eq_posetRank_sub hg hst, hd, Nat.add_sub_cancel_left, pow_add,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hsq : ∀ s : α, (-1 : ℤ) ^ posetRank s * (-1) ^ posetRank s = 1 := fun s => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  constructor
  · rintro ⟨-, hmu⟩ s t hst
    have h := sum_Icc_mu_right (𝕜 := ℤ) s t
    rw [if_neg hst.ne] at h
    have : ∑ u ∈ Icc s t, (-1 : ℤ) ^ posetRank u =
        (-1) ^ posetRank s * ∑ u ∈ Icc s t, IncidenceAlgebra.mu ℤ s u := by
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [hmu s u (mem_Icc.1 hu).1, key s u (mem_Icc.1 hu).1, ← mul_assoc, hsq, one_mul]
    rw [this, h, mul_zero]
  · intro h
    refine ⟨⟨n, hn⟩, fun s t hst => ?_⟩
    classical
    rw [mu_eq_of_sum_Icc
      (fun a b => if a ≤ b then (-1) ^ posetRank a * (-1) ^ posetRank b else 0)
      (fun a b hab => if_neg hab) (fun a b hab => ?_) s t, if_pos hst, key s t hst]
    rw [sum_congr rfl (g := fun x => (-1 : ℤ) ^ posetRank a * (-1) ^ posetRank x)
      (fun x hx => if_pos (mem_Icc.1 hx).1), ← mul_sum]
    split_ifs with heq
    · subst heq
      rw [Icc_self, sum_singleton, hsq]
    · rw [h a b (lt_of_le_of_ne hab heq), mul_zero]

/-- A graded poset with `0̂, 1̂` of rank `n ≥ 1` has at least two elements. -/
theorem nontrivial_of_isGradedOfRank {α : Type*} [PartialOrder α] [BoundedOrder α] {n : ℕ}
    (hn : IsGradedOfRank α n) (h1 : 1 ≤ n) : Nontrivial α := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have hmax : IsMaxChain (· ≤ ·) (Set.univ : Set α) :=
    ⟨fun a _ b _ _ => Or.inl (Subsingleton.elim a b).le,
      fun D _ hD => Set.Subset.antisymm hD (Set.subset_univ D)⟩
  have h := hn _ hmax
  rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_unique] at h
  have : 1 = n + 1 := by exact_mod_cast h
  omega

/-- In a poset with a strictly monotone rank, an interval `[s,t]` with `ρ(t) = ρ(s) + 1` has
alternating sum `∑_{u ∈ [s,t]} (-1)^{ρ(u)} = 0`. -/
theorem sum_Icc_neg_one_pow_eq_zero_of_eq_add_one {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] (r : α → ℕ) (hr : StrictMono r) {s t : α} (hst : s < t)
    (h : r t = r s + 1) : ∑ u ∈ Icc s t, (-1 : ℤ) ^ r u = 0 := by
  classical
  have hI : Icc s t = {s, t} := by
    ext u
    simp only [mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | h1
      · exact Or.inl rfl
      rcases eq_or_lt_of_le h2 with rfl | h2
      · exact Or.inr rfl
      have := hr h1
      have := hr h2
      omega
    · rintro (rfl | rfl) <;> simp [hst.le]
  rw [hI, sum_pair hst.ne, h, pow_succ]
  ring

/-- For finite sets `A ⊂ B`, `∑_{A ⊆ U ⊆ B} (-1)^{#U} = 0`. -/
theorem sum_Icc_finset_neg_one_pow_card_eq_zero {X : Type*} [DecidableEq X] {A B : Finset X}
    (h : A < B) : ∑ U ∈ Icc A B, (-1 : ℤ) ^ U.card = 0 := by
  have h1 := sum_Icc_mu_right (𝕜 := ℤ) A B
  rw [if_neg h.ne] at h1
  have key : ∀ U ∈ Icc A B, (-1 : ℤ) ^ U.card = (-1) ^ A.card * mu ℤ A U := by
    intro U hU
    rw [mu_finset, if_pos (mem_Icc.1 hU).1, card_sdiff_of_subset (mem_Icc.1 hU).1, ← pow_add,
      Nat.add_sub_cancel' (card_le_card (mem_Icc.1 hU).1)]
  rw [sum_congr rfl key, ← mul_sum, h1, mul_zero]

/-! ### Flag vectors in low rank -/

section FlagVectors

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- `α_P(∅) = 1`. -/
theorem flagF_empty_eq_one : flagF α ∅ = 1 := by
  have : IsEmpty (rankSelected α ∅) :=
    ⟨fun x => absurd (mem_rankSelected_iff.1 x.2) (notMem_empty _)⟩
  rw [flagF]
  exact numMaxChains_of_isEmpty

/-- `β_P(∅) = 1`. -/
theorem flagH_empty_eq_one : flagH α ∅ = 1 := by
  simp [flagH, flagF_empty_eq_one]

/-- If the rank is strictly monotone and some element has rank `k`, then `α_P({k})` is the
number of elements of rank `k`. -/
theorem flagF_singleton_eq_card (hr : StrictMono (posetRank : α → ℕ)) {k : ℕ}
    (hk : ∃ x : α, posetRank x = k) :
    flagF α {k} = Nat.card {x : α // posetRank x = k} := by
  obtain ⟨x₀, hx₀⟩ := hk
  have : Nonempty (rankSelected α {k}) := ⟨⟨x₀, by simp [mem_rankSelected_iff, hx₀]⟩⟩
  rw [flagF, numMaxChains_of_forall_not_lt]
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [mem_rankSelected_iff])
  · intro x y hxy
    have h1 := hr (show x.1 < y.1 from hxy)
    have hx := mem_rankSelected_iff.1 x.2
    have hy := mem_rankSelected_iff.1 y.2
    simp only [mem_singleton] at hx hy
    omega

/-- If the rank is strictly monotone, `k < l`, and every element of rank `k` (resp. `l`) lies
below (resp. above) one of rank `l` (resp. `k`), then `α_P({k, l})` is the number of pairs
`x < y` of ranks `k` and `l`. -/
theorem flagF_pair_eq_card (hr : StrictMono (posetRank : α → ℕ)) {k l : ℕ} (hkl : k < l)
    (hk : ∃ x : α, posetRank x = k)
    (hup : ∀ x : α, posetRank x = k → ∃ y, x < y ∧ posetRank y = l)
    (hdown : ∀ y : α, posetRank y = l → ∃ x, x < y ∧ posetRank x = k) :
    flagF α {k, l} =
      Nat.card {p : α × α // p.1 < p.2 ∧ posetRank p.1 = k ∧ posetRank p.2 = l} := by
  have hmem : ∀ x : α, x ∈ rankSelected α {k, l} ↔ posetRank x = k ∨ posetRank x = l := by
    simp [mem_rankSelected_iff]
  obtain ⟨x₀, hx₀⟩ := hk
  have : Nonempty (rankSelected α {k, l}) := ⟨⟨x₀, (hmem _).2 (Or.inl hx₀)⟩⟩
  have hrk : ∀ a b : rankSelected α {k, l}, a < b →
      posetRank a.1 = k ∧ posetRank b.1 = l := by
    intro a b hab
    have h1 := hr (show a.1 < b.1 from hab)
    rcases (hmem _).1 a.2 with ha | ha <;> rcases (hmem _).1 b.2 with hb | hb <;> omega
  rw [flagF, numMaxChains_eq_card_lt]
  · exact Nat.card_congr
      { toFun := fun p => ⟨(p.1.1.1, p.1.2.1), p.2, hrk _ _ p.2⟩
        invFun := fun p => ⟨(⟨p.1.1, (hmem _).2 (Or.inl p.2.2.1)⟩,
          ⟨p.1.2, (hmem _).2 (Or.inr p.2.2.2)⟩), p.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · intro x y z hxy hyz
    have h1 := hrk _ _ hxy
    have h2 := hrk _ _ hyz
    omega
  · intro x
    rcases (hmem _).1 x.2 with hx | hx
    · obtain ⟨y, hxy, hy⟩ := hup _ hx
      exact ⟨⟨y, (hmem _).2 (Or.inr hy)⟩, Or.inl hxy⟩
    · obtain ⟨y, hyx, hy⟩ := hdown _ hx
      exact ⟨⟨y, (hmem _).2 (Or.inl hy)⟩, Or.inr hyx⟩

omit [PartialOrder α] [Fintype α] in
/-- A sum over the subsets of a singleton `{k}` has the two terms `f ∅` and `f {k}`. -/
theorem sum_powerset_singleton_eq {M : Type*} [AddCommMonoid M]
    (f : Finset α → M) (k : α) : ∑ T ∈ ({k} : Finset α).powerset, f T = f ∅ + f {k} := by
  classical
  rw [← insert_empty, sum_powerset_insert (notMem_empty k), powerset_empty, sum_singleton,
    sum_singleton, insert_empty]

/-- `β_P({k}) = α_P({k}) - 1`. -/
theorem flagH_singleton (k : ℕ) : flagH α {k} = flagF α {k} - 1 := by
  rw [flagH, sum_powerset_singleton_eq]
  simp [flagF_empty_eq_one]
  ring

/-- `β_P({k, l}) = α_P({k, l}) - α_P({k}) - α_P({l}) + 1` for `k ≠ l`. -/
theorem flagH_pair {k l : ℕ} (hkl : k ≠ l) :
    flagH α {k, l} = flagF α {k, l} - flagF α {k} - flagF α {l} + 1 := by
  rw [flagH, sum_powerset_insert (by simpa using hkl), sum_powerset_singleton_eq,
    sum_powerset_singleton_eq]
  have hs : ({k, l} : Finset ℕ) \ {k} = {l} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    grind
  simp [flagF_empty_eq_one, hkl, hs]
  ring

/-- The `ab`-index of a poset of rank `2`: `Ψ = β(∅) a + β({1}) b`. -/
theorem posetABIndex_of_posetRank_top_eq_two [BoundedOrder α]
    (h : posetRank (⊤ : α) = 2) :
    posetABIndex α = flagH α ∅ • FreeAlgebra.ι ℤ ABLetter.a +
      flagH α {1} • FreeAlgebra.ι ℤ ABLetter.b := by
  rw [posetABIndex, h, show Icc 1 (2 - 1) = {1} from rfl, sum_powerset_singleton_eq]
  simp [charMonomial]

/-- The `ab`-index of a poset of rank `3`:
`Ψ = β(∅) aa + β({1}) ba + β({2}) ab + β({1,2}) bb`. -/
theorem posetABIndex_of_posetRank_top_eq_three [BoundedOrder α]
    (h : posetRank (⊤ : α) = 3) :
    posetABIndex α =
      flagH α ∅ • (FreeAlgebra.ι ℤ ABLetter.a * FreeAlgebra.ι ℤ ABLetter.a) +
      flagH α {1} • (FreeAlgebra.ι ℤ ABLetter.b * FreeAlgebra.ι ℤ ABLetter.a) +
      flagH α {2} • (FreeAlgebra.ι ℤ ABLetter.a * FreeAlgebra.ι ℤ ABLetter.b) +
      flagH α {1, 2} • (FreeAlgebra.ι ℤ ABLetter.b * FreeAlgebra.ι ℤ ABLetter.b) := by
  rw [posetABIndex, h, show Icc 1 (3 - 1) = {1, 2} by decide,
    sum_powerset_insert (by decide), sum_powerset_singleton_eq, sum_powerset_singleton_eq]
  simp [charMonomial, List.range']
  abel

end FlagVectors

/-! ### The face lattice of a polygon -/

namespace Polygon

variable {m : ℕ} [NeZero m]

/-- In `Fin m` with `m ≥ 3`, `i + 1 ≠ i`. -/
theorem add_one_ne_self (hm : 3 ≤ m) (i : Fin m) : i + 1 ≠ i := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  intro h
  rw [add_eq_left] at h
  have := congrArg Fin.val h
  rw [Fin.val_one, Fin.val_zero] at this
  omega

/-- In `Fin m` with `m ≥ 3`, `i + 1 + 1 ≠ i`. -/
theorem add_one_add_one_ne_self (hm : 3 ≤ m) (i : Fin m) : i + 1 + 1 ≠ i := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  intro h
  rw [add_assoc, add_eq_left] at h
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The vertex `{i}` of `Q_m`. -/
def vertex (i : Fin m) : Polygon m := ⟨{i}, Or.inl (by simp)⟩

/-- The edge `{i, i + 1}` of `Q_m`. -/
def edge (i : Fin m) : Polygon m := ⟨{i, i + 1}, Or.inr (Or.inr ⟨i, rfl⟩)⟩

/-- Faces of `Q_m` are ordered by inclusion of their vertex sets. -/
theorem le_iff_subset {x y : Polygon m} : x ≤ y ↔ x.1 ⊆ y.1 := Iff.rfl

/-- A face of `Q_m` lies strictly below another iff its vertex set is a proper subset. -/
theorem lt_iff_ssubset {x y : Polygon m} : x < y ↔ x.1 ⊂ y.1 := Iff.rfl

/-- The vertex set of `0̂` is empty. -/
@[simp] theorem coe_bot : (⊥ : Polygon m).1 = ∅ := rfl

/-- The vertex set of `1̂` is all of `Fin m`. -/
@[simp] theorem coe_top : (⊤ : Polygon m).1 = univ := rfl

/-- The vertex set of `vertex i` is `{i}`. -/
@[simp] theorem coe_vertex (i : Fin m) : (vertex i).1 = {i} := rfl

/-- The vertex set of `edge i` is `{i, i + 1}`. -/
@[simp] theorem coe_edge (i : Fin m) : (edge i).1 = {i, i + 1} := rfl

/-- A face of `Q_m` other than `1̂` has at most two vertices. -/
theorem card_le_two (x : Polygon m) (hx : x.1 ≠ univ) : x.1.card ≤ 2 := by
  rcases x.2 with h | h | ⟨i, h⟩
  · omega
  · exact absurd h hx
  · rw [h]
    exact (card_insert_le _ _).trans (by simp)

omit [NeZero m] in
/-- For `m ≥ 3`, a subset of `Fin m` with at most two elements is not all of `Fin m`. -/
theorem ne_univ_of_card_le (hm : 3 ≤ m) {s : Finset (Fin m)} (h : s.card ≤ 2) : s ≠ univ := by
  rintro rfl
  rw [card_univ, Fintype.card_fin] at h
  omega

/-- The rank function of `Q_m`: `3` on `1̂` and the number of vertices elsewhere. -/
def faceRank (x : Polygon m) : ℕ := if x.1 = univ then 3 else x.1.card

/-- The rank of a face other than `1̂` is its number of vertices. -/
theorem faceRank_of_ne (x : Polygon m) (hx : x.1 ≠ univ) : faceRank x = x.1.card := if_neg hx

/-- `1̂` has rank `3`. -/
theorem faceRank_top : faceRank (⊤ : Polygon m) = 3 := if_pos rfl

/-- For `m ≥ 3`, `0̂` has rank `0`. -/
theorem faceRank_bot (hm : 3 ≤ m) : faceRank (⊥ : Polygon m) = 0 := by
  rw [faceRank_of_ne _ (ne_univ_of_card_le hm (by simp))]
  simp

/-- For `m ≥ 3`, every vertex has rank `1`. -/
theorem faceRank_vertex (hm : 3 ≤ m) (i : Fin m) : faceRank (vertex i) = 1 := by
  rw [faceRank_of_ne _ (ne_univ_of_card_le hm (by simp))]
  simp

/-- For `m ≥ 3`, every edge has rank `2`. -/
theorem faceRank_edge (hm : 3 ≤ m) (i : Fin m) : faceRank (edge i) = 2 := by
  have h2 : (edge i).1.card = 2 := card_pair (add_one_ne_self hm i).symm
  rw [faceRank_of_ne _ (ne_univ_of_card_le hm h2.le), h2]

/-- `faceRank` is strictly increasing along `<`. -/
theorem faceRank_lt {x y : Polygon m} (h : x < y) : faceRank x < faceRank y := by
  have hxy : x.1 ⊂ y.1 := lt_iff_ssubset.1 h
  have hx : x.1 ≠ univ := fun hx => hxy.2 (hx ▸ subset_univ _)
  rw [faceRank_of_ne x hx]
  by_cases hy : y.1 = univ
  · rw [faceRank, if_pos hy]
    have := card_le_two x hx
    omega
  · rw [faceRank_of_ne y hy]
    exact card_lt_card hxy

/-- `faceRank` is strictly monotone. -/
theorem faceRank_strictMono : StrictMono (faceRank : Polygon m → ℕ) :=
  fun _ _ h => faceRank_lt h

/-- Every face of `Q_m` has rank at most `3`. -/
theorem faceRank_le_three (x : Polygon m) : faceRank x ≤ 3 := by
  unfold faceRank
  split_ifs with h
  · exact le_rfl
  · have := card_le_two x h
    omega

/-- A face of rank other than `3` is not `1̂`. -/
theorem coe_ne_univ_of_faceRank_ne_three {x : Polygon m} (h : faceRank x ≠ 3) : x.1 ≠ univ :=
  fun hx => h (if_pos hx)

/-- The only face of rank `3` is `1̂`. -/
theorem eq_top_of_faceRank_eq_three {x : Polygon m} (h : faceRank x = 3) : x = ⊤ := by
  by_contra hne
  have hx : x.1 ≠ univ := fun hx => hne (Subtype.ext hx)
  rw [faceRank_of_ne x hx] at h
  have := card_le_two x hx
  omega

/-- The only face of rank `0` is `0̂`. -/
theorem eq_bot_of_faceRank_eq_zero {x : Polygon m} (h : faceRank x = 0) : x = ⊥ := by
  have hx := coe_ne_univ_of_faceRank_ne_three (x := x) (by omega)
  rw [faceRank_of_ne x hx, card_eq_zero] at h
  exact Subtype.ext h

/-- Every face of rank `1` is a vertex. -/
theorem exists_eq_vertex_of_faceRank_eq_one {x : Polygon m} (h : faceRank x = 1) :
    ∃ i, x = vertex i := by
  have hx := coe_ne_univ_of_faceRank_ne_three (x := x) (by omega)
  rw [faceRank_of_ne x hx, card_eq_one] at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, Subtype.ext hi⟩

/-- Every face of rank `2` is an edge. -/
theorem exists_eq_edge_of_faceRank_eq_two {x : Polygon m} (h : faceRank x = 2) :
    ∃ i, x = edge i := by
  have hx := coe_ne_univ_of_faceRank_ne_three (x := x) (by omega)
  rw [faceRank_of_ne x hx] at h
  rcases x.2 with h' | h' | ⟨i, hi⟩
  · omega
  · exact absurd h' hx
  · exact ⟨i, Subtype.ext hi⟩

/-- Every face of `Q_m` is `0̂`, a vertex, an edge or `1̂`. -/
theorem eq_bot_or_vertex_or_edge_or_top (x : Polygon m) :
    x = ⊥ ∨ (∃ i, x = vertex i) ∨ (∃ i, x = edge i) ∨ x = ⊤ := by
  have := faceRank_le_three x
  rcases (show faceRank x = 0 ∨ faceRank x = 1 ∨ faceRank x = 2 ∨ faceRank x = 3 by omega)
    with h | h | h | h
  · exact Or.inl (eq_bot_of_faceRank_eq_zero h)
  · exact Or.inr (Or.inl (exists_eq_vertex_of_faceRank_eq_one h))
  · exact Or.inr (Or.inr (Or.inl (exists_eq_edge_of_faceRank_eq_two h)))
  · exact Or.inr (Or.inr (Or.inr (eq_top_of_faceRank_eq_three h)))

/-- The vertex `i` lies below a face `x` iff `i` is a vertex of `x`. -/
theorem vertex_le_iff {i : Fin m} {x : Polygon m} : vertex i ≤ x ↔ i ∈ x.1 :=
  singleton_subset_iff

/-- Distinct indices give distinct vertices. -/
theorem vertex_injective : Function.Injective (vertex : Fin m → Polygon m) := fun _ _ h =>
  singleton_inj.1 (congrArg Subtype.val h)

/-- For `m ≥ 3`, distinct indices give distinct edges. -/
theorem edge_injective (hm : 3 ≤ m) : Function.Injective (edge : Fin m → Polygon m) := by
  intro i j h
  have h' : ({i, i + 1} : Finset (Fin m)) = {j, j + 1} := congrArg Subtype.val h
  have hi : i ∈ ({j, j + 1} : Finset (Fin m)) := h' ▸ mem_insert_self _ _
  have hj : j ∈ ({i, i + 1} : Finset (Fin m)) := h' ▸ mem_insert_self _ _
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with rfl | rfl
  · rfl
  · rcases hj with h1 | h1
    · exact absurd h1.symm (add_one_ne_self hm j)
    · exact absurd h1.symm (add_one_add_one_ne_self hm j)

/-- For `m ≥ 3`, no vertex is an edge. -/
theorem vertex_ne_edge (hm : 3 ≤ m) (i j : Fin m) : vertex i ≠ edge j := fun h => by
  have := congrArg faceRank h
  rw [faceRank_vertex hm, faceRank_edge hm] at this
  omega

/-- For `m ≥ 3`, no vertex is `1̂`. -/
theorem vertex_ne_top (hm : 3 ≤ m) (i : Fin m) : vertex i ≠ ⊤ := fun h => by
  have := congrArg faceRank h
  rw [faceRank_vertex hm, faceRank_top] at this
  omega

/-- For `m ≥ 3`, no edge is `1̂`. -/
theorem edge_ne_top (hm : 3 ≤ m) (i : Fin m) : edge i ≠ ⊤ := fun h => by
  have := congrArg faceRank h
  rw [faceRank_edge hm, faceRank_top] at this
  omega

/-- For `m ≥ 3`, `0̂` is not a vertex. -/
theorem bot_ne_vertex (hm : 3 ≤ m) (i : Fin m) : ⊥ ≠ vertex i := fun h => by
  have := congrArg faceRank h
  rw [faceRank_vertex hm, faceRank_bot hm] at this
  omega

/-- For `m ≥ 3`, `0̂` is not an edge. -/
theorem bot_ne_edge (hm : 3 ≤ m) (i : Fin m) : ⊥ ≠ edge i := fun h => by
  have := congrArg faceRank h
  rw [faceRank_edge hm, faceRank_bot hm] at this
  omega

/-- For `m ≥ 3`, `0̂ ≠ 1̂` in `Q_m`. -/
theorem bot_ne_top (hm : 3 ≤ m) : (⊥ : Polygon m) ≠ ⊤ := fun h => by
  have := congrArg faceRank h
  rw [faceRank_top, faceRank_bot hm] at this
  omega

/-- For `m ≥ 3`, the face lattice `Q_m` is graded of rank `3`, with rank function `faceRank`. -/
theorem isGradedOfRank_three_and_posetRank (hm : 3 ≤ m) :
    IsGradedOfRank (Polygon m) 3 ∧ ∀ x : Polygon m, posetRank x = faceRank x :=
  isGradedOfRank_of_rankFn faceRank
    (fun s hs => by rw [hs.eq_bot, faceRank_bot hm])
    (fun s t h => by
      have hlt := faceRank_lt h.lt
      by_contra hne
      have h3 := faceRank_le_three t
      rcases (show faceRank s = 0 ∨ faceRank s = 1 by omega) with hs | hs
      · obtain rfl := eq_bot_of_faceRank_eq_zero hs
        obtain ⟨i, hi⟩ : t.1.Nonempty := by
          rw [nonempty_iff_ne_empty]
          intro he
          exact h.lt.ne' (Subtype.ext he)
        refine h.2 (c := vertex i) ?_ ?_
        · exact lt_of_le_of_ne bot_le (bot_ne_vertex hm i)
        · exact lt_of_le_of_ne (vertex_le_iff.2 hi) fun he => by
            have := congrArg faceRank he
            rw [faceRank_vertex hm] at this
            omega
      · obtain ⟨i, rfl⟩ := exists_eq_vertex_of_faceRank_eq_one hs
        obtain rfl := eq_top_of_faceRank_eq_three (show faceRank t = 3 by omega)
        refine h.2 (c := edge i) ?_ ?_
        · exact lt_of_le_of_ne (vertex_le_iff.2 (by simp)) (vertex_ne_edge hm i i)
        · exact lt_of_le_of_ne le_top (edge_ne_top hm i))
    (fun s hs => by rw [hs.eq_top, faceRank_top])

/-- In `Fin m` with `m ≥ 3`, `i - 1 ≠ i`. -/
theorem sub_one_ne_self (hm : 3 ≤ m) (i : Fin m) : i - 1 ≠ i := fun h =>
  add_one_ne_self hm (i - 1) ((sub_add_cancel i 1).trans h.symm)

/-- An interval `[s,t]` of `Q_m` with `t ≠ 1̂` is a boolean algebra, so its alternating sum
vanishes. -/
theorem sum_Icc_neg_one_pow_faceRank_of_ne_top {s t : Polygon m} (hst : s < t)
    (ht : t ≠ ⊤) : ∑ u ∈ Icc s t, (-1 : ℤ) ^ faceRank u = 0 := by
  have ht' : t.1 ≠ univ := fun h => ht (Subtype.ext h)
  have hrank : ∀ u ∈ Icc s t, faceRank u = u.1.card := fun u hu =>
    faceRank_of_ne u fun h => ht' (univ_subset_iff.1 (h ▸ (mem_Icc.1 hu).2))
  rw [sum_congr rfl fun u hu => by rw [hrank u hu],
    show ∑ u ∈ Icc s t, (-1 : ℤ) ^ (u.1 : Finset (Fin m)).card =
      ∑ U ∈ (Icc s t).image (fun u : Polygon m => (u.1 : Finset (Fin m))), (-1 : ℤ) ^ U.card from
    (sum_image (f := fun U : Finset (Fin m) => (-1 : ℤ) ^ U.card) (s := Icc s t)
      (g := fun u : Polygon m => (u.1 : Finset (Fin m))) fun x _ y _ h => Subtype.ext h).symm]
  have himg : (Icc s t).image (fun u : Polygon m => (u.1 : Finset (Fin m))) = Icc s.1 t.1 := by
    ext U
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · rintro ⟨h1, h2⟩
      refine ⟨⟨U, ?_⟩, ⟨h1, h2⟩, rfl⟩
      by_cases hU : U.card ≤ 1
      · exact Or.inl hU
      · have : U = t.1 := eq_of_subset_of_card_le h2 (by have := card_le_two t ht'; omega)
        exact this ▸ t.2
  rw [himg]
  exact sum_Icc_finset_neg_one_pow_card_eq_zero hst

/-- For `m ≥ 3`, the interval `[vertex i, 1̂]` consists of the vertex, the two edges containing
it, and `1̂`. -/
theorem Icc_vertex_top (hm : 3 ≤ m) (i : Fin m) :
    Icc (vertex i) ⊤ = {vertex i, edge (i - 1), edge i, ⊤} := by
  ext u
  rw [mem_Icc]
  simp only [le_top, and_true, vertex_le_iff, mem_insert, mem_singleton]
  rcases eq_bot_or_vertex_or_edge_or_top u with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
  · simp [bot_ne_vertex hm, bot_ne_edge hm, bot_ne_top hm]
  · simp [vertex_injective.eq_iff, vertex_ne_edge hm, vertex_ne_top hm, eq_comm]
  · simp only [coe_edge, mem_insert, mem_singleton, (edge_injective hm).eq_iff,
      (vertex_ne_edge hm _ _).symm, edge_ne_top hm, false_or, or_false, eq_sub_iff_add_eq]
    constructor <;> rintro (rfl | rfl) <;> simp
  · simp [(vertex_ne_top hm _).symm, (edge_ne_top hm _).symm]

/-- For `m ≥ 3`, `∑_{u ∈ [vertex i, 1̂]} (-1)^{ρ(u)} = 0`. -/
theorem sum_Icc_vertex_top (hm : 3 ≤ m) (i : Fin m) :
    ∑ u ∈ Icc (vertex i) ⊤, (-1 : ℤ) ^ faceRank u = 0 := by
  rw [Icc_vertex_top hm, sum_insert, sum_insert, sum_insert, sum_singleton, faceRank_vertex hm,
    faceRank_edge hm, faceRank_edge hm, faceRank_top]
  · norm_num
  · simp [edge_ne_top hm]
  · simp [(edge_injective hm).eq_iff, sub_one_ne_self hm, edge_ne_top hm]
  · simp [vertex_ne_edge hm, vertex_ne_top hm]

/-- For `m ≥ 3`, `Q_m` has `m` faces of rank `1`. -/
theorem card_filter_faceRank_eq_one (hm : 3 ≤ m) : #{x : Polygon m | faceRank x = 1} = m := by
  have : ({x : Polygon m | faceRank x = 1} : Finset _) = univ.image vertex := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => (exists_eq_vertex_of_faceRank_eq_one h).imp fun _ => Eq.symm,
      fun ⟨i, hi⟩ => hi ▸ faceRank_vertex hm i⟩
  rw [this, card_image_of_injective _ vertex_injective, card_univ, Fintype.card_fin]

/-- For `m ≥ 3`, `Q_m` has `m` faces of rank `2`. -/
theorem card_filter_faceRank_eq_two (hm : 3 ≤ m) : #{x : Polygon m | faceRank x = 2} = m := by
  have : ({x : Polygon m | faceRank x = 2} : Finset _) = univ.image edge := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => (exists_eq_edge_of_faceRank_eq_two h).imp fun _ => Eq.symm,
      fun ⟨i, hi⟩ => hi ▸ faceRank_edge hm i⟩
  rw [this, card_image_of_injective _ (edge_injective hm), card_univ, Fintype.card_fin]

/-- For `m ≥ 3`, `∑_{u ∈ Q_m} (-1)^{ρ(u)} = 0`. -/
theorem sum_univ_neg_one_pow_faceRank (hm : 3 ≤ m) :
    ∑ u : Polygon m, (-1 : ℤ) ^ faceRank u = 0 := by
  rw [← sum_fiberwise_of_maps_to (g := faceRank) (t := range 4)
    (fun u _ => mem_range.2 (Nat.lt_succ_of_le (faceRank_le_three u)))]
  have hfib : ∀ k ∈ range 4,
      ∑ u ∈ (univ : Finset (Polygon m)) with faceRank u = k, (-1 : ℤ) ^ faceRank u =
      #{u : Polygon m | faceRank u = k} * (-1) ^ k := by
    intro k _
    rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, nsmul_eq_mul]
  have h0 : #{u : Polygon m | faceRank u = 0} = 1 := by
    rw [card_eq_one]
    refine ⟨⊥, ?_⟩
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨eq_bot_of_faceRank_eq_zero, fun h => h ▸ faceRank_bot hm⟩
  have h3 : #{u : Polygon m | faceRank u = 3} = 1 := by
    rw [card_eq_one]
    refine ⟨⊤, ?_⟩
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨eq_top_of_faceRank_eq_three, fun h => h ▸ faceRank_top⟩
  rw [sum_congr rfl hfib]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [h0, h3, card_filter_faceRank_eq_one hm, card_filter_faceRank_eq_two hm]
  ring

/-- For `m ≥ 3`, the face lattice `Q_m` is Eulerian. -/
theorem isEulerian_of_three_le (hm : 3 ≤ m) : IsEulerian (Polygon m) := by
  obtain ⟨hg, hρ⟩ := isGradedOfRank_three_and_posetRank hm
  refine (isEulerian_iff_forall_sum_Icc_neg_one_pow_eq_zero hg).2 fun s t hst => ?_
  simp_rw [hρ]
  rcases eq_or_ne t ⊤ with rfl | ht
  · rcases eq_bot_or_vertex_or_edge_or_top s with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · have : Icc (⊥ : Polygon m) ⊤ = univ := by
        ext u
        simp
      rw [this]
      exact sum_univ_neg_one_pow_faceRank hm
    · exact sum_Icc_vertex_top hm i
    · exact sum_Icc_neg_one_pow_eq_zero_of_eq_add_one faceRank faceRank_strictMono hst
        (by rw [faceRank_top, faceRank_edge hm])
    · exact (lt_irrefl _ hst).elim
  · exact sum_Icc_neg_one_pow_faceRank_of_ne_top hst ht

/-- The vertex `j` lies on the edge `{i, i + 1}` iff `j = i` or `j = i + 1`. -/
theorem vertex_le_edge_iff {i j : Fin m} : vertex j ≤ edge i ↔ j = i ∨ j = i + 1 := by
  rw [vertex_le_iff]
  simp

/-- For `m ≥ 3`, the poset rank of `Q_m` is strictly monotone. -/
theorem posetRank_strictMono (hm : 3 ≤ m) : StrictMono (posetRank : Polygon m → ℕ) := by
  intro x y h
  simpa only [(isGradedOfRank_three_and_posetRank hm).2] using faceRank_lt h

/-- `α_{Q_m}({1}) = m`, the number of vertices. -/
theorem flagF_singleton_one (hm : 3 ≤ m) : flagF (Polygon m) {1} = m := by
  have hρ := (isGradedOfRank_three_and_posetRank hm).2
  rw [flagF_singleton_eq_card (posetRank_strictMono hm)
      ⟨vertex 0, by rw [hρ, faceRank_vertex hm]⟩,
    Nat.card_congr (Equiv.subtypeEquivRight (q := fun x : Polygon m => faceRank x = 1)
      fun x => by rw [hρ]),
    Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_faceRank_eq_one hm]

/-- `α_{Q_m}({2}) = m`, the number of edges. -/
theorem flagF_singleton_two (hm : 3 ≤ m) : flagF (Polygon m) {2} = m := by
  have hρ := (isGradedOfRank_three_and_posetRank hm).2
  rw [flagF_singleton_eq_card (posetRank_strictMono hm)
      ⟨edge 0, by rw [hρ, faceRank_edge hm]⟩,
    Nat.card_congr (Equiv.subtypeEquivRight (q := fun x : Polygon m => faceRank x = 2)
      fun x => by rw [hρ]),
    Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_faceRank_eq_two hm]

/-- `α_{Q_m}({1, 2}) = 2m`, the number of incident vertex-edge pairs. -/
theorem flagF_pair_one_two (hm : 3 ≤ m) : flagF (Polygon m) {1, 2} = 2 * m := by
  have hρ := (isGradedOfRank_three_and_posetRank hm).2
  have hlt : ∀ (i : Fin m) (b : Bool), vertex (if b then i + 1 else i) < edge i := fun i b =>
    lt_of_le_of_ne (vertex_le_edge_iff.2 (by cases b <;> simp)) (vertex_ne_edge hm _ _)
  rw [flagF_pair_eq_card (posetRank_strictMono hm) (by norm_num)
      ⟨vertex 0, by rw [hρ, faceRank_vertex hm]⟩
      (fun x hx => by
        rw [hρ] at hx
        obtain ⟨i, rfl⟩ := exists_eq_vertex_of_faceRank_eq_one hx
        exact ⟨edge i, by simpa using hlt i false, by rw [hρ, faceRank_edge hm]⟩)
      (fun y hy => by
        rw [hρ] at hy
        obtain ⟨i, rfl⟩ := exists_eq_edge_of_faceRank_eq_two hy
        exact ⟨vertex i, by simpa using hlt i false, by rw [hρ, faceRank_vertex hm]⟩)]
  let f : Fin m × Bool →
      {p : Polygon m × Polygon m // p.1 < p.2 ∧ posetRank p.1 = 1 ∧ posetRank p.2 = 2} :=
    fun q => ⟨(vertex (if q.2 then q.1 + 1 else q.1), edge q.1), hlt q.1 q.2,
      by rw [hρ, faceRank_vertex hm], by rw [hρ, faceRank_edge hm]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun ⟨i, b⟩ ⟨j, c⟩ h => ?_, fun ⟨⟨x, y⟩, hxy, hx, hy⟩ => ?_⟩
    · have h1 : vertex (if b then i + 1 else i) = vertex (if c then j + 1 else j) ∧
          edge i = edge j := Prod.ext_iff.1 (congrArg Subtype.val h)
      obtain rfl := edge_injective hm h1.2
      have h2 := vertex_injective h1.1
      cases b <;> cases c
      · rfl
      · exact absurd h2.symm (add_one_ne_self hm i)
      · exact absurd h2 (add_one_ne_self hm i)
      · rfl
    · rw [hρ] at hx hy
      obtain ⟨j, rfl⟩ := exists_eq_vertex_of_faceRank_eq_one hx
      obtain ⟨i, rfl⟩ := exists_eq_edge_of_faceRank_eq_two hy
      rcases vertex_le_edge_iff.1 hxy.le with rfl | rfl
      · exact ⟨(j, false), rfl⟩
      · exact ⟨(i, true), rfl⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

end Polygon

end EnumerativeCombinatorics
