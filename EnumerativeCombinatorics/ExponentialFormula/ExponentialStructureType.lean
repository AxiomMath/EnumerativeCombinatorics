/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.ExponentialFormula.ExponentialStructure
public import EnumerativeCombinatorics.ExponentialFormula.PartitionLatticeRank

/-!
# Section 5.5: uniqueness of the type

Minimal elements and intervals in finite products of posets, and the consequence that the type of
an element of an exponential structure is well defined (p. 45). The ranks, rank-one partitions and
single-block counts these rest on are in
`EnumerativeCombinatorics.ExponentialFormula.PartitionLatticeRank`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

universe u

/-- Lemma (p. 45): `x` is minimal in `P₁ × ⋯ × P_m` if and only if every coordinate `x j` is
minimal in `P j`. -/
@[enumerative_combinatorics "lem_5_5_p45_min_prod"]
theorem isMin_pi_iff {m : ℕ} {P : Fin m → Type*} [∀ j, PartialOrder (P j)] (x : ∀ j, P j) :
    IsMin x ↔ ∀ j, IsMin (x j) := by
  refine ⟨fun h j u hu => ?_, fun h y hy i => h i (hy i)⟩
  simpa using h (update_le_iff.2 ⟨hu, fun _ _ => le_rfl⟩) j

/-- Lemma (p. 45): for `x ≤ y` in `P₁ × ⋯ × P_m`, the coordinate map `z ↦ (z₁, …, z_m)` is an
order isomorphism from `[x, y]` onto `[x₁, y₁] × ⋯ × [x_m, y_m]`. -/
@[enumerative_combinatorics "lem_5_5_p45_icc_pi"]
theorem exists_orderIso_Icc_pi {m : ℕ} {P : Fin m → Type*} [∀ j, PartialOrder (P j)]
    (x y : ∀ j, P j) (hxy : x ≤ y) :
    ∃ e : Set.Icc x y ≃o ((j : Fin m) → Set.Icc (x j) (y j)),
      ∀ z j, (e z j : P j) = (z : ∀ j, P j) j := by
  have _ := hxy
  exact ⟨{ toFun := fun z j => ⟨z.1 j, z.2.1 j, z.2.2 j⟩
           invFun := fun w => ⟨fun j => (w j).1, fun j => (w j).2.1, fun j => (w j).2.2⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_rel_iff' := Iff.rfl }, fun _ _ => rfl⟩

/-- If every element of `s` is at most `M`, then `∑_{a ∈ s} C(a, M)` counts the copies of `M`
in `s`. -/
theorem multiset_sum_map_choose_eq_count {s : Multiset ℕ} {M : ℕ} (hs : ∀ a ∈ s, a ≤ M) :
    (s.map (·.choose M)).sum = s.count M := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons,
      ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)]
    rcases (hs a (Multiset.mem_cons_self a s)).lt_or_eq with h | rfl
    · simp [Nat.choose_eq_zero_of_lt h, h.ne', add_comm]
    · simp [add_comm]

/-- Two multisets of positive integers with the same sum and the same sums of `C(·, k)` for every
`k ≥ 2` are equal. -/
theorem multiset_eq_of_sum_choose_eq : ∀ (s t : Multiset ℕ), (∀ a ∈ s, 0 < a) →
    (∀ a ∈ t, 0 < a) → s.sum = t.sum →
    (∀ k, 2 ≤ k → (s.map (·.choose k)).sum = (t.map (·.choose k)).sum) → s = t := by
  intro s
  induction hn : Multiset.card s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  intro t hs ht hsum hchoose
  by_cases hbig : ∃ a ∈ s + t, 2 ≤ a
  · obtain ⟨a, ha, h2a⟩ := hbig
    obtain ⟨M, hM, hMmax⟩ : ∃ M ∈ s + t, ∀ x ∈ s + t, x ≤ M :=
      Multiset.exists_max_image (s := s + t) id fun h => by simp [h] at ha
    have hcount : s.count M = t.count M := by
      rw [← multiset_sum_map_choose_eq_count fun x hx => hMmax x (Multiset.mem_add.2 (.inl hx)),
        ← multiset_sum_map_choose_eq_count fun x hx => hMmax x (Multiset.mem_add.2 (.inr hx))]
      exact hchoose M (h2a.trans (hMmax a ha))
    have hMs : M ∈ s := by
      rcases Multiset.mem_add.1 hM with h | h
      · exact h
      · rwa [← Multiset.count_pos, hcount, Multiset.count_pos]
    have hMt : M ∈ t := by
      rwa [← Multiset.count_pos, ← hcount, Multiset.count_pos]
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hMs
    obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hMt
    rw [Multiset.card_cons] at hn
    congr 1
    refine ih (Multiset.card s') (by omega) s' rfl t'
      (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      (fun x hx => ht x (Multiset.mem_cons_of_mem hx)) ?_ fun k hk => ?_
    · simpa using hsum
    · simpa using hchoose k hk
  · simp only [not_exists, not_and, not_le] at hbig
    have h1 : ∀ u : Multiset ℕ, (∀ a ∈ u, 0 < a) → (∀ a ∈ u, a < 2) →
        u = Multiset.replicate (Multiset.card u) 1 := fun u hu hu2 =>
      Multiset.eq_replicate_card.2 fun a ha => by
        have := hu a ha
        have := hu2 a ha
        omega
    rw [h1 s hs fun a ha => hbig a (Multiset.mem_add.2 (.inl ha)),
      h1 t ht fun a ha => hbig a (Multiset.mem_add.2 (.inr ha))] at hsum ⊢
    simp only [Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    rw [hsum]

/-- Lemma (p. 45): two families of positive integers with the same sum and the same sums of
`C(·, k)` for every `k ≥ 2` give the same multiset. -/
@[enumerative_combinatorics "lem_5_5_p45_multiset_of_choose"]
theorem multiset_map_eq_of_sum_choose_eq {m m' : ℕ} (b : Fin m → ℕ) (c : Fin m' → ℕ)
    (hb : ∀ j, 0 < b j) (hc : ∀ j, 0 < c j) (hsum : ∑ j, b j = ∑ j, c j)
    (hchoose : ∀ k, 2 ≤ k → ∑ j, (b j).choose k = ∑ j, (c j).choose k) :
    univ.val.map b = univ.val.map c := by
  refine multiset_eq_of_sum_choose_eq _ _ (by simpa using hb) (by simpa using hc) hsum
    fun k hk => ?_
  have h := hchoose k hk
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum] at h
  simpa only [Multiset.map_map, Function.comp_def] using h

/-- The single-block count is invariant under order isomorphisms. -/
theorem singleBlockCount_congr {P P' : Type*} [PartialOrder P] [Fintype P] [PartialOrder P']
    [Fintype P'] (e : P ≃o P') (k : ℕ) : singleBlockCount P k = singleBlockCount P' k := by
  classical
  unfold singleBlockCount
  refine Finset.card_equiv e.toEquiv fun x => ?_
  have hcard : #{y : P | y ≤ x ∧ posetRank y = 1} = #{y : P' | y ≤ e x ∧ posetRank y = 1} :=
    Finset.card_equiv e.toEquiv fun y => by
      simp [posetRank_orderIso]
  simp [posetRank_orderIso, ← hcard]

/-- Lemma (p. 45, uniqueness of the type): if `Π_{b₁} × ⋯ × Π_{b_m} ≅ Π_{c₁} × ⋯ × Π_{c_{m'}}`
for positive `bⱼ`, `cⱼ` with `∑ bⱼ = ∑ cⱼ`, then `{b₁, …, b_m} = {c₁, …, c_{m'}}`. -/
@[enumerative_combinatorics "lem_5_5_p45_type_unique"]
theorem multiset_map_eq_of_orderIso_pi_setPartitionLattice {m m' : ℕ} (b : Fin m → ℕ)
    (c : Fin m' → ℕ) (hb : ∀ j, 0 < b j) (hc : ∀ j, 0 < c j) (hsum : ∑ j, b j = ∑ j, c j)
    (e : ((j : Fin m) → SetPartitionLattice (b j)) ≃o ((j : Fin m') → SetPartitionLattice (c j))) :
    univ.val.map b = univ.val.map c :=
  multiset_map_eq_of_sum_choose_eq b c hb hc hsum fun k hk => by
    rw [← singleBlockCount_pi_setPartitionLattice b hb hk,
      ← singleBlockCount_pi_setPartitionLattice c hc hk, singleBlockCount_congr e]

/-- An interval `[a, b]` of `P` contained in a subset `S` is isomorphic to the interval
`[a, b]` of `S`. -/
def orderIsoIccSubtype {P : Type*} [PartialOrder P] (S : Set P) {a b : P} (ha : a ∈ S)
    (hb : b ∈ S) (hS : Set.Icc a b ⊆ S) :
    Set.Icc a b ≃o Set.Icc (⟨a, ha⟩ : S) ⟨b, hb⟩ where
  toFun z := ⟨⟨z.1, hS z.2⟩, z.2.1, z.2.2⟩
  invFun w := ⟨w.1.1, w.2.1, w.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- An order isomorphism `e` restricts to an isomorphism `[a, b] ≃o [e a, e b]`. -/
def orderIsoIccOfOrderIso {P P' : Type*} [PartialOrder P] [PartialOrder P'] (e : P ≃o P')
    (a b : P) : Set.Icc a b ≃o Set.Icc (e a) (e b) where
  toFun z := ⟨e z, e.monotone z.2.1, e.monotone z.2.2⟩
  invFun w := ⟨e.symm w, by simpa using e.symm.monotone w.2.1,
    by simpa using e.symm.monotone w.2.2⟩
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := e.le_iff_le

variable {Q : ℕ → Type u} [∀ n, PartialOrder (Q n)] [∀ n, Finite (Q n)]

/-- Lemma (p. 45): if `Λ_π ≅ Q_{b₁} × ⋯ × Q_{b_m}` for positive `bⱼ` and `ρ ≤ π` is minimal in
`Q n`, then `[ρ, π] ≅ Π_{b₁} × ⋯ × Π_{b_m}`. -/
@[enumerative_combinatorics "lem_5_5_p45_interval_of_lower"]
theorem IsExponentialStructure.nonempty_orderIso_Icc_of_orderIso_Iic
    (hQ : IsExponentialStructure Q) {n : ℕ} (hn : 0 < n) (π : Q n) {m : ℕ} (b : Fin m → ℕ)
    (hb : ∀ j, 0 < b j) (hΛ : Nonempty (Set.Iic π ≃o ((j : Fin m) → Q (b j)))) (ρ : Q n)
    (hρ : IsMin ρ) (hρπ : ρ ≤ π) :
    Nonempty (Set.Icc ρ π ≃o ((j : Fin m) → SetPartitionLattice (b j))) := by
  have _ := hn
  obtain ⟨φ⟩ := hΛ
  set r := φ ⟨ρ, hρπ⟩
  set s := φ ⟨π, le_rfl⟩
  have hr : IsMin r := by
    refine (φ.isMin_apply).2 fun u hu => ?_
    exact hρ (show u.1 ≤ ρ from hu)
  have hs : ∀ w, w ≤ s := fun w => by
    rw [← φ.apply_symm_apply w]
    exact φ.monotone (show (φ.symm w).1 ≤ π from (φ.symm w).2)
  have hrj := (isMin_pi_iff r).1 hr
  have hsj : ∀ j (u : Q (b j)), u ≤ s j := fun j u => by
    simpa using hs (Function.update s j u) j
  have hrs : r ≤ s := hs r
  obtain ⟨E, -⟩ := exists_orderIso_Icc_pi r s hrs
  have ψ : ∀ j, Set.Icc (r j) (s j) ≃o SetPartitionLattice (b j) := fun j =>
    (hQ.nonempty_orderIso_Icc_of_isMin (hb j) (hrj j) (hsj j)).some
  exact ⟨((orderIsoIccSubtype (Set.Iic π) hρπ le_rfl fun z hz => hz.2).trans
    (orderIsoIccOfOrderIso φ _ _)).trans (E.trans (OrderIso.piCongrRight' ψ))⟩

/-- Lemma (p. 45, the type is well defined): if `1̂` is the greatest element of `Q n`, `ρ ≤ π` is
minimal and `e : [ρ, 1̂] ≃o Π_n`, then the parts of `λ(π)` are the block sizes of `e(π)`. -/
@[enumerative_combinatorics "lem_5_5_p45_type_wd"]
theorem IsExponentialStructure.expType_parts_eq_map_card (hQ : IsExponentialStructure Q)
    {n : ℕ} (hn : 0 < n) (t : Q n) (ht : ∀ x, x ≤ t) (π ρ : Q n) (hρ : IsMin ρ) (hρπ : ρ ≤ π)
    (e : Set.Icc ρ t ≃o SetPartitionLattice n) :
    (expType π).parts = (e ⟨π, hρπ, ht π⟩).parts.val.map card := by
  obtain ⟨-, m, b, -, -, hbpos, hbsum, hparts, -, hΛ⟩ := hQ.exists_realization_expType hn π
  obtain ⟨I₁⟩ := hQ.nonempty_orderIso_Icc_of_orderIso_Iic hn π b hbpos hΛ ρ hρ hρπ
  set σ := e ⟨π, hρπ, ht π⟩
  have hbot : e ⟨ρ, le_rfl, ht ρ⟩ = ⊥ := by
    refine isMin_iff_eq_bot.1 ((e.isMin_apply).2 fun u hu => ?_)
    exact show ρ ≤ u.1 from u.2.1
  let I₂ : Set.Icc ρ π ≃o Set.Icc (⊥ : SetPartitionLattice n) σ :=
    ((orderIsoIccSubtype (Set.Icc ρ t) ⟨le_rfl, ht ρ⟩ ⟨hρπ, ht π⟩
      fun z hz => ⟨hz.1, ht z⟩).trans (orderIsoIccOfOrderIso e _ _)).trans
      (OrderIso.setCongr _ _ (by rw [hbot]))
  let B : Fin (Fintype.card σ.parts) ≃ σ.parts := (Fintype.equivFin _).symm
  obtain ⟨I₃⟩ := SetPartitionLattice.nonempty_orderIso_Icc_bot σ B
  have hcpos : ∀ i, 0 < #(B i).1 := fun i => card_pos.2 (σ.nonempty_of_mem_parts (B i).2)
  have hcsum : ∑ i, #(B i).1 = n := by
    rw [Equiv.sum_comp B (fun p => #p.1), Finset.sum_coe_sort σ.parts card, σ.sum_card_parts,
      card_univ, Fintype.card_fin]
  have key := multiset_map_eq_of_orderIso_pi_setPartitionLattice b (fun i => #(B i).1) hbpos
    hcpos (hbsum.trans hcsum.symm) ((I₁.symm.trans I₂).trans I₃)
  rw [← hparts, key]
  calc (univ : Finset (Fin (Fintype.card σ.parts))).val.map (fun i => #(B i).1)
      = ((univ : Finset (Fin (Fintype.card σ.parts))).val.map B).map (fun p => #p.1) := by
        rw [Multiset.map_map]
        rfl
    _ = σ.parts.val.map card := by
        rw [Multiset.map_univ_val_equiv, Finset.univ_eq_attach, Finset.attach_val]
        exact Multiset.attach_map_val' σ.parts.val card

end EnumerativeCombinatorics
