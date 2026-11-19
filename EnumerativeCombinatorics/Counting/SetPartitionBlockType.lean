/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# The block type of a set partition, and the number of set partitions of a given type

The type of a set partition of a finite type `α` is the partition of `#α` formed by its block
sizes. Counting the partitions of a given type:
`#{σ ∈ Π_n : type σ = λ} · ∏ᵢ (i!)^{aᵢ} aᵢ! = n!` (Stanley, *Enumerative Combinatorics* Vol. 2,
proof of Lemma 5.5.3, p. 47).

## Main definitions

* `Finpartition.blockType`: the type of a set partition.

## Main results

* `card_finpartition_map_card_parts_eq_mul_prod`: the count for partitions of any finset `s`.
* `card_blockType_eq_mul_prod`: the count for `Π_n`.

## Implementation notes

The count is proved by induction on the multiset of block sizes: for a part `k`, counting pairs
`(P, B)` with `B` a block of size `k` of `P` in two ways gives
`#{P of type k :: m} · (aₖ + 1) = C(#s, k) · #{Q of type m}`, a partition of `s` with block `B`
corresponding to a partition of `s \ B` via `Finpartition.avoid` and `Finpartition.extend`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The type of a set partition: the partition of `#α` formed by its block sizes. -/
def Finpartition.blockType {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Finpartition (univ : Finset α)) : Nat.Partition (Fintype.card α) where
  parts := σ.parts.val.map card
  parts_pos := by
    intro i hi
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hi
    exact card_pos.2 (σ.nonempty_of_mem_parts hB)
  parts_sum := by
    rw [← card_univ, ← σ.sum_card_parts]
    rfl

section Helpers

variable {α : Type*} [DecidableEq α]

/-- Removing a part `B` of a partition `P` of `s` leaves the other parts as a partition of
`s \ B`. -/
theorem _root_.Finpartition.parts_avoid_of_mem {s B : Finset α} (P : Finpartition s)
    (hB : B ∈ P.parts) : (P.avoid B).parts = P.parts.erase B := by
  ext C
  rw [Finpartition.mem_avoid, mem_erase]
  constructor
  · rintro ⟨D, hD, hDB, rfl⟩
    have hne : D ≠ B := fun h => hDB h.le
    have hd : Disjoint D B := P.disjoint hD hB hne
    rw [hd.sdiff_eq_left]
    exact ⟨hne, hD⟩
  · rintro ⟨hCB, hC⟩
    have hdisj : Disjoint C B := P.disjoint hC hB hCB
    exact ⟨C, hC, fun hle => P.ne_bot hC (hdisj.eq_bot_of_le hle), hdisj.sdiff_eq_left⟩

/-- The multiplicity of `k` among the block sizes of `P` is the number of blocks of size `k`. -/
theorem _root_.Finpartition.count_map_card_parts {s : Finset α} (P : Finpartition s) (k : ℕ) :
    (P.parts.val.map card).count k = #{B ∈ P.parts | #B = k} := by
  rw [Multiset.count_map]
  simp only [Finset.card]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

/-- The product `∏ᵢ (i!)^{aᵢ} aᵢ!` of a multiset with one more part `k`. -/
theorem prod_factorial_pow_count_mul_cons (k : ℕ) (m : Multiset ℕ) :
    ∏ i ∈ (k ::ₘ m).toFinset, (i.factorial ^ (k ::ₘ m).count i * ((k ::ₘ m).count i).factorial) =
      k.factorial * (m.count k + 1) *
        ∏ i ∈ m.toFinset, (i.factorial ^ m.count i * (m.count i).factorial) := by
  have h1 : ∏ i ∈ m.toFinset, (i.factorial ^ m.count i * (m.count i).factorial) =
      ∏ i ∈ insert k m.toFinset, (i.factorial ^ m.count i * (m.count i).factorial) :=
    prod_subset (subset_insert _ _) fun i _ hi => by
      rw [Multiset.count_eq_zero.2 (by simpa using hi)]
      simp
  rw [Multiset.toFinset_cons, h1, ← mul_prod_erase _ _ (mem_insert_self k _),
    ← mul_prod_erase (insert k m.toFinset) _ (mem_insert_self k _),
    prod_congr rfl fun i hi => by rw [Multiset.count_cons_of_ne (ne_of_mem_erase hi)],
    Multiset.count_cons_self, pow_succ, Nat.factorial_succ]
  ring

/-- The number of `k`-subsets of `s` that are blocks of `P` is the multiplicity of `k` among the
block sizes of `P`. -/
theorem _root_.Finpartition.card_filter_powersetCard_mem_parts {s : Finset α}
    (P : Finpartition s) (k : ℕ) :
    #{B ∈ powersetCard k s | B ∈ P.parts} = (P.parts.val.map card).count k := by
  rw [Finpartition.count_map_card_parts]
  congr 1
  ext B
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨P.le h.1, h.2⟩, h.1⟩⟩

/-- Partitions of `s` with block sizes `k :: m` having `B` as a block correspond to partitions of
`s \ B` with block sizes `m`. -/
theorem card_finpartition_mem_parts_eq {s B : Finset α} {k : ℕ} (m : Multiset ℕ)
    (hBs : B ⊆ s) (hBk : #B = k) (hk : 0 < k) :
    #{P ∈ ({P : Finpartition s | P.parts.val.map card = k ::ₘ m} : Finset _) | B ∈ P.parts} =
      #{Q : Finpartition (s \ B) | Q.parts.val.map card = m} := by
  have hBne : B ≠ ⊥ := (card_pos.1 (hBk ▸ hk)).ne_empty
  have hnot : ∀ Q : Finpartition (s \ B), B ∉ Q.parts := fun Q hQ =>
    hBne (disjoint_self.1 (subset_sdiff.1 (Q.le hQ)).2)
  have hdisj : Disjoint (s \ B) B := sdiff_disjoint
  have hsup : s \ B ⊔ B = s := sdiff_sup_cancel hBs
  have hext : ∀ Q : Finpartition (s \ B), (Q.extend hBne hdisj hsup).parts = insert B Q.parts :=
    fun Q => rfl
  have hmap : ∀ P : Finpartition s, B ∈ P.parts →
      P.parts.val.map card = k ::ₘ (P.avoid B).parts.val.map card := by
    intro P hP
    rw [P.parts_avoid_of_mem hP, Finset.erase_val, ← hBk, ← Multiset.map_cons card B,
      Multiset.cons_erase hP]
  apply card_nbij' (fun P => P.avoid B) (fun Q => Q.extend hBne hdisj hsup)
  · intro P hP
    simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at hP ⊢
    rw [hmap P hP.2] at hP
    exact Multiset.cons_inj_right _ |>.1 hP.1
  · intro Q hQ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at hQ ⊢
    rw [hext, Finset.insert_val_of_notMem (hnot Q), Multiset.map_cons, hQ, hBk]
    exact ⟨rfl, mem_insert_self _ _⟩
  · intro P hP
    simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at hP
    exact Finpartition.ext (by rw [hext, P.parts_avoid_of_mem hP.2, insert_erase hP.2])
  · intro Q _
    have hBQ : B ∈ (Q.extend hBne hdisj hsup).parts := hext Q ▸ mem_insert_self _ _
    exact Finpartition.ext (by
      rw [Finpartition.parts_avoid_of_mem _ hBQ, hext, erase_insert (hnot Q)])

/-- The number of partitions of a finset `s` whose multiset of block sizes is `m`, cleared of
denominators: `#{P | block sizes of P = m} · ∏ᵢ (i!)^{aᵢ} aᵢ! = #s!`, where `aᵢ` is the
multiplicity of `i` in `m`. -/
theorem card_finpartition_map_card_parts_eq_mul_prod (m : Multiset ℕ) (hm : ∀ a ∈ m, 0 < a)
    (s : Finset α) (hs : m.sum = #s) :
    #{P : Finpartition s | P.parts.val.map card = m} *
      ∏ i ∈ m.toFinset, (i.factorial ^ m.count i * (m.count i).factorial) = (#s).factorial := by
  induction m using Multiset.induction_on generalizing s with
  | empty =>
    obtain rfl : s = ∅ := card_eq_zero.1 (by simpa using hs.symm)
    rw [Multiset.toFinset_zero, prod_empty, mul_one, card_empty, Nat.factorial_zero,
      card_eq_one]
    refine ⟨Finpartition.empty _, ?_⟩
    ext P
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    have hP : P.parts = ∅ := Finpartition.parts_eq_empty_iff.2 rfl
    exact ⟨fun _ => Finpartition.ext (by rw [hP]; rfl), fun _ => by rw [hP]; rfl⟩
  | cons k m ih =>
    have hk : 0 < k := hm k (Multiset.mem_cons_self _ _)
    have hm' : ∀ a ∈ m, 0 < a := fun a ha => hm a (Multiset.mem_cons_of_mem ha)
    rw [Multiset.sum_cons] at hs
    have hks : k ≤ #s := by omega
    set F : Finset (Finpartition s) := {P : Finpartition s | P.parts.val.map card = k ::ₘ m}
      with hF
    have hA : ∑ P ∈ F, #{B ∈ powersetCard k s | B ∈ P.parts} = #F * (m.count k + 1) := by
      rw [sum_const_nat]
      intro P hP
      rw [hF, mem_filter] at hP
      rw [P.card_filter_powersetCard_mem_parts, hP.2, Multiset.count_cons_self]
    have hC : ∀ B ∈ powersetCard k s, #{P ∈ F | B ∈ P.parts} =
        #{Q : Finpartition (s \ B) | Q.parts.val.map card = m} := fun B hB =>
      card_finpartition_mem_parts_eq m (mem_powersetCard.1 hB).1 (mem_powersetCard.1 hB).2 hk
    have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (P : Finpartition s)
      (B : Finset α) => B ∈ P.parts) (s := F) (t := powersetCard k s)
    simp only [bipartiteAbove, bipartiteBelow] at hsum
    rw [hA, sum_congr rfl hC] at hsum
    have hsdiff : ∀ B ∈ powersetCard k s, m.sum = #(s \ B) := by
      intro B hB
      rw [mem_powersetCard] at hB
      rw [card_sdiff_of_subset hB.1, hB.2]
      omega
    rw [prod_factorial_pow_count_mul_cons, ← Nat.choose_mul_factorial_mul_factorial hks]
    calc #F * (k.factorial * (m.count k + 1) *
          ∏ i ∈ m.toFinset, (i.factorial ^ m.count i * (m.count i).factorial))
        = k.factorial * ((#F * (m.count k + 1)) *
          ∏ i ∈ m.toFinset, (i.factorial ^ m.count i * (m.count i).factorial)) := by ring
      _ = k.factorial * ∑ B ∈ powersetCard k s, (#s - k).factorial := by
          rw [hsum, sum_mul]
          congr 1
          refine sum_congr rfl fun B hB => ?_
          rw [ih hm' _ (hsdiff B hB), ← hsdiff B hB]
          congr 1
          omega
      _ = (#s).choose k * k.factorial * (#s - k).factorial := by
          rw [sum_const, card_powersetCard, smul_eq_mul]
          ring

end Helpers

/-- The number of set partitions of `[n]` of type `λ`, cleared of denominators (proof of
Lemma 5.5.3, p. 47): `#{σ ∈ Π_n : type σ = λ} · ∏ᵢ (i!)^{aᵢ} aᵢ! = n!`, where `aᵢ` is the
multiplicity of `i` in `λ`. -/
@[enumerative_combinatorics "lem_5_5_p47_partition_type_count"]
theorem card_blockType_eq_mul_prod (n : ℕ) (μ : Nat.Partition n) :
    #{σ : SetPartitionLattice n | (Finpartition.blockType σ).parts = μ.parts} *
      ∏ i ∈ Icc 1 n, (i.factorial ^ μ.parts.count i * (μ.parts.count i).factorial) =
      n.factorial := by
  have hprod : ∏ i ∈ Icc 1 n, (i.factorial ^ μ.parts.count i * (μ.parts.count i).factorial) =
      ∏ i ∈ μ.parts.toFinset, (i.factorial ^ μ.parts.count i * (μ.parts.count i).factorial) := by
    refine (prod_subset (fun i hi => ?_) fun i _ hi => ?_).symm
    · rw [Multiset.mem_toFinset] at hi
      exact mem_Icc.2 ⟨μ.parts_pos hi, μ.le_of_mem_parts hi⟩
    · rw [Multiset.count_eq_zero.2 (by simpa using hi)]
      simp
  rw [hprod]
  have h := card_finpartition_map_card_parts_eq_mul_prod μ.parts (fun a ha => μ.parts_pos ha)
    (univ : Finset (Fin n)) (by rw [μ.parts_sum, card_univ, Fintype.card_fin])
  rwa [card_univ, Fintype.card_fin] at h

end EnumerativeCombinatorics
