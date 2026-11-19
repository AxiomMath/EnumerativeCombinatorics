/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.Counting.SetPartition
public import EnumerativeCombinatorics.InclusionExclusion.RookPolynomial
public import EnumerativeCombinatorics.InclusionExclusion.ShiftedSequence
public import EnumerativeCombinatorics.InclusionExclusion.ShiftedSequenceCount

/-!
# Ferrers boards (Section 2.4)

Theorem 2.4.1 through Corollary 2.4.5 of Stanley, *Enumerative Combinatorics* Vol. 1: the rook
numbers of a Ferrers board of nondecreasing shape `(b_1, …, b_m)` satisfy
`∑_k r_k (x)_{m-k} = ∏_i (x + s_i)` with `s_i = b_i - i + 1`, which gives the rook numbers of the
staircase, characterises Ferrers boards with equal rook polynomials, and counts them.

The recurrence behind Theorem 2.4.1: appending a column of height `h`, at least the height of
every column of a Ferrers board `B`, a placement of `k + 1` nonattacking rooks either avoids the
new column or puts one rook in it, in one of the `h - k` rows not used by the other `k` rooks.

## Main results

* `sum_rookNumber_mul_descPochhammer_ferrersBoard`: Theorem 2.4.1.
* `rookNumber_ferrersBoard_range`: the staircase has rook numbers `S(m, m - k)`.
* `rookPolynomial_ferrersBoard_eq_iff`: equal rook polynomials iff equal multisets of `s_i`.
* `numSameRook_eq_prod_multichoose`: Theorem 2.4.4.
* `existsUnique_strictMono_ferrersBoard`: Corollary 2.4.5.

## Implementation notes

Shapes are lists indexed from `0`, so the book's `s_i = b_i - i + 1` is `b[i] - i` here. Padding a
shape with initial zeros, `d ↦ replicate (t - d.length) 0 ++ d`, identifies the shapes with
positive parts and the rook polynomial of `c` with the nondecreasing sequences of length `t` with
the multiset of shifts of `c` padded; its inverse keeps the positive entries.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 1][stanley2012]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- A square of the Ferrers board of shape `b` lies in one of the columns `1, …, b.length`, at a
row between `1` and the height of its column. -/
theorem mem_ferrersBoard {b : List ℕ} {p : ℕ × ℕ} :
    p ∈ ferrersBoard b ↔ ∃ i < b.length, ∃ j ∈ Icc 1 (b.getD i 0), (i + 1, j) = p := by
  simp [ferrersBoard]

/-- Appending a column of height `h` to the Ferrers board of shape `b` adds the squares
`(b.length + 1, j)`, `1 ≤ j ≤ h`. -/
theorem ferrersBoard_append_singleton (b : List ℕ) (h : ℕ) :
    ferrersBoard (b ++ [h]) =
      ferrersBoard b ∪ (Icc 1 h).image fun j => (b.length + 1, j) := by
  ext ⟨x, y⟩
  simp only [mem_ferrersBoard, mem_union, mem_image, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨i, hi, j, hj, hij⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · left
      refine ⟨i, hi, j, ?_, hij⟩
      rwa [List.getD_append _ _ _ _ hi] at hj
    · right
      refine ⟨j, ?_, hij⟩
      simpa using hj
  · rintro (⟨i, hi, j, hj, hij⟩ | ⟨j, hj, hij⟩)
    · refine ⟨i, by omega, j, ?_, hij⟩
      rwa [List.getD_append _ _ _ _ hi]
    · refine ⟨b.length, by omega, j, ?_, hij⟩
      simpa using hj

/-- Every square of the Ferrers board of shape `b` lies in a column at most `b.length`. -/
theorem fst_le_length_of_mem_ferrersBoard {b : List ℕ} {p : ℕ × ℕ} (hp : p ∈ ferrersBoard b) :
    p.1 ≤ b.length := by
  obtain ⟨i, hi, j, -, rfl⟩ := mem_ferrersBoard.1 hp
  simpa using hi

/-- If every column height is at most `h`, every square lies in a row between `1` and `h`. -/
theorem snd_mem_Icc_of_mem_ferrersBoard {b : List ℕ} {h : ℕ} (hb : ∀ x ∈ b, x ≤ h) {p : ℕ × ℕ}
    (hp : p ∈ ferrersBoard b) : p.2 ∈ Icc 1 h := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_ferrersBoard.1 hp
  rw [mem_Icc] at hj ⊢
  refine ⟨hj.1, hj.2.trans ?_⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact hb _ (List.getElem_mem hi)

/-- In a nonattacking set no two rooks share a row, so it has as many rows as rooks. -/
theorem IsNonattacking.card_image_snd {α β : Type*} [DecidableEq β]
    {C : Finset (α × β)} (hC : IsNonattacking C) : #(C.image Prod.snd) = #C := by
  refine card_image_of_injOn fun p hp q hq hpq => ?_
  by_contra hne
  exact (hC p hp q hq hne).2 hpq

/-- A rook sharing no row or column with a nonattacking set can be added to it. -/
theorem IsNonattacking.insert {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C : Finset (α × β)} {a : α × β} (hC : IsNonattacking C)
    (ha : ∀ p ∈ C, a.1 ≠ p.1 ∧ a.2 ≠ p.2) : IsNonattacking (insert a C) := by
  intro p hp q hq hpq
  rw [mem_insert] at hp hq
  rcases hp with rfl | hp <;> rcases hq with rfl | hq
  · exact absurd rfl hpq
  · exact ha q hq
  · exact ⟨(ha p hp).1.symm, (ha p hp).2.symm⟩
  · exact hC p hp q hq hpq

/-- The placements of `k` rooks on `B ∪ B'` are those on `B` and those not contained in `B`. -/
theorem rookNumber_union_eq_add {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B B' : Finset (α × β)) (k : ℕ) :
    rookNumber (B ∪ B') k =
      rookNumber B k + #{C ∈ (B ∪ B').powersetCard k | IsNonattacking C ∧ ¬ C ⊆ B} := by
  unfold rookNumber
  rw [← card_filter_add_card_filter_not (p := fun C => C ⊆ B), filter_filter, filter_filter]
  congr 2
  ext C
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hC⟩, hn, hCB⟩
    exact ⟨⟨hCB, hC⟩, hn⟩
  · rintro ⟨⟨hCB, hC⟩, hn⟩
    exact ⟨⟨hCB.trans subset_union_left, hC⟩, hn, hCB⟩

/-- If `B` avoids the column `c`, a placement of `k + 1` nonattacking rooks on `B` together
with the squares `(c, j)`, `j ∈ s`, that meets the new column is a placement `D` of `k`
rooks on `B` with one rook added in a row of `s` not used by `D`. -/
theorem card_filter_nonattacking_not_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {B : Finset (α × β)} {c : α} (hB : ∀ p ∈ B, p.1 ≠ c) (s : Finset β) (k : ℕ) :
    #{C ∈ (B ∪ s.image fun j => (c, j)).powersetCard (k + 1) |
        IsNonattacking C ∧ ¬ C ⊆ B} =
      ∑ D ∈ {D ∈ B.powersetCard k | IsNonattacking D}, #(s \ D.image Prod.snd) := by
  have hnotB : ∀ j, (c, j) ∉ B := fun j hj => hB _ hj rfl
  rw [← card_sigma]
  symm
  refine card_bij (fun x _ => insert (c, x.2) x.1) ?_ ?_ ?_
  · rintro ⟨D, j⟩ hx
    simp only [mem_sigma, mem_filter, mem_powersetCard, mem_sdiff, mem_image, not_exists,
      not_and] at hx
    obtain ⟨⟨⟨hDB, hDk⟩, hDn⟩, hj, hjD⟩ := hx
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨insert_subset (mem_union_right _ (mem_image.2 ⟨j, hj, rfl⟩))
      (hDB.trans subset_union_left), ?_⟩, hDn.insert fun q hq => ⟨?_, fun e => hjD q hq e.symm⟩,
      fun hsub => hnotB j (hsub (mem_insert_self _ _))⟩
    · rw [card_insert_of_notMem fun h' => hnotB j (hDB h'), hDk]
    · exact (hB q (hDB hq)).symm
  · rintro ⟨D, j⟩ hx ⟨D', j'⟩ hx' heq
    simp only [mem_sigma, mem_filter, mem_powersetCard] at hx hx'
    simp only at heq
    obtain rfl : j = j' := by
      have hmem : (c, j) ∈ insert (c, j') D' := heq ▸ mem_insert_self _ _
      rcases mem_insert.1 hmem with e | e
      · exact (Prod.mk.inj e).2
      · exact absurd (hx'.1.1.1 e) (hnotB j)
    have := congrArg (fun s => s.erase (c, j)) heq
    rw [erase_insert (fun e => hnotB j (hx.1.1.1 e)),
      erase_insert (fun e => hnotB j (hx'.1.1.1 e))] at this
    rw [this]
  · intro C hC
    simp only [mem_filter, mem_powersetCard] at hC
    obtain ⟨⟨hCsub, hCk⟩, hCn, hCB⟩ := hC
    obtain ⟨x, hxC, hxB⟩ := not_subset.1 hCB
    obtain ⟨j, hj, rfl⟩ := mem_image.1 ((mem_union.1 (hCsub hxC)).resolve_left hxB)
    have hEB : C.erase (c, j) ⊆ B := by
      intro y hy
      obtain ⟨hyx, hyC⟩ := mem_erase.1 hy
      rcases mem_union.1 (hCsub hyC) with h' | h'
      · exact h'
      · obtain ⟨j', -, rfl⟩ := mem_image.1 h'
        exact absurd rfl (hCn _ hyC _ hxC hyx).1
    refine ⟨⟨C.erase (c, j), j⟩, ?_, insert_erase hxC⟩
    simp only [mem_sigma, mem_filter, mem_powersetCard, mem_sdiff, mem_image, not_exists,
      not_and]
    exact ⟨⟨⟨hEB, by simp [card_erase_of_mem hxC, hCk]⟩,
      fun p hp q hq => hCn p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)⟩, hj,
      fun p hp e => (hCn _ (mem_of_mem_erase hp) _ hxC (ne_of_mem_erase hp)).2 e⟩

/-- If `B'` is the Ferrers board `B` with a column of height `h` appended, where `h` is at least
every column height of `B`, then `r_{k+1}(B') = r_{k+1}(B) + (h - k) r_k(B)`. -/
theorem rookNumber_ferrersBoard_append_singleton {b : List ℕ} {h : ℕ}
    (hb : ∀ x ∈ b, x ≤ h) (k : ℕ) :
    (rookNumber (ferrersBoard (b ++ [h])) (k + 1) : ℤ) =
      rookNumber (ferrersBoard b) (k + 1) + ((h : ℤ) - k) * rookNumber (ferrersBoard b) k := by
  rw [ferrersBoard_append_singleton, rookNumber_union_eq_add,
    card_filter_nonattacking_not_subset fun _ hp e =>
      by have := fst_le_length_of_mem_ferrersBoard (b := b) hp; omega]
  set Dset := {D ∈ (ferrersBoard b).powersetCard k | IsNonattacking D} with hDset
  have hrows : ∀ D ∈ Dset, D.image Prod.snd ⊆ Icc 1 h ∧ #(D.image Prod.snd) = k := by
    intro D hD
    simp only [hDset, mem_filter, mem_powersetCard] at hD
    exact ⟨image_subset_iff.2 fun p hp => snd_mem_Icc_of_mem_ferrersBoard hb (hD.1.1 hp),
      hD.2.card_image_snd.trans hD.1.2⟩
  have hsum : ∑ D ∈ Dset, #(Icc 1 h \ D.image Prod.snd) = #Dset * (h - k) := by
    refine sum_const_nat fun D hD => ?_
    obtain ⟨h1, h2⟩ := hrows D hD
    rw [card_sdiff_of_subset h1, h2, Nat.card_Icc]
    omega
  rw [hsum, show rookNumber (ferrersBoard b) k = #Dset from rfl]
  by_cases hk : k ≤ h
  · push_cast [hk]
    ring
  · have : Dset = ∅ := by
      refine eq_empty_of_forall_notMem fun D hD => hk ?_
      obtain ⟨h1, h2⟩ := hrows D hD
      have := card_le_card h1
      rw [h2, Nat.card_Icc] at this
      omega
    simp [this]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial

/-- A product over `Fin l.length` of `f (l[i] - i)` equals the product over `range l.length` of
`f (l.getD i 0 - i)`. -/
theorem prod_fin_length_eq_prod_range {M : Type*} [CommMonoid M] (l : List ℕ) (f : ℤ → M) :
    ∏ i : Fin l.length, f ((l.get i : ℤ) - i) =
      ∏ i ∈ range l.length, f ((l.getD i 0 : ℤ) - i) := by
  rw [Finset.prod_range]
  exact Finset.prod_congr rfl fun i _ => by simp

/-- Theorem 2.4.1: for the Ferrers board of nondecreasing shape `(b_1, …, b_m)` and
`s_i = b_i - i + 1`, `∑_k r_k (x)_{m-k} = ∏_{i=1}^m (x + s_i)`. -/
@[enumerative_combinatorics "thm_2_4_1"]
theorem sum_rookNumber_mul_descPochhammer_ferrersBoard {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) :
    ∑ k ∈ range (b.length + 1),
        C (rookNumber (ferrersBoard b) k : ℤ) * descPochhammer ℤ (b.length - k) =
      ∏ i : Fin b.length, (X + C ((b.get i : ℤ) - i)) := by
  rw [prod_fin_length_eq_prod_range b (fun s => X + C s)]
  induction b using List.reverseRecOn with
  | nil => simp [rookNumber_zero]
  | append_singleton b h ih =>
    have hb' : b.Pairwise (· ≤ ·) := (List.pairwise_append.1 hb).1
    have hbh : ∀ x ∈ b, x ≤ h := fun x hx =>
      (List.pairwise_append.1 hb).2.2 x hx h (by simp)
    specialize ih hb'
    have hprod : ∏ i ∈ range (b ++ [h]).length, (X + C ((((b ++ [h]).getD i 0 : ℕ) : ℤ) - i)) =
        (∏ i ∈ range b.length, (X + C (((b.getD i 0 : ℕ) : ℤ) - i))) *
          (X + C ((h : ℤ) - b.length)) := by
      rw [List.length_append, List.length_singleton, prod_range_succ,
        List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [List.getD_append _ _ _ _ (mem_range.1 hi)]
    rw [hprod, ← ih, List.length_append, List.length_singleton]
    set m := b.length with hm
    set r : ℕ → ℤ := fun k => (rookNumber (ferrersBoard b) k : ℤ) with hr
    have hrec : ∀ k, (rookNumber (ferrersBoard (b ++ [h])) (k + 1) : ℤ) =
        r (k + 1) + ((h : ℤ) - k) * r k := rookNumber_ferrersBoard_append_singleton hbh
    have hr0 : (rookNumber (ferrersBoard (b ++ [h])) 0 : ℤ) = r 0 := by
      simp [hr, rookNumber_zero]
    have hrm : r (m + 1) = 0 := by
      simp [hr, rookNumber_ferrersBoard_eq_zero (Nat.lt_succ_self m)]
    rw [sum_range_succ']
    simp only [hrec, hr0, Nat.add_sub_add_right, Nat.sub_zero, C_add, C_mul, add_mul,
      sum_add_distrib]
    have hshift : ∑ k ∈ range (m + 1), C (r (k + 1)) * descPochhammer ℤ (m - k) +
        C (r 0) * descPochhammer ℤ (m + 1) =
        ∑ k ∈ range (m + 1), C (r k) * descPochhammer ℤ (m + 1 - k) := by
      have := sum_range_succ' (fun k => C (r k) * descPochhammer ℤ (m + 1 - k)) (m + 1)
      rw [sum_range_succ, hrm] at this
      simpa [Nat.add_sub_add_right] using this.symm
    rw [add_right_comm, hshift, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    simp only [hr]
    have hk : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [show m + 1 - k = (m - k) + 1 by omega, descPochhammer_succ_right]
    rw [show ((m - k : ℕ) : ℤ[X]) = C ((m : ℤ) - k) by rw [← map_natCast C, Nat.cast_sub hk]]
    simp only [C_sub, map_natCast]
    ring

/-- Corollary 2.4.2: the staircase of shape `(0, 1, …, m - 1)` has `r_k = S(m, m - k)`. -/
@[enumerative_combinatorics "cor_2_4_2"]
theorem rookNumber_ferrersBoard_range {m k : ℕ} (hk : k ≤ m) :
    rookNumber (ferrersBoard (List.range m)) k = Nat.stirlingSecond m (m - k) := by
  have hb : (List.range m).Pairwise (· ≤ ·) := (List.pairwise_lt_range).imp le_of_lt
  have h1 := sum_rookNumber_mul_descPochhammer_ferrersBoard hb
  rw [prod_fin_length_eq_prod_range _ (fun s => X + C s), List.length_range] at h1
  have hX : ∏ i ∈ range m, (X + C ((((List.range m).getD i 0 : ℕ) : ℤ) - i)) = (X : ℤ[X]) ^ m := by
    rw [← card_range m, ← prod_const, card_range]
    refine prod_congr rfl fun i hi => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_range (mem_range.1 hi)]
  rw [hX, X_pow_eq_sum_stirlingSecond_mul_descPochhammer] at h1
  exact_mod_cast eq_of_sum_C_mul_descPochhammer_eq
    (a := fun k => (rookNumber (ferrersBoard (List.range m)) k : ℤ))
    (b := fun k => (Nat.stirlingSecond m (m - k) : ℤ)) (m := m) (by
      rw [h1, ← sum_range_reflect]
      simp only [add_tsub_cancel_right]) k hk

/-- The roots of `∏_{a ∈ S} (X + C a)` are the negatives of the elements of `S`. -/
theorem roots_prod_map_X_add_C {R : Type*} [CommRing R] [IsDomain R] (S : Multiset R) :
    ((S.map fun a => X + C a).prod).roots = S.map Neg.neg := by
  rw [show S.map (fun a => X + C a) = (S.map Neg.neg).map (fun a => X - C a) by
    simp [Multiset.map_map], roots_multiset_prod_X_sub_C]

/-- Theorem 2.4.1 with the product written over the multiset of the `s_i`. -/
theorem sum_rookNumber_mul_descPochhammer_ferrersBoard_eq_prod_map {d : List ℕ}
    (hd : d.Pairwise (· ≤ ·)) :
    ∑ k ∈ range (d.length + 1),
        C (rookNumber (ferrersBoard d) k : ℤ) * descPochhammer ℤ (d.length - k) =
      ((List.ofFn fun i : Fin d.length => (d.get i : ℤ) - i : Multiset ℤ).map
        fun a => X + C a).prod := by
  rw [sum_rookNumber_mul_descPochhammer_ferrersBoard hd, Multiset.map_coe, Multiset.prod_coe,
    List.map_ofFn, List.prod_ofFn]
  rfl

/-- Corollary 2.4.3: two Ferrers boards of nondecreasing shapes with the same number `m` of
columns (empty columns allowed) have the same rook polynomial if and only if their multisets of
the numbers `s_i` are the same. -/
@[enumerative_combinatorics "cor_2_4_3"]
theorem rookPolynomial_ferrersBoard_eq_iff {b c : List ℕ} (hb : b.Pairwise (· ≤ ·))
    (hc : c.Pairwise (· ≤ ·)) (hbc : b.length = c.length) :
    rookPolynomial (ferrersBoard b) = rookPolynomial (ferrersBoard c) ↔
      (List.ofFn fun i : Fin b.length => (b.get i : ℤ) - i : Multiset ℤ) =
        (List.ofFn fun i : Fin c.length => (c.get i : ℤ) - i : Multiset ℤ) := by
  rw [rookPolynomial_eq_rookPolynomial_iff]
  refine ⟨fun h => ?_, fun h k => ?_⟩
  · have e := sum_rookNumber_mul_descPochhammer_ferrersBoard_eq_prod_map hb
    have hsum : ∑ k ∈ range (b.length + 1),
        C (rookNumber (ferrersBoard b) k : ℤ) * descPochhammer ℤ (b.length - k) =
        ∑ k ∈ range (c.length + 1),
        C (rookNumber (ferrersBoard c) k : ℤ) * descPochhammer ℤ (c.length - k) := by
      rw [hbc]
      simp only [h]
    rw [hsum, sum_rookNumber_mul_descPochhammer_ferrersBoard_eq_prod_map hc] at e
    have := congrArg Polynomial.roots e
    rw [roots_prod_map_X_add_C, roots_prod_map_X_add_C] at this
    exact (Multiset.map_injective neg_injective this).symm
  · have e := sum_rookNumber_mul_descPochhammer_ferrersBoard_eq_prod_map hb
    rw [h, ← sum_rookNumber_mul_descPochhammer_ferrersBoard_eq_prod_map hc, ← hbc] at e
    by_cases hk : k ≤ b.length
    · exact_mod_cast eq_of_sum_C_mul_descPochhammer_eq
        (a := fun k => (rookNumber (ferrersBoard b) k : ℤ))
        (b := fun k => (rookNumber (ferrersBoard c) k : ℤ)) e k hk
    · rw [rookNumber_ferrersBoard_eq_zero (by omega), rookNumber_ferrersBoard_eq_zero (by omega)]

/-- Ferrers boards with the same rook polynomial have shapes with the same sum. -/
theorem sum_eq_of_rookPolynomial_ferrersBoard_eq {c d : List ℕ}
    (h : rookPolynomial (ferrersBoard d) = rookPolynomial (ferrersBoard c)) : d.sum = c.sum := by
  have := (rookPolynomial_eq_rookPolynomial_iff _ _).1 h 1
  rwa [rookNumber_one, rookNumber_one, card_ferrersBoard, card_ferrersBoard] at this

/-- The nondecreasing shapes with positive parts sharing the rook polynomial of the board of
shape `c` are the sorted partitions of `c.sum` doing so. -/
theorem setOf_rookPolynomial_ferrersBoard_eq_image (c : List ℕ) :
    {d : List ℕ | d.Pairwise (· ≤ ·) ∧ (∀ x ∈ d, 0 < x) ∧
      rookPolynomial (ferrersBoard d) = rookPolynomial (ferrersBoard c)} =
      (fun p : Nat.Partition c.sum => p.parts.sort (· ≤ ·)) ''
        {p | rookPolynomial (ferrersBoard (p.parts.sort (· ≤ ·))) =
          rookPolynomial (ferrersBoard c)} := by
  ext d
  constructor
  · rintro ⟨hd, hpos, h⟩
    refine ⟨⟨d, fun hi => hpos _ hi,
      (Multiset.sum_coe d).trans (sum_eq_of_rookPolynomial_ferrersBoard_eq h)⟩, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, Multiset.coe_sort, List.mergeSort_eq_self _ hd, h]
    · simp only [Multiset.coe_sort, List.mergeSort_eq_self _ hd]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Multiset.pairwise_sort _ _, fun x hx => p.parts_pos ((Multiset.mem_sort _).1 hx), hp⟩

/-- Sorting the parts of a partition of `n` is injective. -/
theorem injective_sort_parts (n : ℕ) :
    Function.Injective fun p : Nat.Partition n => p.parts.sort (· ≤ ·) :=
  fun p q h =>
    Nat.Partition.ext <| by simpa using congrArg (fun l : List ℕ => (l : Multiset ℕ)) h

/-- The Ferrers boards with no empty columns sharing the rook polynomial of the Ferrers board of
shape `c` form a finite set (p. 236): they all have `r_1(B) = #B` squares. -/
@[enumerative_combinatorics "lem_2_4_p236_num_same_rook_finite"]
theorem setOf_rookPolynomial_ferrersBoard_eq_finite {c : List ℕ} (hc : c.Pairwise (· ≤ ·)) :
    {d : List ℕ | d.Pairwise (· ≤ ·) ∧ (∀ x ∈ d, 0 < x) ∧
      rookPolynomial (ferrersBoard d) = rookPolynomial (ferrersBoard c)}.Finite := by
  have _ := hc
  rw [setOf_rookPolynomial_ferrersBoard_eq_image]
  exact Set.toFinite _ |>.image _

/-- `f(c_1, …, c_m)` of Theorem 2.4.4 is the number of Ferrers boards with no empty columns
(nondecreasing shapes with positive parts) having the rook polynomial of the board of shape `c`. -/
@[enumerative_combinatorics "lem_2_4_p236_num_same_rook_spec"]
theorem numSameRook_eq_ncard {c : List ℕ} (hc : c.Pairwise (· ≤ ·)) :
    numSameRook c = Set.ncard {d : List ℕ | d.Pairwise (· ≤ ·) ∧ (∀ x ∈ d, 0 < x) ∧
      rookPolynomial (ferrersBoard d) = rookPolynomial (ferrersBoard c)} := by
  have _ := hc
  classical
  rw [setOf_rookPolynomial_ferrersBoard_eq_image,
    Set.ncard_image_of_injective _ (injective_sort_parts _), numSameRook,
    ← Set.ncard_coe_finset, coe_filter]
  simp

/-- The padding of Theorem 2.4.4 exists (p. 236): enough initial `0`s added to a nondecreasing
shape `c` give a shape `(b_1, …, b_t)` with `s_1 = 0` and `s_i < 0` for `2 ≤ i ≤ t`
(0-indexed: `b[0] = 0` and `b[i] < i` for `1 ≤ i < t`). -/
@[enumerative_combinatorics "lem_2_4_p236_padding_exists"]
theorem exists_zero_padding {c : List ℕ} (hc : c.Pairwise (· ≤ ·)) :
    ∃ t, c.length ≤ t ∧ (List.replicate (t - c.length) 0 ++ c).getD 0 0 = 0 ∧
      ∀ i, 1 ≤ i → i < t → (List.replicate (t - c.length) 0 ++ c).getD i 0 < i := by
  have _ := hc
  have hle : ∀ j, c.getD j 0 ≤ c.sum := fun j => by
    by_cases hj : j < c.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact List.le_sum_of_mem (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _
  refine ⟨c.length + c.sum + 1, by omega, ?_, fun i hi1 hit => ?_⟩ <;>
    rw [show c.length + c.sum + 1 - c.length = c.sum + 1 by omega]
  · simp [List.replicate_succ]
  · by_cases hip : i < c.sum + 1
    · rw [List.getD_append _ _ _ _ (by simpa using hip)]
      simp [List.getD_eq_getElem?_getD, hip]
      omega
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      have := hle (i - (List.replicate (c.sum + 1) 0).length)
      omega

/-- Prepending zeros to a nondecreasing list of natural numbers gives a nondecreasing list. -/
theorem pairwise_replicate_zero_append {d : List ℕ} (hd : d.Pairwise (· ≤ ·)) (n : ℕ) :
    (List.replicate n 0 ++ d).Pairwise (· ≤ ·) :=
  List.pairwise_append.2 ⟨List.pairwise_replicate.2 (Or.inr le_rfl), hd,
    fun x hx y _ => by simp [List.eq_of_mem_replicate hx]⟩

/-- The positive entries of `replicate n 0 ++ d` form `d` when every entry of `d` is positive. -/
theorem filter_replicate_zero_append {d : List ℕ} (hd : ∀ x ∈ d, 0 < x) (n : ℕ) :
    (List.replicate n 0 ++ d).filter (0 < ·) = d := by
  rw [List.filter_append, (List.filter_eq_self (l := d)).2 (by simpa using hd)]
  simp

/-- A nondecreasing list of natural numbers is its positive entries preceded by zeros. -/
theorem eq_replicate_zero_append_filter {e : List ℕ} (he : e.Pairwise (· ≤ ·)) :
    e = List.replicate (e.length - (e.filter (0 < ·)).length) 0 ++ e.filter (0 < ·) := by
  induction e with
  | nil => simp
  | cons a e ih =>
    rw [List.pairwise_cons] at he
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hle := List.length_filter_le (fun x => decide (0 < x)) e
      simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg, List.length_cons]
      rw [show e.length + 1 - (e.filter (0 < ·)).length =
        (e.length - (e.filter (0 < ·)).length) + 1 by omega, List.replicate_succ,
        List.cons_append, ← ih he.2]
    · have hpos : ∀ x ∈ a :: e, 0 < x :=
        List.forall_mem_cons.2 ⟨ha, fun x hx => ha.trans_le (he.1 x hx)⟩
      rw [List.filter_eq_self.2 (by simpa using hpos)]
      simp

/-- A nondecreasing shape with positive parts having the rook polynomial of the board of shape
`c` has at most `t` columns, for `t` as in Theorem 2.4.4. -/
theorem length_le_of_rookPolynomial_ferrersBoard_eq {c d : List ℕ} (hc : c.Pairwise (· ≤ ·))
    {t : ℕ} (ht : c.length ≤ t) (hs₀ : (List.replicate (t - c.length) 0 ++ c).getD 0 0 = 0)
    (hs : ∀ i, 1 ≤ i → i < t → (List.replicate (t - c.length) 0 ++ c).getD i 0 < i)
    (hd : d.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ d, 0 < x)
    (h : rookPolynomial (ferrersBoard d) = rookPolynomial (ferrersBoard c)) :
    d.length ≤ t := by
  set b := List.replicate (t - c.length) 0 ++ c with hbdef
  have hbl : b.length = t := by simp [hbdef]; omega
  have hb : b.Pairwise (· ≤ ·) := pairwise_replicate_zero_append hc _
  have hs' : ∀ i, 1 ≤ i → i < b.length → b.getD i 0 < i := fun i h1 h2 => hs i h1 (hbl ▸ h2)
  rw [← hbl]
  refine length_le_of_shift_multiset_eq hs₀ hs' hpos (T := max t d.length) (by omega)
    (by omega) ?_
  refine (rookPolynomial_ferrersBoard_eq_iff (pairwise_replicate_zero_append hd _)
    (pairwise_replicate_zero_append hb _) (by simp; omega)).1 ?_
  rw [rookPolynomial_ferrersBoard_replicate_zero_append,
    rookPolynomial_ferrersBoard_replicate_zero_append, hbdef,
    rookPolynomial_ferrersBoard_replicate_zero_append, h]

/-- Padding with zeros to length `t` maps the nondecreasing shapes with positive parts having the
rook polynomial of the board of shape `c` onto the nondecreasing sequences of length `t` with the
multiset of shifts of `c` padded to length `t`. -/
theorem image_replicate_zero_append_setOf_rookPolynomial_eq {c : List ℕ}
    (hc : c.Pairwise (· ≤ ·)) {t : ℕ} (ht : c.length ≤ t)
    (hs₀ : (List.replicate (t - c.length) 0 ++ c).getD 0 0 = 0)
    (hs : ∀ i, 1 ≤ i → i < t → (List.replicate (t - c.length) 0 ++ c).getD i 0 < i) :
    (fun d => List.replicate (t - d.length) 0 ++ d) ''
        {d : List ℕ | d.Pairwise (· ≤ ·) ∧ (∀ x ∈ d, 0 < x) ∧
          rookPolynomial (ferrersBoard d) = rookPolynomial (ferrersBoard c)} =
      {e : List ℕ | e.length = (List.replicate (t - c.length) 0 ++ c).length ∧
        e.Pairwise (· ≤ ·) ∧
        (List.ofFn fun i : Fin e.length => (e.get i : ℤ) - i : Multiset ℤ) =
          (List.ofFn fun i : Fin (List.replicate (t - c.length) 0 ++ c).length =>
            ((List.replicate (t - c.length) 0 ++ c).get i : ℤ) - i : Multiset ℤ)} := by
  set b := List.replicate (t - c.length) 0 ++ c with hbdef
  have hbl : b.length = t := by simp [hbdef]; omega
  have hb : b.Pairwise (· ≤ ·) := pairwise_replicate_zero_append hc _
  have hrb : rookPolynomial (ferrersBoard b) = rookPolynomial (ferrersBoard c) :=
    rookPolynomial_ferrersBoard_replicate_zero_append _ _
  ext e
  constructor
  · rintro ⟨d, ⟨hd, hpos, h⟩, rfl⟩
    have hdt := length_le_of_rookPolynomial_ferrersBoard_eq hc ht hs₀ hs hd hpos h
    have hlen : (List.replicate (t - d.length) 0 ++ d).length = b.length := by simp; omega
    refine ⟨hlen, pairwise_replicate_zero_append hd _, ?_⟩
    refine (rookPolynomial_ferrersBoard_eq_iff (pairwise_replicate_zero_append hd _) hb hlen).1 ?_
    rw [rookPolynomial_ferrersBoard_replicate_zero_append, h, hrb]
  · rintro ⟨hlen, he, hsh⟩
    have hpos : ∀ x ∈ e.filter (0 < ·), 0 < x := fun x hx => by simpa using (List.mem_filter.1 hx).2
    have heq := eq_replicate_zero_append_filter he
    refine ⟨e.filter (0 < ·), ⟨he.filter _, hpos, ?_⟩, ?_⟩
    · have := (rookPolynomial_ferrersBoard_eq_iff he hb hlen).2 hsh
      rw [heq, rookPolynomial_ferrersBoard_replicate_zero_append] at this
      rw [this, hrb]
    · rw [← hbl, ← hlen]
      exact heq.symm

/-- Theorem 2.4.4: let `c` be nondecreasing and pad it with initial `0`s to a shape
`b = (b_1, …, b_t)` with `s_1 = 0` and `s_i < 0` for `2 ≤ i ≤ t`, where `s_i = b_i - i + 1`. If
`a_i` of the `s_j` equal `-i`, then `f(c) = ∏_{i ≥ 1} C(a_i + a_{i+1} - 1, a_{i+1})`, the factor
being the multiset coefficient `((a_i, a_{i+1}))` (so `C(-1, 0) = 1`). Factors with `i > t` are
`((0, 0)) = 1`. -/
@[enumerative_combinatorics "thm_2_4_4"]
theorem numSameRook_eq_prod_multichoose {c : List ℕ} (hc : c.Pairwise (· ≤ ·)) {t : ℕ}
    (ht : c.length ≤ t) (hs₀ : (List.replicate (t - c.length) 0 ++ c).getD 0 0 = 0)
    (hs : ∀ i, 1 ≤ i → i < t → (List.replicate (t - c.length) 0 ++ c).getD i 0 < i) :
    numSameRook c = ∏ i ∈ Icc 1 t, Nat.multichoose
      #{j : Fin t | ((List.replicate (t - c.length) 0 ++ c).getD j 0 : ℤ) - j = -(i : ℤ)}
      #{j : Fin t |
        ((List.replicate (t - c.length) 0 ++ c).getD j 0 : ℤ) - j = -((i + 1 : ℕ) : ℤ)} := by
  have hbl : (List.replicate (t - c.length) 0 ++ c).length = t := by simp; omega
  have hinj : Set.InjOn (fun d : List ℕ => List.replicate (t - d.length) 0 ++ d)
      {d : List ℕ | d.Pairwise (· ≤ ·) ∧ (∀ x ∈ d, 0 < x) ∧
        rookPolynomial (ferrersBoard d) = rookPolynomial (ferrersBoard c)} := by
    intro d hd d' hd' h
    rw [← filter_replicate_zero_append hd.2.1 (t - d.length),
      ← filter_replicate_zero_append hd'.2.1 (t - d'.length)]
    exact congrArg _ h
  rw [numSameRook_eq_ncard hc, ← hinj.ncard_image,
    image_replicate_zero_append_setOf_rookPolynomial_eq hc ht hs₀ hs,
    ncard_pairwise_shift_multiset_eq hs₀ fun i h1 h2 => hs i h1 (hbl ▸ h2), hbl]

/-- Corollary 2.4.5: for every Ferrers board `B` there is a unique Ferrers board whose columns
have distinct nonzero lengths and that has the same rook polynomial as `B`. -/
@[enumerative_combinatorics "cor_2_4_5"]
theorem existsUnique_strictMono_ferrersBoard {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) :
    ∃! d : List ℕ, d.Pairwise (· < ·) ∧ (∀ x ∈ d, 0 < x) ∧
      rookPolynomial (ferrersBoard d) = rookPolynomial (ferrersBoard b) := by
  obtain ⟨t, ht, hs₀, hs⟩ := exists_zero_padding hb
  have hb' : (List.replicate (t - b.length) 0 ++ b).Pairwise (· ≤ ·) :=
    pairwise_replicate_zero_append hb _
  have hbl : (List.replicate (t - b.length) 0 ++ b).length = t := by simp; omega
  have hrb : rookPolynomial (ferrersBoard (List.replicate (t - b.length) 0 ++ b)) =
      rookPolynomial (ferrersBoard b) := rookPolynomial_ferrersBoard_replicate_zero_append _ _
  obtain ⟨e, ⟨hel, he, hsh, hlt⟩, huniq⟩ :=
    existsUnique_shift_multiset_eq hb' hs₀ (fun i h1 h2 => hs i h1 (hbl ▸ h2))
  refine ⟨e.filter (0 < ·), ⟨hlt, fun x hx => by simpa using (List.mem_filter.1 hx).2, ?_⟩, ?_⟩
  · have := (rookPolynomial_ferrersBoard_eq_iff he hb' hel).2 hsh
    rw [eq_replicate_zero_append_filter he, rookPolynomial_ferrersBoard_replicate_zero_append]
      at this
    rw [this, hrb]
  · rintro d ⟨hd, hpos, h⟩
    have hmem : List.replicate (t - d.length) 0 ++ d ∈
        (fun d => List.replicate (t - d.length) 0 ++ d) ''
          {d : List ℕ | d.Pairwise (· ≤ ·) ∧ (∀ x ∈ d, 0 < x) ∧
            rookPolynomial (ferrersBoard d) = rookPolynomial (ferrersBoard b)} :=
      ⟨d, ⟨hd.imp le_of_lt, hpos, h⟩, rfl⟩
    rw [image_replicate_zero_append_setOf_rookPolynomial_eq hb ht hs₀ hs] at hmem
    obtain ⟨hl, hp, hs'⟩ := hmem
    have := huniq _ ⟨hl, hp, hs', by rwa [filter_replicate_zero_append hpos]⟩
    rw [← this, filter_replicate_zero_append hpos]

end EnumerativeCombinatorics
