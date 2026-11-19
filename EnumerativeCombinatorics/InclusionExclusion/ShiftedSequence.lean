/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.Star
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Multiset.OrderedMonoid
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.Tactic.Ring.RingNF
public import EnumerativeCombinatorics.InclusionExclusion.ShiftedSequenceCount

/-!
# Sequences with a given multiset of shifts (Section 2.4)

Facts behind Theorem 2.4.4 and Corollary 2.4.5 of Stanley, *Enumerative Combinatorics* Vol. 1.
For a sequence `e = (e_0, …, e_{t-1})` write `s_j(e) = e_j - j`, and fix `b` nondecreasing with
`s_0(b) = 0` and `s_j(b) < 0` for `j ≥ 1`. A sequence with positive entries, padded with initial
zeros to have the same multiset of shifts as `b` (padded too), has at most as many entries as `b`;
and exactly one nondecreasing `e` of the length of `b` with the multiset of shifts of `b` has its
positive entries strictly increasing.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### Shift lists

`shiftList` and `unshiftList` are those of
`EnumerativeCombinatorics.InclusionExclusion.ShiftedSequenceCount`. -/

private lemma ofFn_shift (l : List ℕ) :
    (List.ofFn fun i : Fin l.length => (l.get i : ℤ) - i) = shiftList 0 l := by
  simpa using ofFn_eq_shiftList l 0

/-- The shifts of a concatenation: `shiftList k (l₁ ++ l₂)` is `shiftList k l₁` followed by the
shifts of `l₂` starting from `k + #l₁`. -/
theorem shiftList_append (k : ℤ) (l₁ l₂ : List ℕ) :
    shiftList k (l₁ ++ l₂) = shiftList k l₁ ++ shiftList (k + l₁.length) l₂ := by
  induction l₁ generalizing k with
  | nil => simp [shiftList]
  | cons a l ih =>
    simp only [List.cons_append, shiftList, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    congr 3
    ring

/-- The shifts of `q` zeros starting from `k` are `-k, -(k + 1), …, -(k + q - 1)`. -/
theorem mem_shiftList_replicate {k x : ℤ} {q : ℕ} :
    x ∈ shiftList k (List.replicate q 0) ↔ ∃ j < q, x = -(k + j) := by
  induction q generalizing k with
  | zero => simp [shiftList]
  | succ q ih =>
    simp only [List.replicate_succ, shiftList, Nat.cast_zero, zero_sub, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact ⟨0, by omega, by simp [h]⟩
      · exact ⟨j + 1, by omega, by push_cast; ring⟩
    · rintro ⟨j, hj, rfl⟩
      rcases j with _ | j
      · simp
      · exact Or.inr ⟨j, by omega, by push_cast; ring⟩

/-- The shifts of a list of zeros are pairwise distinct. -/
theorem nodup_shiftList_replicate (k : ℤ) (q : ℕ) :
    (shiftList k (List.replicate q 0)).Nodup := by
  induction q generalizing k with
  | zero => simp [shiftList]
  | succ q ih =>
    simp only [List.replicate_succ, shiftList, Nat.cast_zero, zero_sub, List.nodup_cons]
    refine ⟨fun h => ?_, ih _⟩
    obtain ⟨j, -, hj⟩ := mem_shiftList_replicate.1 h
    omega

/-- Entries of `shiftList k d` for `d` strictly increasing with entries `≥ c` are `≥ c - k`. -/
private lemma le_of_mem_shiftList {d : List ℕ} (hd : d.Pairwise (· < ·)) {c : ℕ}
    (hc : ∀ x ∈ d, c ≤ x) (k : ℤ) : ∀ y ∈ shiftList k d, (c : ℤ) - k ≤ y := by
  induction d generalizing c k with
  | nil => simp [shiftList]
  | cons a d ih =>
    rw [List.pairwise_cons] at hd
    intro y hy
    simp only [shiftList, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have := hc a (by simp)
      omega
    · have := ih hd.2 (c := c + 1) (fun x hx => (hc a (by simp)).trans_lt (hd.1 x hx)) (k + 1) y hy
      push_cast at this
      omega

private lemma pairwise_shiftList {d : List ℕ} (hd : d.Pairwise (· < ·)) (k : ℤ) :
    (shiftList k d).Pairwise (· ≤ ·) := by
  induction d generalizing k with
  | nil => simp [shiftList]
  | cons a d ih =>
    rw [List.pairwise_cons] at hd
    simp only [shiftList, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih hd.2 _⟩
    have := le_of_mem_shiftList hd.2 (c := a + 1) (fun x hx => hd.1 x hx) (k + 1) y hy
    push_cast at this
    omega

private lemma shiftList_unshiftList_of_nonneg {k : ℤ} {u : List ℤ} (hu : ∀ x ∈ u, 0 ≤ x + k) :
    shiftList k (unshiftList k u) = u := by
  induction u generalizing k with
  | nil => simp [unshiftList, shiftList]
  | cons x u ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hu
    simp only [unshiftList, shiftList]
    rw [ih (fun y hy => by have := hu.2 y hy; omega)]
    congr 1
    omega

private lemma exists_of_mem_unshiftList {k : ℤ} {u : List ℤ} {z : ℕ} (hz : z ∈ unshiftList k u) :
    ∃ x ∈ u, ∃ i : ℕ, z = (x + k + i).toNat := by
  induction u generalizing k with
  | nil => simp [unshiftList] at hz
  | cons x u ih =>
    simp only [unshiftList, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨x, by simp, 0, by simp⟩
    · obtain ⟨y, hy, i, rfl⟩ := ih hz
      exact ⟨y, by simp [hy], i + 1, by push_cast; ring_nf⟩

private lemma pairwise_unshiftList {k : ℤ} {u : List ℤ} (hu : u.Pairwise (· ≤ ·))
    (hu1 : ∀ x ∈ u, 1 ≤ x + k) : (unshiftList k u).Pairwise (· < ·) := by
  induction u generalizing k with
  | nil => simp [unshiftList]
  | cons x u ih =>
    rw [List.pairwise_cons] at hu
    simp only [List.mem_cons, forall_eq_or_imp] at hu1
    simp only [unshiftList, List.pairwise_cons]
    refine ⟨fun z hz => ?_, ih hu.2 (fun y hy => by have := hu1.2 y hy; omega)⟩
    obtain ⟨y, hy, i, rfl⟩ := exists_of_mem_unshiftList hz
    have := hu.1 y hy
    omega

/-- A discrete intermediate value property: the shifts of a nondecreasing list decrease by at
most one at each step, so every value between their minimum and the first shift occurs. -/
private lemma mem_shiftList_of_le {a : ℕ} {l : List ℕ} (hl : (a :: l).Pairwise (· ≤ ·)) (k v : ℤ)
    (hy : ∃ y ∈ shiftList k (a :: l), y ≤ v) (hv : v ≤ a - k) : v ∈ shiftList k (a :: l) := by
  induction l generalizing a k with
  | nil =>
    obtain ⟨y, hy, hyv⟩ := hy
    simp only [shiftList, List.mem_singleton] at hy ⊢
    omega
  | cons a' l ih =>
    by_cases hva : v = a - k
    · simp [shiftList, hva]
    obtain ⟨y, hy, hyv⟩ := hy
    have hl' := List.pairwise_cons.1 hl
    have haa : a ≤ a' := hl'.1 a' (by simp)
    rw [shiftList, List.mem_cons] at hy ⊢
    right
    rcases hy with rfl | hy
    · omega
    · refine ih hl'.2 (k + 1) ⟨y, hy, hyv⟩ ?_
      omega

/-- The structure of a nondecreasing list whose positive entries are strictly increasing. -/
private lemma exists_eq_replicate_append {e : List ℕ} (he : e.Pairwise (· ≤ ·))
    (hpos : (e.filter (0 < ·)).Pairwise (· < ·)) :
    ∃ p d, e = List.replicate p 0 ++ d ∧ d.Pairwise (· < ·) ∧ ∀ x ∈ d, 0 < x := by
  induction e with
  | nil => exact ⟨0, [], by simp, by simp, by simp⟩
  | cons a e ih =>
    rw [List.pairwise_cons] at he
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg] at hpos
      obtain ⟨p, d, rfl, hd, hd0⟩ := ih he.2 hpos
      exact ⟨p + 1, d, by simp [List.replicate_succ], hd, hd0⟩
    · have hall : ∀ x ∈ a :: e, 0 < x :=
        List.forall_mem_cons.2 ⟨ha, fun x hx => ha.trans_le (he.1 x hx)⟩
      rw [List.filter_eq_self.2 (by simpa using hall)] at hpos
      exact ⟨0, a :: e, by simp, hpos, hall⟩

/-- The shifts of `b` are nonpositive. -/
private lemma shiftList_nonpos {b : List ℕ} (h0 : b.getD 0 0 = 0)
    (hs : ∀ i, 1 ≤ i → i < b.length → b.getD i 0 < i) : ∀ y ∈ shiftList 0 b, y ≤ 0 := by
  intro y hy
  rw [← ofFn_shift, List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  have hi : b.getD i 0 ≤ i := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [h, h0]
    · exact (hs i h i.2).le
  rw [List.getD_eq_getElem _ _ i.2] at hi
  simp only [List.get_eq_getElem, tsub_nonpos]
  exact_mod_cast hi

/-- For `p ≥ 1`, the minimum of the shifts of `0^p d` (with `d` strictly increasing and
positive) is `-(p - 1)`. -/
private lemma min_shiftList_replicate_append {p : ℕ} (hp : 1 ≤ p) {d : List ℕ}
    (hd : d.Pairwise (· < ·)) (hd0 : ∀ x ∈ d, 0 < x) :
    (-((p : ℤ) - 1)) ∈ shiftList 0 (List.replicate p 0 ++ d) ∧
      ∀ y ∈ shiftList 0 (List.replicate p 0 ++ d), -((p : ℤ) - 1) ≤ y := by
  rw [shiftList_append, List.length_replicate]
  refine ⟨List.mem_append_left _ (mem_shiftList_replicate.2 ⟨p - 1, by omega, by
    push_cast [hp]; ring⟩), fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨j, hj, rfl⟩ := mem_shiftList_replicate.1 hy
    omega
  · have := le_of_mem_shiftList hd (c := 1) hd0 _ y hy
    simp only [zero_add, Nat.cast_one] at this
    omega

/-- A sequence `d` of positive integers whose padding to length `T` has the multiset of shifts of
`b` padded to length `T` has at most `b.length` entries. -/
theorem length_le_of_shift_multiset_eq {b d : List ℕ} (h0 : b.getD 0 0 = 0)
    (hs : ∀ i, 1 ≤ i → i < b.length → b.getD i 0 < i) (hd : ∀ x ∈ d, 0 < x) {T : ℕ}
    (hbT : b.length ≤ T) (hdT : d.length ≤ T)
    (h : (List.ofFn fun i : Fin (List.replicate (T - d.length) 0 ++ d).length =>
          ((List.replicate (T - d.length) 0 ++ d).get i : ℤ) - i : Multiset ℤ) =
        (List.ofFn fun i : Fin (List.replicate (T - b.length) 0 ++ b).length =>
          ((List.replicate (T - b.length) 0 ++ b).get i : ℤ) - i : Multiset ℤ)) :
    d.length ≤ b.length := by
  have shiftList_add (k c : ℤ) (l : List ℕ) :
      shiftList (k + c) l = (shiftList k l).map (fun x => x - c) := by
    induction l generalizing k with
    | nil => simp [shiftList]
    | cons a l ih =>
      simp only [shiftList, List.map_cons, List.cons.injEq]
      refine ⟨by ring, ?_⟩
      rw [← ih]
      congr 1
      ring
  by_contra! hlt
  rw [ofFn_shift, ofFn_shift, Multiset.coe_eq_coe] at h
  obtain ⟨x, d', rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < d.length)
  have hx : 0 < x := hd x (by simp)
  set p := T - (x :: d').length with hp
  set q := T - b.length with hq
  have hpq : p < q := by omega
  have hsb : ∀ y ∈ shiftList (q : ℤ) b, y ≤ -(q : ℤ) := by
    intro y hy
    rw [show (q : ℤ) = 0 + q by ring, shiftList_add, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have := shiftList_nonpos h0 hs z hz
    omega
  rw [shiftList_append, shiftList_append, List.length_replicate, List.length_replicate,
    zero_add, zero_add] at h
  set v : ℤ := (x : ℤ) - p with hv
  have hvL : v ∈ shiftList 0 (List.replicate p 0) ++ shiftList (p : ℤ) (x :: d') := by
    simp [shiftList, hv]
  have hvR := h.subset hvL
  have hv0 : v ≤ 0 := by
    rcases List.mem_append.1 hvR with h' | h'
    · obtain ⟨j, -, hj⟩ := mem_shiftList_replicate.1 h'
      omega
    · have := hsb v h'
      omega
  have hvp : v ∈ shiftList 0 (List.replicate p 0) :=
    mem_shiftList_replicate.2 ⟨p - x, by omega, by omega⟩
  have hvq : v ∈ shiftList 0 (List.replicate q 0) :=
    mem_shiftList_replicate.2 ⟨p - x, by omega, by omega⟩
  have hz : List.count v (shiftList (q : ℤ) b) = 0 :=
    List.count_eq_zero_of_not_mem (fun h' => by have := hsb v h'; omega)
  have hc := h.count_eq v
  rw [List.count_append, List.count_append,
    List.count_eq_one_of_mem (nodup_shiftList_replicate 0 q) hvq, hz] at hc
  have h1 : 0 < List.count v (shiftList 0 (List.replicate p 0)) := List.count_pos_iff.2 hvp
  have h2 : 0 < List.count v (shiftList (p : ℤ) (x :: d')) :=
    List.count_pos_iff.2 (by simp [shiftList, hv])
  omega

/-- If the shifts of `0^p d`, with `d` positive and the list nonempty, are a permutation of a list
of nonpositive integers, then `p ≥ 1`. -/
private lemma one_le_of_shiftList_perm {L : List ℤ} (hL : ∀ y ∈ L, y ≤ 0) {p : ℕ} {d : List ℕ}
    (hd0 : ∀ x ∈ d, 0 < x) (hlen : 0 < (List.replicate p 0 ++ d).length)
    (hperm : (shiftList 0 (List.replicate p 0 ++ d)).Perm L) : 1 ≤ p := by
  by_contra hp
  obtain rfl : p = 0 := by omega
  cases d with
  | nil => simp at hlen
  | cons x d' =>
    have := hL _ (hperm.subset (by simp [shiftList] :
      ((x : ℤ) - 0) ∈ shiftList 0 (List.replicate 0 0 ++ x :: d')))
    have := hd0 x (by simp)
    omega

/-- Two nonempty nondecreasing lists with strictly increasing positive entries whose shifts are
permutations of the same list of nonpositive integers are equal. -/
private lemma eq_of_shiftList_perm {L : List ℤ} (hL : ∀ y ∈ L, y ≤ 0) {e₁ e₂ : List ℕ}
    (hl₁ : 0 < e₁.length) (hs₁ : e₁.Pairwise (· ≤ ·)) (hP₁ : (shiftList 0 e₁).Perm L)
    (hf₁ : (e₁.filter (0 < ·)).Pairwise (· < ·))
    (hl₂ : 0 < e₂.length) (hs₂ : e₂.Pairwise (· ≤ ·)) (hP₂ : (shiftList 0 e₂).Perm L)
    (hf₂ : (e₂.filter (0 < ·)).Pairwise (· < ·)) : e₁ = e₂ := by
  obtain ⟨p₁, d₁, rfl, hd₁, hd₁0⟩ := exists_eq_replicate_append hs₁ hf₁
  obtain ⟨p₂, d₂, rfl, hd₂, hd₂0⟩ := exists_eq_replicate_append hs₂ hf₂
  obtain ⟨m₁, l₁⟩ := min_shiftList_replicate_append (one_le_of_shiftList_perm hL hd₁0 hl₁ hP₁)
    hd₁ hd₁0
  obtain ⟨m₂, l₂⟩ := min_shiftList_replicate_append (one_le_of_shiftList_perm hL hd₂0 hl₂ hP₂)
    hd₂ hd₂0
  have e1 := l₂ _ ((hP₁.trans hP₂.symm).subset m₁)
  have e2 := l₁ _ ((hP₂.trans hP₁.symm).subset m₂)
  obtain rfl : p₁ = p₂ := by omega
  have hP := hP₁.trans hP₂.symm
  rw [shiftList_append, shiftList_append, List.perm_append_left_iff] at hP
  rw [shiftList_injective _ (hP.eq_of_pairwise (fun _ _ _ _ h h' => le_antisymm h h')
    (pairwise_shiftList hd₁ _) (pairwise_shiftList hd₂ _))]

/-- For `0 :: b` nondecreasing, some nondecreasing `e` of the same length with strictly increasing
positive entries has shifts a permutation of those of `0 :: b`. -/
private lemma exists_shiftList_perm {b : List ℕ} (hb : (0 :: b).Pairwise (· ≤ ·)) :
    ∃ e : List ℕ, e.length = (0 :: b).length ∧ e.Pairwise (· ≤ ·) ∧
      (shiftList 0 e).Perm (shiftList 0 (0 :: b)) ∧ (e.filter (0 < ·)).Pairwise (· < ·) := by
  have length_unshiftList (k : ℤ) (u : List ℤ) : (unshiftList k u).length = u.length := by
    induction u generalizing k <;> simp [unshiftList, *]
  set L := shiftList 0 (0 :: b) with hL
  have hne : L.toFinset.Nonempty := ⟨0, by simp [hL, shiftList]⟩
  obtain ⟨m, hm, hmin⟩ := L.toFinset.exists_min_image id hne
  simp only [List.mem_toFinset, id] at hm hmin
  have hm0 : m ≤ 0 := hmin 0 (by simp [hL, shiftList])
  set D := (-m).toNat with hD
  have hDm : (D : ℤ) = -m := by omega
  set Z := shiftList 0 (List.replicate (D + 1) 0) with hZ
  have hZsub : (Z : Multiset ℤ) ≤ (L : Multiset ℤ) := by
    rw [Multiset.le_iff_subset (by simpa using nodup_shiftList_replicate 0 (D + 1))]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_shiftList_replicate.1 (by simpa using hx)
    simpa using mem_shiftList_of_le hb 0 _ ⟨m, hm, by omega⟩ (by simp)
  set u := ((L : Multiset ℤ) - Z).sort (· ≤ ·) with hu
  have huL : ∀ x ∈ u, x ∈ L := fun x hx =>
    Multiset.mem_coe.1 (Multiset.subset_of_le tsub_le_self ((Multiset.mem_sort _).1 hx))
  have hu1 : ∀ x ∈ u, 1 ≤ x + ((D + 1 : ℕ) : ℤ) := fun x hx => by
    have := hmin x (huL x hx)
    push_cast
    omega
  set e := List.replicate (D + 1) 0 ++ unshiftList ((D + 1 : ℕ) : ℤ) u with he
  have hdpos : ∀ z ∈ unshiftList ((D + 1 : ℕ) : ℤ) u, 0 < z := fun z hz => by
    obtain ⟨x, hx, i, rfl⟩ := exists_of_mem_unshiftList hz
    have := hu1 x hx
    omega
  have hdinc := pairwise_unshiftList (Multiset.pairwise_sort _ _) hu1
  have hcard := Multiset.card_le_card hZsub
  simp only [Multiset.coe_card, hZ, hL, length_shiftList, List.length_replicate,
    List.length_cons] at hcard
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [he, List.length_append, List.length_replicate, length_unshiftList, hu,
      Multiset.length_sort, Multiset.card_sub hZsub]
    simp only [Multiset.coe_card, hZ, hL, length_shiftList, List.length_replicate,
      List.length_cons]
    omega
  · rw [he, List.pairwise_append]
    exact ⟨List.pairwise_replicate.2 (Or.inr le_rfl), hdinc.imp le_of_lt,
      fun x hx _ _ => by simp [List.eq_of_mem_replicate hx]⟩
  · rw [he, shiftList_append, List.length_replicate, zero_add,
      shiftList_unshiftList_of_nonneg (fun x hx => by have := hu1 x hx; omega),
      ← Multiset.coe_eq_coe, ← Multiset.coe_add, ← hZ, hu, Multiset.sort_eq,
      add_tsub_cancel_of_le hZsub]
  · rw [he, List.filter_append, List.filter_eq_nil_iff.2 (fun x hx => by
      simp [List.eq_of_mem_replicate hx]), List.nil_append,
      List.filter_eq_self.2 (fun x hx => by simpa using hdpos x hx)]
    exact hdinc

/-- Exactly one nondecreasing `e` of the length of `b`, with the multiset of shifts of `b`, has its
positive entries strictly increasing. -/
theorem existsUnique_shift_multiset_eq {b : List ℕ} (hb : b.Pairwise (· ≤ ·))
    (h0 : b.getD 0 0 = 0) (hs : ∀ i, 1 ≤ i → i < b.length → b.getD i 0 < i) :
    ∃! e : List ℕ, e.length = b.length ∧ e.Pairwise (· ≤ ·) ∧
      (List.ofFn fun i : Fin e.length => (e.get i : ℤ) - i : Multiset ℤ) =
        (List.ofFn fun i : Fin b.length => (b.get i : ℤ) - i : Multiset ℤ) ∧
      (e.filter (0 < ·)).Pairwise (· < ·) := by
  have key : ∀ e : List ℕ,
      ((List.ofFn fun i : Fin e.length => (e.get i : ℤ) - i : Multiset ℤ) =
        (List.ofFn fun i : Fin b.length => (b.get i : ℤ) - i : Multiset ℤ)) ↔
        (shiftList 0 e).Perm (shiftList 0 b) := fun e => by
    rw [ofFn_shift, ofFn_shift, Multiset.coe_eq_coe]
  simp only [key]
  have hnp := shiftList_nonpos h0 hs
  rcases b with _ | ⟨a, b'⟩
  · refine ⟨[], by simp [shiftList], ?_⟩
    rintro e ⟨he, -⟩
    simpa using he
  obtain rfl : a = 0 := by simpa using h0
  obtain ⟨e, he⟩ := exists_shiftList_perm hb
  exact ⟨e, he, fun y ⟨hl, hy, hP, hf⟩ => eq_of_shiftList_perm hnp (by simp [hl]) hy hP hf
    (by simp [he.1]) he.2.1 he.2.2.1 he.2.2.2⟩

end EnumerativeCombinatorics
