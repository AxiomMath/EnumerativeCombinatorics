/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Compatible functions

The `w`-compatible functions `f : [n] → ℕ` of Section 1.4 of Stanley, *Enumerative
Combinatorics* Vol. 1 (Definition 1.4.10): every function is compatible with exactly one
permutation (Lemma 1.4.11), the sets `A(w)` and `A_m(w)` and their enumeration by `des` and `maj`
(Lemma 1.4.12), and the disjoint unions (1.50) and (1.51).

A function `[n] → ℕ` is `f : Fin n → ℕ`, and the book's `[m] = {1, …, m}` is `Finset.Icc 1 m`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

/-- An ordered partition (set composition) of a finite set `S`: a sequence `(B_1, …, B_k)` of
nonempty, pairwise disjoint subsets of `S` whose union is `S`. -/
@[enumerative_combinatorics "def_1_4_p45_ordered_partition"]
def IsOrderedPartition {γ : Type*} [DecidableEq γ] (S : Finset γ) {k : ℕ}
    (B : Fin k → Finset γ) : Prop :=
  (∀ i, (B i).Nonempty) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧ univ.biUnion B = S

/-- The sort key of Lemma 1.4.11: `x ↦ (f x, x)` ordered lexicographically, the first coordinate
decreasingly and the second increasingly. -/
def compatKey {β : Type*} [LinearOrder β] (f : Fin n → β) (x : Fin n) : βᵒᵈ ×ₗ Fin n :=
  toLex (OrderDual.toDual (f x), x)

/-- The sort key `compatKey f` is injective. -/
theorem compatKey_injective {β : Type*} [LinearOrder β] (f : Fin n → β) :
    Function.Injective (compatKey f) := fun x y h => by
  simpa [compatKey] using congrArg (fun p => (ofLex p).2) h

/-- The key of `x` is less than the key of `y` if and only if `f y < f x`, or `f x = f y` and
`x < y`. -/
theorem compatKey_lt_compatKey {β : Type*} [LinearOrder β] (f : Fin n → β) {x y : Fin n} :
    compatKey f x < compatKey f y ↔ f y < f x ∨ f x = f y ∧ x < y := by
  simp [compatKey, Prod.Lex.lt_iff]

/-- A property of all adjacent pairs `(i, i + 1)` of positions of `Fin (n + 1)`. -/
theorem forall_adjacent_iff {P : Fin (n + 1) → Fin (n + 1) → Prop} :
    (∀ i j : Fin (n + 1), j.val = i.val + 1 → P i j) ↔ ∀ i : Fin n, P i.castSucc i.succ := by
  refine ⟨fun h i => h _ _ (by simp), fun h i j hij => ?_⟩
  have hi : i.val < n := by omega
  have h₁ : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
  have h₂ : j = (⟨i.val, hi⟩ : Fin n).succ := Fin.ext (by simp [hij])
  rw [h₁, h₂]
  exact h _

/-- `f` is `w`-compatible if and only if `w` lists `[n]` in increasing order of the sort key. -/
theorem isCompatible_iff_strictMono {β : Type*} [LinearOrder β] (w : Equiv.Perm (Fin n))
    (f : Fin n → β) : IsCompatible w f ↔ StrictMono (compatKey f ∘ w) := by
  cases n with
  | zero => exact iff_of_true ⟨fun i => i.elim0, fun i => i.elim0⟩ fun i => i.elim0
  | succ n =>
    rw [Fin.strictMono_iff_lt_succ, IsCompatible, forall_adjacent_iff, forall_adjacent_iff,
      ← forall_and]
    refine forall_congr' fun i => ?_
    simp only [Function.comp_apply, compatKey_lt_compatKey]
    constructor
    · rintro ⟨hle, hlt⟩
      rcases hle.lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h.symm, ?_⟩
        rcases lt_or_gt_of_ne (w.injective.ne (Fin.castSucc_lt_succ (i := i)).ne) with h' | h'
        · exact h'
        · exact absurd (hlt h') h.not_lt
    · rintro (h | ⟨h, h'⟩)
      · exact ⟨h.le, fun _ => h⟩
      · exact ⟨h.ge, fun h'' => (lt_asymm h' h'').elim⟩

/-- Lemma 1.4.11: every `f : [n] → β`, into a linear order, is `w`-compatible for exactly one
permutation `w`. -/
@[enumerative_combinatorics "lem_1_4_11"]
theorem existsUnique_isCompatible {β : Type*} [LinearOrder β] (f : Fin n → β) :
    ∃! w : Equiv.Perm (Fin n), IsCompatible w f := by
  simp only [isCompatible_iff_strictMono]
  refine ⟨Tuple.sort (compatKey f), (Tuple.monotone_sort _).strictMono_of_injective
    ((compatKey_injective f).comp (Equiv.injective _)), fun w hw => ?_⟩
  exact Tuple.eq_sort_iff.2 ⟨hw.monotone, fun i j hij h => absurd h (hw hij).ne⟩

/-! ### The descent shift of Lemma 1.4.12 -/

/-- `h_i`: the number of descents of `w` at the 1-based positions `p ≥ i + 1`, i.e. to the right
of the (0-based) position `i`. -/
def descentsFrom (w : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  #((descentSet ⇑w).filter (i.val + 1 ≤ ·))

/-- `p` is a descent of `w` if and only if `p = i + 1` for adjacent positions `i`, `j = i + 1`
with `w j < w i`. -/
theorem mem_descentSet_iff {β : Type*} [LinearOrder β] (w : Fin n → β) {p : ℕ} :
    p ∈ descentSet w ↔ ∃ i j : Fin n, j.val = i.val + 1 ∧ w j < w i ∧ p = i.val + 1 := by
  simp only [descentSet, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, ⟨j, hj, hlt⟩, rfl⟩
    exact ⟨i, j, hj, hlt, rfl⟩
  · rintro ⟨i, j, hj, hlt, rfl⟩
    exact ⟨i, ⟨j, hj, hlt⟩, rfl⟩

/-- Every descent position `p` of a word of length `n` satisfies `1 ≤ p < n`. -/
theorem bounds_of_mem_descentSet {β : Type*} [LinearOrder β] {w : Fin n → β} {p : ℕ}
    (hp : p ∈ descentSet w) : 1 ≤ p ∧ p < n := by
  obtain ⟨i, j, hj, -, rfl⟩ := (mem_descentSet_iff w).1 hp
  omega

/-- The descent set of a word of length `n` lies in `[n - 1]`. -/
theorem descentSet_subset_Icc {β : Type*} [LinearOrder β] (w : Fin n → β) :
    descentSet w ⊆ Icc 1 (n - 1) := fun _ hp =>
  mem_Icc.2 ⟨(bounds_of_mem_descentSet hp).1, by have := (bounds_of_mem_descentSet hp).2; omega⟩

/-- For adjacent positions `i` and `j = i + 1`, the position `i + 1` is a descent of `w` if and
only if `w j < w i`. -/
theorem succ_mem_descentSet_iff {β : Type*} [LinearOrder β] (w : Fin n → β) {i j : Fin n}
    (hij : j.val = i.val + 1) : i.val + 1 ∈ descentSet w ↔ w j < w i := by
  rw [mem_descentSet_iff]
  constructor
  · rintro ⟨i', j', hj', hlt, h⟩
    obtain rfl : i' = i := Fin.ext (by omega)
    obtain rfl : j' = j := Fin.ext (by omega)
    exact hlt
  · exact fun h => ⟨i, j, hij, h, rfl⟩

/-- A word of length `n` has at most `n` descents. -/
theorem des_le {β : Type*} [LinearOrder β] (w : Fin n → β) : des w ≤ n :=
  card_image_le.trans ((card_filter_le _ _).trans (by simp))

/-- `#{p ∈ S | k ≤ p} = #{p ∈ S | k + 1 ≤ p} + [k ∈ S]`. -/
theorem card_filter_le_eq_add (S : Finset ℕ) (k : ℕ) :
    #(S.filter (k ≤ ·)) = #(S.filter (k + 1 ≤ ·)) + if k ∈ S then 1 else 0 := by
  simp only [card_filter]
  rw [← sum_ite_eq' S k (fun _ => 1), ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> omega

/-- `h_i ≤ des(w)`. -/
theorem descentsFrom_le_des (w : Equiv.Perm (Fin n)) (i : Fin n) : descentsFrom w i ≤ des ⇑w :=
  card_filter_le _ _

/-- At the first position, `h_i = des(w)`. -/
theorem descentsFrom_of_val_eq_zero (w : Equiv.Perm (Fin n)) {i : Fin n} (hi : i.val = 0) :
    descentsFrom w i = des ⇑w := by
  rw [descentsFrom, filter_true_of_mem fun p hp => by
    have := bounds_of_mem_descentSet hp; omega]
  rfl

/-- At the last position, `h_i = 0`. -/
theorem descentsFrom_of_succ_val_eq (w : Equiv.Perm (Fin n)) {i : Fin n} (hi : i.val + 1 = n) :
    descentsFrom w i = 0 := by
  rw [descentsFrom, filter_false_of_mem fun p hp => by
    have := bounds_of_mem_descentSet hp; omega]
  rfl

/-- `h_i = h_{i+1} + [i ∈ D(w)]`. -/
theorem descentsFrom_of_adjacent (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : j.val = i.val + 1) :
    descentsFrom w i = descentsFrom w j + if w j < w i then 1 else 0 := by
  rw [descentsFrom, descentsFrom, card_filter_le_eq_add, hij]
  simp only [succ_mem_descentSet_iff (⇑w) hij]

/-- `∑_i h_i = maj(w)`. -/
theorem sum_descentsFrom (w : Equiv.Perm (Fin n)) : ∑ i, descentsFrom w i = maj ⇑w := by
  simp only [descentsFrom, card_filter]
  rw [sum_comm, maj]
  refine sum_congr rfl fun p hp => ?_
  have hpn := (bounds_of_mem_descentSet hp).2
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 ≤ p then 1 else 0) n, ← card_filter]
  have : (range n).filter (· + 1 ≤ p) = range p := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

/-- `w (w⁻¹ x) = x` for a permutation `w`. -/
theorem perm_apply_inv_apply (w : Equiv.Perm (Fin n)) (x : Fin n) : w (w⁻¹ x) = x :=
  w.apply_symm_apply x

/-- The map `y ↦ f` with `f(w_i) = y_i + h_i`, inverse to `f ↦ (f(w_i) - h_i)_i`. -/
def ofShifted (w : Equiv.Perm (Fin n)) (y : Fin n → ℕ) : Fin n → ℕ :=
  fun x => y (w⁻¹ x) + descentsFrom w (w⁻¹ x)

/-- `ofShifted w y (w i) = y i + h_i`. -/
@[simp]
theorem ofShifted_apply_perm (w : Equiv.Perm (Fin n)) (y : Fin n → ℕ) (i : Fin n) :
    ofShifted w y (w i) = y i + descentsFrom w i := by
  simp [ofShifted]

/-- The map `ofShifted w` is injective. -/
theorem ofShifted_injective (w : Equiv.Perm (Fin n)) : Function.Injective (ofShifted w) :=
  fun y y' h => funext fun i => by simpa using congrFun h (w i)

/-- `|ofShifted w y| = |y| + maj(w)`. -/
theorem sum_ofShifted (w : Equiv.Perm (Fin n)) (y : Fin n → ℕ) :
    ∑ x, ofShifted w y x = ∑ i, y i + maj ⇑w := by
  rw [← Equiv.sum_comp w]
  simp [sum_add_distrib, sum_descentsFrom]

/-- `ofShifted w y` is `w`-compatible if and only if `y` is weakly decreasing. -/
theorem isCompatible_ofShifted_iff (w : Equiv.Perm (Fin n)) (y : Fin n → ℕ) :
    IsCompatible w (ofShifted w y) ↔ Antitone y := by
  cases n with
  | zero => exact iff_of_true ⟨fun i => i.elim0, fun i => i.elim0⟩ fun i => i.elim0
  | succ n =>
    rw [IsCompatible, forall_adjacent_iff, forall_adjacent_iff, ← forall_and,
      Fin.antitone_iff_succ_le]
    refine forall_congr' fun i => ?_
    simp only [ofShifted_apply_perm, descentsFrom_of_adjacent w (i := i.castSucc) (j := i.succ)
      (by simp)]
    split_ifs with h
    · exact ⟨fun h' => by have := h'.2 h; omega, fun h' => ⟨by omega, fun _ => by omega⟩⟩
    · exact ⟨fun h' => by have := h'.1; omega, fun h' => ⟨by omega, fun h'' => absurd h'' h⟩⟩

/-- If `f` is `w`-compatible, then `h_i ≤ f(w_i)`. -/
theorem descentsFrom_le_of_isCompatible {w : Equiv.Perm (Fin n)} {f : Fin n → ℕ}
    (hf : IsCompatible w f) (i : Fin n) : descentsFrom w i ≤ f (w i) := by
  obtain ⟨k, hk⟩ : ∃ k, i.val + k + 1 = n := ⟨n - 1 - i.val, by omega⟩
  induction k generalizing i with
  | zero => exact (descentsFrom_of_succ_val_eq w (i := i) (by omega)).trans_le (Nat.zero_le _)
  | succ k ih =>
    let j : Fin n := ⟨i.val + 1, by omega⟩
    have hij : j.val = i.val + 1 := rfl
    have h₁ := ih j (by omega)
    have h₂ := hf.1 i j hij
    rw [descentsFrom_of_adjacent w hij]
    split_ifs with h
    · have := hf.2 i j hij h; omega
    · omega

/-- `f ∈ A(w)` if and only if `f(w_i) = y_i + h_i` for a weakly decreasing `y`. -/
theorem isCompatible_iff_exists_antitone (w : Equiv.Perm (Fin n)) (f : Fin n → ℕ) :
    IsCompatible w f ↔ ∃ y, Antitone y ∧ ofShifted w y = f := by
  constructor
  · intro hf
    have heq : ofShifted w (fun i => f (w i) - descentsFrom w i) = f := funext fun x => by
      have := descentsFrom_le_of_isCompatible hf (w⁻¹ x)
      simp only [ofShifted, perm_apply_inv_apply] at this ⊢
      omega
    exact ⟨_, (isCompatible_ofShifted_iff w _).1 (by rwa [heq]), heq⟩
  · rintro ⟨y, hy, rfl⟩
    exact (isCompatible_ofShifted_iff w y).2 hy

/-- For weakly decreasing `y`, the function `ofShifted w y` takes values in `[m]` if and only if
`y` takes values in `[m - des(w)]`. -/
theorem ofShifted_mem_piFinset_iff {d : ℕ} (w : Equiv.Perm (Fin d)) {y : Fin d → ℕ}
    (hy : Antitone y) (m : ℕ) :
    ofShifted w y ∈ Fintype.piFinset (fun _ => Icc 1 m) ↔
      y ∈ Fintype.piFinset (fun _ => Icc 1 (m - des ⇑w)) := by
  simp only [Fintype.mem_piFinset, mem_Icc]
  constructor
  · intro h i
    have hi := i.isLt
    let z : Fin d := ⟨0, by omega⟩
    let l : Fin d := ⟨d - 1, by omega⟩
    have hz := h (w z)
    have hl := h (w l)
    rw [ofShifted_apply_perm, descentsFrom_of_val_eq_zero w rfl] at hz
    rw [ofShifted_apply_perm, descentsFrom_of_succ_val_eq w (by simp [l]; omega)] at hl
    have h₁ : y l ≤ y i := hy (Fin.le_def.2 (by simp [l]; omega))
    have h₂ : y i ≤ y z := hy (Fin.le_def.2 (by simp [z]))
    omega
  · intro h x
    rw [← perm_apply_inv_apply w x, ofShifted_apply_perm]
    have := h (w⁻¹ x)
    have := descentsFrom_le_des w (w⁻¹ x)
    omega

/-! ### Counting weakly decreasing sequences -/

/-- Appending `c` to `z` gives a weakly decreasing sequence if and only if `z` is weakly
decreasing and `c` is at most every entry of `z`. -/
theorem antitone_snoc_iff {z : Fin n → ℕ} {c : ℕ} :
    Antitone (Fin.snoc (α := fun _ => ℕ) z c) ↔ Antitone z ∧ ∀ i, c ≤ z i := by
  refine ⟨fun h => ⟨fun i j hij => by simpa using h (Fin.castSucc_le_castSucc_iff.2 hij),
    fun i => by simpa using h (Fin.le_last i.castSucc)⟩, ?_⟩
  rintro ⟨hz, hc⟩ i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hc i
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
    | cast i => simpa using hz (Fin.castSucc_le_castSucc_iff.1 hij)

/-- Subtracting `1` from every entry of a weakly decreasing sequence in `ℕ` keeps it weakly
decreasing. -/
theorem antitone_sub_one {y : Fin n → ℕ} (hy : Antitone y) : Antitone fun i => y i - 1 :=
  fun _ _ hij => Nat.sub_le_sub_right (hy hij) 1

/-- The weakly decreasing sequences of length `d` with entries in `[K]`. -/
def antitoneTuples (K d : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ => Icc 1 K).filter Antitone

/-- The weakly decreasing sequences of length `d + 1` with entries in `[K + 1]` ending in `1`
correspond to the weakly decreasing sequences of length `d` with entries in `[K + 1]`. -/
theorem card_filter_last_eq_one_antitoneTuples (K d : ℕ) :
    #((antitoneTuples (K + 1) (d + 1)).filter fun y => y (Fin.last d) = 1) =
      #(antitoneTuples (K + 1) d) := by
  refine card_nbij' Fin.init (fun z => Fin.snoc z 1) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, antitoneTuples, mem_filter, Fintype.mem_piFinset,
      Set.mem_ofPred_eq] at hy
    obtain ⟨⟨hy₁, hy₂⟩, hy₃⟩ := hy
    rw [← Fin.snoc_init_self y, hy₃, antitone_snoc_iff] at hy₂
    simp only [antitoneTuples, coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq]
    exact ⟨fun i => hy₁ _, hy₂.1⟩
  · intro z hz
    simp only [coe_filter, antitoneTuples, mem_filter, Fintype.mem_piFinset,
      Set.mem_ofPred_eq, mem_Icc] at hz ⊢
    refine ⟨⟨fun i => ?_, antitone_snoc_iff.2 ⟨hz.2, fun i => (hz.1 i).1⟩⟩, by simp⟩
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hz.1 i
  · intro y hy
    simp only [coe_filter, Set.mem_ofPred_eq] at hy
    simp [← hy.2]
  · intro z _
    simp

/-- The weakly decreasing sequences of length `d + 1` with entries in `[K + 1]` not ending in `1`
correspond, by subtracting `1`, to the weakly decreasing sequences with entries in `[K]`. -/
theorem card_filter_last_ne_one_antitoneTuples (K d : ℕ) :
    #((antitoneTuples (K + 1) (d + 1)).filter fun y => ¬y (Fin.last d) = 1) =
      #(antitoneTuples K (d + 1)) := by
  refine card_nbij' (fun y i => y i - 1) (fun z i => z i + 1) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, antitoneTuples, mem_filter, Fintype.mem_piFinset,
      Set.mem_ofPred_eq, mem_Icc] at hy ⊢
    obtain ⟨⟨hy₁, hy₂⟩, hy₃⟩ := hy
    refine ⟨fun i => ?_, antitone_sub_one hy₂⟩
    have := hy₂ (Fin.le_last i)
    have := hy₁ (Fin.last d)
    have := hy₁ i
    omega
  · intro z hz
    simp only [coe_filter, antitoneTuples, mem_filter, Fintype.mem_piFinset,
      Set.mem_ofPred_eq, mem_Icc] at hz ⊢
    refine ⟨⟨fun i => ?_, hz.2.add_const 1⟩, ?_⟩
    · have := hz.1 i; omega
    · have := hz.1 (Fin.last d); omega
  · intro y hy
    simp only [coe_filter, antitoneTuples, mem_filter, Fintype.mem_piFinset,
      Set.mem_ofPred_eq, mem_Icc] at hy
    funext i
    have := hy.1.2 (Fin.le_last i)
    have := (hy.1.1 (Fin.last d)).1
    have := hy.2
    simp only
    omega
  · intro z _
    simp

/-- The weakly decreasing sequences of length `d` with entries in `[K]` are counted by
`((K, d))`. -/
theorem card_antitoneTuples (K d : ℕ) : #(antitoneTuples K d) = Nat.multichoose K d := by
  induction d generalizing K with
  | zero =>
    rw [Nat.multichoose_zero_right, card_eq_one]
    exact ⟨fun i => i.elim0, eq_singleton_iff_unique_mem.2
      ⟨by simpa [antitoneTuples] using ⟨Subsingleton.elim _ _, fun i => i.elim0⟩,
        fun y _ => funext fun i => i.elim0⟩⟩
  | succ d ihd =>
    induction K with
    | zero =>
      rw [Nat.multichoose_zero_succ, card_eq_zero, eq_empty_iff_forall_notMem]
      intro y hy
      have := Fintype.mem_piFinset.1 (mem_filter.1 hy).1 0
      simp at this
    | succ K ihK =>
      rw [Nat.multichoose_succ_succ, ← ihd, ← ihK, add_comm (#(antitoneTuples K (d + 1))),
        ← card_filter_add_card_filter_not (s := antitoneTuples (K + 1) (d + 1))
          (fun y => y (Fin.last d) = 1)]
      congr 1
      · exact card_filter_last_eq_one_antitoneTuples K d
      · exact card_filter_last_ne_one_antitoneTuples K d

/-- If every entry of `y` is at least `1`, then `∑_i (y_i - 1) + n = ∑_i y_i`. -/
theorem sum_sub_one_add_card {y : Fin n → ℕ} (hy : ∀ i, 1 ≤ y i) :
    ∑ i, (y i - 1) + n = ∑ i, y i :=
  calc ∑ i, (y i - 1) + n = ∑ i, (y i - 1) + ∑ _i : Fin n, 1 := by simp
    _ = ∑ i, (y i - 1 + 1) := sum_add_distrib.symm
    _ = ∑ i, y i := sum_congr rfl fun i _ => Nat.sub_add_cancel (hy i)

/-- The weakly decreasing sequences of length `n` in `ℕ` with sum `t`. -/
def antitoneTuplesSum (n t : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => range (t + 1)).filter fun y => Antitone y ∧ ∑ i, y i = t

/-- `y ∈ antitoneTuplesSum n t` if and only if `y` is weakly decreasing with sum `t`. -/
theorem mem_antitoneTuplesSum {t : ℕ} {y : Fin n → ℕ} :
    y ∈ antitoneTuplesSum n t ↔ Antitone y ∧ ∑ i, y i = t := by
  simp only [antitoneTuplesSum, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨And.right, fun h => ⟨fun i => ?_, h⟩⟩
  have := single_le_sum (fun j _ => Nat.zero_le (y j)) (mem_univ i)
  omega

/-- As a set, `antitoneTuplesSum n t` is the set of weakly decreasing `y` with sum `t`. -/
theorem coe_antitoneTuplesSum (n t : ℕ) :
    (antitoneTuplesSum n t : Set (Fin n → ℕ)) = {y | Antitone y ∧ ∑ i, y i = t} :=
  Set.ext fun _ => mem_antitoneTuplesSum

/-- There is one sequence of length `0` with sum `t` if `t = 0`, and none otherwise. -/
theorem card_antitoneTuplesSum_zero (t : ℕ) :
    #(antitoneTuplesSum 0 t) = if t = 0 then 1 else 0 := by
  split_ifs with ht
  · subst ht
    rw [card_eq_one]
    exact ⟨fun i => i.elim0, eq_singleton_iff_unique_mem.2
      ⟨mem_antitoneTuplesSum.2 ⟨fun i => i.elim0, by simp⟩, fun y _ => funext fun i => i.elim0⟩⟩
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy
    have := (mem_antitoneTuplesSum.1 hy).2
    simp only [univ_eq_empty, sum_empty] at this
    exact ht this.symm

/-- The weakly decreasing sequences of length `n + 1` with sum `t` ending in `0` correspond to
the weakly decreasing sequences of length `n` with sum `t`. -/
theorem card_filter_last_eq_zero_antitoneTuplesSum (n t : ℕ) :
    #((antitoneTuplesSum (n + 1) t).filter fun y => y (Fin.last n) = 0) =
      #(antitoneTuplesSum n t) := by
  refine card_nbij' Fin.init (fun z => Fin.snoc z 0) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_antitoneTuplesSum, Set.mem_ofPred_eq, mem_coe] at hy ⊢
    obtain ⟨⟨hy₁, hy₂⟩, hy₃⟩ := hy
    refine ⟨((antitone_snoc_iff (c := 0)).1 ?_).1, ?_⟩
    · rwa [← hy₃, Fin.snoc_init_self]
    · rwa [Fin.sum_univ_castSucc, hy₃, add_zero] at hy₂
  · intro z hz
    simp only [coe_filter, mem_antitoneTuplesSum, Set.mem_ofPred_eq, mem_coe] at hz ⊢
    refine ⟨⟨antitone_snoc_iff.2 ⟨hz.1, fun _ => Nat.zero_le _⟩, ?_⟩, by simp⟩
    simpa [Fin.sum_univ_castSucc] using hz.2
  · intro y hy
    simp only [coe_filter, Set.mem_ofPred_eq] at hy
    simp [← hy.2]
  · intro z _
    simp

/-- The weakly decreasing sequences of length `n + 1` with sum `t` not ending in `0` correspond,
by subtracting `1`, to those with sum `t - (n + 1)`, and there are none if `t < n + 1`. -/
theorem card_filter_last_ne_zero_antitoneTuplesSum (n t : ℕ) :
    #((antitoneTuplesSum (n + 1) t).filter fun y => ¬y (Fin.last n) = 0) =
      if n + 1 ≤ t then #(antitoneTuplesSum (n + 1) (t - (n + 1))) else 0 := by
  split_ifs with ht
  · refine card_nbij' (fun y i => y i - 1) (fun z i => z i + 1) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [coe_filter, mem_antitoneTuplesSum, Set.mem_ofPred_eq, mem_coe] at hy ⊢
      obtain ⟨⟨hy₁, hy₂⟩, hy₃⟩ := hy
      have h₁ : ∀ i, 1 ≤ y i := fun i =>
        (Nat.one_le_iff_ne_zero.2 hy₃).trans (hy₁ (Fin.le_last i))
      refine ⟨antitone_sub_one hy₁, ?_⟩
      have := sum_sub_one_add_card h₁
      omega
    · intro z hz
      simp only [coe_filter, mem_antitoneTuplesSum, Set.mem_ofPred_eq, mem_coe] at hz ⊢
      refine ⟨⟨hz.1.add_const 1, ?_⟩, by simp⟩
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    · intro y hy
      simp only [coe_filter, mem_antitoneTuplesSum, Set.mem_ofPred_eq] at hy
      funext i
      have := hy.1.1 (Fin.le_last i)
      have := hy.2
      simp only
      omega
    · intro z _
      simp
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy
    simp only [mem_filter, mem_antitoneTuplesSum] at hy
    obtain ⟨⟨hy₁, hy₂⟩, hy₃⟩ := hy
    have h₁ : ∀ i, 1 ≤ y i := fun i => (Nat.one_le_iff_ne_zero.2 hy₃).trans (hy₁ (Fin.le_last i))
    have := sum_sub_one_add_card h₁
    omega

/-- Splitting by the last entry: it is `0`, or every entry is at least `1`. -/
theorem card_antitoneTuplesSum_succ (n t : ℕ) :
    #(antitoneTuplesSum (n + 1) t) = #(antitoneTuplesSum n t) +
      if n + 1 ≤ t then #(antitoneTuplesSum (n + 1) (t - (n + 1))) else 0 := by
  rw [← card_filter_add_card_filter_not (s := antitoneTuplesSum (n + 1) t)
    (fun y => y (Fin.last n) = 0)]
  congr 1
  · exact card_filter_last_eq_zero_antitoneTuplesSum n t
  · exact card_filter_last_ne_zero_antitoneTuplesSum n t

/-- `∑_t #{y weakly decreasing of length n with sum t} q ^ t = 1 / ((1 - q) ⋯ (1 - qⁿ))`. -/
theorem powerSeries_antitoneTuplesSum_mul_prod (n : ℕ) :
    PowerSeries.mk (fun t => (#(antitoneTuplesSum n t) : ℤ)) *
      ∏ i ∈ range n, (1 - PowerSeries.X ^ (i + 1)) = 1 := by
  induction n with
  | zero =>
    rw [prod_range_zero, mul_one]
    ext t
    simp [card_antitoneTuplesSum_zero, PowerSeries.coeff_one]
  | succ n ih =>
    have key : PowerSeries.mk (fun t => (#(antitoneTuplesSum (n + 1) t) : ℤ)) *
        (1 - PowerSeries.X ^ (n + 1)) = PowerSeries.mk fun t => (#(antitoneTuplesSum n t) : ℤ) := by
      ext t
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
      simp only [PowerSeries.coeff_mk]
      rw [card_antitoneTuplesSum_succ]
      split_ifs <;> push_cast <;> ring
    rw [prod_range_succ, mul_comm (∏ i ∈ range n, _), ← mul_assoc, key, ih]

/-- Equation (1.45): `#A_m(w) = ((m - des(w), d))`, which is `0` when `m < des(w)` and `d ≥ 1`
(truncated subtraction gives `((0, d)) = 0`). -/
@[enumerative_combinatorics "lem_1_4_12a_card"]
theorem card_compatibleSetBounded {d : ℕ} (m : ℕ) (w : Equiv.Perm (Fin d)) :
    #(compatibleSetBounded m w) = Nat.multichoose (m - des ⇑w) d := by
  have : compatibleSetBounded m w = (antitoneTuples (m - des ⇑w) d).image (ofShifted w) := by
    ext f
    simp only [compatibleSetBounded, antitoneTuples, mem_filter, mem_image]
    constructor
    · rintro ⟨hf, hc⟩
      obtain ⟨y, hy, rfl⟩ := (isCompatible_iff_exists_antitone w f).1 hc
      exact ⟨y, ⟨(ofShifted_mem_piFinset_iff w hy m).1 hf, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hy₁, hy⟩, rfl⟩
      exact ⟨(ofShifted_mem_piFinset_iff w hy m).2 hy₁, (isCompatible_ofShifted_iff w y).2 hy⟩
  rw [this, card_image_of_injective _ (ofShifted_injective w), card_antitoneTuples]

/-- Equation (1.46): `∑_{m ≥ 1} #A_m(w) x ^ m = x ^ (1 + des(w)) / (1 - x) ^ (d + 1)`, with the
denominator multiplied out. -/
@[enumerative_combinatorics "lem_1_4_12a_gf"]
theorem powerSeries_card_compatibleSetBounded {d : ℕ} (w : Equiv.Perm (Fin d)) :
    PowerSeries.mk (fun m => if m = 0 then 0 else (#(compatibleSetBounded m w) : ℤ)) *
        (1 - PowerSeries.X) ^ (d + 1) =
      PowerSeries.X ^ (1 + des ⇑w) := by
  have hs := des_le ⇑w
  have : PowerSeries.mk (fun m => if m = 0 then 0 else (#(compatibleSetBounded m w) : ℤ)) =
      PowerSeries.X ^ (1 + des ⇑w) * PowerSeries.mk fun j => ((d + j).choose d : ℤ) := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      card_compatibleSetBounded, Nat.multichoose_eq]
    split_ifs with h₀ h₁ h₁
    · omega
    · rfl
    · congr 2
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [this, mul_assoc, PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, mul_one]

/-- The `f ∈ A(w)` with `|f| = k` are the images under `ofShifted w` of the antitone `y` with
`|y| + maj(w) = k`. -/
theorem compatibleSet_inter_sum_eq_image (w : Equiv.Perm (Fin n)) (k : ℕ) :
    compatibleSet w ∩ {f | ∑ i, f i = k} =
      ofShifted w '' {y | Antitone y ∧ ∑ i, y i + maj ⇑w = k} := by
  ext f
  simp only [compatibleSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hc, hk⟩
    obtain ⟨y, hy, rfl⟩ := (isCompatible_iff_exists_antitone w f).1 hc
    exact ⟨y, ⟨hy, by rw [← sum_ofShifted, hk]⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hk⟩, rfl⟩
    exact ⟨(isCompatible_ofShifted_iff w y).2 hy, by rw [sum_ofShifted, hk]⟩

/-- Equation (1.47): `∑_{f ∈ A(w)} q ^ |f| = q ^ maj(w) / ((1 - q)(1 - q²)⋯(1 - qⁿ))`, with the
denominator multiplied out; the coefficient of `q ^ k` counts the `f ∈ A(w)` with `|f| = k`. -/
@[enumerative_combinatorics "lem_1_4_12b"]
theorem powerSeries_ncard_compatibleSet (w : Equiv.Perm (Fin n)) :
    PowerSeries.mk (fun k => ((compatibleSet w ∩ {f | ∑ i, f i = k}).ncard : ℤ)) *
        ∏ i ∈ range n, (1 - PowerSeries.X ^ (i + 1)) =
      PowerSeries.X ^ maj ⇑w := by
  have hcoeff : PowerSeries.mk (fun k => ((compatibleSet w ∩ {f | ∑ i, f i = k}).ncard : ℤ)) =
      PowerSeries.X ^ maj ⇑w * PowerSeries.mk fun t => (#(antitoneTuplesSum n t) : ℤ) := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      compatibleSet_inter_sum_eq_image,
      Set.ncard_image_of_injective _ (ofShifted_injective w)]
    split_ifs with hk
    · have : {y : Fin n → ℕ | Antitone y ∧ ∑ i, y i + maj ⇑w = k} =
          antitoneTuplesSum n (k - maj ⇑w) := by
        rw [coe_antitoneTuplesSum]
        ext y
        simp only [Set.mem_ofPred_eq]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by omega⟩
      rw [this, Set.ncard_coe_finset]
    · have : {y : Fin n → ℕ | Antitone y ∧ ∑ i, y i + maj ⇑w = k} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hk (by have := hy.2; omega)
      rw [this, Set.ncard_empty, Nat.cast_zero]
  rw [hcoeff, mul_assoc, powerSeries_antitoneTuplesSum_mul_prod, mul_one]

/-- Equation (1.50): `ℕ^[n]` is the disjoint union of the sets `A(w)`, `w ∈ 𝔖_n`. -/
@[enumerative_combinatorics "lem_1_4_p46_compatible_partition"]
theorem exists_equiv_sigma_compatibleSet (n : ℕ) :
    ∃ e : (Σ w : Equiv.Perm (Fin n), compatibleSet w) ≃ (Fin n → ℕ), ∀ x, e x = x.2 := by
  refine ⟨Equiv.ofBijective (fun x => x.2) ⟨?_, fun f => ?_⟩, fun _ => rfl⟩
  · rintro ⟨w, f, hf⟩ ⟨w', f', hf'⟩ (h : f = f')
    subst h
    obtain rfl := (existsUnique_isCompatible f).unique hf hf'
    rfl
  · obtain ⟨w, hw, -⟩ := existsUnique_isCompatible f
    exact ⟨⟨w, f, hw⟩, rfl⟩

/-- Equation (1.51): `[m]^[d]` is the disjoint union of the sets `A_m(w)`, `w ∈ 𝔖_d`. -/
@[enumerative_combinatorics "lem_1_4_p46_compatible_partition_bounded"]
theorem exists_equiv_sigma_compatibleSetBounded (m d : ℕ) :
    ∃ e : (Σ w : Equiv.Perm (Fin d), (compatibleSetBounded m w : Set (Fin d → ℕ))) ≃
        (Fintype.piFinset fun _ : Fin d => Icc 1 m : Set (Fin d → ℕ)),
      ∀ x, (e x : Fin d → ℕ) = x.2 := by
  refine ⟨Equiv.ofBijective
    (fun x => ⟨x.2, mem_coe.2 (mem_filter.1 (mem_coe.1 x.2.2)).1⟩) ⟨?_, fun f => ?_⟩, fun _ => rfl⟩
  · rintro ⟨w, f, hf⟩ ⟨w', f', hf'⟩ h
    obtain rfl : f = f' := congrArg Subtype.val h
    obtain rfl := (existsUnique_isCompatible f).unique (mem_filter.1 (mem_coe.1 hf)).2
      (mem_filter.1 (mem_coe.1 hf')).2
    rfl
  · obtain ⟨w, hw, -⟩ := existsUnique_isCompatible f.1
    exact ⟨⟨w, f.1, mem_coe.2 (mem_filter.2 ⟨mem_coe.1 f.2, hw⟩)⟩, rfl⟩

end EnumerativeCombinatorics
