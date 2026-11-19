/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.InclusionExclusion.RookPolynomial

/-!
# The problème des ménages (Section 2.3)

Example 2.3.3, Lemma 2.3.4 and Corollary 2.3.5 of Stanley, *Enumerative Combinatorics* Vol. 1:
the rook numbers of the ménage board count non-consecutive subsets of points on a circle, which
Lemma 2.3.4 counts, giving the hit polynomial of the ménage board and the number of ménage
permutations. The count of non-consecutive subsets of points on a line (Exercise 1.34) is used in
the first proof of Lemma 2.3.4.

Boards, rook and hit numbers and polynomials, the ménage board, non-consecutive subsets of points
on a circle, Ferrers boards and the number of Ferrers boards sharing a rook polynomial are in
`EnumerativeCombinatorics.Definitions`. Boards of Section 2.3 are subsets of `Fin n × Fin n`
(0-indexed: the book's square `(i, j)` is `(i - 1, j - 1)`), and a permutation `w` has graph
`{(i, w i)}`. Ferrers boards of Section 2.4 are subsets of `ℕ × ℕ` in the book's 1-based cartesian
coordinates (column `i`, row `j`).

## Main definitions

* `linearNonconsecutive`: The `k`-subsets of `m` points on a line with no two consecutive points.
* `linearNonconsecutiveNat`: The same subsets, as subsets of `{0, …, m - 1} ⊆ ℕ`.

## Main results

* `mem_linearNonconsecutive`: Membership in `linearNonconsecutive m k`.
* `rookNumber_menageBoard`: Example 2.3.3.
* `card_circularNonconsecutive`: Lemma 2.3.4.
* `hitPolynomial_menageBoard`, `card_menage_perms`: Corollary 2.3.5.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The `k`-subsets of `m` points `0, 1, …, m - 1` on a line with no two consecutive points
(`i` and `i + 1`) both chosen. -/
@[enumerative_combinatorics "def_2_3_p233_linear_nonconsecutive"]
def linearNonconsecutive (m k : ℕ) : Finset (Finset (Fin m)) :=
  {S ∈ (univ : Finset (Fin m)).powersetCard k | ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) + 1 ≠ j}

/-- A subset `S` of `Fin m` lies in `linearNonconsecutive m k` if and only if it has `k` elements
and contains no two points `i` and `i + 1`. -/
@[simp]
theorem mem_linearNonconsecutive {m k : ℕ} {S : Finset (Fin m)} :
    S ∈ linearNonconsecutive m k ↔ #S = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) + 1 ≠ j := by
  simp [linearNonconsecutive, mem_powersetCard]

/-! ### Examples -/

-- The board of p. 231 (0-indexed): `B = {(1,1), (2,2), (3,3), (3,4), (4,4)}`.
private def board₀ : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 1), (2, 2), (2, 3), (3, 3)}

example : rookNumber board₀ 1 = 5 := by decide
example : rookNumber board₀ 2 = 8 := by decide
example : rookNumber board₀ 3 = 5 := by decide
example : rookNumber board₀ 4 = 1 := by decide

-- The Ferrers board of shape `(1, 2, 4)` of Figure 2.1 has 7 squares.
example : (ferrersBoard [1, 2, 4]).card = 7 := by decide
-- Staircase `(0, 1, 2)`: `r_1 = S(3, 2) = 3` (Corollary 2.4.2).
example : rookNumber (ferrersBoard [0, 1, 2]) 1 = 3 := by decide

-- Five points on a line: `C(4, 2) = 6` non-consecutive pairs; six on a circle: `6/4 C(4, 2) = 9`.
example : #(linearNonconsecutive 5 2) = 6 := by decide
example : #(circularNonconsecutive 6 2) = 9 := by decide

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial

/-! ### Non-consecutive subsets of points on a line -/

/-- The `k`-subsets of `{0, …, m - 1} ⊆ ℕ` with no two consecutive elements: the subsets of `ℕ`
that `linearNonconsecutive m k` maps to under `Fin.val`. -/
def linearNonconsecutiveNat (m k : ℕ) : Finset (Finset ℕ) :=
  {S ∈ (range m).powersetCard k | ∀ i ∈ S, i + 1 ∉ S}

/-- Counting subsets of `Fin m` through their images in `ℕ`. -/
private theorem card_filter_powersetCard_fin {m k : ℕ} (P : Finset (Fin m) → Prop)
    [DecidablePred P] (Q : Finset ℕ → Prop) [DecidablePred Q]
    (hPQ : ∀ S, P S ↔ Q (S.map Fin.valEmbedding)) :
    #{S ∈ (univ : Finset (Fin m)).powersetCard k | P S} =
      #{T ∈ (range m).powersetCard k | Q T} := by
  have key : ∀ T ⊆ range m,
      (univ.filter fun i : Fin m => (i : ℕ) ∈ T).map Fin.valEmbedding = T := by
    intro T hT
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, mem_range.mp (hT hx)⟩, hx, rfl⟩
  apply card_nbij' (fun S => S.map Fin.valEmbedding)
    (fun T => univ.filter fun i : Fin m => (i : ℕ) ∈ T)
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS ⊢
    refine ⟨⟨fun x hx => ?_, by rw [card_map]; exact hS.1.2⟩, (hPQ S).1 hS.2⟩
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    exact mem_range.mpr a.isLt
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hT ⊢
    refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
    · rw [← card_map Fin.valEmbedding, key T hT.1.1]
      exact hT.1.2
    · rw [hPQ, key T hT.1.1]
      exact hT.2
  · intro S _
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.valEmbedding_apply]
    exact ⟨fun ⟨a, ha, h⟩ => Fin.ext h ▸ ha, fun h => ⟨i, h, rfl⟩⟩
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hT
    exact key T hT.1.1

private theorem filter_notMem_linNC_succ (m k : ℕ) :
    {S ∈ linearNonconsecutiveNat (m + 1) k | m ∉ S} = linearNonconsecutiveNat m k := by
  ext S
  simp only [linearNonconsecutiveNat, mem_filter, mem_powersetCard, subset_iff, mem_range]
  constructor
  · rintro ⟨⟨⟨hS, hc⟩, h⟩, hm⟩
    refine ⟨⟨fun x hx => ?_, hc⟩, h⟩
    have := hS hx
    have : x ≠ m := fun e => hm (e ▸ hx)
    omega
  · rintro ⟨⟨hS, hc⟩, h⟩
    exact ⟨⟨⟨fun x hx => Nat.lt_succ_of_lt (hS hx), hc⟩, h⟩, fun hm => lt_irrefl _ (hS hm)⟩

private theorem card_filter_mem_linNC_succ (m k : ℕ) :
    #{S ∈ linearNonconsecutiveNat (m + 1) (k + 1) | m ∈ S} =
      #(linearNonconsecutiveNat (m - 1) k) := by
  apply card_nbij' (fun S => S.erase m) (fun T => insert m T)
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq, linearNonconsecutiveNat, mem_filter,
      mem_powersetCard, subset_iff, mem_range, mem_erase] at hS ⊢
    obtain ⟨⟨⟨hS, hc⟩, h⟩, hm⟩ := hS
    refine ⟨⟨fun x hx => ?_, ?_⟩, fun i hi hi' => h i hi.2 hi'.2⟩
    · have := hS hx.2
      have : x + 1 ≠ m := fun e => h x hx.2 (e ▸ hm)
      omega
    · rw [card_erase_of_mem hm, hc]
      rfl
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq, linearNonconsecutiveNat, mem_filter,
      mem_powersetCard, subset_iff, mem_range] at hT ⊢
    obtain ⟨⟨hT, hc⟩, h⟩ := hT
    have hm : m ∉ T := fun hm => by have := hT hm; omega
    refine ⟨⟨⟨fun x hx => ?_, ?_⟩, fun i hi hi' => ?_⟩, mem_insert_self m T⟩
    · rcases mem_insert.mp hx with rfl | hx
      · omega
      · have := hT hx
        omega
    · rw [card_insert_of_notMem hm, hc]
    · rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hi' with hi' | hi'
      · omega
      · have := hT hi'
        omega
      · have := hT hi
        omega
      · exact h i hi hi'
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq] at hS
    exact insert_erase hS.2
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq, linearNonconsecutiveNat, mem_powersetCard, subset_iff,
      mem_range] at hT
    exact erase_insert (fun hm => by have := hT.1.1 hm; omega)

/-- The number of `k`-subsets of `{0, …, m - 1} ⊆ ℕ` with no two consecutive elements is
`C(m + 1 - k, k)`. -/
theorem card_linearNonconsecutiveNat (m k : ℕ) :
    #(linearNonconsecutiveNat m k) = (m + 1 - k).choose k := by
  have card_linNC_succ_succ (m k : ℕ) :
      #(linearNonconsecutiveNat (m + 1) (k + 1)) =
        #(linearNonconsecutiveNat m (k + 1)) + #(linearNonconsecutiveNat (m - 1) k) := by
    rw [← card_filter_add_card_filter_not (fun S => m ∈ S), add_comm]
    congr 1
    · exact congrArg card (filter_notMem_linNC_succ m (k + 1))
    · exact card_filter_mem_linNC_succ m k
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
  rcases k with _ | k
  · simp [linearNonconsecutiveNat, filter_singleton]
  rcases m with _ | m
  · simp [linearNonconsecutiveNat]
  rw [card_linNC_succ_succ, ih m (by omega), ih (m - 1) (by omega)]
  rcases m with _ | m
  · rcases k with _ | k
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
        Nat.choose_eq_zero_of_lt (by omega)]
  · by_cases hkm : k ≤ m + 1
    · rw [show m + 1 + 1 + 1 - (k + 1) = (m + 1 - k) + 1 by omega, Nat.choose_succ_succ',
        show m + 1 + 1 - (k + 1) = m + 1 - k by omega,
        show m + 1 - 1 + 1 - k = m + 1 - k by omega]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
        Nat.choose_eq_zero_of_lt (by omega)]

/-- Exercise 1.34, used in the first proof of Lemma 2.3.4 (p. 233): the number of ways to choose
`k` points, no two consecutive, from `m` points on a line is `C(m + 1 - k, k)`. -/
@[enumerative_combinatorics "lem_2_3_p233_linear_nonconsecutive"]
theorem card_linearNonconsecutive (m k : ℕ) :
    #(linearNonconsecutive m k) = (m + 1 - k).choose k := by
  rw [← card_linearNonconsecutiveNat]
  unfold linearNonconsecutive linearNonconsecutiveNat
  apply card_filter_powersetCard_fin
  intro S
  simp only [mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact h a ha b hb hab.symm
  · intro h a ha b hb hab
    exact h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab.symm⟩

/-! ### Non-consecutive subsets of points on a circle -/

/-- The successor of the point `i` among the points `0, …, m - 1` arranged in a circle. -/
private def rotN (m i : ℕ) : ℕ := if i + 1 = m then 0 else i + 1

private theorem val_finRotate {m : ℕ} (i : Fin m) : (finRotate m i : ℕ) = rotN m i := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate, rotN]
    split_ifs <;> simp_all [Fin.ext_iff]

/-- The `k`-subsets of `{0, …, m - 1} ⊆ ℕ`, arranged in a circle, with no two consecutive
elements. -/
private def circNC (m k : ℕ) : Finset (Finset ℕ) :=
  {S ∈ (range m).powersetCard k | ∀ i ∈ S, rotN m i ∉ S}

private theorem card_circularNonconsecutive_eq (m k : ℕ) :
    #(circularNonconsecutive m k) = #(circNC m k) := by
  unfold circularNonconsecutive circNC
  apply card_filter_powersetCard_fin
  intro S
  simp only [mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rw [← val_finRotate] at hab
    exact h a ha (by rwa [← Fin.ext hab])
  · intro h a ha ha'
    exact h _ ⟨a, ha, rfl⟩ ⟨_, ha', val_finRotate a⟩

private theorem filter_notMem_circNC {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    {S ∈ circNC m k | m - 1 ∉ S} = linearNonconsecutiveNat (m - 1) k := by
  ext S
  simp only [circNC, linearNonconsecutiveNat, mem_filter, mem_powersetCard, subset_iff, mem_range]
  constructor
  · rintro ⟨⟨⟨hS, hc⟩, h⟩, hm1⟩
    have hS' : ∀ x ∈ S, x < m - 1 := fun x hx => by
      have := hS hx
      have : x ≠ m - 1 := fun e => hm1 (e ▸ hx)
      omega
    refine ⟨⟨hS', hc⟩, fun i hi hi' => h i hi ?_⟩
    have := hS' i hi
    rwa [rotN, if_neg (by omega)]
  · rintro ⟨⟨hS, hc⟩, h⟩
    refine ⟨⟨⟨fun x hx => by have := hS hx; omega, hc⟩, fun i hi hi' => ?_⟩,
      fun hm1 => by have := hS hm1; omega⟩
    have := hS hi
    rw [rotN, if_neg (by omega)] at hi'
    exact h i hi hi'

private theorem zero_notMem_of_mem_circNC {m : ℕ} (hm : 2 ≤ m) {S : Finset ℕ}
    (h : ∀ i ∈ S, rotN m i ∉ S) (hm1 : m - 1 ∈ S) : 0 ∉ S := by
  have := h _ hm1
  rwa [rotN, if_pos (by omega)] at this

private theorem notMem_image_succ {m : ℕ} {T : Finset ℕ} (hT : ∀ ⦃x⦄, x ∈ T → x < m - 3) :
    m - 1 ∉ T.image (· + 1) := by
  rw [mem_image]
  rintro ⟨x, hx, hx'⟩
  have := hT hx
  omega

private theorem image_erase_mem_linNC {m k : ℕ} (hm : 2 ≤ m) {S : Finset ℕ}
    (hS : S ∈ circNC m (k + 1)) (hm1 : m - 1 ∈ S) :
    (S.erase (m - 1)).image (· - 1) ∈ linearNonconsecutiveNat (m - 3) k := by
  simp only [circNC, mem_filter, mem_powersetCard, subset_iff, mem_range] at hS
  obtain ⟨⟨hS, hc⟩, h⟩ := hS
  have h0 := zero_notMem_of_mem_circNC hm h hm1
  have hm2 : m - 2 ∉ S := fun hx => by
    have := h _ hx
    rw [rotN, if_neg (by omega), show m - 2 + 1 = m - 1 by omega] at this
    exact this hm1
  have hrange : ∀ x ∈ S.erase (m - 1), 1 ≤ x ∧ x ≤ m - 3 := by
    intro x hx
    rw [mem_erase] at hx
    have := hS hx.2
    have : x ≠ 0 := fun e => h0 (e ▸ hx.2)
    have : x ≠ m - 2 := fun e => hm2 (e ▸ hx.2)
    omega
  simp only [linearNonconsecutiveNat, mem_filter, mem_powersetCard, subset_iff, mem_range]
  refine ⟨⟨fun y hy => ?_, ?_⟩, fun y hy hy' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have := hrange x hx
    omega
  · rw [card_image_of_injOn, card_erase_of_mem hm1, hc]
    · rfl
    intro x hx y hy hxy
    have := hrange x hx
    have := hrange y hy
    simp only at hxy
    omega
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨y, hy, hxy⟩ := mem_image.mp hy'
    have hx' := hrange x hx
    have hy'' := hrange y hy
    rw [mem_erase] at hx hy
    apply h x hx.2
    rw [rotN, if_neg (by omega), show x + 1 = y by omega]
    exact hy.2

private theorem insert_image_mem_circNC {m k : ℕ} (hm : 2 ≤ m) {T : Finset ℕ}
    (hT : T ∈ linearNonconsecutiveNat (m - 3) k) :
    insert (m - 1) (T.image (· + 1)) ∈ circNC m (k + 1) := by
  simp only [linearNonconsecutiveNat, mem_filter, mem_powersetCard, subset_iff, mem_range] at hT
  obtain ⟨⟨hT, hc⟩, h⟩ := hT
  have hnot := notMem_image_succ hT
  simp only [circNC, mem_filter, mem_powersetCard, subset_iff, mem_range]
  refine ⟨⟨fun y hy => ?_, ?_⟩, fun i hi hi' => ?_⟩
  · rcases mem_insert.mp hy with rfl | hy
    · omega
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := hT hx
      omega
  · rw [card_insert_of_notMem hnot, card_image_of_injective _ (add_left_injective 1), hc]
  · rcases mem_insert.mp hi with rfl | hi
    · rw [rotN, if_pos (by omega)] at hi'
      rcases mem_insert.mp hi' with hi' | hi'
      · omega
      · obtain ⟨y, -, hy⟩ := mem_image.mp hi'
        omega
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      have := hT hx
      rw [rotN, if_neg (by omega)] at hi'
      rcases mem_insert.mp hi' with hi' | hi'
      · omega
      · obtain ⟨y, hy, hy'⟩ := mem_image.mp hi'
        obtain rfl : y = x + 1 := by omega
        exact h x hx hy

private theorem card_filter_mem_circNC {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    #{S ∈ circNC m (k + 1) | m - 1 ∈ S} = #(linearNonconsecutiveNat (m - 3) k) := by
  apply card_nbij' (fun S => (S.erase (m - 1)).image (· - 1))
    (fun T => insert (m - 1) (T.image (· + 1)))
  · intro S hS
    simp only [mem_coe, mem_filter] at hS
    exact mem_coe.2 (image_erase_mem_linNC hm hS.1 hS.2)
  · intro T hT
    simp only [mem_coe, mem_filter]
    exact ⟨insert_image_mem_circNC hm (mem_coe.1 hT), mem_insert_self _ _⟩
  · intro S hS
    simp only [mem_coe, mem_filter, circNC, mem_powersetCard, subset_iff, mem_range] at hS
    obtain ⟨⟨⟨hS, -⟩, h⟩, hm1⟩ := hS
    have h0 := zero_notMem_of_mem_circNC hm h hm1
    ext x
    simp only [mem_insert, mem_image, mem_erase]
    constructor
    · rintro (rfl | ⟨y, ⟨z, ⟨-, hz⟩, rfl⟩, rfl⟩)
      · exact hm1
      · have : z ≠ 0 := fun e => h0 (e ▸ hz)
        rwa [Nat.sub_add_cancel (by omega)]
    · intro hx
      by_cases hx1 : x = m - 1
      · exact Or.inl hx1
      · have : x ≠ 0 := fun e => h0 (e ▸ hx)
        exact Or.inr ⟨x - 1, ⟨x, ⟨hx1, hx⟩, rfl⟩, by omega⟩
  · intro T hT
    simp only [mem_coe, linearNonconsecutiveNat, mem_filter, mem_powersetCard, subset_iff,
      mem_range] at hT
    simp [erase_insert (notMem_image_succ hT.1.1), image_image, Function.comp_def]

/-! ### The ménage board as a circle of `2n` points -/

/-- The square of the ménage board corresponding to the point `j` of a circle of `2n` points:
`2i ↦ (i, i)` and `2i + 1 ↦ (i, i + 1 mod n)`. -/
private def menageSq {n : ℕ} (j : Fin (2 * n)) : Fin n × Fin n :=
  (⟨j / 2, by have := j.isLt; omega⟩,
    ⟨if (j + 1) / 2 = n then 0 else (j + 1) / 2, by have := j.isLt; split_ifs <;> omega⟩)

private theorem menageSq_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (menageSq (n := n)) := by
  intro a b h
  simp only [menageSq, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  ext
  split_ifs at h2 <;> omega

private theorem menageBoard_eq_map {n : ℕ} (hn : 2 ≤ n) :
    menageBoard n = univ.map ⟨menageSq, menageSq_injective hn⟩ := by
  ext ⟨i, j⟩
  simp only [menageBoard, mem_union, mem_image, mem_univ, true_and, mem_map,
    Function.Embedding.coeFn_mk, menageSq, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro (⟨a, h1, h2⟩ | ⟨a, h1, h2⟩)
    · refine ⟨⟨2 * a, by omega⟩, ?_⟩
      simp only
      rw [if_neg (by omega)]
      omega
    · refine ⟨⟨2 * a + 1, by omega⟩, ?_⟩
      simp only
      rw [val_finRotate, rotN] at h2
      split_ifs at h2 ⊢ <;> omega
  · rintro ⟨b, h1, h2⟩
    have := b.isLt
    rcases Nat.even_or_odd (b : ℕ) with ⟨c, hc⟩ | ⟨c, hc⟩
    · left
      refine ⟨⟨c, by omega⟩, ?_⟩
      simp only
      split_ifs at h2 <;> omega
    · right
      refine ⟨⟨c, by omega⟩, ?_⟩
      rw [val_finRotate, rotN]
      simp only
      split_ifs at h2 ⊢ <;> omega

/-- Example 2.3.3: for the ménage board `B = {(i, i), (i, i + 1 mod n)}` (with `n ≥ 2`), `r_k` is
the number of ways to choose `k` points, no two consecutive, from `2n` points on a circle. -/
@[enumerative_combinatorics "ex_2_3_3"]
theorem rookNumber_menageBoard {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    rookNumber (menageBoard n) k = #(circularNonconsecutive (2 * n) k) := by
  -- Two distinct squares of the ménage board attack each other only if the corresponding points
  -- of the circle are consecutive.
  have eq_finRotate_of_menageSq {a b : Fin (2 * n)} (hab : a ≠ b)
      (h : (menageSq a).1 = (menageSq b).1 ∨ (menageSq a).2 = (menageSq b).2) :
      b = finRotate _ a ∨ a = finRotate _ b := by
    simp only [menageSq, Fin.ext_iff] at h hab ⊢
    rw [val_finRotate, val_finRotate, rotN, rotN]
    have := a.isLt
    have := b.isLt
    split_ifs at h ⊢ <;> omega
  -- The squares corresponding to consecutive points of the circle attack each other.
  have menageSq_finRotate (a : Fin (2 * n)) :
      finRotate _ a ≠ a ∧ ((menageSq a).1 = (menageSq (finRotate _ a)).1 ∨
        (menageSq a).2 = (menageSq (finRotate _ a)).2) := by
    simp only [menageSq, Fin.ext_iff, ne_eq]
    rw [val_finRotate, rotN]
    have := a.isLt
    split_ifs <;> omega
  rw [rookNumber, menageBoard_eq_map hn, powersetCard_map, filter_map, card_map,
    circularNonconsecutive]
  congr 1
  refine filter_congr fun S _ => ?_
  simp only [Function.comp_apply, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  constructor
  · intro h i hi hri
    obtain ⟨hne, hatt⟩ := menageSq_finRotate i
    have := h _ (mem_map_of_mem _ hi) _ (mem_map_of_mem _ hri)
      ((menageSq_injective hn).ne hne.symm)
    simp only [Function.Embedding.coeFn_mk] at this
    tauto
  · intro h p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hq
    have hab : a ≠ b := fun e => hpq (e ▸ rfl)
    refine not_or.mp fun hc => ?_
    rcases eq_finRotate_of_menageSq hab hc with rfl | rfl
    · exact h a ha hb
    · exact h b hb ha

/-- Lemma 2.3.4: for `k < m`, the number of ways to choose `k` points, no two consecutive, from
`m` points arranged in a circle is `m / (m - k) · C(m - k, k)`. -/
@[enumerative_combinatorics "lem_2_3_4"]
theorem card_circularNonconsecutive {m k : ℕ} (hk : k < m) :
    (#(circularNonconsecutive m k) : ℚ) = (m : ℚ) / ((m : ℚ) - k) * ((m - k).choose k : ℕ) := by
  -- Split the circular non-consecutive subsets according to whether `m - 1` is chosen.
  have card_circNC_succ {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
      #(circNC m (k + 1)) =
        #(linearNonconsecutiveNat (m - 1) (k + 1)) + #(linearNonconsecutiveNat (m - 3) k) := by
    rw [← card_filter_add_card_filter_not (fun S => m - 1 ∈ S), add_comm]
    congr 1
    · exact congrArg card (filter_notMem_circNC hm (k + 1))
    · exact card_filter_mem_circNC hm k
  rw [card_circularNonconsecutive_eq]
  rcases k with _ | k
  · have : (m : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    simp [circNC, filter_singleton, this]
  obtain ⟨q, rfl⟩ : ∃ q, m = q + k + 2 := ⟨m - k - 2, by omega⟩
  rw [card_circNC_succ (by omega), card_linearNonconsecutiveNat, card_linearNonconsecutiveNat,
    show q + k + 2 - 1 + 1 - (k + 1) = q + 1 by omega, show q + k + 2 - (k + 1) = q + 1 by omega]
  have key : (q + k + 2 - 3 + 1 - k).choose k = q.choose k := by
    rcases k with _ | k
    · simp
    · rw [show q + (k + 1) + 2 - 3 + 1 - (k + 1) = q by omega]
  have h2 : ((q : ℚ) + 1) * (q.choose k : ℕ) = ((q + 1).choose (k + 1) : ℕ) * ((k : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq q k
  rw [key]
  push_cast
  rw [show (q : ℚ) + k + 2 - (k + 1) = q + 1 by ring, div_mul_eq_mul_div,
    eq_div_iff (by positivity)]
  linear_combination h2

/-- Corollary 2.3.5, first part: for `n ≥ 2` the ménage board has hit polynomial
`N_n(x) = ∑_{k=0}^n 2n / (2n - k) · C(2n - k, k) (n - k)! (x - 1)^k`. -/
@[enumerative_combinatorics "cor_2_3_5a"]
theorem hitPolynomial_menageBoard {n : ℕ} (hn : 2 ≤ n) :
    (hitPolynomial (menageBoard n)).map (Int.castRingHom ℚ) =
      ∑ k ∈ range (n + 1),
        C ((2 * n : ℚ) / (2 * n - k) * ((2 * n - k).choose k : ℕ) * ((n - k).factorial : ℕ)) *
          (X - 1) ^ k := by
  rw [hitPolynomial_eq_sum_rookNumber, Polynomial.map_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < 2 * n := by
    rw [mem_range] at hk
    omega
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_C]
  congr 2
  rw [eq_intCast, Int.cast_natCast, Nat.cast_mul, rookNumber_menageBoard hn,
    card_circularNonconsecutive hk']
  push_cast
  ring

/-- Corollary 2.3.5, second part: for `n ≥ 2` the number of permutations `w ∈ S_n` with
`w(i) ≠ i, i + 1 (mod n)` for all `i` is
`∑_{k=0}^n 2n / (2n - k) · C(2n - k, k) (n - k)! (-1)^k`. -/
@[enumerative_combinatorics "cor_2_3_5b"]
theorem card_menage_perms {n : ℕ} (hn : 2 ≤ n) :
    (#{w : Equiv.Perm (Fin n) | ∀ i, w i ≠ i ∧ w i ≠ finRotate n i} : ℚ) =
      ∑ k ∈ range (n + 1),
        (2 * n : ℚ) / (2 * n - k) * ((2 * n - k).choose k : ℕ) * ((n - k).factorial : ℕ) *
          (-1) ^ k := by
  have hfilter : #{w : Equiv.Perm (Fin n) | ∀ i, w i ≠ i ∧ w i ≠ finRotate n i} =
      hitNumber (menageBoard n) 0 := by
    unfold hitNumber
    congr 1
    refine filter_congr fun w _ => ?_
    rw [card_eq_zero, filter_eq_empty_iff]
    simp only [menageBoard, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro h p (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact (h a).1
      · exact (h a).2
    · intro h i
      exact ⟨@h (i, i) (Or.inl ⟨i, rfl⟩), @h (i, finRotate n i) (Or.inr ⟨i, rfl⟩)⟩
  rw [hfilter]
  have h := congrArg (Int.cast : ℤ → ℚ) (hitNumber_zero_eq_sum_rookNumber (menageBoard n))
  push_cast at h
  rw [h]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < 2 * n := by
    rw [mem_range] at hk
    omega
  rw [rookNumber_menageBoard hn, card_circularNonconsecutive hk']
  push_cast
  ring

end EnumerativeCombinatorics
