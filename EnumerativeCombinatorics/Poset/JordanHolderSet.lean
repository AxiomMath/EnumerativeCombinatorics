/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.Poset.LinearExtension

/-!
# Chains of order ideals and the Jordan-Hölder set

For a finite poset `P` with a natural labeling `ω` and `T ⊆ [n - 1]`, the chains of order ideals
`I₁ < ⋯ < I_k` of `J(P)` whose set of cardinalities is `T` are in bijection with the permutations
`w ∈ L(P, ω)` with `D(w) ⊆ T` (Stanley, *Enumerative Combinatorics* Vol. 1, proof of
Theorem 3.13.1, p. 336). A chain is sent to the word listing `I₁` in increasing `ω`-order, then
`I₂ \ I₁` in increasing `ω`-order, and so on; a permutation is sent to the chain of its initial
segments of the lengths in `T`.

## Main results

* `card_chains_lowerSet_eq_card_jordanHolderSet`: the number of chains of `J(P)` with rank set
  `T` is `#{w ∈ L(P, ω) | D(w) ⊆ T}`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section RankEquiv

variable {α β : Type*} [Fintype α] [LinearOrder β] {n : ℕ}

/-- If `key y < key x`, then fewer elements have key below `key y` than below `key x`. -/
theorem card_filter_lt_lt_card_filter_lt_of_lt (key : α → β) {x y : α} (h : key y < key x) :
    #{z | key z < key y} < #{z | key z < key x} := by
  refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2 ⟨y, by simp [h], by simp⟩)
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  exact hz.trans h

/-- The number of elements with key strictly below `key x` is less than `n = Fintype.card α`. -/
theorem card_filter_lt_lt_of_card_eq (key : α → β) (hn : Fintype.card α = n) (x : α) :
    #{z | key z < key x} < n :=
  hn ▸ (card_lt_card (filter_ssubset.2 ⟨x, mem_univ _, lt_irrefl (key x)⟩)).trans_eq card_univ

/-- For an injective `key`, fewer elements have key below `key y` than below `key x` if and only
if `key y < key x`. -/
theorem card_filter_lt_lt_card_filter_lt_iff (key : α → β) {x y : α} (hk : Function.Injective key) :
    #{z | key z < key y} < #{z | key z < key x} ↔ key y < key x := by
  refine ⟨fun h => ?_, card_filter_lt_lt_card_filter_lt_of_lt key⟩
  rcases lt_trichotomy (key y) (key x) with h' | h' | h'
  · exact h'
  · rw [hk h'] at h
    exact absurd h (lt_irrefl _)
  · exact (lt_asymm h (card_filter_lt_lt_card_filter_lt_of_lt key h')).elim

/-- The bijection `α ≃ Fin n` listing `α` in the order of an injective `key`. -/
noncomputable def rankEquivOfInjective (key : α → β) (hk : Function.Injective key)
    (hn : Fintype.card α = n) : α ≃ Fin n :=
  Equiv.ofBijective (fun x => ⟨#{z | key z < key x}, card_filter_lt_lt_of_card_eq key hn x⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy => ?_, by simp [hn]⟩
    have h : #{z | key z < key x} = #{z | key z < key y} := congrArg Fin.val hxy
    by_contra hne
    rcases lt_or_gt_of_ne (hk.ne hne) with h' | h'
    · exact (card_filter_lt_lt_card_filter_lt_of_lt key h').ne h
    · exact (card_filter_lt_lt_card_filter_lt_of_lt key h').ne' h

/-- `rankEquivOfInjective key hk hn x` is the number of elements with key below `key x`. -/
theorem rankEquivOfInjective_val (key : α → β) (hk : Function.Injective key)
    (hn : Fintype.card α = n) (x : α) :
    (rankEquivOfInjective key hk hn x : ℕ) = #{z | key z < key x} := rfl

/-- `rankEquivOfInjective` compares two elements exactly as their keys compare. -/
theorem rankEquivOfInjective_lt_iff (key : α → β) (hk : Function.Injective key)
    (hn : Fintype.card α = n) {x y : α} :
    rankEquivOfInjective key hk hn y < rankEquivOfInjective key hk hn x ↔
      key y < key x := by
  rw [Fin.lt_def, rankEquivOfInjective_val, rankEquivOfInjective_val]
  exact card_filter_lt_lt_card_filter_lt_iff key hk

/-- `rankEquivOfInjective key hk hn y ≤ rankEquivOfInjective key hk hn x` if and only if
`key y ≤ key x`. -/
theorem rankEquivOfInjective_le_iff (key : α → β) (hk : Function.Injective key)
    (hn : Fintype.card α = n) {x y : α} :
    rankEquivOfInjective key hk hn y ≤ rankEquivOfInjective key hk hn x ↔
      key y ≤ key x := by
  rw [← not_lt, ← not_lt, rankEquivOfInjective_lt_iff]

/-- A bijection `σ : α ≃ Fin n` such that `σ y < σ x` implies `key y < key x` is
`rankEquivOfInjective key hk hn`. -/
theorem rankEquivOfInjective_eq (key : α → β) (hk : Function.Injective key)
    (hn : Fintype.card α = n) (σ : α ≃ Fin n) (hσ : ∀ x y, σ y < σ x → key y < key x) :
    rankEquivOfInjective key hk hn = σ := by
  ext x
  rw [rankEquivOfInjective_val]
  have hfilt : univ.filter (fun z => key z < key x) = univ.filter (fun z => σ z < σ x) := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ?_, hσ x z⟩
    rcases lt_trichotomy (σ z) (σ x) with h' | h' | h'
    · exact h'
    · rw [σ.injective h'] at h
      exact absurd h (lt_irrefl _)
    · exact (lt_asymm h (hσ z x h')).elim
  have : #({z | σ z < σ x} : Finset α) = #({i : Fin n | (i : ℕ) < σ x} : Finset (Fin n)) :=
    card_equiv σ fun z => by simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
  rw [hfilt, this, card_filter_fin_val_lt, min_eq_left (σ x).isLt.le]

end RankEquiv

section Descents

variable {β : Type*} [LinearOrder β] {n : ℕ}

/-- If `j = i + 1` and `i + 1` is not a descent of `w`, then `¬ w j < w i`. -/
theorem not_lt_of_succ_notMem_descentSet (w : Fin n → β) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) (h : (i : ℕ) + 1 ∉ descentSet w) : ¬ w j < w i := fun hlt =>
  h (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, j, hij, hlt⟩, rfl⟩)

/-- If `a < b` and no `k` with `a < k ≤ b` is a descent of the permutation `w`, then `w a < w b`.
-/
theorem lt_of_forall_notMem_descentSet (w : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a < b) (h : ∀ k : ℕ, (a : ℕ) < k → k ≤ b → k ∉ descentSet ⇑w) : w a < w b := by
  obtain ⟨d, hd⟩ : ∃ d, (b : ℕ) = a + d + 1 := ⟨b - a - 1, by omega⟩
  induction d generalizing b with
  | zero =>
    exact (not_lt.1 (not_lt_of_succ_notMem_descentSet (⇑w) (i := a) (j := b)
      (by omega) (h _ (by omega) (by omega)))).lt_of_ne (w.injective.ne hab.ne)
  | succ d ih =>
    set b' : Fin n := ⟨a + d + 1, by omega⟩ with hb'
    have h1 : w a < w b' := ih (b := b') (Fin.lt_def.2 (by simp [b'])) (fun k hk hkb =>
      h k hk (hkb.trans (by simp [b']; omega))) (by simp [b'])
    have h2 := not_lt_of_succ_notMem_descentSet (⇑w) (i := b') (j := b)
      (by simp [b']; omega) (h _ (by simp [b']; omega) (by simp [b']; omega))
    exact h1.trans_le (not_lt.1 h2)

end Descents

section Chains

variable {α : Type*} [PartialOrder α] [Fintype α] {n : ℕ}

omit [PartialOrder α] in
/-- A type in bijection with `Fin n` has cardinality `n`. -/
theorem fintype_card_eq_of_equiv_fin (ω : α ≃ Fin n) : Fintype.card α = n :=
  (Fintype.card_congr ω).trans (Fintype.card_fin n)

open Classical in
/-- The rank of an order ideal `I` in `J(P)` is the number of its elements. -/
theorem posetRank_lowerSet_eq_card (I : LowerSet α) : posetRank I = #{z | z ∈ I} := by
  rw [posetRank_lowerSet (Set.toFinite _), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The initial segment `{x | σ x < t}` of a linear extension `σ`, as an order ideal. -/
def jordanHolderLowerSet (σ : α → Fin n) (hσ : Monotone σ) (t : ℕ) : LowerSet α where
  carrier := {x | (σ x : ℕ) < t}
  lower' _ _ hba ha := lt_of_le_of_lt (Fin.le_iff_val_le_val.1 (hσ hba)) ha

omit [Fintype α] in
/-- `x` lies in `jordanHolderLowerSet σ hσ t` if and only if `σ x < t`. -/
theorem mem_jordanHolderLowerSet {σ : α → Fin n} {hσ : Monotone σ} {t : ℕ} {x : α} :
    x ∈ jordanHolderLowerSet σ hσ t ↔ (σ x : ℕ) < t := Iff.rfl

omit [Fintype α] in
/-- `jordanHolderLowerSet σ hσ` is monotone in the length `t`. -/
theorem jordanHolderLowerSet_mono (σ : α → Fin n) (hσ : Monotone σ) :
    Monotone (jordanHolderLowerSet σ hσ) := fun _ _ h =>
  LowerSet.coe_subset_coe.1 fun _ hx =>
    mem_jordanHolderLowerSet.2 ((mem_jordanHolderLowerSet.1 hx).trans_le h)

omit [Fintype α] in
open Classical in
/-- For a linear extension `σ` and `t ≤ n`, the initial segment of length `t` has rank `t`. -/
theorem posetRank_jordanHolderLowerSet (σ : α ≃ Fin n) (hσ : Monotone σ) {t : ℕ}
    (ht : t ≤ n) : posetRank (jordanHolderLowerSet σ hσ t) = t := by
  have : Fintype α := Fintype.ofEquiv _ σ.symm
  rw [posetRank_lowerSet_eq_card]
  have : #({z | z ∈ jordanHolderLowerSet σ hσ t} : Finset α) =
      #({i : Fin n | (i : ℕ) < t} : Finset (Fin n)) :=
    card_equiv σ fun z => by simp [mem_jordanHolderLowerSet]
  rw [this, card_filter_fin_val_lt, min_eq_left ht]

open Classical in
/-- The key `(#{I ∈ c | x ∉ I}, ω x)`, in lexicographic order, listing a chain `c` of order ideals
block by block, each block in increasing `ω`-order. -/
noncomputable def jordanHolderKey (ω : α ≃ Fin n) (c : Finset (LowerSet α)) (x : α) :
    ℕ ×ₗ Fin n :=
  toLex (#{I ∈ c | x ∉ I}, ω x)

omit [Fintype α] in
/-- The key `jordanHolderKey ω c` is injective. -/
theorem jordanHolderKey_injective (ω : α ≃ Fin n) (c : Finset (LowerSet α)) :
    Function.Injective (jordanHolderKey ω c) := fun _ _ h =>
  ω.injective (congrArg Prod.snd (toLex_inj.1 h))

/-- The linear extension attached to a chain of order ideals. -/
noncomputable def jordanHolderSigma (ω : α ≃ Fin n) (c : Finset (LowerSet α)) : α ≃ Fin n :=
  rankEquivOfInjective (jordanHolderKey ω c) (jordanHolderKey_injective ω c)
    (fintype_card_eq_of_equiv_fin ω)

/-- The permutation `w ∈ L(P, ω)` attached to a chain of order ideals. -/
noncomputable def jordanHolderPerm (ω : α ≃ Fin n) (c : Finset (LowerSet α)) :
    Equiv.Perm (Fin n) :=
  (ω.symm.trans (jordanHolderSigma ω c)).symm

/-- The inverse of `jordanHolderPerm ω c` sends `ω x` to `jordanHolderSigma ω c x`. -/
theorem jordanHolderPerm_symm_apply (ω : α ≃ Fin n) (c : Finset (LowerSet α)) (x : α) :
    (jordanHolderPerm ω c).symm (ω x) = jordanHolderSigma ω c x := by
  simp [jordanHolderPerm]

omit [Fintype α] in
open Classical in
/-- If `I` belongs to a chain `c` of order ideals, `z ∈ I` and `z' ∉ I`, then fewer ideals of `c`
miss `z` than miss `z'`. -/
theorem card_filter_notMem_lt_of_mem {c : Finset (LowerSet α)}
    (hc : IsChain (· ≤ ·) (c : Set (LowerSet α))) {I : LowerSet α} (hI : I ∈ c) {z z' : α}
    (hz : z ∈ I) (hz' : z' ∉ I) : #{J ∈ c | z ∉ J} < #{J ∈ c | z' ∉ J} := by
  refine card_lt_card ((ssubset_iff_of_subset fun J hJ => ?_).2
    ⟨I, by simp [hI, hz'], by simp [hz]⟩)
  simp only [mem_filter] at hJ ⊢
  refine ⟨hJ.1, fun hz'J => ?_⟩
  rcases hc.total hJ.1 hI with h | h
  · exact hz' (h hz'J)
  · exact hJ.2 (h hz)

omit [Fintype α] in
/-- If `I` belongs to a chain `c` of order ideals, `z ∈ I` and `z' ∉ I`, then the key of `z` is
less than the key of `z'`. -/
theorem jordanHolderKey_lt_of_mem (ω : α ≃ Fin n) {c : Finset (LowerSet α)}
    (hc : IsChain (· ≤ ·) (c : Set (LowerSet α))) {I : LowerSet α} (hI : I ∈ c) {z z' : α}
    (hz : z ∈ I) (hz' : z' ∉ I) : jordanHolderKey ω c z < jordanHolderKey ω c z' :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl (card_filter_notMem_lt_of_mem hc hI hz hz'))

open Classical in
/-- Each ideal `I` of a chain `c` is the initial segment of `jordanHolderSigma ω c` of length
`#I`. -/
theorem mem_iff_jordanHolderSigma_lt (ω : α ≃ Fin n) {c : Finset (LowerSet α)}
    (hc : IsChain (· ≤ ·) (c : Set (LowerSet α))) {I : LowerSet α} (hI : I ∈ c) (x : α) :
    x ∈ I ↔ (jordanHolderSigma ω c x : ℕ) < #{z | z ∈ I} := by
  rw [jordanHolderSigma, rankEquivOfInjective_val]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hsub : ({z | jordanHolderKey ω c z < jordanHolderKey ω c x} : Finset α) ⊆
        ({z | z ∈ I} : Finset α).erase x := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hy ⊢
      refine ⟨fun h => (lt_irrefl _) (h ▸ hy), ?_⟩
      by_contra hyI
      exact lt_asymm hy (jordanHolderKey_lt_of_mem ω hc hI hx hyI)
    refine (card_le_card hsub).trans_lt ?_
    rw [card_erase_of_mem (by simpa using hx)]
    exact Nat.sub_lt (card_pos.2 ⟨x, by simpa using hx⟩) one_pos
  · by_contra hxI
    refine (not_le.2 hx) (card_le_card fun z hz => ?_)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact jordanHolderKey_lt_of_mem ω hc hI hz hxI

open Classical in
/-- For a natural labeling `ω`, `jordanHolderSigma ω c` is a linear extension. -/
theorem jordanHolderSigma_monotone (ω : α ≃ Fin n) (hω : IsNaturalLabeling ω)
    (c : Finset (LowerSet α)) : Monotone (jordanHolderSigma ω c) := by
  intro x y hxy
  rw [jordanHolderSigma, rankEquivOfInjective_le_iff]
  have hsub : ({I ∈ c | x ∉ I} : Finset (LowerSet α)) ⊆ {I ∈ c | y ∉ I} := by
    intro I hI
    simp only [mem_filter] at hI ⊢
    exact ⟨hI.1, fun hy => hI.2 (I.lower hxy hy)⟩
  refine Prod.Lex.toLex_le_toLex.2 ?_
  rcases (card_le_card hsub).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hω.monotone hxy⟩

open Classical in
/-- For a natural labeling `ω`, `jordanHolderPerm ω c` belongs to `L(P, ω)`. -/
theorem jordanHolderPerm_mem (ω : α ≃ Fin n) (hω : IsNaturalLabeling ω)
    (c : Finset (LowerSet α)) : jordanHolderPerm ω c ∈ jordanHolderSet ω := by
  simp only [jordanHolderSet, mem_filter, mem_univ, true_and]
  have : ⇑(jordanHolderPerm ω c).symm ∘ ⇑ω = jordanHolderSigma ω c :=
    funext (jordanHolderPerm_symm_apply ω c)
  rw [this]
  exact jordanHolderSigma_monotone ω hω c

open Classical in
/-- The descent set of the permutation attached to a chain `c` is contained in the set of ranks
of the ideals of `c`. -/
theorem jordanHolderPerm_descentSet_subset (ω : α ≃ Fin n) {c : Finset (LowerSet α)}
    (hc : IsChain (· ≤ ·) (c : Set (LowerSet α))) :
    descentSet ⇑(jordanHolderPerm ω c) ⊆ c.image posetRank := by
  set w := jordanHolderPerm ω c
  intro k hk
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
  obtain ⟨j, hj, hlt⟩ := (mem_filter.1 hi).2
  set x := ω.symm (w i)
  set y := ω.symm (w j)
  have hσx : jordanHolderSigma ω c x = i := by
    rw [← jordanHolderPerm_symm_apply]
    simp [x, w]
  have hσy : jordanHolderSigma ω c y = j := by
    rw [← jordanHolderPerm_symm_apply]
    simp [y, w]
  have hkey : jordanHolderKey ω c x < jordanHolderKey ω c y := by
    rw [jordanHolderSigma] at hσx hσy
    rw [← rankEquivOfInjective_lt_iff _ (jordanHolderKey_injective ω c)
      (fintype_card_eq_of_equiv_fin ω), hσx, hσy, Fin.lt_def, hj]
    exact Nat.lt_succ_self _
  have hfst : #{I ∈ c | x ∉ I} < #{I ∈ c | y ∉ I} := by
    rcases Prod.Lex.toLex_lt_toLex.1 hkey with h | ⟨_, h⟩
    · exact h
    · simp only [x, y, Equiv.apply_symm_apply] at h
      exact absurd hlt (not_lt.2 h.le)
  obtain ⟨I, hI, hxI⟩ := exists_mem_notMem_of_card_lt_card hfst
  simp only [mem_filter, not_and, not_not] at hI hxI
  have hx := (mem_iff_jordanHolderSigma_lt ω hc hI.1 x).1 (hxI hI.1)
  have hy : ¬ (jordanHolderSigma ω c y : ℕ) < #{z | z ∈ I} :=
    fun h => hI.2 ((mem_iff_jordanHolderSigma_lt ω hc hI.1 y).2 h)
  rw [hσx] at hx
  rw [hσy, hj] at hy
  refine mem_image.2 ⟨I, hI.1, ?_⟩
  rw [posetRank_lowerSet_eq_card]
  omega

open Classical in
/-- The chain of initial segments, of the lengths in `T`, of the linear extension of `w`. -/
noncomputable def jordanHolderChain (ω : α ≃ Fin n) (T : Finset ℕ) (w : Equiv.Perm (Fin n))
    (hw : Monotone (⇑w.symm ∘ ⇑ω)) : Finset (LowerSet α) :=
  T.image (jordanHolderLowerSet (⇑w.symm ∘ ⇑ω) hw)

omit [Fintype α] in
/-- `jordanHolderChain ω T w hw` is a chain of order ideals. -/
theorem jordanHolderChain_isChain (ω : α ≃ Fin n) (T : Finset ℕ) (w : Equiv.Perm (Fin n))
    (hw : Monotone (⇑w.symm ∘ ⇑ω)) :
    IsChain (· ≤ ·) (jordanHolderChain ω T w hw : Set (LowerSet α)) := by
  classical
  rw [jordanHolderChain, coe_image]
  exact (jordanHolderLowerSet_mono _ hw).isChain_image (isChain_of_trichotomous _)

omit [Fintype α] in
open Classical in
/-- For `T ⊆ [n - 1]`, the set of ranks of the ideals of `jordanHolderChain ω T w hw` is `T`. -/
theorem jordanHolderChain_image_posetRank (ω : α ≃ Fin n) {T : Finset ℕ}
    (hT : T ⊆ Icc 1 (n - 1)) (w : Equiv.Perm (Fin n)) (hw : Monotone (⇑w.symm ∘ ⇑ω)) :
    (jordanHolderChain ω T w hw).image posetRank = T := by
  rw [jordanHolderChain, image_image]
  conv_rhs => rw [← image_id (s := T)]
  refine image_congr fun t ht => ?_
  have := hT ht
  simp only [mem_Icc] at this
  exact posetRank_jordanHolderLowerSet (ω.trans w.symm) hw (by omega)

open Classical in
/-- The chain recovered from the permutation attached to a chain `c`, using the ranks of `c`, is
`c`. -/
theorem jordanHolderChain_perm (ω : α ≃ Fin n) (hω : IsNaturalLabeling ω)
    {c : Finset (LowerSet α)} (hc : IsChain (· ≤ ·) (c : Set (LowerSet α))) :
    jordanHolderChain ω (c.image posetRank) (jordanHolderPerm ω c)
      ((mem_filter.1 (jordanHolderPerm_mem ω hω c)).2) = c := by
  rw [jordanHolderChain, image_image]
  conv_rhs => rw [← image_id (s := c)]
  refine image_congr fun I hI => ?_
  ext x
  simp only [Function.comp_apply, id_eq, mem_jordanHolderLowerSet, SetLike.mem_coe,
    jordanHolderPerm_symm_apply, posetRank_lowerSet_eq_card]
  exact (mem_iff_jordanHolderSigma_lt ω hc hI x).symm

open Classical in
/-- If `D(w) ⊆ T`, the permutation attached to `jordanHolderChain ω T w hw` is `w`. -/
theorem jordanHolderPerm_chain (ω : α ≃ Fin n) {T : Finset ℕ} (w : Equiv.Perm (Fin n))
    (hw : Monotone (⇑w.symm ∘ ⇑ω)) (hD : descentSet ⇑w ⊆ T) :
    jordanHolderPerm ω (jordanHolderChain ω T w hw) = w := by
  set c := jordanHolderChain ω T w hw
  have hσ : jordanHolderSigma ω c = ω.trans w.symm := by
    refine rankEquivOfInjective_eq _ _ _ _ fun x y hxy => ?_
    simp only [Equiv.trans_apply] at hxy
    have hsub : ({I ∈ c | y ∉ I} : Finset (LowerSet α)) ⊆ {I ∈ c | x ∉ I} := by
      intro I hI
      simp only [mem_filter] at hI ⊢
      refine ⟨hI.1, ?_⟩
      obtain ⟨t, _, rfl⟩ := mem_image.1 hI.1
      have := hI.2
      simp only [mem_jordanHolderLowerSet, Function.comp_apply, not_lt] at this ⊢
      exact this.trans (Fin.le_iff_val_le_val.1 hxy.le)
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases (card_le_card hsub).lt_or_eq with h | h
    · exact Or.inl h
    refine Or.inr ⟨h, ?_⟩
    have heq := eq_of_subset_of_card_le hsub h.ge
    have hno : ∀ k : ℕ, (w.symm (ω y) : ℕ) < k → k ≤ w.symm (ω x) → k ∉ descentSet ⇑w := by
      intro k hk1 hk2 hkD
      have hkI : jordanHolderLowerSet (⇑w.symm ∘ ⇑ω) hw k ∈ ({I ∈ c | x ∉ I} : Finset _) := by
        simp only [mem_filter, mem_jordanHolderLowerSet, Function.comp_apply, not_lt]
        exact ⟨mem_image.2 ⟨k, hD hkD, rfl⟩, hk2⟩
      rw [← heq] at hkI
      simp only [mem_filter, mem_jordanHolderLowerSet, Function.comp_apply, not_lt] at hkI
      omega
    simpa using lt_of_forall_notMem_descentSet w hxy hno
  rw [jordanHolderPerm, hσ]
  ext i
  simp

open Classical in
/-- The chains of `J(P)` with rank set `T ⊆ [n - 1]` are in bijection with the permutations
`w ∈ L(P, ω)` with `D(w) ⊆ T`, for a natural labeling `ω`. -/
theorem card_chains_lowerSet_eq_card_jordanHolderSet (ω : α ≃ Fin n) (hω : IsNaturalLabeling ω)
    {T : Finset ℕ} (hT : T ⊆ Icc 1 (n - 1)) :
    #{c : Finset (LowerSet α) | IsChain (· ≤ ·) (c : Set (LowerSet α)) ∧ c.image posetRank = T} =
      #((jordanHolderSet ω).filter fun w : Equiv.Perm (Fin n) => descentSet ⇑w ⊆ T) := by
  refine (card_bij' (fun w hw => jordanHolderChain ω T w
      ((mem_filter.1 (mem_filter.1 hw).1).2))
    (fun c _ => jordanHolderPerm ω c) (fun w hw => ?_) (fun c hc => ?_)
    (fun w hw => ?_) (fun c hc => ?_)).symm
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨jordanHolderChain_isChain ω T w _, jordanHolderChain_image_posetRank ω hT w _⟩
  · simp only [mem_filter, mem_univ, true_and] at hc
    refine mem_filter.2 ⟨jordanHolderPerm_mem ω hω c, ?_⟩
    rw [← hc.2]
    exact jordanHolderPerm_descentSet_subset ω hc.1
  · exact jordanHolderPerm_chain ω w _ (mem_filter.1 hw).2
  · simp only [mem_filter, mem_univ, true_and] at hc
    obtain ⟨hc1, rfl⟩ := hc
    exact jordanHolderChain_perm ω hω hc1

end Chains

end EnumerativeCombinatorics
