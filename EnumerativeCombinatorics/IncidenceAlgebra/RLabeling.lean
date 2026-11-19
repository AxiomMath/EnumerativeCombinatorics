/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.CompatibleFunction
public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.IncidenceAlgebra.RankSelection
public import EnumerativeCombinatorics.Poset.Graded

/-!
# R-labelings

Results of Section 3.14 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 338-339: the flag
`h`-vector `β_P(S)` of a graded poset with an R-labeling `λ` counts the maximal chains whose label
word has descent set `S` (Theorem 3.14.2), and the lattice `J(P)` of order ideals of a finite
poset, labelled by a natural labeling of `P`, is an R-poset (Example 3.14.3).

Maximal chains `0̂ = t₀ ⋖ t₁ ⋖ ⋯ ⋖ t_n = 1̂` of a poset graded of rank `n` are functions
`m : Fin (n + 1) → α`; their label word `λ(m)` is `i ↦ λ(m i, m (i + 1))` on `Fin n`, and its
descent set is Chapter 1's `descentSet` (1-based positions, as in the book).

## Main results

* `existsUnique_maxChain_descentSet_subset`: every chain of `P` with rank set `S ⊆ [n - 1]` lies
  on a unique maximal chain `m` with `D(λ(m)) ⊆ S`.
* `flagH_eq_card_descentSet_labels`: Theorem 3.14.2.
* `isRLabeling_lowerSetLabel`: Example 3.14.3; `isRPoset_lowerSet`: `J(P)` is an R-poset.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section RLabelings

variable {α : Type*} [PartialOrder α]

/-! Saturated chains are handled as functions `g : ℕ → α` read on an index range `[a, b]`; the
list form of `IsRLabeling` is reached through the segment `(List.range (k + 1)).map (g (a + ·))`.
-/

omit [PartialOrder α] in
/-- The label word of a list has length one less than the list. -/
theorem length_labelWord (lab : α → α → ℤ) (l : List α) :
    (labelWord lab l).length = l.length - 1 := by
  simp [labelWord]

omit [PartialOrder α] in
/-- The `i`-th entry of the label word of `l` is the label `lab l[i] l[i + 1]`. -/
theorem getElem_labelWord (lab : α → α → ℤ) (l : List α) (i : ℕ)
    (h : i < (labelWord lab l).length) :
    (labelWord lab l)[i] = lab (l[i]'(by simp [labelWord] at h; omega))
      (l[i + 1]'(by simp [labelWord] at h; omega)) := by
  simp [labelWord, List.getElem_zipWith, List.getElem_tail]

/-- The list properties of `IsRLabeling` for the segment of `f` on `[a, a + k]`. -/
theorem rLab_segment_props (lab : α → α → ℤ) (f : ℕ → α) (a k : ℕ) :
    ((List.range (k + 1)).map fun i => f (a + i)).head? = some (f a) ∧
    ((List.range (k + 1)).map fun i => f (a + i)).getLast? = some (f (a + k)) ∧
    (((List.range (k + 1)).map fun i => f (a + i)).IsChain (· ⋖ ·) ↔
      ∀ i < k, f (a + i) ⋖ f (a + i + 1)) ∧
    ((labelWord lab ((List.range (k + 1)).map fun i => f (a + i))).IsChain (· ≤ ·) ↔
      ∀ i, i + 2 ≤ k →
        lab (f (a + i)) (f (a + i + 1)) ≤ lab (f (a + i + 1)) (f (a + i + 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [List.head?_eq_getElem?]
  · simp [List.getLast?_eq_getElem?]
  · rw [List.isChain_map, List.isChain_range_succ]
    simp [add_assoc]
  · rw [List.isChain_iff_getElem]
    simp only [length_labelWord, getElem_labelWord, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range]
    constructor <;> exact fun h i hi => by simpa [add_assoc] using h i (by omega)

/-- Along a chain of covers on `[a, b]`, `g a ≤ g i`. -/
theorem rLab_le_of_covBy_path {g : ℕ → α} {a b : ℕ}
    (hg : ∀ i, a ≤ i → i < b → g i ⋖ g (i + 1)) {i : ℕ} (hai : a ≤ i) (hib : i ≤ b) :
    g a ≤ g i := by
  induction i, hai using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih => exact (ih (by omega)).trans (hg k hak (by omega)).le

/-- In a graded poset, the rank rises by one at each step of a chain of covers. -/
theorem rLab_posetRank_of_covBy_path (hP : IsGraded α) {g : ℕ → α} {a b : ℕ}
    (hg : ∀ i, a ≤ i → i < b → g i ⋖ g (i + 1)) {i : ℕ} (hai : a ≤ i) (hib : i ≤ b) :
    posetRank (g i) = posetRank (g a) + (i - a) := by
  induction i, hai using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [hP.posetRank_covBy (hg k hak (by omega)), ih (by omega)]
    omega

/-- Uniqueness of the increasing saturated chain, for functions on an index range `[a, b]`. -/
theorem rLab_eq_of_increasing_path {lab : α → α → ℤ} (hlab : IsRLabeling lab) {f g : ℕ → α}
    {a b : ℕ} (hfa : f a = g a) (hfb : f b = g b)
    (hf : ∀ i, a ≤ i → i < b → f i ⋖ f (i + 1)) (hg : ∀ i, a ≤ i → i < b → g i ⋖ g (i + 1))
    (hf' : ∀ i, a ≤ i → i + 2 ≤ b → lab (f i) (f (i + 1)) ≤ lab (f (i + 1)) (f (i + 2)))
    (hg' : ∀ i, a ≤ i → i + 2 ≤ b → lab (g i) (g (i + 1)) ≤ lab (g (i + 1)) (g (i + 2)))
    {i : ℕ} (hai : a ≤ i) (hib : i ≤ b) : f i = g i := by
  have key : ∀ h : ℕ → α, (∀ i, a ≤ i → i < b → h i ⋖ h (i + 1)) →
      (∀ i, a ≤ i → i + 2 ≤ b → lab (h i) (h (i + 1)) ≤ lab (h (i + 1)) (h (i + 2))) →
      ((List.range (b - a + 1)).map fun i => h (a + i)).head? = some (h a) ∧
      ((List.range (b - a + 1)).map fun i => h (a + i)).getLast? = some (h b) ∧
      ((List.range (b - a + 1)).map fun i => h (a + i)).IsChain (· ⋖ ·) ∧
      (labelWord lab ((List.range (b - a + 1)).map fun i => h (a + i))).IsChain (· ≤ ·) := by
    intro h hc hi
    obtain ⟨h1, h2, h3, h4⟩ := rLab_segment_props lab h a (b - a)
    refine ⟨h1, by rwa [show a + (b - a) = b by omega] at h2, h3.2 fun j hj => ?_,
      h4.2 fun j hj => ?_⟩
    · exact hc (a + j) (by omega) (by omega)
    · simpa [add_assoc] using hi (a + j) (by omega) (by omega)
  obtain ⟨l, -, hl⟩ := hlab (f a) (f b) (rLab_le_of_covBy_path hf (hai.trans hib) le_rfl)
  have e1 := hl _ (key f hf hf')
  have e2 := hl _ (by rw [hfa, hfb]; exact key g hg hg')
  have := congrArg (fun l : List α => l[i - a]?) (e1.trans e2.symm)
  simp only [List.getElem?_map, List.getElem?_range (show i - a < b - a + 1 by omega),
    Option.map_some, Option.some.injEq] at this
  rwa [show a + (i - a) = i by omega] at this

/-- Existence of the increasing saturated chain from `s` to `t ≥ s`, placed on the index range
`[a, a + (ρ(t) - ρ(s))]`. -/
theorem rLab_exists_increasing_path (hP : IsGraded α) {lab : α → α → ℤ} (hlab : IsRLabeling lab)
    {s t : α} (hst : s ≤ t) (a : ℕ) :
    ∃ f : ℕ → α, f a = s ∧ f (a + (posetRank t - posetRank s)) = t ∧
      (∀ i, a ≤ i → i < a + (posetRank t - posetRank s) → f i ⋖ f (i + 1)) ∧
      (∀ i, a ≤ i → i + 2 ≤ a + (posetRank t - posetRank s) →
        lab (f i) (f (i + 1)) ≤ lab (f (i + 1)) (f (i + 2))) := by
  obtain ⟨l, ⟨hh, hlast, hc, hw⟩, -⟩ := hlab s t hst
  have hlen : 0 < l.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hh)
  have h0 : l[0] = s := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hh
    exact Option.some.inj hh
  have hL : l[l.length - 1] = t := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  rw [List.isChain_iff_getElem] at hc hw
  simp only [length_labelWord, getElem_labelWord] at hw
  have hrk : ∀ j (hj : j < l.length), posetRank l[j] = posetRank s + j := by
    intro j
    induction j with
    | zero => intro _; simp [h0]
    | succ j ih =>
      intro hj
      rw [hP.posetRank_covBy (hc j hj), ih (by omega)]
      omega
  have hd : posetRank t - posetRank s = l.length - 1 := by
    rw [← hL, hrk _ (by omega)]
    omega
  have hget : ∀ i (h : i - a < l.length), l.getD (i - a) s = l[i - a] := fun i h =>
    List.getD_eq_getElem _ _ h
  refine ⟨fun i => l.getD (i - a) s, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.sub_self]
    rw [List.getD_eq_getElem _ _ hlen, h0]
  · simp only
    rw [hget _ (by omega)]
    simp only [hd, show a + (l.length - 1) - a = l.length - 1 by omega, hL]
  · intro i hai hi
    simp only
    rw [hget _ (by omega), hget _ (by omega)]
    simpa [show i + 1 - a = i - a + 1 by omega] using hc (i - a) (by omega)
  · intro i hai hi
    simp only
    rw [hget _ (by omega), hget _ (by omega), hget _ (by omega)]
    simpa [show i + 1 - a = i - a + 1 by omega, show i + 2 - a = i - a + 1 + 1 by omega]
      using hw (i - a) (by omega)

/-- A saturated chain `g` from `0̂` to `x` on `[0, ρ(x)]` through `c`, whose descents lie at ranks
of elements of `c`. -/
private abbrev RLabPath [OrderBot α] (lab : α → α → ℤ) (c : Finset α) (x : α) (g : ℕ → α) :
    Prop :=
  g 0 = ⊥ ∧ g (posetRank x) = x ∧ (∀ i < posetRank x, g i ⋖ g (i + 1)) ∧
    (∀ y ∈ c, g (posetRank y) = y) ∧ (∀ i, i + 2 ≤ posetRank x →
      lab (g (i + 1)) (g (i + 2)) < lab (g i) (g (i + 1)) → i + 1 ∈ c.image posetRank)

/-- Gluing a path `g₁` to `t` with an increasing path `f` from `t` to `x` gives a path to `x`. -/
private theorem rLabPath_glue [DecidableEq α] [OrderBot α] (hP : IsGraded α) {lab : α → α → ℤ}
    {t x : α} {s : Finset α} (hmax : ∀ y ∈ s, posetRank y ≤ posetRank t) (htx : t ≤ x)
    {g₁ f : ℕ → α} (hg₁ : RLabPath lab s t g₁) (hft : f (posetRank t) = t)
    (hfx : f (posetRank x) = x) (hfc : ∀ i, posetRank t ≤ i → i < posetRank x → f i ⋖ f (i + 1))
    (hfi : ∀ i, posetRank t ≤ i → i + 2 ≤ posetRank x →
      lab (f i) (f (i + 1)) ≤ lab (f (i + 1)) (f (i + 2))) :
    RLabPath lab (insert t s) x fun i => if i ≤ posetRank t then g₁ i else f i := by
  obtain ⟨hg₁0, hg₁t, hg₁c, hg₁s, hg₁d⟩ := hg₁
  have hrtx : posetRank t ≤ posetRank x := hP.posetRank_strictMono.monotone htx
  set r := posetRank t
  set b := posetRank x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hg₁0]
  · change (if b ≤ r then g₁ b else f b) = x
    by_cases h : b ≤ r
    · have hb : b = r := le_antisymm h hrtx
      have : t = x := by
        by_contra hne
        exact absurd (hP.posetRank_strictMono (lt_of_le_of_ne htx hne)) (by omega)
      simp [hb, hg₁t, this]
    · simp [h, hfx]
  · intro i hi
    by_cases h : i + 1 ≤ r
    · simp only [h, show i ≤ r by omega, if_true]
      exact hg₁c i (by omega)
    · by_cases h' : i ≤ r
      · have hi' : i = r := by omega
        simp only [h', h, if_true, if_false]
        rw [hi', hg₁t, ← hft]
        exact hfc r le_rfl (by omega)
      · simp only [h', h, if_false]
        exact hfc i (by omega) hi
  · intro y hy
    rw [Finset.mem_insert] at hy
    rcases hy with hy | hy
    · rw [hy]
      change (if r ≤ r then g₁ r else f r) = t
      simp [hg₁t]
    · simp [hmax y hy, hg₁s y hy]
  · intro i hi hd
    by_cases h : i + 2 ≤ r
    · simp only [h, show i ≤ r by omega, show i + 1 ≤ r by omega, if_true] at hd
      obtain ⟨y, hy, hyi⟩ := Finset.mem_image.1 (hg₁d i h hd)
      exact Finset.mem_image.2 ⟨y, Finset.mem_insert_of_mem hy, hyi⟩
    · by_cases h' : r ≤ i
      · have e : ∀ j, r ≤ j → (if j ≤ r then g₁ j else f j) = f j := by
          intro j hj
          split_ifs with hjr
          · rw [show j = r by omega, hg₁t, hft]
          · rfl
        simp only at hd
        rw [e i h', e (i + 1) (by omega), e (i + 2) (by omega)] at hd
        exact absurd (hfi i h' hi) (not_le.2 hd)
      · rw [show i + 1 = r by omega]
        exact Finset.mem_image.2 ⟨t, by simp, rfl⟩

/-- Uniqueness of the glued path of `rLabPath_glue`. -/
private theorem rLabPath_glue_unique [DecidableEq α] [OrderBot α] {lab : α → α → ℤ}
    (hlab : IsRLabeling lab) {t x : α} {s : Finset α}
    (hmax : ∀ y ∈ s, posetRank y ≤ posetRank t) (hrtx : posetRank t ≤ posetRank x)
    {g₁ f : ℕ → α} (hft : f (posetRank t) = t) (hfx : f (posetRank x) = x)
    (hfc : ∀ i, posetRank t ≤ i → i < posetRank x → f i ⋖ f (i + 1))
    (hfi : ∀ i, posetRank t ≤ i → i + 2 ≤ posetRank x →
      lab (f i) (f (i + 1)) ≤ lab (f (i + 1)) (f (i + 2)))
    (hu₁ : ∀ g' : ℕ → α, RLabPath lab s t g' → ∀ i ≤ posetRank t, g' i = g₁ i) {g' : ℕ → α}
    (hg' : RLabPath lab (insert t s) x g') {i : ℕ} (hi : i ≤ posetRank x) :
    g' i = if i ≤ posetRank t then g₁ i else f i := by
  obtain ⟨hg0, hgx, hgc, hgs, hgd⟩ := hg'
  set r := posetRank t
  set b := posetRank x
  have hgt : g' r = t := hgs t (by simp)
  have hlow := hu₁ g' ⟨hg0, hgt, fun i hi => hgc i (by omega),
    fun y hy => hgs y (by simp [hy]), fun i hi hd => ?_⟩
  · by_cases h : i ≤ r
    · simp only [h, if_true]
      exact hlow i h
    · simp only [h, if_false]
      refine rLab_eq_of_increasing_path hlab (a := r) (b := b) (hgt.trans hft.symm)
        (hgx.trans hfx.symm) (fun i _ hi => hgc i hi) hfc (fun j hj hjb => ?_) hfi
        (by omega) hi
      by_contra hne
      obtain ⟨y, hy, hyk⟩ := Finset.mem_image.1 (hgd j hjb (not_le.1 hne))
      have : posetRank y ≤ posetRank t := by
        rcases Finset.mem_insert.1 hy with rfl | hy
        exacts [le_rfl, hmax y hy]
      omega
  · obtain ⟨y, hy, hyi⟩ := Finset.mem_image.1 (hgd i (by omega) hd)
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · omega
    · exact Finset.mem_image.2 ⟨y, hy, hyi⟩

/-- The general form of the claim in the proof of Theorem 3.14.2, for chains `c` below a fixed
element `x`: there is a saturated chain `g` from `0̂` to `x` (on the index range `[0, ρ(x)]`)
through `c` whose descents lie at ranks of elements of `c`, and it is unique on `[0, ρ(x)]`. -/
theorem rLab_existsUnique_path [OrderBot α] (hP : IsGraded α) {lab : α → α → ℤ}
    (hlab : IsRLabeling lab) (c : Finset α) :
    IsChain (· ≤ ·) (c : Set α) → ∀ x : α, (∀ y ∈ c, y ≤ x) →
    ∃ g : ℕ → α, (g 0 = ⊥ ∧ g (posetRank x) = x ∧ (∀ i < posetRank x, g i ⋖ g (i + 1)) ∧
      (∀ y ∈ c, g (posetRank y) = y) ∧ (∀ i, i + 2 ≤ posetRank x →
        lab (g (i + 1)) (g (i + 2)) < lab (g i) (g (i + 1)) → i + 1 ∈ c.image posetRank)) ∧
      ∀ g' : ℕ → α, (g' 0 = ⊥ ∧ g' (posetRank x) = x ∧ (∀ i < posetRank x, g' i ⋖ g' (i + 1)) ∧
        (∀ y ∈ c, g' (posetRank y) = y) ∧ (∀ i, i + 2 ≤ posetRank x →
          lab (g' (i + 1)) (g' (i + 2)) < lab (g' i) (g' (i + 1)) →
            i + 1 ∈ c.image posetRank)) → ∀ i ≤ posetRank x, g' i = g i := by
  classical
  have hbot : posetRank (⊥ : α) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  refine Finset.induction_on_max_value posetRank c ?_ ?_
  · intro _ x _
    obtain ⟨f, hf0, hfx, hfc, hfi⟩ := rLab_exists_increasing_path hP hlab (bot_le (a := x)) 0
    simp only [hbot, Nat.sub_zero, zero_add] at hf0 hfx hfc hfi
    refine ⟨f, ⟨hf0, hfx, fun i hi => hfc i (Nat.zero_le _) hi, by simp,
      fun i hi hlt => absurd (hfi i (Nat.zero_le _) hi) (not_le.2 hlt)⟩, ?_⟩
    rintro g' ⟨hg0, hgx, hgc, -, hgd⟩ i hi
    refine rLab_eq_of_increasing_path hlab (a := 0) (b := posetRank x) (hg0.trans hf0.symm)
      (hgx.trans hfx.symm) (fun i _ hi => hgc i hi) (fun i _ hi => hfc i (Nat.zero_le _) hi)
      (fun i _ hi => ?_) hfi (Nat.zero_le _) hi
    by_contra h
    simpa using hgd i hi (not_le.1 h)
  · intro t s hts hmax ih hc x hcx
    have hcs : IsChain (· ≤ ·) (s : Set α) := hc.mono (by simp)
    have hlt : ∀ y ∈ s, y < t := by
      intro y hy
      have hne : y ≠ t := fun h => hts (h ▸ hy)
      rcases hc.total (Finset.mem_coe.2 (Finset.mem_insert_of_mem hy))
        (Finset.mem_coe.2 (Finset.mem_insert_self t s)) with h | h
      · exact lt_of_le_of_ne h hne
      · exact absurd (hP.posetRank_strictMono (lt_of_le_of_ne h hne.symm)) (not_lt.2 (hmax y hy))
    have htx : t ≤ x := hcx t (by simp)
    have hrtx : posetRank t ≤ posetRank x := hP.posetRank_strictMono.monotone htx
    obtain ⟨g₁, hg₁, hu₁⟩ := ih hcs t fun y hy => (hlt y hy).le
    obtain ⟨f, hft, hfx, hfc, hfi⟩ := rLab_exists_increasing_path hP hlab htx (posetRank t)
    rw [show posetRank t + (posetRank x - posetRank t) = posetRank x by omega] at hfx hfc hfi
    exact ⟨fun i => if i ≤ posetRank t then g₁ i else f i,
      rLabPath_glue hP hmax htx hg₁ hft hfx hfc hfi,
      fun g' hg' i hi => rLabPath_glue_unique hlab hmax hrtx hft hfx hfc hfi hu₁ hg' hi⟩

/-- Every `m : Fin (n + 1) → α` extends to some `g : ℕ → α`, which preserves a chain of covers. -/
theorem exists_nat_extension_of_fin {n : ℕ} (m : Fin (n + 1) → α) :
    ∃ g : ℕ → α, (∀ i : Fin (n + 1), g i = m i) ∧
      ((∀ i : Fin n, m i.castSucc ⋖ m i.succ) → ∀ i < n, g i ⋖ g (i + 1)) := by
  refine ⟨fun i => if h : i < n + 1 then m ⟨i, h⟩ else m 0, fun i => dif_pos i.isLt,
    fun hm i hi => ?_⟩
  simpa [show i < n + 1 by omega, hi] using hm ⟨i, hi⟩

/-- Along a chain of covers `⊥ = m 0 ⋖ m 1 ⋖ ⋯ ⋖ m n` in a graded poset, `ρ(m j) = j`. -/
theorem posetRank_apply_of_covBy_of_eq_bot [OrderBot α] (hG : IsGraded α) {n : ℕ}
    {m : Fin (n + 1) → α} (hm0 : m 0 = ⊥) (hmc : ∀ i : Fin n, m i.castSucc ⋖ m i.succ)
    (j : Fin (n + 1)) : posetRank (m j) = j := by
  obtain ⟨g', hg'm, hg'c⟩ := exists_nat_extension_of_fin m
  rw [← hg'm j, rLab_posetRank_of_covBy_path hG (a := 0) (b := n)
    (fun i _ hi => hg'c hmc i hi) (Nat.zero_le _) (by omega)]
  have e0 : g' 0 = ⊥ := (hg'm 0).trans hm0
  simp [e0, posetRank_eq_zero_of_isMin isMin_bot]

/-- The elements of a chain of covers `⊥ = m 0 ⋖ ⋯ ⋖ m n` at the indices in `T` form a chain
with rank set `T`. -/
theorem isChain_image_maxChain_and_image_posetRank [DecidableEq α] [OrderBot α]
    (hG : IsGraded α) {n : ℕ} {T : Finset ℕ} (hTn : ∀ k ∈ T, k < n + 1) {m : Fin (n + 1) → α}
    (h0 : m 0 = ⊥) (h2 : ∀ i : Fin n, m i.castSucc ⋖ m i.succ) :
    IsChain (· ≤ ·)
      (((univ.filter fun i : Fin (n + 1) => (i : ℕ) ∈ T).image m : Finset α) : Set α) ∧
    ((univ.filter fun i : Fin (n + 1) => (i : ℕ) ∈ T).image m).image posetRank = T := by
  have hmono : Monotone m := Fin.monotone_iff_le_succ.2 fun i => (h2 i).le
  refine ⟨?_, ?_⟩
  · rw [coe_image]
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ -
    exact (le_total i j).imp (hmono ·) (hmono ·)
  · ext k
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      rwa [posetRank_apply_of_covBy_of_eq_bot hG h0 h2]
    · intro hk
      exact ⟨_, ⟨⟨k, hTn k hk⟩, hk, rfl⟩, by rw [posetRank_apply_of_covBy_of_eq_bot hG h0 h2]⟩

open Classical in
/-- The claim in the proof of Theorem 3.14.2: if `P` is graded of rank `n` with an R-labeling `λ`
and `S ⊆ [n - 1]`, every chain `c` of `P` whose rank set is `S` is contained in a unique maximal
chain `m : 0̂ = t₀ ⋖ ⋯ ⋖ t_n = 1̂` whose label word has `D(λ(m)) ⊆ S`. -/
@[enumerative_combinatorics "lem_3_14_p338_unique_extension"]
theorem existsUnique_maxChain_descentSet_subset [Finite α] [BoundedOrder α] {n : ℕ}
    (hP : IsGradedOfRank α n) {lab : α → α → ℤ} (hlab : IsRLabeling lab) {S : Finset ℕ}
    (hS : S ⊆ Icc 1 (n - 1)) {c : Finset α} (hc : IsChain (· ≤ ·) (c : Set α))
    (hcS : c.image posetRank = S) :
    ∃! m : Fin (n + 1) → α, m 0 = ⊥ ∧ m (Fin.last n) = ⊤ ∧
      (∀ i : Fin n, m i.castSucc ⋖ m i.succ) ∧ (∀ x ∈ c, x ∈ Set.range m) ∧
      descentSet (fun i : Fin n => lab (m i.castSucc) (m i.succ)) ⊆ S := by
  obtain ⟨-, hG, hmaxr⟩ := isGradedOfRank_iff.1 hP
  have htop : posetRank (⊤ : α) = n := hmaxr ⊤ isMax_top
  obtain ⟨g, ⟨hg0, hgn, hgc, hgs, hgd⟩, hu⟩ :=
    rLab_existsUnique_path hG hlab c hc ⊤ fun y _ => le_top
  rw [htop] at hgn hgc hgd hu
  have hcn : ∀ y ∈ c, posetRank y ≤ n := fun y hy =>
    (mem_Icc.1 (hS (hcS ▸ mem_image_of_mem posetRank hy))).2.trans (Nat.sub_le n 1)
  refine ⟨fun i => g i, ⟨hg0, hgn, fun i => hgc i i.isLt,
    fun y hy => ⟨⟨posetRank y, Nat.lt_succ_of_le (hcn y hy)⟩, hgs y hy⟩, ?_⟩, ?_⟩
  · intro k hk
    obtain ⟨⟨i, hi⟩, ⟨j, hj'⟩, hj, hlt, rfl⟩ := (mem_descentSet_iff _).1 hk
    simp only at hj
    subst hj
    rw [← hcS]
    exact hgd i (by omega) (by simpa using hlt)
  · rintro m ⟨hm0, hmn, hmc, hmr, hmd⟩
    obtain ⟨g', hg'm, hg'c⟩ := exists_nat_extension_of_fin m
    have hg'c' := hg'c hmc
    have e0 : g' 0 = ⊥ := (hg'm 0).trans hm0
    have en : g' n = ⊤ := (hg'm (Fin.last n)).trans hmn
    funext i
    rw [← hg'm i]
    refine hu g' ⟨e0, en, hg'c',
      fun y hy => ?_, fun i hi hlt => ?_⟩ i (by omega)
    · obtain ⟨j, rfl⟩ := hmr y hy
      rw [posetRank_apply_of_covBy_of_eq_bot hG hm0 hmc j, hg'm j]
    · rw [hcS]
      apply hmd
      refine (succ_mem_descentSet_iff _ (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) rfl).2 ?_
      simp only [Fin.castSucc_mk, Fin.succ_mk]
      rwa [← hg'm, ← hg'm, ← hg'm]

open Classical in
/-- For `T ⊆ [n - 1]`, `α_P(T)` is the number of maximal chains of `P` whose label word has
descent set contained in `T`. -/
theorem flagF_eq_card_maxChain_descentSet_subset [Fintype α] [BoundedOrder α] {n : ℕ}
    (hP : IsGradedOfRank α n) {lab : α → α → ℤ} (hlab : IsRLabeling lab) {T : Finset ℕ}
    (hT : T ⊆ Icc 1 (n - 1)) :
    flagF α T = #{m : Fin (n + 1) → α | m 0 = ⊥ ∧ m (Fin.last n) = ⊤ ∧
      (∀ i : Fin n, m i.castSucc ⋖ m i.succ) ∧
      descentSet (fun i : Fin n => lab (m i.castSucc) (m i.succ)) ⊆ T} := by
  obtain ⟨-, hG, -⟩ := isGradedOfRank_iff.1 hP
  have hTn : ∀ k ∈ T, k < n + 1 := fun k hk =>
    Nat.lt_succ_of_le ((mem_Icc.1 (hT hk)).2.trans (Nat.sub_le n 1))
  rw [flagF_eq_card_chains α hP fun k hk => mem_range.2 (hTn k hk)]
  have hthrough : ∀ m : Fin (n + 1) → α,
      ∀ x ∈ (univ.filter fun i : Fin (n + 1) => (i : ℕ) ∈ T).image m, x ∈ Set.range m := by
    intro m x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact ⟨i, rfl⟩
  symm
  refine card_bij (fun m _ => (univ.filter fun i : Fin (n + 1) => (i : ℕ) ∈ T).image m)
    (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ he => ?_) (fun c hc => ?_)
  · obtain ⟨h0, -, h2, -⟩ := (mem_filter.1 hm).2
    exact mem_filter.2 ⟨mem_univ _, isChain_image_maxChain_and_image_posetRank hG hTn h0 h2⟩
  · obtain ⟨h0, h1, h2, h3⟩ := (mem_filter.1 hm₁).2
    obtain ⟨h0', h1', h2', h3'⟩ := (mem_filter.1 hm₂).2
    obtain ⟨hch, him⟩ := isChain_image_maxChain_and_image_posetRank hG hTn h0 h2
    exact (existsUnique_maxChain_descentSet_subset hP hlab hT hch him).unique
      ⟨h0, h1, h2, hthrough m₁, h3⟩
      ⟨h0', h1', h2', fun x hx => hthrough m₂ x (he ▸ hx), h3'⟩
  · obtain ⟨hch, him⟩ := (mem_filter.1 hc).2
    obtain ⟨m, ⟨h0, h1, h2, h3, h4⟩, -⟩ :=
      existsUnique_maxChain_descentSet_subset hP hlab hT hch him
    have hrk := posetRank_apply_of_covBy_of_eq_bot hG h0 h2
    refine ⟨m, mem_filter.2 ⟨mem_univ _, h0, h1, h2, h4⟩, ?_⟩
    ext y
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [← him] at hi
      obtain ⟨y, hy, hyi⟩ := mem_image.1 hi
      obtain ⟨j, rfl⟩ := h3 y hy
      rw [hrk] at hyi
      rwa [← Fin.ext hyi]
    · intro hy
      obtain ⟨j, rfl⟩ := h3 y hy
      exact ⟨j, by rw [← him, ← hrk j]; exact mem_image_of_mem _ hy, rfl⟩

open Classical in
/-- Theorem 3.14.2: if `P` is graded of rank `n` with an R-labeling `λ` and `S ⊆ [n - 1]`, then
`β_P(S)` is the number of maximal chains `m : 0̂ = t₀ ⋖ t₁ ⋖ ⋯ ⋖ t_n = 1̂` of `P` whose label word
`λ(m) = (λ(t₀, t₁), …, λ(t_{n-1}, t_n))` has descent set `S`. -/
@[enumerative_combinatorics "thm_3_14_2"]
theorem flagH_eq_card_descentSet_labels [Fintype α] [BoundedOrder α] {n : ℕ}
    (hP : IsGradedOfRank α n) (lab : α → α → ℤ) (hlab : IsRLabeling lab) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 (n - 1)) :
    flagH α S = (#{m : Fin (n + 1) → α | m 0 = ⊥ ∧ m (Fin.last n) = ⊤ ∧
      (∀ i : Fin n, m i.castSucc ⋖ m i.succ) ∧
      descentSet (fun i : Fin n => lab (m i.castSucc) (m i.succ)) = S} : ℤ) := by
  refine (eq_flagH_of_flagF_eq_sum α (S := S) (fun U => (#{m : Fin (n + 1) → α | m 0 = ⊥ ∧
    m (Fin.last n) = ⊤ ∧ (∀ i : Fin n, m i.castSucc ⋖ m i.succ) ∧
    descentSet (fun i : Fin n => lab (m i.castSucc) (m i.succ)) = U} : ℤ))
    fun T hT => ?_).symm
  rw [flagF_eq_card_maxChain_descentSet_subset hP hlab (hT.trans hS),
    card_eq_sum_card_fiberwise (f := fun m : Fin (n + 1) → α =>
      descentSet (fun i : Fin n => lab (m i.castSucc) (m i.succ))) (t := T.powerset)
      (fun m hm => by simpa using (mem_filter.1 hm).2.2.2.2)]
  push_cast
  refine sum_congr rfl fun U hU => ?_
  rw [filter_filter]
  congr 2
  ext m
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h0, h1, h2, -⟩, h3⟩
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨h0, h1, h2, h3 ▸ mem_powerset.1 hU⟩, h3⟩

/-- If `t ∈ J` has the least label `ω(t)` among the elements of `J - I`, then `I ∪ {t}` is a
lower set, for a natural labeling `ω`. -/
theorem isLowerSet_insert_of_forall_le {p : ℕ} {ω : α ≃ Fin p} (hω : IsNaturalLabeling ω)
    {I J : LowerSet α} {t : α} (ht : t ∈ J) (hmin : ∀ x ∈ J, x ∉ I → ω t ≤ ω x) :
    IsLowerSet (insert t (I : Set α)) := by
  intro a b hba ha
  rcases ha with ha | ha
  · rw [ha] at hba
    by_cases hb : b ∈ I
    · exact Or.inr hb
    · left
      by_contra hne
      exact absurd (hmin b (J.lower hba ht) hb) (not_le.2 (hω (lt_of_le_of_ne hba hne)))
  · exact Or.inr (I.lower hba ha)

/-- If `J - I` is nonempty, it has an element of least label. -/
theorem exists_min_label_of_lt {p : ℕ} (ω : α ≃ Fin p) {I J : LowerSet α} (h : I < J) :
    ∃ t ∈ J, t ∉ I ∧ ∀ x ∈ J, x ∉ I → ω t ≤ ω x := by
  classical
  have : Fintype α := Fintype.ofEquiv _ ω.symm
  obtain ⟨x, hxJ, hxI⟩ := Set.exists_of_ssubset (LowerSet.coe_ssubset_coe.2 h)
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image ({x | x ∈ J ∧ x ∉ I} : Finset α) ω
    ⟨x, by simpa using ⟨hxJ, hxI⟩⟩
  simp only [mem_filter, mem_univ, true_and] at ht hmin
  exact ⟨t, ht.1, ht.2, fun x hx hx' => hmin x ⟨hx, hx'⟩⟩

/-- Adding an element `t ∉ I` to a lower set `I` gives a cover of `I` in `J(P)`. -/
theorem covBy_of_coe_eq_insert {I K : LowerSet α} {t : α} (ht : t ∉ I)
    (hK : (K : Set α) = insert t (I : Set α)) : I ⋖ K := by
  apply CovBy.of_image (OrderEmbedding.ofMapLEIff (fun s : LowerSet α => (s : Set α))
    fun _ _ => LowerSet.coe_subset_coe)
  change (I : Set α) ⋖ (K : Set α)
  rw [hK]
  exact Set.covBy_insert ht

/-- In `J(P)` (`P` finite), a cover `I ⋖ J` adds a single element: `J = I ∪ {t}`. -/
theorem lowerSetLabel_exists_coe_eq_insert {p : ℕ} {ω : α ≃ Fin p} (hω : IsNaturalLabeling ω)
    {I J : LowerSet α} (h : I ⋖ J) : ∃ t ∉ I, (J : Set α) = insert t (I : Set α) := by
  obtain ⟨t, htJ, htI, hmin⟩ := exists_min_label_of_lt ω h.lt
  let K : LowerSet α := ⟨insert t (I : Set α), isLowerSet_insert_of_forall_le hω htJ hmin⟩
  have hIK : I < K := LowerSet.coe_ssubset_coe.1 (Set.ssubset_insert htI)
  have hKJ : K ≤ J := by
    rintro x (rfl | hx)
    exacts [htJ, h.le hx]
  have hK := (h.eq_or_eq hIK.le hKJ).resolve_left hIK.ne'
  exact ⟨t, htI, by rw [← hK]; rfl⟩

/-- On a cover `J = I ∪ {t}`, the label is `λ(I, J) = ω(t)`. -/
theorem lowerSetLabel_eq_of_coe_eq_insert {p : ℕ} (ω : α ≃ Fin p) {I J : LowerSet α} {t : α}
    (ht : t ∉ I) (hJ : (J : Set α) = insert t (I : Set α)) :
    lowerSetLabel ω I J = ((ω t : ℕ) : ℤ) := by
  classical
  have key : ∀ j ∈ (univ : Finset (Fin p)), (ω.symm j ∈ J ∧ ω.symm j ∉ I) ↔ j = ω t := by
    intro j _
    have hm : ω.symm j ∈ J ↔ ω.symm j = t ∨ ω.symm j ∈ I := by
      rw [← SetLike.mem_coe, hJ]
      rfl
    rw [hm, Equiv.symm_apply_eq]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      exacts [h1, absurd h1 h2]
    · rintro rfl
      simp [ht]
  rw [lowerSetLabel, Finset.filter_congr key, Finset.sum_filter, Finset.sum_ite_eq']
  simp

/-- The first element of a chain of covers lies below the last one. -/
theorem head_le_of_isChain_covBy {β : Type*} [Preorder β] :
    ∀ (l : List β) (K J : β), (K :: l).getLast? = some J → (K :: l).IsChain (· ⋖ ·) → K ≤ J
  | [], K, J, h, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact h.le
  | L :: l, K, J, h, hc => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h
    exact hc.1.le.trans (head_le_of_isChain_covBy l L J h hc.2)

/-- The key step of Example 3.14.3: along a chain of covers `I ⋖ K ⋖ ⋯ ⋖ J` of `J(P)` with weakly
increasing labels, the first label `λ(I, K)` is at most `ω(u)` for every `u ∈ J - I`. -/
theorem lowerSetLabel_le_of_isChain {p : ℕ} {ω : α ≃ Fin p} (hω : IsNaturalLabeling ω) :
    ∀ (l : List (LowerSet α)) (I K J : LowerSet α), (I :: K :: l).getLast? = some J →
      (I :: K :: l).IsChain (· ⋖ ·) →
      (labelWord (lowerSetLabel ω) (I :: K :: l)).IsChain (· ≤ ·) →
      ∀ u ∈ J, u ∉ I → lowerSetLabel ω I K ≤ ((ω u : ℕ) : ℤ)
  | [], I, K, J, h, hc, _, u, hu, huI => by
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at h
    subst h
    obtain ⟨t, ht, hK⟩ := lowerSetLabel_exists_coe_eq_insert hω (List.isChain_cons_cons.1 hc).1
    rw [lowerSetLabel_eq_of_coe_eq_insert ω ht hK]
    have hu' : u ∈ (K : Set α) := hu
    rw [hK] at hu'
    rcases hu' with rfl | hu'
    exacts [le_rfl, absurd hu' huI]
  | L :: l, I, K, J, h, hc, hw, u, hu, huI => by
    rw [List.isChain_cons_cons] at hc
    have hw' : lowerSetLabel ω I K ≤ lowerSetLabel ω K L ∧
        (labelWord (lowerSetLabel ω) (K :: L :: l)).IsChain (· ≤ ·) :=
      List.isChain_cons_cons.1 hw
    rw [List.getLast?_cons_cons] at h
    obtain ⟨t, ht, hK⟩ := lowerSetLabel_exists_coe_eq_insert hω hc.1
    by_cases hut : u = t
    · subst hut
      rw [lowerSetLabel_eq_of_coe_eq_insert ω ht hK]
    · have huK : u ∉ K := by
        rw [← SetLike.mem_coe, hK]
        rintro (h | h)
        exacts [hut h, huI h]
      exact hw'.1.trans (lowerSetLabel_le_of_isChain hω l K L J h hc.2 hw'.2 u hu huK)

/-- Uniqueness in Example 3.14.3: at most one chain of covers from `I` to `J` in `J(P)` has
weakly increasing labels. -/
theorem lowerSetLabel_chain_unique {p : ℕ} {ω : α ≃ Fin p} (hω : IsNaturalLabeling ω)
    (J : LowerSet α) : ∀ (l₁ l₂ : List (LowerSet α)) (I : LowerSet α),
      (l₁.head? = some I ∧ l₁.getLast? = some J ∧ l₁.IsChain (· ⋖ ·) ∧
        (labelWord (lowerSetLabel ω) l₁).IsChain (· ≤ ·)) →
      (l₂.head? = some I ∧ l₂.getLast? = some J ∧ l₂.IsChain (· ⋖ ·) ∧
        (labelWord (lowerSetLabel ω) l₂).IsChain (· ≤ ·)) → l₁ = l₂
  | [], _, _, h₁, _ => by simp at h₁
  | _ :: _, [], _, _, h₂ => by simp at h₂
  | [a], [b], I, h₁, h₂ => by
    simp only [List.head?_cons, Option.some.injEq] at h₁ h₂
    rw [h₁.1, h₂.1]
  | [a], b :: K :: r, I, h₁, h₂ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h₁ h₂
    obtain ⟨rfl, rfl, -⟩ := h₁
    obtain ⟨rfl, hl, hc, -⟩ := h₂
    rw [List.getLast?_cons_cons] at hl
    rw [List.isChain_cons_cons] at hc
    exact absurd (hc.1.lt.trans_le (head_le_of_isChain_covBy r K _ hl hc.2)) (lt_irrefl _)
  | b :: K :: r, [a], I, h₁, h₂ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h₁ h₂
    obtain ⟨rfl, rfl, -⟩ := h₂
    obtain ⟨rfl, hl, hc, -⟩ := h₁
    rw [List.getLast?_cons_cons] at hl
    rw [List.isChain_cons_cons] at hc
    exact absurd (hc.1.lt.trans_le (head_le_of_isChain_covBy r K _ hl hc.2)) (lt_irrefl _)
  | a :: K :: r, b :: K' :: r', I, h₁, h₂ => by
    obtain ⟨ha, hl₁, hc₁, hw₁⟩ := h₁
    obtain ⟨hb, hl₂, hc₂, hw₂⟩ := h₂
    simp only [List.head?_cons, Option.some.injEq] at ha hb
    subst ha hb
    have hl₁' := hl₁
    have hl₂' := hl₂
    rw [List.getLast?_cons_cons] at hl₁' hl₂'
    have hc₁' := List.isChain_cons_cons.1 hc₁
    have hc₂' := List.isChain_cons_cons.1 hc₂
    obtain ⟨t, ht, hK⟩ := lowerSetLabel_exists_coe_eq_insert hω hc₁'.1
    obtain ⟨t', ht', hK'⟩ := lowerSetLabel_exists_coe_eq_insert hω hc₂'.1
    have htJ : t ∈ J := head_le_of_isChain_covBy r K J hl₁' hc₁'.2
      (show t ∈ (K : Set α) by rw [hK]; exact Or.inl rfl)
    have ht'J : t' ∈ J := head_le_of_isChain_covBy r' K' J hl₂' hc₂'.2
      (show t' ∈ (K' : Set α) by rw [hK']; exact Or.inl rfl)
    have h1 := lowerSetLabel_le_of_isChain hω r b K J hl₁ hc₁ hw₁ t' ht'J ht'
    have h2 := lowerSetLabel_le_of_isChain hω r' b K' J hl₂ hc₂ hw₂ t htJ ht
    rw [lowerSetLabel_eq_of_coe_eq_insert ω ht hK] at h1
    rw [lowerSetLabel_eq_of_coe_eq_insert ω ht' hK'] at h2
    have htt : t = t' := ω.injective (Fin.ext (by omega))
    subst htt
    have hKK : K = K' := SetLike.coe_injective (hK.trans hK'.symm)
    subst hKK
    congr 1
    exact lowerSetLabel_chain_unique hω J (K :: r) (K :: r') K ⟨rfl, hl₁', hc₁'.2, hw₁.tail⟩
      ⟨rfl, hl₂', hc₂'.2, hw₂.tail⟩

/-- Existence in Example 3.14.3: adding the elements of `J - I` in increasing order of their
labels gives a chain of covers from `I` to `J` with weakly increasing labels. -/
theorem lowerSetLabel_exists_chain {p : ℕ} {ω : α ≃ Fin p} (hω : IsNaturalLabeling ω)
    (J : LowerSet α) (n : ℕ) : ∀ I : LowerSet α, I ≤ J → ((J : Set α) \ I).ncard = n →
      ∃ l : List (LowerSet α), l.head? = some I ∧ l.getLast? = some J ∧
        l.IsChain (· ⋖ ·) ∧ (labelWord (lowerSetLabel ω) l).IsChain (· ≤ ·) := by
  have : Finite α := Finite.of_equiv _ ω.symm
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I hIJ hn
  rcases hIJ.eq_or_lt with rfl | hlt
  · exact ⟨[I], rfl, rfl, List.isChain_singleton _, by simp [labelWord]⟩
  obtain ⟨t, htJ, htI, hmin⟩ := exists_min_label_of_lt ω hlt
  let K : LowerSet α := ⟨insert t (I : Set α), isLowerSet_insert_of_forall_le hω htJ hmin⟩
  have hKJ : K ≤ J := by
    rintro x (rfl | hx)
    exacts [htJ, hlt.le hx]
  have hlt' : ((J : Set α) \ K).ncard < n := by
    rw [← hn]
    exact Set.ncard_lt_ncard ⟨Set.sdiff_subset_sdiff_right (Set.subset_insert _ _),
      fun hs => (hs ⟨htJ, htI⟩).2 (Or.inl rfl)⟩
  obtain ⟨l, hl0, hl1, hl2, hl3⟩ := ih _ hlt' K hKJ rfl
  obtain _ | ⟨K₀, rest⟩ := l
  · simp at hl0
  simp only [List.head?_cons, Option.some.injEq] at hl0
  subst hl0
  refine ⟨I :: K :: rest, rfl, by rwa [List.getLast?_cons_cons],
    List.isChain_cons_cons.2 ⟨covBy_of_coe_eq_insert htI rfl, hl2⟩, ?_⟩
  obtain _ | ⟨L, r⟩ := rest
  · exact List.isChain_singleton _
  refine List.isChain_cons_cons.2 ⟨?_, hl3⟩
  obtain ⟨t₂, ht₂, hL⟩ := lowerSetLabel_exists_coe_eq_insert hω (List.isChain_cons_cons.1 hl2).1
  rw [lowerSetLabel_eq_of_coe_eq_insert ω htI rfl, lowerSetLabel_eq_of_coe_eq_insert ω ht₂ hL]
  have ht₂J : t₂ ∈ J := head_le_of_isChain_covBy r L J
    (by rwa [List.getLast?_cons_cons] at hl1) (List.isChain_cons_cons.1 hl2).2
    (show t₂ ∈ (L : Set α) by rw [hL]; exact Or.inl rfl)
  exact_mod_cast hmin t₂ ht₂J fun h => ht₂ (Or.inr h)

/-- Example 3.14.3: for a natural labeling `ω` of `P`, the labeling `λ(I, I') = ω(t)`,
`I' - I = {t}`, is an R-labeling of `J(P)`. -/
@[enumerative_combinatorics "ex_3_14_3"]
theorem isRLabeling_lowerSetLabel {p : ℕ} {ω : α ≃ Fin p} (hω : IsNaturalLabeling ω) :
    IsRLabeling (lowerSetLabel ω) := by
  intro I J hIJ
  obtain ⟨l, hl⟩ := lowerSetLabel_exists_chain hω J _ I hIJ rfl
  exact ⟨l, hl, fun l' hl' => lowerSetLabel_chain_unique hω J l' l I hl' hl⟩

variable (α) in
/-- `J(P)` is an R-poset for every finite poset `P` (Example 3.14.3). -/
@[enumerative_combinatorics "lem_3_14_p339_lower_set_r_poset"]
theorem isRPoset_lowerSet [Finite α] : IsRPoset (LowerSet α) := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension α) rfl).symm
  let ω : α ≃ Fin (Fintype.card (LinearExtension α)) := e.toEquiv
  have hω : IsNaturalLabeling ω := fun x y hxy =>
    e.strictMono (toLinearExtension.monotone.strictMono_of_injective
      (fun _ _ h => h) hxy)
  exact ⟨_, isRLabeling_lowerSetLabel hω⟩

end RLabelings

end EnumerativeCombinatorics
