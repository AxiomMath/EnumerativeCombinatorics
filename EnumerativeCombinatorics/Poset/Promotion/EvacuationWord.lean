/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Promotion.PromotionWord
public import EnumerativeCombinatorics.Poset.Promotion.TauOperator

/-!
# Evacuation as a word in the operators `τ_i` (Section 3.20)

A labelling `g : α → ℕ` is a *region labelling* of a down-set `S` of a finite poset `α` if `g`
is injective, order-preserving on `S`, maps `S` into `{0, …, #S - 1}` and gives every element
outside `S` a label at least `#S`. Promotion on `S` of such a labelling is the word
`δ_{#S-1}` in the operators `τ_i`, and the next region of evacuation is again such a down-set;
so evacuation on `S` is the word `γ_{#S-1} = δ_{#S-1} δ_{#S-2} ⋯ δ₁` (Stanley, *Enumerative
Combinatorics* Vol. 1, Section 3.20, p. 377).

For the dual evacuation, the operator `τ_i` of the dual poset `αᵒᵈ` on the dual labelling `g*`
is the dual of `τ_{p-i}` on `g`, and the word `γ_{p-1}` with every letter `i` replaced by `p - i`
is `γ*_{p-1}`.

## Main definitions

* `EnumerativeCombinatorics.IsRegionLabelling`: region labellings of a down-set.

## Main results

* `EnumerativeCombinatorics.evacuateOn_eq_tauAct_gammaWord`: evacuation on the region `S` of a
  region labelling is the word `γ_{#S-1}`.
* `EnumerativeCombinatorics.tauAct_dualLabel`: a word acting on `g*` is the dual of the
  reflected word acting on `g`.
* `EnumerativeCombinatorics.map_gammaWord`: the reflection of `γ_{p-1}` is `γ*_{p-1}`.

## References

* [Sta12] R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Section 3.20.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section Words

/-- `γ_n = δ_n γ_{n-1}` as lists of indices (also for `n = 0`, where both sides are empty). -/
theorem gammaWord_eq_append (n : ℕ) : gammaWord n = deltaWord n ++ gammaWord (n - 1) := by
  cases n with
  | zero => rfl
  | succ n => simp [gammaWord, List.range_succ]

/-- Every letter `i` of `γ_j` satisfies `0 < i ≤ j`. -/
theorem mem_gammaWord {i j : ℕ} (h : i ∈ gammaWord j) : 0 < i ∧ i ≤ j := by
  simp only [gammaWord, deltaWord, List.mem_flatten, List.mem_map, List.mem_reverse,
    List.mem_range] at h
  obtain ⟨_, ⟨k, hk, rfl⟩, hi⟩ := h
  rw [List.mem_range'_1] at hi
  omega

/-- Replacing each letter `i` of `γ_{p-1}` by `p - i` gives `γ*_{p-1}`. -/
theorem map_gammaWord (p : ℕ) : (gammaWord (p - 1)).map (p - ·) = gammaStarWord (p - 1) := by
  rcases p with _ | j
  · rfl
  simp only [Nat.add_sub_cancel, gammaWord, gammaStarWord, List.map_flatten, List.map_map]
  congr 1
  have hrev : (List.range j).reverse = (List.range j).map (j - 1 - ·) := by
    rw [List.range_eq_range', List.reverse_range', List.range_eq_range', zero_add]
  have hrange : ∀ m s : ℕ,
      (List.range' 1 m).map (fun x => s + m - x) = (List.range' s m).reverse := by
    intro m s
    induction m generalizing s with
    | zero => rfl
    | succ m ih =>
      rw [List.range'_concat, List.map_append, List.range'_succ, List.reverse_cons]
      simp only [List.map_cons, List.map_nil]
      congr 1
      · rw [← ih (s + 1)]
        exact List.map_congr_left fun x _ => by omega
      · simp only [List.cons.injEq, and_true]
        omega
  rw [hrev, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  simp only [Function.comp_apply, deltaWord]
  rw [← hrange, show j - 1 - k + 1 = j - k by omega]
  exact List.map_congr_left fun x _ => by omega

end Words

section Region

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

/-- `g` is a region labelling of `S`: `S` is a down-set, `g` is injective, order-preserving on
`S`, maps `S` into `{0, …, #S - 1}`, and labels outside `S` are at least `#S`. -/
def IsRegionLabelling (S : Finset α) (g : α → ℕ) : Prop :=
  IsLowerSet (S : Set α) ∧ Function.Injective g ∧ (∀ x ∈ S, ∀ y ∈ S, x ≤ y → g x ≤ g y) ∧
    (∀ x ∈ S, g x < S.card) ∧ ∀ x ∉ S, S.card ≤ g x

omit [DecidableEq α] in
/-- If `0 < i` and the elements labelled `i - 1` and `i` are incomparable, then `τ_i g` is `g`
followed by the transposition of `i - 1` and `i`. -/
theorem tauSwap_eq_swap_comp {i : ℕ} {g : α → ℕ} (hi : 0 < i)
    (h : ∃ a b, g a + 1 = i ∧ g b = i ∧ ¬ a ≤ b ∧ ¬ b ≤ a) :
    tauSwap i g = Equiv.swap (i - 1) i ∘ g := by
  funext x
  rw [tauSwap, if_pos ⟨hi, h⟩]
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

omit [DecidableEq α] in
/-- If every label of `h` is less than `p`, so is every label of `τ_i h`. -/
theorem tauSwap_lt {p : ℕ} {h : α → ℕ} (hh : ∀ x, h x < p) (i : ℕ) (x : α) :
    tauSwap i h x < p := by
  unfold tauSwap
  split_ifs with hc
  · obtain ⟨-, a, b, -, hb, -, -⟩ := hc
    have := hh x
    have := hh b
    dsimp only
    split_ifs <;> omega
  · exact hh x

omit [DecidableEq α] in
/-- If every label of `h` is less than `p`, so is every label of `h` acted on by a word in the
operators `τ_i`. -/
theorem tauAct_lt {p : ℕ} {h : α → ℕ} (hh : ∀ x, h x < p) (w : List ℕ) (x : α) :
    tauAct w h x < p := by
  induction w generalizing h with
  | nil => exact hh x
  | cons i w ih => exact ih (tauSwap_lt hh i)

omit [DecidableEq α] in
/-- For `i < #S`, `τ_i` maps a region labelling of `S` to a region labelling of `S`. -/
theorem isRegionLabelling_tauSwap {S : Finset α} {g : α → ℕ} (hg : IsRegionLabelling S g)
    {i : ℕ} (hi : i < S.card) : IsRegionLabelling S (tauSwap i g) := by
  obtain ⟨hS, hinj, hmono, hlt, hout⟩ := hg
  by_cases hc : 0 < i ∧ ∃ a b, g a + 1 = i ∧ g b = i ∧ ¬ a ≤ b ∧ ¬ b ≤ a
  · obtain ⟨hi0, a, b, ha, hb, hab, hba⟩ := hc
    rw [tauSwap_eq_swap_comp hi0 ⟨a, b, ha, hb, hab, hba⟩]
    refine ⟨hS, (Equiv.injective _).comp hinj, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      have h1 := hmono x hx y hy hxy
      rcases eq_or_ne x y with rfl | hne
      · exact le_rfl
      have h2 : g x ≠ g y := hinj.ne hne
      have h3 : ¬ (g x + 1 = i ∧ g y = i) := by
        rintro ⟨hx', hy'⟩
        obtain rfl : x = a := hinj (by omega)
        obtain rfl : y = b := hinj (by omega)
        exact hab hxy
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> omega
    · intro x hx
      have := hlt x hx
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> omega
    · intro x hx
      have := hout x hx
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> omega
  · rw [tauSwap, if_neg hc]
    exact ⟨hS, hinj, hmono, hlt, hout⟩

omit [DecidableEq α] in
/-- A word in the operators `τ_i` with all letters less than `#S` maps a region labelling of `S`
to a region labelling of `S`. -/
theorem isRegionLabelling_tauAct {S : Finset α} {g : α → ℕ} (hg : IsRegionLabelling S g)
    {w : List ℕ} (hw : ∀ i ∈ w, i < S.card) : IsRegionLabelling S (tauAct w g) := by
  induction w generalizing g with
  | nil => exact hg
  | cons i w ih =>
    exact ih (isRegionLabelling_tauSwap hg (hw i (by simp))) fun j hj => hw j (by simp [hj])

/-- Promotion on the region `S` of a region labelling is the word `δ_{#S-1}`. -/
theorem IsRegionLabelling.promoteOn_eq {S : Finset α} {g : α → ℕ}
    (hg : IsRegionLabelling S g) : promoteOn S g = tauAct (deltaWord (S.card - 1)) g :=
  promoteOn_eq_tauAct_deltaWord <|
    .of_injective hg.2.1 hg.2.2.2.1 hg.2.2.1 hg.2.2.2.2

omit [DecidableLE α] in
/-- Promotion on `S` maps a region labelling of `S` to a region labelling of `S`. -/
theorem isRegionLabelling_promoteOn {S : Finset α} {g : α → ℕ} (hg : IsRegionLabelling S g) :
    IsRegionLabelling S (promoteOn S g) := by
  classical
  rw [hg.promoteOn_eq]
  refine isRegionLabelling_tauAct hg fun i hi => ?_
  rw [deltaWord, List.mem_range'_1] at hi
  omega

omit [Fintype α] [DecidableEq α] [DecidableLE α] in
/-- Freezing the top label of a region labelling of `S` leaves a region labelling of the
remaining down-set, of size `#S - 1`. -/
theorem isRegionLabelling_filter {S : Finset α} {g : α → ℕ} {n : ℕ}
    (hg : IsRegionLabelling S g) (hn : S.card = n + 1) :
    IsRegionLabelling (S.filter fun x => g x + 1 < S.card) g ∧
      (S.filter fun x => g x + 1 < S.card).card = n := by
  classical
  obtain ⟨hS, hinj, hmono, hlt, hout⟩ := hg
  have hcard : (S.filter fun x => g x + 1 < S.card).card = n := by
    have himS : S.image g = Finset.range (n + 1) := by
      refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
        rw [Finset.mem_range, ← hn]
        exact hlt x hx
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_range, hn]
    rw [← Finset.card_image_of_injective _ hinj,
      ← Finset.filter_image (p := fun k => k + 1 < S.card), himS, hn]
    convert Finset.card_range n using 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  refine ⟨⟨fun x y hyx hx => ?_, hinj, fun x hx y hy => hmono x (Finset.mem_filter.1 hx).1 y
    (Finset.mem_filter.1 hy).1, fun x hx => ?_, fun x hx => ?_⟩, hcard⟩
  · rw [Finset.coe_filter] at hx ⊢
    exact ⟨hS hyx hx.1, lt_of_le_of_lt (Nat.add_le_add_right (hmono y (hS hyx hx.1) x hx.1 hyx) 1)
      hx.2⟩
  · rw [hcard]
    have := (Finset.mem_filter.1 hx).2
    omega
  · rw [hcard]
    by_cases hxS : x ∈ S
    · have : ¬ g x + 1 < S.card := fun h => hx (Finset.mem_filter.2 ⟨hxS, h⟩)
      omega
    · have := hout x hxS
      omega

/-- Evacuation on the region `S` of a region labelling with `#S = n` is the word `γ_{n-1}`. -/
theorem evacuateOn_eq_tauAct_gammaWord : ∀ {n : ℕ} {S : Finset α} {g : α → ℕ},
    IsRegionLabelling S g → S.card = n → evacuateOn n S g = tauAct (gammaWord (n - 1)) g
  | 0, _, _, _, _ => rfl
  | n + 1, S, g, hg, hn => by
    obtain ⟨hT, hTcard⟩ := isRegionLabelling_filter (isRegionLabelling_promoteOn hg) hn
    rw [evacuateOn, evacuateOn_eq_tauAct_gammaWord hT hTcard, hg.promoteOn_eq, hn,
      Nat.add_sub_cancel, ← tauAct_append, ← gammaWord_eq_append]

omit [DecidableEq α] [DecidableLE α] in
/-- An injective order-preserving labelling with values less than `#α` is a region labelling of
`Finset.univ`. -/
theorem isRegionLabelling_univ {g : α → ℕ} (hinj : Function.Injective g) (hmono : Monotone g)
    (hlt : ∀ x, g x < Fintype.card α) : IsRegionLabelling (Finset.univ : Finset α) g :=
  ⟨by simp [isLowerSet_univ], hinj, fun x _ y _ hxy => hmono hxy, fun x _ => by simpa using hlt x,
    fun x hx => absurd (Finset.mem_univ x) hx⟩

end Region

section Dual

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableLE α]

/-- `τ_i` of the dual poset on the dual labelling `h*` is the dual of `τ_{p-i}` on `h`. -/
theorem tauSwap_dualLabel {h : α → ℕ} (hh : ∀ x, h x < Fintype.card α) {i : ℕ} (hi0 : 0 < i)
    (hi : i < Fintype.card α) :
    tauSwap i (dualLabel h) = dualLabel (tauSwap (Fintype.card α - i) h) := by
  have hc : (0 < i ∧ ∃ a b : αᵒᵈ, dualLabel h a + 1 = i ∧ dualLabel h b = i ∧ ¬ a ≤ b ∧
      ¬ b ≤ a) ↔ (0 < Fintype.card α - i ∧ ∃ a b : α, h a + 1 = Fintype.card α - i ∧
      h b = Fintype.card α - i ∧ ¬ a ≤ b ∧ ¬ b ≤ a) := by
    constructor
    · rintro ⟨-, a, b, ha, hb, hab, hba⟩
      simp only [dualLabel] at ha hb
      have := hh (OrderDual.ofDual a)
      have := hh (OrderDual.ofDual b)
      exact ⟨by omega, OrderDual.ofDual b, OrderDual.ofDual a, by omega, by omega,
        hab, hba⟩
    · rintro ⟨-, a, b, ha, hb, hab, hba⟩
      refine ⟨hi0, OrderDual.toDual b, OrderDual.toDual a, ?_, ?_, hab, hba⟩ <;>
        simp only [dualLabel, OrderDual.ofDual_toDual] <;> omega
  have hswap : ∀ {v p i : ℕ}, v < p → i < p →
      (if p - 1 - v + 1 = i then i else if p - 1 - v = i then i - 1 else p - 1 - v) =
        p - 1 - (if v + 1 = p - i then p - i else if v = p - i then p - i - 1 else v) := by
    intro v p i _ _
    split_ifs <;> omega
  unfold tauSwap
  split_ifs with h1 h2 h2
  · funext x
    exact hswap (hh (OrderDual.ofDual x)) hi
  · exact absurd (hc.1 h1) h2
  · exact absurd (hc.2 h2) h1
  · rfl

/-- A word `w` with letters in `[1, p - 1]` acting on the dual labelling `h*` is the dual of
the word with every letter `i` replaced by `p - i` acting on `h`. -/
theorem tauAct_dualLabel {h : α → ℕ} (hh : ∀ x, h x < Fintype.card α) {w : List ℕ}
    (hw : ∀ i ∈ w, 0 < i ∧ i < Fintype.card α) :
    tauAct w (dualLabel h) = dualLabel (tauAct (w.map (Fintype.card α - ·)) h) := by
  induction w generalizing h with
  | nil => rfl
  | cons i w ih =>
    have hi := hw i (by simp)
    rw [List.map_cons, tauAct_cons, tauAct_cons, tauSwap_dualLabel hh hi.1 hi.2,
      ih (tauSwap_lt hh _) fun j hj => hw j (by simp [hj])]

end Dual

end EnumerativeCombinatorics
