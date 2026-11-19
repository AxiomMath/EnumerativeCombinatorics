/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Promotion.TauOperator

/-!
# Promotion on a region as a product of the operators `τ_i`

Let `S` be a finite set of elements of a poset and `g` a labelling whose restriction to `S` is a
linear extension of `S` with labels `0, …, #S - 1`, all other labels being at least `#S`.
Promotion of `g` on `S` (`promoteOn`) is the action of the word `δ_{#S - 1} = τ₁ τ₂ ⋯ τ_{#S - 1}`:
applying `τ₁, τ₂, …` in turn, the element carrying the label being slid moves up the promotion
chain, `τ_{m+1}` exchanging the labels `m` and `m + 1` exactly when the element carrying `m`
is incomparable with the element labelled `m + 1` (Stanley, *Enumerative Combinatorics* Vol. 1,
Section 3.20, p. 377).

## Main definitions

* `EnumerativeCombinatorics.IsLinearExtensionOn S g`: the restriction of `g` to `S` is a
  linear extension of `S` with labels `0, …, #S - 1`, and every label outside `S` is at least
  `#S`.

## Main results

* `EnumerativeCombinatorics.promoteOn_eq_tauAct_deltaWord`: `promoteOn S g` is
  `tauAct (deltaWord (#S - 1)) g`.
* `EnumerativeCombinatorics.IsLinearExtensionOn.promoteOn`: promotion on `S` gives again such a
  labelling, with the same labels outside `S` (`EnumerativeCombinatorics.promoteOn_of_notMem`).
* `EnumerativeCombinatorics.mem_promotionChain_iff`,
  `EnumerativeCombinatorics.isChain_promotionChain`,
  `EnumerativeCombinatorics.slideNext_eq_none_of_mem_getLast?_promotionChain`: the promotion
  chain is the orbit of its first element under `slideNext`, and it ends at a maximal element
  of `S`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 1][stanley2012]
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {α : Type*} [PartialOrder α]

/-- The restriction of `g` to `S` is a linear extension of `S` with labels `0, …, #S - 1`, and
every label outside `S` is at least `#S`. -/
structure IsLinearExtensionOn (S : Finset α) (g : α → ℕ) : Prop where
  /-- `g` is injective on `S`. -/
  injOn : Set.InjOn g S
  /-- Every label on `S` is less than `#S`. -/
  lt_card : ∀ x ∈ S, g x < S.card
  /-- `g` is strictly monotone on `S`. -/
  strictMonoOn : StrictMonoOn g S
  /-- Every label outside `S` is at least `#S`. -/
  card_le : ∀ x ∉ S, S.card ≤ g x

namespace IsLinearExtensionOn

variable {S : Finset α} {g : α → ℕ}

/-- An injective labelling that is monotone on `S`, has labels below `#S` on `S` and labels at
least `#S` outside `S` is a linear extension on `S`. -/
theorem of_injective (hinj : Function.Injective g) (hlt : ∀ x ∈ S, g x < S.card)
    (hmono : MonotoneOn g S) (hle : ∀ x ∉ S, S.card ≤ g x) : IsLinearExtensionOn S g :=
  ⟨hinj.injOn, hlt, hmono.strictMonoOn_of_injOn hinj.injOn, hle⟩

/-- An element whose label is less than `#S` lies in `S`. -/
theorem mem_of_lt_card (hg : IsLinearExtensionOn S g) {x : α} (hx : g x < S.card) : x ∈ S :=
  by_contra fun h => absurd (hg.card_le x h) (not_le.2 hx)

/-- Two elements with the same label, less than `#S`, are equal. -/
theorem eq_of_eq (hg : IsLinearExtensionOn S g) {x y : α} (h : g x = g y)
    (hy : g y < S.card) : x = y :=
  hg.injOn (hg.mem_of_lt_card (h ▸ hy)) (hg.mem_of_lt_card hy) h

/-- Every `k < #S` is the label of some element of `S`. -/
theorem exists_eq (hg : IsLinearExtensionOn S g) {k : ℕ} (hk : k < S.card) :
    ∃ x ∈ S, g x = k := by
  classical
  have hsub : S.image g ⊆ Finset.range S.card := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_range.2 (hg.lt_card x hx)
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injOn hg.injOn, Finset.card_range])
  have hk' : k ∈ S.image g := heq ▸ Finset.mem_range.2 hk
  simpa using hk'

end IsLinearExtensionOn

variable [Fintype α] [DecidableEq α] {S : Finset α} {g : α → ℕ}

section Slide

/-- `slideNext S g t = some u` means that `u` is a cover of `t` in `S` of least label. -/
theorem slideNext_eq_some_spec {t u : α} (h : slideNext S g t = some u) :
    (u ∈ S ∧ t < u ∧ ∀ w ∈ S, ¬ (t < w ∧ w < u)) ∧
      ∀ v ∈ S, t < v → (∀ w ∈ S, ¬ (t < w ∧ w < v)) → g u ≤ g v := by
  unfold slideNext at h
  split_ifs at h with hne
  cases h
  obtain ⟨hmem, hmin⟩ := Classical.choose_spec (Finset.exists_min_image _ g hne)
  generalize Classical.choose (Finset.exists_min_image _ g hne) = u at hmem hmin ⊢
  simp only [Finset.mem_filter] at hmem hmin
  exact ⟨hmem, fun v hv htv hc => hmin v ⟨hv, htv, hc⟩⟩

/-- `slideNext S g t = none` means that `t` has no cover in `S`. -/
theorem slideNext_eq_none_spec {t : α} (h : slideNext S g t = none) :
    ∀ u ∈ S, t < u → ¬ ∀ w ∈ S, ¬ (t < w ∧ w < u) := by
  intro u hu htu hc
  unfold slideNext at h
  rw [dif_pos ⟨u, by simp only [Finset.mem_filter]; exact ⟨hu, htu, hc⟩⟩] at h
  cases h

/-- If `slideNext S g t = some u`, then `u ∈ S` and `t < u`. -/
theorem slideNext_eq_some {t u : α} (h : slideNext S g t = some u) : u ∈ S ∧ t < u :=
  ⟨(slideNext_eq_some_spec h).1.1, (slideNext_eq_some_spec h).1.2.1⟩

omit [Fintype α] [DecidableEq α] in
/-- Below any `c > t` of `S` there is a cover of `t` in `S` of label at most `g c`. -/
theorem exists_cover_le (hg : IsLinearExtensionOn S g) {t c : α} (hc : c ∈ S) (htc : t < c) :
    ∃ w ∈ S, t < w ∧ (∀ w' ∈ S, ¬ (t < w' ∧ w' < w)) ∧ g w ≤ g c := by
  classical
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (S.filter fun x => t < x) g
    ⟨c, Finset.mem_filter.2 ⟨hc, htc⟩⟩
  obtain ⟨hwS, htw⟩ := Finset.mem_filter.1 hw
  refine ⟨w, hwS, htw, fun w' hw' ⟨htw', hw'w⟩ => ?_, hmin c (Finset.mem_filter.2 ⟨hc, htc⟩)⟩
  exact absurd (hmin w' (Finset.mem_filter.2 ⟨hw', htw'⟩))
    (not_le.2 (hg.strictMonoOn hw' hwS hw'w))

/-- If `slideNext S g t = some u`, then the label of `u` is at most that of every `c ∈ S` with
`t < c`. -/
theorem le_of_slideNext_eq_some (hg : IsLinearExtensionOn S g) {t u : α}
    (h : slideNext S g t = some u) {c : α} (hc : c ∈ S) (htc : t < c) : g u ≤ g c := by
  obtain ⟨w, hwS, htw, hcov, hwc⟩ := exists_cover_le hg hc htc
  exact ((slideNext_eq_some_spec h).2 w hwS htw hcov).trans hwc

/-- If `slideNext S g t = none`, then no element of `S` is greater than `t`. -/
theorem not_lt_of_slideNext_eq_none (hg : IsLinearExtensionOn S g) {t : α}
    (h : slideNext S g t = none) {c : α} (hc : c ∈ S) : ¬ t < c := by
  intro htc
  obtain ⟨w, hwS, htw, hcov, -⟩ := exists_cover_le hg hc htc
  exact slideNext_eq_none_spec h w hwS htw hcov

end Slide

section Chain

/-- The promotion chain starting at `t` begins with `t`. -/
theorem head?_promotionChain (N : ℕ) (t : α) : (promotionChain S g N t).head? = some t := by
  cases N with
  | zero => rfl
  | succ N => cases h : slideNext S g t <;> simp [promotionChain, h]

/-- The promotion chain is nonempty. -/
theorem promotionChain_ne_nil (N : ℕ) (t : α) : promotionChain S g N t ≠ [] := by
  intro h
  simpa [h] using head?_promotionChain (S := S) (g := g) N t

/-- Consecutive elements of the promotion chain are related by `slideNext`. -/
theorem isChain_promotionChain (N : ℕ) (t : α) :
    (promotionChain S g N t).IsChain fun a b => slideNext S g a = some b := by
  induction N generalizing t with
  | zero => simp [promotionChain]
  | succ N ih =>
    cases h : slideNext S g t with
    | none => simp [promotionChain, h]
    | some u =>
      simp only [promotionChain, h]
      exact List.isChain_cons.2 ⟨by simpa [head?_promotionChain] using h, ih u⟩

/-- The relation "`y` is reached from `x` by iterating `slideNext S g`". -/
def SlideReach (S : Finset α) (g : α → ℕ) : α → α → Prop :=
  Relation.ReflTransGen fun a b => slideNext S g a = some b

/-- If `y` is reached from `x` by iterating `slideNext`, then `x ≤ y`. -/
theorem SlideReach.le {x y : α} (h : SlideReach S g x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (slideNext_eq_some hstep).2.le

/-- An element reached by iterating `slideNext` from an element of `S` lies in `S`. -/
theorem SlideReach.mem {x y : α} (h : SlideReach S g x y) (hx : x ∈ S) : y ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ hstep _ => exact (slideNext_eq_some hstep).1

/-- Any two elements reached from `x` by iterating `slideNext` are reached one from the other. -/
theorem SlideReach.total {x y z : α} (hy : SlideReach S g x y) (hz : SlideReach S g x z) :
    SlideReach S g y z ∨ SlideReach S g z y :=
  Relation.ReflTransGen.total_of_right_unique
    (fun _ _ _ h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)) hy hz

/-- `y` is reached from `x` if and only if `y = x` or `y` is reached from the successor of `x`
under `slideNext`. -/
theorem slideReach_iff (x y : α) :
    SlideReach S g x y ↔ x = y ∨ ∃ u, slideNext S g x = some u ∧ SlideReach S g u y :=
  Relation.ReflTransGen.cases_head_iff

/-- With enough fuel, the promotion chain starting at `t` is the orbit of `t` under
`slideNext`. -/
theorem mem_promotionChain_iff (hg : IsLinearExtensionOn S g) {N : ℕ} {t : α} (ht : t ∈ S)
    (hN : S.card ≤ N + g t + 1) (x : α) :
    x ∈ promotionChain S g N t ↔ SlideReach S g t x := by
  induction N generalizing t with
  | zero =>
    simp only [promotionChain, List.mem_singleton]
    rw [slideReach_iff]
    refine ⟨fun h => Or.inl h.symm, ?_⟩
    rintro (h | ⟨u, hu, -⟩)
    · exact h.symm
    · obtain ⟨huS, htu⟩ := slideNext_eq_some hu
      have := hg.strictMonoOn ht huS htu
      have := hg.lt_card u huS
      omega
  | succ N ih =>
    rw [slideReach_iff]
    cases h : slideNext S g t with
    | none =>
      simp only [promotionChain, h, List.mem_singleton, reduceCtorEq, false_and, exists_false,
        or_false]
      exact eq_comm
    | some u =>
      obtain ⟨huS, htu⟩ := slideNext_eq_some h
      have := hg.strictMonoOn ht huS htu
      simp only [promotionChain, h, List.mem_cons, Option.some.injEq, exists_eq_left']
      rw [ih huS (by omega), eq_comm]

/-- With enough fuel, the promotion chain ends at an element with no successor, that is, at a
maximal element of `S`. -/
theorem slideNext_eq_none_of_mem_getLast?_promotionChain (hg : IsLinearExtensionOn S g)
    {N : ℕ} {t : α} (ht : t ∈ S) (hN : S.card ≤ N + g t + 1) :
    ∀ a ∈ (promotionChain S g N t).getLast?, slideNext S g a = none := by
  induction N generalizing t with
  | zero =>
    simp only [promotionChain, List.getLast?_singleton, Option.mem_def, Option.some.injEq]
    rintro _ rfl
    cases h : slideNext S g t with
    | none => rfl
    | some u =>
      obtain ⟨huS, htu⟩ := slideNext_eq_some h
      have := hg.strictMonoOn ht huS htu
      have := hg.lt_card u huS
      omega
  | succ N ih =>
    cases h : slideNext S g t with
    | none =>
      simp only [promotionChain, h, List.getLast?_singleton, Option.mem_def, Option.some.injEq]
      rintro _ rfl
      exact h
    | some u =>
      obtain ⟨huS, htu⟩ := slideNext_eq_some h
      have := hg.strictMonoOn ht huS htu
      intro a ha
      simp only [promotionChain, h, List.getLast?_cons, Option.mem_def, Option.some.injEq] at ha
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
        (List.getLast?_isSome.2 (promotionChain_ne_nil (S := S) (g := g) N u))
      rw [hb, Option.getD_some] at ha
      subst ha
      exact ih huS (by omega) _ hb

end Chain

section Word

/-- The label of the successor of `t` along the promotion chain, or `#S` if `t` is maximal. -/
noncomputable def nextLabel (S : Finset α) (g : α → ℕ) (t : α) : ℕ :=
  match slideNext S g t with
  | some u => g u
  | none => S.card

open Classical in
/-- The labelling `g τ₁ ⋯ τ_m` during promotion on `S` from the element `t₁` labelled `0`: the
elements of the promotion chain with label at most `m` take the label of their successor (capped
at `m + 1`) minus one, the other labels at most `m` drop by one, the rest are unchanged. -/
noncomputable def promoteUpTo (S : Finset α) (g : α → ℕ) (t₁ : α) (m : ℕ) (x : α) : ℕ :=
  if SlideReach S g t₁ x ∧ g x ≤ m then min (nextLabel S g x) (m + 1) - 1
  else if g x ≤ m then g x - 1 else g x

variable (hg : IsLinearExtensionOn S g) {t₁ : α} (ht₁ : t₁ ∈ S) (h0 : g t₁ = 0)

include hg

/-- `nextLabel S g x` is at most `#S`. -/
theorem nextLabel_le {x : α} : nextLabel S g x ≤ S.card := by
  unfold nextLabel
  cases h : slideNext S g x with
  | none => exact le_rfl
  | some u => exact (hg.lt_card u (slideNext_eq_some h).1).le

/-- For `x ∈ S`, the label of `x` is less than `nextLabel S g x`. -/
theorem lt_nextLabel {x : α} (hx : x ∈ S) : g x < nextLabel S g x := by
  unfold nextLabel
  cases h : slideNext S g x with
  | none => exact hg.lt_card x hx
  | some u =>
    obtain ⟨huS, hxu⟩ := slideNext_eq_some h
    exact hg.strictMonoOn hx huS hxu

/-- At each level `m` at most one element of the chain carries the label being slid. -/
theorem eq_of_carrier {m : ℕ} {x y : α} (hx : SlideReach S g t₁ x) (hxm : g x ≤ m)
    (hxn : m < nextLabel S g x) (hy : SlideReach S g t₁ y) (hym : g y ≤ m)
    (hyn : m < nextLabel S g y) : x = y := by
  have key : ∀ a b : α, SlideReach S g t₁ a → SlideReach S g a b → g b ≤ m →
      m < nextLabel S g a → a = b := by
    intro a b ha hab hbm han
    rcases (slideReach_iff a b).1 hab with h | ⟨u, hu, hub⟩
    · exact h
    · have huS := (slideNext_eq_some hu).1
      have hbS := hub.mem huS
      have : g u ≤ g b := hg.strictMonoOn.monotoneOn huS hbS hub.le
      simp only [nextLabel, hu] at han
      omega
  rcases hx.total hy with h | h
  · exact key x y hx h hym hxn
  · exact (key y x hy h hxm hyn).symm

include ht₁

include h0 in
/-- For `m < #S`, some element `t` of the promotion chain from `t₁` satisfies
`g t ≤ m < nextLabel S g t`. -/
theorem exists_carrier {m : ℕ} (hm : m < S.card) :
    ∃ t, SlideReach S g t₁ t ∧ g t ≤ m ∧ m < nextLabel S g t := by
  classical
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image
    (S.filter fun x => SlideReach S g t₁ x ∧ g x ≤ m) g
    ⟨t₁, Finset.mem_filter.2 ⟨ht₁, Relation.ReflTransGen.refl, h0 ▸ Nat.zero_le m⟩⟩
  obtain ⟨hxS, hxr, hxm⟩ := Finset.mem_filter.1 hx
  refine ⟨x, hxr, hxm, not_le.1 fun hle => ?_⟩
  cases h : slideNext S g x with
  | none =>
    have := hg.lt_card x hxS
    simp only [nextLabel, h] at hle
    omega
  | some u =>
    obtain ⟨huS, hxu⟩ := slideNext_eq_some h
    simp only [nextLabel, h] at hle
    have := hmax u (Finset.mem_filter.2 ⟨huS, hxr.tail h, hle⟩)
    have := hg.strictMonoOn hxS huS hxu
    omega

omit hg ht₁ in
/-- `promoteUpTo S g t₁ (m + 1)` and `promoteUpTo S g t₁ m` agree at every `x` with
`g x ≠ m + 1` that is not an element of the chain with `g x ≤ m < nextLabel S g x`. -/
theorem promoteUpTo_succ_eq {m : ℕ} {x : α} (hx : g x ≠ m + 1)
    (hc : SlideReach S g t₁ x → g x ≤ m → nextLabel S g x ≤ m) :
    promoteUpTo S g t₁ (m + 1) x = promoteUpTo S g t₁ m x := by
  unfold promoteUpTo
  by_cases hr : SlideReach S g t₁ x
  · by_cases hxm : g x ≤ m
    · have := hc hr hxm
      simp only [hr, true_and]
      split_ifs <;> omega
    · simp only [hr, true_and]
      split_ifs <;> omega
  · simp only [hr, false_and, if_false]
    split_ifs <;> omega

include h0 in
/-- If `t` is the element of the chain carrying the label `m`, it is the only `x` with
`promoteUpTo S g t₁ m x = m`. -/
theorem promoteUpTo_eq_iff_of_carrier {m : ℕ} {t x : α} (htr : SlideReach S g t₁ t)
    (htm : g t ≤ m) (htn : m < nextLabel S g t) : promoteUpTo S g t₁ m x = m ↔ x = t := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold promoteUpTo at h
    by_cases h₁ : SlideReach S g t₁ x ∧ g x ≤ m
    · rw [if_pos h₁] at h
      have := lt_nextLabel hg (h₁.1.mem ht₁)
      exact eq_of_carrier hg h₁.1 h₁.2 (by omega) htr htm htn
    · rw [if_neg h₁] at h
      by_cases h₂ : g x ≤ m
      · rw [if_pos h₂] at h
        have hx0 : g x = 0 := by omega
        have : x = t₁ := hg.eq_of_eq (hx0.trans h0.symm) (h0 ▸ hg.lt_card t₁ ht₁)
        exact absurd ⟨this ▸ Relation.ReflTransGen.refl, h₂⟩ h₁
      · rw [if_neg h₂] at h
        omega
  · subst h
    unfold promoteUpTo
    rw [if_pos ⟨htr, htm⟩]
    omega

omit ht₁ in
/-- For `m + 1 < #S`, the element `v` labelled `m + 1` is the only `x` with
`promoteUpTo S g t₁ m x = m + 1`. -/
theorem promoteUpTo_eq_succ_iff {m : ℕ} {v x : α} (hv : g v = m + 1) (hm : m + 1 < S.card) :
    promoteUpTo S g t₁ m x = m + 1 ↔ x = v := by
  refine Iff.trans ?_ ⟨fun h => hg.eq_of_eq (h.trans hv.symm) (hv ▸ hm), fun h => h ▸ hv⟩
  unfold promoteUpTo
  split_ifs <;> omega

omit ht₁ in
/-- `promoteUpTo S g t₁ (m + 1)` and `promoteUpTo S g t₁ m` agree away from the carrier `t` of
the label `m` and the element `v` labelled `m + 1`. -/
theorem promoteUpTo_succ_eq_of_ne {m : ℕ} {t v x : α} (htr : SlideReach S g t₁ t)
    (htm : g t ≤ m) (htn : m < nextLabel S g t) (hv : g v = m + 1) (hm : m + 1 < S.card)
    (hxt : x ≠ t) (hxv : x ≠ v) :
    promoteUpTo S g t₁ (m + 1) x = promoteUpTo S g t₁ m x :=
  promoteUpTo_succ_eq (fun h => hxv (hg.eq_of_eq (h.trans hv.symm) (hv ▸ hm))) fun hr hxm =>
    not_lt.1 fun hn => hxt (eq_of_carrier hg hr hxm hn htr htm htn)

variable [DecidableLE α]

include h0 in
/-- If the carrier `t` of the label `m` and the element `v` labelled `m + 1` are incomparable,
`τ_{m+1}` takes `g τ₁ ⋯ τ_m` to `g τ₁ ⋯ τ_{m+1}`. -/
theorem tauSwap_promoteUpTo_of_incomparable {m : ℕ} {t v : α} (htr : SlideReach S g t₁ t)
    (htm : g t ≤ m) (htn : m < nextLabel S g t) (hv : g v = m + 1) (hm : m + 1 < S.card)
    (hinc : ¬ t ≤ v ∧ ¬ v ≤ t) :
    tauSwap (m + 1) (promoteUpTo S g t₁ m) = promoteUpTo S g t₁ (m + 1) := by
  classical
  have hG0 := fun x => promoteUpTo_eq_iff_of_carrier hg ht₁ h0 (x := x) htr htm htn
  have hG1 := fun x => promoteUpTo_eq_succ_iff hg (t₁ := t₁) (x := x) hv hm
  have hGt := (hG0 t).2 rfl
  have hnl := nextLabel_le hg (x := t)
  rw [tauSwap, if_pos ⟨Nat.succ_pos m, t, v, by rw [hGt], (hG1 v).2 rfl, hinc⟩]
  funext x
  by_cases hxt : x = t
  · subst hxt
    rw [if_pos (by rw [hGt])]
    have hne : nextLabel S g x ≠ m + 1 := by
      intro h
      cases hs : slideNext S g x with
      | none =>
        simp only [nextLabel, hs] at h
        omega
      | some u =>
        simp only [nextLabel, hs] at h
        exact hinc.1 (hg.eq_of_eq (h.trans hv.symm) (hv ▸ hm) ▸ (slideNext_eq_some hs).2.le)
    unfold promoteUpTo
    rw [if_pos (show SlideReach S g t₁ x ∧ g x ≤ m + 1 from ⟨htr, by omega⟩)]
    omega
  by_cases hxv : x = v
  · subst hxv
    rw [if_neg (by rw [(hG1 x).2 rfl]; omega), if_pos ((hG1 x).2 rfl)]
    have hnr : ¬ SlideReach S g t₁ x := fun hr =>
      (htr.total hr).elim (fun h => hinc.1 h.le) fun h => hinc.2 h.le
    unfold promoteUpTo
    rw [if_neg (show ¬ (SlideReach S g t₁ x ∧ g x ≤ m + 1) from fun h => hnr h.1),
      if_pos (show g x ≤ m + 1 by omega)]
    omega
  · rw [if_neg (fun h => hxt ((hG0 x).1 (by omega))), if_neg (fun h => hxv ((hG1 x).1 h)),
      promoteUpTo_succ_eq_of_ne hg htr htm htn hv hm hxt hxv]

include h0 in
/-- If the carrier `t` of the label `m` lies below the element `v` labelled `m + 1`,
`τ_{m+1}` takes `g τ₁ ⋯ τ_m` to `g τ₁ ⋯ τ_{m+1}`. -/
theorem tauSwap_promoteUpTo_of_lt {m : ℕ} {t v : α} (htr : SlideReach S g t₁ t)
    (htm : g t ≤ m) (htn : m < nextLabel S g t) (hv : g v = m + 1) (hm : m + 1 < S.card)
    (hvS : v ∈ S) (htv : t < v) :
    tauSwap (m + 1) (promoteUpTo S g t₁ m) = promoteUpTo S g t₁ (m + 1) := by
  classical
  have hG0 := fun x => promoteUpTo_eq_iff_of_carrier hg ht₁ h0 (x := x) htr htm htn
  have hG1 := fun x => promoteUpTo_eq_succ_iff hg (t₁ := t₁) (x := x) hv hm
  have hnl := nextLabel_le hg (x := t)
  have hvm : ¬ g v ≤ m := by omega
  rw [tauSwap, if_neg]
  swap
  · rintro ⟨-, a, b, ha, hb, hab, -⟩
    rw [(hG0 a).1 (by omega), (hG1 b).1 hb] at hab
    exact hab htv.le
  have hsv : slideNext S g t = some v := by
    cases hs : slideNext S g t with
    | none => exact absurd htv (not_lt_of_slideNext_eq_none hg hs hvS)
    | some u =>
      have := le_of_slideNext_eq_some hg hs hvS htv
      simp only [nextLabel, hs] at htn
      rw [hg.eq_of_eq (show g u = g v by omega) (hv ▸ hm)]
  have hvr : SlideReach S g t₁ v := htr.tail hsv
  have hvn := lt_nextLabel hg hvS
  funext x
  by_cases hxt : x = t
  · subst hxt
    unfold promoteUpTo
    rw [if_pos (show SlideReach S g t₁ x ∧ g x ≤ m from ⟨htr, htm⟩),
      if_pos (show SlideReach S g t₁ x ∧ g x ≤ m + 1 from ⟨htr, by omega⟩)]
    simp only [nextLabel, hsv, hv]
    omega
  by_cases hxv : x = v
  · subst hxv
    unfold promoteUpTo
    rw [if_neg (show ¬ (SlideReach S g t₁ x ∧ g x ≤ m) from fun h => hvm h.2), if_neg hvm,
      if_pos (show SlideReach S g t₁ x ∧ g x ≤ m + 1 from ⟨hvr, by omega⟩)]
    omega
  · exact (promoteUpTo_succ_eq_of_ne hg htr htm htn hv hm hxt hxv).symm

include h0 in
/-- For `m + 1 < #S`, `τ_{m+1}` takes `g τ₁ ⋯ τ_m` to `g τ₁ ⋯ τ_{m+1}`. -/
theorem tauSwap_promoteUpTo {m : ℕ} (hm : m + 1 < S.card) :
    tauSwap (m + 1) (promoteUpTo S g t₁ m) = promoteUpTo S g t₁ (m + 1) := by
  obtain ⟨t, htr, htm, htn⟩ := exists_carrier hg ht₁ h0 (m := m) (by omega)
  obtain ⟨v, hvS, hv⟩ := hg.exists_eq hm
  by_cases hinc : ¬ t ≤ v ∧ ¬ v ≤ t
  · exact tauSwap_promoteUpTo_of_incomparable hg ht₁ h0 htr htm htn hv hm hinc
  refine tauSwap_promoteUpTo_of_lt hg ht₁ h0 htr htm htn hv hm hvS ?_
  have hne : t ≠ v := fun h => by rw [h] at htm; omega
  rcases not_and_or.1 hinc with h | h
  · exact lt_of_le_of_ne (not_not.1 h) hne
  · exact absurd (hg.strictMonoOn.monotoneOn hvS (htr.mem ht₁) (not_not.1 h)) (by omega)

include h0 in
/-- For `m < #S`, the action of `τ₁ τ₂ ⋯ τ_m` on `g` is `promoteUpTo S g t₁ m`. -/
theorem tauAct_range'_eq_promoteUpTo {m : ℕ} (hm : m < S.card) :
    tauAct (List.range' 1 m) g = promoteUpTo S g t₁ m := by
  induction m with
  | zero =>
    funext x
    simp only [List.range'_zero, tauAct, List.foldl_nil]
    unfold promoteUpTo
    by_cases h : SlideReach S g t₁ x ∧ g x ≤ 0
    · rw [if_pos h]
      have := lt_nextLabel hg (h.1.mem ht₁)
      omega
    · rw [if_neg h]
      split_ifs <;> omega
  | succ m ih =>
    have happ : tauAct (List.range' 1 m ++ [1 + 1 * m]) g =
        tauSwap (1 + 1 * m) (tauAct (List.range' 1 m) g) := by
      simp [tauAct, List.foldl_append]
    rw [List.range'_concat, happ, ih (by omega), show 1 + 1 * m = m + 1 by ring]
    exact tauSwap_promoteUpTo hg ht₁ h0 hm

end Word

variable [DecidableLE α]

/-- Promotion on a region `S` on which `g` is a linear extension is the action of the word
`δ_{#S - 1} = τ₁ τ₂ ⋯ τ_{#S - 1}`. -/
theorem promoteOn_eq_tauAct_deltaWord (hg : IsLinearExtensionOn S g) :
    promoteOn S g = tauAct (deltaWord (S.card - 1)) g := by
  by_cases hS : S.Nonempty
  · obtain ⟨ht₁, hmin⟩ := Classical.choose_spec (S.exists_min_image g hS)
    set t₁ := Classical.choose (S.exists_min_image g hS)
    have h0 : g t₁ = 0 := by
      obtain ⟨x, hx, hx0⟩ := hg.exists_eq hS.card_pos
      have := hmin x hx
      omega
    have hpos := hS.card_pos
    rw [deltaWord, tauAct_range'_eq_promoteUpTo hg ht₁ h0 (by omega)]
    funext x
    unfold promoteOn promoteUpTo
    rw [dif_pos hS]
    by_cases hx : x ∈ S
    · have hxl := hg.lt_card x hx
      have hmem := mem_promotionChain_iff hg ht₁ (N := S.card) (by omega) x
      rw [if_pos hx]
      by_cases hr : SlideReach S g t₁ x
      · rw [if_pos (hmem.2 hr),
          if_pos (show SlideReach S g t₁ x ∧ g x ≤ S.card - 1 from ⟨hr, by omega⟩)]
        have := nextLabel_le hg (x := x)
        cases h : slideNext S g x <;> simp only [nextLabel, h] at this ⊢ <;> omega
      · rw [if_neg (fun h => hr (hmem.1 h)),
          if_neg (show ¬ (SlideReach S g t₁ x ∧ g x ≤ S.card - 1) from fun h => hr h.1),
          if_pos (show g x ≤ S.card - 1 by omega)]
    · have := hg.card_le x hx
      rw [if_neg hx, if_neg (show ¬ (SlideReach S g t₁ x ∧ g x ≤ S.card - 1) by omega),
        if_neg (show ¬ g x ≤ S.card - 1 by omega)]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hS
    unfold promoteOn
    simp [deltaWord, tauAct]

omit [DecidableEq α] in
/-- For `i < #S`, `tauSwap i g` is again a linear extension on `S`, with the same labels outside
`S`. -/
theorem IsLinearExtensionOn.tauSwap (hg : IsLinearExtensionOn S g) {i : ℕ} (hi : i < S.card) :
    IsLinearExtensionOn S (tauSwap i g) ∧ ∀ x ∉ S, tauSwap i g x = g x := by
  unfold EnumerativeCombinatorics.tauSwap
  split_ifs with h
  swap
  · exact ⟨hg, fun _ _ => rfl⟩
  obtain ⟨hi0, a, b, ha, hb, hab, hba⟩ := h
  have hout : ∀ x ∉ S, (if g x + 1 = i then i else if g x = i then i - 1 else g x) = g x := by
    intro x hx
    have := hg.card_le x hx
    rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨⟨fun x hx y hy hxy => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_⟩,
    hout⟩
  · have := hg.lt_card x hx
    have := hg.lt_card y hy
    refine hg.injOn hx hy ?_
    split_ifs at hxy <;> omega
  · have := hg.lt_card x hx
    split_ifs <;> omega
  · have hlt := hg.strictMonoOn hx hy hxy
    have hxa : g x + 1 = i → x = a := fun h' => hg.eq_of_eq (by omega) (by omega)
    have hyb : g y = i → y = b := fun h' => hg.eq_of_eq (by omega) (by omega)
    have hno : ¬ (g x + 1 = i ∧ g y = i) := fun ⟨h₁, h₂⟩ =>
      hab ((hxa h₁) ▸ (hyb h₂) ▸ hxy.le)
    split_ifs <;> omega
  · simpa only [hout x hx] using hg.card_le x hx

omit [DecidableEq α] in
/-- For a word `w` with letters less than `#S`, `tauAct w g` is again a linear extension on `S`,
with the same labels outside `S`. -/
theorem IsLinearExtensionOn.tauAct (hg : IsLinearExtensionOn S g) {w : List ℕ}
    (hw : ∀ i ∈ w, i < S.card) :
    IsLinearExtensionOn S (tauAct w g) ∧ ∀ x ∉ S, tauAct w g x = g x := by
  induction w generalizing g with
  | nil => exact ⟨hg, fun _ _ => rfl⟩
  | cons i w ih =>
    obtain ⟨hg', hout'⟩ := hg.tauSwap (hw i List.mem_cons_self)
    obtain ⟨h₁, h₂⟩ := ih hg' fun j hj => hw j (List.mem_cons_of_mem i hj)
    exact ⟨h₁, fun x hx => (h₂ x hx).trans (hout' x hx)⟩

omit [DecidableLE α] in
/-- Promotion on `S` of a labelling that is a linear extension on `S` is again one. -/
theorem IsLinearExtensionOn.promoteOn (hg : IsLinearExtensionOn S g) :
    IsLinearExtensionOn S (promoteOn S g) := by
  classical
  rw [promoteOn_eq_tauAct_deltaWord hg]
  refine (hg.tauAct fun i hi => ?_).1
  rw [deltaWord, List.mem_range'_1] at hi
  omega

omit [DecidableLE α] in
/-- Promotion on `S` does not change the labels outside `S`. -/
theorem promoteOn_of_notMem {x : α} (hx : x ∉ S) : promoteOn S g x = g x := by
  unfold promoteOn
  split_ifs
  · simp [hx]
  · rfl

section LinearExtensions

/-- The label function of a linear extension is a linear extension on all of `α`. -/
theorem isLinearExtensionOn_univ_labelFn {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) : IsLinearExtensionOn Finset.univ (labelFn f) := by
  have hmono : Monotone f := (Finset.mem_filter.1 hf).2
  refine .of_injective (fun x y h => f.injective (Fin.ext h)) (fun x _ => ?_)
    (fun x _ y _ hxy => hmono hxy) (fun x hx => absurd (Finset.mem_univ x) hx)
  rw [Finset.card_univ]
  exact (f x).isLt

/-- A linear extension on all of `α` is the label function of a linear extension. -/
theorem IsLinearExtensionOn.exists_labelFn_eq (hg : IsLinearExtensionOn Finset.univ g) :
    ∃ f ∈ linearExtensions α, g = labelFn f := by
  have hlt : ∀ x, g x < Fintype.card α := fun x =>
    Finset.card_univ (α := α) ▸ hg.lt_card x (Finset.mem_univ x)
  let φ : α → Fin (Fintype.card α) := fun x => ⟨g x, hlt x⟩
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2
    ⟨fun x y h => hg.injOn (Finset.mem_univ x) (Finset.mem_univ y) (Fin.ext_iff.1 h),
      (Fintype.card_fin _).symm⟩
  exact ⟨Equiv.ofBijective φ hbij, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x y hxy =>
    Fin.le_iff_val_le_val.2
      (hg.strictMonoOn.monotoneOn (Finset.mem_univ x) (Finset.mem_univ y) hxy)⟩, rfl⟩

end LinearExtensions

end EnumerativeCombinatorics
