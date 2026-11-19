/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.RSKDescent
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideReverse
public import EnumerativeCombinatorics.YoungTableau.Evacuation.DeltaOperator

/-!
# Evacuation by jeu de taquin is the evacuation of Volume 1

For a standard Young tableau `Q` of shape `λ`, the evacuation `evac(Q)` of Definition A1.2.8
(Stanley, *Enumerative Combinatorics* Vol. 2, pp. 425-426), defined through the operator `Δ`,
agrees with the evacuation of Volume 1 (Section 3.20) of the labelling of the poset of cells of
`λ` by the entries of `Q`.

The key step is that one promotion of Volume 1 on a lower set `S` of cells, whose labels are the
entries of a standard tableau `T` of straight shape with cells `S`, is one application of `Δ`:
the promotion chain is the path of the hole of the slide into `(0, 0)`, the cells off the chain
lose `1`, and the last cell of the chain, the box vacated by the slide, receives the label
`#S - 1`. Evacuation then freezes that label, and so does `evac(Q)`.

## Main results

* `promoteOn_region`: one promotion on the cells of a standard tableau of straight shape
  is one application of `Δ`.
* `evac_ofSSYT_entry`: the entries of `evac(Q)` are the labels of Volume 1's evacuation.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### Regions of a finite set of cells -/

section Region

variable {L : Finset (ℕ × ℕ)}

/-- The cells of `L` lying in `S`, as a finset of the subtype of `L`. -/
def region (L S : Finset (ℕ × ℕ)) : Finset L := L.attach.filter fun x => x.1 ∈ S

/-- An element of `L` lies in `region L S` if and only if its underlying cell lies in `S`. -/
theorem mem_region {S : Finset (ℕ × ℕ)} {x : L} : x ∈ region L S ↔ x.1 ∈ S := by
  simp [region]

/-- For `S ⊆ L`, the region of `S` in `L` has as many elements as `S`. -/
theorem card_region {S : Finset (ℕ × ℕ)} (hSL : S ⊆ L) : (region L S).card = S.card := by
  have h : (region L S).map (Function.Embedding.subtype _) = S := by
    ext x
    simp only [mem_map, mem_region, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hSL hx⟩, hx, rfl⟩
  exact (card_map _).symm.trans (congrArg card h)

/-- The elements of the region `S` covering `t` in the subposet `S` are the right and the lower
neighbours of `t` lying in `S`, when `S` is a lower set. -/
theorem mem_cover_iff {S : Finset (ℕ × ℕ)} (hS : IsLowerSet (S : Set (ℕ × ℕ))) (hSL : S ⊆ L)
    (t u : L) :
    (u ∈ region L S ∧ t < u ∧ ∀ w ∈ region L S, ¬ (t < w ∧ w < u)) ↔
      u.1 ∈ S ∧ (u.1 = (t.1.1, t.1.2 + 1) ∨ u.1 = (t.1.1 + 1, t.1.2)) := by
  obtain ⟨⟨i, j⟩, ht⟩ := t
  obtain ⟨⟨a, b⟩, hu⟩ := u
  simp only [mem_region, Subtype.forall, Subtype.mk_lt_mk, Prod.lt_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨huS, htu, hw⟩
    refine ⟨huS, ?_⟩
    by_cases hb : j < b
    · have hr : (i, j + 1) ∈ S :=
        hS (show (i, j + 1) ≤ (a, b) from Prod.mk_le_mk.2 ⟨by omega, by omega⟩) huS
      have := hw (i, j + 1) (hSL hr) hr
      simp only at this
      omega
    · have hd : (i + 1, j) ∈ S :=
        hS (show (i + 1, j) ≤ (a, b) from Prod.mk_le_mk.2 ⟨by omega, by omega⟩) huS
      have := hw (i + 1, j) (hSL hd) hd
      simp only at this
      omega
  · rintro ⟨huS, h⟩
    exact ⟨huS, by omega, fun w _ _ => by omega⟩

end Region

/-! ### Promotion chains on a lower set of cells -/

section Chain

variable {L : Finset (ℕ × ℕ)} [DecidableEq L]

/-- One sliding step of promotion on a lower set `S` of cells labelled injectively by `T`: the
right neighbour, unless the lower neighbour is in `S` with a smaller label. -/
theorem slideNext_map_val {S : Finset (ℕ × ℕ)} (hS : IsLowerSet (S : Set (ℕ × ℕ)))
    (hSL : S ⊆ L) {T : ℕ × ℕ → ℕ} (hinj : Set.InjOn T S) {g : L → ℕ}
    (hg : ∀ x : L, x.1 ∈ S → g x = T x.1) (t : L) :
    (slideNext (region L S) g t).map Subtype.val =
      if (t.1.1, t.1.2 + 1) ∈ S then
        if (t.1.1 + 1, t.1.2) ∈ S ∧ T (t.1.1 + 1, t.1.2) < T (t.1.1, t.1.2 + 1) then
          some (t.1.1 + 1, t.1.2) else some (t.1.1, t.1.2 + 1)
      else if (t.1.1 + 1, t.1.2) ∈ S then some (t.1.1 + 1, t.1.2) else none := by
  classical
  have key := mem_cover_iff hS hSL t
  rw [slideNext]
  split
  · rename_i hne
    obtain ⟨hmem, hmin⟩ := Classical.choose_spec (exists_min_image _ g hne)
    set u := Classical.choose (exists_min_image _ g hne)
    rw [mem_filter, key] at hmem
    have hmin' : ∀ v : L, v.1 ∈ S → (v.1 = (t.1.1, t.1.2 + 1) ∨ v.1 = (t.1.1 + 1, t.1.2)) →
        g u ≤ g v := fun v hv h => hmin v (mem_filter.2 ((key v).2 ⟨hv, h⟩))
    rw [Option.map_some]
    obtain ⟨huS, hu1 | hu1⟩ := hmem
    · have hrS : (t.1.1, t.1.2 + 1) ∈ S := hu1 ▸ huS
      rw [if_pos hrS]
      split_ifs with hd
      · exfalso
        have := hmin' ⟨_, hSL hd.1⟩ hd.1 (Or.inr rfl)
        rw [hg u huS, hg _ hd.1, hu1] at this
        exact absurd hd.2 (not_lt.2 this)
      · rw [hu1]
    · have hdS : (t.1.1 + 1, t.1.2) ∈ S := hu1 ▸ huS
      by_cases hrS : (t.1.1, t.1.2 + 1) ∈ S
      · have hle := hmin' ⟨_, hSL hrS⟩ hrS (Or.inl rfl)
        rw [hg u huS, hg _ hrS, hu1] at hle
        have hne' : T (t.1.1 + 1, t.1.2) ≠ T (t.1.1, t.1.2 + 1) := fun h => by
          have := hinj hdS hrS h
          simp only [Prod.mk.injEq] at this
          omega
        rw [if_pos hrS, if_pos ⟨hdS, lt_of_le_of_ne hle hne'⟩, hu1]
      · rw [if_neg hrS, if_pos hdS, hu1]
  · rename_i hne
    have hr : (t.1.1, t.1.2 + 1) ∉ S := fun h =>
      hne ⟨⟨_, hSL h⟩, mem_filter.2 ((key _).2 ⟨h, Or.inl rfl⟩)⟩
    have hd : (t.1.1 + 1, t.1.2) ∉ S := fun h =>
      hne ⟨⟨_, hSL h⟩, mem_filter.2 ((key _).2 ⟨h, Or.inr rfl⟩)⟩
    rw [if_neg hr, if_neg hd, Option.map_none]

/-- If `t` has no successor under `slideNext`, its promotion chain is `[t]`. -/
theorem promotionChain_of_none {R : Finset L} {g : L → ℕ} {t : L} (h : slideNext R g t = none)
    (k : ℕ) : promotionChain R g k t = [t] := by
  cases k with
  | zero => rfl
  | succ k => simp only [promotionChain, h]

/-- If `u` is the successor of `t` under `slideNext`, the promotion chain of `t` of length
`k + 1` is `t` followed by the promotion chain of `u` of length `k`. -/
theorem promotionChain_succ_of_some {R : Finset L} {g : L → ℕ} {t u : L}
    (h : slideNext R g t = some u) (k : ℕ) :
    promotionChain R g (k + 1) t = t :: promotionChain R g k u := by
  simp only [promotionChain, h]

/-- Every cell lies on its own promotion chain. -/
theorem mem_promotionChain_self (R : Finset L) (g : L → ℕ) (k : ℕ) (t : L) :
    t ∈ promotionChain R g k t := by
  cases k with
  | zero => simp [promotionChain]
  | succ k =>
    simp only [promotionChain]
    split <;> simp

end Chain

/-! ### The slide into `(0, 0)` follows the promotion chain -/

section Slide

/-- If neither the right nor the lower neighbour of `c` lies in `D`, the inner slide into the
hole `c` stops at once, leaving `c` and the filling `f` unchanged. -/
theorem innerSlideAux_eq_of_notMem {D : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hr : (c.1, c.2 + 1) ∉ D)
    (hd : (c.1 + 1, c.2) ∉ D) (k : ℕ) (f : ℕ × ℕ → ℕ) : innerSlideAux D k c f = (c, f) := by
  cases k with
  | zero => rfl
  | succ k => simp only [innerSlideAux, hr, hd, if_false]

/-- A cell is strictly below its right neighbour in the product order. -/
theorem lt_right (c : ℕ × ℕ) : c < (c.1, c.2 + 1) :=
  Prod.lt_iff.2 (Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩)

/-- A cell is strictly below its lower neighbour in the product order. -/
theorem lt_down (c : ℕ × ℕ) : c < (c.1 + 1, c.2) :=
  Prod.lt_iff.2 (Or.inl ⟨Nat.lt_succ_self _, le_rfl⟩)

open Classical in
/-- If `u ∈ S` and `c < u`, then fewer elements of `S` lie strictly above `u` than strictly
above `c`. -/
theorem card_filter_lt_lt {S : Finset (ℕ × ℕ)} {c u : ℕ × ℕ} (hu : u ∈ S) (hcu : c < u) :
    (S.filter (u < ·)).card < (S.filter (c < ·)).card := by
  refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨u, mem_filter.2 ⟨hu, hcu⟩, ?_⟩)
  · intro y hy
    rw [mem_filter] at hy ⊢
    exact ⟨hy.1, hcu.trans hy.2⟩
  · simp

variable {L : Finset (ℕ × ℕ)} [DecidableEq L]

/-- On a lower set `S` labelled injectively by `T`, a successor `u` of `c` under `slideNext` is a
cell of `S` strictly above `c`. -/
theorem slideNext_some {S : Finset (ℕ × ℕ)} (hS : IsLowerSet (S : Set (ℕ × ℕ)))
    (hSL : S ⊆ L) {T : ℕ × ℕ → ℕ} (hinj : Set.InjOn T S) {g : L → ℕ}
    (hg : ∀ x : L, x.1 ∈ S → g x = T x.1) {c u : L} (hsn : slideNext (region L S) g c = some u) :
    u.1 ∈ S ∧ c.1 < u.1 := by
  have hm := slideNext_map_val hS hSL hinj hg c
  rw [hsn, Option.map_some] at hm
  split_ifs at hm with hr hd hd'
  · rw [Option.some.inj hm]
    exact ⟨hd.1, lt_down _⟩
  · rw [Option.some.inj hm]
    exact ⟨hr, lt_right _⟩
  · rw [Option.some.inj hm]
    exact ⟨hd', lt_down _⟩

/-- On a lower set `S` labelled injectively by `T`, if `c` has no successor under `slideNext`,
then neither the right nor the lower neighbour of `c` lies in `S`. -/
theorem notMem_of_slideNext_eq_none {S : Finset (ℕ × ℕ)} (hS : IsLowerSet (S : Set (ℕ × ℕ)))
    (hSL : S ⊆ L) {T : ℕ × ℕ → ℕ} (hinj : Set.InjOn T S) {g : L → ℕ}
    (hg : ∀ x : L, x.1 ∈ S → g x = T x.1) {c : L} (hsn : slideNext (region L S) g c = none) :
    (c.1.1, c.1.2 + 1) ∉ S ∧ (c.1.1 + 1, c.1.2) ∉ S := by
  have hm := slideNext_map_val hS hSL hinj hg c
  rw [hsn, Option.map_none] at hm
  split_ifs at hm with hr hd hd'
  exact ⟨hr, hd'⟩

/-- One step of the inner slide into the hole `c` moves the hole to the successor of `c` in the
promotion chain. -/
theorem innerSlideAux_succ_of_slideNext {S : Finset (ℕ × ℕ)}
    (hS : IsLowerSet (S : Set (ℕ × ℕ))) (hSL : S ⊆ L) {T : ℕ × ℕ → ℕ}
    (hT : ∀ x ∈ S, ∀ y ∈ S, x < y → T x < T y) (hinj : Set.InjOn T S) {g : L → ℕ}
    (hg : ∀ x : L, x.1 ∈ S → g x = T x.1) {c u : L} (hc : c.1 ∈ S)
    (hsn : slideNext (region L S) g c = some u) {f : ℕ × ℕ → ℕ}
    (hf : ∀ y ∈ S, c.1 < y → f y = T y - 1) (k : ℕ) :
    innerSlideAux (S.erase (0, 0)) (k + 1) c.1 f =
      innerSlideAux (S.erase (0, 0)) k u.1 (Function.update f c.1 (f u.1)) := by
  have hm := slideNext_map_val hS hSL hinj hg c
  rw [hsn, Option.map_some] at hm
  have hr0 : (c.1.1, c.1.2 + 1) ≠ (0, 0) := by simp
  have hd0 : (c.1.1 + 1, c.1.2) ≠ (0, 0) := by simp
  rw [innerSlideAux]
  simp only [mem_erase, ne_eq, hr0, hd0, not_false_eq_true, true_and]
  by_cases hr : (c.1.1, c.1.2 + 1) ∈ S <;> by_cases hd : (c.1.1 + 1, c.1.2) ∈ S
  · have hcond : f (c.1.1 + 1, c.1.2) < f (c.1.1, c.1.2 + 1) ↔
        T (c.1.1 + 1, c.1.2) < T (c.1.1, c.1.2 + 1) := by
      have h1 := hT _ hc _ hr (lt_right _)
      have h2 := hT _ hc _ hd (lt_down _)
      rw [hf _ hr (lt_right _), hf _ hd (lt_down _)]
      omega
    simp only [hr, hd, true_and, if_true, hcond] at hm ⊢
    split_ifs at hm ⊢ <;> rw [Option.some.inj hm]
  · simp only [hr, hd, false_and, if_true, if_false] at hm ⊢
    rw [Option.some.inj hm]
  · simp only [hr, hd, if_true, if_false] at hm ⊢
    rw [Option.some.inj hm]
  · simp only [hr, hd, if_false] at hm
    cases hm

/-- The end of the promotion chain is the end of the slide. -/
theorem chain_of_none {S : Finset (ℕ × ℕ)} (hS : IsLowerSet (S : Set (ℕ × ℕ)))
    (hSL : S ⊆ L) {T : ℕ × ℕ → ℕ} (hinj : Set.InjOn T S) {g : L → ℕ}
    (hg : ∀ x : L, x.1 ∈ S → g x = T x.1) {c : L} (hsn : slideNext (region L S) g c = none)
    (k k' : ℕ) (f : ℕ × ℕ → ℕ) (x : L) :
    (x ∈ promotionChain (region L S) g k' c → ∀ u, slideNext (region L S) g x = some u →
      x.1 ≠ (innerSlideAux (S.erase (0, 0)) k c.1 f).1 ∧
        (innerSlideAux (S.erase (0, 0)) k c.1 f).2 x.1 = T u.1 - 1) ∧
      (x ∈ promotionChain (region L S) g k' c → slideNext (region L S) g x = none →
        x.1 = (innerSlideAux (S.erase (0, 0)) k c.1 f).1) ∧
      (x ∉ promotionChain (region L S) g k' c →
        x.1 ≠ (innerSlideAux (S.erase (0, 0)) k c.1 f).1 ∧
          (innerSlideAux (S.erase (0, 0)) k c.1 f).2 x.1 = f x.1) := by
  obtain ⟨hr, hd⟩ := notMem_of_slideNext_eq_none hS hSL hinj hg hsn
  rw [innerSlideAux_eq_of_notMem (fun h => hr (mem_of_mem_erase h))
    (fun h => hd (mem_of_mem_erase h)), promotionChain_of_none hsn, List.mem_singleton]
  refine ⟨?_, fun h _ => by rw [h], fun h => ⟨fun h' => h (Subtype.ext h'), rfl⟩⟩
  rintro rfl u hu
  rw [hsn] at hu
  cases hu

open Classical in
/-- The inner slide from the hole `c` on the cells `S \ {(0, 0)}`, entries `T - 1` beyond the
hole, runs along the promotion chain of `c` in `S` labelled by `T`: at a cell of the chain with a
successor `u` the slide leaves `T u - 1`, the last cell of the chain is the final hole, and off
the chain the entries are unchanged. -/
theorem innerSlideAux_promotionChain {S : Finset (ℕ × ℕ)} (hS : IsLowerSet (S : Set (ℕ × ℕ)))
    (hSL : S ⊆ L) {T : ℕ × ℕ → ℕ} (hT : ∀ x ∈ S, ∀ y ∈ S, x < y → T x < T y)
    (hinj : Set.InjOn T S) {g : L → ℕ} (hg : ∀ x : L, x.1 ∈ S → g x = T x.1) (k : ℕ) :
    ∀ (k' : ℕ) (c : L), c.1 ∈ S → (S.filter (c.1 < ·)).card ≤ k →
      (S.filter (c.1 < ·)).card ≤ k' → ∀ f : ℕ × ℕ → ℕ, (∀ y ∈ S, c.1 < y → f y = T y - 1) →
      ∀ x : L,
        (x ∈ promotionChain (region L S) g k' c → ∀ u, slideNext (region L S) g x = some u →
          x.1 ≠ (innerSlideAux (S.erase (0, 0)) k c.1 f).1 ∧
            (innerSlideAux (S.erase (0, 0)) k c.1 f).2 x.1 = T u.1 - 1) ∧
        (x ∈ promotionChain (region L S) g k' c → slideNext (region L S) g x = none →
          x.1 = (innerSlideAux (S.erase (0, 0)) k c.1 f).1) ∧
        (x ∉ promotionChain (region L S) g k' c →
          x.1 ≠ (innerSlideAux (S.erase (0, 0)) k c.1 f).1 ∧
            (innerSlideAux (S.erase (0, 0)) k c.1 f).2 x.1 = f x.1) := by
  induction k with
  | zero =>
    intro k' c hc hk _ f _ x
    rcases hsn : slideNext (region L S) g c with _ | u
    · exact chain_of_none hS hSL hinj hg hsn 0 k' f x
    · exfalso
      obtain ⟨huS, hcu⟩ := slideNext_some hS hSL hinj hg hsn
      have : 0 < (S.filter (c.1 < ·)).card := card_pos.2 ⟨u.1, mem_filter.2 ⟨huS, hcu⟩⟩
      omega
  | succ k ih =>
    intro k' c hc hk hk' f hf x
    rcases hsn : slideNext (region L S) g c with _ | u
    · exact chain_of_none hS hSL hinj hg hsn (k + 1) k' f x
    obtain ⟨huS, hcu⟩ := slideNext_some hS hSL hinj hg hsn
    have hlt := card_filter_lt_lt huS hcu
    obtain ⟨k', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    rw [promotionChain_succ_of_some hsn,
      innerSlideAux_succ_of_slideNext hS hSL hT hinj hg hc hsn hf]
    have hf1 : ∀ y ∈ S, u.1 < y → Function.update f c.1 (f u.1) y = T y - 1 := fun y hy huy => by
      rw [Function.update_of_ne (ne_of_gt (hcu.trans huy))]
      exact hf y hy (hcu.trans huy)
    have IH := ih k' u huS (by omega) (by omega) _ hf1
    have hfc : Function.update f c.1 (f u.1) c.1 = T u.1 - 1 := by
      rw [Function.update_self, hf u.1 huS hcu]
    refine ⟨?_, ?_, ?_⟩
    · intro hx u' hu'
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hsn] at hu'
        cases hu'
        by_cases hcr : x ∈ promotionChain (region L S) g k' u
        · exact (IH x).1 hcr u hsn
        · obtain ⟨h1, h2⟩ := (IH x).2.2 hcr
          exact ⟨h1, h2.trans hfc⟩
      · exact (IH x).1 hx u' hu'
    · intro hx hn
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hsn] at hn
        cases hn
      · exact (IH x).2.1 hx hn
    · intro hx
      rw [List.mem_cons, not_or] at hx
      obtain ⟨h1, h2⟩ := (IH x).2.2 hx.2
      exact ⟨h1, h2.trans (Function.update_of_ne (fun h => hx.1 (Subtype.ext h)) _ _)⟩

/-- On a lower set `S`, the slide into `(0, 0)` of the cells `S \ {(0, 0)}` with the entries
`T - 1` is the inner slide into the hole `(0, 0)`. -/
theorem slideRun_mk'_erase_zero {S : Finset (ℕ × ℕ)} (hS : IsLowerSet (S : Set (ℕ × ℕ)))
    (T : ℕ × ℕ → ℕ) :
    slideRun (SkewFilling.mk' (S.erase (0, 0)) fun c => T c - 1) (0, 0) =
      innerSlideAux (S.erase (0, 0)) (S.erase (0, 0)).card (0, 0)
        (SkewFilling.mk' (S.erase (0, 0)) fun c => T c - 1).entry := by
  set F := SkewFilling.mk' (S.erase (0, 0)) fun c => T c - 1
  unfold slideRun
  split_ifs with h
  · rfl
  · have h' : (1, 0) ∉ S.erase (0, 0) ∧ (0, 1) ∉ S.erase (0, 0) := by
      simpa [F, SkewFilling.mk', not_or] using h
    have hD : S.erase (0, 0) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hy0, hyS⟩ := mem_erase.1 hy
      have : (1, 0) ≤ y ∨ (0, 1) ≤ y := by
        obtain ⟨a, b⟩ := y
        simp only [Prod.mk_le_mk, ne_eq, Prod.mk.injEq] at hy0 ⊢
        omega
      rcases this with h1 | h1
      · exact h'.1 (mem_erase.2 ⟨by simp, hS h1 hyS⟩)
      · exact h'.2 (mem_erase.2 ⟨by simp, hS h1 hyS⟩)
    change outerSlideAux (S.erase (0, 0)) (S.erase (0, 0)).card (0, 0) F.entry = _
    rw [hD, card_empty]
    rfl

/-- **One promotion is one `Δ`.** Let `S` be a lower set of cells of `L` containing `(0, 0)`,
labelled by `T`, strictly increasing and injective on `S`, and let `g` agree with `T` on `S`.
Then the promotion of `g` on the region `S` is, on `S`, the slide into `(0, 0)` of the cells
`S \ {(0, 0)}` with the entries `T - 1`, with the label `#S - 1` at the box it vacates; off `S`
it is `g`. -/
theorem promoteOn_region {S : Finset (ℕ × ℕ)} (hS : IsLowerSet (S : Set (ℕ × ℕ)))
    (hSL : S ⊆ L) (h00 : (0, 0) ∈ S) {T : ℕ × ℕ → ℕ}
    (hT : ∀ x ∈ S, ∀ y ∈ S, x < y → T x < T y) (hinj : Set.InjOn T S) {g : L → ℕ}
    (hg : ∀ x : L, x.1 ∈ S → g x = T x.1) (x : L) :
    promoteOn (region L S) g x =
      if x.1 ∈ S then
        if x.1 = (slideRun (SkewFilling.mk' (S.erase (0, 0)) fun c => T c - 1) (0, 0)).1 then
          S.card - 1
        else (slideRun (SkewFilling.mk' (S.erase (0, 0)) fun c => T c - 1) (0, 0)).2 x.1
      else g x := by
  classical
  set F := SkewFilling.mk' (S.erase (0, 0)) fun c => T c - 1 with hF
  have hFe : ∀ y, F.entry y = if y ∈ S.erase (0, 0) then T y - 1 else 0 := fun _ => rfl
  have hrun : slideRun F (0, 0) =
      innerSlideAux (S.erase (0, 0)) (S.erase (0, 0)).card (0, 0) F.entry :=
    slideRun_mk'_erase_zero hS T
  have hne : (region L S).Nonempty := ⟨⟨(0, 0), hSL h00⟩, mem_region.2 h00⟩
  rw [promoteOn, dif_pos hne]
  obtain ⟨hm, hmin⟩ := Classical.choose_spec (exists_min_image (region L S) g hne)
  set t1 := Classical.choose (exists_min_image (region L S) g hne)
  have ht1 : t1.1 = (0, 0) := by
    by_contra hne'
    have hlt : ((0, 0) : ℕ × ℕ) < t1.1 :=
      lt_of_le_of_ne (Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩) (Ne.symm hne')
    have h1 := hT _ h00 _ (mem_region.1 hm) hlt
    have h2 : g t1 ≤ T (0, 0) :=
      (hmin _ (mem_region.2 h00)).trans_eq (hg ⟨(0, 0), hSL h00⟩ h00)
    rw [hg _ (mem_region.1 hm)] at h2
    omega
  have hfF : ∀ y ∈ S, t1.1 < y → F.entry y = T y - 1 := fun y hy hty => by
    rw [hFe, if_pos (mem_erase.2 ⟨(ht1 ▸ hty).ne', hy⟩)]
  have hfil : (S.filter (t1.1 < ·)) ⊆ S.erase (0, 0) := fun y hy => by
    rw [mem_filter] at hy
    exact mem_erase.2 ⟨(ht1 ▸ hy.2).ne', hy.1⟩
  have hB := innerSlideAux_promotionChain hS hSL hT hinj hg (S.erase (0, 0)).card
    (region L S).card t1 (ht1 ▸ h00) (card_le_card hfil)
    (by rw [card_region hSL]; exact card_le_card (filter_subset _ _)) F.entry hfF x
  rw [ht1] at hB
  rw [hrun]
  by_cases hx : x.1 ∈ S
  · rw [if_pos (mem_region.2 hx), if_pos hx]
    by_cases hc : x ∈ promotionChain (region L S) g (region L S).card t1
    · rw [if_pos hc]
      rcases hsx : slideNext (region L S) g x with _ | u
      · rw [if_pos (hB.2.1 hc hsx), card_region hSL]
      · obtain ⟨h1, h2⟩ := hB.1 hc u hsx
        rw [if_neg h1, h2]
        exact congrArg (· - 1) (hg u (slideNext_some hS hSL hinj hg hsx).1)
    · rw [if_neg hc]
      obtain ⟨h1, h2⟩ := hB.2.2 hc
      have hx0 : x.1 ≠ (0, 0) := fun h => hc <| by
        rw [show x = t1 from Subtype.ext (h.trans ht1.symm)]
        exact mem_promotionChain_self _ _ _ _
      rw [if_neg h1, h2, hFe, if_pos (mem_erase.2 ⟨hx0, hx⟩), hg x hx]
  · rw [if_neg (mt mem_region.1 hx), if_neg hx]

end Slide

/-! ### Standard tableaux of straight shape -/

section Tableau

/-- A standard Young tableau, read as a filling, is a standard tableau. -/
theorem isStandard_ofSSYT {lam : YoungDiagram} (Q : StandardYoungTableau lam) :
    (SkewFilling.ofSSYT Q.1).IsStandard := by
  have he : ∀ c ∈ lam.cells, (SkewFilling.ofSSYT Q.1).entry c = Q.1 c.1 c.2 :=
    fun c hc => if_pos hc
  refine ⟨⟨⟨lam, ⊥, bot_le, by simp [SkewFilling.ofSSYT, SkewFilling.mk']⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro i j j' h1 h2 hjj
    rw [he _ h1, he _ h2]
    exact StandardYoungTableau.entry_lt_of_le (T := Q) ((YoungDiagram.mem_cells _).1 h2)
      (Prod.mk_le_mk.2 ⟨le_rfl, hjj.le⟩) (by simp only [ne_eq, Prod.mk.injEq]; omega)
  · intro i i' j h1 h2 hii
    rw [he _ h1, he _ h2]
    exact StandardYoungTableau.entry_lt_of_le (T := Q) ((YoungDiagram.mem_cells _).1 h2)
      (Prod.mk_le_mk.2 ⟨hii.le, le_rfl⟩) (by simp only [ne_eq, Prod.mk.injEq]; omega)
  · intro x hx y hy h
    rw [he _ hx, he _ hy] at h
    exact Q.eq_of_entry_eq_of_mem_cells hx hy h
  · ext k
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [he c hc]
      exact Q.entry_lt_card_cells hc
    · intro hk
      obtain ⟨c, hc, hck⟩ := StandardYoungTableau.exists_entry_eq Q hk
      exact ⟨c, hc, by rw [he c hc, hck]⟩

end Tableau

/-! ### One promotion on the cells of a standard tableau is one `Δ` -/

section Delta

variable {L : Finset (ℕ × ℕ)} [DecidableEq L]

/-- Let `T` be a standard tableau of straight shape with cells in `L`, and let `Δ` vacate the cell
`h` of `T`. Labelling the cells of `T` by `T` and the others by `E`, with `E h = #T - 1`, one
promotion on the cells of `T` labels the cells of `Δ(T)` by `Δ(T)` and the others by `E`. -/
theorem promoteOn_delta {T : SkewFilling} (hT : T.IsStandard) (hTs : T.IsStraight)
    (hTL : T.cells ⊆ L) {h : ℕ × ℕ} (hh : h ∈ T.cells) (hcells : (delta T).cells = T.cells.erase h)
    {E : ℕ × ℕ → ℕ} (hE : E h = T.cells.card - 1) :
    promoteOn (region L T.cells) (fun x => if x.1 ∈ T.cells then T.entry x.1 else E x.1) =
      fun x => if x.1 ∈ (delta T).cells then (delta T).entry x.1 else E x.1 := by
  have h00 : ((0, 0) : ℕ × ℕ) ∈ T.cells :=
    hTs (Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩) hh
  set F := SkewFilling.mk' (T.cells.erase (0, 0)) fun c => T.entry c - 1 with hF
  have hdc : (delta T).cells = T.cells.erase (slideRun F (0, 0)).1 := by
    change ((insert (0, 0) (T.cells.erase (0, 0))).erase _) = _
    rw [insert_erase h00]
    rfl
  have hde : ∀ y, (delta T).entry y =
      if y ∈ (delta T).cells then (slideRun F (0, 0)).2 y else 0 := fun _ => rfl
  have hhd : h ∉ (delta T).cells := by rw [hcells]; exact notMem_erase _ _
  have hhole : h = (slideRun F (0, 0)).1 := by
    by_contra hne
    rw [hdc, mem_erase] at hhd
    exact hhd ⟨hne, hh⟩
  funext x
  rw [promoteOn_region (g := fun x : L => if x.1 ∈ T.cells then T.entry x.1 else E x.1) hTs hTL
    h00 (fun x _ y hy hxy => entry_lt_of_lt hT.1 (hTs hxy.le hy) hy hxy) hT.1.injOn
    (fun x hx => if_pos hx) x,
    ← hF, ← hhole]
  by_cases hx : x.1 ∈ T.cells
  · rw [if_pos hx]
    by_cases hxh : x.1 = h
    · rw [if_pos hxh, if_neg (by rwa [hxh]), hxh, hE]
    · have hxd : x.1 ∈ (delta T).cells := by rw [hcells]; exact mem_erase.2 ⟨hxh, hx⟩
      rw [if_neg hxh, if_pos hxd, hde, if_pos hxd]
  · rw [if_neg hx, if_neg hx, if_neg (fun h' => hx (by
      rw [hcells] at h'
      exact mem_of_mem_erase h'))]

/-- In the setting of `promoteOn_delta`, the cells whose label after one promotion is not the
largest one, `#T - 1`, are the cells of `Δ(T)`. -/
theorem filter_promoteOn_delta {T : SkewFilling} (hT : T.IsStandard) (hTs : T.IsStraight)
    (hdT : (delta T).IsStandard) (hTL : T.cells ⊆ L) {h : ℕ × ℕ} (hh : h ∈ T.cells)
    (hcells : (delta T).cells = T.cells.erase h) {E : ℕ × ℕ → ℕ} (hE : E h = T.cells.card - 1) :
    (region L T.cells).filter (fun x => promoteOn (region L T.cells)
        (fun x => if x.1 ∈ T.cells then T.entry x.1 else E x.1) x + 1 < (region L T.cells).card) =
      region L (delta T).cells := by
  ext x
  rw [promoteOn_delta hT hTs hTL hh hcells hE]
  simp only [mem_filter, mem_region, card_region hTL]
  constructor
  · rintro ⟨hx, hv⟩
    by_contra hxd
    have hxh : x.1 = h := by
      by_contra hxh
      exact hxd (by rw [hcells]; exact mem_erase.2 ⟨hxh, hx⟩)
    rw [if_neg hxd, hxh, hE] at hv
    omega
  · intro hxd
    refine ⟨mem_of_mem_erase (by rwa [hcells] at hxd), ?_⟩
    rw [if_pos hxd]
    have : (delta T).entry x.1 < (delta T).cells.card := by
      rw [← mem_range, ← hdT.2]
      exact mem_image_of_mem _ hxd
    rw [hcells, card_erase_of_mem hh] at this
    omega

end Delta

/-! ### The bridge -/

/-- The iterates of `Δ` on a standard tableau `Q` of straight shape with `N` cells: for `i ≤ N`,
`Δ^i(Q)` is a standard tableau of straight shape with `N - i` cells, all cells of `Q`. -/
theorem iterate_delta
    (isStandard_delta : ∀ {Q : SkewFilling}, Q.IsStandard → Q.IsStraight → Q.cells.Nonempty →
      (EnumerativeCombinatorics.delta Q).IsStandard ∧
        (EnumerativeCombinatorics.delta Q).IsStraight ∧
        ∃ h ∈ Q.cells, (EnumerativeCombinatorics.delta Q).cells = Q.cells.erase h)
    {Q : SkewFilling} (hQ : Q.IsStandard) (hQs : Q.IsStraight) :
    ∀ i ≤ Q.cells.card, (delta^[i] Q).IsStandard ∧ (delta^[i] Q).IsStraight ∧
      (delta^[i] Q).cells.card = Q.cells.card - i ∧ (delta^[i] Q).cells ⊆ Q.cells := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨hQ, hQs, rfl, subset_rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨hst, hs, hcard, hsub⟩ := ih (by omega)
    obtain ⟨hst', hs', h, hh, hcells⟩ :=
      isStandard_delta hst hs (card_pos.1 (by omega))
    rw [Function.iterate_succ_apply']
    refine ⟨hst', hs', ?_, ?_⟩
    · rw [hcells, card_erase_of_mem hh, hcard]
      omega
    · rw [hcells]
      exact (erase_subset _ _).trans hsub

/-- If the `(i + 1)`-st application of `Δ` to `Q` vacates the cell `h`, then `evac(Q)` labels `h`
by `N - 1 - i`, where `N` is the number of cells of `Q`. -/
theorem evac_entry_eq_of_mem_iterate_delta {Q : SkewFilling} {N i : ℕ}
    (hlt : ∀ j ≤ N, ∀ x ∈ Q.cells, (evac Q).entry x < j ↔ x ∈ (delta^[N - j] Q).cells)
    (hi : i < N) {h : ℕ × ℕ} (hh : h ∈ (delta^[i] Q).cells) (hh' : h ∉ (delta^[i + 1] Q).cells)
    (hhQ : h ∈ Q.cells) : (evac Q).entry h = N - 1 - i := by
  have h1 := (hlt (N - i) (by omega) h hhQ).2 (by rwa [Nat.sub_sub_self hi.le])
  have h2 : ¬ (evac Q).entry h < N - i - 1 := by
    rwa [hlt (N - i - 1) (by omega) h hhQ, show N - (N - i - 1) = i + 1 by omega]
  omega

/-- Evacuation by jeu de taquin is the evacuation of Volume 1 (pp. 425-426; Definition A1.2.8 and
Section 3.20 of Volume 1): for a standard Young tableau `Q` of shape `λ`, the entry of
`evac(Q)` in each cell `c` of `λ` is the label of `c` in the evacuation `Qε` of `Q`, viewed as a
linear extension of the poset of cells of `λ` (ordered componentwise). Both use the labels
`0, …, |λ| - 1`. -/
@[enumerative_combinatorics "lem_7A1_2_p426_evac_bridge"]
theorem evac_ofSSYT_entry {lam : YoungDiagram} (Q : StandardYoungTableau lam) (c : lam.cells) :
    (evac (SkewFilling.ofSSYT Q.1)).entry c =
      evacuation (fun x : lam.cells => Q.1 x.1.1 x.1.2) c := by
  set Qf := SkewFilling.ofSSYT Q.1
  have hQf : Qf.IsStandard := isStandard_ofSSYT Q
  have hQs : Qf.IsStraight := lam.isLowerSet
  have hN : Qf.cells.card = lam.cells.card := rfl
  obtain ⟨-, -, hlt⟩ := evac_entry_lt_iff hQf hQs
  have hit := iterate_delta SkewFilling.IsStandard.delta hQf hQs
  rw [hN] at hit hlt
  set N := lam.cells.card
  set G : ℕ → lam.cells → ℕ := fun i x =>
    if x.1 ∈ (delta^[i] Qf).cells then (delta^[i] Qf).entry x.1 else (evac Qf).entry x.1 with hG
  have hstep : ∀ i ≤ N, evacuation (fun x : lam.cells => Q.1 x.1.1 x.1.2) =
      evacuateOn (N - i) (region lam.cells (delta^[i] Qf).cells) (G i) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hu : (univ : Finset lam.cells) = region lam.cells (delta^[0] Qf).cells := by
        ext x
        simp only [mem_univ, true_iff, mem_region, Function.iterate_zero, id]
        exact x.2
      have hg : (fun x : lam.cells => Q.1 x.1.1 x.1.2) = G 0 := by
        funext x
        change Q.1 x.1.1 x.1.2 = if x.1 ∈ (delta^[0] Qf).cells then (delta^[0] Qf).entry x.1
          else (evac Qf).entry x.1
        rw [if_pos (show x.1 ∈ (delta^[0] Qf).cells from x.2)]
        exact (if_pos x.2).symm
      rw [evacuation, Fintype.card_coe, hu, hg]
      rfl
    | succ i ih =>
      intro hi
      rw [ih (by omega), show N - i = N - (i + 1) + 1 by omega, evacuateOn]
      obtain ⟨hTst, hTs, hTcard, hTsub⟩ := hit i (by omega)
      replace hTsub : (delta^[i] Qf).cells ⊆ lam.cells := hTsub
      obtain ⟨hst', -, h, hh, hcells⟩ := hTst.delta hTs (card_pos.1 (by omega))
      have hsucc : delta^[i + 1] Qf = delta (delta^[i] Qf) := Function.iterate_succ_apply' _ _ _
      have hev : (evac Qf).entry h = (delta^[i] Qf).cells.card - 1 := by
        rw [evac_entry_eq_of_mem_iterate_delta hlt (by omega) hh
          (by rw [hsucc, hcells]; exact notMem_erase _ _) (hTsub hh), hTcard]
        omega
      simp only [hG, hsucc]
      rw [filter_promoteOn_delta hTst hTs hst' hTsub hh hcells hev,
        promoteOn_delta hTst hTs hTsub hh hcells hev]
  rw [hstep N le_rfl, Nat.sub_self, evacuateOn]
  obtain ⟨-, -, hcard, -⟩ := hit N le_rfl
  have hempty : (delta^[N] Qf).cells = ∅ := card_eq_zero.1 (by omega)
  change (evac Qf).entry c = G N c
  simp only [hG, hempty, notMem_empty, if_false]

end

/-! ### Evacuation is an involution (Proposition A1.2.9) -/

/-- **Proposition A1.2.9** (p. 426): the map `Q ↦ evac(Q)` is an involution on the standard
tableaux of a given straight shape. If `Q` is a standard tableau of straight shape, then
`evac(Q)` is a standard tableau of the same shape and `evac(evac(Q)) = Q`. -/
@[enumerative_combinatorics "prop_7A1_2_9"]
theorem evac_evac {Q : SkewFilling} (hQ : Q.IsStandard) (hQs : Q.IsStraight) :
    (evac Q).IsStandard ∧ (evac Q).cells = Q.cells ∧ evac (evac Q) = Q :=
  evac_evac_of_evac_ofSSYT_entry evac_ofSSYT_entry hQ hQs

end EnumerativeCombinatorics
