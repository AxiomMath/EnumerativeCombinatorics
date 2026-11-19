/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic

/-!
# The path of a jeu de taquin slide

The mechanics of the sliding processes `innerSlideAux` and `outerSlideAux` of a jeu de taquin
slide (Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2,
pp. 420 and 424). A sliding process is the iteration of one move, `slideStep`: a rule `next`
chooses a box `n` next to the hole `c`, the entry of `n` moves into `c` and the hole moves to `n`;
when `next` chooses nothing the process stands still. When every chosen box is a box of `S`
strictly beyond the hole for a strict order, the holes form a strictly monotone path of distinct
boxes of `S`, so the process stops after at most `#S` moves; after `t` moves each hole `h (s - 1)`
holds the entry of `h s`, and the other boxes of `S` keep their entries.

## Main results

* `innerSlideAux_eq_iterate`, `outerSlideAux_eq_iterate`: the two sliding
  processes are iterations of `slideStep`.
* `innerSlideAux_path_of_not_mem`, `outerSlideAux_path_of_not_mem`: the path
  of the hole from any box `b ∉ S`.
* `innerSlideAux_path`, `outerSlideAux_path`: the path of an inner (outer)
  slide of a tableau into a box marked `•` (`∘`).
* `exists_jdtSlide_path`: the path of the slide of a filling into a box with no box
  of the filling to its left or above it (p. 424).
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### Sliding processes as iterations of one move -/

/-- One move of a sliding process whose moves are chosen by `next`: if `next` chooses the box `n`
for the hole `c` and the entries `f`, the entry of `n` moves into `c` and the hole moves to `n`;
if it chooses nothing, nothing changes. -/
def slideStep (next : ℕ × ℕ → (ℕ × ℕ → ℕ) → Option (ℕ × ℕ))
    (p : (ℕ × ℕ) × (ℕ × ℕ → ℕ)) : (ℕ × ℕ) × (ℕ × ℕ → ℕ) :=
  match next p.1 p.2 with
  | none => p
  | some n => (n, Function.update p.2 p.1 (p.2 n))

/-- A move for which `next` chooses nothing leaves the hole and the entries unchanged. -/
theorem slideStep_of_none {next : ℕ × ℕ → (ℕ × ℕ → ℕ) → Option (ℕ × ℕ)}
    {p : (ℕ × ℕ) × (ℕ × ℕ → ℕ)} (h : next p.1 p.2 = none) : slideStep next p = p := by
  simp [slideStep, h]

/-- A move for which `next` chooses the box `n` moves the hole to `n` and the entry of `n` into
the old hole. -/
theorem slideStep_of_some {next : ℕ × ℕ → (ℕ × ℕ → ℕ) → Option (ℕ × ℕ)}
    {p : (ℕ × ℕ) × (ℕ × ℕ → ℕ)} {n : ℕ × ℕ} (h : next p.1 p.2 = some n) :
    slideStep next p = (n, Function.update p.2 p.1 (p.2 n)) := by
  simp [slideStep, h]

section General

variable {next : ℕ × ℕ → (ℕ × ℕ → ℕ) → Option (ℕ × ℕ)} {S : Finset (ℕ × ℕ)}
  {r : ℕ × ℕ → ℕ × ℕ → Prop} {p : (ℕ × ℕ) × (ℕ × ℕ → ℕ)}

/-- After a move chosen as `n`, the hole is `n`. -/
theorem iterate_succ_fst_of_some {t : ℕ} {n : ℕ × ℕ}
    (hn : next ((slideStep next)^[t] p).1 ((slideStep next)^[t] p).2 = some n) :
    ((slideStep next)^[t + 1] p).1 = n := by
  rw [Function.iterate_succ_apply', slideStep_of_some hn]

/-- Once the process stands still, it stands still for ever. -/
theorem iterate_eq_of_none {m k : ℕ}
    (hm : next ((slideStep next)^[m] p).1 ((slideStep next)^[m] p).2 = none) (hk : m ≤ k) :
    (slideStep next)^[k] p = (slideStep next)^[m] p := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [Function.iterate_succ_apply', ih, slideStep_of_none hm]

variable (hnext : ∀ c f n, next c f = some n → n ∈ S ∧ r c n)

include hnext

/-- While the process moves, the holes after `1, …, t` moves are boxes of `S`. -/
theorem iterate_fst_mem {t : ℕ}
    (hmov : ∀ s < t, next ((slideStep next)^[s] p).1 ((slideStep next)^[s] p).2 ≠ none)
    {s : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) : ((slideStep next)^[s] p).1 ∈ S := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp (hmov s (by omega))
  rw [iterate_succ_fst_of_some hn]
  exact (hnext _ _ _ hn).1

/-- Each move takes the hole strictly beyond it. -/
theorem rel_iterate_succ {t : ℕ}
    (hmov : ∀ s < t, next ((slideStep next)^[s] p).1 ((slideStep next)^[s] p).2 ≠ none)
    {s : ℕ} (hst : s < t) :
    r ((slideStep next)^[s] p).1 ((slideStep next)^[s + 1] p).1 := by
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp (hmov s hst)
  rw [iterate_succ_fst_of_some hn]
  exact (hnext _ _ _ hn).2

/-- While the process moves, its holes are strictly monotone. -/
theorem rel_iterate_of_lt (htrans : ∀ x y z, r x y → r y z → r x z) {t : ℕ}
    (hmov : ∀ s < t, next ((slideStep next)^[s] p).1 ((slideStep next)^[s] p).2 ≠ none)
    {s s' : ℕ} (hss' : s < s') (hs't : s' ≤ t) :
    r ((slideStep next)^[s] p).1 ((slideStep next)^[s'] p).1 := by
  induction s', hss' using Nat.le_induction with
  | base => exact rel_iterate_succ hnext hmov (by omega)
  | succ k hk ih =>
    exact htrans _ _ _ (ih (by omega)) (rel_iterate_succ hnext hmov (by omega))

/-- While the process moves, its holes are distinct: two holes after different numbers of moves
`≤ t` differ. -/
theorem iterate_fst_ne (htrans : ∀ x y z, r x y → r y z → r x z) (hirr : ∀ x, ¬r x x)
    {t : ℕ}
    (hmov : ∀ s < t, next ((slideStep next)^[s] p).1 ((slideStep next)^[s] p).2 ≠ none)
    {s s' : ℕ} (hss' : s ≠ s') (hs : s ≤ t) (hs' : s' ≤ t) :
    ((slideStep next)^[s] p).1 ≠ ((slideStep next)^[s'] p).1 := by
  intro heq
  rcases Nat.lt_or_gt_of_ne hss' with h | h
  · have := rel_iterate_of_lt hnext htrans hmov h hs'
    rw [heq] at this
    exact hirr _ this
  · have := rel_iterate_of_lt hnext htrans hmov h hs
    rw [heq] at this
    exact hirr _ this

/-- The process moves at most `#S` times in a row, since its holes are distinct boxes of `S`. -/
theorem le_card_of_moving (htrans : ∀ x y z, r x y → r y z → r x z) (hirr : ∀ x, ¬r x x)
    {t : ℕ}
    (hmov : ∀ s < t, next ((slideStep next)^[s] p).1 ((slideStep next)^[s] p).2 ≠ none) :
    t ≤ S.card := by
  have hinj : Set.InjOn (fun s => ((slideStep next)^[s] p).1) (Finset.Icc 1 t : Set ℕ) := by
    intro s hs s' hs' heq
    simp only [coe_Icc, Set.mem_Icc] at hs hs'
    by_contra hne
    exact iterate_fst_ne hnext htrans hirr hmov hne hs.2 hs'.2 heq
  have := Finset.card_le_card_of_injOn _
    (fun s hs => iterate_fst_mem hnext hmov (mem_Icc.mp hs).1 (mem_Icc.mp hs).2) hinj
  simpa using this

/-- The process stops after at most `#S` moves. -/
theorem exists_stop (htrans : ∀ x y z, r x y → r y z → r x z) (hirr : ∀ x, ¬r x x) :
    ∃ m ≤ S.card,
      (∀ t < m, next ((slideStep next)^[t] p).1 ((slideStep next)^[t] p).2 ≠ none) ∧
      next ((slideStep next)^[m] p).1 ((slideStep next)^[m] p).2 = none := by
  classical
  have hex : ∃ m, next ((slideStep next)^[m] p).1 ((slideStep next)^[m] p).2 = none := by
    by_contra hne
    simp only [not_exists] at hne
    have := le_card_of_moving (t := S.card + 1) hnext htrans hirr fun s _ => hne s
    omega
  exact ⟨Nat.find hex, le_card_of_moving hnext htrans hirr fun t ht => Nat.find_min hex ht,
    fun t ht => Nat.find_min hex ht, Nat.find_spec hex⟩

/-- The entries while the process moves, starting from a hole `p.1 ∉ S`: after `t` moves the
hole `h (s - 1)` holds the original entry of `h s` for `1 ≤ s ≤ t`, and every box of `S` other
than `h 1, …, h t` keeps its entry. -/
theorem iterate_entry (htrans : ∀ x y z, r x y → r y z → r x z) (hirr : ∀ x, ¬r x x)
    (hp : p.1 ∉ S) {t : ℕ}
    (hmov : ∀ s < t, next ((slideStep next)^[s] p).1 ((slideStep next)^[s] p).2 ≠ none) :
    (∀ s, 1 ≤ s → s ≤ t →
      ((slideStep next)^[t] p).2 ((slideStep next)^[s - 1] p).1 =
        p.2 ((slideStep next)^[s] p).1) ∧
    ∀ x ∈ S, (∀ s, 1 ≤ s → s ≤ t → x ≠ ((slideStep next)^[s] p).1) →
      ((slideStep next)^[t] p).2 x = p.2 x := by
  induction t with
  | zero => exact ⟨fun s h1 h2 => by omega, fun x _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih fun s hs => hmov s (by omega)
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp (hmov t (by omega))
    have hg : (slideStep next)^[t + 1] p = (n, Function.update ((slideStep next)^[t] p).2
        ((slideStep next)^[t] p).1 (((slideStep next)^[t] p).2 n)) := by
      rw [Function.iterate_succ_apply', slideStep_of_some hn]
    have hn1 : ((slideStep next)^[t + 1] p).1 = n := by rw [hg]
    have hn_eq : ((slideStep next)^[t] p).2 n = p.2 n := by
      refine ih2 n (hnext _ _ _ hn).1 fun s h1 h2 heq => ?_
      exact iterate_fst_ne hnext htrans hirr hmov (show s ≠ t + 1 by omega) (by omega) le_rfl
        (heq.symm.trans hn1.symm)
    refine ⟨fun s h1 h2 => ?_, fun x hx hne => ?_⟩
    · rcases (show s = t + 1 ∨ s ≤ t by omega) with rfl | hs
      · rw [Nat.add_sub_cancel, hn1, hg]
        simp [hn_eq]
      · have hne : ((slideStep next)^[s - 1] p).1 ≠ ((slideStep next)^[t] p).1 :=
          iterate_fst_ne hnext htrans hirr hmov (by omega) (by omega) (by omega)
        rw [hg]
        simp only
        rw [Function.update_of_ne hne]
        exact ih1 s h1 hs
    · have hne' : x ≠ ((slideStep next)^[t] p).1 := by
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · rintro rfl
          exact hp hx
        · exact hne t ht (by omega)
      rw [hg]
      simp only
      rw [Function.update_of_ne hne']
      exact ih2 x hx fun s h1 h2 => hne s h1 (by omega)

end General

/-! ### The inner sliding process -/

/-- The move of the inner sliding process (p. 420) for the hole `c` and the entries `f`: of the
boxes of `S` to the right of and below `c`, the one with the smaller entry (the right one when
the entries are equal); nothing when neither is a box of `S`. -/
def innerNext (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ) (f : ℕ × ℕ → ℕ) : Option (ℕ × ℕ) :=
  if (c.1, c.2 + 1) ∈ S then
    if (c.1 + 1, c.2) ∈ S ∧ f (c.1 + 1, c.2) < f (c.1, c.2 + 1) then some (c.1 + 1, c.2)
    else some (c.1, c.2 + 1)
  else if (c.1 + 1, c.2) ∈ S then some (c.1 + 1, c.2) else none

/-- The inner sliding process chooses nothing exactly when neither the box to the right of nor the
box below the hole is a box of `S`. -/
theorem innerNext_eq_none_iff {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {f : ℕ × ℕ → ℕ} :
    innerNext S c f = none ↔ (c.1, c.2 + 1) ∉ S ∧ (c.1 + 1, c.2) ∉ S := by
  unfold innerNext
  split_ifs <;> simp_all

/-- The box chosen by a move of the inner sliding process is a box of `S` to the right of or
below the hole. -/
theorem innerNext_spec {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {f : ℕ × ℕ → ℕ} {n : ℕ × ℕ}
    (h : innerNext S c f = some n) :
    n ∈ S ∧ (n = (c.1, c.2 + 1) ∨ n = (c.1 + 1, c.2)) := by
  unfold innerNext at h
  split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq] at h <;> subst h
  · exact ⟨h2.1, Or.inr rfl⟩
  · exact ⟨h1, Or.inl rfl⟩
  · exact ⟨h3, Or.inr rfl⟩

/-- When both boxes to the right of and below the hole are boxes of `S`, the inner sliding
process moves the smaller entry. -/
theorem innerNext_min {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {f : ℕ × ℕ → ℕ} {n : ℕ × ℕ}
    (h : innerNext S c f = some n) (hr : (c.1, c.2 + 1) ∈ S) (hd : (c.1 + 1, c.2) ∈ S) :
    f n = min (f (c.1, c.2 + 1)) (f (c.1 + 1, c.2)) := by
  unfold innerNext at h
  rw [if_pos hr] at h
  split_ifs at h with h2 <;> simp only [Option.some.injEq] at h <;> subst h
  · exact (min_eq_right h2.2.le).symm
  · exact (min_eq_left (not_lt.mp fun h' => h2 ⟨hd, h'⟩)).symm

/-- The box chosen by a move of the inner sliding process is a box of `S` strictly greater than
the hole. -/
theorem lt_of_innerNext {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {f : ℕ × ℕ → ℕ} {n : ℕ × ℕ}
    (h : innerNext S c f = some n) : n ∈ S ∧ c < n := by
  obtain ⟨hn, rfl | rfl⟩ := innerNext_spec h
  · exact ⟨hn, Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩)⟩
  · exact ⟨hn, Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self _, le_rfl⟩)⟩

/-- The inner sliding process with `k` moves allowed is the `k`-th iterate of its move. -/
theorem innerSlideAux_eq_iterate (S : Finset (ℕ × ℕ)) (k : ℕ) (c : ℕ × ℕ) (f : ℕ × ℕ → ℕ) :
    innerSlideAux S k c f = (slideStep (innerNext S))^[k] (c, f) := by
  induction k generalizing c f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h1 : (c.1, c.2 + 1) ∈ S
    · by_cases h2 : (c.1 + 1, c.2) ∈ S ∧ f (c.1 + 1, c.2) < f (c.1, c.2 + 1)
      · rw [innerSlideAux, if_pos h1, if_pos h2, ih,
          slideStep_of_some (n := (c.1 + 1, c.2)) (by simp [innerNext, h1, h2])]
      · rw [innerSlideAux, if_pos h1, if_neg h2, ih,
          slideStep_of_some (n := (c.1, c.2 + 1)) (by simp [innerNext, h1, h2])]
    · by_cases h3 : (c.1 + 1, c.2) ∈ S
      · rw [innerSlideAux, if_neg h1, if_pos h3, ih,
          slideStep_of_some (n := (c.1 + 1, c.2)) (by simp [innerNext, h1, h3])]
      · have hnone : innerNext S (c, f).1 (c, f).2 = none := innerNext_eq_none_iff.mpr ⟨h1, h3⟩
        rw [innerSlideAux, if_neg h1, if_neg h3, slideStep_of_none hnone,
          Function.iterate_fixed (slideStep_of_none hnone)]

/-- The path of the inner sliding process from a box `b ∉ S`: it stops after `m ≤ #S` moves
(`m ≥ 1` when a box of `S` lies to the right of or below `b`); its holes `h 0 = b, h 1, …, h m`
are boxes of `S` after `h 0`, each the right or the lower neighbour of the one before, chosen
with the smaller entry when both neighbours are in `S`, and `h 0 < h 1 < ⋯ < h m`; neither
neighbour of `h m` is in `S`; after `t ≤ m` moves the hole `h (s - 1)` holds `f (h s)` for
`1 ≤ s ≤ t`, and the other boxes of `S` keep their entries. -/
theorem innerSlideAux_path_of_not_mem {S : Finset (ℕ × ℕ)} {b : ℕ × ℕ} (hb : b ∉ S)
    (f : ℕ × ℕ → ℕ) :
    ∃ m ≤ S.card, ((b.1 + 1, b.2) ∈ S ∨ (b.1, b.2 + 1) ∈ S → 1 ≤ m) ∧
      ∃ h : ℕ → ℕ × ℕ, h 0 = b ∧
        innerSlideAux S S.card b f = innerSlideAux S m b f ∧
        (∀ k, m ≤ k → innerSlideAux S k b f = innerSlideAux S m b f) ∧
        (∀ t ≤ m, (innerSlideAux S t b f).1 = h t) ∧
        (∀ t, 1 ≤ t → t ≤ m → h t ∈ S) ∧
        (∀ t < m, (h (t + 1) = ((h t).1, (h t).2 + 1) ∨ h (t + 1) = ((h t).1 + 1, (h t).2)) ∧
          (((h t).1, (h t).2 + 1) ∈ S → ((h t).1 + 1, (h t).2) ∈ S →
            f (h (t + 1)) = min (f ((h t).1, (h t).2 + 1)) (f ((h t).1 + 1, (h t).2)))) ∧
        (∀ s t, s < t → t ≤ m → h s < h t) ∧
        ((h m).1, (h m).2 + 1) ∉ S ∧ ((h m).1 + 1, (h m).2) ∉ S ∧
        ∀ t ≤ m,
          (∀ s, 1 ≤ s → s ≤ t → (innerSlideAux S t b f).2 (h (s - 1)) = f (h s)) ∧
          ∀ x ∈ S, (∀ s, 1 ≤ s → s ≤ t → x ≠ h s) → (innerSlideAux S t b f).2 x = f x := by
  simp only [innerSlideAux_eq_iterate]
  have hnext : ∀ c g n, innerNext S c g = some n → n ∈ S ∧ c < n :=
    fun _ _ _ => lt_of_innerNext
  have htrans : ∀ x y z : ℕ × ℕ, x < y → y < z → x < z := fun _ _ _ => lt_trans
  have hirr : ∀ x : ℕ × ℕ, ¬x < x := lt_irrefl
  set g := fun t => (slideStep (innerNext S))^[t] (b, f) with hg
  obtain ⟨m, hmS, hmov, hstop⟩ := exists_stop (p := (b, f)) hnext htrans hirr
  have hmov' : ∀ t ≤ m, ∀ s < t, innerNext S (g s).1 (g s).2 ≠ none :=
    fun t ht s hs => hmov s (by omega)
  have hent := fun t (ht : t ≤ m) =>
    iterate_entry (p := (b, f)) hnext htrans hirr hb (hmov' t ht)
  refine ⟨m, hmS, fun hb' => ?_, fun t => (g t).1, rfl, iterate_eq_of_none hstop hmS,
    fun k hk => iterate_eq_of_none hstop hk, fun t _ => rfl,
    fun t h1 h2 => iterate_fst_mem hnext hmov h1 h2, fun t ht => ?_,
    fun s t hst htm => rel_iterate_of_lt hnext htrans hmov hst htm,
    (innerNext_eq_none_iff.mp hstop).1, (innerNext_eq_none_iff.mp hstop).2,
    fun t ht => hent t ht⟩
  · by_contra h0
    obtain rfl : m = 0 := by omega
    have := innerNext_eq_none_iff.mp hstop
    simp only [Function.iterate_zero, id] at this
    tauto
  · obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp (hmov t ht)
    have hn1 := iterate_succ_fst_of_some hn
    simp only at hn1 ⊢
    rw [hn1]
    refine ⟨(innerNext_spec hn).2, fun hr hd => ?_⟩
    have hval : ∀ y, (g t).1 < y → y ∈ S → (g t).2 y = f y := by
      intro y hy hyS
      refine (hent t ht.le).2 y hyS fun s h1 h2 heq => ?_
      rcases (show s = t ∨ s < t by omega) with rfl | hs
      · exact lt_irrefl _ (heq ▸ hy)
      · exact lt_asymm (heq ▸ hy) (rel_iterate_of_lt hnext htrans hmov hs ht.le)
    have hmin := innerNext_min hn hr hd
    rw [hval _ (lt_of_innerNext hn).2 (lt_of_innerNext hn).1,
      hval ((g t).1.1, (g t).1.2 + 1) (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩)) hr,
      hval ((g t).1.1 + 1, (g t).1.2) (Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self _, le_rfl⟩)) hd]
      at hmin
    exact hmin

/-! ### The outer sliding process -/

/-- The move of the outer sliding process (p. 420) for the hole `c` and the entries `f`: of the
boxes of `S` to the left of and above `c`, the one with the larger entry (the left one when the
entries are equal); nothing when neither is a box of `S`. -/
def outerNext (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ) (f : ℕ × ℕ → ℕ) : Option (ℕ × ℕ) :=
  if 0 < c.2 ∧ (c.1, c.2 - 1) ∈ S then
    if (0 < c.1 ∧ (c.1 - 1, c.2) ∈ S) ∧ f (c.1, c.2 - 1) < f (c.1 - 1, c.2) then
      some (c.1 - 1, c.2)
    else some (c.1, c.2 - 1)
  else if 0 < c.1 ∧ (c.1 - 1, c.2) ∈ S then some (c.1 - 1, c.2) else none

/-- The outer sliding process chooses nothing exactly when neither the box to the left of nor the
box above the hole is a box of `S`. -/
theorem outerNext_eq_none_iff {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {f : ℕ × ℕ → ℕ} :
    outerNext S c f = none ↔
      ¬(0 < c.2 ∧ (c.1, c.2 - 1) ∈ S) ∧ ¬(0 < c.1 ∧ (c.1 - 1, c.2) ∈ S) := by
  unfold outerNext
  split_ifs <;> simp_all

/-- The box chosen by a move of the outer sliding process is a box of `S` to the left of or above
the hole. -/
theorem outerNext_spec {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {f : ℕ × ℕ → ℕ} {n : ℕ × ℕ}
    (h : outerNext S c f = some n) :
    n ∈ S ∧ ((0 < c.2 ∧ n = (c.1, c.2 - 1)) ∨ (0 < c.1 ∧ n = (c.1 - 1, c.2))) := by
  unfold outerNext at h
  split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq] at h <;> subst h
  · exact ⟨h2.1.2, Or.inr ⟨h2.1.1, rfl⟩⟩
  · exact ⟨h1.2, Or.inl ⟨h1.1, rfl⟩⟩
  · exact ⟨h3.2, Or.inr ⟨h3.1, rfl⟩⟩

/-- The box chosen by a move of the outer sliding process is a box of `S` strictly smaller than
the hole. -/
theorem lt_of_outerNext {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {f : ℕ × ℕ → ℕ} {n : ℕ × ℕ}
    (h : outerNext S c f = some n) : n ∈ S ∧ n < c := by
  obtain ⟨hn, ⟨h0, rfl⟩ | ⟨h0, rfl⟩⟩ := outerNext_spec h
  · exact ⟨hn, Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.sub_lt h0 one_pos⟩)⟩
  · exact ⟨hn, Prod.lt_iff.mpr (Or.inl ⟨Nat.sub_lt h0 one_pos, le_rfl⟩)⟩

/-- The outer sliding process with `k` moves allowed is the `k`-th iterate of its move. -/
theorem outerSlideAux_eq_iterate (S : Finset (ℕ × ℕ)) (k : ℕ) (c : ℕ × ℕ) (f : ℕ × ℕ → ℕ) :
    outerSlideAux S k c f = (slideStep (outerNext S))^[k] (c, f) := by
  induction k generalizing c f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h1 : 0 < c.2 ∧ (c.1, c.2 - 1) ∈ S
    · by_cases h2 : (0 < c.1 ∧ (c.1 - 1, c.2) ∈ S) ∧ f (c.1, c.2 - 1) < f (c.1 - 1, c.2)
      · rw [outerSlideAux, if_pos h1, if_pos h2, ih,
          slideStep_of_some (n := (c.1 - 1, c.2)) (by simp [outerNext, h1, h2])]
      · rw [outerSlideAux, if_pos h1, if_neg h2, ih,
          slideStep_of_some (n := (c.1, c.2 - 1)) (by simp [outerNext, h1, h2])]
    · by_cases h3 : 0 < c.1 ∧ (c.1 - 1, c.2) ∈ S
      · rw [outerSlideAux, if_neg h1, if_pos h3, ih,
          slideStep_of_some (n := (c.1 - 1, c.2)) (by simp [outerNext, h1, h3])]
      · have hnone : outerNext S (c, f).1 (c, f).2 = none := outerNext_eq_none_iff.mpr ⟨h1, h3⟩
        rw [outerSlideAux, if_neg h1, if_neg h3, slideStep_of_none hnone,
          Function.iterate_fixed (slideStep_of_none hnone)]

/-- The path of the outer sliding process from a box `b ∉ S`: it stops after `m ≤ #S` moves
(`m ≥ 1` when a box of `S` lies to the left of or above `b`); its holes `h 0 = b, h 1, …, h m`
are boxes of `S` after `h 0`, each the left or the upper neighbour of the one before, and
`h 0 > h 1 > ⋯ > h m`; neither neighbour of `h m` is in `S`; after `t ≤ m` moves the hole
`h (s - 1)` holds `f (h s)` for `1 ≤ s ≤ t`, and the other boxes of `S` keep their entries. -/
theorem outerSlideAux_path_of_not_mem {S : Finset (ℕ × ℕ)} {b : ℕ × ℕ} (hb : b ∉ S)
    (f : ℕ × ℕ → ℕ) :
    ∃ m ≤ S.card,
      ((0 < b.1 ∧ (b.1 - 1, b.2) ∈ S) ∨ (0 < b.2 ∧ (b.1, b.2 - 1) ∈ S) → 1 ≤ m) ∧
      ∃ h : ℕ → ℕ × ℕ, h 0 = b ∧
        outerSlideAux S S.card b f = outerSlideAux S m b f ∧
        (∀ k, m ≤ k → outerSlideAux S k b f = outerSlideAux S m b f) ∧
        (∀ t ≤ m, (outerSlideAux S t b f).1 = h t) ∧
        (∀ t, 1 ≤ t → t ≤ m → h t ∈ S) ∧
        (∀ t < m, (0 < (h t).2 ∧ h (t + 1) = ((h t).1, (h t).2 - 1)) ∨
          (0 < (h t).1 ∧ h (t + 1) = ((h t).1 - 1, (h t).2))) ∧
        (∀ s t, s < t → t ≤ m → h t < h s) ∧
        ¬(0 < (h m).2 ∧ ((h m).1, (h m).2 - 1) ∈ S) ∧
        ¬(0 < (h m).1 ∧ ((h m).1 - 1, (h m).2) ∈ S) ∧
        ∀ t ≤ m,
          (∀ s, 1 ≤ s → s ≤ t → (outerSlideAux S t b f).2 (h (s - 1)) = f (h s)) ∧
          ∀ x ∈ S, (∀ s, 1 ≤ s → s ≤ t → x ≠ h s) → (outerSlideAux S t b f).2 x = f x := by
  simp only [outerSlideAux_eq_iterate]
  have hnext : ∀ c g n, outerNext S c g = some n → n ∈ S ∧ n < c :=
    fun _ _ _ => lt_of_outerNext
  have htrans : ∀ x y z : ℕ × ℕ, y < x → z < y → z < x := fun _ _ _ h1 h2 => lt_trans h2 h1
  have hirr : ∀ x : ℕ × ℕ, ¬x < x := lt_irrefl
  obtain ⟨m, hmS, hmov, hstop⟩ :=
    exists_stop (p := (b, f)) (r := fun x y => y < x) hnext htrans hirr
  have hent := fun t (ht : t ≤ m) =>
    iterate_entry (p := (b, f)) (r := fun x y => y < x) (t := t) hnext htrans hirr hb
      (fun s hs => hmov s (by omega))
  refine ⟨m, hmS, fun hb' => ?_, fun t => ((slideStep (outerNext S))^[t] (b, f)).1, rfl,
    iterate_eq_of_none hstop hmS, fun k hk => iterate_eq_of_none hstop hk, fun t _ => rfl,
    fun t h1 h2 => iterate_fst_mem hnext hmov h1 h2, fun t ht => ?_,
    fun s t hst htm => rel_iterate_of_lt (r := fun x y => y < x) hnext htrans hmov hst htm,
    (outerNext_eq_none_iff.mp hstop).1, (outerNext_eq_none_iff.mp hstop).2,
    fun t ht => hent t ht⟩
  · by_contra h0
    obtain rfl : m = 0 := by omega
    have := outerNext_eq_none_iff.mp hstop
    simp only [Function.iterate_zero, id] at this
    tauto
  · obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp (hmov t ht)
    simp only
    rw [iterate_succ_fst_of_some hn]
    exact (outerNext_spec hn).2

/-! ### Slides of tableaux -/

/-- A skew shape is convex: a cell between two cells of it is a cell of it. -/
theorem mem_of_le_of_le {S : Finset (ℕ × ℕ)} (hS : IsSkewShape S) {x y z : ℕ × ℕ} (hx : x ∈ S)
    (hz : z ∈ S) (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ S := by
  obtain ⟨lam, mu, -, rfl⟩ := hS
  rw [Finset.mem_sdiff] at hx hz ⊢
  exact ⟨lam.isLowerSet hyz hz.1, fun hy => hx.2 (mu.isLowerSet hxy hy)⟩

set_option linter.unusedVariables false in
/-- The path of an inner slide (p. 420). Let `F` be a tableau and `b` a box marked `•` for it.
Then (a) the slide of `F` into `b` is inner: its run is `innerSlideAux` from `(b, F.entry)`;
and there are a number of steps `m` with `1 ≤ m ≤ #F` and holes `h 0 = b, h 1, …, h m` such
that the run after `t ≤ m` steps (`innerSlideAux` with `t` moves allowed) has hole `h t`, the
whole run is the one after `m` steps, and (b) `h 1, …, h m` are cells of `F`, each `h (t + 1)`
is the right or the lower neighbour of `h t`, and `h 0 < h 1 < ⋯ < h m`; (c) neither the right
nor the lower neighbour of `h m` lies in `{b} ∪ F.cells`; (d) after `t ≤ m` steps the entry at
`h (s - 1)` is `F.entry (h s)` for `1 ≤ s ≤ t`, and the entry at a cell of `F` other than
`h 1, …, h t` is unchanged. -/
@[enumerative_combinatorics "lem_7A1_2_p420_slide_path"]
theorem innerSlideAux_path {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b) :
    slideRun F b = innerSlideAux F.cells F.cells.card b F.entry ∧
      ∃ m, 1 ≤ m ∧ m ≤ F.cells.card ∧ ∃ h : ℕ → ℕ × ℕ, h 0 = b ∧
        slideRun F b = innerSlideAux F.cells m b F.entry ∧
        (∀ t ≤ m, (innerSlideAux F.cells t b F.entry).1 = h t) ∧
        (∀ t, 1 ≤ t → t ≤ m → h t ∈ F.cells) ∧
        (∀ t < m, h (t + 1) = ((h t).1, (h t).2 + 1) ∨ h (t + 1) = ((h t).1 + 1, (h t).2)) ∧
        (∀ s t, s < t → t ≤ m → h s < h t) ∧
        ((h m).1, (h m).2 + 1) ∉ insert b F.cells ∧
        ((h m).1 + 1, (h m).2) ∉ insert b F.cells ∧
        ∀ t ≤ m,
          (∀ s, 1 ≤ s → s ≤ t → (innerSlideAux F.cells t b F.entry).2 (h (s - 1)) = F.entry (h s)) ∧
          ∀ x ∈ F.cells, (∀ s, 1 ≤ s → s ≤ t → x ≠ h s) →
            (innerSlideAux F.cells t b F.entry).2 x = F.entry x := by
  have hrun : slideRun F b = innerSlideAux F.cells F.cells.card b F.entry := by
    rw [slideRun, if_pos hb.2.1]
  obtain ⟨m, hmS, hm1, h, h0, hcard, -, hhole, hmem, hstep, hlt, hr, hd, hent⟩ :=
    innerSlideAux_path_of_not_mem hb.1 F.entry
  have hm := hm1 hb.2.1
  have hbm : b < h m := h0 ▸ hlt 0 m hm le_rfl
  refine ⟨hrun, m, hm, hmS, h, h0, hrun.trans hcard, hhole, hmem, fun t ht => (hstep t ht).1,
    hlt, ?_, ?_, hent⟩
  · simp only [Finset.mem_insert, not_or]
    refine ⟨fun heq => ?_, hr⟩
    exact lt_asymm hbm (heq ▸ Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩))
  · simp only [Finset.mem_insert, not_or]
    refine ⟨fun heq => ?_, hd⟩
    exact lt_asymm hbm (heq ▸ Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self _, le_rfl⟩))

/-- The path of an outer slide (p. 420, "completely analogous"). Let `F` be a tableau and `b` a
box marked `∘` for it. Then (a) the slide of `F` into `b` is outer: its run is `outerSlideAux`
from `(b, F.entry)`; and there are a number of steps `m` with `1 ≤ m ≤ #F` and holes
`h 0 = b, h 1, …, h m` such that the run after `t ≤ m` steps (`outerSlideAux` with `t` moves
allowed) has hole `h t`, the whole run is the one after `m` steps, and (b) `h 1, …, h m` are cells
of `F`, each `h (t + 1)` is the left or the upper neighbour of `h t`, and `h 0 > h 1 > ⋯ > h m`;
(c) neither the left nor the upper neighbour of `h m` (where defined) lies in `{b} ∪ F.cells`;
(d) after `t ≤ m` steps the entry at `h (s - 1)` is `F.entry (h s)` for `1 ≤ s ≤ t`, and the entry
at a cell of `F` other than `h 1, …, h t` is unchanged. -/
@[enumerative_combinatorics "lem_7A1_2_p420_slide_path"]
theorem outerSlideAux_path {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsOuterBox F.cells b) :
    slideRun F b = outerSlideAux F.cells F.cells.card b F.entry ∧
      ∃ m, 1 ≤ m ∧ m ≤ F.cells.card ∧ ∃ h : ℕ → ℕ × ℕ, h 0 = b ∧
        slideRun F b = outerSlideAux F.cells m b F.entry ∧
        (∀ t ≤ m, (outerSlideAux F.cells t b F.entry).1 = h t) ∧
        (∀ t, 1 ≤ t → t ≤ m → h t ∈ F.cells) ∧
        (∀ t < m, (0 < (h t).2 ∧ h (t + 1) = ((h t).1, (h t).2 - 1)) ∨
          (0 < (h t).1 ∧ h (t + 1) = ((h t).1 - 1, (h t).2))) ∧
        (∀ s t, s < t → t ≤ m → h t < h s) ∧
        ¬(0 < (h m).2 ∧ ((h m).1, (h m).2 - 1) ∈ insert b F.cells) ∧
        ¬(0 < (h m).1 ∧ ((h m).1 - 1, (h m).2) ∈ insert b F.cells) ∧
        ∀ t ≤ m,
          (∀ s, 1 ≤ s → s ≤ t → (outerSlideAux F.cells t b F.entry).2 (h (s - 1)) = F.entry (h s)) ∧
          ∀ x ∈ F.cells, (∀ s, 1 ≤ s → s ≤ t → x ≠ h s) →
            (outerSlideAux F.cells t b F.entry).2 x = F.entry x := by
  have hin : ¬((b.1 + 1, b.2) ∈ F.cells ∨ (b.1, b.2 + 1) ∈ F.cells) := by
    obtain ⟨x, hx, hxb⟩ : ∃ x ∈ F.cells, x ≤ b := by
      rcases hb.2.1 with ⟨h0, hx⟩ | ⟨h0, hx⟩
      · exact ⟨_, hx, Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩
      · exact ⟨_, hx, Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩⟩
    rintro (hy | hy)
    · exact hb.1 (mem_of_le_of_le hF.isSkewShape hx hy hxb
        (Prod.mk_le_mk.mpr ⟨Nat.le_succ _, le_rfl⟩))
    · exact hb.1 (mem_of_le_of_le hF.isSkewShape hx hy hxb
        (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ _⟩))
  have hrun : slideRun F b = outerSlideAux F.cells F.cells.card b F.entry := by
    rw [slideRun, if_neg hin]
  obtain ⟨m, hmS, hm1, h, h0, hcard, -, hhole, hmem, hstep, hlt, hl, hu, hent⟩ :=
    outerSlideAux_path_of_not_mem hb.1 F.entry
  have hm := hm1 hb.2.1
  have hmb : h m < b := h0 ▸ hlt 0 m hm le_rfl
  refine ⟨hrun, m, hm, hmS, h, h0, hrun.trans hcard, hhole, hmem, hstep, hlt, ?_, ?_, hent⟩
  · simp only [Finset.mem_insert]
    rintro ⟨h0, heq | hS⟩
    · exact lt_asymm hmb (heq ▸ Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.sub_lt h0 one_pos⟩))
    · exact hl ⟨h0, hS⟩
  · simp only [Finset.mem_insert]
    rintro ⟨h0, heq | hS⟩
    · exact lt_asymm hmb (heq ▸ Prod.lt_iff.mpr (Or.inl ⟨Nat.sub_lt h0 one_pos, le_rfl⟩))
    · exact hu ⟨h0, hS⟩

/-! ### Slides of fillings into a box with nothing to its left or above it -/

/-- The entries of a slide: the entries of its run on its cells. -/
theorem jdtSlide_entry (F : SkewFilling) (b c : ℕ × ℕ) :
    (jdtSlide F b).entry c = if c ∈ (jdtSlide F b).cells then (slideRun F b).2 c else 0 :=
  rfl

set_option linter.unusedVariables false in
/-- The path of a slide (p. 424): let `F` be a filling with distinct entries on its cells and `b`
a cell not in `F` with no cell of `F` immediately to its left or above it. Then the slide
`jdt_b(F)` follows a path `p 0 = b, p 1, …, p r` of cells of `F` (after `p 0`), each step going
right or down, to the neighbour with the smaller entry when both neighbours are cells of `F`, and
ending at a cell with neither neighbour in `F`; the vacated box is `p r`, the cells of `jdt_b(F)`
are those of `F` with `b` added and `p r` removed, `p i` holds the entry of `p (i + 1)` for
`i < r`, and every other cell keeps its entry. (With `r = 0` the slide moves nothing.) -/
@[enumerative_combinatorics "lem_7A1_2_p424_slide_path"]
theorem exists_jdtSlide_path {F : SkewFilling} (hF : Set.InjOn F.entry F.cells)
    {b : ℕ × ℕ} (hb : b ∉ F.cells) (hleft : 0 < b.2 → (b.1, b.2 - 1) ∉ F.cells)
    (habove : 0 < b.1 → (b.1 - 1, b.2) ∉ F.cells) :
    ∃ (r : ℕ) (p : ℕ → ℕ × ℕ), p 0 = b ∧ (∀ i, 1 ≤ i → i ≤ r → p i ∈ F.cells) ∧
      (∀ i < r, (p (i + 1) = ((p i).1, (p i).2 + 1) ∨ p (i + 1) = ((p i).1 + 1, (p i).2)) ∧
        (((p i).1, (p i).2 + 1) ∈ F.cells → ((p i).1 + 1, (p i).2) ∈ F.cells →
          F.entry (p (i + 1)) =
            min (F.entry ((p i).1, (p i).2 + 1)) (F.entry ((p i).1 + 1, (p i).2)))) ∧
      ((p r).1, (p r).2 + 1) ∉ F.cells ∧ ((p r).1 + 1, (p r).2) ∉ F.cells ∧
      slideHole F b = p r ∧ (jdtSlide F b).cells = (insert b F.cells).erase (p r) ∧
      (∀ i < r, (jdtSlide F b).entry (p i) = F.entry (p (i + 1))) ∧
      ∀ x ∈ (jdtSlide F b).cells, (∀ i < r, x ≠ p i) → (jdtSlide F b).entry x = F.entry x := by
  have hcells : (jdtSlide F b).cells = (insert b F.cells).erase (slideHole F b) := rfl
  by_cases hin : (b.1 + 1, b.2) ∈ F.cells ∨ (b.1, b.2 + 1) ∈ F.cells
  · obtain ⟨m, -, hm1, h, h0, hcard, -, hhole, hmem, hstep, hlt, hr, hd, hent⟩ :=
      innerSlideAux_path_of_not_mem hb F.entry
    have hm := hm1 hin
    have hrun : slideRun F b = innerSlideAux F.cells m b F.entry := by
      rw [slideRun, if_pos hin, hcard]
    have hhole' : slideHole F b = h m := by rw [slideHole, hrun, hhole m le_rfl]
    rw [hhole'] at hcells
    refine ⟨m, h, h0, hmem, hstep, hr, hd, hhole', hcells, fun i hi => ?_, fun x hx hne => ?_⟩
    · have hmemi : h i ∈ (jdtSlide F b).cells := by
        rw [hcells, Finset.mem_erase, Finset.mem_insert]
        refine ⟨(hlt i m hi le_rfl).ne, ?_⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact Or.inl h0
        · exact Or.inr (hmem i hi0 hi.le)
      rw [jdtSlide_entry, if_pos hmemi, hrun]
      simpa using (hent m le_rfl).1 (i + 1) (by omega) hi
    · rw [jdtSlide_entry, if_pos hx, hrun]
      rw [hcells, Finset.mem_erase, Finset.mem_insert] at hx
      obtain ⟨hxm, hxb | hxS⟩ := hx
      · exact absurd (hxb.trans h0.symm) (hne 0 hm)
      refine (hent m le_rfl).2 x hxS fun s h1 h2 => ?_
      rcases (show s = m ∨ s < m by omega) with rfl | hs
      · exact hxm
      · exact hne s hs
  · have hnone : outerNext F.cells (b, F.entry).1 (b, F.entry).2 = none :=
      outerNext_eq_none_iff.mpr ⟨fun h => hleft h.1 h.2, fun h => habove h.1 h.2⟩
    have hrun : slideRun F b = (b, F.entry) := by
      rw [slideRun, if_neg hin, outerSlideAux_eq_iterate,
        Function.iterate_fixed (slideStep_of_none hnone)]
    have hhole' : slideHole F b = b := by rw [slideHole, hrun]
    rw [hhole'] at hcells
    rw [not_or] at hin
    refine ⟨0, fun _ => b, rfl, fun i h1 h2 => by omega, fun i hi => by omega, hin.2, hin.1,
      hhole', hcells, fun i hi => by omega, fun x hx _ => ?_⟩
    rw [jdtSlide_entry, if_pos hx, hrun]

end

end EnumerativeCombinatorics

