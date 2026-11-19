/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideTableau

/-!
# A jeu de taquin slide is reversed by the slide into the vacated box

Let `T` be a tableau and `b` a box marked `•` (resp. `∘`) for it (Stanley, *Enumerative
Combinatorics* Vol. 2, p. 420). If `c` is the box vacated by the slide of `T` into `b`, then `c`
is marked `∘` (resp. `•`) for `jdt_b(T)`, and the slide of `jdt_b(T)` into `c` retraces the path
of the first slide backwards, moving every entry back to its place: `jdt_c(jdt_b(T)) = T`. Hence
jeu de taquin equivalence of tableaux is symmetric.

The proofs rest on the description of the path of a slide (its holes `h 0 = b, h 1, …, h m`
increase or decrease along the componentwise order, each a neighbour of the previous one, and the
entries move one place back along the path): `innerSlideAux_path` and `outerSlideAux_path`.

## Main results

* `jdtSlide_slideHole`: a slide is reversed by the slide into the vacated box.
* `JdtEquiv.symm`: jeu de taquin equivalence of tableaux is symmetric.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Appendix 1, Section A1.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### One step of a sliding process -/

/-- An outer sliding step from the hole `q` moves the entry of `p`, an upper or left neighbour of
`q` in `S`, when every other such neighbour has a smaller entry. -/
theorem outerSlideAux_succ_of_max {S : Finset (ℕ × ℕ)} {q p : ℕ × ℕ} {g : ℕ × ℕ → ℕ} (k : ℕ)
    (hp : (0 < q.2 ∧ p = (q.1, q.2 - 1)) ∨ (0 < q.1 ∧ p = (q.1 - 1, q.2))) (hpS : p ∈ S)
    (hy : ∀ y ∈ S, y ≠ p → ((0 < q.2 ∧ y = (q.1, q.2 - 1)) ∨ (0 < q.1 ∧ y = (q.1 - 1, q.2))) →
      g y < g p) :
    outerSlideAux S (k + 1) q g = outerSlideAux S k p (Function.update g q (g p)) := by
  rcases hp with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
  · rw [outerSlideAux, if_pos ⟨h0, hpS⟩, if_neg]
    rintro ⟨⟨h1, hu⟩, hlt⟩
    have := hy _ hu (fun e => by simp only [Prod.mk.injEq] at e; omega) (Or.inr ⟨h1, rfl⟩)
    omega
  · by_cases hl : 0 < q.2 ∧ (q.1, q.2 - 1) ∈ S
    · rw [outerSlideAux, if_pos hl, if_pos ⟨⟨h0, hpS⟩,
        hy _ hl.2 (fun e => by simp only [Prod.mk.injEq] at e; omega) (Or.inl ⟨hl.1, rfl⟩)⟩]
    · rw [outerSlideAux, if_neg hl, if_pos ⟨h0, hpS⟩]

/-- An inner sliding step from the hole `q` moves the entry of `p`, a right or lower neighbour of
`q` in `S`, when every other such neighbour has a larger entry. -/
theorem innerSlideAux_succ_of_min {S : Finset (ℕ × ℕ)} {q p : ℕ × ℕ} {g : ℕ × ℕ → ℕ} (k : ℕ)
    (hp : p = (q.1, q.2 + 1) ∨ p = (q.1 + 1, q.2)) (hpS : p ∈ S)
    (hy : ∀ y ∈ S, y ≠ p → (y = (q.1, q.2 + 1) ∨ y = (q.1 + 1, q.2)) → g p < g y) :
    innerSlideAux S (k + 1) q g = innerSlideAux S k p (Function.update g q (g p)) := by
  rcases hp with rfl | rfl
  · rw [innerSlideAux, if_pos hpS, if_neg]
    rintro ⟨hd, hlt⟩
    have := hy _ hd (fun e => by simp only [Prod.mk.injEq] at e; omega) (Or.inr rfl)
    omega
  · by_cases hr : (q.1, q.2 + 1) ∈ S
    · rw [innerSlideAux, if_pos hr, if_pos ⟨hpS,
        hy _ hr (fun e => by simp only [Prod.mk.injEq] at e; omega) (Or.inl rfl)⟩]
    · rw [innerSlideAux, if_neg hr, if_pos hpS]

/-- An outer sliding process stops at once at a hole with no upper or left neighbour in `S`. -/
theorem outerSlideAux_of_notMem {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (g : ℕ × ℕ → ℕ) (k : ℕ)
    (h1 : ¬(0 < c.2 ∧ (c.1, c.2 - 1) ∈ S)) (h2 : ¬(0 < c.1 ∧ (c.1 - 1, c.2) ∈ S)) :
    outerSlideAux S k c g = (c, g) := by
  cases k with
  | zero => rfl
  | succ k => rw [outerSlideAux, if_neg h1, if_neg h2]

/-- An inner sliding process stops at once at a hole with no right or lower neighbour in `S`. -/
theorem innerSlideAux_of_notMem {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (g : ℕ × ℕ → ℕ) (k : ℕ)
    (h1 : (c.1, c.2 + 1) ∉ S) (h2 : (c.1 + 1, c.2) ∉ S) :
    innerSlideAux S k c g = (c, g) := by
  cases k with
  | zero => rfl
  | succ k => rw [innerSlideAux, if_neg h1, if_neg h2]

/-! ### Neighbours of cells -/

/-- If `q` is the right or lower neighbour of `p`, then `p` is the left or upper neighbour
of `q`. -/
theorem prev_of_fwd {p q : ℕ × ℕ} (hpq : q = (p.1, p.2 + 1) ∨ q = (p.1 + 1, p.2)) :
    (0 < q.2 ∧ p = (q.1, q.2 - 1)) ∨ (0 < q.1 ∧ p = (q.1 - 1, q.2)) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Prod.mk.injEq] at *
  omega

/-- If `q` is the left or upper neighbour of `p`, then `p` is the right or lower neighbour
of `q`. -/
theorem prev_of_bwd {p q : ℕ × ℕ}
    (hpq : (0 < p.2 ∧ q = (p.1, p.2 - 1)) ∨ (0 < p.1 ∧ q = (p.1 - 1, p.2))) :
    p = (q.1, q.2 + 1) ∨ p = (q.1 + 1, q.2) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Prod.mk.injEq] at *
  omega

/-- Let `q` be the right or lower neighbour of `p`, and `y ≠ p` the left or upper neighbour of
`q`. Then `y < q` and not `y < p`. -/
theorem lt_and_not_lt_of_fwd {p q y : ℕ × ℕ} (hpq : q = (p.1, p.2 + 1) ∨ q = (p.1 + 1, p.2))
    (hy : (0 < q.2 ∧ y = (q.1, q.2 - 1)) ∨ (0 < q.1 ∧ y = (q.1 - 1, q.2))) (hyp : y ≠ p) :
    y < q ∧ ¬y < p := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk.injEq, Prod.mk_lt_mk, ne_eq] at *
  omega

/-- Let `q` be the left or upper neighbour of `p`, and `y ≠ p` the right or lower neighbour of
`q`. Then `q < y` and not `p < y`. -/
theorem lt_and_not_lt_of_bwd {p q y : ℕ × ℕ}
    (hpq : (0 < p.2 ∧ q = (p.1, p.2 - 1)) ∨ (0 < p.1 ∧ q = (p.1 - 1, p.2)))
    (hy : y = (q.1, q.2 + 1) ∨ y = (q.1 + 1, q.2)) (hyp : y ≠ p) :
    q < y ∧ ¬p < y := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk.injEq, Prod.mk_lt_mk, ne_eq] at *
  omega

/-- A box not in an order-connected set `S` cannot have both a right or lower neighbour and a
left or upper neighbour in `S`. -/
theorem not_fwd_and_bwd {S : Finset (ℕ × ℕ)} (hS : (S : Set (ℕ × ℕ)).OrdConnected)
    {b : ℕ × ℕ} (hb : b ∉ S) (hfwd : (b.1 + 1, b.2) ∈ S ∨ (b.1, b.2 + 1) ∈ S)
    (hbwd : (0 < b.2 ∧ (b.1, b.2 - 1) ∈ S) ∨ (0 < b.1 ∧ (b.1 - 1, b.2) ∈ S)) : False := by
  obtain ⟨b1, b2⟩ := b
  have key : ∀ x z, x ∈ S → z ∈ S → x ≤ (b1, b2) → (b1, b2) ≤ z → False :=
    fun x z hx hz h1 h2 => hb (hS.out hx hz ⟨h1, h2⟩)
  rcases hfwd with hz | hz <;> rcases hbwd with ⟨hp, hx⟩ | ⟨hp, hx⟩ <;>
    exact key _ _ hx hz (Prod.mk_le_mk.2 ⟨by omega, by omega⟩)
      (Prod.mk_le_mk.2 ⟨by omega, by omega⟩)

/-- The entries of a tableau strictly increase along the componentwise order of its cells. -/
theorem entry_lt_of_lt {F : SkewFilling} (hF : F.IsTableau) {x y : ℕ × ℕ} (hx : x ∈ F.cells)
    (hy : y ∈ F.cells) (hxy : x < y) : F.entry x < F.entry y :=
  lt_of_le_of_ne (entry_le_of_le hF hx hy hxy.le) fun e => hxy.ne (hF.injOn hx hy e)

/-! ### Entries restored along a path -/

/-- The entries `g` are those of `f` moved one place back along the holes `h 1, …, h t` and
restored along `h (t + 1), …, h m`: `g (h s) = f (h s)` for `t < s ≤ m`,
`g (h (s - 1)) = f (h s)` for `1 ≤ s ≤ t`, and `g = f` at the cells of `S` off the path. -/
def RestoredTo (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (h : ℕ → ℕ × ℕ) (m t : ℕ)
    (g : ℕ × ℕ → ℕ) : Prop :=
  (∀ s, t < s → s ≤ m → g (h s) = f (h s)) ∧ (∀ s, 1 ≤ s → s ≤ t → g (h (s - 1)) = f (h s)) ∧
    ∀ x ∈ S, (∀ s, 1 ≤ s → s ≤ m → x ≠ h s) → g x = f x

/-- Moving the entry `f (h t)` back into the hole `h t` restores one more place of the path. -/
theorem RestoredTo.update {S : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ} {h : ℕ → ℕ × ℕ} {m t : ℕ}
    {g : ℕ × ℕ → ℕ} (hinj : Set.InjOn h (Set.Iic m)) (ht1 : 1 ≤ t)
    (htm : t ≤ m) (hg : RestoredTo S f h m t g) :
    RestoredTo S f h m (t - 1) (Function.update g (h t) (f (h t))) := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨fun s hs hsm => ?_, fun s hs hst => ?_, fun x hx hxh => ?_⟩
  · rcases eq_or_ne s t with rfl | hst
    · exact Function.update_self _ _ _
    · rw [Function.update_of_ne (fun e => hst (hinj hsm htm e)), h1 s (by omega) hsm]
  · rw [Function.update_of_ne (fun e => by have := hinj (show s - 1 ≤ m by omega) htm e; omega),
      h2 s hs (by omega)]
  · rw [Function.update_of_ne (hxh t ht1 htm), h3 x hx hxh]

/-! ### Reversing an inner slide by an outer one -/

section InnerSlide

variable {F : SkewFilling} {S' : Finset (ℕ × ℕ)} {m : ℕ} {h : ℕ → ℕ × ℕ}

/-- One step of the outer slide retracing the path `h` of an inner slide backwards. -/
theorem outerSlideAux_reverse_step (hF : F.IsTableau) (hS' : S' ⊆ insert (h 0) F.cells)
    (hmem : ∀ t, 1 ≤ t → t ≤ m → h t ∈ F.cells) (hS'mem : ∀ t < m, h t ∈ S')
    (hstep : ∀ t < m, h (t + 1) = ((h t).1, (h t).2 + 1) ∨ h (t + 1) = ((h t).1 + 1, (h t).2))
    (hmono : ∀ s t, s < t → t ≤ m → h s < h t) {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m)
    {g : ℕ × ℕ → ℕ} (hg : RestoredTo F.cells F.entry h m t g) (k : ℕ) :
    outerSlideAux S' (k + 1) (h t) g =
      outerSlideAux S' k (h (t - 1)) (Function.update g (h t) (F.entry (h t))) := by
  have hgp : g (h (t - 1)) = F.entry (h t) := hg.2.1 t ht1 le_rfl
  rw [← hgp]
  have hpt := hstep (t - 1) (by omega)
  rw [Nat.sub_add_cancel ht1] at hpt
  refine outerSlideAux_succ_of_max k (prev_of_fwd hpt) (hS'mem _ (by omega)) ?_
  intro y hy hyp hyn
  obtain ⟨hyt, hyp'⟩ := lt_and_not_lt_of_fwd hpt hyn hyp
  have hnh : ∀ s ≤ m, y ≠ h s := by
    intro s hs hys
    rcases lt_trichotomy s t with hst | rfl | hst
    · rcases (show s = t - 1 ∨ s < t - 1 by omega) with rfl | hst'
      · exact hyp hys
      · exact hyp' (hys ▸ hmono s (t - 1) hst' (by omega))
    · exact lt_irrefl _ (hys ▸ hyt)
    · exact lt_asymm (hmono t s hst hs) (hys ▸ hyt)
  have hyF : y ∈ F.cells :=
    (mem_insert.1 (hS' hy)).resolve_left (hnh 0 (Nat.zero_le _))
  rw [hg.2.2 y hyF (fun s _ hs => hnh s hs), hgp]
  exact entry_lt_of_lt hF hyF (hmem t ht1 htm) hyt

/-- The outer slide from the end `h m` of the path of an inner slide retraces it backwards:
after `u ≤ m` steps the hole is `h (m - u)` and the last `u` entries are back in place. -/
theorem outerSlideAux_reverse (hF : F.IsTableau) (hS' : S' ⊆ insert (h 0) F.cells)
    (hmem : ∀ t, 1 ≤ t → t ≤ m → h t ∈ F.cells) (hS'mem : ∀ t < m, h t ∈ S')
    (hstep : ∀ t < m, h (t + 1) = ((h t).1, (h t).2 + 1) ∨ h (t + 1) = ((h t).1 + 1, (h t).2))
    (hmono : ∀ s t, s < t → t ≤ m → h s < h t) :
    ∀ u ≤ m, ∀ k g, RestoredTo F.cells F.entry h m m g → ∃ g',
      RestoredTo F.cells F.entry h m (m - u) g' ∧
        outerSlideAux S' (u + k) (h m) g = outerSlideAux S' k (h (m - u)) g' := by
  have hinj : Set.InjOn h (Set.Iic m) :=
    StrictMonoOn.injOn fun s _ t ht hst => hmono s t hst ht
  intro u
  induction u with
  | zero => exact fun _ k g hg => ⟨g, by simpa using hg, by simp⟩
  | succ u ih =>
    intro hu k g hg
    obtain ⟨g', hg', e⟩ := ih (by omega) (k + 1) g hg
    have ht : m - (u + 1) = m - u - 1 := by omega
    refine ⟨_, ht ▸ hg'.update hinj (by omega) (by omega), ?_⟩
    rw [show u + 1 + k = u + (k + 1) by omega, e,
      outerSlideAux_reverse_step hF hS' hmem hS'mem hstep hmono (by omega) (by omega) hg' k, ht]

end InnerSlide

/-! ### Reversing an outer slide by an inner one -/

section OuterSlide

variable {F : SkewFilling} {S' : Finset (ℕ × ℕ)} {m : ℕ} {h : ℕ → ℕ × ℕ}

/-- One step of the inner slide retracing the path `h` of an outer slide backwards. -/
theorem innerSlideAux_reverse_step (hF : F.IsTableau) (hS' : S' ⊆ insert (h 0) F.cells)
    (hmem : ∀ t, 1 ≤ t → t ≤ m → h t ∈ F.cells) (hS'mem : ∀ t < m, h t ∈ S')
    (hstep : ∀ t < m, (0 < (h t).2 ∧ h (t + 1) = ((h t).1, (h t).2 - 1)) ∨
      (0 < (h t).1 ∧ h (t + 1) = ((h t).1 - 1, (h t).2)))
    (hmono : ∀ s t, s < t → t ≤ m → h t < h s) {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m)
    {g : ℕ × ℕ → ℕ} (hg : RestoredTo F.cells F.entry h m t g) (k : ℕ) :
    innerSlideAux S' (k + 1) (h t) g =
      innerSlideAux S' k (h (t - 1)) (Function.update g (h t) (F.entry (h t))) := by
  have hgp : g (h (t - 1)) = F.entry (h t) := hg.2.1 t ht1 le_rfl
  rw [← hgp]
  have hpt := hstep (t - 1) (by omega)
  rw [Nat.sub_add_cancel ht1] at hpt
  refine innerSlideAux_succ_of_min k (prev_of_bwd hpt) (hS'mem _ (by omega)) ?_
  intro y hy hyp hyn
  obtain ⟨hyt, hyp'⟩ := lt_and_not_lt_of_bwd hpt hyn hyp
  have hnh : ∀ s ≤ m, y ≠ h s := by
    intro s hs hys
    rcases lt_trichotomy s t with hst | rfl | hst
    · rcases (show s = t - 1 ∨ s < t - 1 by omega) with rfl | hst'
      · exact hyp hys
      · exact hyp' (hys ▸ hmono s (t - 1) hst' (by omega))
    · exact lt_irrefl _ (hys ▸ hyt)
    · exact lt_asymm (hmono t s hst hs) (hys ▸ hyt)
  have hyF : y ∈ F.cells :=
    (mem_insert.1 (hS' hy)).resolve_left (hnh 0 (Nat.zero_le _))
  rw [hg.2.2 y hyF (fun s _ hs => hnh s hs), hgp]
  exact entry_lt_of_lt hF (hmem t ht1 htm) hyF hyt

/-- The inner slide from the end `h m` of the path of an outer slide retraces it backwards:
after `u ≤ m` steps the hole is `h (m - u)` and the last `u` entries are back in place. -/
theorem innerSlideAux_reverse (hF : F.IsTableau) (hS' : S' ⊆ insert (h 0) F.cells)
    (hmem : ∀ t, 1 ≤ t → t ≤ m → h t ∈ F.cells) (hS'mem : ∀ t < m, h t ∈ S')
    (hstep : ∀ t < m, (0 < (h t).2 ∧ h (t + 1) = ((h t).1, (h t).2 - 1)) ∨
      (0 < (h t).1 ∧ h (t + 1) = ((h t).1 - 1, (h t).2)))
    (hmono : ∀ s t, s < t → t ≤ m → h t < h s) :
    ∀ u ≤ m, ∀ k g, RestoredTo F.cells F.entry h m m g → ∃ g',
      RestoredTo F.cells F.entry h m (m - u) g' ∧
        innerSlideAux S' (u + k) (h m) g = innerSlideAux S' k (h (m - u)) g' := by
  have hinj : Set.InjOn h (Set.Iic m) :=
    StrictAntiOn.injOn fun s _ t ht hst => hmono s t hst ht
  intro u
  induction u with
  | zero => exact fun _ k g hg => ⟨g, by simpa using hg, by simp⟩
  | succ u ih =>
    intro hu k g hg
    obtain ⟨g', hg', e⟩ := ih (by omega) (k + 1) g hg
    have ht : m - (u + 1) = m - u - 1 := by omega
    refine ⟨_, ht ▸ hg'.update hinj (by omega) (by omega), ?_⟩
    rw [show u + 1 + k = u + (k + 1) by omega, e,
      innerSlideAux_reverse_step hF hS' hmem hS'mem hstep hmono (by omega) (by omega) hg' k, ht]

end OuterSlide

/-! ### The slide into the vacated box -/

/-- The cells of `jdt_b(F)`: those of `F` with `b`, without the vacated box. -/
theorem jdtSlide_cells (F : SkewFilling) (b : ℕ × ℕ) :
    (jdtSlide F b).cells = (insert b F.cells).erase (slideHole F b) :=
  rfl

/-- If the entries `g` restore all of `F` along the path (`RestoredTo … 0`), the filling of the
cells of `F` by `g` is `F`. -/
theorem mk'_eq_of_restoredTo {F : SkewFilling} {h : ℕ → ℕ × ℕ} {m : ℕ} {g : ℕ × ℕ → ℕ}
    (hg : RestoredTo F.cells F.entry h m 0 g) : SkewFilling.mk' F.cells g = F := by
  refine SkewFilling.ext rfl (funext fun x => ?_)
  change (if x ∈ F.cells then g x else 0) = F.entry x
  split_ifs with hx
  · by_cases hxh : ∃ s, 1 ≤ s ∧ s ≤ m ∧ x = h s
    · obtain ⟨s, hs1, hsm, rfl⟩ := hxh
      exact hg.1 s (by omega) hsm
    · push Not at hxh
      exact hg.2.2 x hx hxh
  · exact (F.entry_eq_zero x hx).symm

/-- The slide into a box marked `•` is reversed by the slide into the vacated box, which is marked
`∘`. -/
theorem jdtSlide_slideHole_of_isInnerBox {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b) :
    IsOuterBox (jdtSlide F b).cells (slideHole F b) ∧
      jdtSlide (jdtSlide F b) (slideHole F b) = F := by
  obtain ⟨-, m, hm1, hmS, h, h0, hrun, hhole, hmem, hstep, hmono, hr, hd, hent⟩ :=
    innerSlideAux_path hF hb
  have hc : slideHole F b = h m := by rw [slideHole, hrun]; exact hhole m le_rfl
  obtain ⟨hent1, hent2⟩ := hent m le_rfl
  rw [← hrun] at hent1 hent2
  have hins : ∀ t ≤ m, h t ∈ insert b F.cells := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [h0]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (hmem t ht0 ht)
  set S' := (insert b F.cells).erase (h m) with hS'
  have hcells : (jdtSlide F b).cells = S' := by rw [jdtSlide_cells, hc]
  have hS'mem : ∀ t < m, h t ∈ S' :=
    fun t ht => mem_erase.2 ⟨(hmono t m ht le_rfl).ne, hins t ht.le⟩
  have hS'sub : S' ⊆ insert (h 0) F.cells := h0 ▸ erase_subset _ _
  have hins' : insert (h m) S' = insert b F.cells := insert_erase (hins m le_rfl)
  have hcard : S'.card = F.cells.card := by
    rw [hS', card_erase_of_mem (hins m le_rfl), card_insert_of_notMem hb.1]; rfl
  have hbox : IsOuterBox S' (h m) := by
    refine ⟨notMem_erase _ _, ?_, by rw [hins']; exact hb.2.2⟩
    have hpt := hstep (m - 1) (by omega)
    rw [Nat.sub_add_cancel hm1] at hpt
    have hp := hS'mem (m - 1) (by omega)
    rcases prev_of_fwd hpt with ⟨h1, e⟩ | ⟨h1, e⟩
    · exact Or.inr ⟨h1, e ▸ hp⟩
    · exact Or.inl ⟨h1, e ▸ hp⟩
  refine ⟨by rw [hcells, hc]; exact hbox, ?_⟩
  rw [hc]
  have hrun' : slideRun (jdtSlide F b) (h m) =
      outerSlideAux S' S'.card (h m) (jdtSlide F b).entry := by
    rw [slideRun, hcells, if_neg]
    rintro (h1 | h1)
    · exact hd (erase_subset _ _ h1)
    · exact hr (erase_subset _ _ h1)
  have hg0 : RestoredTo F.cells F.entry h m m (jdtSlide F b).entry := by
    refine ⟨fun s hs hsm => by omega, fun s hs hsm => ?_, fun x hx hxh => ?_⟩
    · rw [jdtSlide_entry, jdtSlide_cells, hc, if_pos (hS'mem _ (by omega))]
      exact hent1 s hs hsm
    · rw [jdtSlide_entry, jdtSlide_cells, hc,
        if_pos (mem_erase.2 ⟨hxh m hm1 le_rfl, mem_insert_of_mem hx⟩)]
      exact hent2 x hx hxh
  obtain ⟨g, hg, hrun2⟩ := outerSlideAux_reverse hF hS'sub hmem hS'mem hstep hmono m le_rfl
    (S'.card - m) _ hg0
  rw [Nat.add_sub_cancel' (hcard ▸ hmS), Nat.sub_self, h0] at hrun2
  have hlift : ∀ x ∈ S', x ≠ b → x ∈ F.cells :=
    fun x hx hxb => (mem_insert.1 (erase_subset _ _ hx)).resolve_left hxb
  have hstop : outerSlideAux S' (S'.card - m) b g = (b, g) := by
    have hord := ordConnected_cells hF
    refine outerSlideAux_of_notMem g _ (fun ⟨hpos, hl⟩ => ?_) (fun ⟨hpos, hu⟩ => ?_)
    · refine not_fwd_and_bwd hord hb.1 hb.2.1 (Or.inl ⟨hpos, hlift _ hl fun e => ?_⟩)
      have := congrArg Prod.snd e
      dsimp only at this
      omega
    · refine not_fwd_and_bwd hord hb.1 hb.2.1 (Or.inr ⟨hpos, hlift _ hu fun e => ?_⟩)
      have := congrArg Prod.fst e
      dsimp only at this
      omega
  have hfin : slideRun (jdtSlide F b) (h m) = (b, g) := by rw [hrun', hrun2, hstop]
  have hhole' : slideHole (jdtSlide F b) (h m) = b := by rw [slideHole, hfin]
  rw [jdtSlide, hhole', hfin, hcells, hins', erase_insert hb.1]
  exact mk'_eq_of_restoredTo (by simpa using hg)

/-- The slide into a box marked `∘` is reversed by the slide into the vacated box, which is marked
`•`. -/
theorem jdtSlide_slideHole_of_isOuterBox {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsOuterBox F.cells b) :
    IsInnerBox (jdtSlide F b).cells (slideHole F b) ∧
      jdtSlide (jdtSlide F b) (slideHole F b) = F := by
  obtain ⟨-, m, hm1, hmS, h, h0, hrun, hhole, hmem, hstep, hmono, -, -, hent⟩ :=
    outerSlideAux_path hF hb
  have hc : slideHole F b = h m := by rw [slideHole, hrun]; exact hhole m le_rfl
  obtain ⟨hent1, hent2⟩ := hent m le_rfl
  rw [← hrun] at hent1 hent2
  have hins : ∀ t ≤ m, h t ∈ insert b F.cells := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [h0]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (hmem t ht0 ht)
  set S' := (insert b F.cells).erase (h m) with hS'
  have hcells : (jdtSlide F b).cells = S' := by rw [jdtSlide_cells, hc]
  have hS'mem : ∀ t < m, h t ∈ S' :=
    fun t ht => mem_erase.2 ⟨(hmono t m ht le_rfl).ne', hins t ht.le⟩
  have hS'sub : S' ⊆ insert (h 0) F.cells := h0 ▸ erase_subset _ _
  have hins' : insert (h m) S' = insert b F.cells := insert_erase (hins m le_rfl)
  have hcard : S'.card = F.cells.card := by
    rw [hS', card_erase_of_mem (hins m le_rfl), card_insert_of_notMem hb.1]; rfl
  have hpt := hstep (m - 1) (by omega)
  rw [Nat.sub_add_cancel hm1] at hpt
  have hp := hS'mem (m - 1) (by omega)
  have hfwd : ((h m).1 + 1, (h m).2) ∈ S' ∨ ((h m).1, (h m).2 + 1) ∈ S' := by
    rcases prev_of_bwd hpt with e | e
    · exact Or.inr (e ▸ hp)
    · exact Or.inl (e ▸ hp)
  have hbox : IsInnerBox S' (h m) := ⟨notMem_erase _ _, hfwd, by rw [hins']; exact hb.2.2⟩
  refine ⟨by rw [hcells, hc]; exact hbox, ?_⟩
  rw [hc]
  have hrun' : slideRun (jdtSlide F b) (h m) =
      innerSlideAux S' S'.card (h m) (jdtSlide F b).entry := by
    rw [slideRun, hcells, if_pos hfwd]
  have hg0 : RestoredTo F.cells F.entry h m m (jdtSlide F b).entry := by
    refine ⟨fun s hs hsm => by omega, fun s hs hsm => ?_, fun x hx hxh => ?_⟩
    · rw [jdtSlide_entry, jdtSlide_cells, hc, if_pos (hS'mem _ (by omega))]
      exact hent1 s hs hsm
    · rw [jdtSlide_entry, jdtSlide_cells, hc,
        if_pos (mem_erase.2 ⟨hxh m hm1 le_rfl, mem_insert_of_mem hx⟩)]
      exact hent2 x hx hxh
  obtain ⟨g, hg, hrun2⟩ := innerSlideAux_reverse hF hS'sub hmem hS'mem hstep hmono m le_rfl
    (S'.card - m) _ hg0
  rw [Nat.add_sub_cancel' (hcard ▸ hmS), Nat.sub_self, h0] at hrun2
  have hlift : ∀ x ∈ S', x ≠ b → x ∈ F.cells :=
    fun x hx hxb => (mem_insert.1 (erase_subset _ _ hx)).resolve_left hxb
  have hstop : innerSlideAux S' (S'.card - m) b g = (b, g) := by
    have hord := ordConnected_cells hF
    have hbwd : (0 < b.2 ∧ (b.1, b.2 - 1) ∈ F.cells) ∨ (0 < b.1 ∧ (b.1 - 1, b.2) ∈ F.cells) :=
      hb.2.1.symm
    refine innerSlideAux_of_notMem g _ (fun hr => ?_) (fun hd => ?_)
    · refine not_fwd_and_bwd hord hb.1 (Or.inr (hlift _ hr fun e => ?_)) hbwd
      have := congrArg Prod.snd e
      dsimp only at this
      omega
    · refine not_fwd_and_bwd hord hb.1 (Or.inl (hlift _ hd fun e => ?_)) hbwd
      have := congrArg Prod.fst e
      dsimp only at this
      omega
  have hfin : slideRun (jdtSlide F b) (h m) = (b, g) := by rw [hrun', hrun2, hstop]
  have hhole' : slideHole (jdtSlide F b) (h m) = b := by rw [slideHole, hfin]
  rw [jdtSlide, hhole', hfin, hcells, hins', erase_insert hb.1]
  exact mk'_eq_of_restoredTo (by simpa using hg)

/-- A jeu de taquin slide can be reversed by a slide into the box it vacated (p. 420): let `F` be
a tableau, `b` a box marked `•` or `∘` for it, and `c` the box vacated at the end of the slide of
`F` into `b`. If `b` is marked `•` (an inner slide, which ends at the outer boundary), then `c` is
marked `∘` for `jdt_b(F)`; if `b` is marked `∘`, then `c` is marked `•` for `jdt_b(F)`; and in
both cases `jdt_c(jdt_b(F)) = F`. -/
@[enumerative_combinatorics "lem_7A1_2_p420_slide_reverse"]
theorem jdtSlide_slideHole {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b ∨ IsOuterBox F.cells b) :
    (IsInnerBox F.cells b → IsOuterBox (jdtSlide F b).cells (slideHole F b)) ∧
      (IsOuterBox F.cells b → IsInnerBox (jdtSlide F b).cells (slideHole F b)) ∧
      jdtSlide (jdtSlide F b) (slideHole F b) = F := by
  refine ⟨fun hi => (jdtSlide_slideHole_of_isInnerBox hF hi).1,
    fun ho => (jdtSlide_slideHole_of_isOuterBox hF ho).1, ?_⟩
  rcases hb with hi | ho
  · exact (jdtSlide_slideHole_of_isInnerBox hF hi).2
  · exact (jdtSlide_slideHole_of_isOuterBox hF ho).2

/-- Jeu de taquin equivalence is symmetric (p. 420, "Note that `~jdt` is a symmetric (and
obviously transitive) relation, since any jeu de taquin slide can be reversed"): if `F` is a
tableau and `G` is obtained from `F` by a sequence of jeu de taquin slides, then `F` is obtained
from `G` by a sequence of jeu de taquin slides. (Transitivity is `Relation.ReflTransGen.trans`.) -/
@[enumerative_combinatorics "lem_7A1_2_p420_jdtEquiv_symm"]
theorem JdtEquiv.symm {F G : SkewFilling} (hF : F.IsTableau) (h : JdtEquiv F G) :
    JdtEquiv G F := by
  suffices G.IsTableau ∧ JdtEquiv G F from this.2
  induction h with
  | refl => exact ⟨hF, Relation.ReflTransGen.refl⟩
  | tail _ hGH ih =>
    obtain ⟨b, hb, rfl⟩ := hGH
    have hrev := jdtSlide_slideHole ih.1 hb
    refine ⟨(SkewFilling.IsTableau.jdtSlide ih.1 hb).1,
      Relation.ReflTransGen.head ⟨_, ?_, hrev.2.2.symm⟩ ih.2⟩
    rcases hb with hi | ho
    · exact Or.inr (hrev.1 hi)
    · exact Or.inl (hrev.2.1 ho)

end

end EnumerativeCombinatorics

