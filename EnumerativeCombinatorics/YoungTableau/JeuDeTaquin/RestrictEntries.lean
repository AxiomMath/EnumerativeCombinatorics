/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideTableau
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideReverse
public import EnumerativeCombinatorics.YoungTableau.Knuth.TwoRowExchange
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideKnuth

/-!
# Jeu de taquin commutes with restricting the entries to a range

Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), "Jeu de Taquin" (by S. Fomin), p. 428: if `F` is a tableau and `F ~jdt G`,
then for every range `[a, b)` of values the partial tableaux of the entries `a ≤ x < b` satisfy
`F|_{[a, b)} ~jdt G|_{[a, b)}`.

For one inner slide of a tableau `T` into a box `c` marked `•`, the entries moved along the path
`c = h 0 < h 1 < ⋯ < h r` of the hole increase, so those in `[a, b)` are the entries of
`h (k + 1), …, h q` for some `k ≤ q`. If `k = q` the slide does not touch the range and the two
restrictions are equal; otherwise the restriction of the slide is the slide of `T|_{[a, b)}` into
the box `h k`, which is marked `•` for it, along the part `h k, …, h q` of the path. An outer
slide is reversed by an inner one, and jeu de taquin equivalence is symmetric.

## Main results

* `restrictEntries_jdtSlide_of_isInnerBox`: one inner slide.
* `jdtEquiv_restrictEntries_jdtSlide`: one slide, inner or outer.
* `JdtEquiv.restrictEntries`: jeu de taquin equivalence commutes with restriction.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Appendix 1, Section A1.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset SkewFilling

/-- A sequence `e` that is monotone on `[1, r]` crosses a threshold `a` once: there is `k ≤ r`
with `e s < a` exactly for the `s ∈ [1, r]` with `s ≤ k`. -/
theorem exists_threshold {e : ℕ → ℕ} {r : ℕ}
    (he : ∀ s t, 1 ≤ s → s ≤ t → t ≤ r → e s ≤ e t) (a : ℕ) :
    ∃ k ≤ r, ∀ s, 1 ≤ s → s ≤ r → (e s < a ↔ s ≤ k) := by
  classical
  refine ⟨Nat.findGreatest (fun s => s = 0 ∨ e s < a) r, Nat.findGreatest_le r,
    fun s h1 h2 => ⟨fun hs => Nat.le_findGreatest h2 (Or.inr hs), fun hs => ?_⟩⟩
  rcases Nat.findGreatest_spec (P := fun s => s = 0 ∨ e s < a) (Nat.zero_le r) (Or.inl rfl)
    with h0 | hk
  · omega
  · exact (he s _ h1 hs (Nat.findGreatest_le r)).trans_lt hk

/-- A step to the right or downwards goes strictly up in the componentwise order. -/
theorem lt_of_step {u v : ℕ × ℕ} (h : v = (u.1, u.2 + 1) ∨ v = (u.1 + 1, u.2)) : u < v := by
  rcases h with rfl | rfl
  · exact Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩)
  · exact Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self _, le_rfl⟩)

/-- Of the right and the lower neighbour of `u`, the one chosen by the rule of an inner slide
(the smaller entry when both are in `S`) has an entry at most that of any neighbour in `S`. -/
theorem entry_le_of_nbr {S : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ} {u x y : ℕ × ℕ}
    (hx : x = (u.1, u.2 + 1) ∨ x = (u.1 + 1, u.2)) (hy : y = (u.1, u.2 + 1) ∨ y = (u.1 + 1, u.2))
    (hxS : x ∈ S) (hyS : y ∈ S)
    (hmin : (u.1, u.2 + 1) ∈ S → (u.1 + 1, u.2) ∈ S →
      f x = min (f (u.1, u.2 + 1)) (f (u.1 + 1, u.2))) :
    f x ≤ f y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact le_rfl
  · exact (hmin hxS hyS).le.trans (min_le_right _ _)
  · exact (hmin hyS hxS).le.trans (min_le_left _ _)
  · exact le_rfl

/-- No cell of a tableau lies weakly above and to the left of a box marked `•` for it. -/
theorem not_le_of_isInnerBox {F : SkewFilling} (hF : F.IsTableau) {c : ℕ × ℕ}
    (hc : IsInnerBox F.cells c) {x : ℕ × ℕ} (hx : x ∈ F.cells) : ¬x ≤ c := by
  intro hxc
  obtain ⟨n, hn, hcn⟩ : ∃ n ∈ F.cells, c ≤ n := by
    rcases hc.2.1 with h | h
    · exact ⟨_, h, Prod.mk_le_mk.mpr ⟨Nat.le_succ _, le_rfl⟩⟩
    · exact ⟨_, h, Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ _⟩⟩
  exact hc.1 ((ordConnected_cells hF).out (mem_coe.2 hx) (mem_coe.2 hn) ⟨hxc, hcn⟩)

/-- An empty range of entries restricts every filling to the empty one. -/
theorem restrictEntries_eq_of_le {F G : SkewFilling} {a b : ℕ} (hab : b ≤ a) :
    F.restrictEntries a b = G.restrictEntries a b := by
  have h : ∀ H : SkewFilling, (H.restrictEntries a b).cells = ∅ := fun H => by
    ext x
    simp only [mem_restrictEntries_cells, Finset.notMem_empty, iff_false]
    omega
  ext x
  · rw [h, h]
  · rw [(F.restrictEntries a b).entry_eq_zero x (by simp [h]),
      (G.restrictEntries a b).entry_eq_zero x (by simp [h])]

/-- In a tableau `T` with a box `c` marked `•`, let `v` be the neighbour of a box `u ≥ c` of
`{c} ∪ T` chosen by an inner slide. Then the entry of `v` is at most that of every cell `y > u`. -/
theorem entry_le_of_lt_of_nbr {T : SkewFilling} (hT : T.IsTableau) {c u v y : ℕ × ℕ}
    (hc : IsInnerBox T.cells c) (hu : u ∈ insert c T.cells) (hcu : c ≤ u)
    (hv : v = (u.1, u.2 + 1) ∨ v = (u.1 + 1, u.2)) (hvS : v ∈ T.cells)
    (hmin : (u.1, u.2 + 1) ∈ T.cells → (u.1 + 1, u.2) ∈ T.cells →
      T.entry v = min (T.entry (u.1, u.2 + 1)) (T.entry (u.1 + 1, u.2)))
    (hy : y ∈ T.cells) (huy : u < y) : T.entry v ≤ T.entry y := by
  obtain ⟨w, hw, hwy⟩ : ∃ w, (w = (u.1, u.2 + 1) ∨ w = (u.1 + 1, u.2)) ∧ w ≤ y := by
    rcases Prod.lt_iff.mp huy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, Or.inr rfl, Prod.mk_le_mk.mpr ⟨h1, h2⟩⟩
    · exact ⟨_, Or.inl rfl, Prod.mk_le_mk.mpr ⟨h1, h2⟩⟩
  have huw : u < w := lt_of_step hw
  have hwS : w ∈ T.cells := by
    rcases mem_insert.1 ((isInnerBox_iff.mp hc).2.2.out (mem_coe.2 hu)
      (mem_coe.2 (mem_insert_of_mem hy)) ⟨huw.le, hwy⟩) with h | h
    · exact absurd ((h ▸ huw).trans_le hcu) (lt_irrefl _)
    · exact h
  exact (entry_le_of_nbr hv hw hvS hwS hmin).trans (entry_le_of_le hT hwS hy hwy)

/-- In a tableau `T` with a box `c` marked `•`, a box `u ≥ c` of `{c} ∪ T` outside
`T|_{[a, b)}`, with no cell of `T|_{[a, b)}` weakly above and to its left, is marked `•` for
`T|_{[a, b)}` once the neighbour `v` of `u` chosen by an inner slide lies in `T|_{[a, b)}`. -/
theorem isInnerBox_restrictEntries {T : SkewFilling} (hT : T.IsTableau) {c : ℕ × ℕ}
    (hc : IsInnerBox T.cells c) {a b : ℕ} {u v : ℕ × ℕ} (hcu : c ≤ u)
    (hu : u ∈ insert c T.cells) (huS' : u ∉ (T.restrictEntries a b).cells)
    (hbelow : ∀ x ∈ (T.restrictEntries a b).cells, ¬x ≤ u)
    (hv : v = (u.1, u.2 + 1) ∨ v = (u.1 + 1, u.2))
    (hmin : (u.1, u.2 + 1) ∈ T.cells → (u.1 + 1, u.2) ∈ T.cells →
      T.entry v = min (T.entry (u.1, u.2 + 1)) (T.entry (u.1 + 1, u.2)))
    (hvS' : v ∈ (T.restrictEntries a b).cells) :
    IsInnerBox (T.restrictEntries a b).cells u := by
  have memS' : ∀ {x}, x ∈ (T.restrictEntries a b).cells ↔
      x ∈ T.cells ∧ a ≤ T.entry x ∧ T.entry x < b := mem_restrictEntries_cells
  have hsub : ∀ x ∈ insert u (T.restrictEntries a b).cells, x ∈ insert c T.cells := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hu
    · exact mem_insert_of_mem (memS'.1 hx).1
  refine isInnerBox_iff.mpr ⟨huS', ?_, ⟨fun x hx z hz y hy => ?_⟩⟩
  · rcases hv with rfl | rfl
    · exact Or.inr hvS'
    · exact Or.inl hvS'
  rw [mem_coe] at hx hz ⊢
  have hySb : y ∈ insert c T.cells := (isInnerBox_iff.mp hc).2.2.out
    (mem_coe.2 (hsub x hx)) (mem_coe.2 (hsub z hz)) hy
  by_cases hyu : y = u
  · rw [hyu]
    exact mem_insert_self _ _
  have hzS' : z ∈ (T.restrictEntries a b).cells := by
    rcases mem_insert.1 hz with hzu | hz
    · exfalso
      rcases mem_insert.1 hx with hxu | hx
      · exact hyu (le_antisymm (hzu ▸ hy.2) (hxu ▸ hy.1))
      · exact hbelow x hx (hzu ▸ hy.1.trans hy.2)
    · exact hz
  have hyS : y ∈ T.cells := by
    rcases mem_insert.1 hySb with hyc | hyS
    · exfalso
      rcases mem_insert.1 hx with hxu | hx
      · exact hyu (le_antisymm (hyc ▸ hcu) (hxu ▸ hy.1))
      · exact not_le_of_isInnerBox hT hc (memS'.1 hx).1 (hyc ▸ hy.1)
    · exact hyS
  obtain ⟨hzS, -, hzb⟩ := memS'.1 hzS'
  have hyz := entry_le_of_le hT hyS hzS hy.2
  by_cases hay : a ≤ T.entry y
  · exact mem_insert_of_mem (memS'.2 ⟨hyS, hay, by omega⟩)
  exfalso
  rcases mem_insert.1 hx with hxu | hx
  · have := entry_le_of_lt_of_nbr hT hc hu hcu hv (memS'.1 hvS').1 hmin hyS
      (lt_of_le_of_ne (hxu ▸ hy.1) (Ne.symm hyu))
    have := (memS'.1 hvS').2.1
    omega
  · have := entry_le_of_le hT (memS'.1 hx).1 hyS hy.1
    have := (memS'.1 hx).2.1
    omega

/-- One inner slide commutes with restricting the entries (p. 428): if `T` is a tableau, `c` a
box marked `•` for it and `a < b`, then the restriction to `[a, b)` of the slide of `T` into `c`
is the restriction of `T`, or is obtained from it by one jeu de taquin slide (into the box where
the hole first meets the entries of the range). -/
theorem restrictEntries_jdtSlide_of_isInnerBox {T : SkewFilling} (hT : T.IsTableau)
    {c : ℕ × ℕ} (hc : IsInnerBox T.cells c) {a b : ℕ} (hab : a < b) :
    (jdtSlide T c).restrictEntries a b = T.restrictEntries a b ∨
      IsJdtSlide (T.restrictEntries a b) ((jdtSlide T c).restrictEntries a b) := by
  classical
  have hT'T : (T.restrictEntries a b).IsTableau := SkewFilling.IsTableau.restrictEntries hT a b
  have memS' : ∀ {x}, x ∈ (T.restrictEntries a b).cells ↔
      x ∈ T.cells ∧ a ≤ T.entry x ∧ T.entry x < b := mem_restrictEntries_cells
  have entS' : ∀ {x}, x ∈ (T.restrictEntries a b).cells →
      (T.restrictEntries a b).entry x = T.entry x := restrictEntries_entry_of_mem
  have hnotle : ∀ x ∈ T.cells, ¬x ≤ c := fun x hx => not_le_of_isInnerBox hT hc hx
  -- The path of the slide of `T` into `c`.
  obtain ⟨r, p, hp0, hpS, hpstep, hpr1, hpr2, -, hcells, hent1, hent2⟩ :=
    exists_jdtSlide_path hT.injOn hc.1
      (fun _ hx => hnotle _ hx (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩))
      (fun _ hx => hnotle _ hx (Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩))
  have hmono : StrictMonoOn p (Set.Iic r) :=
    strictMonoOn_Iic_of_lt_succ fun i hi => lt_of_step (hpstep i hi).1
  have hemono : ∀ s t, 1 ≤ s → s ≤ t → t ≤ r → T.entry (p s) ≤ T.entry (p t) :=
    fun s t h1 hst ht => entry_le_of_le hT (hpS s h1 (hst.trans ht))
      (hpS t (h1.trans hst) ht) (hmono.monotoneOn (hst.trans ht) ht hst)
  -- The moved entries in `[a, b)` are those of `p (k + 1), …, p q`.
  obtain ⟨k, hkr, hk⟩ := exists_threshold hemono a
  obtain ⟨q, hqr, hq⟩ := exists_threshold hemono b
  have hkq : k ≤ q := by
    rcases Nat.eq_zero_or_pos k with h0 | hk0
    · omega
    · exact (hq k hk0 hkr).1 (((hk k hk0 hkr).2 le_rfl).trans hab)
  have hpS' : ∀ j ≤ r, (p j ∈ (T.restrictEntries a b).cells ↔ k < j ∧ j ≤ q) := by
    intro j hj
    rw [memS']
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hp0]
      simp only [hc.1, false_and, false_iff]
      omega
    · have h1 := hk j hj0 hj
      have h2 := hq j hj0 hj
      constructor
      · rintro ⟨-, ha, hb⟩
        exact ⟨not_le.mp fun h => absurd (h1.2 h) (not_lt.mpr ha), h2.1 hb⟩
      · rintro ⟨hkj, hjq⟩
        exact ⟨hpS j hj0 hj, not_lt.mp fun h => absurd (h1.1 h) (not_le.mpr hkj), h2.2 hjq⟩
  have hbelow : ∀ x ∈ (T.restrictEntries a b).cells, ¬x ≤ p k := by
    intro x hx hxk
    obtain ⟨hxS, hax, -⟩ := memS'.1 hx
    rcases Nat.eq_zero_or_pos k with h0 | hk0
    · rw [h0, hp0] at hxk
      exact hnotle x hxS hxk
    · have h1 := entry_le_of_le hT hxS (hpS k hk0 hkr) hxk
      have h2 := (hk k hk0 hkr).2 le_rfl
      omega
  have hpkS' : p k ∉ (T.restrictEntries a b).cells := fun h => by
    have := (hpS' k hkr).1 h
    omega
  -- The path of the slide of `T|_{[a, b)}` into `p k`.
  obtain ⟨r', p', hp'0, hp'S, hp'step, hp'r1, hp'r2, -, hcells', hent1', hent2'⟩ :=
    exists_jdtSlide_path hT'T.injOn hpkS'
      (fun _ hx => hbelow _ hx (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩))
      (fun _ hx => hbelow _ hx (Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩))
  have hshift : ∀ t, t ≤ r' → t ≤ q - k → p' t = p (k + t) := by
    intro t
    induction t with
    | zero =>
      intro _ _
      simpa using hp'0
    | succ t ih =>
      intro ht ht'
      have ih := ih (by omega) (by omega)
      have hx := hpstep (k + t) (by omega)
      have hy := hp'step t (by omega)
      rw [ih] at hy
      have hxS' : p (k + t + 1) ∈ (T.restrictEntries a b).cells :=
        (hpS' _ (by omega)).2 ⟨by omega, by omega⟩
      have hyS' : p' (t + 1) ∈ (T.restrictEntries a b).cells := hp'S _ (by omega) ht
      have h1 : T.entry (p (k + t + 1)) ≤ T.entry (p' (t + 1)) :=
        entry_le_of_nbr hx.1 hy.1 (memS'.1 hxS').1 (memS'.1 hyS').1 hx.2
      have h2 := entry_le_of_nbr hy.1 hx.1 hyS' hxS' hy.2
      rw [entS' hxS', entS' hyS'] at h2
      exact hT.injOn (memS'.1 hyS').1 (memS'.1 hxS').1 (le_antisymm h2 h1)
  have hr' : r' = q - k := by
    rcases lt_trichotomy r' (q - k) with h | h | h
    · exfalso
      have hpr' := hshift r' le_rfl h.le
      have hx := hpstep (k + r') (by omega)
      have hxS' : p (k + r' + 1) ∈ (T.restrictEntries a b).cells :=
        (hpS' _ (by omega)).2 ⟨by omega, by omega⟩
      rw [hpr'] at hp'r1 hp'r2
      rcases hx.1 with hx1 | hx1 <;> rw [hx1] at hxS'
      · exact hp'r1 hxS'
      · exact hp'r2 hxS'
    · exact h
    · exfalso
      have hpq := hshift (q - k) h.le le_rfl
      have hy := hp'step (q - k) h
      rw [hpq, show k + (q - k) = q by omega] at hy
      have hyS' := hp'S (q - k + 1) (by omega) h
      obtain ⟨hyS, -, hyb⟩ := memS'.1 hyS'
      rcases (show q = r ∨ q < r by omega) with hqr' | hqr'
      · subst hqr'
        rcases hy.1 with h1 | h1 <;> rw [h1] at hyS
        · exact hpr1 hyS
        · exact hpr2 hyS
      · have hx := hpstep q hqr'
        have h1 := entry_le_of_nbr hx.1 hy.1 (hpS (q + 1) (by omega) (by omega)) hyS hx.2
        have h2 := hq (q + 1) (by omega) (by omega)
        have hge : b ≤ T.entry (p (q + 1)) := not_lt.mp fun h' => absurd (h2.1 h') (by omega)
        omega
  have hp'r' : p' r' = p q := by
    rw [hshift r' le_rfl hr'.le, hr', show k + (q - k) = q by omega]
  -- Comparison of the restriction of `jdt_c(T)` with `jdt_{p k}(T|_{[a, b)})`.
  have hkey : ∀ x, (x ∈ ((jdtSlide T c).restrictEntries a b).cells ↔
      x ∈ (jdtSlide (T.restrictEntries a b) (p k)).cells) ∧
      (x ∈ (jdtSlide (T.restrictEntries a b) (p k)).cells →
        (jdtSlide T c).entry x = (jdtSlide (T.restrictEntries a b) (p k)).entry x) := by
    intro x
    rw [mem_restrictEntries_cells]
    by_cases hx : ∃ j ≤ r, x = p j
    · obtain ⟨j, hjr, rfl⟩ := hx
      have hR : p j ∈ (jdtSlide (T.restrictEntries a b) (p k)).cells ↔ k ≤ j ∧ j < q := by
        rw [hcells', hp'r', mem_erase, mem_insert, hpS' j hjr]
        constructor
        · rintro ⟨hne, heq | h⟩
          · have := hmono.injOn hjr hkr heq
            have : j ≠ q := fun h => hne (congrArg p h)
            omega
          · have : j ≠ q := fun h => hne (congrArg p h)
            omega
        · rintro ⟨h1, h2⟩
          refine ⟨fun heq => by have := hmono.injOn hjr hqr heq; omega, ?_⟩
          rcases h1.lt_or_eq with h | rfl
          · exact Or.inr ⟨h, h2.le⟩
          · exact Or.inl rfl
      have hJ : p j ∈ (jdtSlide T c).cells ↔ j < r := by
        rw [hcells, mem_erase, mem_insert]
        constructor
        · rintro ⟨hne, -⟩
          exact lt_of_le_of_ne hjr fun h => hne (congrArg p h)
        · intro h
          refine ⟨fun heq => absurd (hmono.injOn hjr (le_refl r) heq) h.ne, ?_⟩
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · exact Or.inl hp0
          · exact Or.inr (hpS j hj0 hjr)
      rw [hR, hJ]
      constructor
      · constructor
        · rintro ⟨hjr', ha, hb⟩
          rw [hent1 j hjr'] at ha hb
          have h1 := hk (j + 1) (by omega) hjr'
          have h2 := hq (j + 1) (by omega) hjr'
          exact ⟨by_contra fun h => absurd (h1.2 (by omega)) (not_lt.mpr ha), by
            have := h2.1 hb; omega⟩
        · rintro ⟨h1, h2⟩
          have hjr' : j < r := by omega
          rw [hent1 j hjr']
          have h3 := hk (j + 1) (by omega) hjr'
          have h4 := hq (j + 1) (by omega) hjr'
          exact ⟨hjr', not_lt.mp fun h => absurd (h3.1 h) (by omega), h4.2 (by omega)⟩
      · rintro ⟨h1, h2⟩
        have hjr' : j < r := by omega
        rw [hent1 j hjr']
        have hpj : p j = p' (j - k) := by
          rw [hshift (j - k) (by omega) (by omega), show k + (j - k) = j by omega]
        rw [hpj, hent1' (j - k) (by omega), hshift (j - k + 1) (by omega) (by omega),
          show k + (j - k + 1) = j + 1 by omega, entS' ((hpS' (j + 1) hjr').2 ⟨by omega, h2⟩)]
    · push Not at hx
      have hJ : x ∈ (jdtSlide T c).cells ↔ x ∈ T.cells := by
        rw [hcells, mem_erase, mem_insert]
        constructor
        · rintro ⟨-, h | h⟩
          · exact absurd (h.trans hp0.symm) (hx 0 (Nat.zero_le _))
          · exact h
        · intro h
          exact ⟨hx r le_rfl, Or.inr h⟩
      have hR : x ∈ (jdtSlide (T.restrictEntries a b) (p k)).cells ↔
          x ∈ (T.restrictEntries a b).cells := by
        rw [hcells', hp'r', mem_erase, mem_insert]
        constructor
        · rintro ⟨-, h | h⟩
          · exact absurd h (hx k hkr)
          · exact h
        · intro h
          exact ⟨hx q hqr, Or.inr h⟩
      have hJe : x ∈ (jdtSlide T c).cells → (jdtSlide T c).entry x = T.entry x := fun h =>
        hent2 x h fun i hi => hx i hi.le
      rw [hR, memS']
      constructor
      · constructor
        · rintro ⟨h1, h2, h3⟩
          rw [hJe h1] at h2 h3
          exact ⟨hJ.1 h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          have h1' := hJ.2 h1
          rw [hJe h1']
          exact ⟨h1', h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hxR : x ∈ (jdtSlide (T.restrictEntries a b) (p k)).cells := hR.2 (memS'.2 ⟨h1, h2, h3⟩)
        rw [hJe (hJ.2 h1), hent2' x hxR fun i hi => by
            rw [hshift i hi.le (by omega)]
            exact hx _ (by omega),
          entS' (memS'.2 ⟨h1, h2, h3⟩)]
  have heq : (jdtSlide T c).restrictEntries a b = jdtSlide (T.restrictEntries a b) (p k) := by
    ext x
    · exact (hkey x).1
    · by_cases hx : x ∈ (jdtSlide (T.restrictEntries a b) (p k)).cells
      · rw [restrictEntries_entry_of_mem ((hkey x).1.2 hx), (hkey x).2 hx]
      · rw [((jdtSlide T c).restrictEntries a b).entry_eq_zero x fun h => hx ((hkey x).1.1 h),
          (jdtSlide (T.restrictEntries a b) (p k)).entry_eq_zero x hx]
  rcases hkq.lt_or_eq with hkq' | hkq'
  · -- Some moved entry lies in `[a, b)`: one slide, into `p k`.
    right
    refine ⟨p k, Or.inl (isInnerBox_restrictEntries hT hc ?_ ?_ hpkS' hbelow
      (hpstep k (by omega)).1 (hpstep k (by omega)).2
      ((hpS' (k + 1) (by omega)).2 ⟨by omega, by omega⟩)), heq⟩
    · simpa [hp0] using hmono.monotoneOn (Nat.zero_le r) hkr (Nat.zero_le k)
    · rcases Nat.eq_zero_or_pos k with h0 | hk0
      · rw [h0, hp0]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (hpS k hk0 hkr)
  · -- No moved entry lies in `[a, b)`: the restrictions are equal.
    left
    rw [heq]
    have hr0 : r' = 0 := by omega
    have hRc : (jdtSlide (T.restrictEntries a b) (p k)).cells = (T.restrictEntries a b).cells := by
      rw [hcells', hr0, hp'0, erase_insert hpkS']
    ext x
    · rw [hRc]
    · by_cases hx : x ∈ (jdtSlide (T.restrictEntries a b) (p k)).cells
      · exact hent2' x hx fun i hi => absurd hi (by omega)
      · rw [(jdtSlide (T.restrictEntries a b) (p k)).entry_eq_zero x hx,
          (T.restrictEntries a b).entry_eq_zero x (hRc ▸ hx)]

/-- One slide commutes with restricting the entries (p. 428): if `T` is a tableau and `c` a box
marked `•` or `∘` for it, then `T|_{[a, b)} ~jdt jdt_c(T)|_{[a, b)}`. -/
theorem jdtEquiv_restrictEntries_jdtSlide {T : SkewFilling} (hT : T.IsTableau) {c : ℕ × ℕ}
    (hc : IsInnerBox T.cells c ∨ IsOuterBox T.cells c) (a b : ℕ) :
    JdtEquiv (T.restrictEntries a b) ((jdtSlide T c).restrictEntries a b) := by
  rcases le_or_gt b a with hab | hab
  · have h : T.restrictEntries a b = (jdtSlide T c).restrictEntries a b :=
      restrictEntries_eq_of_le hab
    rw [h]
    exact Relation.ReflTransGen.refl
  have hinner : ∀ {U : SkewFilling}, U.IsTableau → ∀ {d}, IsInnerBox U.cells d →
      JdtEquiv (U.restrictEntries a b) ((jdtSlide U d).restrictEntries a b) := by
    intro U hU d hd
    rcases restrictEntries_jdtSlide_of_isInnerBox hU hd hab with h | h
    · rw [h]
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h
  rcases hc with hc | hc
  · exact hinner hT hc
  · have hU := (hT.jdtSlide (Or.inr hc)).1
    have hrev := jdtSlide_slideHole hT (Or.inr hc)
    have h := hinner hU (hrev.2.1 hc)
    rw [hrev.2.2] at h
    exact JdtEquiv.symm (SkewFilling.IsTableau.restrictEntries hU a b) h

/-- Jeu de taquin commutes with restricting the entries to a range of values (p. 428, "jeu de
taquin is such that these operations commute with removing the entries that are less than (or
larger than) an arbitrary threshold value `a`"): if `F` is a tableau and `F ~jdt G`, then for all
`a, b` the partial tableaux of the entries `a ≤ x < b` satisfy `F|_{[a, b)} ~jdt G|_{[a, b)}`.
Removing the entries `< a` is the case `b` larger than every entry; removing the entries `≥ b` is
the case `a = 0`. -/
@[enumerative_combinatorics "lem_7A1_2_p428_jdt_restrict"]
theorem JdtEquiv.restrictEntries {F G : SkewFilling} (hF : F.IsTableau) (h : JdtEquiv F G)
    (a b : ℕ) : JdtEquiv (F.restrictEntries a b) (G.restrictEntries a b) := by
  have key : G.IsTableau ∧ JdtEquiv (F.restrictEntries a b) (G.restrictEntries a b) := by
    unfold JdtEquiv at h
    induction h with
    | refl => exact ⟨hF, Relation.ReflTransGen.refl⟩
    | tail _ hst ih =>
      obtain ⟨c, hc, rfl⟩ := hst
      exact ⟨(ih.1.jdtSlide hc).1,
        Relation.ReflTransGen.trans ih.2 (jdtEquiv_restrictEntries_jdtSlide ih.1 hc a b)⟩
  exact key.2

end

end EnumerativeCombinatorics

