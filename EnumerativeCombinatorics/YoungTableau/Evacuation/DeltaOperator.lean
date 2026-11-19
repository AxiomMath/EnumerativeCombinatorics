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
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.DiagramChain
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideSequence
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthDiagramShape
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthLocalRule
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthSymmetry
public import EnumerativeCombinatorics.Poset.Promotion.PromotionEvacuation

/-!
# The operator `Δ`, the entries of `evac` and Proposition A1.2.9

Results of Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics*
Vol. 2 (Cambridge, 1999), "Jeu de Taquin" (by S. Fomin), pp. 425-426: `Δ` of a standard tableau
of straight shape is a standard tableau of straight shape with one cell fewer, the entries of
`evac(Q)` are read off the shapes of the iterates `Δ^k(Q)`, and evacuation is an involution
(Proposition A1.2.9).

## Main results

* `SkewFilling.IsStandard.delta`: `Δ(Q)` is a standard tableau of straight shape whose
  cells are those of `Q` except one.
* `evac_entry_lt_iff`: `evac(Q)` is a standard tableau with the cells of `Q`, and a cell
  holds an entry `< j` in it exactly when it is a cell of `Δ^{N-j}(Q)`.
* `evac_evac_of_evac_ofSSYT_entry`: Proposition A1.2.9, `evac(evac(Q)) = Q`, from the
  identification `evac_ofSSYT_entry` taken as a hypothesis.

## Implementation notes

Proposition A1.2.9 is deduced from Theorem 3.20.1(a) of Volume 1,
`evacuation_evacuation_labelFn`, on the poset of the cells of the shape of `Q`, through the
identification of `evac` with the evacuation of Volume 1 (`evac_ofSSYT_entry`), which is taken
as a hypothesis. A standard tableau of straight shape is the filling of a standard Young tableau
of its shape (`exists_standardYoungTableau`), and its entries are a linear extension of the
poset of its cells (`exists_linearExtension`).

## The Schützenberger involution and RSK

The results on evacuation in Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999), "Jeu de Taquin" (by S. Fomin), pp. 425-429: evacuation
is an involution on the standard tableaux of a given shape (Proposition A1.2.9), and agrees with
the evacuation of Volume 1 on the poset of cells of the shape; the letters of `w^♯` (p. 427);
`w^♯ →RSK (evac(P), evac(Q))` when `w →RSK (P, Q)` (Theorem A1.2.10), with the facts its proof
uses on p. 428 (jeu de taquin commutes with restricting the entries to a range of values, the
insertion tableaux of the large and of the small letters of `w`, `(w⁻¹)^♯ = (w^♯)⁻¹`); and the
recording tableau of `w w_0 = w_n ⋯ w_1` is `evac(Q)ᵗ` (Corollary A1.2.11).

The insertion half of Corollary A1.2.11, `w w_0 →RSK (Pᵗ, ·)`, is Theorem 7.23.16,
`rsk_permNatMatrix_mul_revPerm_fst` (in
`EnumerativeCombinatorics.YoungTableau.RowColumnInsertion`), and is not stated again here.

### Conventions

* Cells are `0`-indexed `(row, column)` pairs, row `0` on top (English notation), as in
  `EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic`.
* A standard tableau with `N` cells has entries `0, …, N - 1` (the book's `1, …, N`).
* A permutation `w ∈ 𝔖_n` is an `Equiv.Perm (Fin n)` with values `0, …, n - 1`; its one-line word
  is `oneLineWord w`. Products of permutations are compositions, `(u * v) k = u (v k)`, so
  `w w_0 = w_n ⋯ w_1` is `w * Fin.revPerm` and `w^♯ = w_0 w w_0` is `permSharp w`.
* `w →RSK (P, Q)` is Chapter 7's `rsk (permNatMatrix w) = (P, Q)` (row lists, top row first), read
  as fillings by `SkewFilling.ofRows`.
* The book's `w_{>a}` and `P_{>a}` (the entries `> a`, decreased by `a`) are taken here without
  the shift: the letters and entries `≥ a` (`0`-indexed), with their values. Row insertion and jeu
  de taquin only compare entries, so the shift changes nothing.

The tagged statements of this group are stated in the files that prove them:
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.OfRows`, this file,
`EnumerativeCombinatorics.YoungTableau.Evacuation.PosetEvacuation`,
`EnumerativeCombinatorics.YoungTableau.Evacuation.PermSharp`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.RestrictEntries`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Relabel`,
`EnumerativeCombinatorics.YoungTableau.Evacuation.PermSharpRSK`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-- In a standard tableau of straight shape, every cell other than `(0, 0)` holds an entry
`≥ 1`. -/
theorem one_le_entry {Q : SkewFilling} (hQ : Q.IsStandard) (hQs : Q.IsStraight) {x : ℕ × ℕ}
    (hx : x ∈ Q.cells) (hx0 : x ≠ (0, 0)) : 1 ≤ Q.entry x := by
  obtain ⟨i, j⟩ := x
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hj : 0 < j := Nat.pos_of_ne_zero fun h => hx0 (by rw [h])
    have h00 : ((0, 0) : ℕ × ℕ) ∈ Q.cells :=
      hQs (show ((0, 0) : ℕ × ℕ) ≤ (0, j) from ⟨le_rfl, Nat.zero_le _⟩) hx
    have := hQ.1.row_lt 0 0 j h00 hx hj
    omega
  · have h0j : ((0, j) : ℕ × ℕ) ∈ Q.cells :=
      hQs (show ((0, j) : ℕ × ℕ) ≤ (i, j) from ⟨Nat.zero_le _, le_rfl⟩) hx
    have := hQ.1.col_lt 0 i j h0j hx hi
    omega

/-- Removing the box `(0, 0)` of a standard tableau of straight shape and decreasing the other
entries by `1` gives a standard tableau. -/
theorem isStandard_erase {Q : SkewFilling} (hQ : Q.IsStandard) (hQs : Q.IsStraight)
    (h00 : ((0, 0) : ℕ × ℕ) ∈ Q.cells) :
    (SkewFilling.mk' (Q.cells.erase (0, 0)) fun c => Q.entry c - 1).IsStandard := by
  set F : SkewFilling := SkewFilling.mk' (Q.cells.erase (0, 0)) fun c => Q.entry c - 1
  have hcells : F.cells = Q.cells.erase (0, 0) := rfl
  have hent : ∀ c ∈ F.cells, F.entry c = Q.entry c - 1 := fun c hc => if_pos hc
  have hone : ∀ c ∈ F.cells, 1 ≤ Q.entry c := fun c hc =>
    one_le_entry hQ hQs (mem_of_mem_erase hc) (ne_of_mem_erase hc)
  have hinj : Set.InjOn F.entry F.cells := by
    intro a ha b hb hab
    rw [hent a ha, hent b hb] at hab
    have := hone a ha
    have := hone b hb
    exact hQ.1.injOn (mem_of_mem_erase ha) (mem_of_mem_erase hb) (by omega)
  refine ⟨⟨?_, ?_, ?_, hinj⟩, ?_⟩
  · rw [isSkewShape_iff_ordConnected]
    refine ⟨fun x hx z hz y hy => ?_⟩
    have hx' : x ∈ Q.cells.erase (0, 0) := hx
    have hz' : z ∈ Q.cells.erase (0, 0) := hz
    refine mem_erase.2 ⟨fun hy0 => ne_of_mem_erase hx' ?_, hQs hy.2 (mem_of_mem_erase hz')⟩
    have h1 := hy.1
    rw [hy0] at h1
    exact Prod.ext (Nat.le_zero.1 h1.1) (Nat.le_zero.1 h1.2)
  · intro i j j' h1 h2 hlt
    rw [hent _ h1, hent _ h2]
    have := hQ.1.row_lt i j j' (mem_of_mem_erase h1) (mem_of_mem_erase h2) hlt
    have := hone _ h1
    omega
  · intro i i' j h1 h2 hlt
    rw [hent _ h1, hent _ h2]
    have := hQ.1.col_lt i i' j (mem_of_mem_erase h1) (mem_of_mem_erase h2) hlt
    have := hone _ h1
    omega
  · have hcard : F.cells.card = Q.cells.card - 1 := by rw [hcells, card_erase_of_mem h00]
    refine eq_of_subset_of_card_le ?_ (by rw [card_range, card_image_of_injOn hinj])
    intro y hy
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hy
    have hQc : Q.entry c ∈ range Q.cells.card := hQ.2 ▸ mem_image_of_mem _ (mem_of_mem_erase hc)
    rw [mem_range] at hQc ⊢
    rw [hent c hc, hcard]
    have := hone c hc
    omega

/-- A filling with no cells is a standard tableau. -/
theorem isStandard_of_cells_eq_empty {T : SkewFilling} (hT : T.cells = ∅) : T.IsStandard := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [isSkewShape_iff_ordConnected, hT, coe_empty]
    exact Set.ordConnected_empty
  · intro i j j' h1
    simp [hT] at h1
  · intro i i' j h1
    simp [hT] at h1
  · intro a ha
    simp [hT] at ha
  · rw [hT, image_empty, card_empty, range_zero]

/-- Removing a corner `p` (a cell with no cell to its right or below it) from a lower set of
`ℕ × ℕ` gives a lower set. -/
theorem isLowerSet_erase_of_corner {s : Finset (ℕ × ℕ)} (hs : IsLowerSet (s : Set (ℕ × ℕ)))
    {p : ℕ × ℕ} (hright : (p.1, p.2 + 1) ∉ s) (hdown : (p.1 + 1, p.2) ∉ s) :
    IsLowerSet ((s.erase p : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro a b hba ha
  rw [mem_coe] at ha ⊢
  refine mem_erase.2 ⟨fun hb => ?_, hs hba (mem_of_mem_erase ha)⟩
  rw [hb] at hba
  have hne : p ≠ a := fun h => ne_of_mem_erase ha h.symm
  have hlt : p.1 < a.1 ∨ p.2 < a.2 := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact hne (Prod.ext (le_antisymm hba.1 hcon.1) (le_antisymm hba.2 hcon.2))
  rcases hlt with hlt | hlt
  · exact hdown (hs (show (p.1 + 1, p.2) ≤ a from ⟨hlt, hba.2⟩) (mem_of_mem_erase ha))
  · exact hright (hs (show (p.1, p.2 + 1) ≤ a from ⟨hba.1, hlt⟩) (mem_of_mem_erase ha))

/-- `Δ` of a standard tableau of straight shape (p. 425, implicit in the use of
`Δ^{n-1}(Q), …, Δ(Q)` as standard tableaux in (A1.137)): if `Q` is a standard tableau of straight
shape with at least one cell, then `Δ(Q)` is a standard tableau of straight shape whose cells are
those of `Q` except one cell `h` of `Q`. -/
@[enumerative_combinatorics "lem_7A1_2_p425_delta_standard"]
theorem SkewFilling.IsStandard.delta {Q : SkewFilling} (hQ : Q.IsStandard) (hQs : Q.IsStraight)
    (hN : Q.cells.Nonempty) :
    (EnumerativeCombinatorics.delta Q).IsStandard ∧ (EnumerativeCombinatorics.delta Q).IsStraight ∧
      ∃ h ∈ Q.cells, (EnumerativeCombinatorics.delta Q).cells = Q.cells.erase h := by
  have h00 : ((0, 0) : ℕ × ℕ) ∈ Q.cells := by
    obtain ⟨x, hx⟩ := hN
    exact hQs (show ((0, 0) : ℕ × ℕ) ≤ x from ⟨Nat.zero_le _, Nat.zero_le _⟩) hx
  set F : SkewFilling := SkewFilling.mk' (Q.cells.erase (0, 0)) fun c => Q.entry c - 1
  have hFs : F.IsStandard := isStandard_erase hQ hQs h00
  have hδ : EnumerativeCombinatorics.delta Q = EnumerativeCombinatorics.jdtSlide F (0, 0) := rfl
  have hins : insert (0, 0) F.cells = Q.cells := insert_erase h00
  obtain ⟨r, p, hp0, hpF, -, hr1, hr2, -, hcells, -, -⟩ :=
    exists_jdtSlide_path hFs.1.injOn (b := (0, 0)) (notMem_erase _ _) (by simp) (by simp)
  have hpQ : p r ∈ Q.cells := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · rw [hr, hp0]
      exact h00
    · exact mem_of_mem_erase (hpF r hr le_rfl)
  have hright : ((p r).1, (p r).2 + 1) ∉ Q.cells := fun h =>
    hr1 (mem_erase.2 ⟨by simp [Prod.ext_iff], h⟩)
  have hdown : ((p r).1 + 1, (p r).2) ∉ Q.cells := fun h =>
    hr2 (mem_erase.2 ⟨by simp [Prod.ext_iff], h⟩)
  have hDcells : (EnumerativeCombinatorics.delta Q).cells = Q.cells.erase (p r) := by
    rw [hδ, hcells, hins]
  refine ⟨?_, ?_, p r, hpQ, hDcells⟩
  · by_cases hone : Q.cells = {(0, 0)}
    · have hpr : p r = (0, 0) := mem_singleton.1 (hone ▸ hpQ)
      exact isStandard_of_cells_eq_empty (by rw [hDcells, hone, hpr, erase_singleton])
    · rw [hδ]
      refine SkewFilling.IsStandard.jdtSlide hFs (Or.inl ⟨notMem_erase _ _, ?_, ?_⟩)
      · obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Q.cells, x ≠ (0, 0) := by
          by_contra hcon
          exact hone (eq_singleton_iff_unique_mem.2 ⟨h00, fun x hx => not_not.1 fun h =>
            hcon ⟨x, hx, h⟩⟩)
        rcases Nat.eq_zero_or_pos x.1 with h1 | h1
        · have h2 : 0 < x.2 := Nat.pos_of_ne_zero fun h => hx0 (Prod.ext h1 h)
          exact Or.inr (mem_erase.2 ⟨by simp, hQs ⟨Nat.zero_le _, h2⟩ hx⟩)
        · exact Or.inl (mem_erase.2 ⟨by simp, hQs ⟨h1, Nat.zero_le _⟩ hx⟩)
      · rw [hins, isSkewShape_iff_ordConnected]
        exact hQs.ordConnected
  · unfold SkewFilling.IsStraight
    rw [hDcells]
    exact isLowerSet_erase_of_corner hQs hright hdown

/-- The iterates of `Δ` on a standard tableau of straight shape with `N` cells: for `k ≤ N`,
`Δ^k(Q)` is a standard tableau of straight shape with `N - k` cells, and for `k < N` the cells of
`Δ^{k+1}(Q)` are those of `Δ^k(Q)` except one. -/
theorem delta_iterate {Q : SkewFilling} (hQ : Q.IsStandard) (hQs : Q.IsStraight) :
    ∀ k ≤ Q.cells.card, (delta^[k] Q).IsStandard ∧ (delta^[k] Q).IsStraight ∧
      (delta^[k] Q).cells.card = Q.cells.card - k ∧
      (k < Q.cells.card → ∃ h ∈ (delta^[k] Q).cells,
        (delta^[k + 1] Q).cells = (delta^[k] Q).cells.erase h) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨hQ, hQs, rfl, fun hN => ?_⟩
    simpa using SkewFilling.IsStandard.delta hQ hQs (card_pos.1 hN) |>.2.2
  | succ k ih =>
    obtain ⟨hs, hst, hc, hstep⟩ := ih (by omega)
    obtain ⟨h, hh, hcells⟩ := hstep (by omega)
    obtain ⟨hs', hst', -⟩ := SkewFilling.IsStandard.delta hs hst ⟨h, hh⟩
    rw [Function.iterate_succ_apply'] at hcells ⊢
    refine ⟨hs', hst', ?_, fun hN => ?_⟩
    · rw [hcells, card_erase_of_mem hh, hc]
      omega
    · simp only [Function.iterate_succ_apply']
      refine (SkewFilling.IsStandard.delta hs' hst' (card_pos.1 ?_)).2.2
      rw [hcells, card_erase_of_mem hh, hc]
      omega

/-- The entries of `evac(Q)` (pp. 425-426, the book's "by definition"): if `Q` is a standard
tableau of straight shape with `N` cells, then `evac(Q)` is a standard tableau with the cells of
`Q`, and for `j ≤ N` a cell `x` of `Q` holds an entry `< j` in `evac(Q)` if and only if `x` is a
cell of `Δ^{N-j}(Q)`. (The book's `evac(Q)_{≤ j}`, entries `1, …, j`, is the part of the entries
`0, …, j - 1` here.) -/
@[enumerative_combinatorics "lem_7A1_2_p426_evac_entry_lt"]
theorem evac_entry_lt_iff {Q : SkewFilling} (hQ : Q.IsStandard) (hQs : Q.IsStraight) :
    (evac Q).IsStandard ∧ (evac Q).cells = Q.cells ∧
      ∀ j ≤ Q.cells.card, ∀ x ∈ Q.cells,
        (evac Q).entry x < j ↔ x ∈ (delta^[Q.cells.card - j] Q).cells := by
  classical
  set N := Q.cells.card with hN
  set c : ℕ → Finset (ℕ × ℕ) := fun k => (delta^[N - k] Q).cells with hcdef
  have hit := delta_iterate hQ hQs
  have hlow : ∀ i ≤ N, IsLowerSet (c i : Set (ℕ × ℕ)) := fun i _ =>
    (hit (N - i) (by omega)).2.1
  have hstep : ∀ i < N, ∃ h ∈ c (i + 1), c i = (c (i + 1)).erase h := by
    intro i hi
    have := (hit (N - (i + 1)) (by omega)).2.2.2 (by omega)
    simp only [hcdef]
    rwa [show N - i = N - (i + 1) + 1 by omega]
  have hsub : ∀ i < N, c i ⊆ c (i + 1) := fun i hi => by
    obtain ⟨h, -, he⟩ := hstep i hi
    rw [he]
    exact erase_subset _ _
  have hcard : ∀ i < N, (c (i + 1)).card = (c i).card + 1 := fun i hi => by
    obtain ⟨h, hh, he⟩ := hstep i hi
    rw [he, card_erase_of_mem hh]
    have := card_pos.2 ⟨h, hh⟩
    omega
  have hc0 : c 0 = ∅ := by
    have := (hit N le_rfl).2.2.1
    simp only [hcdef, Nat.sub_zero]
    exact card_eq_zero.1 (by omega)
  have hcN : c N = Q.cells := by simp [hcdef]
  obtain ⟨hstd, hcells, hentry⟩ := ofChain_isStandard hlow hsub hcard
  have hevac : evac Q = ofChain c N := rfl
  rw [hc0, hcN, sdiff_empty] at hcells
  have hmono : ∀ a b, a ≤ b → b ≤ N → c a ⊆ c b := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact Subset.rfl
    | succ b _ ih => exact (ih (by omega)).trans (hsub b (by omega))
  refine ⟨hevac ▸ hstd, hevac ▸ hcells, fun j hj x hx => ?_⟩
  have hex : ∃ m, x ∈ c m := ⟨N, hcN ▸ hx⟩
  set m := Nat.find hex with hm
  have hxm : x ∈ c m := Nat.find_spec hex
  have hmN : m ≤ N := Nat.find_min' hex (hcN ▸ hx)
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h, hc0] at hxm
  have hxm' : x ∉ c (m - 1) := Nat.find_min hex (by omega)
  have hent : (evac Q).entry x = m - 1 := by
    rw [hevac]
    refine hentry (m - 1) (by omega) x (mem_sdiff.2 ⟨?_, hxm'⟩)
    rwa [show m - 1 + 1 = m by omega]
  change _ ↔ x ∈ c j
  rw [hent]
  refine ⟨fun _ => hmono m j (by omega) hj hxm, fun hxj => ?_⟩
  have := Nat.find_min' hex hxj
  omega

/-- A standard tableau of straight shape whose cells are those of the Young diagram `λ` is the
filling of a standard Young tableau of shape `λ`, with the same entries. -/
theorem exists_standardYoungTableau {T : SkewFilling} (hT : T.IsStandard) {lam : YoungDiagram}
    (hc : T.cells = lam.cells) :
    ∃ Y : StandardYoungTableau lam, SkewFilling.ofSSYT Y.1 = T ∧
      ∀ i j, Y.1 i j = T.entry (i, j) := by
  classical
  let S : SemistandardYoungTableau lam :=
    { entry := fun i j => T.entry (i, j)
      row_weak' := fun {i j1 j2} hlt h2 => by
        have h2' : (i, j2) ∈ T.cells := hc ▸ h2
        have h1 : (i, j1) ∈ T.cells :=
          hc ▸ lam.isLowerSet (show ((i, j1) : ℕ × ℕ) ≤ (i, j2) from ⟨le_rfl, hlt.le⟩) h2
        exact (hT.1.row_lt i j1 j2 h1 h2' hlt).le
      col_strict' := fun {i1 i2 j} hlt h2 => by
        have h2' : (i2, j) ∈ T.cells := hc ▸ h2
        have h1 : (i1, j) ∈ T.cells :=
          hc ▸ lam.isLowerSet (show ((i1, j) : ℕ × ℕ) ≤ (i2, j) from ⟨hlt.le, le_rfl⟩) h2
        exact hT.1.col_lt i1 i2 j h1 h2' hlt
      zeros' := fun {i j} h => T.entry_eq_zero _ (hc ▸ h) }
  have hstd : IsStandardTableau S := by
    intro k
    have hones : onesExp lam.cells.card k = if k < lam.cells.card then 1 else 0 := by
      simp [onesExp, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [hones, tabContent]
    have hfilt : lam.cells.filter (fun c => S c.1 c.2 = k) =
        T.cells.filter fun c => T.entry c = k := by
      rw [hc]
      rfl
    rw [hfilt]
    split_ifs with hk
    · have hk' : k ∈ T.cells.image T.entry := by rwa [hT.2, mem_range, hc]
      obtain ⟨c0, hc0, hc0k⟩ := mem_image.1 hk'
      refine card_eq_one.2 ⟨c0, ext fun y => ?_⟩
      simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨hy, hyk⟩ => hT.1.injOn hy hc0 (hyk.trans hc0k.symm), ?_⟩
      rintro rfl
      exact ⟨hc0, hc0k⟩
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy hyk => hk ?_)
      have : T.entry y ∈ range T.cells.card := hT.2 ▸ mem_image_of_mem _ hy
      rwa [mem_range, hc, hyk] at this
  refine ⟨⟨S, hstd⟩, ?_, fun i j => rfl⟩
  refine SkewFilling.ext hc.symm (funext fun x => ?_)
  change (if x ∈ lam.cells then T.entry (x.1, x.2) else 0) = T.entry x
  split_ifs with hx
  · rfl
  · exact (T.entry_eq_zero _ (hc ▸ hx)).symm

/-- The entries of a standard tableau of straight shape are a linear extension of the poset of
its cells, ordered componentwise. -/
theorem exists_linearExtension {T : SkewFilling} (hT : T.IsStandard) {lam : YoungDiagram}
    (hc : T.cells = lam.cells) :
    ∃ f : lam.cells ≃ Fin (Fintype.card lam.cells), f ∈ linearExtensions lam.cells ∧
      labelFn f = fun x : lam.cells => T.entry x := by
  classical
  have hmem : ∀ x : lam.cells, (x : ℕ × ℕ) ∈ T.cells := fun x => by rw [hc]; exact x.2
  have hlt : ∀ x : lam.cells, T.entry x < Fintype.card lam.cells := fun x => by
    have : T.entry x ∈ range T.cells.card := hT.2 ▸ mem_image_of_mem _ (hmem x)
    rwa [mem_range, hc, ← Fintype.card_coe] at this
  let g : lam.cells → Fin (Fintype.card lam.cells) := fun x => ⟨T.entry x, hlt x⟩
  have hinj : Function.Injective g := fun x y hxy =>
    Subtype.ext (hT.1.injOn (hmem x) (hmem y) (congrArg Fin.val hxy))
  have hbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, by simp⟩
  refine ⟨Equiv.ofBijective g hbij, mem_filter.2 ⟨mem_univ _, fun x y hxy => ?_⟩, rfl⟩
  change T.entry x ≤ T.entry y
  have hxy' : (x : ℕ × ℕ) ≤ y := hxy
  have hm : ((x : ℕ × ℕ).1, (y : ℕ × ℕ).2) ∈ T.cells := by
    rw [hc]
    exact lam.isLowerSet (show ((x : ℕ × ℕ).1, (y : ℕ × ℕ).2) ≤ (y : ℕ × ℕ) from
      ⟨hxy'.1, le_rfl⟩) y.2
  have h1 : T.entry x ≤ T.entry ((x : ℕ × ℕ).1, (y : ℕ × ℕ).2) := by
    rcases hxy'.2.lt_or_eq with h | h
    · exact (hT.1.row_lt _ _ _ (hmem x) hm h).le
    · rw [← h]
  have h2 : T.entry ((x : ℕ × ℕ).1, (y : ℕ × ℕ).2) ≤ T.entry y := by
    rcases hxy'.1.lt_or_eq with h | h
    · exact (hT.1.col_lt _ _ _ hm (hmem y) h).le
    · rw [h]
  exact h1.trans h2

/-- **Proposition A1.2.9** (p. 426): the map `Q ↦ evac(Q)` is an involution on the standard
tableaux of a given straight shape. Deduced from Theorem 3.20.1(a) of Volume 1 through the
identification `evac_ofSSYT_entry` of `evac` with the evacuation of Volume 1. -/
theorem evac_evac_of_evac_ofSSYT_entry
    (evac_ofSSYT_entry : ∀ {lam : YoungDiagram} (Q : StandardYoungTableau lam) (c : lam.cells),
      (evac (SkewFilling.ofSSYT Q.1)).entry c =
        evacuation (fun x : lam.cells => Q.1 x.1.1 x.1.2) c)
    {Q : SkewFilling} (hQ : Q.IsStandard) (hQs : Q.IsStraight) :
    (evac Q).IsStandard ∧ (evac Q).cells = Q.cells ∧ evac (evac Q) = Q := by
  obtain ⟨hE, hEc, -⟩ := evac_entry_lt_iff hQ hQs
  have hEs : (evac Q).IsStraight := by rwa [SkewFilling.IsStraight, hEc]
  obtain ⟨-, hEEc, -⟩ := evac_entry_lt_iff hE hEs
  refine ⟨hE, hEc, ?_⟩
  let lam : YoungDiagram := ⟨Q.cells, hQs⟩
  have hentry : ∀ {T : SkewFilling}, T.IsStandard → T.cells = lam.cells →
      ∀ x : lam.cells, (evac T).entry x = evacuation (fun x : lam.cells => T.entry x) x := by
    intro T hT hc x
    obtain ⟨Y, rfl, hYe⟩ := exists_standardYoungTableau hT hc
    rw [evac_ofSSYT_entry Y x]
    congr 1
    funext y
    exact hYe _ _
  obtain ⟨f, hf, hfg⟩ := exists_linearExtension hQ (lam := lam) rfl
  have h1 : (fun x : lam.cells => (evac Q).entry x) =
      evacuation (fun x : lam.cells => Q.entry x) := funext (hentry hQ rfl)
  refine SkewFilling.ext (hEEc.trans hEc) (funext fun x => ?_)
  by_cases hx : x ∈ Q.cells
  · rw [show x = ((⟨x, hx⟩ : lam.cells) : ℕ × ℕ) from rfl, hentry hE hEc, h1, ← hfg,
      evacuation_evacuation_labelFn hf, hfg]
  · rw [(evac (evac Q)).entry_eq_zero x (by rwa [hEEc, hEc]), Q.entry_eq_zero x hx]

end

end EnumerativeCombinatorics
