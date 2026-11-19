/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.DiagramChain
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.GrowthLocalRule
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideSequence
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath

/-!
# The symmetry of jeu de taquin

Section A1.2 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 425: for a standard tableau `T` of shape `λ/μ` and a valid sequence of
`|μ|` inner slides into `μ`, the recording tableau `R` encoded by the lower-left side of the jeu
de taquin growth diagram is the rectification of the tableau `S` encoded by its upper-right side.

The local rule (A1.136) is symmetric: in a rhombus with bottom `ν` and top `ρ`, the left vertex
determines the right one and the right vertex determines the left one. Reading the growth diagram
of `T` from its other side, it is the growth diagram of `S` for the slide sequence that removes the
entries of `jdt(T)` from the largest down; both diagrams share their two boundaries at the bottom
vertex, so by the local rule they agree everywhere, and the last side of the growth diagram of `S`
encodes both `jdt(S)` and `R`.

## Main results

* `IsRuled.symm`: the local rule is symmetric.
* `eq_of_isRuled`: two growth diagrams with the same lower boundaries agree.
* `rectify_upperRight_eq_recording`: the symmetry of jeu de taquin.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999], Appendix 1, Section A1.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset SkewFilling

/-! ### Standard fillings -/

/-- Removing the cells carrying the `t` largest entries of a standard filling with `N` cells
leaves the cells with entry `< N - t`. -/
theorem sdiff_take_map_range_eq_filter {U : SkewFilling} (hU : U.IsStandard) {N : ℕ}
    (hN : U.cells.card = N) {e : ℕ → ℕ × ℕ} (he₁ : ∀ t < N, e t ∈ U.cells)
    (he₂ : ∀ t < N, U.entry (e t) = N - 1 - t) {t : ℕ} (ht : t ≤ N) :
    U.cells \ (((List.range N).map e).take t).toFinset =
      U.cells.filter fun x => U.entry x < N - t := by
  ext x
  simp only [← List.map_take, List.take_range, mem_sdiff, List.mem_toFinset, List.mem_map,
    List.mem_range, mem_filter, not_exists, not_and]
  constructor
  · rintro ⟨hx, hne⟩
    refine ⟨hx, ?_⟩
    by_contra hlt
    have hxN := hN ▸ entry_lt_card hU hx
    exact hne (N - 1 - U.entry x) (by omega)
      (hU.1.injOn (he₁ _ (by omega)) hx (by rw [he₂ _ (by omega)]; omega))
  · rintro ⟨hx, hlt⟩
    refine ⟨hx, fun a ha hax => ?_⟩
    have := he₂ a (by omega)
    rw [hax] at this
    omega

/-- A standard filling with `N` cells whose sets of cells with entry `< j` are lower sets admits a
valid sequence of inner slides removing its entries from the largest down. -/
theorem exists_isInnerSlideSeq_of_isStandard {U : SkewFilling} (hU : U.IsStandard) {N : ℕ}
    (hN : U.cells.card = N)
    (hlow : ∀ j, IsLowerSet ((U.cells.filter fun x => U.entry x < j : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ))) :
    ∃ es : List (ℕ × ℕ), es.length = N ∧
      (∀ t ≤ N, U.cells \ (es.take t).toFinset = U.cells.filter fun x => U.entry x < N - t) ∧
      IsInnerSlideSeq U.cells es := by
  have hex : ∀ t, t < N → ∃ x ∈ U.cells, U.entry x = N - 1 - t := by
    intro t ht
    refine mem_image.1 ?_
    rw [hU.2, hN]
    exact mem_range.2 (by omega)
  choose! e he₁ he₂ using hex
  have hes_take := fun t (ht : t ≤ N) => sdiff_take_map_range_eq_filter hU hN he₁ he₂ ht
  refine ⟨(List.range N).map e, by simp, hes_take, fun t ht => ⟨?_, ?_⟩⟩
  · have ht' : t < N := by simpa using ht
    rw [hes_take t ht'.le, show ((List.range N).map e)[t] = e t by simp, mem_filter]
    exact ⟨he₁ t ht', by rw [he₂ t ht']; omega⟩
  · rw [← sdiff_take_succ _ ht, hes_take (t + 1) (by simpa using ht)]
    exact hlow _

/-- A sequence of sets each obtained from the previous one by adding a new element is a chain whose
cardinalities increase by one. -/
theorem chain_of_insert {α : Type*} [DecidableEq α] {c : ℕ → Finset α} {m : ℕ}
    (hstep : ∀ i < m, ∃ x, x ∉ c i ∧ c (i + 1) = insert x (c i)) :
    (∀ i < m, c i ⊆ c (i + 1)) ∧ ∀ i < m, (c (i + 1)).card = (c i).card + 1 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> obtain ⟨x, hx, hx'⟩ := hstep i hi <;> rw [hx']
  · exact subset_insert _ _
  · rw [card_insert_of_notMem hx]

/-- The bottom row of a jeu de taquin growth diagram consists of the inner shapes. -/
theorem jdtGrowth_zero_right (mu : Finset (ℕ × ℕ)) (F : SkewFilling) (bs : List (ℕ × ℕ))
    (k : ℕ) : jdtGrowth mu F bs k 0 = mu \ (bs.take k).toFinset := by
  rw [jdtGrowth, filter_false_of_mem fun x _ => Nat.not_lt_zero _, union_empty]

/-- The left column of a jeu de taquin growth diagram consists of `μ` and the cells of the tableau
with small entries. -/
theorem jdtGrowth_zero_left (mu : Finset (ℕ × ℕ)) (F : SkewFilling) (bs : List (ℕ × ℕ))
    (j : ℕ) : jdtGrowth mu F bs 0 j = mu ∪ F.cells.filter fun x => F.entry x < j := by
  have h0 : slideSeq F bs 0 = F := rfl
  rw [jdtGrowth, h0, List.take_zero, List.toFinset_nil, sdiff_empty]

/-- A standard filling of the cells of `λ/ν` is Chapter 7's standard tableau of shape `λ/ν`. -/
theorem exists_ofSkewSSYT_eq {lam nu : YoungDiagram} {F : SkewFilling} (hF : F.IsStandard)
    (hle : nu ≤ lam) (hcells : F.cells = lam.cells \ nu.cells) :
    ∃ T : SkewStandardYoungTableau lam nu, ofSkewSSYT T.1 = F := by
  have hmem : ∀ {i j : ℕ}, (i, j) ∈ F.cells ↔ (i, j) ∈ lam ∧ (i, j) ∉ nu := by
    intro i j
    rw [hcells, mem_sdiff]
    rfl
  let T : SkewSemistandardYoungTableau lam nu :=
    { inner_le := hle
      entry := fun i j => F.entry (i, j)
      row_weak' := fun {i j₁ j₂} hj h2 h1 =>
        (hF.1.row_lt i j₁ j₂ (hmem.2 ⟨lam.up_left_mem le_rfl hj.le h2, h1⟩)
          (hmem.2 ⟨h2, fun h => h1 (nu.up_left_mem le_rfl hj.le h)⟩) hj).le
      col_strict' := fun {i₁ i₂ j} hi h2 h1 =>
        hF.1.col_lt i₁ i₂ j (hmem.2 ⟨lam.up_left_mem hi.le le_rfl h2, h1⟩)
          (hmem.2 ⟨h2, fun h => h1 (nu.up_left_mem hi.le le_rfl h)⟩) hi
      zeros' := fun {i j} h => F.entry_eq_zero _ fun hc => by
        rcases h with h | h
        · exact h (hmem.1 hc).1
        · exact (hmem.1 hc).2 h }
  have hT : ofSkewSSYT T = F := by
    ext1
    · exact hcells.symm
    · funext c
      change (if c ∈ lam.cells \ nu.cells then F.entry (c.1, c.2) else 0) = F.entry c
      split_ifs with hc
      · rfl
      · exact (F.entry_eq_zero c (hcells ▸ hc)).symm
  refine ⟨⟨T, fun k => ?_⟩, hT⟩
  change ((lam.cells \ nu.cells).filter fun c => F.entry (c.1, c.2) = k).card = onesExp _ k
  simp only [Prod.mk.eta]
  rw [onesExp_apply, ← hcells]
  split_ifs with hk
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 (hF.2 ▸ mem_range.2 hk : k ∈ F.cells.image F.entry)
    rw [card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => hF.1.injOn h.1 hx h.2, by rintro rfl; exact ⟨hx, rfl⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx hxk
    exact hk (hxk ▸ entry_lt_card hF hx)

/-- In the tableau of a chain, the cells with entry `< i` are those of `c i`. -/
theorem ofChain_entry_lt_iff {c : ℕ → Finset (ℕ × ℕ)} {m : ℕ}
    (hsub : ∀ i < m, c i ⊆ c (i + 1)) {x : ℕ × ℕ} (hx : x ∈ c m \ c 0) {i : ℕ} (hi : i ≤ m) :
    (ofChain c m).entry x < i ↔ x ∈ c i := by
  obtain ⟨i', hi', hxi'⟩ := exists_mem_sdiff_succ hx
  rw [ofChain_entry_of_mem hsub hi' hxi']
  rw [mem_sdiff] at hxi'
  exact ⟨fun h => chain_mono hsub (by omega) hi hxi'.1,
    fun h => by_contra fun h' => hxi'.2 (chain_mono hsub (by omega) (by omega) h)⟩

/-- In the tableau of a chain, the cells with entry `< i` form `c i \ c 0`. -/
theorem ofChain_filter_entry_lt {c : ℕ → Finset (ℕ × ℕ)} {m : ℕ}
    (hsub : ∀ i < m, c i ⊆ c (i + 1)) {i : ℕ} (hi : i ≤ m) :
    (ofChain c m).cells.filter (fun x => (ofChain c m).entry x < i) = c i \ c 0 := by
  ext x
  rw [mem_filter, mem_sdiff]
  constructor
  · rintro ⟨hx, hlt⟩
    exact ⟨(ofChain_entry_lt_iff hsub hx hi).1 hlt, (mem_sdiff.1 hx).2⟩
  · rintro ⟨hx, hx0⟩
    have hxm : x ∈ c m \ c 0 := mem_sdiff.2 ⟨chain_mono hsub hi le_rfl hx, hx0⟩
    exact ⟨hxm, (ofChain_entry_lt_iff hsub hxm hi).2 hx⟩

/-- A filling is the tableau of the chain of its sets of cells with entry `< i`. -/
theorem eq_ofChain_of_filter {V : SkewFilling} {d : ℕ → Finset (ℕ × ℕ)} {m : ℕ}
    (hdV : ∀ i ≤ m, d i = V.cells.filter fun x => V.entry x < i)
    (hcells : V.cells = d m \ d 0) : V = ofChain d m := by
  have hdsub : ∀ i < m, d i ⊆ d (i + 1) := by
    intro i hi
    rw [hdV i hi.le, hdV (i + 1) hi]
    exact monotone_filter_right _ fun x _ hx => by omega
  ext1
  · exact hcells
  · funext x
    by_cases hx : x ∈ V.cells
    · obtain ⟨i, hi, hxi⟩ := exists_mem_sdiff_succ (c := d) (m := m) (hcells ▸ hx)
      rw [ofChain_entry_of_mem hdsub hi hxi]
      rw [hdV (i + 1) hi, hdV i hi.le] at hxi
      simp only [mem_sdiff, mem_filter, not_and] at hxi
      have := hxi.2 hxi.1.1
      omega
    · rw [V.entry_eq_zero x hx,
        (ofChain d m).entry_eq_zero x (show x ∉ d m \ d 0 from hcells ▸ hx)]

/-- A standard filling with `m` cells whose cells with entry `< i` are `μ` minus the first
`m - i` cells of `bs` is the tableau of that chain. -/
theorem eq_ofChain_sdiff_take {V : SkewFilling} (hV : V.IsStandard) {mu : Finset (ℕ × ℕ)}
    {bs : List (ℕ × ℕ)} {m : ℕ} (hcard : V.cells.card = m)
    (hempty : mu \ (bs.take m).toFinset = ∅)
    (hfilt : ∀ i ≤ m, V.cells.filter (fun x => V.entry x < i) =
      mu \ (bs.take (m - i)).toFinset) :
    V = ofChain (fun i => mu \ (bs.take (m - i)).toFinset) m := by
  refine eq_ofChain_of_filter (d := fun i => mu \ (bs.take (m - i)).toFinset)
    (fun i hi => (hfilt i hi).symm) ?_
  have h := hfilt m le_rfl
  rw [filter_true_of_mem fun x hx => hcard ▸ entry_lt_card hV hx, Nat.sub_self,
    List.take_zero, List.toFinset_nil, sdiff_empty] at h
  simp only [h, Nat.sub_self, Nat.sub_zero, hempty, List.take_zero, List.toFinset_nil,
    sdiff_empty]

/-! ### The local rule as a relation -/

/-- The local rule (A1.136) as a relation between the four vertices of a rhombus, with `ν` at the
bottom, `α` on one side, `β` on the other side and `ρ` on top: `β = α` if `α` is the only Young
diagram of its size between `ν` and `ρ`, and otherwise `β` is the other one. -/
def IsRuled (ν α β ρ : YoungDiagram) : Prop :=
  ((∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = α.cells.card → κ = α) → β = α) ∧
  ((∃ κ : YoungDiagram, ν ≤ κ ∧ κ ≤ ρ ∧ κ.cells.card = α.cells.card ∧ κ ≠ α) →
    β ≠ α ∧ ν ≤ β ∧ β ≤ ρ ∧ β.cells.card = α.cells.card ∧
    ∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = α.cells.card → κ ≠ α → κ = β)

variable {ν α β β' ρ : YoungDiagram}

/-- The local rule determines the fourth vertex of a rhombus. -/
theorem IsRuled.unique (h : IsRuled ν α β ρ) (h' : IsRuled ν α β' ρ) : β = β' := by
  by_cases hex : ∃ κ : YoungDiagram, ν ≤ κ ∧ κ ≤ ρ ∧ κ.cells.card = α.cells.card ∧ κ ≠ α
  · obtain ⟨hne, h1, h2, h3, -⟩ := h'.2 hex
    exact ((h.2 hex).2.2.2.2 β' h1 h2 h3 hne).symm
  · have hall : ∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = α.cells.card → κ = α :=
      fun κ h1 h2 h3 => by_contra fun h4 => hex ⟨κ, h1, h2, h3, h4⟩
    rw [h.1 hall, h'.1 hall]

/-- The local rule is symmetric (p. 425): if `β` is ruled by `α`, and both lie between `ν` and
`ρ` with the same size, then `α` is ruled by `β`. -/
theorem IsRuled.symm (h : IsRuled ν α β ρ) (hνα : ν ≤ α) (hαρ : α ≤ ρ) (hνβ : ν ≤ β)
    (hβρ : β ≤ ρ) (hcard : β.cells.card = α.cells.card) : IsRuled ν β α ρ := by
  by_cases hβα : β = α
  · subst hβα
    exact ⟨fun _ => rfl, fun hex => absurd rfl (h.2 hex).1⟩
  · obtain ⟨-, -, -, -, hall⟩ := h.2 ⟨β, hνβ, hβρ, hcard, hβα⟩
    refine ⟨fun H => H α hνα hαρ hcard.symm,
      fun _ => ⟨Ne.symm hβα, hνα, hαρ, hcard.symm, fun κ h1 h2 h3 h4 => ?_⟩⟩
    by_contra hκα
    exact h4 (hall κ h1 h2 (h3.trans hcard) hκα)

/-- The local rule read in the other direction, for a rhombus whose edges each add one cell. -/
theorem IsRuled.symm_of_insert {μ' lam' : YoungDiagram} (h : IsRuled ν μ' lam' ρ)
    {c₁ c₂ c₃ c₄ : ℕ × ℕ} (hc₁ : c₁ ∉ ν.cells) (he₁ : μ'.cells = insert c₁ ν.cells)
    (he₂ : ρ.cells = insert c₂ μ'.cells) (hc₃ : c₃ ∉ ν.cells)
    (he₃ : lam'.cells = insert c₃ ν.cells) (he₄ : ρ.cells = insert c₄ lam'.cells) :
    IsRuled ν lam' μ' ρ := by
  have hle : ∀ {κ κ' : YoungDiagram}, κ.cells ⊆ κ'.cells → κ ≤ κ' :=
    YoungDiagram.cells_subset_iff.mp
  refine h.symm (hle ?_) (hle ?_) (hle ?_) (hle ?_) ?_
  · rw [he₁]
    exact subset_insert _ _
  · rw [he₂]
    exact subset_insert _ _
  · rw [he₃]
    exact subset_insert _ _
  · rw [he₄]
    exact subset_insert _ _
  · rw [he₃, he₁, card_insert_of_notMem hc₃, card_insert_of_notMem hc₁]

/-- The rhombi of a jeu de taquin growth diagram satisfy the local rule. -/
theorem jdtGrowth_isRuled
    {lam mu : YoungDiagram} (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs) {k j : ℕ} (hk : k < bs.length)
    (hj : j < (lam.cells \ mu.cells).card) (ν μ' lam' ρ : YoungDiagram)
    (hν : ν.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) j)
    (hμ : μ'.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j)
    (hlam : lam'.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) (j + 1))
    (hρ : ρ.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs k (j + 1)) :
    IsRuled ν μ' lam' ρ :=
  have h := jdtGrowth_localRule T hbs hk hj ν μ' lam' ρ hν hμ hlam hρ
  ⟨h.1, h.2.1⟩

/-- The rhombi of a jeu de taquin growth diagram satisfy the local rule read from the other
side. -/
theorem jdtGrowth_isRuled_symm
    {lam mu : YoungDiagram} (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu.cells bs)
    (hGj : ∀ k ≤ bs.length, ∀ j < (lam.cells \ mu.cells).card, ∃ c,
      c ∉ jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j ∧
        jdtGrowth mu.cells (ofSkewSSYT T.1) bs k (j + 1) =
          insert c (jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j))
    (hGk : ∀ k < bs.length, ∀ j, ∃ c,
      c ∉ jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) j ∧
        jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j =
          insert c (jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) j))
    {k j : ℕ} (hk : k < bs.length) (hj : j < (lam.cells \ mu.cells).card)
    (ν μ' lam' ρ : YoungDiagram)
    (hν : ν.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) j)
    (hμ : μ'.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j)
    (hlam : lam'.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) (j + 1))
    (hρ : ρ.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs k (j + 1)) :
    IsRuled ν lam' μ' ρ := by
  obtain ⟨c₁, hc₁, he₁⟩ := hGk k hk j
  obtain ⟨c₂, -, he₂⟩ := hGj k hk.le j hj
  obtain ⟨c₃, hc₃, he₃⟩ := hGj (k + 1) hk j hj
  obtain ⟨c₄, -, he₄⟩ := hGk k hk (j + 1)
  exact (jdtGrowth_isRuled T hbs hk hj ν μ' lam' ρ hν hμ hlam
    hρ).symm_of_insert (hν ▸ hc₁) (by rw [hμ, hν, he₁]) (by rw [hρ, hμ, he₂]) (hν ▸ hc₃)
    (by rw [hlam, hν, he₃]) (by rw [hρ, hlam, he₄])

/-- Two growth diagrams governed by the local rule agree once their lower boundaries agree: if
the rhombi of `G` (vertex `(k, j)`, `k ≤ m`) satisfy the local rule read from right to left and
those of `H` (vertex `(t, i)`, `t ≤ N`) satisfy it read from left to right, and `H (0, i)` and
`H (t, 0)` are `G (m - i, N)` and `G (m, N - t)`, then `H (t, i) = G (m - i, N - t)`. -/
theorem eq_of_isRuled {G H : ℕ → ℕ → Finset (ℕ × ℕ)} {m N : ℕ}
    (hGY : ∀ k ≤ m, ∀ j, ∃ ν : YoungDiagram, ν.cells = G k j)
    (hHY : ∀ t ≤ N, ∀ i, ∃ ν : YoungDiagram, ν.cells = H t i)
    (hG : ∀ k < m, ∀ j < N, ∀ ν μ' lam' ρ : YoungDiagram, ν.cells = G (k + 1) j →
      μ'.cells = G k j → lam'.cells = G (k + 1) (j + 1) → ρ.cells = G k (j + 1) →
      IsRuled ν lam' μ' ρ)
    (hH : ∀ t < N, ∀ i < m, ∀ ν α β ρ : YoungDiagram, ν.cells = H (t + 1) i →
      α.cells = H t i → β.cells = H (t + 1) (i + 1) → ρ.cells = H t (i + 1) →
      IsRuled ν α β ρ)
    (hleft : ∀ i ≤ m, H 0 i = G (m - i) N) (hright : ∀ t ≤ N, H t 0 = G m (N - t)) :
    ∀ t ≤ N, ∀ i ≤ m, H t i = G (m - i) (N - t) := by
  intro t
  induction t with
  | zero =>
    intro _ i hi
    rw [hleft i hi, Nat.sub_zero]
  | succ t iht =>
    intro ht i
    induction i with
    | zero =>
      intro _
      rw [hright _ ht, Nat.sub_zero]
    | succ i ihi =>
      intro hi
      have ih1 := iht (by omega) i (by omega)
      have ih2 := iht (by omega) (i + 1) hi
      have ih3 := ihi (by omega)
      obtain ⟨k, hk⟩ : ∃ k, m - i = k + 1 := ⟨m - (i + 1), by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, N - t = j + 1 := ⟨N - (t + 1), by omega⟩
      have hk' : m - (i + 1) = k := by omega
      have hj' : N - (t + 1) = j := by omega
      rw [hk, hj] at ih1
      rw [hk', hj] at ih2
      rw [hk, hj'] at ih3
      rw [hk', hj']
      obtain ⟨ν, hν⟩ := hGY (k + 1) (by omega) j
      obtain ⟨μ', hμ⟩ := hGY k (by omega) j
      obtain ⟨lam', hlam⟩ := hGY (k + 1) (by omega) (j + 1)
      obtain ⟨ρ, hρ⟩ := hGY k (by omega) (j + 1)
      obtain ⟨β, hβ⟩ := hHY (t + 1) ht (i + 1)
      have h1 := hG k (by omega) j (by omega) ν μ' lam' ρ hν hμ hlam hρ
      have h2 := hH t (by omega) i (by omega) ν lam' β ρ (hν.trans ih3.symm)
        (hlam.trans ih1.symm) hβ (hρ.trans ih2.symm)
      rw [← hβ, h2.unique h1, hμ]

/-! ### The symmetry of jeu de taquin -/

/-- A valid sequence of `|μ|` inner slides into `μ` removes every cell of `μ`. -/
theorem sdiff_take_length_eq_empty {mu : Finset (ℕ × ℕ)} {bs : List (ℕ × ℕ)}
    (hbs : IsInnerSlideSeq mu bs) (hlen : bs.length = mu.card) :
    mu \ (bs.take bs.length).toFinset = ∅ := by
  have := card_sdiff_take_add hbs bs.length le_rfl
  exact card_eq_zero.1 (by omega)

/-- The top-left vertex of the jeu de taquin growth diagram of `T` of shape `λ/μ` is `λ`. -/
theorem jdtGrowth_zero_card {lam mu : YoungDiagram} (T : SkewStandardYoungTableau lam mu)
    (bs : List (ℕ × ℕ)) :
    jdtGrowth mu.cells (ofSkewSSYT T.1) bs 0 (lam.cells \ mu.cells).card = lam.cells := by
  rw [jdtGrowth_zero_left,
    filter_true_of_mem (p := fun x => (ofSkewSSYT T.1).entry x < (lam.cells \ mu.cells).card)
      fun x hx => entry_lt_card (isStandard_ofSkewSSYT T) hx]
  exact union_sdiff_of_subset T.1.inner_le

/-- A column of a growth diagram of Young diagrams whose vertical edges each add one cell, read
from the top down, is a chain of lower sets each adding one cell. -/
theorem lowerSet_chain_of_column {G : ℕ → ℕ → Finset (ℕ × ℕ)} {c : ℕ → Finset (ℕ × ℕ)} {m N : ℕ}
    (hGY : ∀ k ≤ m, ∀ j, ∃ ν : YoungDiagram, ν.cells = G k j)
    (hGk : ∀ k < m, ∀ j, ∃ x, x ∉ G (k + 1) j ∧ G k j = insert x (G (k + 1) j))
    (hc : ∀ i, c i = G (m - i) N) :
    (∀ i ≤ m, IsLowerSet (c i : Set (ℕ × ℕ))) ∧
      ∀ i < m, ∃ x, x ∉ c i ∧ c (i + 1) = insert x (c i) := by
  refine ⟨fun i _ => ?_, fun i hi => ?_⟩
  · obtain ⟨ν, hν⟩ := hGY (m - i) (by omega) N
    rw [hc, ← hν]
    exact ν.isLowerSet
  · have := hGk (m - (i + 1)) (by omega) N
    rwa [show m - (i + 1) + 1 = m - i by omega, ← hc, ← hc] at this

/-- A chain of lower sets each adding one cell and ending at `λ` is the tableau of a standard
Young tableau of shape `λ/ν` with `|λ/ν| = m`, where `ν` is the start of the chain. -/
theorem exists_ofSkewSSYT_eq_ofChain {lam : YoungDiagram} {c : ℕ → Finset (ℕ × ℕ)} {m : ℕ}
    (hcY : ∀ i ≤ m, IsLowerSet (c i : Set (ℕ × ℕ)))
    (hcstep : ∀ i < m, ∃ x, x ∉ c i ∧ c (i + 1) = insert x (c i)) (hcm : c m = lam.cells) :
    ∃ (ν : YoungDiagram) (S : SkewStandardYoungTableau lam ν), ν.cells = c 0 ∧
      ofSkewSSYT S.1 = ofChain c m ∧ (lam.cells \ ν.cells).card = m := by
  obtain ⟨hcsub, hccard⟩ := chain_of_insert hcstep
  have hc0m : c 0 ⊆ c m := chain_mono hcsub (Nat.zero_le m) le_rfl
  obtain ⟨hSst, -, -⟩ := ofChain_isStandard hcY hcsub hccard
  obtain ⟨S, hS⟩ := exists_ofSkewSSYT_eq (nu := ⟨c 0, hcY 0 (Nat.zero_le m)⟩) hSst
    (YoungDiagram.cells_subset_iff.mp (by change c 0 ⊆ lam.cells; rwa [← hcm]))
    (by change c m \ c 0 = lam.cells \ c 0; rw [hcm])
  refine ⟨_, S, rfl, hS, ?_⟩
  change (lam.cells \ c 0).card = m
  rw [← hcm, card_sdiff_of_subset hc0m, card_chain hccard le_rfl]
  omega

/-- The symmetry of jeu de taquin (p. 425): for a standard tableau `T` of shape `λ/μ` and a
valid sequence `bs` of `|μ|` inner slides into the boxes of `μ`, the recording tableau `R`
encoded by the lower-left side `∅ = μ_{|μ|} ⊆ ⋯ ⊆ μ_0 = μ` of the growth diagram (the box
`bs[k]` holding `|μ| - 1 - k`) is `jdt(S)`, `S` the skew tableau encoded by its upper-right side,
the shapes of the vertices `(|μ|, |λ/μ|) ⊆ ⋯ ⊆ (0, |λ/μ|)`. -/
@[enumerative_combinatorics "lem_7A1_2_p425_jdt_symmetry"]
theorem rectify_upperRight_eq_recording {lam mu : YoungDiagram}
    (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs)
    (hlen : bs.length = mu.cells.card) :
    rectify (ofChain (fun i => jdtGrowth mu.cells (ofSkewSSYT T.1) bs (bs.length - i)
        (lam.cells \ mu.cells).card) bs.length) =
      ofChain (fun i => mu.cells \ (bs.take (bs.length - i)).toFinset) bs.length := by
  obtain ⟨hGY, hGj, hGk⟩ := jdtGrowth_cover T hbs
  have hempty := sdiff_take_length_eq_empty hbs hlen
  obtain ⟨hUst, hUcard, -, -⟩ := slideSeq_isStandard T hbs (le_refl bs.length)
  generalize hU : slideSeq (ofSkewSSYT T.1) bs bs.length = U at hUst hUcard
  have hGm : ∀ j, jdtGrowth mu.cells (ofSkewSSYT T.1) bs bs.length j =
      U.cells.filter fun x => U.entry x < j := by
    intro j
    rw [jdtGrowth, hempty, empty_union, hU]
  have hG0 := jdtGrowth_zero_card T bs
  have hGk0 : ∀ k, jdtGrowth mu.cells (ofSkewSSYT T.1) bs k 0 =
      mu.cells \ (bs.take k).toFinset := jdtGrowth_zero_right _ _ _
  have hruleG := fun k (hk : k < bs.length) j (hj : j < (lam.cells \ mu.cells).card) =>
    jdtGrowth_isRuled_symm T hbs hGj hGk hk hj
  generalize hG : jdtGrowth mu.cells (ofSkewSSYT T.1) bs = G at hGY hGj hGk hGm hG0 hGk0 hruleG ⊢
  set m := bs.length
  set N := (lam.cells \ mu.cells).card
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Finset (ℕ × ℕ), ∀ i, c i = G (m - i) N := ⟨_, fun _ => rfl⟩
  rw [show (fun i => G (m - i) N) = c from funext fun i => (hc i).symm]
  obtain ⟨hcY, hcstep⟩ := lowerSet_chain_of_column hGY hGk hc
  obtain ⟨hcsub, -⟩ := chain_of_insert hcstep
  have hc0 : c 0 = U.cells := by
    rw [hc, Nat.sub_zero, hGm, filter_true_of_mem fun x hx => hUcard ▸ entry_lt_card hUst hx]
  have hcm : c m = lam.cells := by rw [hc, Nat.sub_self, hG0]
  obtain ⟨ν₀, S', hν₀, hS', hmcard⟩ := exists_ofSkewSSYT_eq_ofChain hcY hcstep hcm
  rw [hc0] at hν₀
  obtain ⟨es, hesl, hes_take, hesv⟩ := exists_isInnerSlideSeq_of_isStandard hUst hUcard
    fun j => by
      obtain ⟨κ, hκ⟩ := hGY m le_rfl j
      rw [← hGm, ← hκ]
      exact κ.isLowerSet
  replace hesv : IsInnerSlideSeq ν₀.cells es := by rwa [hν₀]
  obtain ⟨hHY, -, -⟩ := jdtGrowth_cover S' hesv
  have hleft : ∀ i ≤ m, jdtGrowth ν₀.cells (ofSkewSSYT S'.1) es 0 i = G (m - i) N := by
    intro i hi
    rw [← hc i, jdtGrowth_zero_left, hS', ofChain_filter_entry_lt hcsub hi, hν₀, ← hc0,
      union_sdiff_of_subset (chain_mono hcsub (Nat.zero_le i) hi)]
  have hright : ∀ t ≤ N, jdtGrowth ν₀.cells (ofSkewSSYT S'.1) es t 0 = G m (N - t) := by
    intro t ht
    rw [hGm, ← hes_take t ht, jdtGrowth_zero_right, hν₀]
  have hgrid := eq_of_isRuled (H := jdtGrowth ν₀.cells (ofSkewSSYT S'.1) es) hGY
    (fun t ht => hHY t (by omega)) hruleG
    (fun t ht i hi => jdtGrowth_isRuled S' hesv (by omega) (by omega))
    hleft hright
  obtain ⟨hVst, hVcard, -, -⟩ := slideSeq_isStandard S' hesv (k := N) (by omega)
  rw [← hS', ← slideSeq_length_eq_rectify S' hesv (by rw [hesl, hν₀, hUcard]), hesl]
  refine eq_ofChain_sdiff_take hVst (by rw [hVcard, hmcard]) hempty fun i hi => ?_
  have h := hgrid N le_rfl i hi
  rwa [Nat.sub_self, hGk0, jdtGrowth, hν₀, hes_take N le_rfl, Nat.sub_self,
    filter_false_of_mem fun x _ => Nat.not_lt_zero _, empty_union] at h

end

end EnumerativeCombinatorics
