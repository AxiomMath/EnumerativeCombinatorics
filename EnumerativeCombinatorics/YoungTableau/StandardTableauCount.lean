/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramCover
public import EnumerativeCombinatorics.Poset.Graded
public import EnumerativeCombinatorics.YoungTableau.LatticeWord

/-!
# Standard Young tableaux (Section 7.10)

## Standard Young tableaux and Proposition 7.10.3

Section 7.10 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 312-313.
The number `f^λ = numSYT (youngDiagramOf λ)` of standard Young tableaux of shape `λ ⊢ n`
(`EnumerativeCombinatorics.Definitions`) counts

* (a) the saturated chains `∅ = λ⁰ ⋖ λ¹ ⋖ ⋯ ⋖ λⁿ = λ` in Young's lattice;
* (b) the linear extensions of the poset `P_λ` of the cells of `λ` (componentwise order);
* (c), (d) the voting sequences, i.e. the lattice permutations of type `λ` (`latticeWords`);
* (e) the lattice paths from `0` to `λ` with unit steps staying in the cone
  `x₁ ≥ x₂ ≥ ⋯ ≥ 0` (`conePaths`).

Also: the rank of a Young diagram in Young's lattice is its number of cells.

### Conventions

Letters and coordinates are `0`-indexed: the book's letter (candidate, coordinate) `i` is our
`i - 1`, so letter `i` occurs `partitionPart λ i = λ_{i+1}` times; tableau entries are
`0, …, n - 1` (the book's `1, …, n`).

## Standard Young tableaux, saturated chains and linear extensions

For a Young diagram `μ` with `n` cells, the standard Young tableaux of shape `μ` are in
bijection with

* the linear extensions `σ : P_μ → [n]` of the poset `P_μ` of the cells of `μ` (ordered
  componentwise): a tableau `T` corresponds to the labelling `c ↦ T(c)`;
* the saturated chains `∅ = μ⁰ ⋖ μ¹ ⋖ ⋯ ⋖ μⁿ = μ` in Young's lattice: a linear extension `σ`
  corresponds to the chain `μᵏ = {c ∈ μ | σ(c) < k}`.

### Main results

* `sytEquivLinExt`: standard Young tableaux of shape `μ` and linear extensions of `P_μ`.
* `satChainEquivLinExt`: saturated chains from `∅` to `μ` and linear extensions of
  `P_μ`.

Proposition 7.10.3(a), (b) and the rank of `μ` in Young's lattice are stated and proved in this
file.

### References

* [R. P. Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Proposition 7.10.3
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section

variable {μ : YoungDiagram}

/-- The entries of a semistandard tableau are monotone for the componentwise order. -/
theorem entry_le_entry_of_le (T : SemistandardYoungTableau μ) {x y : ℕ × ℕ} (hxy : x ≤ y)
    (hy : y ∈ μ) :
    T x.1 x.2 ≤ T y.1 y.2 :=
  (T.row_weak_of_le hxy.2 (μ.up_left_mem hxy.1 le_rfl hy)).trans (T.col_weak hxy.1 hy)

/-- The entries of a standard tableau on its cells are `< |μ|`. -/
theorem StandardYoungTableau.entry_lt_card_cells (T : StandardYoungTableau μ) {x : ℕ × ℕ}
    (hx : x ∈ μ.cells) :
    T.1 x.1 x.2 < μ.cells.card := by
  have hpos : 0 < tabContent T.1 (T.1 x.1 x.2) :=
    Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  rw [T.2, onesExp_apply] at hpos
  split_ifs at hpos <;> omega

/-- A standard tableau takes distinct values on distinct cells. -/
theorem StandardYoungTableau.eq_of_entry_eq_of_mem_cells (T : StandardYoungTableau μ) {x y : ℕ × ℕ}
    (hx : x ∈ μ.cells)
    (hy : y ∈ μ.cells) (h : T.1 x.1 x.2 = T.1 y.1 y.2) : x = y := by
  have hcard : tabContent T.1 (T.1 x.1 x.2) = 1 := by
    rw [T.2, onesExp_apply, if_pos (StandardYoungTableau.entry_lt_card_cells T hx)]
  exact Finset.card_le_one.1 hcard.le x (Finset.mem_filter.2 ⟨hx, rfl⟩) y
    (Finset.mem_filter.2 ⟨hy, h.symm⟩)

/-- Extension by `0` of a labelling of the cells of `μ`. -/
def extendByZero (σ : μ.cells → ℕ) (x : ℕ × ℕ) : ℕ :=
  if h : x ∈ μ.cells then σ ⟨x, h⟩ else 0

/-- On a cell of `μ`, `extendByZero σ` agrees with `σ`. -/
theorem extendByZero_of_mem (σ : μ.cells → ℕ) {x : ℕ × ℕ} (h : x ∈ μ.cells) :
    extendByZero σ x = σ ⟨x, h⟩ :=
  dif_pos h

/-- The type of cells of `μ` has `|μ|` elements. -/
theorem fintype_card_cells : Fintype.card μ.cells = μ.cells.card := Fintype.card_coe _

/-! ### Standard tableaux and linear extensions -/

/-- The linear extension `c ↦ T(c)` of a standard tableau `T`. -/
noncomputable def linExtOfTableau (T : StandardYoungTableau μ) :
    μ.cells ≃ Fin (Fintype.card μ.cells) :=
  Equiv.ofBijective
    (fun x => ⟨T.1 x.1.1 x.1.2, fintype_card_cells.symm ▸ T.entry_lt_card_cells x.2⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun x y h =>
      Subtype.ext (T.eq_of_entry_eq_of_mem_cells x.2 y.2 (congrArg Fin.val h)),
      (Fintype.card_fin _).symm⟩

/-- The linear extension of `T` sends a cell `c` to the entry `T(c)`. -/
theorem linExtOfTableau_apply (T : StandardYoungTableau μ) (x : μ.cells) :
    (linExtOfTableau T x : ℕ) = T.1 x.1.1 x.1.2 :=
  rfl

/-- The labelling `c ↦ T(c)` of a standard tableau `T` is monotone. -/
theorem monotone_linExtOfTableau (T : StandardYoungTableau μ) :
    Monotone (linExtOfTableau T) := fun _ y hxy =>
  Fin.le_iff_val_le_val.2 (entry_le_entry_of_le T.1 hxy y.2)

/-- The tableau `T(c) = σ(c)` of a linear extension `σ`. -/
def tableauOfLinExt (σ : μ.cells ≃ Fin (Fintype.card μ.cells)) (hσ : Monotone σ) :
    SemistandardYoungTableau μ where
  entry i j := extendByZero (fun x => (σ x : ℕ)) (i, j)
  row_weak' {i j1 j2} hj h := by
    have h1 : (i, j1) ∈ μ.cells := μ.up_left_mem le_rfl hj.le h
    rw [extendByZero_of_mem _ h1, extendByZero_of_mem _ h]
    exact hσ (show (⟨(i, j1), h1⟩ : μ.cells) ≤ ⟨(i, j2), h⟩ from ⟨le_rfl, hj.le⟩)
  col_strict' {i1 i2 j} hi h := by
    have h1 : (i1, j) ∈ μ.cells := μ.up_left_mem hi.le le_rfl h
    rw [extendByZero_of_mem _ h1, extendByZero_of_mem _ h]
    refine (hσ.strictMono_of_injective σ.injective) ?_
    change (⟨(i1, j), h1⟩ : μ.cells) < ⟨(i2, j), h⟩
    exact lt_of_le_of_ne ⟨hi.le, le_rfl⟩ fun h' => hi.ne (congrArg (fun x => x.1.1) h')
  zeros' h := dif_neg h

/-- The entries of `tableauOfLinExt σ hσ` are the values of `σ`, extended by `0` off `μ`. -/
theorem tableauOfLinExt_apply (σ : μ.cells ≃ Fin (Fintype.card μ.cells)) (hσ : Monotone σ)
    (i j : ℕ) : tableauOfLinExt σ hσ i j = extendByZero (fun x => (σ x : ℕ)) (i, j) :=
  rfl

/-- The tableau of a linear extension is standard. -/
theorem isStandardTableau_tableauOfLinExt (σ : μ.cells ≃ Fin (Fintype.card μ.cells))
    (hσ : Monotone σ) : IsStandardTableau (tableauOfLinExt σ hσ) := by
  intro k
  change #(μ.cells.filter fun c => extendByZero (fun x => (σ x : ℕ)) c = k) = _
  rw [onesExp_apply]
  split_ifs with hk
  · rw [card_eq_one]
    refine ⟨(σ.symm ⟨k, fintype_card_cells.symm ▸ hk⟩ : μ.cells), ?_⟩
    ext c
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hc, hck⟩
      rw [extendByZero_of_mem _ hc] at hck
      have : σ ⟨c, hc⟩ = ⟨k, fintype_card_cells.symm ▸ hk⟩ := Fin.ext hck
      rw [← this, Equiv.symm_apply_apply]
    · rintro rfl
      refine ⟨(σ.symm _).2, ?_⟩
      rw [extendByZero_of_mem _ (σ.symm _).2]
      simp
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hck
    rw [extendByZero_of_mem _ hc] at hck
    have := (σ ⟨c, hc⟩).2
    have := fintype_card_cells (μ := μ)
    omega

/-- Standard Young tableaux of shape `μ` are the linear extensions of the poset of the cells
of `μ`. -/
noncomputable def sytEquivLinExt (μ : YoungDiagram) :
    StandardYoungTableau μ ≃ {σ : μ.cells ≃ Fin (Fintype.card μ.cells) // Monotone σ} where
  toFun T := ⟨linExtOfTableau T, monotone_linExtOfTableau T⟩
  invFun σ := ⟨tableauOfLinExt σ.1 σ.2, isStandardTableau_tableauOfLinExt σ.1 σ.2⟩
  left_inv T := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
    rw [tableauOfLinExt_apply]
    by_cases h : (i, j) ∈ μ.cells
    · rw [extendByZero_of_mem _ h, linExtOfTableau_apply]
    · rw [extendByZero, dif_neg h, T.1.zeros h]
  right_inv σ := by
    refine Subtype.ext (Equiv.ext fun x => Fin.ext ?_)
    rw [linExtOfTableau_apply]
    exact extendByZero_of_mem (fun y => (σ.1 y : ℕ)) x.2

/-- The number of linear extensions of `α` is the cardinality of the type of monotone
bijections `α ≃ Fin |α|`. -/
theorem numLinearExtensions_eq_natCard (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableLE α] :
    numLinearExtensions α = Nat.card {σ : α ≃ Fin (Fintype.card α) // Monotone σ} := by
  rw [numLinearExtensions, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => by simp [linearExtensions])

/-! ### Saturated chains and linear extensions -/

/-- The diagram of the cells `c` of `μ` with `σ(c) < k`. -/
def sublevelDiagram (σ : μ.cells ≃ Fin (Fintype.card μ.cells)) (hσ : Monotone σ) (k : ℕ) :
    YoungDiagram where
  cells := μ.cells.filter fun x => extendByZero (fun y => (σ y : ℕ)) x < k
  isLowerSet := by
    intro a b hba ha
    simp only [coe_filter, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨ha, hk⟩ := ha
    have hb : b ∈ μ.cells := μ.isLowerSet hba ha
    refine ⟨hb, ?_⟩
    rw [extendByZero_of_mem _ hb]
    rw [extendByZero_of_mem _ ha] at hk
    exact lt_of_le_of_lt (hσ (show (⟨b, hb⟩ : μ.cells) ≤ ⟨a, ha⟩ from hba)) hk

/-- A cell lies in `sublevelDiagram σ hσ k` iff it is a cell of `μ` with `σ`-value `< k`. -/
theorem mem_sublevelDiagram (σ : μ.cells ≃ Fin (Fintype.card μ.cells)) (hσ : Monotone σ) (k : ℕ)
    (x : ℕ × ℕ) :
    x ∈ (sublevelDiagram σ hσ k).cells ↔ x ∈ μ.cells ∧ extendByZero (fun y => (σ y : ℕ)) x < k :=
  mem_filter

/-- The diagram `sublevelDiagram σ hσ k` has `min |μ| k` cells. -/
theorem card_sublevelDiagram (σ : μ.cells ≃ Fin (Fintype.card μ.cells)) (hσ : Monotone σ) (k : ℕ) :
    (sublevelDiagram σ hσ k).cells.card = min (Fintype.card μ.cells) k := by
  rw [← Fin.card_filter_val_lt]
  refine card_bij (fun x hx => σ ⟨x, (mem_filter.1 hx).1⟩) ?_ ?_ ?_
  · intro x hx
    have h := (mem_filter.1 hx).2
    rw [extendByZero_of_mem _ (mem_filter.1 hx).1] at h
    exact mem_filter.2 ⟨mem_univ _, h⟩
  · intro x hx y hy h
    exact congrArg Subtype.val (σ.injective h)
  · intro i hi
    refine ⟨(σ.symm i).1, (mem_sublevelDiagram σ hσ k _).2 ⟨(σ.symm i).2, ?_⟩, by simp⟩
    rw [extendByZero_of_mem _ (σ.symm i).2]
    simpa using (mem_filter.1 hi).2

/-- The saturated chains `⊥ = c₀ ⋖ c₁ ⋖ ⋯ ⋖ c_{|μ|} = μ` in Young's lattice. -/
abbrev SatChain (μ : YoungDiagram) : Type :=
  {c : Fin (Fintype.card μ.cells + 1) → YoungDiagram //
    c 0 = ⊥ ∧ c (Fin.last _) = μ ∧ ∀ i : Fin (Fintype.card μ.cells), c i.castSucc ⋖ c i.succ}

/-- The saturated chain `k ↦ {c | σ(c) < k}` of a linear extension `σ`. -/
def chainOfLinExt (σ : μ.cells ≃ Fin (Fintype.card μ.cells)) (hσ : Monotone σ) : SatChain μ := by
  refine ⟨fun k => sublevelDiagram σ hσ k, ?_, ?_, fun i => ?_⟩
  · refine YoungDiagram.ext ?_
    rw [YoungDiagram.cells_bot, ← Finset.card_eq_zero, card_sublevelDiagram]
    simp
  · refine YoungDiagram.ext (Finset.ext fun x => ?_)
    rw [mem_sublevelDiagram]
    refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
    rw [extendByZero_of_mem _ hx]
    exact (σ _).2
  · rw [YoungDiagram.covBy_iff_le_card, card_sublevelDiagram, card_sublevelDiagram]
    refine ⟨YoungDiagram.cells_subset_iff.1 fun x hx => ?_, ?_⟩
    · rw [mem_sublevelDiagram] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 (by simp)⟩
    · simp only [Fin.val_castSucc, Fin.val_succ]
      have := i.2
      omega

section OfChain

variable (c : SatChain μ)

/-- A saturated chain is monotone. -/
theorem SatChain.monotone : Monotone c.1 :=
  Fin.monotone_iff_le_succ.2 fun i => (c.2.2.2 i).le

/-- Every diagram of a saturated chain ending at `μ` is contained in `μ`. -/
theorem SatChain.le_top (k : Fin (Fintype.card μ.cells + 1)) : c.1 k ≤ μ := by
  have := c.monotone (Fin.le_last k)
  rwa [c.2.2.1] at this

/-- Every cell of `μ` lies in the last diagram `c_{|μ|}` of the chain. -/
theorem SatChain.mem_last {x : ℕ × ℕ} (hx : x ∈ μ.cells) :
    x ∈ c.1 ⟨Fintype.card μ.cells, Nat.lt_succ_self _⟩ := by
  change x ∈ c.1 (Fin.last _)
  rw [c.2.2.1]
  exact hx

/-- Every cell of `μ` lies in some diagram `c_k` of the chain. -/
theorem SatChain.exists_mem {x : ℕ × ℕ} (hx : x ∈ μ.cells) :
    ∃ k, ∃ hk : k < Fintype.card μ.cells + 1, x ∈ c.1 ⟨k, hk⟩ :=
  ⟨_, Nat.lt_succ_self _, c.mem_last hx⟩

/-- The first index `k` with `x ∈ c_k`. -/
noncomputable def SatChain.firstIdx {x : ℕ × ℕ} (hx : x ∈ μ.cells) : ℕ :=
  by classical exact Nat.find (c.exists_mem hx)

/-- A cell `x` of `μ` lies in `c_k` iff `k` is at least the first index of `x`. -/
theorem SatChain.mem_iff {x : ℕ × ℕ} (hx : x ∈ μ.cells) (k : ℕ)
    (hk : k < Fintype.card μ.cells + 1) : x ∈ c.1 ⟨k, hk⟩ ↔ c.firstIdx hx ≤ k := by
  classical
  unfold SatChain.firstIdx
  refine ⟨fun h => Nat.find_min' _ ⟨hk, h⟩, fun h => ?_⟩
  obtain ⟨hm, hxm⟩ := Nat.find_spec (c.exists_mem hx)
  exact (YoungDiagram.mem_cells _).1 (YoungDiagram.cells_subset_iff.2
    (c.monotone (show (⟨_, hm⟩ : Fin _) ≤ ⟨k, hk⟩ from h)) ((YoungDiagram.mem_cells _).2 hxm))

/-- The first index of a cell is positive, since `c₀ = ⊥`. -/
theorem SatChain.firstIdx_pos {x : ℕ × ℕ} (hx : x ∈ μ.cells) : 0 < c.firstIdx hx := by
  by_contra h
  have h0 := (c.mem_iff hx 0 (Nat.succ_pos _)).2 (by omega)
  change x ∈ c.1 0 at h0
  rw [c.2.1] at h0
  exact YoungDiagram.notMem_bot x h0

/-- The first index of a cell is at most `|μ|`. -/
theorem SatChain.firstIdx_le {x : ℕ × ℕ} (hx : x ∈ μ.cells) :
    c.firstIdx hx ≤ Fintype.card μ.cells :=
  (c.mem_iff hx _ (Nat.lt_succ_self _)).1 (c.mem_last hx)

/-- The linear extension `x ↦ (first k with x ∈ c_k) - 1` of a saturated chain. -/
noncomputable def SatChain.linExt : μ.cells ≃ Fin (Fintype.card μ.cells) :=
  Equiv.ofBijective
    (fun x => ⟨c.firstIdx x.2 - 1, by have := c.firstIdx_le x.2; have := c.firstIdx_pos x.2; omega⟩)
    <| by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun x y h => ?_, (Fintype.card_fin _).symm⟩
      have h' : c.firstIdx x.2 = c.firstIdx y.2 := by
        have := congrArg Fin.val h
        have := c.firstIdx_pos x.2
        have := c.firstIdx_pos y.2
        simp only at *
        omega
      obtain ⟨j, hj⟩ : ∃ j, c.firstIdx x.2 = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
        (c.firstIdx_pos x.2)).symm⟩
      have hjN : j < Fintype.card μ.cells := by have := c.firstIdx_le x.2; omega
      obtain ⟨z, -, hz⟩ := YoungDiagram.covBy_iff_exists_insert.1 (c.2.2.2 ⟨j, hjN⟩)
      have key : ∀ w : μ.cells, c.firstIdx w.2 = j + 1 → w.1 = z := by
        intro w hw
        have h1 : w.1 ∈ (c.1 ⟨j + 1, by omega⟩).cells := (c.mem_iff w.2 _ _).2 hw.le
        have h2 : w.1 ∉ (c.1 ⟨j, by omega⟩).cells := fun h2 => by
          have := (c.mem_iff w.2 _ _).1 h2
          omega
        change w.1 ∈ (c.1 (Fin.succ ⟨j, hjN⟩)).cells at h1
        change w.1 ∉ (c.1 (Fin.castSucc ⟨j, hjN⟩)).cells at h2
        rw [hz, Finset.mem_insert] at h1
        exact h1.resolve_right h2
      exact Subtype.ext ((key x hj).trans (key y (h' ▸ hj)).symm)

/-- The linear extension of a chain sends a cell to its first index minus one. -/
theorem SatChain.linExt_apply (x : μ.cells) : (c.linExt x : ℕ) = c.firstIdx x.2 - 1 :=
  rfl

/-- The labelling `SatChain.linExt c` of the cells of `μ` is monotone. -/
theorem SatChain.monotone_linExt : Monotone c.linExt := by
  intro x y hxy
  rw [Fin.le_iff_val_le_val, c.linExt_apply, c.linExt_apply]
  have hy := (c.mem_iff y.2 _ (Nat.lt_succ_of_le (c.firstIdx_le y.2))).2 le_rfl
  have hx := (c.1 _).isLowerSet (show x.1 ≤ y.1 from hxy) hy
  have := (c.mem_iff x.2 _ _).1 hx
  omega

end OfChain

/-- Saturated chains from `⊥` to `μ` in Young's lattice are the linear extensions of the poset of
the cells of `μ`. -/
noncomputable def satChainEquivLinExt (μ : YoungDiagram) :
    SatChain μ ≃ {σ : μ.cells ≃ Fin (Fintype.card μ.cells) // Monotone σ} where
  toFun c := ⟨c.linExt, c.monotone_linExt⟩
  invFun σ := chainOfLinExt σ.1 σ.2
  left_inv c := by
    refine Subtype.ext (funext fun k => YoungDiagram.ext (Finset.ext fun x => ?_))
    change x ∈ (sublevelDiagram c.linExt c.monotone_linExt k).cells ↔ x ∈ (c.1 k).cells
    rw [mem_sublevelDiagram]
    constructor
    · rintro ⟨hx, hk⟩
      rw [extendByZero_of_mem _ hx, SatChain.linExt_apply] at hk
      have := c.firstIdx_pos hx
      exact (c.mem_iff hx k k.2).2 (by omega)
    · intro hx
      have hxμ : x ∈ μ.cells := YoungDiagram.cells_subset_iff.2 (c.le_top k) hx
      refine ⟨hxμ, ?_⟩
      rw [extendByZero_of_mem _ hxμ, SatChain.linExt_apply]
      have := (c.mem_iff hxμ k k.2).1 hx
      have := c.firstIdx_pos hxμ
      omega
  right_inv σ := by
    refine Subtype.ext (Equiv.ext fun x => Fin.ext ?_)
    set c := chainOfLinExt σ.1 σ.2
    change (c.linExt x : ℕ) = _
    rw [SatChain.linExt_apply]
    have hmem : ∀ k (hk : k < Fintype.card μ.cells + 1),
        (x.1 ∈ c.1 ⟨k, hk⟩ ↔ (σ.1 x : ℕ) < k) := by
      intro k hk
      change x.1 ∈ (sublevelDiagram σ.1 σ.2 k).cells ↔ _
      rw [mem_sublevelDiagram, extendByZero_of_mem _ x.2]
      exact ⟨And.right, fun h => ⟨x.2, h⟩⟩
    have h1 := (σ.1 x).2
    have h2 := (c.mem_iff x.2 _ (Nat.succ_lt_succ h1)).1 ((hmem _ _).2 (Nat.lt_succ_self _))
    have h3 := (hmem _ _).1 ((c.mem_iff x.2 _ (Nat.lt_succ_of_le (c.firstIdx_le x.2))).2 le_rfl)
    omega

end

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- The rank of a Young diagram `μ` in Young's lattice is its number of cells `|μ|`. -/
@[enumerative_combinatorics "lem_7_10_p312_posetRank_youngDiagram"]
theorem posetRank_youngDiagram (μ : YoungDiagram) : posetRank μ = μ.cells.card := by
  have h := height_eq_of_covBy (fun ν : YoungDiagram => ν.cells.card) rfl (Set.finite_Iic μ)
    fun a b h _ => (YoungDiagram.covBy_iff_le_card.1 h).2
  simp [posetRank, h]

/-- **Proposition 7.10.3(a).** For `λ ⊢ n`, `f^λ` is the number of saturated chains
`∅ = λ⁰ ⋖ λ¹ ⋖ ⋯ ⋖ λⁿ = λ` in Young's lattice `Y`. -/
@[enumerative_combinatorics "prop_7_10_3a"]
theorem numSYT_eq_numSatChains {n : ℕ} (lam : n.Partition) :
    numSYT (youngDiagramOf lam) = numSatChains YoungDiagram (youngDiagramOf lam) := by
  set μ := youngDiagramOf lam
  have key : ∀ r, r = Fintype.card μ.cells →
      Nat.card {c : Fin (r + 1) → YoungDiagram //
        c 0 = ⊥ ∧ c (Fin.last r) = μ ∧ ∀ i : Fin r, c i.castSucc ⋖ c i.succ} =
        Nat.card (SatChain μ) := by
    rintro r rfl
    rfl
  rw [numSatChains, key _ (by rw [posetRank_youngDiagram, fintype_card_cells]), numSYT]
  exact Nat.card_congr ((sytEquivLinExt _).trans (satChainEquivLinExt _).symm)

/-- **Proposition 7.10.3(b).** For `λ ⊢ n`, `f^λ = e(P_λ)`, the number of linear extensions of
the poset `P_λ` of the cells of `λ`, ordered componentwise as elements of `ℕ × ℕ` (the order
generated by "`t` lies directly to the right of or directly below `s`"). -/
@[enumerative_combinatorics "prop_7_10_3b"]
theorem numSYT_eq_numLinearExtensions {n : ℕ} (lam : n.Partition) :
    numSYT (youngDiagramOf lam) = numLinearExtensions ↥(youngDiagramOf lam).cells := by
  rw [numSYT, numLinearExtensions_eq_natCard]
  exact Nat.card_congr (sytEquivLinExt _)

/-- **Proposition 7.10.3(c), (d).** For `λ ⊢ n`, `f^λ` is the number of lattice permutations of
type `λ`; these are the voting sequences of (c), in which `A_i` gets `λ_i` votes and never
trails `A_{i+1}`. -/
@[enumerative_combinatorics "prop_7_10_3cd"]
theorem numSYT_eq_ncard_latticeWords {n : ℕ} (lam : n.Partition) :
    numSYT (youngDiagramOf lam) = (latticeWords lam).ncard := by
  rw [numSYT, ← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun T => ⟨sytWord T, sytWord_mem T⟩) ⟨fun T T' h => ?_, ?_⟩
  · exact sytWord_injective (congrArg Subtype.val h)
  · rintro ⟨a, ha⟩
    exact ⟨sytOfLatticeWord lam a ha, Subtype.ext (sytWord_sytOfLatticeWord ha)⟩

/-- **Proposition 7.10.3(e).** For `λ ⊢ n`, `f^λ` is the number of lattice paths
`0 = v₀, v₁, …, vₙ = (λ₁, …, λ_ℓ)` with unit coordinate steps staying in the cone
`x₁ ≥ x₂ ≥ ⋯ ≥ x_ℓ ≥ 0`. -/
@[enumerative_combinatorics "prop_7_10_3e"]
theorem numSYT_eq_ncard_conePaths {n : ℕ} (lam : n.Partition) :
    numSYT (youngDiagramOf lam) = (conePaths lam).ncard :=
  (numSYT_eq_ncard_latticeWords lam).trans (ncard_latticeWords_eq_ncard_conePaths lam)

end EnumerativeCombinatorics
