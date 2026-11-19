/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Differential.Basic

/-!
# Covers in Young's lattice

Covering relations in Young's lattice: `μ ⋖ ν` exactly when `ν` is `μ` with one cell added.
The upper covers of `μ` correspond to its addable rows (rows `i` with `i = 0` or
`μ.rowLen (i - 1) > μ.rowLen i`) and its lower covers to its removable rows (rows `i` with
`μ.rowLen (i + 1) < μ.rowLen i`); the addable rows are `0` together with the successors of the
removable rows.
-/

@[expose] public section

namespace YoungDiagram

/-- In a lattice, a common upper cover of two distinct elements is their supremum. -/
theorem _root_.CovBy.sup_eq_of_ne {α : Type*} [Lattice α] {a b c : α} (hac : a ⋖ c)
    (hbc : b ⋖ c) (hab : a ≠ b) : a ⊔ b = c := by
  have hle : a ⊔ b ≤ c := sup_le hac.le hbc.le
  have hlt : a < a ⊔ b := by
    refine lt_of_le_of_ne le_sup_left fun h => ?_
    have hba : b < a := lt_of_le_of_ne (h ▸ le_sup_right) (Ne.symm hab)
    exact hbc.2 hba hac.lt
  exact hle.eq_or_lt.resolve_right (hac.2 hlt)

/-- In a lattice, a common lower cover of two distinct elements is their infimum. -/
theorem _root_.CovBy.inf_eq_of_ne {α : Type*} [Lattice α] {a b c : α} (hca : c ⋖ a)
    (hcb : c ⋖ b) (hab : a ≠ b) : a ⊓ b = c :=
  CovBy.sup_eq_of_ne (α := αᵒᵈ) hca.toDual hcb.toDual hab

/-- `μ ⋖ ν` in Young's lattice iff `ν` is `μ` with one new cell added. -/
theorem covBy_iff_exists_insert {μ ν : YoungDiagram} :
    μ ⋖ ν ↔ ∃ c ∉ μ, ν.cells = insert c μ.cells := by
  constructor
  · intro h
    have hsub : μ.cells ⊂ ν.cells := cells_ssubset_iff.2 h.lt
    obtain ⟨c, hc, hmin⟩ := (ν.cells \ μ.cells).exists_minimal (Finset.sdiff_nonempty.2 hsub.2)
    rw [Finset.mem_sdiff] at hc
    have hlow : IsLowerSet (↑(insert c μ.cells) : Set (ℕ × ℕ)) := by
      intro a b hba ha
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha ⊢
      rcases ha with rfl | ha
      · rcases hba.eq_or_lt with rfl | hlt
        · exact Or.inl rfl
        · right
          by_contra hb
          exact hlt.not_ge (hmin (Finset.mem_sdiff.2 ⟨ν.isLowerSet hba hc.1, hb⟩) hlt.le)
      · exact Or.inr (μ.isLowerSet hba ha)
    set κ : YoungDiagram := ⟨_, hlow⟩
    have hμκ : μ < κ := cells_ssubset_iff.1 (Finset.ssubset_insert hc.2)
    have hκν : κ ≤ ν := cells_subset_iff.1 (Finset.insert_subset hc.1 hsub.subset)
    refine ⟨c, hc.2, ?_⟩
    rcases hκν.eq_or_lt with h' | h'
    · rw [← h']
    · exact (h.2 hμκ h').elim
  · rintro ⟨c, hc, hν⟩
    refine ⟨cells_ssubset_iff.1 (hν ▸ Finset.ssubset_insert hc), fun κ hμκ hκν => ?_⟩
    have h1 := cells_ssubset_iff.2 hμκ
    have h2 := cells_ssubset_iff.2 hκν
    rw [hν] at h2
    obtain ⟨d, hdκ, hdμ⟩ := Finset.exists_of_ssubset h1
    obtain rfl : d = c := (Finset.mem_insert.1 (h2.subset hdκ)).resolve_right hdμ
    exact h2.not_subset (Finset.insert_subset hdκ h1.subset)

/-- `μ ⋖ ν` in Young's lattice iff `μ ≤ ν` and `ν` has one more cell than `μ`. -/
theorem covBy_iff_le_card {μ ν : YoungDiagram} :
    μ ⋖ ν ↔ μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 := by
  rw [covBy_iff_exists_insert]
  constructor
  · rintro ⟨c, hc, hν⟩
    refine ⟨cells_subset_iff.1 (hν ▸ Finset.subset_insert _ _), ?_⟩
    rw [hν, Finset.card_insert_of_notMem ((mem_cells c).not.2 hc)]
  · rintro ⟨hle, hcard⟩
    have hsub : μ.cells ⊆ ν.cells := cells_subset_iff.2 hle
    have hdiff : (ν.cells \ μ.cells).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hdiff
    have hcmem : c ∈ ν.cells \ μ.cells := hc ▸ Finset.mem_singleton_self c
    rw [Finset.mem_sdiff] at hcmem
    refine ⟨c, (mem_cells c).not.1 hcmem.2, ?_⟩
    rw [← Finset.sdiff_union_of_subset hsub, hc]
    rfl

/-- The cell `(i, μ.rowLen i)` can be added to `μ` exactly when `i` is an addable row. -/
theorem isLowerSet_insert_iff {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    IsLowerSet (↑(insert c μ.cells) : Set (ℕ × ℕ)) ↔
      c.2 = μ.rowLen c.1 ∧ (c.1 = 0 ∨ μ.rowLen c.1 < μ.rowLen (c.1 - 1)) := by
  obtain ⟨i, j⟩ := c
  have hj : μ.rowLen i ≤ j := not_lt.1 (mem_iff_lt_rowLen.not.1 hc)
  simp only
  constructor
  · intro h
    have key : ∀ d : ℕ × ℕ, d ≤ (i, j) → d ≠ (i, j) → d ∈ μ := fun d hd hne => by
      simpa [hne] using h hd (by simp)
    have hj' : j = μ.rowLen i := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) hj
      exact (mem_iff_lt_rowLen.1 (key (i, μ.rowLen i) ⟨le_rfl, hlt.le⟩ (by simp [hlt.ne]))).false
    refine ⟨hj', ?_⟩
    rcases Nat.eq_zero_or_pos i with hi | hi
    · exact Or.inl hi
    · right
      by_contra hle
      have := key (i - 1, j) ⟨Nat.sub_le i 1, le_rfl⟩ (by simp; omega)
      rw [mem_iff_lt_rowLen] at this
      omega
  · rintro ⟨hj', hi⟩ ⟨p, q⟩ ⟨a, b⟩ hle ha
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Prod.mk.injEq,
      mem_cells] at ha ⊢
    obtain ⟨hpa, hqb⟩ := hle
    simp only at hpa hqb
    rcases ha with ⟨rfl, rfl⟩ | ha
    · rcases eq_or_lt_of_le hpa with rfl | hpa'
      · rcases eq_or_lt_of_le hqb with rfl | hqb'
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (mem_iff_lt_rowLen.2 (by omega))
      · right
        rw [mem_iff_lt_rowLen]
        have h1 := μ.rowLen_anti a (p - 1) (by omega)
        omega
    · exact Or.inr (μ.isLowerSet ⟨hpa, hqb⟩ ha)

/-- The cell `c ∈ μ` can be removed from `μ` exactly when it is `(i, μ.rowLen i - 1)` for a
removable row `i`. -/
theorem isLowerSet_erase_iff {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    IsLowerSet (↑(μ.cells.erase c) : Set (ℕ × ℕ)) ↔
      c.2 + 1 = μ.rowLen c.1 ∧ μ.rowLen (c.1 + 1) < μ.rowLen c.1 := by
  obtain ⟨i, j⟩ := c
  have hj : j < μ.rowLen i := mem_iff_lt_rowLen.1 hc
  simp only
  constructor
  · intro h
    have key : ∀ d : ℕ × ℕ, (i, j) ≤ d → d ≠ (i, j) → d ∉ μ := fun d hd hne hd' => by
      simpa using h hd (by simpa [hne] using hd')
    refine ⟨?_, ?_⟩
    · by_contra hne
      exact key (i, j + 1) ⟨le_rfl, by simp⟩ (by simp) (mem_iff_lt_rowLen.2 (by omega))
    · by_contra hle
      exact key (i + 1, j) ⟨by simp, le_rfl⟩ (by simp) (mem_iff_lt_rowLen.2 (by omega))
  · rintro ⟨hj', hi⟩ ⟨a, b⟩ ⟨p, q⟩ hle ha
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_cells,
      Set.mem_singleton_iff] at ha ⊢
    refine ⟨μ.isLowerSet hle ha.1, ?_⟩
    rintro ⟨⟩
    obtain ⟨hpa, hqb⟩ := hle
    simp only at hpa hqb
    have hb := mem_iff_lt_rowLen.1 ha.1
    rcases eq_or_lt_of_le hpa with rfl | hpa'
    · exact ha.2 (by simp; omega)
    · have := μ.rowLen_anti (i + 1) a hpa'
      omega

/-- The addable rows of `μ`: `0` and the rows strictly shorter than the row above. -/
def addableRows (μ : YoungDiagram) : Set ℕ := {i | i = 0 ∨ μ.rowLen i < μ.rowLen (i - 1)}

/-- The removable rows of `μ`: the rows strictly longer than the row below. -/
def removableRows (μ : YoungDiagram) : Set ℕ := {i | μ.rowLen (i + 1) < μ.rowLen i}

/-- The last cell of a removable row lies in the diagram. -/
theorem mem_of_mem_removableRows {μ : YoungDiagram} {i : ℕ} (hi : i ∈ μ.removableRows) :
    (i, μ.rowLen i - 1) ∈ μ := by
  simp only [removableRows, Set.mem_ofPred_eq] at hi
  rw [mem_iff_lt_rowLen]
  omega

/-- Removing the last cell of a removable row yields a lower set. -/
theorem isLowerSet_erase_of_mem_removableRows {μ : YoungDiagram} {i : ℕ}
    (hi : i ∈ μ.removableRows) :
    IsLowerSet (↑(μ.cells.erase (i, μ.rowLen i - 1)) : Set (ℕ × ℕ)) :=
  (isLowerSet_erase_iff (mem_of_mem_removableRows hi)).2
    ⟨by simp only [removableRows, Set.mem_ofPred_eq] at hi; dsimp only; omega, hi⟩

/-- The addable rows of `μ` are `0` together with the successors of its removable rows. -/
theorem addableRows_eq (μ : YoungDiagram) :
    μ.addableRows = insert 0 (Nat.succ '' μ.removableRows) := by
  ext i
  rcases i with _ | i <;> simp [addableRows, removableRows]

/-- A Young diagram has exactly one more addable row than removable rows. -/
theorem encard_addableRows (μ : YoungDiagram) :
    μ.addableRows.encard = μ.removableRows.encard + 1 := by
  rw [addableRows_eq, Set.encard_insert_of_notMem (by simp),
    Nat.succ_injective.injOn.encard_image]

/-- Adding the cell `c` to `μ`, or `μ` itself when the result is not a Young diagram. -/
noncomputable def insertCell (μ : YoungDiagram) (c : ℕ × ℕ) : YoungDiagram :=
  open Classical in
  if h : IsLowerSet (↑(insert c μ.cells) : Set (ℕ × ℕ)) then ⟨_, h⟩ else μ

/-- Removing the cell `c` from `μ`, or `μ` itself when the result is not a Young diagram. -/
noncomputable def eraseCell (μ : YoungDiagram) (c : ℕ × ℕ) : YoungDiagram :=
  open Classical in
  if h : IsLowerSet (↑(μ.cells.erase c) : Set (ℕ × ℕ)) then ⟨_, h⟩ else μ

/-- The diagrams covering `μ` are those obtained by adding the cell at the end of an addable
row. -/
theorem setOf_covBy_eq (μ : YoungDiagram) :
    {ν | μ ⋖ ν} = (fun i => μ.insertCell (i, μ.rowLen i)) '' μ.addableRows := by
  ext ν
  simp only [Set.mem_ofPred_eq, Set.mem_image, covBy_iff_exists_insert]
  constructor
  · rintro ⟨c, hc, hν⟩
    have hlow : IsLowerSet (↑(insert c μ.cells) : Set (ℕ × ℕ)) := hν ▸ ν.isLowerSet
    obtain ⟨hj, hi⟩ := (isLowerSet_insert_iff hc).1 hlow
    refine ⟨c.1, hi, ?_⟩
    have hc' : (c.1, μ.rowLen c.1) = c := by rw [← hj]
    rw [hc', insertCell, dif_pos hlow]
    exact YoungDiagram.ext hν.symm
  · rintro ⟨i, hi, rfl⟩
    have hc : (i, μ.rowLen i) ∉ μ := by simp [mem_iff_lt_rowLen]
    have hlow := (isLowerSet_insert_iff hc).2 ⟨rfl, hi⟩
    refine ⟨_, hc, ?_⟩
    rw [insertCell, dif_pos hlow]

/-- The diagrams covered by `μ` are those obtained by removing the last cell of a removable
row. -/
theorem setOf_covBy_left_eq (μ : YoungDiagram) :
    {κ | κ ⋖ μ} = (fun i => μ.eraseCell (i, μ.rowLen i - 1)) '' μ.removableRows := by
  ext κ
  simp only [Set.mem_ofPred_eq, Set.mem_image, covBy_iff_exists_insert]
  constructor
  · rintro ⟨c, hc, hμ⟩
    have hcμ : c ∈ μ := by
      rw [← mem_cells, hμ]
      exact Finset.mem_insert_self _ _
    have hκ : κ.cells = μ.cells.erase c := by
      rw [hμ, Finset.erase_insert ((mem_cells c).not.2 hc)]
    have hlow : IsLowerSet (↑(μ.cells.erase c) : Set (ℕ × ℕ)) := hκ ▸ κ.isLowerSet
    obtain ⟨hj, hi⟩ := (isLowerSet_erase_iff hcμ).1 hlow
    refine ⟨c.1, hi, ?_⟩
    have hc' : (c.1, μ.rowLen c.1 - 1) = c := by rw [← hj]; simp
    rw [hc', eraseCell, dif_pos hlow]
    exact YoungDiagram.ext hκ.symm
  · rintro ⟨i, hi, rfl⟩
    have hcμ := mem_of_mem_removableRows hi
    have hlow := isLowerSet_erase_of_mem_removableRows hi
    refine ⟨(i, μ.rowLen i - 1), ?_, ?_⟩
    · rw [eraseCell, dif_pos hlow, ← mem_cells]
      simp
    · rw [eraseCell, dif_pos hlow]
      exact (Finset.insert_erase hcμ).symm

/-- The number of diagrams covering `μ` equals the number of addable rows of `μ`. -/
theorem encard_setOf_covBy (μ : YoungDiagram) :
    {ν | μ ⋖ ν}.encard = μ.addableRows.encard := by
  rw [setOf_covBy_eq]
  refine Set.InjOn.encard_image fun i hi i' hi' h => ?_
  have hc : ∀ k, (k, μ.rowLen k) ∉ μ := fun k => by simp [mem_iff_lt_rowLen]
  have h1 := (isLowerSet_insert_iff (hc i)).2 ⟨rfl, hi⟩
  have h2 := (isLowerSet_insert_iff (hc i')).2 ⟨rfl, hi'⟩
  simp only [insertCell, dif_pos h1, dif_pos h2, YoungDiagram.mk.injEq] at h
  have hmem : (i, μ.rowLen i) ∈ insert (i', μ.rowLen i') μ.cells :=
    h ▸ Finset.mem_insert_self _ _
  rw [Finset.mem_insert] at hmem
  exact (Prod.ext_iff.1 (hmem.resolve_right (hc i))).1

/-- The number of diagrams covered by `μ` equals the number of removable rows of `μ`. -/
theorem encard_setOf_covBy_left (μ : YoungDiagram) :
    {κ | κ ⋖ μ}.encard = μ.removableRows.encard := by
  rw [setOf_covBy_left_eq]
  refine Set.InjOn.encard_image fun i hi i' hi' h => ?_
  have h1 := isLowerSet_erase_of_mem_removableRows hi
  have h2 := isLowerSet_erase_of_mem_removableRows hi'
  simp only [eraseCell, dif_pos h1, dif_pos h2, YoungDiagram.mk.injEq] at h
  by_contra hne
  have hmem : (i, μ.rowLen i - 1) ∈ μ.cells.erase (i', μ.rowLen i' - 1) :=
    Finset.mem_erase.2 ⟨by simp [hne], mem_of_mem_removableRows hi⟩
  rw [← h] at hmem
  simp at hmem

end YoungDiagram
