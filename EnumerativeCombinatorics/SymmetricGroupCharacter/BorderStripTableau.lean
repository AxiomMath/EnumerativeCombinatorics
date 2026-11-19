/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity

/-!
# Border-strip tableaux as chains of partitions

Section 7.17 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 346-347: a
border-strip tableau `T` of shape `λ/μ` and type `α = (α_1, …, α_k)` is the same thing as a chain
of partitions `μ = λ⁰ ⊆ λ¹ ⊆ ⋯ ⊆ λ^k = λ` in which each `λ^i/λ^{i-1}` is a (possibly empty)
border strip of size `α_i`; the strip `λ^i/λ^{i-1}` is the set of cells of `T` labelled `i`.

* `exists_equiv_borderStripChain`: the bijection `T ↦ (λ^i)_i`, `λ^i = μ ∪ {cells labelled ≤ i}`,
  which carries the label classes of `T` to the strips of the chain (so it preserves heights);
* `exists_isBorderStripTableau_iff_chain`: the book's "Equivalently" (with the misprints of the
  printed chain corrected: the chain ends at `λ`, and the strips are `λ^i/λ^{i-1}`).

Labels and chain indices are shifted by one: the label `i : Fin k` is the book's `i + 1`, and the
chain `c : Fin (k + 1) → YoungDiagram` has `c i = λ^i`.

## The recursion for `χ^{λ/μ}(α)` in the first part of `α`

Section 7.17 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 346-347.
Reading a border-strip tableau as a chain of border strips
(`exists_equiv_borderStripChain`), removing the first strip gives

`χ^{λ/μ}(r, α_1, …, α_k) = ∑_κ (-1)^{ht(κ/μ)} χ^{λ/κ}(α_1, …, α_k)`,

summed over the shapes `κ` for which `κ/μ` is a border strip of size `r`
(`borderStripChar_cons_eq_sum_partition`, the sum written over the partitions of `|μ| + r`).
Also `χ^{λ/μ}(∅) = δ_{λμ}` (`borderStripChar_nil`), and `χ^{λ/μ}(α) = 0` unless `μ ⊆ λ` and
`|λ| = |μ| + |α|`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section BorderStripChain

variable {lam μ : YoungDiagram} {k : ℕ}

/-- A cell lies in the `i`-th label class of `T` iff it is a cell of `λ/μ` labelled `i`. -/
lemma mem_labelCells_iff {T : ↥(lam.cells \ μ.cells) → Fin k} {i : Fin k}
    {x : ℕ × ℕ} : x ∈ labelCells T i ↔ ∃ h : x ∈ lam.cells \ μ.cells, T ⟨x, h⟩ = i := by
  classical
  simp [labelCells]

/-- The labels of a border-strip tableau weakly increase along the componentwise order of cells. -/
lemma IsBorderStripTableau.label_mono {α : List ℕ}
    {T : ↥(lam.cells \ μ.cells) → Fin α.length} (hT : IsBorderStripTableau lam μ α T)
    (x y : ↥(lam.cells \ μ.cells)) (hxy : x.1 ≤ y.1) : T x ≤ T y := by
  have hxy' := Prod.le_def.1 hxy
  have hd : (x.1.1, y.1.2) ∈ lam.cells \ μ.cells := by
    refine Finset.mem_sdiff.2 ⟨lam.isLowerSet (Prod.le_def.2 ⟨hxy'.1, le_rfl⟩)
      (Finset.mem_sdiff.1 y.2).1, fun hμ => (Finset.mem_sdiff.1 x.2).2 ?_⟩
    exact μ.isLowerSet (show x.1 ≤ (x.1.1, y.1.2) from Prod.le_def.2 ⟨le_rfl, hxy'.2⟩) hμ
  exact (hT.row_mono x ⟨_, hd⟩ rfl hxy'.2).trans (hT.col_mono ⟨_, hd⟩ y rfl hxy'.1)

open Classical in
/-- `μ ∪ {cells of λ/μ with label < i}`, a partition when the labels are monotone. -/
private noncomputable def tabChain (T : ↥(lam.cells \ μ.cells) → Fin k)
    (hT : ∀ x y : ↥(lam.cells \ μ.cells), x.1 ≤ y.1 → T x ≤ T y) (i : ℕ) : YoungDiagram where
  cells := μ.cells ∪ (lam.cells \ μ.cells).filter
    fun x => ∃ h : x ∈ lam.cells \ μ.cells, (T ⟨x, h⟩ : ℕ) < i
  isLowerSet := by
    intro a b hba ha
    simp only [coe_union, coe_filter, Set.mem_union, mem_coe, Set.mem_ofPred_eq] at ha ⊢
    rcases ha with ha | ⟨-, ha, hlt⟩
    · exact Or.inl (μ.isLowerSet hba ha)
    · by_cases hb : b ∈ μ.cells
      · exact Or.inl hb
      · have hb' : b ∈ lam.cells \ μ.cells :=
          Finset.mem_sdiff.2 ⟨lam.isLowerSet hba (Finset.mem_sdiff.1 ha).1, hb⟩
        exact Or.inr ⟨hb', hb', lt_of_le_of_lt (Fin.le_iff_val_le_val.1 (hT ⟨b, hb'⟩ ⟨a, ha⟩ hba))
          hlt⟩

private lemma mem_tabChain {T : ↥(lam.cells \ μ.cells) → Fin k}
    {hT : ∀ x y : ↥(lam.cells \ μ.cells), x.1 ≤ y.1 → T x ≤ T y} {i : ℕ} {x : ℕ × ℕ} :
    x ∈ (tabChain T hT i).cells ↔
      x ∈ μ.cells ∨ ∃ h : x ∈ lam.cells \ μ.cells, (T ⟨x, h⟩ : ℕ) < i := by
  classical
  simp only [tabChain, Finset.mem_union, Finset.mem_filter]
  exact or_congr_right ⟨fun ⟨_, h⟩ => h, fun ⟨h, hlt⟩ => ⟨h, h, hlt⟩⟩

private lemma sdiff_tabChain {T : ↥(lam.cells \ μ.cells) → Fin k}
    {hT : ∀ x y : ↥(lam.cells \ μ.cells), x.1 ≤ y.1 → T x ≤ T y} (i : Fin k) :
    (tabChain T hT (i + 1)).cells \ (tabChain T hT i).cells = labelCells T i := by
  ext x
  rw [Finset.mem_sdiff, mem_tabChain, mem_tabChain, mem_labelCells_iff]
  constructor
  · rintro ⟨h1 | ⟨h, hlt⟩, h2⟩
    · exact absurd (Or.inl h1) h2
    · refine ⟨h, Fin.ext ?_⟩
      have : ¬ (T ⟨x, h⟩ : ℕ) < i := fun h' => h2 (Or.inr ⟨h, h'⟩)
      omega
  · rintro ⟨h, rfl⟩
    refine ⟨Or.inr ⟨h, Nat.lt_succ_self _⟩, ?_⟩
    rintro (h1 | ⟨_, hlt⟩)
    · exact (Finset.mem_sdiff.1 h).2 h1
    · exact lt_irrefl _ hlt

/-- In a chain `μ = c 0 ≤ ⋯ ≤ c k = λ`, each cell of `λ/μ` enters at exactly one step. -/
private lemma existsUnique_step {c : Fin (k + 1) → YoungDiagram} (h0 : c 0 = μ)
    (hlast : c (Fin.last k) = lam) (hmono : Monotone c) {x : ℕ × ℕ}
    (hx : x ∈ lam.cells \ μ.cells) :
    ∃! i : Fin k, x ∈ (c i.succ).cells ∧ x ∉ (c i.castSucc).cells := by
  obtain ⟨hxl, hxμ⟩ := Finset.mem_sdiff.1 hx
  have hex : ∃ i : Fin k, x ∈ (c i.succ).cells ∧ x ∉ (c i.castSucc).cells := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have key : ∀ j (hj : j < k + 1), x ∉ (c ⟨j, hj⟩).cells := by
      intro j
      induction j with
      | zero => exact fun _ => h0 ▸ hxμ
      | succ j ih => exact fun hj hxj => ih (by omega) (hne ⟨j, by omega⟩ hxj)
    exact key k (Nat.lt_succ_self k) (hlast ▸ hxl)
  obtain ⟨i, hi1, hi2⟩ := hex
  refine ⟨i, ⟨hi1, hi2⟩, fun j ⟨hj1, hj2⟩ => ?_⟩
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · have hle : j.succ ≤ i.castSucc := Fin.le_iff_val_le_val.2 (by simp; omega)
    exact hi2 (YoungDiagram.cells_subset_iff.2 (hmono hle) hj1)
  · have hle : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.2 (by simp; omega)
    exact hj2 (YoungDiagram.cells_subset_iff.2 (hmono hle) hi1)

/-- The label of a cell of `λ/μ` read off a chain: the step at which it enters. -/
private noncomputable def chainLabel {c : Fin (k + 1) → YoungDiagram} (h0 : c 0 = μ)
    (hlast : c (Fin.last k) = lam) (hmono : Monotone c) (x : ↥(lam.cells \ μ.cells)) : Fin k :=
  (existsUnique_step h0 hlast hmono x.2).exists.choose

private lemma chainLabel_eq_iff {c : Fin (k + 1) → YoungDiagram} {h0 : c 0 = μ}
    {hlast : c (Fin.last k) = lam} {hmono : Monotone c} {x : ↥(lam.cells \ μ.cells)}
    {i : Fin k} :
    chainLabel h0 hlast hmono x = i ↔ x.1 ∈ (c i.succ).cells ∧ x.1 ∉ (c i.castSucc).cells := by
  have hu := existsUnique_step h0 hlast hmono x.2
  exact ⟨by rintro rfl; exact hu.exists.choose_spec, hu.unique hu.exists.choose_spec⟩

private lemma chainLabel_le {c : Fin (k + 1) → YoungDiagram} {h0 : c 0 = μ}
    {hlast : c (Fin.last k) = lam} {hmono : Monotone c} {x : ↥(lam.cells \ μ.cells)}
    {j : Fin k} (hx : x.1 ∈ (c j.succ).cells) : chainLabel h0 hlast hmono x ≤ j := by
  have hi := (chainLabel_eq_iff (i := chainLabel h0 hlast hmono x)).1 rfl
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hle : j.succ ≤ (chainLabel h0 hlast hmono x).castSucc :=
    Fin.le_iff_val_le_val.2 (by simp; omega)
  exact hi.2 (YoungDiagram.cells_subset_iff.2 (hmono hle) hx)

private lemma chainLabel_mono {c : Fin (k + 1) → YoungDiagram} {h0 : c 0 = μ}
    {hlast : c (Fin.last k) = lam} {hmono : Monotone c} (x y : ↥(lam.cells \ μ.cells))
    (hxy : x.1 ≤ y.1) : chainLabel h0 hlast hmono x ≤ chainLabel h0 hlast hmono y :=
  chainLabel_le ((c _).isLowerSet hxy (chainLabel_eq_iff.1 rfl).1)

private lemma labelCells_chainLabel {c : Fin (k + 1) → YoungDiagram} {h0 : c 0 = μ}
    {hlast : c (Fin.last k) = lam} {hmono : Monotone c} (i : Fin k) :
    labelCells (chainLabel h0 hlast hmono) i = (c i.succ).cells \ (c i.castSucc).cells := by
  ext x
  rw [mem_labelCells_iff]
  constructor
  · rintro ⟨h, hi⟩
    exact Finset.mem_sdiff.2 (chainLabel_eq_iff.1 hi)
  · intro hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    have hxl : x ∈ lam.cells := by
      rw [← hlast]
      exact YoungDiagram.cells_subset_iff.2 (hmono (Fin.le_last _)) h1
    have hxμ : x ∉ μ.cells := by
      rw [← h0]
      exact fun h => h2 (YoungDiagram.cells_subset_iff.2 (hmono (Fin.zero_le _)) h)
    exact ⟨Finset.mem_sdiff.2 ⟨hxl, hxμ⟩, chainLabel_eq_iff.2 ⟨h1, h2⟩⟩

/-- The chain of the labelling read off a chain is the chain itself. -/
private lemma tabChain_chainLabel {c : Fin (k + 1) → YoungDiagram} {h0 : c 0 = μ}
    {hlast : c (Fin.last k) = lam} {hmono : Monotone c}
    {hT : ∀ x y : ↥(lam.cells \ μ.cells), x.1 ≤ y.1 →
      chainLabel h0 hlast hmono x ≤ chainLabel h0 hlast hmono y} (j : Fin (k + 1)) :
    tabChain (chainLabel h0 hlast hmono) hT j = c j := by
  refine YoungDiagram.ext (Finset.ext fun x => ?_)
  rw [mem_tabChain]
  constructor
  · rintro (h | ⟨h, hlt⟩)
    · rw [← h0] at h
      exact YoungDiagram.cells_subset_iff.2 (hmono (Fin.zero_le _)) h
    · have hi := (chainLabel_eq_iff (x := ⟨x, h⟩) (i := chainLabel h0 hlast hmono ⟨x, h⟩)).1 rfl
      refine YoungDiagram.cells_subset_iff.2 (hmono ?_) hi.1
      exact Fin.le_iff_val_le_val.2 (by simp; omega)
  · intro hx
    by_cases hμ : x ∈ μ.cells
    · exact Or.inl hμ
    · have hxl : x ∈ lam.cells := by
        rw [← hlast]
        exact YoungDiagram.cells_subset_iff.2 (hmono (Fin.le_last _)) hx
      have hj : j ≠ 0 := by
        rintro rfl
        exact hμ (h0 ▸ hx)
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
      refine Or.inr ⟨Finset.mem_sdiff.2 ⟨hxl, hμ⟩, ?_⟩
      rw [Fin.val_succ]
      exact Nat.lt_succ_of_le (chainLabel_le (h0 := h0) (hlast := hlast)
        (hmono := hmono) (x := ⟨x, Finset.mem_sdiff.2 ⟨hxl, hμ⟩⟩) hx)

/-- The labelling read off a chain of border strips is a border-strip tableau. -/
private lemma isBorderStripTableau_chainLabel {α : List ℕ} {c : Fin (α.length + 1) → YoungDiagram}
    (h0 : c 0 = μ) (hlast : c (Fin.last _) = lam) (hmono : Monotone c)
    (hc : ∀ i : Fin α.length, IsBorderStrip (c i.succ) (c i.castSucc) ∧
      ((c i.succ).cells \ (c i.castSucc).cells).card = α.get i) :
    IsBorderStripTableau lam μ α (chainLabel h0 hlast hmono) := by
  refine ⟨?_, fun x y hrow hcol => chainLabel_mono x y (Prod.le_def.2 ⟨hrow.le, hcol⟩),
    fun x y hcol hrow => chainLabel_mono x y (Prod.le_def.2 ⟨hrow, hcol.le⟩), fun i => ?_,
    fun i => ?_⟩
  · calc μ = c 0 := h0.symm
      _ ≤ c (Fin.last _) := hmono (Fin.zero_le _)
      _ = lam := hlast
  · rw [labelCells_chainLabel]
    exact (hc i).2
  · rw [labelCells_chainLabel]
    exact (hc i).1.2

/-- Border-strip tableaux as chains of partitions (pp. 346-347): the border-strip tableaux `T` of
shape `λ/μ` and type `α` are in bijection with the chains `μ = λ⁰ ≤ λ¹ ≤ ⋯ ≤ λ^k = λ`
(`k = ℓ(α)`) in which each `λ^i/λ^{i-1}` is a (possibly empty) border strip of size `α_i`; the
bijection carries the cells of `T` labelled `i` to `λ^i/λ^{i-1}`, so `ht(T)` is the sum of the
heights of the strips of the chain. (Label `i : Fin k` is the book's `i + 1`; `c i = λ^i`.) -/
@[enumerative_combinatorics "lem_7_17_p346_borderStripTableau_iff_chain"]
theorem exists_equiv_borderStripChain (lam μ : YoungDiagram) (α : List ℕ) :
    ∃ e : {T : ↥(lam.cells \ μ.cells) → Fin α.length // IsBorderStripTableau lam μ α T} ≃
        {c : Fin (α.length + 1) → YoungDiagram // c 0 = μ ∧ c (Fin.last _) = lam ∧
          ∀ i : Fin α.length, IsBorderStrip (c i.succ) (c i.castSucc) ∧
            ((c i.succ).cells \ (c i.castSucc).cells).card = α.get i},
      ∀ T, (∀ i : Fin α.length,
          labelCells T.1 i = ((e T).1 i.succ).cells \ ((e T).1 i.castSucc).cells) ∧
        bstHeight T.1 = ∑ i : Fin α.length,
          cellsHeight (((e T).1 i.succ).cells \ ((e T).1 i.castSucc).cells) := by
  -- the chain of a tableau
  let toChain : {T : ↥(lam.cells \ μ.cells) → Fin α.length // IsBorderStripTableau lam μ α T} →
      Fin (α.length + 1) → YoungDiagram :=
    fun T j => tabChain T.1 T.2.label_mono j
  have toChain_sdiff : ∀ T (i : Fin α.length),
      ((toChain T i.succ).cells \ (toChain T i.castSucc).cells) = labelCells T.1 i :=
    fun _ i => sdiff_tabChain i
  have toChain_zero : ∀ T, toChain T 0 = μ := fun T => by
    refine YoungDiagram.ext (Finset.ext fun x => ?_)
    change x ∈ (tabChain T.1 T.2.label_mono 0).cells ↔ _
    rw [mem_tabChain]
    simp
  have toChain_last : ∀ T, toChain T (Fin.last _) = lam := fun T => by
    refine YoungDiagram.ext (Finset.ext fun x => ?_)
    change x ∈ (tabChain T.1 T.2.label_mono α.length).cells ↔ _
    rw [mem_tabChain]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact YoungDiagram.cells_subset_iff.2 T.2.le h
      · exact (Finset.mem_sdiff.1 h).1
    · intro hx
      by_cases hμ : x ∈ μ.cells
      · exact Or.inl hμ
      · exact Or.inr ⟨Finset.mem_sdiff.2 ⟨hx, hμ⟩, (T.1 _).2⟩
  have toChain_le_succ : ∀ T (i : Fin α.length), toChain T i.castSucc ≤ toChain T i.succ :=
    fun T i => YoungDiagram.cells_subset_iff.1 fun x hx => by
      rcases mem_tabChain.1 hx with h | ⟨h, hlt⟩
      · exact mem_tabChain.2 (Or.inl h)
      · exact mem_tabChain.2 (Or.inr ⟨h, lt_of_lt_of_le hlt (by simp)⟩)
  have toChain_spec : ∀ T, toChain T 0 = μ ∧ toChain T (Fin.last _) = lam ∧
      ∀ i : Fin α.length, IsBorderStrip (toChain T i.succ) (toChain T i.castSucc) ∧
        ((toChain T i.succ).cells \ (toChain T i.castSucc).cells).card = α.get i :=
    fun T => ⟨toChain_zero T, toChain_last T, fun i =>
      ⟨⟨toChain_le_succ T i, toChain_sdiff T i ▸ T.2.strip i⟩, toChain_sdiff T i ▸ T.2.count i⟩⟩
  -- the tableau of a chain
  have chain_mono : ∀ c : {c : Fin (α.length + 1) → YoungDiagram // c 0 = μ ∧
      c (Fin.last _) = lam ∧ ∀ i : Fin α.length, IsBorderStrip (c i.succ) (c i.castSucc) ∧
        ((c i.succ).cells \ (c i.castSucc).cells).card = α.get i}, Monotone c.1 :=
    fun c => Fin.monotone_iff_le_succ.2 fun i => (c.2.2.2 i).1.1
  let ofChain : {c : Fin (α.length + 1) → YoungDiagram // c 0 = μ ∧
      c (Fin.last _) = lam ∧ ∀ i : Fin α.length, IsBorderStrip (c i.succ) (c i.castSucc) ∧
        ((c i.succ).cells \ (c i.castSucc).cells).card = α.get i} →
      ↥(lam.cells \ μ.cells) → Fin α.length :=
    fun c => chainLabel c.2.1 c.2.2.1 (chain_mono c)
  have ofChain_spec : ∀ c, IsBorderStripTableau lam μ α (ofChain c) := fun c =>
    isBorderStripTableau_chainLabel c.2.1 c.2.2.1 (chain_mono c) c.2.2.2
  refine ⟨⟨fun T => ⟨toChain T, toChain_spec T⟩, fun c => ⟨ofChain c, ofChain_spec c⟩, ?_, ?_⟩,
    ?_⟩
  · intro T
    refine Subtype.ext (funext fun x => ?_)
    change ofChain ⟨toChain T, toChain_spec T⟩ x = T.1 x
    refine chainLabel_eq_iff.2 ?_
    have hx : x.1 ∈ labelCells T.1 (T.1 x) := mem_labelCells_iff.2 ⟨x.2, rfl⟩
    rw [← toChain_sdiff] at hx
    exact Finset.mem_sdiff.1 hx
  · exact fun c => Subtype.ext (funext fun j => tabChain_chainLabel (h0 := c.2.1)
      (hlast := c.2.2.1) (hmono := chain_mono c) (hT := (ofChain_spec c).label_mono) j)
  · intro T
    have hlab : ∀ i : Fin α.length,
        labelCells T.1 i = ((toChain T) i.succ).cells \ ((toChain T) i.castSucc).cells :=
      fun i => (toChain_sdiff T i).symm
    exact ⟨hlab, by simp only [bstHeight, hlab]; rfl⟩

/-- Border-strip tableaux as chains of partitions (pp. 346-347, "Equivalently"): there is a
border-strip tableau of shape `λ/μ` and type `α` iff there is a chain of partitions
`μ = λ⁰ ≤ λ¹ ≤ ⋯ ≤ λ^k = λ` (`k = ℓ(α)`) in which each `λ^i/λ^{i-1}` is a (possibly empty) border
strip of size `α_i`. The book prints the chain as `μ = λ⁰ ⊆ ⋯ ⊆ λ^r ⊆ λ` with strips
`λ^i/λ^{i+1}` (misprints); the corrected form is stated. -/
@[enumerative_combinatorics "lem_7_17_p346_borderStripTableau_iff_chain"]
theorem exists_isBorderStripTableau_iff_chain (lam μ : YoungDiagram) (α : List ℕ) :
    (∃ T, IsBorderStripTableau lam μ α T) ↔
      ∃ c : Fin (α.length + 1) → YoungDiagram, c 0 = μ ∧ c (Fin.last _) = lam ∧
        ∀ i : Fin α.length, IsBorderStrip (c i.succ) (c i.castSucc) ∧
          ((c i.succ).cells \ (c i.castSucc).cells).card = α.get i := by
  obtain ⟨e, -⟩ := exists_equiv_borderStripChain lam μ α
  exact ⟨fun ⟨T, hT⟩ => ⟨_, (e ⟨T, hT⟩).2⟩, fun ⟨c, hc⟩ => ⟨_, (e.symm ⟨c, hc⟩).2⟩⟩

end BorderStripChain

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

section BorderStripCharCons

/-- The chains `μ = c 0 ≤ c 1 ≤ ⋯ ≤ c ℓ(α) = λ` in which each `c (i + 1) / c i` is a (possibly
empty) border strip of size `α_i`. -/
abbrev BorderStripChain (lam μ : YoungDiagram) (α : List ℕ) : Type :=
  {c : Fin (α.length + 1) → YoungDiagram // c 0 = μ ∧ c (Fin.last _) = lam ∧
    ∀ i : Fin α.length, IsBorderStrip (c i.succ) (c i.castSucc) ∧
      ((c i.succ).cells \ (c i.castSucc).cells).card = α.get i}

namespace BorderStripChain

variable {lam μ : YoungDiagram} {α : List ℕ}

/-- The height of a chain of border strips: the sum of the heights of its strips. -/
def height (c : BorderStripChain lam μ α) : ℕ :=
  ∑ i : Fin α.length, cellsHeight ((c.1 i.succ).cells \ (c.1 i.castSucc).cells)

/-- A chain of border strips is monotone. -/
theorem monotone (c : BorderStripChain lam μ α) : Monotone c.1 :=
  Fin.monotone_iff_le_succ.2 fun i => (c.2.2.2 i).1.1

/-- There are finitely many chains of border strips from `μ` to `λ` of a given type. -/
instance finite (lam μ : YoungDiagram) (α : List ℕ) : Finite (BorderStripChain lam μ α) := by
  classical
  obtain ⟨e, -⟩ := exists_equiv_borderStripChain lam μ α
  exact Finite.of_equiv _ e

end BorderStripChain

/-- `χ^{λ/μ}(α)` is the signed count of the chains of border strips of type `α` from `μ` to
`λ`. -/
theorem borderStripChar_eq_sum_chain (lam μ : YoungDiagram) (α : List ℕ)
    [Fintype (BorderStripChain lam μ α)] :
    borderStripChar lam μ α = ∑ c : BorderStripChain lam μ α, (-1 : ℤ) ^ c.height := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_borderStripChain lam μ α
  rw [← e.sum_comp, borderStripChar,
    Finset.sum_subtype (p := fun T => IsBorderStripTableau lam μ α T) _
      (fun T => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  exact Finset.sum_congr rfl fun T _ => by rw [(he T).2]; rfl

open Classical in
/-- `χ^{λ/μ}(∅) = δ_{λμ}`. -/
theorem borderStripChar_nil (lam μ : YoungDiagram) :
    borderStripChar lam μ [] = if lam = μ then 1 else 0 := by
  classical
  let :=Fintype.ofFinite (BorderStripChain lam μ [])
  rw [borderStripChar_eq_sum_chain]
  split_ifs with h
  · subst h
    have hc : ∀ c : BorderStripChain lam lam [], c = ⟨fun _ => lam, rfl, rfl, fun i => i.elim0⟩ :=
      fun c => Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact c.2.1)
    rw [Fintype.sum_eq_single ⟨fun _ => lam, rfl, rfl, fun i => i.elim0⟩
      fun c hc' => absurd (hc c) hc']
    simp [BorderStripChain.height]
  · exact Finset.sum_eq_zero fun c _ => absurd (c.2.2.1.symm.trans c.2.1) h

/-- `χ^{λ/μ}(α) = 0` unless `μ ⊆ λ`. -/
theorem le_of_borderStripChar_ne_zero {lam μ : YoungDiagram} {α : List ℕ}
    (h : borderStripChar lam μ α ≠ 0) : μ ≤ lam := by
  classical
  by_contra hle
  refine h ?_
  unfold borderStripChar
  exact Finset.sum_eq_zero fun T hT => absurd (Finset.mem_filter.1 hT).2.le hle

/-- `χ^{λ/μ}(α) = 0` when there is no border-strip tableau of shape `λ/μ` and type `α`. -/
lemma borderStripChar_eq_zero_of_not_exists {lam μ : YoungDiagram} {α : List ℕ}
    (h : ¬ ∃ T, IsBorderStripTableau lam μ α T) : borderStripChar lam μ α = 0 := by
  classical
  rw [borderStripChar]
  exact Finset.sum_eq_zero fun T hT => absurd ⟨T, (Finset.mem_filter.1 hT).2⟩ h

/-- A border-strip tableau of shape `λ/μ` and type `α` has `|λ| = |μ| + α_1 + α_2 + ⋯`. -/
lemma IsBorderStripTableau.card_cells_eq {lam μ : YoungDiagram} {α : List ℕ}
    {T : ↥(lam.cells \ μ.cells) → Fin α.length} (hT : IsBorderStripTableau lam μ α T) :
    lam.cells.card = μ.cells.card + α.sum := by
  classical
  have hsub : μ.cells ⊆ lam.cells := YoungDiagram.cells_subset_iff.2 hT.le
  have h1 : (lam.cells \ μ.cells).card = α.sum :=
    calc (lam.cells \ μ.cells).card = (univ : Finset ↥(lam.cells \ μ.cells)).card := by simp
      _ = ∑ i, (univ.filter fun c => T c = i).card :=
          card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      _ = ∑ i : Fin α.length, α.get i := by simp only [← hT.count, labelCells, card_map]
      _ = α.sum := by rw [← List.sum_ofFn, List.ofFn_get]
  have := card_sdiff_of_subset hsub
  have := card_le_card hsub
  omega

/-- `χ^{λ/μ}(α) = 0` unless `|λ| = |μ| + |α|`. -/
theorem card_eq_of_borderStripChar_ne_zero {lam μ : YoungDiagram} {α : List ℕ}
    (h : borderStripChar lam μ α ≠ 0) : lam.cells.card = μ.cells.card + α.sum := by
  obtain ⟨T, hT⟩ : ∃ T, IsBorderStripTableau lam μ α T :=
    not_not.1 fun hne => h (borderStripChar_eq_zero_of_not_exists hne)
  exact hT.card_cells_eq

/-- The shapes `κ ≤ λ` for which `κ/μ` is a border strip of size `r`. -/
abbrev FirstStrip (lam μ : YoungDiagram) (r : ℕ) : Type :=
  {κ : YoungDiagram // κ ≤ lam ∧ IsBorderStrip κ μ ∧ (κ.cells \ μ.cells).card = r}

/-- There are finitely many shapes `κ ≤ λ` with `κ/μ` a border strip of size `r`. -/
instance FirstStrip.finite (lam μ : YoungDiagram) (r : ℕ) : Finite (FirstStrip lam μ r) :=
  Finite.of_injective
    (fun κ => (⟨κ.1.cells, Finset.mem_powerset.2 (YoungDiagram.cells_subset_iff.2 κ.2.1)⟩ :
      lam.cells.powerset))
    fun _ _ h => Subtype.ext (YoungDiagram.ext (congrArg Subtype.val h))

/-- Removing the first strip of a chain of border strips: a chain of type `(r, α)` from `μ` to
`λ` is a strip `κ/μ` of size `r` followed by a chain of type `α` from `κ` to `λ`. -/
def borderStripChainConsEquiv (lam μ : YoungDiagram) (r : ℕ) (α : List ℕ) :
    BorderStripChain lam μ (r :: α) ≃ Σ κ : FirstStrip lam μ r, BorderStripChain lam κ.1 α where
  toFun c := by
    refine ⟨⟨c.1 (Fin.succ 0), ?_, ?_⟩, ⟨Fin.tail c.1, rfl, ?_, fun i => c.2.2.2 i.succ⟩⟩
    · exact (c.monotone (Fin.le_last _)).trans_eq c.2.2.1
    · have h := c.2.2.2 0
      rwa [show (Fin.castSucc 0 : Fin (α.length + 2)) = 0 from rfl, c.2.1] at h
    · change c.1 (Fin.last α.length).succ = lam
      rw [Fin.succ_last]
      exact c.2.2.1
  invFun κc := by
    refine ⟨Fin.cons (α := fun _ => YoungDiagram) μ κc.2.1, rfl, ?_, fun i => ?_⟩
    · change Fin.cons (α := fun _ => YoungDiagram) μ κc.2.1 (Fin.last α.length).succ = lam
      rw [Fin.cons_succ]
      exact κc.2.2.2.1
    · induction i using Fin.cases with
      | zero =>
        rw [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, κc.2.2.1]
        exact κc.1.2.2
      | succ j =>
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact κc.2.2.2.2 j
  left_inv c := Subtype.ext (funext fun i => Fin.cases c.2.1.symm (fun _ => rfl) i)
  right_inv := by
    rintro ⟨⟨κ, hκ⟩, ⟨d, hd⟩⟩
    have h0 : d 0 = κ := hd.1
    subst h0
    rfl

/-- The height of a chain of type `(r, α)` is the height of its first strip plus the height of
the rest of the chain. -/
theorem height_borderStripChainConsEquiv {lam μ : YoungDiagram} {r : ℕ} {α : List ℕ}
    (c : BorderStripChain lam μ (r :: α)) :
    c.height = cellsHeight (((borderStripChainConsEquiv lam μ r α c).1.1).cells \ μ.cells) +
      (borderStripChainConsEquiv lam μ r α c).2.height := by
  change ∑ i : Fin (α.length + 1), _ = _
  rw [Fin.sum_univ_succ]
  congr 1
  rw [show c.1 (Fin.castSucc 0) = μ from c.2.1]
  rfl

/-- `χ^{λ/μ}(r, α) = ∑_κ (-1)^{ht(κ/μ)} χ^{λ/κ}(α)`, over the shapes `κ ≤ λ` with `κ/μ` a
border strip of size `r`. -/
theorem borderStripChar_cons (lam μ : YoungDiagram) (r : ℕ) (α : List ℕ)
    [Fintype (FirstStrip lam μ r)] :
    borderStripChar lam μ (r :: α) = ∑ κ : FirstStrip lam μ r,
      (-1 : ℤ) ^ cellsHeight (κ.1.cells \ μ.cells) * borderStripChar lam κ.1 α := by
  classical
  let :=Fintype.ofFinite (BorderStripChain lam μ (r :: α))
  let :=fun κ : FirstStrip lam μ r => Fintype.ofFinite (BorderStripChain lam κ.1 α)
  rw [borderStripChar_eq_sum_chain]
  simp_rw [borderStripChar_eq_sum_chain lam _ α, Finset.mul_sum, ← pow_add]
  rw [← Fintype.sum_sigma (fun x : Σ κ : FirstStrip lam μ r, BorderStripChain lam κ.1 α =>
    (-1 : ℤ) ^ (cellsHeight (x.1.1.cells \ μ.cells) + x.2.height))]
  exact Fintype.sum_equiv (borderStripChainConsEquiv lam μ r α) _ _ fun c => by
    rw [height_borderStripChainConsEquiv]

open Classical in
/-- `χ^{λ/μ}(r, α) = ∑_{κ ⊢ |μ| + r} [κ/μ a border strip] (-1)^{ht(κ/μ)} χ^{λ/κ}(α)`. -/
theorem borderStripChar_cons_eq_sum_partition (lam μ : YoungDiagram) (r : ℕ) (α : List ℕ)
    {n : ℕ} (hn : μ.cells.card + r = n) :
    borderStripChar lam μ (r :: α) = ∑ κ : n.Partition,
      (if IsBorderStrip (youngDiagramOf κ) μ then
        (-1 : ℤ) ^ cellsHeight ((youngDiagramOf κ).cells \ μ.cells) else 0) *
        borderStripChar lam (youngDiagramOf κ) α := by
  classical
  let :=Fintype.ofFinite (FirstStrip lam μ r)
  have hbij := bijOn_youngDiagramOf n
  rw [borderStripChar_cons]
  symm
  refine Finset.sum_bij_ne_zero
    (fun κ _ hκ => ⟨youngDiagramOf κ, ?_, ?_, ?_⟩) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · exact le_of_borderStripChar_ne_zero (right_ne_zero_of_mul hκ)
  · by_contra hbs
    exact hκ (by rw [if_neg hbs, zero_mul])
  · have hbs : IsBorderStrip (youngDiagramOf κ) μ := by
      by_contra hbs
      exact hκ (by rw [if_neg hbs, zero_mul])
    have hc : (youngDiagramOf κ).cells.card = n := hbij.mapsTo (Set.mem_univ κ)
    have := Finset.card_sdiff_add_card_eq_card (YoungDiagram.cells_subset_iff.2 hbs.1)
    omega
  · intro κ₁ _ _ κ₂ _ _ h
    exact hbij.injOn (Set.mem_univ _) (Set.mem_univ _) (congrArg Subtype.val h)
  · intro κ _ hg
    have hc : κ.1.cells.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (YoungDiagram.cells_subset_iff.2 κ.2.2.1.1)
      omega
    obtain ⟨κp, -, hκp⟩ := hbij.surjOn hc
    exact ⟨κp, Finset.mem_univ _, by rw [hκp, if_pos κ.2.2.1]; exact hg, Subtype.ext hκp⟩
  · intro κ _ hκ
    have hbs : IsBorderStrip (youngDiagramOf κ) μ := by
      by_contra hbs
      exact hκ (by rw [if_neg hbs, zero_mul])
    change _ = (-1) ^ cellsHeight ((youngDiagramOf κ).cells \ μ.cells) *
      borderStripChar lam (youngDiagramOf κ) α
    rw [if_pos hbs]

end BorderStripCharCons

end EnumerativeCombinatorics
