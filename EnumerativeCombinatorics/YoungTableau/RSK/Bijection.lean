/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.RSK.TwoLineArray
public import EnumerativeCombinatorics.YoungTableau.RowList
public import EnumerativeCombinatorics.YoungTableau.RSK.SemistandardPair
public import EnumerativeCombinatorics.YoungTableau.RSK.ReverseBumping
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.ExponentialCoeff

/-!
# The RSK bijection (Theorem 7.11.5) and RSK on permutations

Section 7.11 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 319-321.
RSK sends every `ℕ`-matrix `A` of finite support to a pair `(P, Q)` of semistandard Young
tableaux of the same shape, and every such pair comes from exactly one `A`
(`EnumerativeCombinatorics.rsk_bijective`). Restricted to permutation matrices, RSK is a
bijection onto pairs of standard Young tableaux of the same shape
(`EnumerativeCombinatorics.rsk_permNatMatrix`). This file proves the two halves those rest on.

## Main results

* `rskList_inj`: RSK is injective on lexicographically sorted
  two-line arrays.
* `exists_rskList_eq`: every pair `(P, Q)` of semistandard
  tableaux of the same shape is the RSK image of a lexicographically sorted two-line array.

## Implementation notes

Injectivity is proved by induction on the length of the array: the last column `(i, j)` of a
sorted array has `i` the largest entry of `Q`, and the cell it adds is the rightmost occurrence
of `i` in `Q`, so it is determined by `Q`; row insertion is injective once the added cell is
known. Surjectivity is proved by induction on the number of cells: the rightmost occurrence of
the largest entry `m` of `Q` is a corner, reverse bumping it out of `P` gives `P'` and `k`, and
the column `(m, k)` is appended to the array of `(P', Q')`, `Q'` being `Q` without that corner.

## References

* [Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

/-! ### Row lists -/

/-- On row lists without empty rows, appending `y` at the end of row `r` is injective. -/
theorem appendAtRow_injective {l l' : List (List ℕ)} {r y : ℕ} (hl : ∀ a ∈ l, a ≠ [])
    (hl' : ∀ a ∈ l', a ≠ []) (h : appendAtRow l r y = appendAtRow l' r y) : l = l' := by
  induction l generalizing l' r with
  | nil =>
    cases l' with
    | nil => rfl
    | cons a rs =>
      exfalso
      cases r with
      | zero =>
        simp only [appendAtRow, List.cons.injEq] at h
        exact hl' a List.mem_cons_self (by simpa using h.1)
      | succ n =>
        simp only [appendAtRow, List.cons.injEq] at h
        exact appendAtRow_ne_nil rs n y h.2.symm
  | cons a rs ih =>
    cases l' with
    | nil =>
      exfalso
      cases r with
      | zero =>
        simp only [appendAtRow, List.cons.injEq] at h
        exact hl a List.mem_cons_self (by simpa using h.1)
      | succ n =>
        simp only [appendAtRow, List.cons.injEq] at h
        exact appendAtRow_ne_nil rs n y h.2
    | cons a' rs' =>
      cases r with
      | zero =>
        simp only [appendAtRow, List.cons.injEq, List.append_cancel_right_eq] at h
        rw [h.1, h.2]
      | succ n =>
        simp only [appendAtRow, List.cons.injEq] at h
        rw [h.1, ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
          (fun b hb => hl' b (List.mem_cons_of_mem _ hb)) h.2]

/-- The row list of a tableau has no empty row. -/
theorem ssytRows_ne_nil {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    ∀ a ∈ ssytRows T, a ≠ [] := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ha
  have := μ.pos_of_mem_rowLens _ (List.getElem_mem hi)
  simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
  omega

/-- Two tableaux with the same row list have the same shape and the same entries. -/
theorem shape_eq_and_apply_eq_of_ssytRows_eq {μ ν : YoungDiagram} (T : SemistandardYoungTableau μ)
    (T' : SemistandardYoungTableau ν) (h : ssytRows T = ssytRows T') :
    μ = ν ∧ ∀ i j, T i j = T' i j := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp (ssytRows_injective T T' h)
  cases h'
  exact ⟨rfl, fun _ _ => rfl⟩

/-- In a semistandard tableau, two cells of one column carrying the same entry are equal. -/
theorem eq_of_entry_eq_of_snd_eq {μ : YoungDiagram} (Q : SemistandardYoungTableau μ)
    {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ) (h₂ : c.2 = d.2) (hQ : Q c.1 c.2 = Q d.1 d.2) :
    c = d := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := d
  simp only at h₂ hQ
  subst h₂
  rcases lt_trichotomy a a' with h | rfl | h
  · exact absurd hQ (Q.col_strict h hd).ne
  · rfl
  · exact absurd hQ (Q.col_strict h hc).ne'

end

section

/-- The restriction of a tableau of shape `λ` to a shape `μ ⊆ λ`. -/
def ssytRestrict {lam mu : YoungDiagram} (T : SemistandardYoungTableau lam) (h : mu ≤ lam) :
    SemistandardYoungTableau mu where
  entry i j := if (i, j) ∈ mu then T i j else 0
  row_weak' {i j₁ j₂} hj hc := by
    rw [if_pos (mu.up_left_mem le_rfl hj.le hc), if_pos hc]
    exact T.row_weak hj (h hc)
  col_strict' {i₁ i₂ j} hi hc := by
    rw [if_pos (mu.up_left_mem hi.le le_rfl hc), if_pos hc]
    exact T.col_strict hi (h hc)
  zeros' hc := if_neg hc

/-- The entries of `ssytRestrict T h` are those of `T` on `μ` and `0` elsewhere. -/
theorem ssytRestrict_apply {lam mu : YoungDiagram} (T : SemistandardYoungTableau lam)
    (h : mu ≤ lam) (i j : ℕ) : ssytRestrict T h i j = if (i, j) ∈ mu then T i j else 0 :=
  rfl

end

section

/-! ### The last step of RSK -/

/-- `exists_rskList_eq_ssytRows` for an array `u ++ [x]`, with the tableaux of `u` and the
last insertion step made explicit. -/
theorem exists_rskList_concat (u : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (hw : (u ++ [x]).Pairwise (fun p q => toLex p ≤ toLex q)) :
    ∃ (μ₀ : YoungDiagram) (P₀ Q₀ : SemistandardYoungTableau μ₀) (μ : YoungDiagram)
      (P Q : SemistandardYoungTableau μ),
      rskList u = (ssytRows P₀, ssytRows Q₀) ∧ rskList (u ++ [x]) = (ssytRows P, ssytRows Q) ∧
      rowInsert (ssytRows P₀) x.2 = ssytRows P ∧
      appendAtRow (ssytRows Q₀) (newCell (ssytRows P₀) x.2).1 x.1 = ssytRows Q ∧
      newCell (ssytRows P₀) x.2 ∈ μ ∧
      Q (newCell (ssytRows P₀) x.2).1 (newCell (ssytRows P₀) x.2).2 = x.1 ∧
      (∀ d ∈ μ, Q d.1 d.2 ≤ x.1) ∧
      ∀ d ∈ μ, Q d.1 d.2 = x.1 → d.2 ≤ (newCell (ssytRows P₀) x.2).2 := by
  obtain ⟨μ₀, P₀, Q₀, -, hu, -⟩ :=
    exists_rskList_eq_ssytRows u (hw.sublist (List.sublist_append_left u [x]))
  obtain ⟨μ, P, Q, -, h, hlast⟩ := exists_rskList_eq_ssytRows _ hw
  have hl := hlast (by simp)
  simp only [List.dropLast_concat, List.getLast_concat, hu] at hl
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (h.symm.trans (rskList_append_singleton u x)).symm
  rw [hu] at h₁ h₂
  exact ⟨μ₀, P₀, Q₀, μ, P, Q, hu, h, h₁, h₂, hl⟩

/-! ### Injectivity -/

/-- RSK is injective on lexicographically sorted two-line arrays (p. 320). -/
theorem rskList_inj {w₁ w₂ : List (ℕ × ℕ)} (h₁ : w₁.Pairwise (fun p q => toLex p ≤ toLex q))
    (h₂ : w₂.Pairwise (fun p q => toLex p ≤ toLex q)) (h : rskList w₁ = rskList w₂) :
    w₁ = w₂ := by
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil =>
    rcases w₂.eq_nil_or_concat' with rfl | ⟨u, x, rfl⟩
    · rfl
    · rw [rskList_nil, rskList_append_singleton] at h
      exact absurd (congrArg Prod.snd h).symm (appendAtRow_ne_nil _ _ _)
  | append_singleton u₁ x₁ ih =>
    rcases w₂.eq_nil_or_concat' with rfl | ⟨u₂, x₂, rfl⟩
    · rw [rskList_nil, rskList_append_singleton] at h
      exact absurd (congrArg Prod.snd h) (appendAtRow_ne_nil _ _ _)
    obtain ⟨μ₁, P₁, Q₁, μ, P, Q, hu₁, hw₁, hP₁, hQ₁, hc₁, hQc₁, hmax₁, hcol₁⟩ :=
      exists_rskList_concat u₁ x₁ h₁
    obtain ⟨μ₂, P₂, Q₂, μ', P', Q', hu₂, hw₂, hP₂, hQ₂, hc₂, hQc₂, hmax₂, hcol₂⟩ :=
      exists_rskList_concat u₂ x₂ h₂
    rw [hw₁, hw₂, Prod.mk.injEq] at h
    obtain ⟨rfl, hQQ⟩ := shape_eq_and_apply_eq_of_ssytRows_eq Q Q' h.2
    have htop : x₁.1 = x₂.1 := by
      refine le_antisymm ?_ ?_
      · have := hmax₂ _ hc₁
        rwa [← hQQ, hQc₁] at this
      · have := hmax₁ _ hc₂
        rwa [hQQ, hQc₂] at this
    have hc : newCell (ssytRows P₁) x₁.2 = newCell (ssytRows P₂) x₂.2 := by
      refine eq_of_entry_eq_of_snd_eq Q hc₁ hc₂ (le_antisymm ?_ ?_) ?_
      · exact hcol₂ _ hc₁ (by rw [← hQQ, hQc₁, htop])
      · exact hcol₁ _ hc₂ (by rw [hQQ, hQc₂, htop])
      · rw [hQc₁, hQQ, hQc₂, htop]
    obtain ⟨hP, hx⟩ := Prod.mk.inj
      (rowInsert_injective_of_newCell_eq P₁ P₂ x₁.2 x₂.2 (by rw [hP₁, hP₂, h.1]) hc)
    have hQ : ssytRows Q₁ = ssytRows Q₂ := by
      refine appendAtRow_injective (ssytRows_ne_nil Q₁) (ssytRows_ne_nil Q₂)
        (r := (newCell (ssytRows P₁) x₁.2).1) (y := x₁.1) ?_
      rw [hQ₁, hc, htop, hQ₂, h.2]
    have hu := ih (h₁.sublist (List.sublist_append_left _ _))
      (h₂.sublist (List.sublist_append_left _ _)) (by rw [hu₁, hu₂, hP, hQ])
    rw [hu, Prod.ext htop hx]

/-! ### Surjectivity -/

/-- The rightmost occurrence `(r, s)` of the largest entry `m` of a semistandard tableau is a
corner. -/
theorem notMem_of_rightmost_max {μ : YoungDiagram} (Q : SemistandardYoungTableau μ)
    {r s m : ℕ} (hm : Q r s = m) (hmax : ∀ c ∈ μ, Q c.1 c.2 ≤ m)
    (hs : ∀ c ∈ μ, Q c.1 c.2 = m → c.2 ≤ s) : (r, s + 1) ∉ μ ∧ (r + 1, s) ∉ μ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hs _ h (le_antisymm (hmax _ h) (hm ▸ Q.row_weak (Nat.lt_succ_self s) h))
    simp at this
  · have h' := Q.col_strict (lt_add_one r) h
    have := hmax _ h
    simp only at h' this
    omega

/-- Writing `Q r s` back into the row `r` of `Q` restricted to `μ₀ = μ \ {(r, s)}` recovers `Q`. -/
theorem appendAtRow_ssytRows_restrictTab {μ μ₀ : YoungDiagram} (Q : SemistandardYoungTableau μ)
    (hsub : ∀ c ∈ μ₀, c ∈ μ) {r s : ℕ} (hnot : (r, s) ∉ μ₀)
    (hcells : μ.cells = insert (r, s) μ₀.cells) :
    appendAtRow (ssytRows (ssytRestrict Q hsub)) r (Q r s) = ssytRows Q := by
  rw [appendAtRow_ssytRows (ssytRestrict Q hsub) hnot hcells (Q r s), ssytRows]
  congr 1
  funext i l
  congr 1
  funext b
  rw [ssytRestrict_apply]
  split_ifs with hb hb'
  · rw [Prod.mk.injEq] at hb
    rw [hb.1, hb.2]
  · rfl
  · have : (i, b) ∉ μ := by
      rw [← YoungDiagram.mem_cells, hcells, Finset.mem_insert, not_or]
      exact ⟨hb, hb'⟩
    exact (Q.zeros this).symm

/-- If the rightmost largest entry `m` of `Q` sits in the cell `(r, s)` added by inserting `k`,
then every column of a sorted array with RSK image `(P₀, Q|_{μ₀})` comes before `(m, k)` in
lexicographic order (p. 320). -/
theorem toLex_le_of_rskList_eq_restrictTab {μ μ₀ : YoungDiagram}
    {P₀ : SemistandardYoungTableau μ₀} {Q : SemistandardYoungTableau μ} (hsub : ∀ c ∈ μ₀, c ∈ μ)
    {w : List (ℕ × ℕ)} (hw : w.Pairwise (fun p q => toLex p ≤ toLex q))
    (hrsk : rskList w = (ssytRows P₀, ssytRows (ssytRestrict Q hsub))) {r s k m : ℕ}
    (hrs : (r, s) ∈ μ) (hm : Q r s = m) (hnot : (r, s) ∉ μ₀)
    (hnew : newCell (ssytRows P₀) k = (r, s)) (hmax : ∀ c ∈ μ, Q c.1 c.2 ≤ m)
    (hs : ∀ c ∈ μ, Q c.1 c.2 = m → c.2 ≤ s) : ∀ a ∈ w, toLex a ≤ toLex (m, k) := by
  rcases w.eq_nil_or_concat' with rfl | ⟨u, x', rfl⟩
  · simp
  obtain ⟨μ₁, P₁, Q₁, μ', P', Q', -, hux, hP, -, hc, hQc, -, -⟩ := exists_rskList_concat u x' hw
  rw [hux, Prod.mk.injEq] at hrsk
  obtain ⟨rfl, hQQ⟩ := shape_eq_and_apply_eq_of_ssytRows_eq Q' (ssytRestrict Q hsub) hrsk.2
  have hcμ := hsub _ hc
  have hQc' : Q (newCell (ssytRows P₁) x'.2).1 (newCell (ssytRows P₁) x'.2).2 = x'.1 := by
    rw [← hQc, hQQ, ssytRestrict_apply, if_pos hc]
  have hlast : toLex x' ≤ toLex (m, k) := by
    rw [Prod.Lex.le_iff]
    simp only [ofLex_toLex]
    have hle : x'.1 ≤ m := hQc' ▸ hmax _ hcμ
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      by_contra hkx
      rw [not_le] at hkx
      have h₁ := newCell_rowInsert_snd_le P₁ hkx
      rw [hP, hrsk.1, hnew] at h₁
      have h₂ := hs _ hcμ (by rw [hQc', heq])
      have := eq_of_entry_eq_of_snd_eq Q hcμ hrs (le_antisymm h₂ h₁) (by rw [hQc', heq, hm])
      exact hnot (this ▸ hc)
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact le_trans ((List.pairwise_append.mp hw).2.2 a ha x' List.mem_cons_self) hlast
  · exact List.mem_singleton.mp ha ▸ hlast

/-- Every pair `(P, Q)` of semistandard tableaux of the same shape `μ` with `n` cells is the RSK
image of a lexicographically sorted two-line array. -/
theorem exists_rskList_eq (n : ℕ) :
    ∀ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ), μ.cells.card = n →
      ∃ w : List (ℕ × ℕ), w.Pairwise (fun p q => toLex p ≤ toLex q) ∧
        rskList w = (ssytRows P, ssytRows Q) := by
  induction n with
  | zero =>
    intro μ P Q hμ
    refine ⟨[], List.Pairwise.nil, ?_⟩
    have h00 : (0, 0) ∉ μ := fun h => by
      rw [← YoungDiagram.mem_cells, Finset.card_eq_zero.mp hμ] at h
      simp at h
    have hcol : μ.colLen 0 = 0 := by
      by_contra hne
      exact h00 (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
    have hrows : μ.rowLens = [] := List.eq_nil_of_length_eq_zero
      (YoungDiagram.length_rowLens.trans hcol)
    simp [rskList_nil, ssytRows, hrows]
  | succ n ih =>
    intro μ P Q hμ
    obtain ⟨c₀, hc₀, hmax⟩ :=
      μ.cells.exists_max_image (fun c => Q c.1 c.2) (Finset.card_pos.mp (by omega))
    obtain ⟨⟨r, s⟩, hrs, hs⟩ := (μ.cells.filter fun c => Q c.1 c.2 = Q c₀.1 c₀.2).exists_max_image
      Prod.snd ⟨c₀, by simp [hc₀]⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hrs hs hmax
    set m := Q c₀.1 c₀.2
    have hs' : ∀ c ∈ μ, Q c.1 c.2 = m → c.2 ≤ s := fun c hc he => hs c ⟨hc, he⟩
    obtain ⟨h₁, h₂⟩ := notMem_of_rightmost_max Q hrs.2 hmax hs'
    obtain ⟨μ₀, P₀, k, hins, hnew⟩ := exists_rowInsert_eq_of_corner P hrs.1 h₁ h₂
    obtain ⟨hnot, hcells⟩ := rowInsert_shape P₀ P k hins
    rw [hnew] at hnot hcells
    have hsub : ∀ c ∈ μ₀, c ∈ μ := fun c hc => by
      rw [← YoungDiagram.mem_cells, hcells]
      exact Finset.mem_insert_of_mem hc
    have hcard : μ₀.cells.card = n := by
      rw [hcells, Finset.card_insert_of_notMem hnot] at hμ
      omega
    obtain ⟨w', hw', hrsk'⟩ := ih μ₀ P₀ (ssytRestrict Q hsub) hcard
    have hle := toLex_le_of_rskList_eq_restrictTab hsub hw' hrsk' hrs.1 hrs.2 hnot hnew hmax hs'
    refine ⟨w' ++ [(m, k)], ?_, ?_⟩
    · rw [List.pairwise_append]
      exact ⟨hw', List.pairwise_singleton _ _, fun a ha b hb => List.mem_singleton.mp hb ▸ hle a ha⟩
    · rw [rskList_append_singleton, hrsk']
      simp only
      rw [hnew, hins, ← hrs.2, appendAtRow_ssytRows_restrictTab Q hsub hnot hcells]

/-! ### Permutation matrices -/

/-- The value of a pushforward of an `ℕ`-matrix as a sum over its support. -/
theorem mapDomain_apply_eq (A : ℕ × ℕ →₀ ℕ) (f : ℕ × ℕ → ℕ) (i : ℕ) :
    A.mapDomain f i = ∑ p ∈ A.support, if f p = i then A p else 0 := by
  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- A sum of entries of `A` over cells mapped to `i` is at most the pushforward at `i`. -/
theorem sum_le_mapDomain (A : ℕ × ℕ →₀ ℕ) (f : ℕ × ℕ → ℕ) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ A.support) (i : ℕ) (h : ∀ p ∈ S, f p = i) : ∑ p ∈ S, A p ≤ A.mapDomain f i := by
  rw [mapDomain_apply_eq]
  calc ∑ p ∈ S, A p = ∑ p ∈ S, if f p = i then A p else 0 :=
        Finset.sum_congr rfl fun p hp => by rw [if_pos (h p hp)]
    _ ≤ _ := Finset.sum_le_sum_of_subset hS

/-- The entry `(i, w i)` of the permutation matrix of `w` is `1`. -/
theorem permNatMatrix_apply_self {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    permNatMatrix w ((i : ℕ), (w i : ℕ)) = 1 := by
  rw [permNatMatrix, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Finsupp.single_apply, if_neg]
    intro h
    exact hji (Fin.ext (congrArg Prod.fst h))
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The nonzero entries of the permutation matrix of `w` are at the positions `(i, w i)`. -/
theorem exists_eq_of_permNatMatrix_ne_zero {n : ℕ} (w : Equiv.Perm (Fin n)) {q : ℕ × ℕ}
    (h : permNatMatrix w q ≠ 0) : ∃ i : Fin n, q = ((i : ℕ), (w i : ℕ)) := by
  rw [permNatMatrix, Finsupp.finsetSum_apply] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.single_apply] at hi
  split_ifs at hi with h'
  · exact ⟨i, h'.symm⟩
  · exact absurd rfl hi

/-- A permutation is determined by its permutation matrix. -/
theorem permNatMatrix_injective {n : ℕ} :
    Function.Injective (permNatMatrix : Equiv.Perm (Fin n) → ℕ × ℕ →₀ ℕ) := by
  intro w₁ w₂ h
  refine Equiv.ext fun i => Fin.ext ?_
  have h₁ : permNatMatrix w₂ ((i : ℕ), (w₁ i : ℕ)) ≠ 0 := by
    rw [← h, permNatMatrix_apply_self]
    exact one_ne_zero
  obtain ⟨j, hj⟩ := exists_eq_of_permNatMatrix_ne_zero w₂ h₁
  rw [Prod.mk.injEq] at hj
  obtain rfl : i = j := Fin.ext hj.1
  exact hj.2

/-- The row sums of a permutation matrix are all `1` on `[n]`. -/
theorem rowSums_permNatMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rowSums (permNatMatrix w) = onesExp n := by
  rw [rowSums, permNatMatrix, Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single]
  exact Fin.sum_univ_eq_sum_range (fun i => Finsupp.single i 1) n

/-- The column sums of a permutation matrix are all `1` on `[n]`. -/
theorem colSums_permNatMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) :
    colSums (permNatMatrix w) = onesExp n := by
  rw [colSums, permNatMatrix, Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single]
  rw [onesExp, ← Fin.sum_univ_eq_sum_range (fun i => Finsupp.single i 1) n]
  exact Equiv.sum_comp w (fun j => Finsupp.single (j : ℕ) 1)

/-- The two-line array of the permutation matrix of `w ∈ 𝔖_n` has `n` columns. -/
theorem length_twoLineArray_permNatMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (twoLineArray (permNatMatrix w)).length = n := by
  rw [twoLineArray, List.length_map, Multiset.length_sort, Multiset.card_map,
    Finsupp.card_toMultiset, permNatMatrix,
    ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

/-- If `A` pushes forward to `x_1 ⋯ x_n` along `f`, its nonzero entries are `1` and are sent
below `n`. -/
theorem eq_one_and_lt_of_mapDomain_eq_onesExp {n : ℕ} {A : ℕ × ℕ →₀ ℕ} {f : ℕ × ℕ → ℕ}
    (hf : A.mapDomain f = onesExp n) {p : ℕ × ℕ} (hp : p ∈ A.support) : A p = 1 ∧ f p < n := by
  have h₁ := sum_le_mapDomain A f {p} (by simpa using hp) (f p) (by simp)
  rw [Finset.sum_singleton, hf, onesExp_apply] at h₁
  have h₀ : A p ≠ 0 := Finsupp.mem_support_iff.mp hp
  split_ifs at h₁ with h
  · exact ⟨by omega, h⟩
  · omega

/-- If `A` pushes forward to `x_1 ⋯ x_n` along `f`, then `f` is injective on the support of `A`. -/
theorem eq_of_mapDomain_eq_onesExp {n : ℕ} {A : ℕ × ℕ →₀ ℕ} {f : ℕ × ℕ → ℕ}
    (hf : A.mapDomain f = onesExp n) {p q : ℕ × ℕ} (hp : p ∈ A.support) (hq : q ∈ A.support)
    (hpq : f p = f q) : p = q := by
  by_contra hne
  have h₁ := sum_le_mapDomain A f {p, q} (by grind) (f p) (by grind)
  rw [Finset.sum_pair hne, hf, onesExp_apply, (eq_one_and_lt_of_mapDomain_eq_onesExp hf hp).1,
    (eq_one_and_lt_of_mapDomain_eq_onesExp hf hq).1] at h₁
  split_ifs at h₁ <;> omega

/-- An `ℕ`-matrix whose row and column sums are all `1` on `[n]` (and `0` elsewhere) is the
permutation matrix of some `w ∈ 𝔖_n`. -/
theorem exists_permNatMatrix_eq (n : ℕ) (A : ℕ × ℕ →₀ ℕ) (hr : rowSums A = onesExp n)
    (hc : colSums A = onesExp n) : ∃ w : Equiv.Perm (Fin n), permNatMatrix w = A := by
  have hex : ∀ i : Fin n, ∃ p ∈ A.support, p.1 = i := by
    intro i
    by_contra hno
    simp only [not_exists, not_and] at hno
    have h₁ : rowSums A i = onesExp n i := by rw [hr]
    rw [rowSums, mapDomain_apply_eq, Finset.sum_eq_zero (fun p hp => if_neg (hno p hp)),
      onesExp_apply, if_pos i.2] at h₁
    exact zero_ne_one h₁
  choose p hp hp₁ using hex
  let g : Fin n → Fin n := fun i => ⟨(p i).2, (eq_one_and_lt_of_mapDomain_eq_onesExp hc (hp i)).2⟩
  have hg : Function.Injective g := fun i j hij => Fin.ext <| by
    rw [← hp₁ i, ← hp₁ j, eq_of_mapDomain_eq_onesExp hc (hp i) (hp j) (congrArg Fin.val hij)]
  set w := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  refine ⟨w, ?_⟩
  ext q
  by_cases hq : q ∈ A.support
  · let i : Fin n := ⟨q.1, (eq_one_and_lt_of_mapDomain_eq_onesExp hr hq).2⟩
    have hqi : q = p i := eq_of_mapDomain_eq_onesExp hr hq (hp i) (hp₁ i).symm
    have h₂ : q.2 = (p i).2 := congrArg Prod.snd hqi
    have hq' : q = ((i : ℕ), (w i : ℕ)) := Prod.ext rfl h₂
    rw [hq', permNatMatrix_apply_self, ← hq', (eq_one_and_lt_of_mapDomain_eq_onesExp hr hq).1]
  · rw [Finsupp.notMem_support_iff.mp hq]
    by_contra hne
    obtain ⟨i, hi⟩ := exists_eq_of_permNatMatrix_ne_zero _ hne
    exact hq (hi.trans (Prod.ext (hp₁ i).symm rfl) ▸ hp i)

end

end EnumerativeCombinatorics
