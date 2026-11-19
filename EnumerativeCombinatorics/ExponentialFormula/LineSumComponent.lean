/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.ExponentialFormula.ExponentialStructure

/-!
# Components of matrices with equal line sums

The elementary facts about the components of a matrix in `𝓜(n, r)` (Stanley, *Enumerative
Combinatorics* Vol. 2, p. 51): `#𝓜(n, r) = H_n(r)`, the one-element components, the
characterization of components by vanishing blocks, intersections and complements of components,
and the statement that the irreducible components of `A` form a `2`-partition of `[n]`.

## Implementation notes

The vanishing of `A` on `S × Tᶜ` and on `Sᶜ × T` for a component `(S, T)` of `A ∈ 𝓜(n, r)`
(`IsLineSumComponent.forall_eq_zero`) holds for every `r`; it is the half of
`isLineSumComponent_iff_forall_eq_zero` from which the other facts follow.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n r : ℕ}

/-- A matrix lies in `𝓜(n, r)` if and only if it is a magic square of line sum `r`: its entries
are automatically at most `r`. -/
theorem mem_lineSumMatrices {A : Matrix (Fin n) (Fin n) ℕ} :
    A ∈ lineSumMatrices n r ↔ IsMagicSquare r A := by
  classical
  unfold lineSumMatrices
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => ?_
  rw [mem_range, Nat.lt_succ_iff, ← h.1 i]
  exact single_le_sum (f := fun j => A i j) (fun _ _ => Nat.zero_le _) (mem_univ j)

/-- The number of elements of `𝓜(n, r)` is `H_n(r)` (p. 51). -/
@[enumerative_combinatorics "lem_5_5_p51_card_line_sum"]
theorem card_lineSumMatrices (n r : ℕ) : #(lineSumMatrices n r) = magicCount n r := by
  rw [← Set.ncard_coe_finset, magicCount]
  congr 1
  ext A
  exact mem_lineSumMatrices

/-- `({i}, {j})` is a component of `A` for the line sum `r` if and only if `A i j = r` (p. 51). -/
@[enumerative_combinatorics "lem_5_5_p51_one_component"]
theorem isLineSumComponent_singleton_iff (A : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    IsLineSumComponent r A {i} {j} ↔ A i j = r := by
  simp [IsLineSumComponent]

/-- If `A i j = r`, then `({i}, {j})` is an irreducible component of `A` (p. 51). -/
@[enumerative_combinatorics "lem_5_5_p51_one_component_irreducible"]
theorem isIrreducibleComponent_singleton {A : Matrix (Fin n) (Fin n) ℕ} {i j : Fin n}
    (h : A i j = r) : IsIrreducibleComponent r A {i} {j} :=
  ⟨(isLineSumComponent_singleton_iff A i j).mpr h, fun _ _ h' hS hT =>
    ⟨h'.1.subset_singleton_iff.mp hS, h'.2.1.subset_singleton_iff.mp hT⟩⟩

/-- If the sum of a function `f : Fin n → ℕ` over `T` is its total sum, then `f` vanishes
off `T`. -/
private lemma eq_zero_of_sum_eq_sum {T : Finset (Fin n)} {f : Fin n → ℕ}
    (h : ∑ j ∈ T, f j = ∑ j, f j) {j : Fin n} (hj : j ∉ T) : f j = 0 := by
  have h3 : ∑ j ∈ Tᶜ, f j = 0 := by
    have := sum_add_sum_compl T f
    omega
  exact (sum_eq_zero_iff.mp h3) j (mem_compl.mpr hj)

/-- A component `(S, T)` of `A ∈ 𝓜(n, r)` has `A` vanishing on `S × Tᶜ` and on `Sᶜ × T`. -/
theorem IsLineSumComponent.forall_eq_zero {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ lineSumMatrices n r) {S T : Finset (Fin n)} (h : IsLineSumComponent r A S T) :
    (∀ i ∈ S, ∀ j ∉ T, A i j = 0) ∧ ∀ i ∉ S, ∀ j ∈ T, A i j = 0 := by
  have hM := mem_lineSumMatrices.mp hA
  obtain ⟨-, -, -, hrow, hcol⟩ := h
  refine ⟨fun i hi j hj => ?_, fun i hi j hj => ?_⟩
  · exact eq_zero_of_sum_eq_sum ((hrow i hi).trans (hM.1 i).symm) hj
  · exact eq_zero_of_sum_eq_sum (f := fun i => A i j) ((hcol j hj).trans (hM.2 j).symm) hi

/-- For `r ≥ 1`, `A ∈ 𝓜(n, r)` and nonempty `S, T`, the pair `(S, T)` is a component of `A` if
and only if `A` vanishes on `S × Tᶜ` and on `Sᶜ × T` (p. 51). -/
@[enumerative_combinatorics "lem_5_5_p51_component_iff_vanish"]
theorem isLineSumComponent_iff_forall_eq_zero (hr : 0 < r) {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ lineSumMatrices n r) {S T : Finset (Fin n)} (hS : S.Nonempty) (hT : T.Nonempty) :
    IsLineSumComponent r A S T ↔
      (∀ i ∈ S, ∀ j ∉ T, A i j = 0) ∧ ∀ i ∉ S, ∀ j ∈ T, A i j = 0 := by
  refine ⟨fun h => h.forall_eq_zero hA, ?_⟩
  rintro ⟨h1, h2⟩
  have hM := mem_lineSumMatrices.mp hA
  have hrow : ∀ i ∈ S, ∑ j ∈ T, A i j = r := fun i hi =>
    (sum_subset (subset_univ T) fun j _ hj => h1 i hi j hj).trans (hM.1 i)
  have hcol : ∀ j ∈ T, ∑ i ∈ S, A i j = r := fun j hj =>
    (sum_subset (subset_univ S) fun i _ hi => h2 i hi j hj).trans (hM.2 j)
  refine ⟨hS, hT, ?_, hrow, hcol⟩
  have e1 : ∑ i ∈ S, ∑ j ∈ T, A i j = #S * r := by
    rw [sum_congr rfl hrow, sum_const, smul_eq_mul]
  have e2 : ∑ j ∈ T, ∑ i ∈ S, A i j = #T * r := by
    rw [sum_congr rfl hcol, sum_const, smul_eq_mul]
  exact Nat.eq_of_mul_eq_mul_right hr (e1.symm.trans (sum_comm.trans e2))

/-- A function with nonzero total sum, vanishing off both `T` and `T'`, forces `T ∩ T'` to be
nonempty. -/
theorem inter_nonempty_of_sum_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T T' : Finset ι} {f : ι → ℕ} (hf : ∑ j, f j ≠ 0) (h : ∀ j ∉ T, f j = 0)
    (h' : ∀ j ∉ T', f j = 0) : (T ∩ T').Nonempty := by
  by_contra hne
  refine hf (sum_eq_zero fun j _ => ?_)
  by_cases hj : j ∈ T
  · exact h' j fun hj' => hne ⟨j, mem_inter.mpr ⟨hj, hj'⟩⟩
  · exact h j hj

/-- For `r ≥ 1` and `A ∈ 𝓜(n, r)`, two components `(S, T)` and `(S', T')` of `A` satisfy
`S ∩ S' ≠ ∅` if and only if `T ∩ T' ≠ ∅` (p. 51). -/
@[enumerative_combinatorics "lem_5_5_p51_component_meet"]
theorem IsLineSumComponent.inter_nonempty_iff (hr : 0 < r) {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ lineSumMatrices n r) {S T S' T' : Finset (Fin n)}
    (h : IsLineSumComponent r A S T) (h' : IsLineSumComponent r A S' T') :
    (S ∩ S').Nonempty ↔ (T ∩ T').Nonempty := by
  have z := h.forall_eq_zero hA
  have z' := h'.forall_eq_zero hA
  have hM := mem_lineSumMatrices.mp hA
  refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
  · rw [mem_inter] at hi
    exact inter_nonempty_of_sum_ne_zero (hM.1 i ▸ hr.ne') (z.1 i hi.1) (z'.1 i hi.2)
  · rw [mem_inter] at hj
    exact inter_nonempty_of_sum_ne_zero (f := fun i => A i j) (hM.2 j ▸ hr.ne')
      (fun i hi => z.2 i hi j hj.1) (fun i hi => z'.2 i hi j hj.2)

/-- For `r ≥ 1` and `A ∈ 𝓜(n, r)`, if `(S, T)` and `(S', T')` are components of `A` with
`S ∩ S' ≠ ∅`, then `(S ∩ S', T ∩ T')` is a component of `A` (p. 51). -/
@[enumerative_combinatorics "lem_5_5_p51_component_inter"]
theorem IsLineSumComponent.inter (hr : 0 < r) {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ lineSumMatrices n r) {S T S' T' : Finset (Fin n)}
    (h : IsLineSumComponent r A S T) (h' : IsLineSumComponent r A S' T')
    (hSS' : (S ∩ S').Nonempty) : IsLineSumComponent r A (S ∩ S') (T ∩ T') := by
  have hTT' := (h.inter_nonempty_iff hr hA h').mp hSS'
  rw [isLineSumComponent_iff_forall_eq_zero hr hA hSS' hTT']
  have z := h.forall_eq_zero hA
  have z' := h'.forall_eq_zero hA
  refine ⟨fun i hi j hj => ?_, fun i hi j hj => ?_⟩
  · rw [mem_inter] at hi hj
    by_cases hjT : j ∈ T
    · exact z'.1 i hi.2 j fun hjT' => hj ⟨hjT, hjT'⟩
    · exact z.1 i hi.1 j hjT
  · rw [mem_inter] at hi hj
    by_cases hiS : i ∈ S
    · exact z'.2 i (fun hiS' => hi ⟨hiS, hiS'⟩) j hj.2
    · exact z.2 i hiS j hj.1

/-- For `r ≥ 1` and `A ∈ 𝓜(n, r)`, if `(S, T)` is a component of `A` with `S ≠ [n]`, then
`([n] \ S, [n] \ T)` is a component of `A` (p. 51). -/
@[enumerative_combinatorics "lem_5_5_p51_component_compl"]
theorem IsLineSumComponent.compl (hr : 0 < r) {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ lineSumMatrices n r) {S T : Finset (Fin n)} (h : IsLineSumComponent r A S T)
    (hS : S ≠ univ) : IsLineSumComponent r A Sᶜ Tᶜ := by
  have hSc : Sᶜ.Nonempty := by simpa [nonempty_iff_ne_empty] using hS
  have hTc : Tᶜ.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hc
    exact hS (eq_univ_of_card S (h.2.2.1.trans (by rw [hc, card_univ])))
  rw [isLineSumComponent_iff_forall_eq_zero hr hA hSc hTc]
  obtain ⟨z1, z2⟩ := h.forall_eq_zero hA
  exact ⟨fun i hi j hj => z2 i (mem_compl.mp hi) j (by simpa using hj),
    fun i hi j hj => z1 i (by simpa using hi) j (mem_compl.mp hj)⟩

/-- For `r ≥ 1` and `A ∈ 𝓜(n, r)`, two irreducible components `(S, T)` and `(S', T')` of `A`
with `S ∩ S' ≠ ∅` or `T ∩ T' ≠ ∅` are equal (p. 51). -/
@[enumerative_combinatorics "lem_5_5_p51_irreducible_eq"]
theorem IsIrreducibleComponent.eq_of_inter_nonempty (hr : 0 < r)
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ lineSumMatrices n r) {S T S' T' : Finset (Fin n)}
    (h : IsIrreducibleComponent r A S T) (h' : IsIrreducibleComponent r A S' T')
    (hmeet : (S ∩ S').Nonempty ∨ (T ∩ T').Nonempty) : S = S' ∧ T = T' := by
  have hSS' : (S ∩ S').Nonempty := hmeet.elim id (h.1.inter_nonempty_iff hr hA h'.1).mpr
  have hc := h.1.inter hr hA h'.1 hSS'
  have e1 := h.2 _ _ hc inter_subset_left inter_subset_left
  have e2 := h'.2 _ _ hc inter_subset_right inter_subset_right
  exact ⟨e1.1.symm.trans e2.1, e1.2.symm.trans e2.2⟩

/-- For `r ≥ 1`, `A ∈ 𝓜(n, r)` and `i ∈ [n]`, some irreducible component `(S, T)` of `A` has
`i ∈ S` (p. 51). -/
@[enumerative_combinatorics "lem_5_5_p51_exists_irreducible_row"]
theorem exists_isIrreducibleComponent_mem (hr : 0 < r) {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ lineSumMatrices n r) (i : Fin n) :
    ∃ S T : Finset (Fin n), IsIrreducibleComponent r A S T ∧ i ∈ S := by
  classical
  have hM := mem_lineSumMatrices.mp hA
  have huniv : IsLineSumComponent r A univ univ :=
    ⟨⟨i, mem_univ i⟩, ⟨i, mem_univ i⟩, rfl, fun i _ => hM.1 i, fun j _ => hM.2 j⟩
  obtain ⟨⟨S, T⟩, hp, hmin⟩ := (univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
      IsLineSumComponent r A p.1 p.2 ∧ i ∈ p.1).exists_min_image (fun p => #p.1)
    ⟨(univ, univ), by simp [huniv]⟩
  simp only [mem_filter, mem_univ, true_and] at hp
  refine ⟨S, T, ⟨hp.1, fun S' T' h' hS' hT' => ?_⟩, hp.2⟩
  by_cases hi : i ∈ S'
  · have hle : #S ≤ #S' := hmin (S', T') (by simp [h', hi])
    have e : S' = S := eq_of_subset_of_card_le hS' hle
    refine ⟨e, eq_of_subset_of_card_le hT' ?_⟩
    have h1 := hp.1.2.2.1
    have h2 := h'.2.2.1
    rw [e] at h2
    omega
  · exfalso
    have hS'u : S' ≠ univ := fun e => hi (e ▸ mem_univ i)
    have hc := h'.compl hr hA hS'u
    have hne : (S ∩ S'ᶜ).Nonempty := ⟨i, mem_inter.mpr ⟨hp.2, mem_compl.mpr hi⟩⟩
    have hc2 := hp.1.inter hr hA hc hne
    have hle : #S ≤ #(S ∩ S'ᶜ) :=
      hmin (S ∩ S'ᶜ, T ∩ T'ᶜ) (by simp [hc2, hp.2, hi])
    have hlt : #(S ∩ S'ᶜ) < #S := by
      refine card_lt_card ⟨inter_subset_left, fun hsub => ?_⟩
      obtain ⟨x, hx⟩ := h'.1
      exact (mem_compl.mp (mem_inter.mp (hsub (hS' hx))).2) hx
    omega

/-- Slice `0` of `{0} ×ˢ S ∪ {1} ×ˢ T` is `S`. -/
@[simp]
theorem pairSlice_union_product_zero (S T : Finset (Fin n)) :
    pairSlice ({0} ×ˢ S ∪ {1} ×ˢ T : Finset (Fin 2 × Fin n)) 0 = S := by
  ext x
  simp [pairSlice]

/-- Slice `1` of `{0} ×ˢ S ∪ {1} ×ˢ T` is `T`. -/
@[simp]
theorem pairSlice_union_product_one (S T : Finset (Fin n)) :
    pairSlice ({0} ×ˢ S ∪ {1} ×ˢ T : Finset (Fin 2 × Fin n)) 1 = T := by
  ext x
  simp [pairSlice]

/-- For `r ≥ 1` and `A ∈ 𝓜(n, r)`, the sets `{1} × S ∪ {2} × T`, `(S, T)` ranging over the
irreducible components of `A`, are the blocks of a `2`-partition of `[n]` (p. 51). -/
@[enumerative_combinatorics "lem_5_5_p51_pi_A"]
theorem exists_rPartition_parts_eq_irreducibleComponents (hr : 0 < r)
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ lineSumMatrices n r) :
    ∃ π : RPartition 2 (Fin n), π.1.parts =
      (irreducibleComponents r A).image fun p => ({0} ×ˢ p.1 ∪ {1} ×ˢ p.2 : Finset _) := by
  have key : ∀ p ∈ irreducibleComponents r A, IsIrreducibleComponent r A p.1 p.2 :=
    fun p hp => by simpa [irreducibleComponents] using hp
  have hM := mem_lineSumMatrices.mp hA
  let P : Finpartition (univ : Finset (Fin 2 × Fin n)) :=
    { parts := (irreducibleComponents r A).image
        fun p => ({0} ×ˢ p.1 ∪ {1} ×ˢ p.2 : Finset _)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        rintro _ hx _ hy hne
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
        rw [Function.onFun, disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        apply hne
        have hmeet : (p.1 ∩ q.1).Nonempty ∨ (p.2 ∩ q.2).Nonempty := by
          simp only [id, mem_union, mem_product, mem_singleton] at h1 h2
          rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨h, h2⟩ | ⟨h, h2⟩
          · exact Or.inl ⟨b, mem_inter.mpr ⟨h1, h2⟩⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact Or.inr ⟨b, mem_inter.mpr ⟨h1, h2⟩⟩
        obtain ⟨e1, e2⟩ := (key p hp).eq_of_inter_nonempty hr hA (key q hq) hmeet
        rw [Prod.ext e1 e2]
      sup_parts := by
        refine eq_univ_of_forall fun x => ?_
        rw [sup_image, mem_sup]
        obtain ⟨a, b⟩ := x
        match a with
        | 0 =>
          obtain ⟨S, T, hST, hb⟩ := exists_isIrreducibleComponent_mem hr hA b
          exact ⟨(S, T), by simpa [irreducibleComponents] using hST, by simp [hb]⟩
        | 1 =>
          have hne : ∑ i, A i b ≠ 0 := hM.2 b ▸ hr.ne'
          obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hne
          obtain ⟨S, T, hST, hiS⟩ := exists_isIrreducibleComponent_mem hr hA i
          have hbT : b ∈ T := by
            by_contra hbT
            exact hi ((hST.1.forall_eq_zero hA).1 i hiS b hbT)
          exact ⟨(S, T), by simpa [irreducibleComponents] using hST, by simp [hbT]⟩
      bot_notMem := by
        intro hbot
        obtain ⟨p, hp, hp0⟩ := mem_image.mp hbot
        obtain ⟨x, hx⟩ := (key p hp).1.1
        have : ((0 : Fin 2), x) ∈ ({0} ×ˢ p.1 ∪ {1} ×ˢ p.2 : Finset _) := by simp [hx]
        rw [hp0] at this
        simp at this }
  refine ⟨⟨P, ?_⟩, rfl⟩
  intro C hC j j'
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hC
  have hcard := (key p hp).1.2.2.1
  match j, j' with
  | 0, 0 => rfl
  | 0, 1 => rw [pairSlice_union_product_zero, pairSlice_union_product_one, hcard]
  | 1, 0 => rw [pairSlice_union_product_zero, pairSlice_union_product_one, hcard]
  | 1, 1 => rfl

end EnumerativeCombinatorics
