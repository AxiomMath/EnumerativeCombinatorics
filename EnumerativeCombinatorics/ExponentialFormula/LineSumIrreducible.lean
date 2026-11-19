/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.ExponentialFormula.LineSumComponent
public import EnumerativeCombinatorics.ExponentialFormula.RPartition
public import EnumerativeCombinatorics.ExponentialFormula.ExponentialStructureFormula
public import EnumerativeCombinatorics.PowerSeries.ExpSubst

/-!
# Irreducible decompositions of matrices with equal line sums

Proposition 5.5.8 and Corollary 5.5.9 of Stanley, *Enumerative Combinatorics* Vol. 2
(pp. 51-52): the generating function of the matrices in `𝓜(n, r)` by the sizes of their
irreducible components is the exponential of that of the irreducible matrices, and its
specializations to `H_n(r)` and `H*(n, r)`, together with the lemmas behind them.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

/-- A matrix lies in `𝓜(n, r)` exactly when all its line sums are `r`. -/
theorem mem_lineSumMatrices_iff {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} :
    A ∈ lineSumMatrices n r ↔ IsMagicSquare r A := by
  classical
  unfold lineSumMatrices
  refine mem_filter.trans ⟨And.right, fun h => ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => mem_range.2 ?_
  have h1 := h.1 i
  have h2 : A i j ≤ ∑ j, A i j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  omega

section PairSlice

variable {n : ℕ}

/-- Every `B : Finset (Fin 2 × Fin n)` is `{0} ×ˢ pairSlice B 0 ∪ {1} ×ˢ pairSlice B 1`. -/
theorem union_product_pairSlice (B : Finset (Fin 2 × Fin n)) :
    {0} ×ˢ pairSlice B 0 ∪ {1} ×ˢ pairSlice B 1 = B := by
  ext ⟨j, x⟩
  fin_cases j <;> simp [pairSlice]

end PairSlice

/-- Components transport along embeddings: if `X = A(a(·), b(·))`, then `(a(U), b(V))` is a
component of `A` exactly when `(U, V)` is a component of `X`. -/
theorem isLineSumComponent_map_iff {n k r : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (a b : Fin k ↪ Fin n) {X : Matrix (Fin k) (Fin k) ℕ} (hX : ∀ p q, X p q = A (a p) (b q))
    (U V : Finset (Fin k)) :
    IsLineSumComponent r A (U.map a) (V.map b) ↔ IsLineSumComponent r X U V := by
  unfold IsLineSumComponent
  simp only [map_nonempty, card_map, forall_mem_map, sum_map, hX]

/-- The image of a bijection `[k] → S`, viewed as an embedding into `[n]`, is `S`. -/
theorem map_univ_equiv_trans_subtype {n k : ℕ} {S : Finset (Fin n)} (α : Fin k ≃ S) :
    univ.map (α.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))) = S := by
  ext i
  simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
  exact ⟨fun ⟨p, hp⟩ => hp ▸ (α p).2, fun hi => ⟨α.symm ⟨i, hi⟩, by simp⟩⟩

/-- Two partitions of the same set, the parts of one among those of the other, are equal. -/
theorem Finpartition.parts_eq_of_subset {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (h : P.parts ⊆ Q.parts) : P.parts = Q.parts := by
  refine Subset.antisymm h fun C hC => ?_
  obtain ⟨c, hc⟩ := Q.nonempty_of_mem_parts hC
  have hcs : c ∈ s := Q.le hC hc
  have hP := P.part_mem.2 hcs
  rwa [← Q.part_eq_of_mem hC hc, Q.part_eq_of_mem (h hP) (P.mem_part hcs)]

open Classical in
/-- A matrix has no irreducible component with one row exactly when no entry equals the line
sum. -/
theorem prod_irreducibleComponents_ite_eq_ite {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} :
    ∏ p ∈ irreducibleComponents r A, (if #p.1 = 1 then (0 : ℚ) else 1) =
      if ∀ i j, A i j ≠ r then 1 else 0 := by
  classical
  split_ifs with h
  · refine prod_eq_one fun p hp => ?_
    rw [if_neg]
    intro h1
    have hp' : IsIrreducibleComponent r A p.1 p.2 := by simpa [irreducibleComponents] using hp
    obtain ⟨i, hi⟩ := card_eq_one.1 h1
    obtain ⟨j, hj⟩ := card_eq_one.1 (hp'.1.2.2.1.symm.trans h1)
    have hc := hp'.1
    rw [hi, hj] at hc
    exact h i j ((isLineSumComponent_singleton_iff A i j).1 hc)
  · push Not at h
    obtain ⟨i, j, hij⟩ := h
    refine prod_eq_zero (i := ({i}, {j})) ?_ (by simp)
    simpa [irreducibleComponents] using isIrreducibleComponent_singleton hij

-- The hypotheses `hA`, `hS`, `hT` of the statement are not needed by the proof: the bijections
-- `α`, `β` already carry the cardinalities, and the transport of components ignores line sums.
set_option linter.unusedVariables false in
/-- Irreducibility of a component depends only on its submatrix (p. 51): if `X` is the submatrix
`A(S, T)` relabelled along bijections `α : [k] → S`, `β : [k] → T`, then `(S, T)` is an
irreducible component of `A ∈ 𝓜(n, r)` if and only if `X ∈ 𝓜(k, r)` and `X` is irreducible. -/
@[enumerative_combinatorics "lem_5_5_p51_relabel_irreducible"]
theorem isIrreducibleComponent_iff_relabel {n k r : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ lineSumMatrices n r) {S T : Finset (Fin n)} (hS : #S = k) (hT : #T = k)
    (α : Fin k ≃ S) (β : Fin k ≃ T) (X : Matrix (Fin k) (Fin k) ℕ)
    (hX : ∀ p q, X p q = A (α p) (β q)) :
    IsIrreducibleComponent r A S T ↔
      X ∈ lineSumMatrices k r ∧ IsIrreducibleComponent r X univ univ := by
  classical
  set a : Fin k ↪ Fin n := α.toEmbedding.trans (Function.Embedding.subtype _)
  set b : Fin k ↪ Fin n := β.toEmbedding.trans (Function.Embedding.subtype _)
  have key := isLineSumComponent_map_iff (r := r) a b (X := X) hX
  have hSa : univ.map a = S := map_univ_equiv_trans_subtype α
  have hTb : univ.map b = T := map_univ_equiv_trans_subtype β
  constructor
  · rintro ⟨hc, hmin⟩
    rw [← hSa, ← hTb, key] at hc
    refine ⟨mem_lineSumMatrices_iff.2 ⟨fun i => by simpa using hc.2.2.2.1 i (mem_univ _),
      fun j => by simpa using hc.2.2.2.2 j (mem_univ _)⟩, hc, fun U V hUV _ _ => ?_⟩
    obtain ⟨h1, h2⟩ := hmin (U.map a) (V.map b) ((key U V).2 hUV)
      (hSa ▸ map_subset_map.2 (subset_univ U)) (hTb ▸ map_subset_map.2 (subset_univ V))
    exact ⟨map_injective a (h1.trans hSa.symm), map_injective b (h2.trans hTb.symm)⟩
  · rintro ⟨-, hc, hmin⟩
    refine ⟨by rwa [← hSa, ← hTb, key], fun S' T' h hS' hT' => ?_⟩
    obtain ⟨U, -, rfl⟩ := subset_map_iff.1 (hSa ▸ hS')
    obtain ⟨V, -, rfl⟩ := subset_map_iff.1 (hTb ▸ hT')
    obtain ⟨rfl, rfl⟩ := hmin U V ((key U V).1 h) (subset_univ U) (subset_univ V)
    exact ⟨hSa, hTb⟩

/-- Gluing blocks along a block decomposition of `[n]`: if the `S B` and the `T B` each cover
`[n]` without overlap and `Y B ∈ 𝓜(k_B, r)` for bijections `α B : [k_B] → S B`,
`β B : [k_B] → T B`, some `A ∈ 𝓜(n, r)` has submatrix `Y B` on each block `S B × T B`. -/
theorem exists_mem_lineSumMatrices_forall_block_eq {n r : ℕ} {ι : Type*} [Finite ι]
    {k : ι → ℕ} {S T : ι → Finset (Fin n)} (hS : ∀ i, ∃ B, i ∈ S B) (hT : ∀ j, ∃ B, j ∈ T B)
    (hSu : ∀ B B' i, i ∈ S B → i ∈ S B' → B = B') (hTu : ∀ B B' j, j ∈ T B → j ∈ T B' → B = B')
    (α : ∀ B, Fin (k B) ≃ S B) (β : ∀ B, Fin (k B) ≃ T B)
    (Y : ∀ B, Matrix (Fin (k B)) (Fin (k B)) ℕ) (hY : ∀ B, Y B ∈ lineSumMatrices (k B) r) :
    ∃ A ∈ lineSumMatrices n r, ∀ B p q, A (α B p) (β B q) = Y B p q := by
  classical
  have := Fintype.ofFinite ι
  let a : ∀ B, Fin (k B) ↪ Fin n := fun B => (α B).toEmbedding.trans (Function.Embedding.subtype _)
  let b : ∀ B, Fin (k B) ↪ Fin n := fun B => (β B).toEmbedding.trans (Function.Embedding.subtype _)
  have ha : ∀ B, univ.map (a B) = S B := fun B => map_univ_equiv_trans_subtype (α B)
  have hb : ∀ B, univ.map (b B) = T B := fun B => map_univ_equiv_trans_subtype (β B)
  let G : ι → Fin n → Fin n → ℕ := fun B i j =>
    if h : i ∈ S B ∧ j ∈ T B then Y B ((α B).symm ⟨i, h.1⟩) ((β B).symm ⟨j, h.2⟩) else 0
  let A : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => ∑ B, G B i j
  have hAB : ∀ B i j, i ∈ S B ∨ j ∈ T B → A i j = G B i j := by
    intro B i j hij
    refine Fintype.sum_eq_single B fun B' hB' => ?_
    by_contra hne
    obtain ⟨h1, h2⟩ : i ∈ S B' ∧ j ∈ T B' := by_contra fun h' => hne (dif_neg h')
    rcases hij with h | h
    · exact hB' (hSu B' B i h1 h)
    · exact hB' (hTu B' B j h2 h)
  have hblock : ∀ B p q, A (a B p) (b B q) = Y B p q := by
    intro B p q
    have h0 : a B p ∈ S B := (α B p).2
    have h1 : b B q ∈ T B := (β B q).2
    rw [hAB B (a B p) (b B q) (Or.inl h0)]
    simp only [G, dif_pos (And.intro h0 h1)]
    simp [a, b]
  have hzero : ∀ B i j, (i ∈ S B ∧ j ∉ T B) ∨ (i ∉ S B ∧ j ∈ T B) → A i j = 0 := by
    intro B i j h
    rw [hAB B i j (by tauto)]
    exact dif_neg (by tauto)
  refine ⟨A, mem_lineSumMatrices_iff.2 ⟨fun i => ?_, fun j => ?_⟩, hblock⟩
  · obtain ⟨B, hi⟩ := hS i
    rw [← sum_subset (subset_univ (T B)) fun j _ hj => hzero B i j (Or.inl ⟨hi, hj⟩), ← hb,
      sum_map]
    rw [← ha] at hi
    obtain ⟨p, -, rfl⟩ := mem_map.1 hi
    simp only [hblock]
    exact (mem_lineSumMatrices_iff.1 (hY B)).1 p
  · obtain ⟨B, hj⟩ := hT j
    rw [← sum_subset (subset_univ (S B)) fun i _ hi => hzero B i j (Or.inr ⟨hi, hj⟩), ← ha,
      sum_map]
    rw [← hb] at hj
    obtain ⟨q, -, rfl⟩ := mem_map.1 hj
    simp only [hblock]
    exact (mem_lineSumMatrices_iff.1 (hY B)).2 q

open Classical in
/-- Attaching irreducible matrices to the blocks of a 2-partition (p. 51): the number of
`A ∈ 𝓜(n, r)` such that `(B₁, B₂)` is an irreducible component of `A` for every block `B` of the
2-partition `π` of `[n]` is `∏_{B ∈ π} f_r(#B₁)`. -/
@[enumerative_combinatorics "lem_5_5_p51_block_count"]
theorem card_lineSumMatrices_filter_isIrreducibleComponent_pairSlice {n : ℕ} (r : ℕ)
    (π : RPartition 2 (Fin n)) :
    #{A ∈ lineSumMatrices n r |
        ∀ B ∈ π.1.parts, IsIrreducibleComponent r A (pairSlice B 0) (pairSlice B 1)} =
      ∏ B ∈ π.1.parts, numIrreducible #(pairSlice B 0) r := by
  set P := π.1.parts
  have hbal : ∀ B ∈ P, #(pairSlice B 1) = #(pairSlice B 0) := fun B hB => π.2 B hB 1 0
  have hex : ∀ (j : Fin 2) (x : Fin n), ∃ B : P, x ∈ pairSlice B.1 j := fun j x =>
    ⟨⟨π.1.part (j, x), π.1.part_mem.2 (mem_univ _)⟩, mem_pairSlice.2 (π.1.mem_part (mem_univ _))⟩
  have huniq : ∀ (B B' : P) (j : Fin 2) (x : Fin n),
      x ∈ pairSlice B.1 j → x ∈ pairSlice B'.1 j → B = B' := fun B B' j x h h' =>
    Subtype.ext ((π.1.part_eq_of_mem B.2 (mem_pairSlice.1 h)).symm.trans
      (π.1.part_eq_of_mem B'.2 (mem_pairSlice.1 h')))
  let α : (B : P) → Fin #(pairSlice B.1 0) ≃ pairSlice B.1 0 :=
    fun B => (pairSlice B.1 0).equivFin.symm
  let β : (B : P) → Fin #(pairSlice B.1 0) ≃ pairSlice B.1 1 :=
    fun B => ((pairSlice B.1 1).equivFinOfCardEq (hbal B.1 B.2)).symm
  let a : (B : P) → Fin #(pairSlice B.1 0) ↪ Fin n :=
    fun B => (α B).toEmbedding.trans (Function.Embedding.subtype _)
  let b : (B : P) → Fin #(pairSlice B.1 0) ↪ Fin n :=
    fun B => (β B).toEmbedding.trans (Function.Embedding.subtype _)
  have ha : ∀ B, univ.map (a B) = pairSlice B.1 0 := fun B => map_univ_equiv_trans_subtype (α B)
  have hb : ∀ B, univ.map (b B) = pairSlice B.1 1 := fun B => map_univ_equiv_trans_subtype (β B)
  let I : (B : P) → Finset (Matrix (Fin #(pairSlice B.1 0)) (Fin #(pairSlice B.1 0)) ℕ) :=
    fun B => {X ∈ lineSumMatrices _ r | IsIrreducibleComponent r X univ univ}
  have hcard : #(Fintype.piFinset I) = ∏ B ∈ P, numIrreducible #(pairSlice B 0) r := by
    rw [Fintype.card_piFinset, ← prod_coe_sort P]
    rfl
  rw [← hcard]
  refine card_bij (fun A _ B => Matrix.of fun p q => A (a B p) (b B q)) ?_ ?_ ?_
  · intro A hA
    rw [mem_filter] at hA
    refine Fintype.mem_piFinset.2 fun B => mem_filter.2 ?_
    exact (isIrreducibleComponent_iff_relabel hA.1 rfl (hbal B.1 B.2) (α B) (β B)
      (Matrix.of fun p q => A (a B p) (b B q)) fun p q => rfl).1 (hA.2 B.1 B.2)
  · intro A hA A' hA' h
    rw [mem_filter] at hA hA'
    ext i j
    obtain ⟨B, hi⟩ := hex 0 i
    by_cases hj : j ∈ pairSlice B.1 1
    · rw [← ha] at hi
      rw [← hb] at hj
      obtain ⟨p, -, rfl⟩ := mem_map.1 hi
      obtain ⟨q, -, rfl⟩ := mem_map.1 hj
      simpa using congr_fun (congr_fun (congr_fun h B) p) q
    · rw [((hA.2 B.1 B.2).1.forall_eq_zero hA.1).1 i hi j hj,
        ((hA'.2 B.1 B.2).1.forall_eq_zero hA'.1).1 i hi j hj]
  · intro Y hY
    have hY' : ∀ B, Y B ∈ I B := fun B => Fintype.mem_piFinset.1 hY B
    obtain ⟨A, hAmem, hblock⟩ := exists_mem_lineSumMatrices_forall_block_eq (hex 0) (hex 1)
      (fun B B' => huniq B B' 0) (fun B B' => huniq B B' 1) α β Y
      fun B => (mem_filter.1 (hY' B)).1
    refine ⟨A, mem_filter.2 ⟨hAmem, fun B hB => ?_⟩, ?_⟩
    · exact (isIrreducibleComponent_iff_relabel hAmem rfl (hbal B hB) (α ⟨B, hB⟩) (β ⟨B, hB⟩)
        (Y ⟨B, hB⟩) fun p q => (hblock ⟨B, hB⟩ p q).symm).2 (mem_filter.1 (hY' ⟨B, hB⟩))
    · funext B
      ext p q
      exact hblock B p q

/-- A matrix is a 2-partition with irreducible blocks attached, weighted form (p. 51): for
`r ≥ 1` and weights `w`, `∑_{A ∈ 𝓜(n, r)} ∏_{(S, T)} w(#S) = ∑_π ∏_{B ∈ π} f_r(#B₁) w(#B₁)`,
the left product over the irreducible components of `A`, the right sum over the 2-partitions `π`
of `[n]`. -/
@[enumerative_combinatorics "lem_5_5_p51_attach"]
theorem sum_lineSumMatrices_prod_irreducibleComponents_eq_sum_rPartition {R : Type*}
    [CommRing R] (n : ℕ) {r : ℕ} (hr : 0 < r) (w : ℕ → R) :
    ∑ A ∈ lineSumMatrices n r, ∏ p ∈ irreducibleComponents r A, w #p.1 =
      ∑ π : RPartition 2 (Fin n),
        ∏ B ∈ π.1.parts, (numIrreducible #(pairSlice B 0) r : R) * w #(pairSlice B 0) := by
  classical
  set ι : Finset (Fin n) × Finset (Fin n) → Finset (Fin 2 × Fin n) :=
    fun p => {0} ×ˢ p.1 ∪ {1} ×ˢ p.2
  have hι0 : ∀ p, pairSlice (ι p) 0 = p.1 := fun p => pairSlice_union_product_zero p.1 p.2
  have hι1 : ∀ p, pairSlice (ι p) 1 = p.2 := fun p => pairSlice_union_product_one p.1 p.2
  have hιinj : Function.Injective ι := fun p q h =>
    Prod.ext (by rw [← hι0 p, h, hι0]) (by rw [← hι1 p, h, hι1])
  have step1 : ∀ A ∈ lineSumMatrices n r, ∀ π : RPartition 2 (Fin n),
      π.1.parts = (irreducibleComponents r A).image ι ↔
        ∀ B ∈ π.1.parts, IsIrreducibleComponent r A (pairSlice B 0) (pairSlice B 1) := by
    intro A hA π
    constructor
    · intro h B hB
      rw [h, mem_image] at hB
      obtain ⟨p, hp, rfl⟩ := hB
      rw [hι0, hι1]
      simpa [irreducibleComponents] using hp
    · intro h
      obtain ⟨σ, hσ⟩ := exists_rPartition_parts_eq_irreducibleComponents hr hA
      rw [← hσ]
      refine Finpartition.parts_eq_of_subset fun B hB => ?_
      rw [hσ, mem_image]
      exact ⟨(pairSlice B 0, pairSlice B 1), by simpa [irreducibleComponents] using h B hB,
        union_product_pairSlice B⟩
  calc ∑ A ∈ lineSumMatrices n r, ∏ p ∈ irreducibleComponents r A, w #p.1
      = ∑ A ∈ lineSumMatrices n r, ∑ π : RPartition 2 (Fin n),
          if π.1.parts = (irreducibleComponents r A).image ι then
            ∏ p ∈ irreducibleComponents r A, w #p.1 else 0 := by
        refine sum_congr rfl fun A hA => ?_
        obtain ⟨σ, hσ⟩ := exists_rPartition_parts_eq_irreducibleComponents hr hA
        rw [Fintype.sum_eq_single σ, if_pos hσ]
        intro π hπ
        rw [if_neg]
        rw [← hσ]
        exact fun h => hπ (Subtype.ext (Finpartition.ext h))
    _ = ∑ π : RPartition 2 (Fin n), ∑ A ∈ lineSumMatrices n r,
          if ∀ B ∈ π.1.parts, IsIrreducibleComponent r A (pairSlice B 0) (pairSlice B 1) then
            ∏ B ∈ π.1.parts, w #(pairSlice B 0) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun π _ => sum_congr rfl fun A hA => ?_
        by_cases h : π.1.parts = (irreducibleComponents r A).image ι
        · rw [if_pos h, if_pos ((step1 A hA π).1 h), h, prod_image hιinj.injOn]
          simp only [hι0]
        · rw [if_neg h, if_neg (mt (step1 A hA π).2 h)]
    _ = _ := by
        refine sum_congr rfl fun π _ => ?_
        rw [← sum_filter, sum_const, card_lineSumMatrices_filter_isIrreducibleComponent_pairSlice,
          nsmul_eq_mul, prod_mul_distrib]
        push_cast
        rfl

/-- Summing over irreducible types (p. 51): for `r ≥ 1`,
`∑_{a ∈ {0, …, n}ⁿ} h_r(a) t₁^{a₁} ⋯ tₙ^{aₙ} = ∑_{A ∈ 𝓜(n, r)} ∏_{(S, T)} t_{#S}`, the product
over the irreducible components of `A`. -/
@[enumerative_combinatorics "lem_5_5_p51_type_sum"]
theorem sum_numByIrreducibleType_mul_prod_pow {R : Type*} [CommRing R] (n : ℕ) {r : ℕ}
    (hr : 0 < r) (t : ℕ → R) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin n => range (n + 1)),
        (numByIrreducibleType n r a : R) * ∏ i : Fin n, t (i.1 + 1) ^ a i =
      ∑ A ∈ lineSumMatrices n r, ∏ p ∈ irreducibleComponents r A, t #p.1 := by
  classical
  set typ : Matrix (Fin n) (Fin n) ℕ → Fin n → ℕ :=
    fun A i => #{p ∈ irreducibleComponents r A | #p.1 = i.1 + 1} with htyp
  have hmem : ∀ A : Matrix (Fin n) (Fin n) ℕ, ∀ p ∈ irreducibleComponents r A,
      IsIrreducibleComponent r A p.1 p.2 :=
    fun A p hp => by simpa [irreducibleComponents] using hp
  have hmaps : ∀ A ∈ lineSumMatrices n r,
      typ A ∈ Fintype.piFinset (fun _ : Fin n => range (n + 1)) := by
    intro A hA
    refine Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le ?_)
    refine (card_filter_le _ _).trans ?_
    have hdisj :
        (irreducibleComponents r A : Set (Finset (Fin n) × Finset (Fin n))).PairwiseDisjoint
          Prod.fst := by
      intro p hp q hq hpq
      rw [Function.onFun, ← not_not (a := Disjoint _ _), not_disjoint_iff_nonempty_inter]
      intro h
      obtain ⟨h1, h2⟩ := (hmem A p hp).eq_of_inter_nonempty hr hA (hmem A q hq) (Or.inl h)
      exact hpq (Prod.ext h1 h2)
    refine (card_le_card_biUnion hdisj fun p hp => (hmem A p hp).1.1).trans ?_
    exact (card_le_univ _).trans (Fintype.card_fin n).le
  have hprod : ∀ A, ∏ p ∈ irreducibleComponents r A, t #p.1 =
      ∏ i : Fin n, t (i.1 + 1) ^ typ A i := by
    intro A
    let e : Fin n ↪ ℕ := ⟨fun i => i.1 + 1, fun i j h => Fin.ext (by simpa using h)⟩
    rw [← prod_fiberwise_of_maps_to (g := fun p => #p.1) (t := univ.map e)]
    · rw [prod_map]
      refine prod_congr rfl fun i _ => ?_
      rw [prod_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], prod_const]
      rfl
    · intro p hp
      have h1 := (hmem A p hp).1.1.card_pos
      have h2 : #p.1 ≤ n := (card_le_univ _).trans (Fintype.card_fin n).le
      exact mem_map.2 ⟨⟨#p.1 - 1, by omega⟩, mem_univ _, show #p.1 - 1 + 1 = #p.1 by omega⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl fun A hA => by rw [hprod, (mem_filter.1 hA).2], sum_const, nsmul_eq_mul,
    numByIrreducibleType]
  congr 3
  ext A
  simp [htyp, funext_iff]

/-- Proposition 5.5.8 (p. 51): for `r ≥ 1`, in `ℚ[t₁, t₂, …][[x]]`,
`∑_{n ≥ 0} (∑_{a ∈ {0, …, n}ⁿ} h_r(a) t₁^{a₁} ⋯ tₙ^{aₙ}) xⁿ / n!² =
exp ∑_{n ≥ 1} f_r(n) tₙ xⁿ / n!²`. -/
@[enumerative_combinatorics "prop_5_5_8"]
theorem sqFactorialSeries_numByIrreducibleType_eq_exp {r : ℕ} (hr : 0 < r) :
    sqFactorialSeries (fun n => ∑ a ∈ Fintype.piFinset (fun _ : Fin n => range (n + 1)),
        (numByIrreducibleType n r a : MvPolynomial ℕ ℚ) *
          ∏ i : Fin n, MvPolynomial.X (i.1 + 1) ^ a i) =
      (PowerSeries.exp (MvPolynomial ℕ ℚ)).subst (sqFactorialSeries fun n =>
        if n = 0 then 0 else (numIrreducible n r : MvPolynomial ℕ ℚ) * MvPolynomial.X n) := by
  have hQ := isExponentialStructure_rPartition (r := 2) two_pos
  have hden : ∀ a : ℕ → MvPolynomial ℕ ℚ,
      denomEGF (fun n => RPartition 2 (Fin n)) a = sqFactorialSeries a := by
    intro a
    ext n
    simp [denomEGF, sqFactorialSeries, denomSeq_rPartition two_pos, sq]
  rw [← hden, ← hden]
  refine hQ.denomEGF_eq_exp_subst
    (fun i => (numIrreducible i r : MvPolynomial ℕ ℚ) * MvPolynomial.X i) _ ?_ ?_
  · rw [sum_numByIrreducibleType_mul_prod_pow 0 hr]
    obtain ⟨A, hA⟩ : ∃ A, lineSumMatrices 0 r = {A} := by
      refine ⟨0, eq_singleton_iff_unique_mem.2 ⟨?_, fun A _ => Subsingleton.elim _ _⟩⟩
      simp [mem_lineSumMatrices_iff, IsMagicSquare]
    have hirr : irreducibleComponents r A = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      have hp' : IsIrreducibleComponent r A p.1 p.2 := by simpa [irreducibleComponents] using hp
      exact (hp'.1.1.choose).elim0
    simp [hA, hirr]
  · intro n hn
    rw [sum_numByIrreducibleType_mul_prod_pow n hr,
      sum_lineSumMatrices_prod_irreducibleComponents_eq_sum_rPartition n hr]
    refine sum_congr rfl fun π _ => ?_
    rw [expType_rPartition two_pos hn π 0, RPartition.slicePartition, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod, prod_image]
    · rfl
    · obtain ⟨hne, hdisj, -⟩ := RPartition.pairSlice_nonempty_disjoint_biUnion π 0
      intro B hB B' hB' h
      by_contra hBB'
      have := hdisj B hB B' hB' hBB'
      rw [show pairSlice B' 0 = pairSlice B 0 from h.symm, disjoint_self_iff_empty] at this
      exact (hne B hB).ne_empty this

/-- The number of irreducible one-by-one matrices (proof of Corollary 5.5.9(b), p. 52):
`f_r(1) = 1`. -/
@[enumerative_combinatorics "lem_5_5_p52_f_one"]
theorem numIrreducible_one (r : ℕ) : numIrreducible 1 r = 1 := by
  classical
  unfold numIrreducible
  rw [card_eq_one]
  refine ⟨Matrix.of fun _ _ => r, ?_⟩
  ext A
  rw [mem_filter, mem_singleton, mem_lineSumMatrices_iff]
  constructor
  · rintro ⟨h, -⟩
    ext i j
    have := h.1 i
    rw [Fin.sum_univ_one, Subsingleton.elim j 0] at *
    simpa using this
  · rintro rfl
    refine ⟨⟨fun i => by simp, fun j => by simp⟩, ?_⟩
    rw [univ_unique]
    exact isIrreducibleComponent_singleton rfl

/-- The constant term of `∑ a(n) xⁿ / n!²` is `a(0)`. -/
@[simp]
theorem constantCoeff_sqFactorialSeries {K : Type*} [CommRing K] [Algebra ℚ K] (a : ℕ → K) :
    constantCoeff (sqFactorialSeries a) = a 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [sqFactorialSeries]

/-- A `ℚ`-algebra map acts on `∑ a(n) xⁿ / n!²` coefficientwise. -/
theorem map_sqFactorialSeries {K L : Type*} [CommRing K] [Algebra ℚ K] [CommRing L]
    [Algebra ℚ L] (φ : K →ₐ[ℚ] L) (a : ℕ → K) :
    PowerSeries.map (φ : K →+* L) (sqFactorialSeries a) =
      sqFactorialSeries fun n => φ (a n) := by
  ext n
  simp [sqFactorialSeries]

/-- Proposition 5.5.8 specialized along `t_i ↦ g i`: for `r ≥ 1`,
`∑_{n ≥ 0} (∑_{A ∈ 𝓜(n, r)} ∏_{(S, T)} g(#S)) xⁿ / n!² = exp ∑_{n ≥ 1} f_r(n) g(n) xⁿ / n!²`. -/
theorem sqFactorialSeries_sum_prod_irreducibleComponents_eq_exp {r : ℕ} (hr : 0 < r)
    (g : ℕ → ℚ) :
    sqFactorialSeries (fun n =>
        ∑ A ∈ lineSumMatrices n r, ∏ p ∈ irreducibleComponents r A, g #p.1) =
      (PowerSeries.exp ℚ).subst
        (sqFactorialSeries fun n => if n = 0 then 0 else (numIrreducible n r : ℚ) * g n) := by
  set φ : MvPolynomial ℕ ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval g
  have h := congrArg (PowerSeries.map (φ : MvPolynomial ℕ ℚ →+* ℚ))
    (sqFactorialSeries_numByIrreducibleType_eq_exp hr)
  rw [map_exp_subst _ (by rw [constantCoeff_sqFactorialSeries]; simp), map_sqFactorialSeries,
    map_sqFactorialSeries] at h
  convert h using 3 with n n
  · rw [← sum_numByIrreducibleType_mul_prod_pow n hr g]
    simp [φ]
  · funext n
    split_ifs <;> simp [φ]

/-- Corollary 5.5.9(a) (p. 52): for `r ≥ 1`,
`∑_{n ≥ 0} H_n(r) xⁿ / n!² = exp ∑_{n ≥ 1} f_r(n) xⁿ / n!²`. -/
@[enumerative_combinatorics "cor_5_5_9a"]
theorem sqFactorialSeries_magicCount_eq_exp {r : ℕ} (hr : 0 < r) :
    sqFactorialSeries (fun n => (magicCount n r : ℚ)) =
      (PowerSeries.exp ℚ).subst
        (sqFactorialSeries fun n => if n = 0 then 0 else (numIrreducible n r : ℚ)) := by
  have h := sqFactorialSeries_sum_prod_irreducibleComponents_eq_exp hr (fun _ => 1)
  simpa only [prod_const_one, sum_const, nsmul_eq_mul, mul_one, card_lineSumMatrices] using h

/-- First equality of (5.79), Corollary 5.5.9(b) (p. 52): for `r ≥ 1`,
`∑_{n ≥ 0} H*(n, r) xⁿ / n!² = exp ∑_{n ≥ 2} f_r(n) xⁿ / n!²`. -/
@[enumerative_combinatorics "lem_5_5_p52_no_entry_exp"]
theorem sqFactorialSeries_numLineSumNoEntryEq_eq_exp {r : ℕ} (hr : 0 < r) :
    sqFactorialSeries (fun n => (numLineSumNoEntryEq n r : ℚ)) =
      (PowerSeries.exp ℚ).subst
        (sqFactorialSeries fun n => if n < 2 then 0 else (numIrreducible n r : ℚ)) := by
  classical
  have h := sqFactorialSeries_sum_prod_irreducibleComponents_eq_exp hr
    (fun i => if i = 1 then 0 else 1)
  convert h using 3 with n n
  · unfold numLineSumNoEntryEq
    rw [← sum_boole]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_irreducibleComponents_ite_eq_ite]
  · funext n
    rcases n with _ | _ | n <;> simp

/-- Corollary 5.5.9(b), (5.79) (p. 52): for `r ≥ 1`,
`∑_{n ≥ 0} H*(n, r) xⁿ / n!² = e^{-x} ∑_{n ≥ 0} H_n(r) xⁿ / n!²`. -/
@[enumerative_combinatorics "cor_5_5_9b"]
theorem sqFactorialSeries_numLineSumNoEntryEq_eq_exp_neg_mul {r : ℕ} (hr : 0 < r) :
    sqFactorialSeries (fun n => (numLineSumNoEntryEq n r : ℚ)) =
      (PowerSeries.exp ℚ).subst (-X : PowerSeries ℚ) *
        sqFactorialSeries (fun n => (magicCount n r : ℚ)) := by
  have hF : (sqFactorialSeries fun n => if n < 2 then 0 else (numIrreducible n r : ℚ)) =
      -X + sqFactorialSeries fun n => if n = 0 then 0 else (numIrreducible n r : ℚ) := by
    ext n
    rcases n with _ | _ | n <;> simp [sqFactorialSeries, coeff_X, numIrreducible_one]
  rw [sqFactorialSeries_numLineSumNoEntryEq_eq_exp hr, hF,
    ← exp_subst_mul_exp_subst_eq_exp_subst_add (A := ℚ) (by simp)
      (by rw [constantCoeff_sqFactorialSeries]; simp),
    sqFactorialSeries_magicCount_eq_exp hr]

end EnumerativeCombinatorics
