/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.RankExamples
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusInversion
public import EnumerativeCombinatorics.InclusionExclusion.Basic

/-!
# Techniques for computing Möbius functions (Section 3.8, pp. 305-306 and 310)

The Möbius function of a locally finite chain (Example 3.8.1), the product theorem for a product
of two posets (Proposition 3.8.2) and for a finite product, the Möbius function of a boolean
algebra (Example 3.8.3, (3.18)), and the fact that boolean algebras are Eulerian.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset IncidenceAlgebra

private theorem mu_linearOrder_classical {γ : Type*} [LinearOrder γ] [LocallyFiniteOrder γ]
    (i j : γ) : mu ℤ i j = by classical exact if i = j then 1 else if i ⋖ j then -1 else 0 := by
  classical
  induction hn : #(Ico i j) using Nat.strong_induction_on generalizing j with
  | _ n ih =>
  rw [mu_apply]
  by_cases hij : i = j
  · simp [hij]
  rw [if_neg hij, if_neg hij]
  have key : ∀ k ∈ Ico i j, mu ℤ i k = if i = k then 1 else if i ⋖ k then -1 else 0 := by
    intro k hk
    refine ih _ ?_ k rfl
    rw [← hn]
    apply card_lt_card
    refine ⟨Ico_subset_Ico_right (mem_Ico.1 hk).2.le, fun h => ?_⟩
    have := h hk
    simp at this
  rw [sum_congr rfl key]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [← Ioo_insert_left hlt, sum_insert (by simp), if_pos rfl]
    by_cases hc : i ⋖ j
    · rw [if_pos hc]
      have : Ioo i j = ∅ := eq_empty_of_forall_notMem fun k hk =>
        hc.2 (mem_Ioo.1 hk).1 (mem_Ioo.1 hk).2
      simp [this]
    · rw [if_neg hc]
      have hne : (Ioo i j).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        exact hc ⟨hlt, fun k hk hk' => by
          have : k ∈ Ioo i j := mem_Ioo.2 ⟨hk, hk'⟩
          simp [h] at this⟩
      -- the least element `m` of `(i, j)` is the unique element of `(i, j)` covering `i`
      set m := (Ioo i j).min' hne
      have hm : m ∈ Ioo i j := min'_mem _ _
      have hcm : i ⋖ m := ⟨(mem_Ioo.1 hm).1, fun k hk hkm =>
        (not_le.2 hkm) (min'_le _ _ (mem_Ioo.2 ⟨hk, hkm.trans (mem_Ioo.1 hm).2⟩))⟩
      rw [sum_eq_single_of_mem m hm]
      · simp [hcm, (mem_Ioo.1 hm).1.ne]
      · intro k hk hkm
        have hik : i ≠ k := (mem_Ioo.1 hk).1.ne
        have hmk : m < k := lt_of_le_of_ne (min'_le _ _ hk) (Ne.symm hkm)
        have : ¬ i ⋖ k := fun h => h.2 hcm.1 hmk
        simp [hik, this]
  · have : Ico i j = ∅ := Ico_eq_empty (not_lt.2 hgt.le)
    have hc : ¬ i ⋖ j := fun h => (not_lt.2 hgt.le) h.1
    simp [this, hc]

/-- In a locally finite linear order, `μ(i,j) = 1` if `i = j`, `μ(i,j) = -1` if `j` covers `i`,
and `μ(i,j) = 0` otherwise. -/
@[enumerative_combinatorics "lem_3_8_p305_mu_chain"]
theorem mu_linearOrder {γ : Type*} [LinearOrder γ] [LocallyFiniteOrder γ] (i j : γ)
    [Decidable (i ⋖ j)] :
    mu ℤ i j = if i = j then 1 else if i ⋖ j then -1 else 0 := by
  rw [mu_linearOrder_classical]
  congr

/-- Example 3.8.1: on the chain `ℕ`, `μ(i,j) = 1` if `i = j`, `-1` if `i + 1 = j`, and `0`
otherwise. -/
@[enumerative_combinatorics "ex_3_8_1"]
theorem mu_nat (i j : ℕ) : mu ℤ i j = if i = j then 1 else if i + 1 = j then -1 else 0 := by
  classical
  rw [mu_linearOrder]
  simp only [Nat.covBy_iff_add_one_eq]

/-- Proposition 3.8.2 (the product theorem): for locally finite posets `P` and `Q`,
`μ_{P×Q}((s,t),(s',t')) = μ_P(s,s') μ_Q(t,t')`, for all pairs (the hypothesis
`(s,t) ≤ (s',t')` of the book is not needed). -/
@[enumerative_combinatorics "prop_3_8_2"]
theorem mu_prod_apply {𝕜 α β : Type*} [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLE α] [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    [DecidableLE β] (x y : α × β) : mu 𝕜 x y = mu 𝕜 x.1 y.1 * mu 𝕜 x.2 y.2 := by
  rw [← mu_prod_mu]; rfl

/-- The Möbius function is characterised by its defining recursion: a function `f` vanishing
off `≤` with `∑_{a ≤ x ≤ b} f(a,x) = δ(a,b)` for all `a ≤ b` is `μ`. -/
theorem mu_eq_of_sum_Icc {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] (f : α → α → 𝕜) (hf : ∀ a b, ¬ a ≤ b → f a b = 0)
    (h : ∀ a b, a ≤ b → ∑ x ∈ Icc a b, f a x = if a = b then 1 else 0) (a b : α) :
    mu 𝕜 a b = f a b := by
  classical
  let g : IncidenceAlgebra 𝕜 α := ⟨f, hf⟩
  have hg : g * zeta 𝕜 = 1 := by
    ext a b
    rw [mul_apply, one_apply]
    calc ∑ x ∈ Icc a b, g a x * zeta 𝕜 x b = ∑ x ∈ Icc a b, f a x := by
          refine sum_congr rfl fun x hx => ?_
          simp [g, zeta_apply, (mem_Icc.1 hx).2]
      _ = _ := by
          by_cases hab : a ≤ b
          · exact h a b hab
          · rw [Icc_eq_empty hab, sum_empty, if_neg (fun e : a = b => hab (e ▸ le_rfl))]
  have := left_inv_eq_right_inv hg (zeta_mul_mu (𝕜 := 𝕜) (α := α))
  rw [← this]; rfl

/-- The product theorem for a finite product: if `P_i` (`i ∈ ι`, `ι` finite) are locally finite
posets, then `μ_{∏ P_i}(x,y) = ∏_i μ_{P_i}(x_i,y_i)`. -/
@[enumerative_combinatorics "lem_3_8_p305_mu_pi"]
theorem mu_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, PartialOrder (β i)] [∀ i, LocallyFiniteOrder (β i)] [∀ i, DecidableEq (β i)]
    (x y : ∀ i, β i) : mu ℤ x y = ∏ i, mu ℤ (x i) (y i) := by
  refine mu_eq_of_sum_Icc (fun x y => ∏ i, mu ℤ (x i) (y i)) (fun a b hab => ?_)
    (fun a b _ => ?_) x y
  · obtain ⟨i, hi⟩ := not_forall.1 (fun h => hab (Pi.le_def.2 h))
    exact prod_eq_zero (mem_univ i) (apply_eq_zero_of_not_le hi _)
  · rw [Pi.Icc_eq, ← prod_univ_sum]
    simp_rw [sum_Icc_mu_right]
    simp [prod_ite_zero, funext_iff]

/-- Example 3.8.3: in the poset of finite subsets of a set `X` ordered by inclusion (in
particular in `B_n`), `μ(T,S) = (-1)^{#(S - T)}` if `T ⊆ S`, and `μ(T,S) = 0` otherwise. -/
@[enumerative_combinatorics "ex_3_8_3a"]
theorem mu_finset {X : Type*} [DecidableEq X] (T S : Finset X) :
    mu ℤ T S = if T ⊆ S then (-1) ^ #(S \ T) else 0 := by
  refine mu_eq_of_sum_Icc (fun T S => if T ⊆ S then (-1) ^ #(S \ T) else 0)
    (fun a b hab => if_neg hab) (fun T S hTS => ?_) T S
  calc ∑ U ∈ Icc T S, (if T ⊆ U then (-1 : ℤ) ^ #(U \ T) else 0)
        = ∑ U ∈ Icc T S, (-1 : ℤ) ^ #(U \ T) :=
          sum_congr rfl fun U hU => if_pos (mem_Icc.1 hU).1
    _ = if T = S then 1 else 0 := sum_Icc_neg_one_pow_card_sdiff_left hTS _ fun _ => mem_Icc

/-- Example 3.8.3, (3.18): if the interval `[s,t]` of a locally finite poset is isomorphic to
the boolean algebra `B_k`, then `μ(s,t) = (-1)^k`. -/
@[enumerative_combinatorics "ex_3_8_3b"]
theorem mu_eq_neg_one_pow_of_orderIso_finset {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] {s t : α} {k : ℕ} (e : Set.Icc s t ≃o Finset (Fin k)) :
    mu ℤ s t = (-1) ^ k := by
  let f : Finset (Fin k) ≃o Set.Icc (∅ : Finset (Fin k)) univ :=
    { toFun := fun x => ⟨x, empty_subset x, subset_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [mu_eq_of_orderIso (e.trans f), mu_finset, if_pos (empty_subset _), sdiff_empty,
    card_univ, Fintype.card_fin]

/-- In the lattice of finite subsets of `X`, the height of `u` is its cardinality. -/
theorem height_finset {X : Type*} (u : Finset X) : Order.height u = #u := by
  classical
  induction u using Finset.strongInduction with
  | H u ih =>
    rw [Order.height_eq_iSup_lt_height]
    apply le_antisymm
    · refine iSup₂_le fun v hv => ?_
      rw [ih v hv]
      exact_mod_cast Nat.succ_le_of_lt (card_lt_card hv)
    · obtain rfl | ⟨a, ha⟩ := u.eq_empty_or_nonempty
      · simp
      · refine le_iSup₂_of_le (u.erase a) (erase_ssubset ha) ?_
        rw [ih _ (erase_ssubset ha)]
        exact_mod_cast (card_erase_add_one ha).ge

/-- The interval `[s,t]` of the lattice of finite subsets of `X` has Krull dimension
`#(t \ s)`. -/
theorem krullDim_Icc_finset {X : Type*} [DecidableEq X] {s t : Finset X} (hst : s ⊆ t) :
    Order.krullDim (Set.Icc s t) = #(t \ s) := by
  have hI : Order.krullDim (Set.Iic (t \ s)) = #(t \ s) := by
    rw [← Order.height_eq_krullDim_Iic, height_finset]; rfl
  rw [← hI]
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono
      (fun x => (⟨x.1 \ s, sdiff_le_sdiff_right x.2.2⟩ : Set.Iic (t \ s))) ?_
    intro x y hxy
    have hxy' : x.1 < y.1 := hxy
    refine lt_of_le_of_ne (Subtype.mk_le_mk.2 (sdiff_le_sdiff_right hxy'.le)) fun h => hxy'.ne ?_
    have h' : x.1 \ s = y.1 \ s := congrArg Subtype.val h
    rw [← sdiff_union_of_subset x.2.1, ← sdiff_union_of_subset y.2.1, h']
  · refine Order.krullDim_le_of_strictMono
      (fun y => (⟨y.1 ∪ s, subset_union_right, union_subset
        (fun a ha => (mem_sdiff.1 (y.2 ha)).1) hst⟩ : Set.Icc s t)) ?_
    intro x y hxy
    have hxy' : x.1 < y.1 := hxy
    have hd : ∀ z : Set.Iic (t \ s), Disjoint z.1 s := fun z =>
      disjoint_of_subset_left z.2 disjoint_sdiff_self_left
    refine lt_of_le_of_ne (Subtype.mk_le_mk.2 (union_subset_union_left hxy'.le))
      fun h => hxy'.ne ?_
    have h' : x.1 ∪ s = y.1 ∪ s := congrArg Subtype.val h
    rw [← union_sdiff_cancel_right (hd x), ← union_sdiff_cancel_right (hd y), h']

/-- The boolean algebra `B_n` is Eulerian. -/
@[enumerative_combinatorics "lem_3_8_p310_boolean_eulerian"]
theorem isEulerian_finset_fin (n : ℕ) : IsEulerian (Finset (Fin n)) := by
  refine ⟨⟨n, isGradedOfRank_finset n⟩, fun s t hst => ?_⟩
  have h : intervalLength s t = #(t \ s) := by
    simp [intervalLength, posetLength, krullDim_Icc_finset hst]
  rw [mu_finset, if_pos hst, h]

end EnumerativeCombinatorics
