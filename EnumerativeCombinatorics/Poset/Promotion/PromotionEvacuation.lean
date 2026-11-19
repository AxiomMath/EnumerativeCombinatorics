/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Promotion.EvacuationWord
public import EnumerativeCombinatorics.Poset.Promotion.TauOperator
public import EnumerativeCombinatorics.Poset.Promotion.PromotionWord

/-!
# Promotion and evacuation (Section 3.20)

Lemma 3.20.2 on the words `δ_j`, `γ_j`, `γ*_j` in any group whose elements `τ_i` satisfy (3.101),
the operators `τ_i` of (3.102) on linear extensions, the word description of promotion, the
identities `∂ = δ_{p-1}`, `ε = γ_{p-1}`, `ε* = γ*_{p-1}`, and Theorem 3.20.1: `ε² = 1`,
`∂^p = εε*` and `∂ε = ε∂⁻¹` (Stanley, *Enumerative Combinatorics* Vol. 1, Section 3.20,
pp. 374-377).

The book's operators act on the right, so its `f∂ᵖ = (fε)ε*` reads
`promotion^[p] g = dualEvacuation (evacuation g)` here.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section Group

variable {H : Type*} [Group H] {τ : ℕ → H}

/-- The generators `τ_i` of the group `G` satisfy the relations (3.101). -/
@[enumerative_combinatorics "lem_3_20_p376_tau_group_relations"]
theorem isTauFamily_of_tauGroup (p : ℕ) :
    IsTauFamily (fun i => (PresentedGroup.of i : TauGroup p)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have := PresentedGroup.one_of_mem (rels := ({r | ∃ i, (i = 0 ∨ p ≤ i) ∧ r = FreeGroup.of i} ∪
      {r | ∃ i, r = FreeGroup.of i * FreeGroup.of i} ∪
      {r | ∃ i j, i + 1 < j ∧ r = FreeGroup.of i * FreeGroup.of j *
        (FreeGroup.of j * FreeGroup.of i)⁻¹})) (x := FreeGroup.of i * FreeGroup.of i)
      (Or.inl (Or.inr ⟨i, rfl⟩))
    rwa [map_mul] at this
  · have := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := ({r | ∃ i, (i = 0 ∨ p ≤ i) ∧
      r = FreeGroup.of i} ∪ {r | ∃ i, r = FreeGroup.of i * FreeGroup.of i} ∪
      {r | ∃ i j, i + 1 < j ∧ r = FreeGroup.of i * FreeGroup.of j *
        (FreeGroup.of j * FreeGroup.of i)⁻¹})) (x := FreeGroup.of i * FreeGroup.of j)
      (y := FreeGroup.of j * FreeGroup.of i) (Or.inr ⟨i, j, hij, rfl⟩)
    rwa [map_mul, map_mul] at this

namespace IsTauFamily

/-- Each `τ_i` is its own inverse. -/
theorem inv_eq (hτ : IsTauFamily τ) (i : ℕ) : (τ i)⁻¹ = τ i :=
  inv_eq_of_mul_eq_one_right (hτ.1 i)

/-- `τ_i` commutes with a word all of whose letters are at distance `> 1` from `i`. -/
theorem commute_prod (hτ : IsTauFamily τ) {i : ℕ} {w : List ℕ}
    (h : ∀ k ∈ w, k + 1 < i ∨ i + 1 < k) : Commute (τ i) (w.map τ).prod := by
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  rcases h k hk with h | h
  · exact (hτ.2 k i h).symm
  · exact hτ.2 i k h

/-- Two words whose letters are pairwise at distance `> 1` commute. -/
theorem commute_prod_prod (hτ : IsTauFamily τ) {v w : List ℕ}
    (h : ∀ i ∈ v, ∀ k ∈ w, k + 1 < i ∨ i + 1 < k) :
    Commute (v.map τ).prod (w.map τ).prod := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hτ.commute_prod (h i hi)

/-- The inverse of a word is the reversed word. -/
theorem prod_inv (hτ : IsTauFamily τ) (w : List ℕ) :
    ((w.map τ).prod)⁻¹ = (w.reverse.map τ).prod := by
  rw [List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, hτ.inv_eq]

/-- The mirror image `σ_i = τ_{j+1-i}` (`1 ≤ i ≤ j`, and `σ_i = 1` otherwise) of a family
satisfying (3.101) satisfies (3.101). -/
theorem mirror (hτ : IsTauFamily τ) (j : ℕ) :
    IsTauFamily (fun i => if 1 ≤ i ∧ i ≤ j then τ (j + 1 - i) else 1) := by
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · dsimp only
    split_ifs
    · exact hτ.1 _
    · exact one_mul 1
  · dsimp only
    split_ifs with h1 h2 h2
    · exact (hτ.2 _ _ (by omega)).symm
    all_goals simp

end IsTauFamily

/-- On a word with letters in `[1, j]`, the mirror family `σ_i = τ_{j+1-i}` evaluates the word
as `τ` evaluates its mirror image `i ↦ j + 1 - i`. -/
theorem map_mirror {j : ℕ} {w : List ℕ} (hw : ∀ i ∈ w, 1 ≤ i ∧ i ≤ j) :
    w.map (fun i => if 1 ≤ i ∧ i ≤ j then τ (j + 1 - i) else 1) =
      (w.map (fun i => j + 1 - i)).map τ := by
  rw [List.map_map]
  exact List.map_congr_left fun i hi => if_pos (hw i hi)

/-- The word `δ_{j+1}` is `δ_j` followed by the letter `j + 1`. -/
theorem deltaWord_succ (j : ℕ) : deltaWord (j + 1) = deltaWord j ++ [j + 1] := by
  simp [deltaWord, List.range'_concat, add_comm]

/-- The word `γ_{j+1}` is the concatenation of `δ_{j+1}` and `γ_j`. -/
theorem gammaWord_succ (j : ℕ) : gammaWord (j + 1) = deltaWord (j + 1) ++ gammaWord j := by
  simp [gammaWord, List.range_succ]

/-- The letters of `δ_j` are exactly the `i` with `1 ≤ i ≤ j`. -/
theorem mem_deltaWord {i j : ℕ} : i ∈ deltaWord j ↔ 1 ≤ i ∧ i ≤ j := by
  rw [deltaWord, List.mem_range']
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨i - 1, by omega, by omega⟩

/-- For `n ≤ j`, the mirror image `i ↦ j + 1 - i` of `δ_n` is the decreasing word
`j, j - 1, …, j + 1 - n`. -/
theorem deltaWord_map_mirror {j n : ℕ} (hn : n ≤ j) :
    (deltaWord n).map (fun i => j + 1 - i) = (List.range' (j + 1 - n) n).reverse := by
  induction n with
  | zero => simp [deltaWord]
  | succ n ih =>
    rw [deltaWord_succ, List.map_append, ih (by omega), List.range'_succ, List.reverse_cons]
    simp only [List.map_cons, List.map_nil]
    congr 3
    omega

/-- `γ*_j` is the mirror image `i ↦ j + 1 - i` of `γ_j`. -/
theorem gammaWord_map_mirror (j : ℕ) :
    (gammaWord j).map (fun i => j + 1 - i) = gammaStarWord j := by
  rw [gammaWord, gammaStarWord, List.map_flatten, List.map_map, List.range_eq_range',
    List.reverse_range', List.map_map, ← List.range_eq_range']
  congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  simp only [Function.comp_apply]
  rw [deltaWord_map_mirror (by omega)]
  congr 2 <;> omega

/-- `γ_j = δ_j γ_{j-1}`, valid also for `j = 0` with `γ_{-1} = γ_0 = 1`. -/
theorem prod_gammaWord_eq (j : ℕ) :
    ((gammaWord j).map τ).prod =
      ((deltaWord j).map τ).prod * ((gammaWord (j - 1)).map τ).prod := by
  cases j with
  | zero => simp [gammaWord, deltaWord]
  | succ j => simp [gammaWord_succ]

/-- `γ_{j+1} = γ_j δ_{j+1}⁻¹`. -/
@[enumerative_combinatorics "lem_3_20_p376_gamma_succ"]
theorem prod_gammaWord_succ (hτ : IsTauFamily τ) (j : ℕ) :
    ((gammaWord (j + 1)).map τ).prod =
      ((gammaWord j).map τ).prod * (((deltaWord (j + 1)).map τ).prod)⁻¹ := by
  induction j with
  | zero => simp [gammaWord, deltaWord, hτ.inv_eq]
  | succ j ih =>
    have hc : Commute (τ (j + 2)) ((gammaWord j).map τ).prod :=
      hτ.commute_prod fun k hk => Or.inl (by have := mem_gammaWord hk; omega)
    have hdef := prod_gammaWord_eq (τ := τ) (j + 1)
    rw [Nat.add_sub_cancel] at hdef
    have hδ : ((deltaWord (j + 2)).map τ).prod =
        ((deltaWord (j + 1)).map τ).prod * τ (j + 2) := by
      rw [deltaWord_succ (j + 1), List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [show j + 1 + 1 = j + 2 from rfl, prod_gammaWord_eq (j + 2),
      show j + 2 - 1 = j + 1 from rfl, hδ, mul_inv_rev, hτ.inv_eq]
    nth_rw 1 [ih]
    rw [hdef, mul_assoc _ (τ _), ← mul_assoc (τ _), hc.eq]
    group

/-- Lemma 3.20.2(a): `γ_j² = 1`. -/
@[enumerative_combinatorics "lem_3_20_2a"]
theorem prod_gammaWord_sq (hτ : IsTauFamily τ) (j : ℕ) :
    ((gammaWord j).map τ).prod ^ 2 = 1 := by
  induction j with
  | zero => simp [gammaWord]
  | succ j ih =>
    have h2 := prod_gammaWord_eq (τ := τ) (j + 1)
    rw [Nat.add_sub_cancel] at h2
    rw [pow_two] at ih ⊢
    nth_rw 1 [h2]
    rw [prod_gammaWord_succ hτ j, mul_assoc, ← mul_assoc _ _ (_⁻¹), ih, one_mul, mul_inv_cancel]

/-- `γ*_j` is `γ_j` evaluated at the mirror family `σ_i = τ_{j+1-i}`. -/
theorem prod_gammaStarWord_eq_mirror (j : ℕ) :
    ((gammaStarWord j).map τ).prod =
      ((gammaWord j).map (fun i => if 1 ≤ i ∧ i ≤ j then τ (j + 1 - i) else 1)).prod := by
  rw [map_mirror fun i hi => mem_gammaWord hi, gammaWord_map_mirror]

/-- Lemma 3.20.2(a), second equality: `(γ*_j)² = 1`. -/
@[enumerative_combinatorics "lem_3_20_2a_dual"]
theorem prod_gammaStarWord_sq (hτ : IsTauFamily τ) (j : ℕ) :
    ((gammaStarWord j).map τ).prod ^ 2 = 1 := by
  rw [prod_gammaStarWord_eq_mirror]
  exact prod_gammaWord_sq (hτ.mirror j) j

/-- Lemma 3.20.2(c): `δ_j γ_j = γ_j δ_j⁻¹`. -/
@[enumerative_combinatorics "lem_3_20_2c"]
theorem prod_deltaWord_mul_prod_gammaWord (hτ : IsTauFamily τ) (j : ℕ) :
    ((deltaWord j).map τ).prod * ((gammaWord j).map τ).prod =
      ((gammaWord j).map τ).prod * (((deltaWord j).map τ).prod)⁻¹ := by
  cases j with
  | zero => simp [gammaWord, deltaWord]
  | succ j =>
    conv_lhs => rw [prod_gammaWord_succ hτ j]
    rw [prod_gammaWord_eq (j + 1), Nat.add_sub_cancel, mul_assoc]

/-- Lemma 3.20.2(b): `δ_j^{j+1} = γ_j γ*_j`. -/
@[enumerative_combinatorics "lem_3_20_2b"]
theorem prod_deltaWord_pow (hτ : IsTauFamily τ) (j : ℕ) :
    ((deltaWord j).map τ).prod ^ (j + 1) =
      ((gammaWord j).map τ).prod * ((gammaStarWord j).map τ).prod := by
  set σ : ℕ → H := fun i => if 1 ≤ i ∧ i ≤ j then τ (j + 1 - i) else 1 with hσ
  have hσf : IsTauFamily σ := hτ.mirror j
  -- `δ_j^k = γ_j γ_{j-k}⁻¹ B_k`, where `B_k = ρ_{j,j-k+2} ⋯ ρ_{j,j}` is `γ_{k-1}` evaluated at
  -- the mirror family `σ`.
  have key : ∀ k ≤ j + 1, ((deltaWord j).map τ).prod ^ k =
      ((gammaWord j).map τ).prod * (((gammaWord (j - k)).map τ).prod)⁻¹ *
        ((gammaWord (k - 1)).map σ).prod := by
    intro k
    induction k with
    | zero => simp [gammaWord]
    | succ k ih =>
      intro hk
      obtain ⟨m, rfl⟩ : ∃ m, j = m + k := ⟨j - k, by omega⟩
      have hB : ((gammaWord (k - 1)).map σ).prod =
          (((gammaWord (k - 1)).map (fun i => m + k + 1 - i)).map τ).prod :=
        congrArg List.prod (map_mirror fun i hi => by have := mem_gammaWord hi; omega)
      have hdσ : ((deltaWord k).map σ).prod =
          (((List.range' (m + 1) k).reverse).map τ).prod := by
        rw [map_mirror fun i hi => by have := mem_deltaWord.1 hi; omega,
          deltaWord_map_mirror (by omega)]
        congr 4
        omega
      have hδ : ((deltaWord (m + k)).map τ).prod =
          ((deltaWord m).map τ).prod * (((deltaWord k).map σ).prod)⁻¹ := by
        rw [hdσ, hτ.prod_inv, List.reverse_reverse, ← List.prod_append, ← List.map_append,
          deltaWord, deltaWord, show m + 1 = 1 + 1 * m by omega, List.range'_append]
      have hc : Commute ((gammaWord (k - 1)).map σ).prod ((deltaWord m).map τ).prod := by
        rw [hB]
        refine hτ.commute_prod_prod fun i hi l hl => Or.inl ?_
        obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
        have := mem_gammaWord hi'
        have := mem_deltaWord.1 hl
        omega
      have hg : ((gammaWord (k - 1)).map σ).prod * (((deltaWord k).map σ).prod)⁻¹ =
          ((gammaWord k).map σ).prod := by
        cases k with
        | zero => simp [gammaWord, deltaWord]
        | succ k => rw [Nat.add_sub_cancel, prod_gammaWord_succ hσf]
      have hγ : (((gammaWord (m - 1)).map τ).prod)⁻¹ =
          (((gammaWord m).map τ).prod)⁻¹ * ((deltaWord m).map τ).prod := by
        rw [prod_gammaWord_eq m]
        group
      have hBδ : ((gammaWord (k - 1)).map σ).prod * ((deltaWord (m + k)).map τ).prod =
          ((deltaWord m).map τ).prod * ((gammaWord k).map σ).prod := by
        rw [hδ, ← mul_assoc, hc.eq, mul_assoc, hg]
      rw [pow_succ, ih (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel,
        show m + k - (k + 1) = m - 1 by omega, hγ, mul_assoc _ ((gammaWord (k - 1)).map σ).prod,
        hBδ]
      group
  rw [key (j + 1) le_rfl, show j - (j + 1) = 0 by omega, Nat.add_sub_cancel,
    prod_gammaStarWord_eq_mirror]
  simp [gammaWord, hσ]

end Group

section LinearExtensions

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

omit [DecidableEq α] in
/-- Each `τ_i` is an involution, and the `τ_i` satisfy the relations (3.101), as maps of label
functions. -/
@[enumerative_combinatorics "lem_3_20_p377_tau_relations"]
theorem isTauFamily_tauSwap :
    IsTauFamily (H := Function.End (α → ℕ)) fun i => tauSwap i :=
  isTauFamily_tauSwap_end

/-- `τ_i` maps the label function of a linear extension to the label function of a linear
extension. -/
@[enumerative_combinatorics "lem_3_20_p377_tau_mem"]
theorem exists_tauSwap_labelFn_eq (i : ℕ) {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    ∃ f' ∈ linearExtensions α, tauSwap i (labelFn f) = labelFn f' :=
  exists_tauSwap_labelFn_eq_aux i hf

/-- The word description of promotion: the factor heads `u₁ = h₁, h₂, …, h_k` of the word of
`f` (each `h_{r+1}` the first letter after `h_r` greater than `h_r`, ending at a maximal element)
are such that `f∂` cyclically shifts each factor `h_r ⋯` one step to the left: a non-head loses
`1` from its label, `h_r` takes the label of `h_{r+1}` minus `1`, and `h_k` takes the label `p`. -/
@[enumerative_combinatorics "lem_3_20_p377_promotion_word"]
theorem exists_promotion_factorization {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    ∃ hs : List α,
      (∀ a ∈ hs.head?, (f a : ℕ) = 0) ∧ (Nonempty α → hs ≠ []) ∧
      hs.IsChain (fun a b => a < b ∧ ∀ c, a < c → f b ≤ f c) ∧
      (∀ a ∈ hs.getLast?, IsMax a) ∧
      (∀ a b, [a, b] <:+: hs → promotion (labelFn f) a = (f b : ℕ) - 1) ∧
      (∀ a ∈ hs.getLast?, promotion (labelFn f) a = Fintype.card α - 1) ∧
      ∀ x ∉ hs, promotion (labelFn f) x = (f x : ℕ) - 1 := by
  have hg := isLinearExtensionOn_univ_labelFn hf
  by_cases hne : Nonempty α
  swap
  · refine ⟨[], by simp, fun h => absurd h hne, by simp, by simp, ?_, by simp,
      fun x _ => absurd ⟨x⟩ hne⟩
    intro a b hab
    exact absurd ⟨a⟩ hne
  have hU : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  obtain ⟨ht₁, hmin⟩ := Classical.choose_spec (Finset.univ.exists_min_image (labelFn f) hU)
  set t₁ := Classical.choose (Finset.univ.exists_min_image (labelFn f) hU)
  have h0 : labelFn f t₁ = 0 := by
    obtain ⟨x, hx, hx0⟩ := hg.exists_eq hU.card_pos
    have := hmin x hx
    omega
  set hs := promotionChain Finset.univ (labelFn f) (Finset.univ : Finset α).card t₁ with hhs
  have hchain :=
    isChain_promotionChain (S := Finset.univ) (g := labelFn f) (Finset.univ : Finset α).card t₁
  rw [← hhs] at hchain
  have hlast := slideNext_eq_none_of_mem_getLast?_promotionChain hg ht₁
    (N := (Finset.univ : Finset α).card) (by omega)
  rw [← hhs] at hlast
  have hval : ∀ x, promotion (labelFn f) x =
      if x ∈ hs then nextLabel Finset.univ (labelFn f) x - 1 else labelFn f x - 1 := by
    intro x
    unfold promotion promoteOn
    rw [dif_pos hU, if_pos (Finset.mem_univ x)]
    by_cases hx : x ∈ hs
    · rw [if_pos hx, if_pos hx]
      cases h : slideNext Finset.univ (labelFn f) x <;> simp only [nextLabel, h]
    · rw [if_neg hx, if_neg hx]
  refine ⟨hs, ?_, fun _ => promotionChain_ne_nil _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [hhs, head?_promotionChain, Option.mem_some_iff] at ha
    exact ha ▸ h0
  · refine hchain.imp fun a b hab => ⟨(slideNext_eq_some hab).2, fun c hc => ?_⟩
    exact le_of_slideNext_eq_some hg hab (Finset.mem_univ c) hc
  · intro a ha
    have hn := hlast a ha
    intro b hab
    by_contra hba
    exact not_lt_of_slideNext_eq_none hg hn (Finset.mem_univ b) (lt_of_le_not_ge hab hba)
  · intro a b hab
    have hab' := List.isChain_pair.1 (hchain.infix hab)
    rw [hval, if_pos (hab.subset List.mem_cons_self)]
    simp only [nextLabel, hab', labelFn]
  · intro a ha
    rw [hval, if_pos (List.mem_of_getLast? ha)]
    simp only [nextLabel, hlast a ha, Finset.card_univ]
  · intro x hx
    rw [hval, if_neg hx]
    rfl

/-- `∂ = δ_{p-1} = τ₁ τ₂ ⋯ τ_{p-1}` on linear extensions. -/
@[enumerative_combinatorics "lem_3_20_p377_promotion_eq_delta"]
theorem promotion_labelFn_eq_tauAct {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    promotion (labelFn f) = tauAct (deltaWord (Fintype.card α - 1)) (labelFn f) := by
  rw [promotion, promoteOn_eq_tauAct_deltaWord (isLinearExtensionOn_univ_labelFn hf),
    Finset.card_univ]

/-- The promotion `f∂` of a linear extension is a linear extension. -/
@[enumerative_combinatorics "lem_3_20_p374_promotion_mem"]
theorem exists_promotion_labelFn_eq {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    ∃ f' ∈ linearExtensions α, promotion (labelFn f) = labelFn f' :=
  (isLinearExtensionOn_univ_labelFn hf).promoteOn.exists_labelFn_eq

/-- Promotion `∂ : L(P) → L(P)` is a bijection. -/
@[enumerative_combinatorics "lem_3_20_p374_promotion_bijective"]
theorem bijOn_promotion :
    Set.BijOn promotion (labelFn '' (linearExtensions α : Set (α ≃ Fin (Fintype.card α))))
      (labelFn '' (linearExtensions α : Set (α ≃ Fin (Fintype.card α)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨f', hf', h⟩ := exists_promotion_labelFn_eq hf
    exact ⟨f', hf', h.symm⟩
  · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ h
    rw [promotion_labelFn_eq_tauAct hf₁, promotion_labelFn_eq_tauAct hf₂] at h
    rw [← tauAct_reverse_tauAct (deltaWord _) (labelFn f₁), h, tauAct_reverse_tauAct]
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨f', hf', h⟩ := exists_tauAct_labelFn_eq (deltaWord (Fintype.card α - 1)).reverse hf
    refine ⟨labelFn f', ⟨f', hf', rfl⟩, ?_⟩
    rw [promotion_labelFn_eq_tauAct hf', ← h, tauAct_tauAct_reverse]

/-- The dual `f*` of a linear extension of `P` is a linear extension of `P*`. -/
@[enumerative_combinatorics "lem_3_20_p375_dual_extension_mem"]
theorem exists_dualLabel_labelFn_eq {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    ∃ f' ∈ linearExtensions αᵒᵈ, dualLabel (labelFn f) = labelFn f' := by
  refine ⟨OrderDual.ofDual.trans (f.trans Fin.revPerm), ?_, ?_⟩
  · simp only [linearExtensions, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    intro x y hxy
    change Fin.rev (f (OrderDual.ofDual x)) ≤ Fin.rev (f (OrderDual.ofDual y))
    exact Fin.rev_le_rev.mpr (hf (OrderDual.ofDual_le_ofDual.mpr hxy))
  · funext x
    simp only [dualLabel, labelFn, Equiv.trans_apply]
    have := (f (OrderDual.ofDual x)).isLt
    change _ = Fintype.card α - _
    omega

/-- `ε = γ_{p-1}` on linear extensions. -/
@[enumerative_combinatorics "lem_3_20_p377_evacuation_eq_gamma"]
theorem evacuation_labelFn_eq_tauAct {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    evacuation (labelFn f) = tauAct (gammaWord (Fintype.card α - 1)) (labelFn f) :=
  evacuateOn_eq_tauAct_gammaWord
    (isRegionLabelling_univ (Fin.val_injective.comp f.injective)
      (Fin.val_strictMono.monotone.comp (Finset.mem_filter.1 hf).2) fun x => (f x).isLt)
    Finset.card_univ

/-- `ε* = γ*_{p-1}` on linear extensions. -/
@[enumerative_combinatorics "lem_3_20_p377_dual_evacuation_eq_gamma_star"]
theorem dualEvacuation_labelFn_eq_tauAct {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    dualEvacuation (labelFn f) = tauAct (gammaStarWord (Fintype.card α - 1)) (labelFn f) := by
  have hlt : ∀ x, labelFn f x < Fintype.card α := fun x => (f x).isLt
  have hmono : Monotone (labelFn f) :=
    Fin.val_strictMono.monotone.comp (Finset.mem_filter.1 hf).2
  have hd : IsRegionLabelling (Finset.univ : Finset αᵒᵈ) (dualLabel (labelFn f)) := by
    refine isRegionLabelling_univ (fun x y hxy => ?_) (fun x y hxy => ?_) fun x => ?_
    · have := hlt (OrderDual.ofDual x)
      have := hlt (OrderDual.ofDual y)
      simp only [dualLabel] at hxy
      have hinj : Function.Injective (labelFn f) := Fin.val_injective.comp f.injective
      exact OrderDual.ofDual.injective (hinj (by omega))
    · have := hmono (OrderDual.ofDual_le_ofDual.2 hxy)
      simp only [dualLabel]
      omega
    · have := hlt (OrderDual.ofDual x)
      simp only [dualLabel, Fintype.card_orderDual]
      omega
  have hw : ∀ i ∈ gammaWord (Fintype.card α - 1), 0 < i ∧ i < Fintype.card α := fun i hi => by
    have := mem_gammaWord hi
    omega
  funext x
  have := tauAct_lt hlt (gammaStarWord (Fintype.card α - 1)) x
  simp only [dualEvacuation, evacuation, Fintype.card_orderDual,
    evacuateOn_eq_tauAct_gammaWord hd (by rw [Finset.card_univ, Fintype.card_orderDual]),
    tauAct_dualLabel hlt hw, map_gammaWord, dualLabel, OrderDual.ofDual_toDual]
  omega

/-- Theorem 3.20.1(a): evacuation is an involution, `ε² = 1`. -/
@[enumerative_combinatorics "thm_3_20_1a"]
theorem evacuation_evacuation_labelFn {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    evacuation (evacuation (labelFn f)) = labelFn f := by
  obtain ⟨f', hf', h⟩ := exists_tauAct_labelFn_eq (gammaWord (Fintype.card α - 1)) hf
  rw [evacuation_labelFn_eq_tauAct hf, h, evacuation_labelFn_eq_tauAct hf', ← h,
    ← tauAct_append, tauAct_eq_of_prod_eq (w' := []), tauAct_nil]
  rw [List.map_append, List.prod_append, ← pow_two, prod_gammaWord_sq isTauFamily_tauOp,
    List.map_nil, List.prod_nil]

/-- Theorem 3.20.1(b): `∂^p = εε*`, that is `f∂^p = (fε)ε*`. -/
@[enumerative_combinatorics "thm_3_20_1b"]
theorem promotion_iterate_card_labelFn {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    promotion^[Fintype.card α] (labelFn f) = dualEvacuation (evacuation (labelFn f)) := by
  have hiter : ∀ n (f : α ≃ Fin (Fintype.card α)), f ∈ linearExtensions α →
      promotion^[n] (labelFn f) = (tauAct (deltaWord (Fintype.card α - 1)))^[n] (labelFn f) := by
    intro n
    induction n with
    | zero => intro f _; rfl
    | succ n ih =>
      intro f hf
      obtain ⟨f', hf', h⟩ := exists_promotion_labelFn_eq hf
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h, ih f' hf', ← h,
        promotion_labelFn_eq_tauAct hf]
  obtain ⟨f', hf', h⟩ := exists_tauAct_labelFn_eq (gammaWord (Fintype.card α - 1)) hf
  rw [hiter _ f hf, tauAct_iterate, evacuation_labelFn_eq_tauAct hf, h,
    dualEvacuation_labelFn_eq_tauAct hf', ← h, ← tauAct_append, tauAct_eq_unop_prod,
    List.map_append, List.prod_append, ← prod_deltaWord_pow isTauFamily_tauOp]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · simp [h0, deltaWord]
  · rw [Nat.sub_add_cancel h0]

/-- Theorem 3.20.1(c): `∂ε = ε∂⁻¹`, in the form `f∂ε∂ = fε`. -/
@[enumerative_combinatorics "thm_3_20_1c"]
theorem promotion_evacuation_promotion_labelFn {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    promotion (evacuation (promotion (labelFn f))) = evacuation (labelFn f) := by
  obtain ⟨f₁, hf₁, h₁⟩ := exists_promotion_labelFn_eq hf
  obtain ⟨f₂, hf₂, h₂⟩ := exists_tauAct_labelFn_eq (gammaWord (Fintype.card α - 1)) hf₁
  rw [h₁, evacuation_labelFn_eq_tauAct hf₁, h₂, promotion_labelFn_eq_tauAct hf₂, ← h₂, ← h₁,
    promotion_labelFn_eq_tauAct hf, evacuation_labelFn_eq_tauAct hf, ← tauAct_append,
    ← tauAct_append, tauAct_eq_of_prod_eq]
  simp only [List.map_append, List.prod_append]
  rw [← mul_assoc, prod_deltaWord_mul_prod_gammaWord isTauFamily_tauOp, inv_mul_cancel_right]

end LinearExtensions

end EnumerativeCombinatorics
