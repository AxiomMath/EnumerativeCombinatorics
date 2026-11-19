/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.FiniteFieldMatrix.SubspaceCount
public import EnumerativeCombinatorics.Counting.SetPartition
public import EnumerativeCombinatorics.Poset.Graded
public import EnumerativeCombinatorics.Definitions

/-!
# Ranks and rank-generating functions of the basic posets (p. 281)

The table on p. 281 of Stanley, *Enumerative Combinatorics* Vol. 1: the chain `n`, the boolean
algebra `B_n`, the partition lattice `Π_n` and the subspace lattice `B_n(q)` are graded, with the
stated rank functions and rank-generating functions.

## Main results

* `isGradedOfRank_fin`, `posetRank_fin`, `rankGenFun_fin`: the chain `n` (`Fin n`).
* `isGradedOfRank_finset`, `posetRank_finset`, `rankGenFun_finset`: the boolean algebra
  `B_n` (`Finset (Fin n)`).
* `isGradedOfRank_finpartition`, `posetRank_finpartition`, `rankGenFun_finpartition`: the
  partition lattice `Π_n` (`Finpartition (univ : Finset (Fin n))`).
* `isGradedOfRank_submodule`, `posetRank_submodule`, `rankGenFun_submodule`: the lattice
  `B_n(q)` of subspaces of `𝔽_q^n` (`Submodule F (Fin n → F)`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

/-! ### The chain `n` -/

/-- The chain `n = {1, …, n}` (`n ≥ 1`) is graded of rank `n - 1`. -/
@[enumerative_combinatorics "lem_3_1_p281_chain_graded"]
theorem isGradedOfRank_fin {n : ℕ} (hn : 1 ≤ n) : IsGradedOfRank (Fin n) (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- A minimal element is `0`, a cover raises the value by one, a maximal element is `n - 1`.
  have hmin : ∀ s : Fin n, IsMin s → s.val = 0 := fun s h => by
    by_contra h'
    have := h (show (⟨s.val - 1, by omega⟩ : Fin n) ≤ s from Fin.le_def.2 (by simp))
    rw [Fin.le_def] at this
    simp at this
    omega
  have hcov : ∀ s t : Fin n, s ⋖ t → t.val = s.val + 1 := fun s t h => by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq] at h
    omega
  have hmax : ∀ s : Fin n, IsMax s → s.val = n - 1 := fun s h => by
    by_contra h'
    have := s.isLt
    have := h (show s ≤ (⟨s.val + 1, by omega⟩ : Fin n) from Fin.le_def.2 (by simp))
    rw [Fin.le_def] at this
    simp at this
  exact (isGradedOfRank_of_rankFn (fun i : Fin n => i.val) hmin hcov hmax).1

/-- If `f : α → ℕ` is strictly monotone and every `x` with `f x ≠ 0` lies above some `y` with
`f y + 1 = f x`, then `f` is the height function. -/
theorem height_eq_of_strictMono {α : Type*} [Preorder α] (f : α → ℕ) (hf : StrictMono f)
    (hex : ∀ x, f x ≠ 0 → ∃ y < x, f y + 1 = f x) (x : α) : Order.height x = f x := by
  induction h : f x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst h
    apply le_antisymm
    · rw [Order.height_le_coe_iff]
      intro y hy
      rw [ih (f y) (hf hy) y rfl]
      exact_mod_cast hf hy
    · rcases eq_or_ne (f x) 0 with h0 | h0
      · simp [h0]
      obtain ⟨y, hy, hfy⟩ := hex x h0
      have hy' := ih (f y) (by omega) y rfl
      have := Order.height_strictMono hy (by simp [hy'])
      rw [hy'] at this
      rw [← hfy]
      push_cast
      exact Order.add_one_le_of_lt this

/-- In the chain `n`, the element `t` has rank `t - 1`; with `0`-based labels, `i` has rank
`i`. -/
@[enumerative_combinatorics "lem_3_1_p281_chain_rank"]
theorem posetRank_fin {n : ℕ} (i : Fin n) : posetRank i = i.val := by
  rw [posetRank, height_eq_of_strictMono (fun i : Fin n => i.val) (fun _ _ h => h) _ i,
    ENat.toNat_natCast]
  intro x hx
  exact ⟨⟨x.val - 1, by omega⟩, Fin.lt_def.2 (by simp; omega), by simp; omega⟩

/-- `F(n, x) = (n)ₓ = 1 + x + ⋯ + x^{n-1}`. -/
@[enumerative_combinatorics "lem_3_1_p281_chain_rgf"]
theorem rankGenFun_fin (R : Type*) [Semiring R] (n : ℕ) : rankGenFun R (Fin n) = qNat R n := by
  simp only [rankGenFun, posetRank_fin, qNat]
  exact Fin.sum_univ_eq_sum_range (fun i => (X : R[X]) ^ i) n

/-! ### The boolean algebra `B_n` -/

/-- The boolean algebra `B_n` is graded of rank `n`. -/
@[enumerative_combinatorics "lem_3_1_p281_boolean_graded"]
theorem isGradedOfRank_finset (n : ℕ) : IsGradedOfRank (Finset (Fin n)) n := by
  refine (isGradedOfRank_of_rankFn (fun T : Finset (Fin n) => #T) ?_ ?_ ?_).1
  · intro s h
    rw [isMin_iff_eq_bot.1 h]
    rfl
  · intro s t h
    obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
    exact card_insert_of_notMem ha
  · intro s h
    rw [isMax_iff_eq_top.1 h]
    simp

/-- In `B_n`, a subset `T` has rank `#T`. -/
@[enumerative_combinatorics "lem_3_1_p281_boolean_rank"]
theorem posetRank_finset {n : ℕ} (T : Finset (Fin n)) : posetRank T = #T := by
  rw [posetRank, height_eq_of_strictMono (fun T : Finset (Fin n) => #T)
    (fun _ _ h => card_lt_card h) _ T, ENat.toNat_natCast]
  intro x hx
  obtain ⟨a, ha⟩ := card_pos.1 (Nat.pos_of_ne_zero hx)
  exact ⟨x.erase a, erase_ssubset ha, card_erase_add_one ha⟩

/-- `F(B_n, x) = (1 + x)ⁿ`. -/
@[enumerative_combinatorics "lem_3_1_p281_boolean_rgf"]
theorem rankGenFun_finset (R : Type*) [Semiring R] (n : ℕ) :
    rankGenFun R (Finset (Fin n)) = (1 + X) ^ n := by
  simp only [rankGenFun, posetRank_finset]
  rw [← powerset_univ, sum_powerset_apply_card, card_univ, Fintype.card_fin,
    add_comm (1 : R[X]), (Commute.one_right X).add_pow]
  refine sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul, one_pow, mul_one, Nat.cast_comm]

/-! ### The partition lattice `Π_n` -/

/-- If `P < Q` in the refinement order, some part of `Q` contains two distinct parts of `P`. -/
private lemma Finpartition.exists_two_parts_subset_of_lt {α : Type*} [DecidableEq α]
    {s : Finset α} {P Q : Finpartition s} (h : P < Q) :
    ∃ b₁ ∈ P.parts, ∃ b₂ ∈ P.parts, b₁ ≠ b₂ ∧ ∃ c ∈ Q.parts, b₁ ⊆ c ∧ b₂ ⊆ c := by
  obtain ⟨c, hcQ, hcP⟩ : ∃ c ∈ Q.parts, c ∉ P.parts := by
    by_contra! H
    exact h.ne (le_antisymm h.le fun c hc => ⟨c, H c hc, le_rfl⟩)
  obtain ⟨b₁, hb₁, hb₁c⟩ := Finpartition.exists_le_of_le h.le hcQ
  have hne : b₁ ≠ c := fun e => hcP (e ▸ hb₁)
  obtain ⟨x, hxc, hxb₁⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hb₁c hne)
  have hxs : x ∈ s := Q.subset hcQ hxc
  obtain ⟨c', hc', hc'le⟩ := h.le (P.part_mem.2 hxs)
  obtain rfl : c' = c := Q.eq_of_mem_parts hc' hcQ (hc'le (P.mem_part hxs)) hxc
  exact ⟨b₁, hb₁, P.part x, P.part_mem.2 hxs, fun e => hxb₁ (e ▸ P.mem_part hxs), c', hc',
    hb₁c, hc'le⟩

/-- Merging two distinct parts `b₁, b₂` of `P` gives a partition `τ ≥ P` with one part fewer;
it lies below every `Q ≥ P` having a part that contains both `b₁` and `b₂`. -/
private lemma Finpartition.exists_merge {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (h : P ≤ Q) {b₁ b₂ c : Finset α} (hb₁ : b₁ ∈ P.parts)
    (hb₂ : b₂ ∈ P.parts) (hne : b₁ ≠ b₂) (hc : c ∈ Q.parts) (h₁ : b₁ ⊆ c) (h₂ : b₂ ⊆ c) :
    ∃ τ : Finpartition s, P ≤ τ ∧ τ ≤ Q ∧ #τ.parts + 1 = #P.parts := by
  set R := (P.parts.erase b₁).erase b₂ with hR
  have hRP : ∀ t ∈ R, t ∈ P.parts ∧ t ≠ b₁ ∧ t ≠ b₂ := by
    intro t ht
    simp only [hR, mem_erase] at ht
    exact ⟨ht.2.2, ht.2.1, ht.1⟩
  have hmemR : ∀ t ∈ P.parts, t ≠ b₁ → t ≠ b₂ → t ∈ R := by
    intro t ht h1 h2
    simp only [hR, mem_erase]
    exact ⟨h2, h1, ht⟩
  obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hb₁
  have hnot : b₁ ∪ b₂ ∉ R := by
    intro hu
    obtain ⟨hu, h1, -⟩ := hRP _ hu
    exact h1 (P.eq_of_mem_parts hu hb₁ (mem_union_left _ hy) hy)
  refine ⟨Finpartition.ofExistsUnique (insert (b₁ ∪ b₂) R) ?_ ?_ ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact union_subset (P.subset hb₁) (P.subset hb₂)
    · exact P.subset (hRP p hp).1
  · intro a ha
    by_cases hab : a ∈ b₁ ∪ b₂
    · refine ⟨b₁ ∪ b₂, ⟨mem_insert_self _ _, hab⟩, ?_⟩
      rintro t ⟨ht, hat⟩
      rcases mem_insert.1 ht with rfl | ht
      · rfl
      · exfalso
        obtain ⟨htP, h1, h2⟩ := hRP t ht
        rcases mem_union.1 hab with h | h
        · exact h1 (P.eq_of_mem_parts htP hb₁ hat h)
        · exact h2 (P.eq_of_mem_parts htP hb₂ hat h)
    · have hpa := P.mem_part ha
      refine ⟨P.part a, ⟨mem_insert_of_mem (hmemR _ (P.part_mem.2 ha) ?_ ?_), hpa⟩, ?_⟩
      · rintro e
        exact hab (mem_union_left _ (e ▸ hpa))
      · rintro e
        exact hab (mem_union_right _ (e ▸ hpa))
      · rintro t ⟨ht, hat⟩
        rcases mem_insert.1 ht with rfl | ht
        · exact absurd hat hab
        · exact (P.part_eq_of_mem (hRP t ht).1 hat).symm
  · intro he
    rcases mem_insert.1 he with he | he
    · have := mem_union_left b₂ hy
      rw [← he] at this
      exact absurd this (notMem_empty _)
    · exact P.empty_notMem_parts (hRP _ he).1
  · intro d hd
    by_cases h1 : d = b₁
    · exact ⟨b₁ ∪ b₂, mem_insert_self _ _, h1 ▸ subset_union_left⟩
    by_cases h2 : d = b₂
    · exact ⟨b₁ ∪ b₂, mem_insert_self _ _, h2 ▸ subset_union_right⟩
    exact ⟨d, mem_insert_of_mem (hmemR d hd h1 h2), le_rfl⟩
  · intro t ht
    rw [Finpartition.ofExistsUnique_parts] at ht
    rcases mem_insert.1 ht with rfl | ht
    · exact ⟨c, hc, union_subset h₁ h₂⟩
    · exact h (hRP t ht).1
  · have hb₂' : b₂ ∈ P.parts.erase b₁ := mem_erase.2 ⟨hne.symm, hb₂⟩
    have e1 := card_erase_of_mem hb₁
    have e2 := card_erase_of_mem hb₂'
    have e3 : 0 < #(P.parts.erase b₁) := card_pos.2 ⟨b₂, hb₂'⟩
    rw [Finpartition.ofExistsUnique_parts, card_insert_of_notMem hnot, hR, e2, e1]
    rw [e1] at e3
    omega

/-- `Π_n` is graded of rank `n - 1`, with rank function `π ↦ n - #π`. -/
private lemma isGradedOfRank_finpartition_and_posetRank (n : ℕ) :
    IsGradedOfRank (Finpartition (univ : Finset (Fin n))) (n - 1) ∧
      ∀ π : Finpartition (univ : Finset (Fin n)), posetRank π = n - #π.parts := by
  refine isGradedOfRank_of_rankFn
    (fun π : Finpartition (univ : Finset (Fin n)) => n - #π.parts) ?_ ?_ ?_
  · intro π hπ
    rw [hπ.eq_bot, Finpartition.card_bot, card_univ, Fintype.card_fin, Nat.sub_self]
  · intro π σ h
    -- `π ⋖ σ` forces `σ` to have exactly one part fewer than `π`: it merges two parts of `π`.
    have h1 : #σ.parts + 1 = #π.parts := by
      obtain ⟨b₁, hb₁, b₂, hb₂, hne, c, hc, h₁, h₂⟩ :=
        Finpartition.exists_two_parts_subset_of_lt h.lt
      obtain ⟨τ, hπτ, hτσ, hcard⟩ := Finpartition.exists_merge h.lt.le hb₁ hb₂ hne hc h₁ h₂
      have hπτ' : π < τ := lt_of_le_of_ne hπτ (by rintro rfl; omega)
      obtain rfl : τ = σ := by
        by_contra hne'
        exact h.2 hπτ' (lt_of_le_of_ne hτσ hne')
      exact hcard
    have h2 := π.card_parts_le_card
    rw [card_univ, Fintype.card_fin] at h2
    omega
  · intro π hπ
    rw [hπ.eq_top]
    have h1 : #(⊤ : Finpartition (univ : Finset (Fin n))).parts ≤ 1 :=
      (card_le_card (Finpartition.parts_top_subset _)).trans (card_singleton _).le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h2 : 0 < #(⊤ : Finpartition (univ : Finset (Fin n))).parts :=
        card_pos.2 (Finpartition.parts_nonempty _ (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).ne_empty)
      omega

/-- The partition lattice `Π_n` is graded of rank `n - 1`. -/
@[enumerative_combinatorics "lem_3_1_p281_partition_graded"]
theorem isGradedOfRank_finpartition (n : ℕ) :
    IsGradedOfRank (Finpartition (univ : Finset (Fin n))) (n - 1) :=
  (isGradedOfRank_finpartition_and_posetRank n).1

/-- In `Π_n`, a partition `π` has rank `n - #π`, `#π` its number of blocks. -/
@[enumerative_combinatorics "lem_3_1_p281_partition_rank"]
theorem posetRank_finpartition {n : ℕ} (π : Finpartition (univ : Finset (Fin n))) :
    posetRank π = n - #π.parts :=
  (isGradedOfRank_finpartition_and_posetRank n).2 π

/-- `F(Π_n, x) = ∑_{i=0}^{n-1} S(n, n - i) xⁱ` (`n ≥ 1`). -/
@[enumerative_combinatorics "lem_3_1_p281_partition_rgf"]
theorem rankGenFun_finpartition (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    rankGenFun R (Finpartition (univ : Finset (Fin n))) =
      ∑ i ∈ range n, (Nat.stirlingSecond n (n - i) : R[X]) * X ^ i := by
  unfold rankGenFun
  simp_rw [posetRank_finpartition]
  rw [← sum_fiberwise_of_maps_to (g := fun π : Finpartition (univ : Finset (Fin n)) => #π.parts)
    (t := range (n + 1)) fun π _ => mem_range.2 (Nat.lt_succ_of_le (by
      simpa using π.card_parts_le_card))]
  have key : ∀ k ∈ range (n + 1),
      ∑ π : Finpartition (univ : Finset (Fin n)) with #π.parts = k,
        (X : R[X]) ^ (n - #π.parts) =
        (Nat.stirlingSecond n k : R[X]) * X ^ (n - k) := by
    intro k _
    rw [sum_congr rfl fun π hπ => by rw [(mem_filter.1 hπ).2], sum_const,
      card_finpartition_parts_eq_stirlingSecond, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_congr rfl key, ← sum_range_reflect, sum_range_succ]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 + 1 - 1 - (m + 1) = 0 by omega, Nat.stirlingSecond_succ_zero, Nat.cast_zero,
    zero_mul, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [show m + 1 + 1 - 1 - i = m + 1 - i by omega, show m + 1 - (m + 1 - i) = i by omega]

/-! ### The subspace lattice `B_n(q)` -/

/-- A bounded poset (possibly infinite) is graded of rank `n` as soon as it carries a strictly
monotone `ρ : α → ℕ` with `ρ ⊥ = 0`, `ρ ⊤ = n`, such that any `a < b` with `ρ a + 1 < ρ b` has an
element strictly between them. -/
theorem isGradedOfRank_of_strictMono {α : Type*} [PartialOrder α] [BoundedOrder α] {n : ℕ}
    (ρ : α → ℕ) (hρ : StrictMono ρ) (hbot : ρ ⊥ = 0) (htop : ρ ⊤ = n)
    (hgap : ∀ a b : α, a < b → ρ a + 1 < ρ b → ∃ c, a < c ∧ c < b) :
    IsGradedOfRank α n := by
  intro C hC
  have hle : ∀ x ∈ C, ∀ y ∈ C, ρ x ≤ ρ y → x ≤ y := by
    intro x hx y hy hxy
    rcases hC.1.total hx hy with h | h
    · exact h
    · rcases h.lt_or_eq with h | h
      · exact absurd (hρ h) (by omega)
      · exact h.ge
  have hinj : Set.InjOn ρ C := fun x hx y hy hxy =>
    le_antisymm (hle x hx y hy hxy.le) (hle y hy x hx hxy.ge)
  have hsub : ρ '' C ⊆ Set.Iic n := by
    rintro _ ⟨x, -, rfl⟩
    exact htop ▸ hρ.monotone le_top
  have hfin : C.Finite := Set.Finite.of_finite_image ((Set.finite_Iic n).subset hsub) hinj
  have himg : ρ '' C = Set.Iic n := by
    refine hsub.antisymm fun k hk => by_contra fun hkC => ?_
    have hk0 : k ≠ 0 := fun h => hkC ⟨⊥, hC.bot_mem, h ▸ hbot⟩
    have hkn : k ≠ n := fun h => hkC ⟨⊤, hC.top_mem, h ▸ htop⟩
    have hkn' : k < n := lt_of_le_of_ne hk hkn
    obtain ⟨a, ⟨haC, hak⟩, ha⟩ := (hfin.subset (Set.sep_subset C fun x => ρ x < k)
      ).exists_maximalFor ρ _ ⟨⊥, hC.bot_mem, by omega⟩
    obtain ⟨b, ⟨hbC, hbk⟩, hb⟩ := (hfin.subset (Set.sep_subset C fun x => k < ρ x)
      ).exists_minimalFor ρ _ ⟨⊤, hC.top_mem, by omega⟩
    have key : ∀ x ∈ C, ρ x ≤ ρ a ∨ ρ b ≤ ρ x := by
      intro x hx
      rcases lt_trichotomy (ρ x) k with h | h | h
      · left
        by_contra h'
        exact h' (ha ⟨hx, h⟩ (by omega))
      · exact absurd ⟨x, hx, h⟩ hkC
      · right
        by_contra h'
        exact h' (hb ⟨hx, h⟩ (by omega))
    have hab : a < b := lt_of_le_of_ne (hle a haC b hbC (by omega)) fun h => by
      subst h; omega
    obtain ⟨c, hac, hcb⟩ := hgap a b hab (by omega)
    have hcC : c ∉ C := fun hc => by
      have := hρ hac
      have := hρ hcb
      rcases key c hc with h | h <;> omega
    have hch : IsChain (· ≤ ·) (insert c C) := hC.1.insert fun x hx _ => by
      rcases key x hx with h | h
      · exact Or.inr ((hle x hx a haC h).trans hac.le)
      · exact Or.inl (hcb.le.trans (hle b hbC x hx h))
    exact hcC (hC.2 hch (Set.subset_insert c C) ▸ Set.mem_insert c C)
  rw [← hinj.encard_image, himg, ← Finset.coe_Iic, Set.encard_coe_eq_coe_finsetCard]
  simp

/-- The lattice of subspaces of `Fⁿ` is graded of rank `n` (for any field `F`). -/
@[enumerative_combinatorics "lem_3_1_p281_subspace_graded"]
theorem isGradedOfRank_submodule (F : Type*) [Field F] (n : ℕ) :
    IsGradedOfRank (Submodule F (Fin n → F)) n := by
  refine isGradedOfRank_of_strictMono (fun W => Module.finrank F W)
    (fun _ _ h => Submodule.finrank_lt_finrank_of_lt h) (finrank_bot F _) (by simp) ?_
  intro a b hab hfr
  obtain ⟨v, hvb, hva⟩ := SetLike.exists_of_lt hab
  refine ⟨a ⊔ Submodule.span F {v}, ?_, lt_of_le_of_ne ?_ fun h => ?_⟩
  · rw [sup_comm]; exact (Submodule.covBy_span_singleton_sup hva).lt
  · exact sup_le hab.le ((Submodule.span_singleton_le_iff_mem _ _).2 hvb)
  · have := Submodule.finrank_sup_span_singleton hva
    rw [h] at this
    omega

/-- In the lattice of subspaces of `Fⁿ`, a subspace `W` has rank `dim W` (for any field `F`). -/
@[enumerative_combinatorics "lem_3_1_p281_subspace_rank"]
theorem posetRank_submodule {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    posetRank W = Module.finrank F W := by
  rw [posetRank, ← Module.length_submodule, Module.length_eq_finrank]
  simp

/-- `F(B_n(q), x) = ∑_{i=0}^{n} (n choose i)_q xⁱ`, `q = #F`. -/
@[enumerative_combinatorics "lem_3_1_p281_subspace_rgf"]
theorem rankGenFun_submodule (R : Type*) [Semiring R] (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [Fintype (Submodule F (Fin n → F))] :
    rankGenFun R (Submodule F (Fin n → F)) =
      ∑ i ∈ range (n + 1), (((qBinom ℕ n i).eval (Fintype.card F) : ℕ) : R[X]) * X ^ i := by
  classical
  rw [rankGenFun, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (n + 1))
    (g := fun W : Submodule F (Fin n → F) => Module.finrank F W)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← card_finrank_eq_qBinom_eval, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [posetRank_submodule, (Finset.mem_filter.1 hW).2]
  · intro W _
    have := Submodule.finrank_le W
    simp only [Module.finrank_fin_fun] at this
    exact Finset.mem_range.2 (by omega)

end EnumerativeCombinatorics
