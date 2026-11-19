/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Graded
public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.Poset.MaximalChain
public import EnumerativeCombinatorics.FiniteFieldMatrix.SubspaceChains
public import EnumerativeCombinatorics.IncidenceAlgebra.SemimodularMoebius
public import EnumerativeCombinatorics.IncidenceAlgebra.ZetaPolynomial

/-!
# Binomial posets and generating functions (Section 3.18)

Maximal chains of intervals, the elementary properties of the factorial function of a binomial
poset, the number `(n i)_P` of elements of rank `i` in an `n`-interval (3.89), the convolution
formula (3.90), the reduced incidence algebra `R(P)` and its isomorphism with `K⟦x⟧`
(Theorem 3.18.4), inverses in `R(P)` (Proposition 3.18.5), the Möbius function of a binomial
poset (3.91), and the binomial posets `B(q)` and `P^(k)` of Example 3.18.3(c),(f)
(Stanley, *Enumerative Combinatorics* Vol. 1, Section 3.18, pp. 364-370).

Values `f(n)` of a reduced incidence function are passed as sequences, with a hypothesis tying
them to the poset; the binomial coefficients `(n i)_P` appear as the exact natural-number
quotients `B(n) / (B(i) B(n - i))`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

/-! ### Maximal chains and lengths of intervals -/

section Chains

variable {α : Type*} [PartialOrder α]

/-- In a nonempty poset whose strictly increasing series have bounded length, the Krull
dimension is the length `posetLength`. -/
theorem krullDim_eq_posetLength_of_forall_length_le {β : Type*} [PartialOrder β] [Nonempty β]
    {N : ℕ} (hN : ∀ p : LTSeries β, p.length ≤ N) : Order.krullDim β = posetLength β := by
  have h1 : (0 : WithBot ℕ∞) ≤ Order.krullDim β := Order.krullDim_nonneg
  have h2 : Order.krullDim β ≤ N := iSup_le fun p => by exact_mod_cast hN p
  unfold posetLength
  generalize Order.krullDim β = d at h1 h2 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h1 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      rw [← WithBot.coe_natCast, WithBot.coe_le_coe] at h2
      simp at h2
    | coe k => simp

/-- When strictly increasing series have bounded length, each has length at most
`posetLength`. -/
theorem length_le_posetLength {β : Type*} [PartialOrder β] {N : ℕ}
    (hN : ∀ p : LTSeries β, p.length ≤ N) (p : LTSeries β) : p.length ≤ posetLength β := by
  have : Nonempty β := ⟨p.head⟩
  have h := Order.LTSeries.length_le_krullDim p
  rw [krullDim_eq_posetLength_of_forall_length_le hN] at h
  exact_mod_cast h

/-- When strictly increasing series have bounded length, some series has length
`posetLength`. -/
theorem exists_length_eq_posetLength {β : Type*} [PartialOrder β] [Nonempty β] {N : ℕ}
    (hN : ∀ p : LTSeries β, p.length ≤ N) : ∃ p : LTSeries β, p.length = posetLength β :=
  Order.le_krullDim_iff.1 (krullDim_eq_posetLength_of_forall_length_le hN).ge

/-- A poset in which every maximal chain has `m + 1` elements has length `m`. -/
@[enumerative_combinatorics "lem_3_18_p366_length_of_graded"]
theorem posetLength_eq_of_isGradedOfRank {R : Type*} [PartialOrder R] {m : ℕ}
    (h : IsGradedOfRank R m) : posetLength R = m := by
  classical
  obtain ⟨M, hM, -⟩ := (IsChain.empty (r := (· ≤ · : R → R → Prop))).exists_maxChain
  have hcard := h M hM
  let := hM.1.linearOrder
  let := (Set.finite_of_encard_eq_coe hcard).fintype
  have hc : Fintype.card M = m + 1 := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hcard
    exact_mod_cast hcard
  have hN : ∀ p : LTSeries R, p.length ≤ m := fun p => by
    obtain ⟨M', hM', hsub⟩ := p.strictMono.monotone.isChain_range.exists_maxChain
    have h1 := Set.encard_le_encard hsub
    rw [h M' hM', ← Set.image_univ, p.strictMono.injective.encard_image, Set.encard_univ] at h1
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
    have h' : p.length + 1 ≤ m + 1 := by exact_mod_cast h1
    omega
  let e := Fintype.orderIsoFinOfCardEq M hc
  have : Nonempty R := ⟨(e 0 : R)⟩
  obtain ⟨q, hq⟩ := exists_length_eq_posetLength hN
  exact le_antisymm (hq ▸ hN q) (length_le_posetLength hN
    (LTSeries.mk m (fun i => (e i : R)) fun i j hij => Subtype.coe_lt_coe.2 (e.strictMono hij)))

/-- In a locally finite poset, for `s ≤ t` the interval `[s,t]` has length `0` exactly when
`s = t`. -/
@[enumerative_combinatorics "lem_3_18_p366_length_eq_zero_iff"]
theorem intervalLength_eq_zero_iff [LocallyFiniteOrder α] {s t : α} (hst : s ≤ t) :
    intervalLength s t = 0 ↔ s = t := by
  have := Fintype.ofFinite (Set.Icc s t)
  have hN : ∀ p : LTSeries (Set.Icc s t), p.length ≤ Fintype.card (Set.Icc s t) :=
    fun p => p.length_lt_card.le
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hne
    let a : Set.Icc s t := ⟨s, le_rfl, hst⟩
    let b : Set.Icc s t := ⟨t, hst, le_rfl⟩
    have hlt : a < b := lt_of_le_of_ne hst fun e => hne (congrArg Subtype.val e)
    have h1 : 0 + 1 ≤ intervalLength s t :=
      length_le_posetLength hN ((RelSeries.singleton _ a).snoc b hlt)
    omega
  · rintro rfl
    have : Unique (Set.Icc s s) := by
      rw [Set.Icc_self]
      infer_instance
    obtain ⟨p, hp⟩ := exists_length_eq_posetLength hN
    have h1 := p.length_lt_card
    rw [Fintype.card_unique, hp] at h1
    rw [intervalLength]
    omega

/-- If `C` is a maximal chain of `[s,t]` containing `u`, then the elements of `C` lying in
`[s,u]` form a maximal chain of `[s,u]`. -/
@[enumerative_combinatorics "lem_3_18_p366_max_chain_inter"]
theorem isMaxChain_preimage_inclusion_Icc {s u t : α} (hut : u ≤ t) {C : Set (Set.Icc s t)}
    (hC : IsMaxChain (· ≤ ·) C) (hu : ∃ c ∈ C, (c : α) = u) :
    IsMaxChain (· ≤ ·) (Set.inclusion (Set.Icc_subset_Icc_right hut) ⁻¹' C) := by
  obtain ⟨c, hcC, rfl⟩ := hu
  refine ⟨hC.1.preimage _ _ _ (Set.inclusion_injective _) fun x y h => h, fun D hD hsub => ?_⟩
  refine hsub.antisymm fun y hy => IsMaxChain.mem_of_forall_comparable hC fun d hd => ?_
  rcases hC.1.total hd hcC with hdc | hcd
  · have hdD : (⟨d, d.2.1, hdc⟩ : Set.Icc s (c : α)) ∈ D := hsub hd
    exact hD.total hdD hy
  · exact Or.inr (le_trans (show (y : α) ≤ c from y.2.2) hcd)

/-- The union of a maximal chain of `[s,u]` and a maximal chain of `[u,t]` is a maximal chain
of `[s,t]`. -/
@[enumerative_combinatorics "lem_3_18_p366_max_chain_union"]
theorem isMaxChain_image_inclusion_union {s u t : α} (hsu : s ≤ u) (hut : u ≤ t)
    {C₁ : Set (Set.Icc s u)} {C₂ : Set (Set.Icc u t)} (h₁ : IsMaxChain (· ≤ ·) C₁)
    (h₂ : IsMaxChain (· ≤ ·) C₂) :
    IsMaxChain (· ≤ ·) (Set.inclusion (Set.Icc_subset_Icc_right hut) '' C₁ ∪
      Set.inclusion (Set.Icc_subset_Icc_left hsu) '' C₂) := by
  set i₁ := Set.inclusion (Set.Icc_subset_Icc_right hut)
  set i₂ := Set.inclusion (Set.Icc_subset_Icc_left hsu)
  have hchain : IsChain (· ≤ ·) (i₁ '' C₁ ∪ i₂ '' C₂) := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) -
    · exact h₁.1.total ha hb
    · exact Or.inl (show (a : α) ≤ b from a.2.2.trans b.2.1)
    · exact Or.inr (show (b : α) ≤ a from b.2.2.trans a.2.1)
    · exact h₂.1.total ha hb
  refine ⟨hchain, fun E hE hsub => hsub.antisymm fun y hy => ?_⟩
  have hcomp : ∀ x ∈ i₁ '' C₁ ∪ i₂ '' C₂, x ≤ y ∨ y ≤ x := fun x hx => hE.total (hsub hx) hy
  have hu₁ : (⟨u, hsu, le_rfl⟩ : Set.Icc s u) ∈ C₁ :=
    IsMaxChain.mem_of_forall_comparable h₁ fun c _ => Or.inl c.2.2
  rcases hcomp _ (Or.inl ⟨_, hu₁, rfl⟩) with huy | hyu
  · refine Or.inr ⟨⟨y, huy, y.2.2⟩, IsMaxChain.mem_of_forall_comparable h₂ fun c hc => ?_, rfl⟩
    exact hcomp _ (Or.inr ⟨c, hc, rfl⟩)
  · refine Or.inl ⟨⟨y, y.2.1, hyu⟩, IsMaxChain.mem_of_forall_comparable h₁ fun c hc => ?_, rfl⟩
    exact hcomp _ (Or.inl ⟨c, hc, rfl⟩)

end Chains

/-! ### Binomial posets -/

section Binomial

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α] {B : ℕ → ℕ}

/-- In a binomial poset, lengths of intervals are additive: `ℓ(s,u) + ℓ(u,t) = ℓ(s,t)` for
`s ≤ u ≤ t`. -/
@[enumerative_combinatorics "lem_3_18_p366_length_add"]
theorem IsBinomialPoset.intervalLength_add (hP : IsBinomialPoset α B) {s u t : α}
    (hsu : s ≤ u) (hut : u ≤ t) :
    intervalLength s u + intervalLength u t = intervalLength s t := by
  obtain ⟨C₁, hC₁, -⟩ :=
    (IsChain.empty (r := ((· ≤ ·) : Set.Icc s u → Set.Icc s u → Prop))).exists_maxChain
  obtain ⟨C₂, hC₂, -⟩ :=
    (IsChain.empty (r := ((· ≤ ·) : Set.Icc u t → Set.Icc u t → Prop))).exists_maxChain
  have h := Set.encard_union_add_encard_inter (Set.inclusion (Set.Icc_subset_Icc_right hut) '' C₁)
    (Set.inclusion (Set.Icc_subset_Icc_left hsu) '' C₂)
  rw [hP.isGradedOfRank_Icc s t (hsu.trans hut) _
      (isMaxChain_image_inclusion_union hsu hut hC₁ hC₂),
    image_inter_image_eq_singleton hsu hut hC₁ hC₂, Set.encard_singleton,
    (Set.inclusion_injective _).encard_image, (Set.inclusion_injective _).encard_image,
    hP.isGradedOfRank_Icc s u hsu _ hC₁, hP.isGradedOfRank_Icc u t hut _ hC₂] at h
  norm_cast at h
  omega

/-- In a binomial poset, a maximal chain of `[s,t]` contains exactly one element `u` with
`ℓ(s,u) = i`, for each `i ≤ ℓ(s,t)`. -/
@[enumerative_combinatorics "lem_3_18_p366_max_chain_rank"]
theorem IsBinomialPoset.existsUnique_intervalLength_eq (hP : IsBinomialPoset α B) {s t : α}
    (hst : s ≤ t) {C : Set (Set.Icc s t)} (hC : IsMaxChain (· ≤ ·) C) {i : ℕ}
    (hi : i ≤ intervalLength s t) :
    ∃! u, u ∈ C ∧ intervalLength s (u : α) = i := by
  set f : Set.Icc s t → ℕ := fun u => intervalLength s (u : α) with hf
  have hlt : ∀ a b : Set.Icc s t, a < b → f a < f b := by
    intro a b hab
    have hab' : (a : α) < b := Subtype.coe_lt_coe.2 hab
    have h1 := hP.intervalLength_add a.2.1 hab'.le
    have h2 : intervalLength (a : α) b ≠ 0 := fun h0 =>
      hab'.ne ((intervalLength_eq_zero_iff hab'.le).1 h0)
    simp only [hf]
    omega
  have hinj : Set.InjOn f C := by
    intro a ha b hb hab
    by_contra hne
    rcases hC.1 ha hb hne with h | h
    · exact (hlt a b (lt_of_le_of_ne h hne)).ne hab
    · exact (hlt b a (lt_of_le_of_ne h (Ne.symm hne))).ne hab.symm
  have hmaps : f '' C ⊆ Set.Iic (intervalLength s t) := by
    rintro _ ⟨a, -, rfl⟩
    have := hP.intervalLength_add a.2.1 a.2.2
    simp only [hf, Set.mem_Iic]
    omega
  have hcard : C.ncard = intervalLength s t + 1 := by
    have h := hP.isGradedOfRank_Icc s t hst C hC
    rw [← (Set.toFinite C).cast_ncard_eq] at h
    exact_mod_cast h
  have himage : f '' C = Set.Iic (intervalLength s t) := by
    refine Set.eq_of_subset_of_ncard_le hmaps ?_ (Set.finite_Iic _)
    rw [hinj.ncard_image, hcard]
    simp
  obtain ⟨u, huC, hu⟩ := himage.symm ▸ (Set.mem_Iic.2 hi : i ∈ Set.Iic (intervalLength s t))
  exact ⟨u, ⟨huC, hu⟩, fun v hv => hinj hv.1 huC (hv.2.trans hu.symm)⟩

/-- A binomial poset has an `n`-interval `[0̂,t]` for every `n`. -/
@[enumerative_combinatorics "lem_3_18_p366_exists_n_interval"]
theorem IsBinomialPoset.exists_intervalLength_bot_eq (hP : IsBinomialPoset α B) (n : ℕ) :
    ∃ t : α, intervalLength ⊥ t = n := by
  obtain ⟨C, hC, hCinf⟩ := hP.exists_infinite_chain
  obtain ⟨D, hDC, hDcard⟩ := hCinf.exists_subset_card_eq (n + 1)
  obtain ⟨t, htD, htmax⟩ := D.exists_maximal (by rw [← Finset.card_pos, hDcard]; omega)
  have hle : ∀ d ∈ D, d ≤ t := fun d hd =>
    (hC.total (hDC hd) (hDC htD)).elim id fun h => htmax hd h
  set E : Set (Set.Icc (⊥ : α) t) := {x | (x : α) ∈ D}
  have hEchain : IsChain (· ≤ ·) E := fun x hx y hy hxy =>
    hC (hDC hx) (hDC hy) (Subtype.coe_injective.ne hxy)
  obtain ⟨M, hM, hEM⟩ := hEchain.exists_maxChain
  have hEcard : E.encard = n + 1 := by
    have himage : Subtype.val '' E = (D : Set α) := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, bot_le, hle x hx⟩, hx, rfl⟩⟩
    rw [← Subtype.coe_injective.encard_image, himage, Set.encard_coe_eq_coe_finsetCard,
      hDcard]
    norm_cast
  have hn : n ≤ intervalLength ⊥ t := by
    have h := Set.encard_le_encard hEM
    rw [hEcard, hP.isGradedOfRank_Icc ⊥ t bot_le M hM] at h
    have h' : n + 1 ≤ intervalLength ⊥ t + 1 := by exact_mod_cast h
    omega
  obtain ⟨u, ⟨-, hu⟩, -⟩ := hP.existsUnique_intervalLength_eq bot_le hM hn
  exact ⟨u, hu⟩

/-- The factorial function of a binomial poset satisfies `B(0) = 1`. -/
theorem IsBinomialPoset.factorial_zero (hP : IsBinomialPoset α B) : B 0 = 1 := by
  rw [← Veronese.intervalLength_bot_bot (α := α), ← hP.numMaxChains_Icc ⊥ ⊥ le_rfl]
  refine numMaxChains_eq_one_of_isChain_univ fun x _ y _ hxy => absurd ?_ hxy
  exact Subtype.ext ((le_antisymm x.2.2 x.2.1).trans (le_antisymm y.2.2 y.2.1).symm)

/-- The factorial function of a binomial poset satisfies `B(1) = 1`. -/
theorem IsBinomialPoset.factorial_one (hP : IsBinomialPoset α B) : B 1 = 1 := by
  obtain ⟨t, ht⟩ := hP.exists_intervalLength_bot_eq 1
  have hB := hP.numMaxChains_Icc ⊥ t bot_le
  rw [ht] at hB
  rw [← hB]
  have key : ∀ x : Set.Icc (⊥ : α) t, (x : α) = ⊥ ∨ (x : α) = t := by
    intro x
    have h := hP.intervalLength_add x.2.1 x.2.2
    rw [ht] at h
    rcases Nat.add_eq_one_iff.1 h with ⟨h0, -⟩ | ⟨-, h0⟩
    · exact Or.inl ((intervalLength_eq_zero_iff x.2.1).1 h0).symm
    · exact Or.inr ((intervalLength_eq_zero_iff x.2.2).1 h0)
  refine numMaxChains_eq_one_of_isChain_univ (α := Set.Icc (⊥ : α) t) fun x _ y _ _ => ?_
  rcases key x with hx | hx
  · exact Or.inl (hx.trans_le bot_le)
  · exact Or.inr (y.2.2.trans_eq hx.symm)

/-- The factorial function of a binomial poset satisfies `B(0) = B(1) = 1`. -/
@[enumerative_combinatorics "lem_3_18_p366_B_zero_one"]
theorem IsBinomialPoset.factorial_zero_and_one (hP : IsBinomialPoset α B) :
    B 0 = 1 ∧ B 1 = 1 :=
  ⟨hP.factorial_zero, hP.factorial_one⟩

/-- The factorial function of a binomial poset is positive. -/
@[enumerative_combinatorics "lem_3_18_p366_B_pos"]
theorem IsBinomialPoset.factorial_pos (hP : IsBinomialPoset α B) (n : ℕ) : 0 < B n := by
  obtain ⟨t, ht⟩ := hP.exists_intervalLength_bot_eq n
  rw [← ht, ← hP.numMaxChains_Icc ⊥ t bot_le]
  exact numMaxChains_pos

omit [LocallyFiniteOrder α] [OrderBot α] in
/-- The maximal chains of `[s,t]` through `u` correspond to the pairs of maximal chains of
`[s,u]` and `[u,t]`. -/
theorem natCard_isMaxChain_mem_eq_mul {s u t : α} (hsu : s ≤ u) (hut : u ≤ t) :
    Nat.card {C : Set (Set.Icc s t) // IsMaxChain (· ≤ ·) C ∧ ∃ c ∈ C, (c : α) = u} =
      numMaxChains (Set.Icc s u) * numMaxChains (Set.Icc u t) := by
  rw [numMaxChains, numMaxChains, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun C => (⟨_, isMaxChain_preimage_inclusion_Icc_left hut C.2.1
          C.2.2.choose_spec.1 C.2.2.choose_spec.2⟩,
        ⟨_, isMaxChain_preimage_inclusion_Icc_right hsu C.2.1
          C.2.2.choose_spec.1 C.2.2.choose_spec.2⟩)
      invFun := fun p => ⟨_, isMaxChain_image_inclusion_union hsu hut p.1.2 p.2.2,
        ⟨⟨u, hsu, hut⟩, Or.inl ⟨_, top_mem_of_isMaxChain_Icc hsu p.1.2, rfl⟩, rfl⟩⟩
      left_inv := fun C => Subtype.ext (eq_image_union_image_of_mem hsu hut C.2.1.1
          C.2.2.choose_spec.1 C.2.2.choose_spec.2).symm
      right_inv := fun p => Prod.ext (Subtype.ext (preimage_inclusion_left_union hsu hut p.1.2 _))
        (Subtype.ext (preimage_inclusion_right_union hsu hut _ p.2.2)) }

/-- (3.89): in an `n`-interval `[s,t]` of a binomial poset, the number `(n i)_P` of elements `u`
with `ℓ(s,u) = i` satisfies `(n i)_P · B(i) · B(n - i) = B(n)`. -/
@[enumerative_combinatorics "lem_3_18_p367_num_rank"]
theorem IsBinomialPoset.card_filter_intervalLength_mul (hP : IsBinomialPoset α B) {s t : α}
    (hst : s ≤ t) {i : ℕ} (hi : i ≤ intervalLength s t) :
    #{u ∈ Icc s t | intervalLength s u = i} * (B i * B (intervalLength s t - i)) =
      B (intervalLength s t) := by
  classical
  let r : α → Set (Set.Icc s t) → Prop := fun u C => ∃ c ∈ C, (c : α) = u
  let M : Finset (Set (Set.Icc s t)) := {C | IsMaxChain (· ≤ ·) C}
  have key := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    (s := {u ∈ Icc s t | intervalLength s u = i}) (t := M)
  have habove : ∀ u ∈ ({u ∈ Icc s t | intervalLength s u = i} : Finset α),
      #(bipartiteAbove r M u) = B i * B (intervalLength s t - i) := by
    intro u hu
    rw [mem_filter, mem_Icc] at hu
    have hlen := hP.intervalLength_add hu.1.1 hu.1.2
    rw [bipartiteAbove, filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      natCard_isMaxChain_mem_eq_mul hu.1.1 hu.1.2, hP.numMaxChains_Icc s u hu.1.1,
      hP.numMaxChains_Icc u t hu.1.2, hu.2]
    congr 2
    omega
  have hbelow : ∀ C ∈ M, #(bipartiteBelow r {u ∈ Icc s t | intervalLength s u = i} C) = 1 := by
    intro C hC
    have hC : IsMaxChain (· ≤ ·) C := (mem_filter.1 hC).2
    obtain ⟨v, ⟨hvC, hvi⟩, huniq⟩ := hP.existsUnique_intervalLength_eq hst hC hi
    refine card_eq_one.2 ⟨v, ?_⟩
    ext x
    simp only [bipartiteBelow, mem_filter, mem_Icc, mem_singleton, r]
    constructor
    · rintro ⟨⟨-, hxi⟩, c, hc, rfl⟩
      exact congrArg Subtype.val (huniq c ⟨hc, hxi⟩)
    · rintro rfl
      exact ⟨⟨v.2, hvi⟩, v, hvC, rfl⟩
  rw [sum_congr rfl habove, sum_congr rfl hbelow, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, mul_one] at key
  rw [key, ← hP.numMaxChains_Icc s t hst, numMaxChains, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- The factorial function of a binomial poset satisfies `B(k)ⁿ ∣ B(kn)`. -/
@[enumerative_combinatorics "lem_3_18_p367_veronese_dvd"]
theorem IsBinomialPoset.pow_dvd_factorial_mul (hP : IsBinomialPoset α B) (k n : ℕ) :
    B k ^ n ∣ B (k * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, ht⟩ := hP.exists_intervalLength_bot_eq (k * (n + 1))
    have h := hP.card_filter_intervalLength_mul (bot_le : ⊥ ≤ t) (i := k)
      (by rw [ht]; exact Nat.le_mul_of_pos_right k n.succ_pos)
    rw [ht, show k * (n + 1) - k = k * n by rw [Nat.mul_succ]; omega] at h
    rw [pow_succ, ← h, mul_comm (B k)]
    exact (mul_dvd_mul_right ih (B k)).trans (Dvd.intro_left _ rfl)

/-! #### The Veronese subposet `P^(k)` -/

private theorem IsBinomialPoset.intervalLength_bot_add (hP : IsBinomialPoset α B) {x y : α}
    (hxy : x ≤ y) : intervalLength ⊥ x + intervalLength x y = intervalLength ⊥ y :=
  hP.intervalLength_add bot_le hxy

omit [OrderBot α] in
/-- A nontrivial interval has positive length. -/
theorem intervalLength_pos_of_lt {x y : α} (hxy : x < y) : 0 < intervalLength x y :=
  Nat.pos_of_ne_zero fun h => hxy.ne ((intervalLength_eq_zero_iff hxy.le).1 h)

/-- Lengths of intervals between elements of `P^(k)` are multiples of `k`. -/
private theorem IsBinomialPoset.dvd_intervalLength_veronese (hP : IsBinomialPoset α B) {k : ℕ}
    {x y : Veronese α k} (hxy : x ≤ y) : k ∣ intervalLength x.1 y.1 := by
  have hy := y.2
  rw [← hP.intervalLength_bot_add (show x.1 ≤ y.1 from hxy)] at hy
  exact (Nat.dvd_add_right x.2).1 hy

private theorem IsBinomialPoset.dvd_intervalLength_bot_of_dvd (hP : IsBinomialPoset α B)
    {k : ℕ} (x : Veronese α k) {w : α} (hxw : x.1 ≤ w) (h : k ∣ intervalLength x.1 w) :
    k ∣ intervalLength ⊥ w := by
  rw [← hP.intervalLength_bot_add hxw]
  exact dvd_add x.2 h

/-- The covering relation of `P^(k)`: `x ⋖ y` iff `x ≤ y` and `ℓ(x,y) = k` in `P`. -/
private theorem IsBinomialPoset.covBy_veronese_iff (hP : IsBinomialPoset α B) {k : ℕ}
    (hk : 0 < k) {x y : Veronese α k} : x ⋖ y ↔ x ≤ y ∧ intervalLength x.1 y.1 = k := by
  constructor
  · intro h
    refine ⟨h.le, ?_⟩
    have hlt : x.1 < y.1 := h.lt
    have hpos := intervalLength_pos_of_lt hlt
    by_contra hne
    have hkle := Nat.le_of_dvd hpos (hP.dvd_intervalLength_veronese h.le)
    obtain ⟨w, hxw, hwy, hw⟩ : ∃ w, x.1 ≤ w ∧ w ≤ y.1 ∧ intervalLength x.1 w = k := by
      obtain ⟨M, hM, -⟩ :=
        (IsChain.empty : IsChain (· ≤ ·) (∅ : Set (Set.Icc x.1 y.1))).exists_maxChain
      obtain ⟨u, ⟨-, hu⟩, -⟩ := hP.existsUnique_intervalLength_eq hlt.le hM hkle
      exact ⟨u, u.2.1, u.2.2, hu⟩
    let w' : Veronese α k := ⟨w, hP.dvd_intervalLength_bot_of_dvd x hxw (by rw [hw])⟩
    refine h.2 (c := w') (show x.1 < w from lt_of_le_of_ne hxw ?_)
      (show w < y.1 from lt_of_le_of_ne hwy ?_)
    · rintro rfl
      rw [intervalLength_self] at hw
      omega
    · rintro rfl
      exact hne hw
  · rintro ⟨hle, hl⟩
    have hne : x.1 ≠ y.1 := fun e => by
      rw [e, intervalLength_self] at hl
      omega
    refine ⟨lt_of_le_of_ne hle fun e => hne (congrArg Subtype.val e), fun w h1 h2 => ?_⟩
    have h1' : x.1 < w.1 := h1
    have h2' : w.1 < y.1 := h2
    have hadd := hP.intervalLength_add h1'.le h2'.le
    obtain ⟨a, ha⟩ := hP.dvd_intervalLength_veronese h1.le
    obtain ⟨b, hb⟩ := hP.dvd_intervalLength_veronese h2.le
    have p1 := intervalLength_pos_of_lt h1'
    have p2 := intervalLength_pos_of_lt h2'
    rw [ha] at p1
    rw [hb] at p2
    rw [ha, hb, hl] at hadd
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h => by simp [h] at p1
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h => by simp [h] at p2
    nlinarith

/-- For `y ≤ z` in `P^(k)`, the interval `[y,z]` of `P^(k)` is graded of rank `ℓ(y,z) / k`
(lengths in `P`), with rank function `x ↦ ℓ(y,x) / k`. -/
private theorem IsBinomialPoset.isGradedOfRank_Icc_veronese (hP : IsBinomialPoset α B) {k : ℕ}
    (hk : 0 < k) {y z : Veronese α k} (hyz : y ≤ z) :
    IsGradedOfRank (Set.Icc y z) (intervalLength y.1 z.1 / k) ∧
      ∀ x : Set.Icc y z, posetRank x = intervalLength y.1 x.1.1 / k := by
  have : Finite (Set.Icc y z) := (Set.finite_Icc y z).to_subtype
  have : Nonempty (Set.Icc y z) := ⟨⟨y, le_rfl, hyz⟩⟩
  refine isGradedOfRank_of_rankFn (fun x : Set.Icc y z => intervalLength y.1 x.1.1 / k) ?_ ?_ ?_
  · intro s hs
    have : s = ⟨y, le_rfl, hyz⟩ :=
      le_antisymm (hs (show (⟨y, le_rfl, hyz⟩ : Set.Icc y z) ≤ s from s.2.1)) s.2.1
    rw [this]
    simp [intervalLength_self]
  · intro s t hst
    have h := (hP.covBy_veronese_iff hk).1 (Set.Icc.coe_covBy_coe_iff.2 hst)
    have hadd := hP.intervalLength_add (show y.1 ≤ s.1.1 from s.2.1) h.1
    change intervalLength y.1 t.1.1 / k = intervalLength y.1 s.1.1 / k + 1
    rw [← hadd, h.2, Nat.add_div_right _ hk]
  · intro s hs
    have : s = ⟨z, hyz, le_rfl⟩ := le_antisymm s.2.2 (hs (show s ≤ ⟨z, hyz, le_rfl⟩ from s.2.2))
    rw [this]

omit [LocallyFiniteOrder α] [OrderBot α] in
/-- The chains `y = c₀ ≤ c₁ ≤ ⋯ ≤ c_m = z` of `P` with `ℓ(c_{i-1}, c_i) = k` for all `i`
(the `k`-chains from `y` to `z`). -/
private def kStepChains (k : ℕ) (y z : α) (m : ℕ) : Set (Fin (m + 1) → α) :=
  {c | c 0 = y ∧ c (Fin.last m) = z ∧
    ∀ i : Fin m, c i.castSucc ≤ c i.succ ∧ intervalLength (c i.castSucc) (c i.succ) = k}

omit [OrderBot α] in
/-- A `k`-chain of length `m + 1` from `y` to `z` is a first step `y ⋖ u` with `ℓ(y,u) = k`
followed by a `k`-chain of length `m` from `u` to `z`. -/
private def kStepChainsSuccEquiv (k : ℕ) (y z : α) (m : ℕ) : kStepChains k y z (m + 1) ≃
    Σ u : ({u ∈ Icc y z | intervalLength y u = k} : Finset α), kStepChains k u.1 z m :=
  have hmono : ∀ c ∈ kStepChains k y z (m + 1), Monotone c := fun c hc =>
    Fin.monotone_iff_le_succ.2 fun i => (hc.2.2 i).1
  have h1 : ∀ c ∈ kStepChains k y z (m + 1),
      c (0 : Fin (m + 1)).succ ∈ ({u ∈ Icc y z | intervalLength y u = k} : Finset α) := by
    intro c hc
    have h0 := hc.2.2 0
    rw [Fin.castSucc_zero, hc.1] at h0
    rw [mem_filter, mem_Icc]
    exact ⟨⟨h0.1, hc.2.1 ▸ hmono c hc (Fin.le_last _)⟩, h0.2⟩
  have h2 : ∀ c ∈ kStepChains k y z (m + 1),
      Fin.tail c ∈ kStepChains k (c (0 : Fin (m + 1)).succ) z m := by
    intro c hc
    refine ⟨rfl, by simp only [Fin.tail, Fin.succ_last, hc.2.1], fun i => ?_⟩
    simp only [Fin.tail, Fin.succ_castSucc]
    exact hc.2.2 i.succ
  have h3 : ∀ u ∈ ({u ∈ Icc y z | intervalLength y u = k} : Finset α),
      ∀ d ∈ kStepChains k u z m,
        (Fin.cons y d : Fin (m + 2) → α) ∈ kStepChains k y z (m + 1) := by
    intro u hu d hd
    refine ⟨Fin.cons_zero _ _, by rw [← Fin.succ_last, Fin.cons_succ]; exact hd.2.1,
      fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hd.1]
      exact ⟨(mem_Icc.1 (mem_filter.1 hu).1).1, (mem_filter.1 hu).2⟩
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact hd.2.2 j
  { toFun := fun c => ⟨⟨c.1 (0 : Fin (m + 1)).succ, h1 c.1 c.2⟩, ⟨Fin.tail c.1, h2 c.1 c.2⟩⟩
    invFun := fun p => ⟨Fin.cons y p.2.1, h3 p.1.1 p.1.2 p.2.1 p.2.2⟩
    left_inv := fun c => Subtype.ext (by
      conv_rhs => rw [← Fin.cons_self_tail c.1]
      rw [c.2.1])
    right_inv := fun p => Sigma.subtype_ext (Subtype.ext (by
      simp only [Fin.cons_succ]
      exact p.2.2.1)) (by
        dsimp only
        exact Fin.tail_cons ..) }

/-- In a binomial poset, for `y ≤ z` with `ℓ(y,z) = km`, the number `N` of `k`-chains from `y`
to `z` satisfies `N · B(k)^m = B(km)`. -/
private theorem IsBinomialPoset.card_kStepChains (hP : IsBinomialPoset α B) {k : ℕ} (m : ℕ) :
    ∀ y z : α, y ≤ z → intervalLength y z = k * m →
      Finite (kStepChains k y z m) ∧ Nat.card (kStepChains k y z m) * B k ^ m = B (k * m) := by
  induction m with
  | zero =>
    intro y z hyz h
    rw [mul_zero] at h
    obtain rfl := (intervalLength_eq_zero_iff hyz).1 h
    have hset : kStepChains k y y 0 = {fun _ => y} := by
      ext c
      simp only [kStepChains, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.last_zero,
        IsEmpty.forall_iff, and_true, and_self]
      exact ⟨fun h => funext fun i => by rw [Fin.fin_one_eq_zero i, h], fun h => by rw [h]⟩
    rw [hset]
    exact ⟨(Set.finite_singleton _).to_subtype, by simp [hP.factorial_zero]⟩
  | succ m ih =>
    intro y z hyz h
    have hU : ∀ u ∈ {u ∈ Icc y z | intervalLength y u = k},
        y ≤ u ∧ u ≤ z ∧ intervalLength y u = k ∧ intervalLength u z = k * m := by
      intro u hu
      rw [mem_filter, mem_Icc] at hu
      have hadd := hP.intervalLength_add hu.1.1 hu.1.2
      rw [hu.2, h, Nat.mul_succ] at hadd
      exact ⟨hu.1.1, hu.1.2, hu.2, by omega⟩
    have hfin : ∀ u : ({u ∈ Icc y z | intervalLength y u = k} : Finset α),
        Finite (kStepChains k u.1 z m) := fun u =>
      (ih _ _ (hU _ u.2).2.1 (hU _ u.2).2.2.2).1
    let e := kStepChainsSuccEquiv k y z m
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_mul]
    have hterm : ∀ u : ({u ∈ Icc y z | intervalLength y u = k} : Finset α),
        Nat.card (kStepChains k u.1 z m) * B k ^ (m + 1) = B (k * m) * B k := fun u => by
      rw [pow_succ, ← mul_assoc, (ih _ _ (hU _ u.2).2.1 (hU _ u.2).2.2.2).2]
    rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul]
    have h389 := hP.card_filter_intervalLength_mul hyz (i := k)
      (by rw [h]; exact Nat.le_mul_of_pos_right k m.succ_pos)
    rw [h, show k * (m + 1) - k = k * m by rw [Nat.mul_succ]; omega] at h389
    rw [← h389]
    ring

/-- The `i`-th element of a `k`-chain from `y` to `z` lies in `[y,z]`, at length `k i` from
`y`. -/
private theorem IsBinomialPoset.intervalLength_of_mem_kStepChains (hP : IsBinomialPoset α B)
    {k m : ℕ} {y z : α} {c : Fin (m + 1) → α} (hc : c ∈ kStepChains k y z m) (i : Fin (m + 1)) :
    y ≤ c i ∧ c i ≤ z ∧ intervalLength y (c i) = k * i := by
  have hmono : Monotone c := Fin.monotone_iff_le_succ.2 fun i => (hc.2.2 i).1
  have hyc : ∀ j, y ≤ c j := fun j => by rw [← hc.1]; exact hmono (Fin.zero_le j)
  refine ⟨hyc i, by rw [← hc.2.1]; exact hmono (Fin.le_last i), ?_⟩
  induction i using Fin.induction with
  | zero => simp [hc.1, intervalLength_self]
  | succ i ih =>
    rw [← hP.intervalLength_add (hyc _) (hc.2.2 i).1, ih, (hc.2.2 i).2]
    simp only [Fin.val_castSucc, Fin.val_succ]
    ring

/-- On an interval `[y,z]` of `P^(k)`, the rank `x ↦ ℓ(y,x) / k` is strictly monotone. -/
private theorem IsBinomialPoset.strictMono_rank_Icc_veronese (hP : IsBinomialPoset α B) {k : ℕ}
    {y z : Veronese α k} : StrictMono fun x : Set.Icc y z => intervalLength y.1 x.1.1 / k := by
  intro a b hab
  change intervalLength y.1 a.1.1 / k < intervalLength y.1 b.1.1 / k
  have hab' : a.1.1 < b.1.1 := hab
  have hadd := hP.intervalLength_add (show y.1 ≤ a.1.1 from a.2.1) hab'.le
  have hpos := intervalLength_pos_of_lt hab'
  rw [← Nat.mul_div_cancel' (hP.dvd_intervalLength_veronese a.2.1),
    ← Nat.mul_div_cancel' (hP.dvd_intervalLength_veronese b.2.1)] at hadd
  exact Nat.lt_of_mul_lt_mul_left (a := k) (by omega)

/-- On a maximal chain `M` of an interval `[y,z]` of `P^(k)`, the rank `x ↦ ℓ(y,x) / k` is
injective with image `{0, …, ℓ(y,z) / k}`. -/
private theorem IsBinomialPoset.image_rank_isMaxChain_veronese (hP : IsBinomialPoset α B)
    {k : ℕ} (hk : 0 < k) {y z : Veronese α k} (hyz : y ≤ z) {M : Set (Set.Icc y z)}
    (hM : IsMaxChain (· ≤ ·) M) :
    Set.InjOn (fun x : Set.Icc y z => intervalLength y.1 x.1.1 / k) M ∧
      (fun x : Set.Icc y z => intervalLength y.1 x.1.1 / k) '' M =
        Set.Iic (intervalLength y.1 z.1 / k) := by
  have hrmono := hP.strictMono_rank_Icc_veronese (y := y) (z := z)
  have hinjM : Set.InjOn (fun x : Set.Icc y z => intervalLength y.1 x.1.1 / k) M :=
    fun a ha b hb hab => by
      by_contra hne
      rcases hM.1.total ha hb with h | h
      · exact (hrmono (lt_of_le_of_ne h hne)).ne hab
      · exact (hrmono (lt_of_le_of_ne h (Ne.symm hne))).ne' hab
  refine ⟨hinjM, (Set.toFinite _).eq_of_subset_of_encard_le ?_ ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    change intervalLength y.1 x.1.1 / k ≤ intervalLength y.1 z.1 / k
    have hadd := hP.intervalLength_add (show y.1 ≤ x.1.1 from x.2.1)
      (show x.1.1 ≤ z.1 from x.2.2)
    rw [← Nat.mul_div_cancel' (hP.dvd_intervalLength_veronese x.2.1),
      ← Nat.mul_div_cancel' (hP.dvd_intervalLength_veronese hyz)] at hadd
    exact Nat.le_of_mul_le_mul_left (hadd ▸ Nat.le_add_right _ _) hk
  · rw [hinjM.encard_image, (hP.isGradedOfRank_Icc_veronese hk hyz).1 M hM, ← Finset.coe_Iic,
      Set.encard_coe_eq_coe_finsetCard]
    simp

/-- Every maximal chain of an interval `[y,z]` of `P^(k)` is the range of a `k`-chain from `y`
to `z` in `P`. -/
private theorem IsBinomialPoset.exists_kStepChains_range_eq (hP : IsBinomialPoset α B) {k : ℕ}
    (hk : 0 < k) {y z : Veronese α k} (hyz : y ≤ z) {M : Set (Set.Icc y z)}
    (hM : IsMaxChain (· ≤ ·) M) :
    ∃ f : Fin (intervalLength y.1 z.1 / k + 1) → Set.Icc y z,
      (fun j => (f j).1.1) ∈ kStepChains k y.1 z.1 (intervalLength y.1 z.1 / k) ∧
        Set.range f = M := by
  set m := intervalLength y.1 z.1 / k
  have hyzm : intervalLength y.1 z.1 = k * m :=
    (Nat.mul_div_cancel' (hP.dvd_intervalLength_veronese hyz)).symm
  let r : Set.Icc y z → ℕ := fun x => intervalLength y.1 x.1.1 / k
  have hrk : ∀ x : Set.Icc y z, intervalLength y.1 x.1.1 = k * r x := fun x =>
    (Nat.mul_div_cancel' (hP.dvd_intervalLength_veronese x.2.1)).symm
  have hrmono : StrictMono r := hP.strictMono_rank_Icc_veronese
  obtain ⟨hinjM, himg⟩ : Set.InjOn r M ∧ r '' M = Set.Iic m :=
    hP.image_rank_isMaxChain_veronese hk hyz hM
  have hex : ∀ j : Fin (m + 1), ∃ x ∈ M, r x = j := fun j =>
    (himg ▸ Set.mem_Iic.2 (Nat.lt_succ_iff.1 j.2) : (j : ℕ) ∈ r '' M)
  choose f hfM hfr using hex
  refine ⟨f, ⟨?_, ?_, fun i => ?_⟩, ?_⟩
  · have h0 := hrk (f 0)
    rw [hfr, Fin.val_zero, mul_zero] at h0
    exact ((intervalLength_eq_zero_iff (show y.1 ≤ (f 0).1.1 from (f 0).2.1)).1 h0).symm
  · have h1 := hrk (f (Fin.last m))
    rw [hfr, Fin.val_last, ← hyzm] at h1
    have hadd := hP.intervalLength_add (show y.1 ≤ (f (Fin.last m)).1.1 from (f _).2.1)
      (show (f (Fin.last m)).1.1 ≤ z.1 from (f _).2.2)
    rw [h1] at hadd
    exact (intervalLength_eq_zero_iff
      (show (f (Fin.last m)).1.1 ≤ z.1 from (f _).2.2)).1 (by omega)
  · have hle : f i.castSucc ≤ f i.succ := by
      rcases hM.1.total (hfM i.castSucc) (hfM i.succ) with h | h
      · exact h
      · have := hrmono.monotone h
        rw [hfr, hfr, Fin.val_castSucc, Fin.val_succ] at this
        omega
    refine ⟨hle, ?_⟩
    have hadd := hP.intervalLength_add (show y.1 ≤ (f i.castSucc).1.1 from (f _).2.1) hle
    rw [hrk, hrk, hfr, hfr, Fin.val_castSucc, Fin.val_succ, mul_add, mul_one] at hadd
    simp only
    omega
  · ext x
    refine ⟨fun ⟨j, hj⟩ => hj ▸ hfM j, fun hx => ?_⟩
    exact ⟨⟨r x, Nat.lt_succ_of_le (himg.subset ⟨x, hx, rfl⟩)⟩, hinjM (hfM _) hx (hfr _)⟩

/-- For `y ≤ z` in `P^(k)`, the maximal chains of the interval `[y,z]` of `P^(k)` are the
`k`-chains from `y` to `z` in `P`. -/
private theorem IsBinomialPoset.numMaxChains_Icc_veronese (hP : IsBinomialPoset α B) {k : ℕ}
    (hk : 0 < k) {y z : Veronese α k} (hyz : y ≤ z) :
    numMaxChains (Set.Icc y z) = Nat.card (kStepChains k y.1 z.1 (intervalLength y.1 z.1 / k)) := by
  set m := intervalLength y.1 z.1 / k
  have hc : ∀ c ∈ kStepChains k y.1 z.1 m, ∀ i : Fin (m + 1),
      y.1 ≤ c i ∧ c i ≤ z.1 ∧ intervalLength y.1 (c i) = k * i := fun _ hc' =>
    hP.intervalLength_of_mem_kStepChains hc'
  have hmemQ : ∀ c ∈ kStepChains k y.1 z.1 m, ∀ i : Fin (m + 1), k ∣ intervalLength ⊥ (c i) :=
    fun c hc' i => hP.dvd_intervalLength_bot_of_dvd y (hc c hc' i).1
      (Dvd.intro _ (hc c hc' i).2.2.symm)
  let ser : ∀ c ∈ kStepChains k y.1 z.1 m,
      RelSeries {(a, b) : Set.Icc y z × Set.Icc y z | a ⋖ b} := fun c hc' =>
    { length := m
      toFun := fun i => ⟨⟨c i, hmemQ c hc' i⟩, (hc c hc' i).1, (hc c hc' i).2.1⟩
      step := fun i => Set.Icc.coe_covBy_coe_iff.1 ((hP.covBy_veronese_iff hk).2 (hc'.2.2 i)) }
  have hmax : ∀ (c : Fin (m + 1) → α) (hc' : c ∈ kStepChains k y.1 z.1 m),
      IsMaxChain (· ≤ ·) (Set.range (ser c hc')) := fun c hc' =>
    isMaxChain_range_of_covBy _
      (fun b _ => show c 0 ≤ b.1.1 by rw [hc'.1]; exact b.2.1)
      (fun b _ => show b.1.1 ≤ c (Fin.last m) by rw [hc'.2.1]; exact b.2.2)
  let Φ : kStepChains k y.1 z.1 m → {C : Set (Set.Icc y z) // IsMaxChain (· ≤ ·) C} :=
    fun c => ⟨Set.range (ser c.1 c.2), hmax c.1 c.2⟩
  have hinj : Function.Injective Φ := by
    intro c c' hcc'
    have hr : Set.range (ser c.1 c.2) = Set.range (ser c'.1 c'.2) := congrArg Subtype.val hcc'
    apply Subtype.ext
    funext i
    obtain ⟨j, hj⟩ : ser c'.1 c'.2 i ∈ Set.range (ser c.1 c.2) := hr ▸ ⟨i, rfl⟩
    have hj' : c.1 j = c'.1 i := congrArg (fun x : Set.Icc y z => x.1.1) hj
    have e1 := (hc _ c.2 j).2.2
    rw [hj', (hc _ c'.2 i).2.2] at e1
    exact (congrArg c.1 (Fin.ext (Nat.eq_of_mul_eq_mul_left hk e1))).trans hj'
  have hsurj : Function.Surjective Φ := fun M => by
    obtain ⟨f, hcmem, hrange⟩ := hP.exists_kStepChains_range_eq hk hyz M.2
    exact ⟨⟨_, hcmem⟩, Subtype.ext hrange⟩
  exact Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).symm

/-- For `k > 0` and `s, t ∈ P^(k)`, the length of `[s,t]` in `P` is `k` times its length in
`P^(k)`. -/
theorem IsBinomialPoset.intervalLength_val_veronese (hP : IsBinomialPoset α B) {k : ℕ}
    (hk : 0 < k) (s t : Veronese α k) : intervalLength s.1 t.1 = k * intervalLength s t := by
  by_cases hst : s ≤ t
  · have h : intervalLength s t = intervalLength s.1 t.1 / k :=
      posetLength_eq_of_isGradedOfRank (hP.isGradedOfRank_Icc_veronese hk hst).1
    rw [h, Nat.mul_div_cancel' (hP.dvd_intervalLength_veronese hst)]
  · have : IsEmpty (Set.Icc s t) := Set.isEmpty_coe_sort.2 (Set.Icc_eq_empty hst)
    have : IsEmpty (Set.Icc s.1 t.1) := Set.isEmpty_coe_sort.2 (Set.Icc_eq_empty hst)
    change posetLength (Set.Icc s.1 t.1) = k * posetLength (Set.Icc s t)
    rw [posetLength_eq_zero_of_isEmpty, posetLength_eq_zero_of_isEmpty, mul_zero]

/-- For `k > 0`, the Veronese subposet `P^(k)` of a binomial poset contains an infinite chain,
found inside a maximal chain of `P` through an infinite chain. -/
theorem IsBinomialPoset.exists_infinite_chain_veronese (hP : IsBinomialPoset α B) {k : ℕ}
    (hk : 0 < k) : ∃ C : Set (Veronese α k), IsChain (· ≤ ·) C ∧ C.Infinite := by
  obtain ⟨C, hC, hCinf⟩ := hP.exists_infinite_chain
  obtain ⟨D, hD, hCD⟩ := hC.exists_maxChain
  have hinjC : Set.InjOn (intervalLength ⊥) C := by
    intro a ha b hb hab
    by_contra hne
    rcases hC.total ha hb with h | h
    · have := hP.intervalLength_bot_add h
      have := intervalLength_pos_of_lt (lt_of_le_of_ne h hne)
      omega
    · have := hP.intervalLength_bot_add h
      have := intervalLength_pos_of_lt (lt_of_le_of_ne h (Ne.symm hne))
      omega
  have hrank : ∀ r : ℕ, ∃ d ∈ D, intervalLength ⊥ d = r := by
    intro r
    obtain ⟨_, ⟨c, hc, rfl⟩, hrc⟩ := (hCinf.image hinjC).exists_gt r
    have hcD := hCD hc
    let D' : Set (Set.Icc (⊥ : α) c) := {x | x.1 ∈ D}
    have hD' : IsMaxChain (· ≤ ·) D' := by
      refine ⟨fun a ha b hb hab => hD.1 ha hb (fun e => hab (Subtype.ext e)),
        fun T hT hsub => hsub.antisymm fun x hx => ?_⟩
      refine IsMaxChain.mem_of_forall_comparable hD fun d hd => ?_
      rcases hD.1.total hcD hd with h | h
      · exact Or.inr (x.2.2.trans h)
      · exact hT.total (hsub hd : (⟨d, bot_le, h⟩ : Set.Icc (⊥ : α) c) ∈ T) hx
    obtain ⟨u, ⟨huD, hu⟩, -⟩ := hP.existsUnique_intervalLength_eq bot_le hD' hrc.le
    exact ⟨u.1, huD, hu⟩
  choose g hgD hg using hrank
  let g' : ℕ → Veronese α k := fun n => ⟨g (k * n), Dvd.intro n (hg _).symm⟩
  refine ⟨{x | x.1 ∈ D}, fun a ha b hb hab => hD.1 ha hb (fun e => hab (Subtype.ext e)),
    Set.infinite_of_injective_forall_mem (f := g') (fun a b hab => ?_) fun n => hgD _⟩
  have := congrArg (fun x : Veronese α k => intervalLength ⊥ x.1) hab
  simp only [g', hg] at this
  exact Nat.eq_of_mul_eq_mul_left hk this

/-- Example 3.18.3(f): for `k ≥ 1`, the Veronese subposet `P^(k)` of a binomial poset is
binomial, with factorial function `B_k(n) = B(kn) / B(k)ⁿ`. -/
@[enumerative_combinatorics "ex_3_18_3f"]
theorem IsBinomialPoset.veronese (hP : IsBinomialPoset α B) {k : ℕ} (hk : 0 < k) :
    IsBinomialPoset (Veronese α k) fun n => B (k * n) / B k ^ n := by
  refine ⟨hP.exists_infinite_chain_veronese hk, fun y z hyz => ?_, fun y z hyz => ?_⟩
  · have h : intervalLength y z = intervalLength y.1 z.1 / k :=
      posetLength_eq_of_isGradedOfRank (hP.isGradedOfRank_Icc_veronese hk hyz).1
    rw [h]
    exact (hP.isGradedOfRank_Icc_veronese hk hyz).1
  · have hlen : intervalLength y z = intervalLength y.1 z.1 / k := by
      rw [hP.intervalLength_val_veronese hk, Nat.mul_div_cancel_left _ hk]
    have hyzm : intervalLength y.1 z.1 = k * intervalLength y z :=
      hP.intervalLength_val_veronese hk y z
    have hcount := (hP.card_kStepChains (intervalLength y z) y.1 z.1 hyz hyzm).2
    rw [hP.numMaxChains_Icc_veronese hk hyz, ← hlen]
    exact Nat.eq_div_of_mul_eq_left (pow_pos (hP.factorial_pos k) _).ne' hcount

/-- (3.90): if `f(s,t) = a(ℓ(s,t))` and `g(s,t) = b(ℓ(s,t))` on all intervals of a binomial
poset, then on an `n`-interval `(fg)(s,t) = ∑_{i=0}^{n} (n i)_P a(i) b(n - i)`. -/
@[enumerative_combinatorics "lem_3_18_p368_conv"]
theorem IsBinomialPoset.mul_apply_eq_sum {R : Type*} [Semiring R] (hP : IsBinomialPoset α B)
    {f g : IncidenceAlgebra R α} {a b : ℕ → R}
    (hf : ∀ s t : α, s ≤ t → f s t = a (intervalLength s t))
    (hg : ∀ s t : α, s ≤ t → g s t = b (intervalLength s t)) {s t : α} (hst : s ≤ t) :
    (f * g) s t = ∑ i ∈ range (intervalLength s t + 1),
      ((B (intervalLength s t) / (B i * B (intervalLength s t - i)) : ℕ) : R) *
        (a i * b (intervalLength s t - i)) := by
  classical
  set n := intervalLength s t with hn
  rw [IncidenceAlgebra.mul_apply]
  have hmaps : ∀ u ∈ Icc s t, intervalLength s u ∈ range (n + 1) := by
    intro u hu
    rw [mem_Icc] at hu
    have := hP.intervalLength_add hu.1 hu.2
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hterm : ∀ u ∈ {u ∈ Icc s t | intervalLength s u = i},
      f s u * g u t = a i * b (n - i) := by
    intro u hu
    rw [mem_filter, mem_Icc] at hu
    have hlen := hP.intervalLength_add hu.1.1 hu.1.2
    rw [hf s u hu.1.1, hg u t hu.1.2, hu.2, show intervalLength u t = n - i by omega]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  congr 1
  have hcard := hP.card_filter_intervalLength_mul hst hi'
  have hpos : 0 < B i * B (n - i) := Nat.mul_pos (hP.factorial_pos _) (hP.factorial_pos _)
  rw [← hcard, Nat.mul_div_cancel _ hpos]

variable (K : Type*) [Field K]

section ReducedClosure

variable {K}

/-- In a binomial poset, a reduced incidence function is a function of the length of the
interval. -/
theorem IsBinomialPoset.exists_eq_comp_intervalLength (hP : IsBinomialPoset α B)
    {f : IncidenceAlgebra K α} (hf : IsReducedIncidence K f) :
    ∃ a : ℕ → K, ∀ s t : α, s ≤ t → f s t = a (intervalLength s t) := by
  choose t ht using hP.exists_intervalLength_bot_eq
  exact ⟨fun n => f ⊥ (t n), fun s u hsu => hf _ _ _ _ hsu bot_le (ht _).symm⟩

/-- In a binomial poset, the product of two reduced incidence functions is reduced. -/
theorem IsBinomialPoset.isReducedIncidence_mul (hP : IsBinomialPoset α B)
    {f g : IncidenceAlgebra K α} (hf : IsReducedIncidence K f) (hg : IsReducedIncidence K g) :
    IsReducedIncidence K (f * g) := by
  obtain ⟨a, ha⟩ := hP.exists_eq_comp_intervalLength hf
  obtain ⟨b, hb⟩ := hP.exists_eq_comp_intervalLength hg
  intro s t s' t' hst hst' hl
  rw [hP.mul_apply_eq_sum ha hb hst, hP.mul_apply_eq_sum ha hb hst', hl]

omit [LocallyFiniteOrder α] [OrderBot α] in
/-- The sum of two reduced incidence functions is reduced. -/
theorem isReducedIncidence_add {f g : IncidenceAlgebra K α} (hf : IsReducedIncidence K f)
    (hg : IsReducedIncidence K g) : IsReducedIncidence K (f + g) := by
  intro s t s' t' hst hst' hl
  rw [IncidenceAlgebra.add_apply, IncidenceAlgebra.add_apply, hf _ _ _ _ hst hst' hl,
    hg _ _ _ _ hst hst' hl]

omit [LocallyFiniteOrder α] [OrderBot α] in
/-- The difference of two reduced incidence functions is reduced. -/
theorem isReducedIncidence_sub {f g : IncidenceAlgebra K α} (hf : IsReducedIncidence K f)
    (hg : IsReducedIncidence K g) : IsReducedIncidence K (f - g) := by
  intro s t s' t' hst hst' hl
  rw [IncidenceAlgebra.sub_apply, IncidenceAlgebra.sub_apply, hf _ _ _ _ hst hst' hl,
    hg _ _ _ _ hst hst' hl]

omit [LocallyFiniteOrder α] [OrderBot α] in
/-- A scalar multiple of a reduced incidence function is reduced. -/
theorem isReducedIncidence_smul (c : K) {f : IncidenceAlgebra K α}
    (hf : IsReducedIncidence K f) : IsReducedIncidence K (c • f) := by
  intro s t s' t' hst hst' hl
  simp only [IncidenceAlgebra.coe_constSMul, Pi.smul_apply, hf _ _ _ _ hst hst' hl]

omit [OrderBot α] in
/-- The identity `δ` of the incidence algebra is a reduced incidence function. -/
theorem isReducedIncidence_one [DecidableEq α] :
    IsReducedIncidence K (1 : IncidenceAlgebra K α) := by
  intro s t s' t' hst hst' hl
  simp only [IncidenceAlgebra.one_apply, ← intervalLength_eq_zero_iff hst,
    ← intervalLength_eq_zero_iff hst', hl]

end ReducedClosure

/-- Theorem 3.18.4, first clause: for a binomial poset, the reduced incidence functions form a
subalgebra of `I(P)`, i.e. the subalgebra they generate consists of them alone. -/
@[enumerative_combinatorics "thm_3_18_4a"]
theorem IsBinomialPoset.coe_reducedIncidenceAlgebra [DecidableEq α]
    (hP : IsBinomialPoset α B) :
    ((reducedIncidenceAlgebra K α : Subalgebra K (IncidenceAlgebra K α)) :
      Set (IncidenceAlgebra K α)) = {f | IsReducedIncidence K f} := by
  let S : Subalgebra K (IncidenceAlgebra K α) :=
    { carrier := {f | IsReducedIncidence K f}
      mul_mem' := fun hf hg => hP.isReducedIncidence_mul hf hg
      one_mem' := isReducedIncidence_one
      add_mem' := fun hf hg => isReducedIncidence_add hf hg
      zero_mem' := fun s t s' t' _ _ _ => rfl
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact isReducedIncidence_smul c isReducedIncidence_one }
  change ((Algebra.adjoin K (S : Set (IncidenceAlgebra K α)) : Subalgebra K _) :
    Set (IncidenceAlgebra K α)) = _
  rw [Algebra.adjoin_eq]
  rfl

/-- For a binomial poset, membership in `R(P)` is being a reduced incidence function. -/
theorem IsBinomialPoset.mem_reducedIncidenceAlgebra_iff [DecidableEq α]
    (hP : IsBinomialPoset α B) {f : IncidenceAlgebra K α} :
    f ∈ reducedIncidenceAlgebra K α ↔ IsReducedIncidence K f :=
  Set.ext_iff.mp (hP.coe_reducedIncidenceAlgebra K) f

/-- Every power series is the coefficient series `∑ F(0̂,tₙ) xⁿ/B(n)` of a reduced incidence
function `F`. -/
theorem IsBinomialPoset.exists_isReducedIncidence_div_eq_coeff [CharZero K]
    (hP : IsBinomialPoset α B) (p : K⟦X⟧) : ∃ F : IncidenceAlgebra K α, IsReducedIncidence K F ∧
      ∀ s u : α, s ≤ u → F s u / B (intervalLength s u) = coeff (intervalLength s u) p := by
  classical
  refine ⟨⟨fun s u => if s ≤ u then B (intervalLength s u) * coeff (intervalLength s u) p
    else 0, fun s u h => if_neg h⟩, fun s u s' u' h h' hl => ?_, fun s u h => ?_⟩
  · simp only [IncidenceAlgebra.coe_mk, if_pos h, if_pos h', hl]
  · have hB : (B (intervalLength s u) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hP.factorial_pos _).ne'
    simp only [IncidenceAlgebra.coe_mk, if_pos h]
    field_simp [hB]

/-- The series of the identity `δ` of `I(P)` is `1`, coefficientwise. -/
theorem IsBinomialPoset.ite_bot_div_factorial_eq [DecidableEq α] (hP : IsBinomialPoset α B)
    {t : ℕ → α} (ht : ∀ n, intervalLength ⊥ (t n) = n) (n : ℕ) :
    (if ⊥ = t n then (1 : K) else 0) / B n = if n = 0 then 1 else 0 := by
  have h0 : ⊥ = t n ↔ n = 0 := by rw [← intervalLength_eq_zero_iff bot_le, ht]
  by_cases hn : n = 0
  · rw [if_pos (h0.mpr hn), if_pos hn, hn, hP.factorial_zero, Nat.cast_one, div_one]
  · rw [if_neg (mt h0.mp hn), if_neg hn, zero_div]

/-- For reduced `f, g`, the series `∑ (f * g)(0̂,tₙ) xⁿ/B(n)` is the product of the series of
`f` and of `g`. -/
theorem IsBinomialPoset.mul_apply_div_factorial_eq_coeff [CharZero K] (hP : IsBinomialPoset α B)
    {t : ℕ → α} (ht : ∀ n, intervalLength ⊥ (t n) = n) {f g : IncidenceAlgebra K α}
    (hf : ∀ s u, s ≤ u → f s u = f ⊥ (t (intervalLength s u)))
    (hg : ∀ s u, s ≤ u → g s u = g ⊥ (t (intervalLength s u))) (n : ℕ) :
    (f * g) ⊥ (t n) / B n = coeff n
      (PowerSeries.mk (fun n => f ⊥ (t n) / B n) * PowerSeries.mk fun n => g ⊥ (t n) / B n) := by
  have hB : ∀ n, (B n : K) ≠ 0 := fun n => Nat.cast_ne_zero.mpr (hP.factorial_pos n).ne'
  rw [coeff_mul, hP.mul_apply_eq_sum (a := fun k => f ⊥ (t k)) (b := fun k => g ⊥ (t k)) hf hg
      (bot_le : ⊥ ≤ t n), ht n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (PowerSeries.mk fun n => f ⊥ (t n) / B n) *
        coeff j (PowerSeries.mk fun n => g ⊥ (t n) / B n)),
    sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hcard := hP.card_filter_intervalLength_mul (bot_le : ⊥ ≤ t n) (hi'.trans (ht n).ge)
  rw [ht n] at hcard
  rw [coeff_mk, coeff_mk, Nat.cast_div (Dvd.intro_left _ hcard)
    (by rw [Nat.cast_mul]; exact mul_ne_zero (hB _) (hB _)), Nat.cast_mul]
  field_simp [hB n, hB i, hB (n - i)]

/-- Theorem 3.18.4, second clause: over a field of characteristic `0`, `φ(f) = ∑ f(n) xⁿ/B(n)`
is a `K`-algebra isomorphism `R(P) ≃ K⟦x⟧`. -/
@[enumerative_combinatorics "thm_3_18_4b"]
theorem IsBinomialPoset.exists_algEquiv_powerSeries [DecidableEq α] [CharZero K]
    (hP : IsBinomialPoset α B) :
    ∃ φ : reducedIncidenceAlgebra K α ≃ₐ[K] K⟦X⟧, ∀ (f : reducedIncidenceAlgebra K α) (s t : α),
      s ≤ t → coeff (intervalLength s t) (φ f) =
        (f : IncidenceAlgebra K α) s t / B (intervalLength s t) := by
  choose t ht using hP.exists_intervalLength_bot_eq
  have hB : ∀ n, (B n : K) ≠ 0 := fun n => Nat.cast_ne_zero.mpr (hP.factorial_pos n).ne'
  have hred : ∀ f : reducedIncidenceAlgebra K α, IsReducedIncidence K (f : IncidenceAlgebra K α) :=
    fun f => (hP.mem_reducedIncidenceAlgebra_iff K).mp f.2
  have hval : ∀ (f : reducedIncidenceAlgebra K α) (s u : α), s ≤ u →
      (f : IncidenceAlgebra K α) s u = (f : IncidenceAlgebra K α) ⊥ (t (intervalLength s u)) :=
    fun f s u h => hred f _ _ _ _ h bot_le (ht _).symm
  let φ : reducedIncidenceAlgebra K α →ₐ[K] K⟦X⟧ :=
    { toFun := fun f => PowerSeries.mk fun n => (f : IncidenceAlgebra K α) ⊥ (t n) / B n
      map_one' := by
        ext n
        rw [coeff_mk, Subalgebra.coe_one, IncidenceAlgebra.one_apply, coeff_one]
        exact hP.ite_bot_div_factorial_eq K ht n
      map_mul' := fun f g => by
        ext n
        rw [coeff_mk, Subalgebra.coe_mul]
        exact hP.mul_apply_div_factorial_eq_coeff K ht (hval f) (hval g) n
      map_zero' := by
        ext n
        simp
      map_add' := fun f g => by
        ext n
        simp [add_div]
      commutes' := fun c => by
        ext n
        rw [coeff_mk, Subalgebra.coe_algebraMap]
        simp only [Algebra.algebraMap_eq_smul_one,
          IncidenceAlgebra.coe_constSMul, Pi.smul_apply, IncidenceAlgebra.one_apply, map_smul,
          coeff_one, smul_eq_mul]
        rw [mul_div_assoc, hP.ite_bot_div_factorial_eq K ht] }
  have hφ : ∀ (f : reducedIncidenceAlgebra K α) (n : ℕ),
      coeff n (φ f) = (f : IncidenceAlgebra K α) ⊥ (t n) / B n := fun f n => by
    simp [φ]
  have hbij : Function.Bijective φ := by
    refine ⟨fun f g h => ?_, fun p => ?_⟩
    · apply Subtype.ext
      ext s u hsu
      have := congrArg (coeff (intervalLength s u)) h
      rw [hφ, hφ, div_left_inj' (hB _)] at this
      rw [hval f s u hsu, hval g s u hsu, this]
    · obtain ⟨F, hF, hFp⟩ := hP.exists_isReducedIncidence_div_eq_coeff K p
      refine ⟨⟨F, (hP.mem_reducedIncidenceAlgebra_iff K).mpr hF⟩, ?_⟩
      ext n
      have := hFp ⊥ (t n) bot_le
      rw [ht n] at this
      rw [hφ]
      exact this
  refine ⟨AlgEquiv.ofBijective φ hbij, fun f s u hsu => ?_⟩
  rw [AlgEquiv.coe_ofBijective, hφ, ← hval f s u hsu]

/-- Proposition 3.18.5: the inverse in `I(P)` of an invertible reduced incidence function of a
binomial poset is a reduced incidence function. -/
@[enumerative_combinatorics "prop_3_18_5"]
theorem IsBinomialPoset.isReducedIncidence_inv [DecidableEq α] (hP : IsBinomialPoset α B)
    {f : IncidenceAlgebra K α} (hf : IsReducedIncidence K f) (hu : IsUnit f) :
    IsReducedIncidence K (↑hu.unit⁻¹ : IncidenceAlgebra K α) := by
  classical
  set g : IncidenceAlgebra K α := ↑hu.unit⁻¹
  have hfg : f * g = 1 := hu.mul_val_inv
  choose t ht using hP.exists_intervalLength_bot_eq
  have hdiag : ∀ s, f s s * g s s = 1 := fun s => by
    simpa [IncidenceAlgebra.mul_apply] using congrArg (fun h : IncidenceAlgebra K α => h s s) hfg
  let g' : IncidenceAlgebra K α :=
    ⟨fun s u => if s ≤ u then g ⊥ (t (intervalLength s u)) else 0, fun s u h => if_neg h⟩
  have hg' : IsReducedIncidence K g' := by
    intro s u s' u' h h' hl
    simp only [g', IncidenceAlgebra.coe_mk, if_pos h, if_pos h', hl]
  have hred : IsReducedIncidence K (f * (g - g')) := by
    rw [mul_sub, hfg]
    exact isReducedIncidence_sub isReducedIncidence_one (hP.isReducedIncidence_mul hf hg')
  suffices h : ∀ n s u, s ≤ u → intervalLength s u = n → g s u = g ⊥ (t n) from
    fun s u s' u' h1 h2 hl => by rw [h _ s u h1 rfl, h _ s' u' h2 hl.symm]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have key : ∀ s u, s ≤ u → intervalLength s u = n →
      (f * (g - g')) s u = f s s * (g s u - g ⊥ (t n)) := by
    intro s u hsu hl
    rw [IncidenceAlgebra.mul_apply, sum_eq_single_of_mem s (left_mem_Icc.mpr hsu)]
    · simp [g', hsu, hl]
    · intro v hv hvs
      rw [mem_Icc] at hv
      have hlen := hP.intervalLength_add hv.1 hv.2
      have hpos : intervalLength s v ≠ 0 := fun h =>
        hvs ((intervalLength_eq_zero_iff hv.1).mp h).symm
      rw [IncidenceAlgebra.sub_apply, ih _ (by omega) v u hv.2 rfl]
      simp [g', hv.2]
  intro s u hsu hl
  have h1 := key s u hsu hl
  rw [hred s u ⊥ (t n) hsu bot_le (by rw [hl, ht]), key ⊥ (t n) bot_le (ht n), sub_self,
    mul_zero] at h1
  have hne : f s s ≠ 0 := left_ne_zero_of_mul_eq_one (hdiag s)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hne)

omit [OrderBot α] in
-- The fixed statement carries the section's `[LocallyFiniteOrder α]`, which it does not use.
set_option linter.unusedSectionVars false in
/-- Example 3.18.6, first sentence: the zeta function is a reduced incidence function. -/
@[enumerative_combinatorics "lem_3_18_p368_zeta"]
theorem isReducedIncidence_zeta [DecidableLE α] :
    IsReducedIncidence K (IncidenceAlgebra.zeta K : IncidenceAlgebra K α) := by
  intro s t s' t' hst hst' _
  simp [IncidenceAlgebra.zeta_apply, hst, hst']

/-- Example 3.18.7, (3.91): over a field of characteristic `0`, the Möbius function of a binomial
poset satisfies `∑ μ(n) xⁿ/B(n) = (∑ xⁿ/B(n))⁻¹`, i.e.
`μ(s,t) = B(ℓ(s,t)) · [x^{ℓ(s,t)}] (∑ xⁿ/B(n))⁻¹`. -/
@[enumerative_combinatorics "ex_3_18_7"]
theorem IsBinomialPoset.mu_eq_mul_coeff_inv [DecidableEq α] [CharZero K]
    (hP : IsBinomialPoset α B) {s t : α} (hst : s ≤ t) :
    IncidenceAlgebra.mu K s t =
      (B (intervalLength s t) : K) * coeff (intervalLength s t) (factorialSeries K B)⁻¹ := by
  classical
  obtain ⟨φ, hφ⟩ := hP.exists_algEquiv_powerSeries K
  choose u hu using hP.exists_intervalLength_bot_eq
  have hB : ∀ n, (B n : K) ≠ 0 := fun n => Nat.cast_ne_zero.mpr (hP.factorial_pos n).ne'
  have hζ : IsUnit (IncidenceAlgebra.zeta K : IncidenceAlgebra K α) :=
    ⟨⟨_, _, IncidenceAlgebra.zeta_mul_mu, IncidenceAlgebra.mu_mul_zeta K α⟩, rfl⟩
  have hinv : (↑hζ.unit⁻¹ : IncidenceAlgebra K α) = IncidenceAlgebra.mu K :=
    left_inv_eq_right_inv hζ.val_inv_mul IncidenceAlgebra.zeta_mul_mu
  have hμ : IsReducedIncidence K (IncidenceAlgebra.mu K : IncidenceAlgebra K α) :=
    hinv ▸ hP.isReducedIncidence_inv K (isReducedIncidence_zeta K) hζ
  let z : reducedIncidenceAlgebra K α :=
    ⟨_, (hP.mem_reducedIncidenceAlgebra_iff K).mpr (isReducedIncidence_zeta K)⟩
  let m : reducedIncidenceAlgebra K α := ⟨_, (hP.mem_reducedIncidenceAlgebra_iff K).mpr hμ⟩
  have hmz : m * z = 1 := Subtype.ext (IncidenceAlgebra.mu_mul_zeta K α)
  have hz : φ z = factorialSeries K B := by
    ext n
    rw [← hu n, hφ z ⊥ (u n) bot_le, factorialSeries, coeff_mk]
    simp [z, IncidenceAlgebra.zeta_apply]
  have hm : φ m = (factorialSeries K B)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one, ← hz, ← map_mul, hmz, map_one]
    simp [factorialSeries, hB 0]
  have := hφ m s t hst
  rw [hm] at this
  rw [this]
  field_simp [hB (intervalLength s t)]
  rfl

end Binomial

/-! ### The binomial poset `B(q)` -/

namespace FinDimSubspace

variable {F : Type*} [Field F]

/-- Every interval `[s,t]` of `B(q)` is graded of rank `dim t - dim s`. -/
@[enumerative_combinatorics "lem_3_18_p366_subspace_graded"]
theorem isGradedOfRank_Icc {s t : FinDimSubspace F} (hst : s ≤ t) :
    IsGradedOfRank (Set.Icc s t) (Module.finrank F t.1 - Module.finrank F s.1) :=
  (isGradedOfRank_submodule F _).of_orderIso (iccOrderIso s t hst)

/-- In `B(q)`, `ℓ(s,t) = dim t - dim s`. -/
@[enumerative_combinatorics "lem_3_18_p366_subspace_length"]
theorem intervalLength_eq {s t : FinDimSubspace F} (hst : s ≤ t) :
    intervalLength s t = Module.finrank F t.1 - Module.finrank F s.1 := by
  rw [intervalLength, posetLength_congr (iccOrderIso s t hst), posetLength_submodule_fin]

/-- Every interval `[s,t]` of `B(q)` is isomorphic to the lattice of subspaces of `Fⁿ`,
`n = ℓ(s,t)`. -/
@[enumerative_combinatorics "lem_3_18_p366_subspace_interval_iso"]
theorem nonempty_orderIso_Icc {s t : FinDimSubspace F} (hst : s ≤ t) :
    Nonempty (Set.Icc s t ≃o Submodule F (Fin (intervalLength s t) → F)) := by
  rw [intervalLength_eq hst]
  exact ⟨iccOrderIso s t hst⟩

/-- The subspace of `ℕ →₀ F` spanned by the first `k` coordinate vectors. -/
noncomputable def coordSubspace (F : Type*) [Field F] (k : ℕ) : FinDimSubspace F :=
  ⟨Finsupp.supported F F (Set.Iio k),
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := F) (R := F) (Set.Iio k)).symm⟩

/-- The coordinate subspaces form a strictly increasing chain in `B(q)`. -/
theorem strictMono_coordSubspace : StrictMono (coordSubspace F) := by
  refine strictMono_nat_of_lt_succ fun k => lt_of_le_of_ne
    (show Finsupp.supported F F (Set.Iio k) ≤ Finsupp.supported F F (Set.Iio (k + 1)) from
      Finsupp.supported_mono (Set.Iio_subset_Iio k.le_succ)) fun h => ?_
  have hmem : Finsupp.single k (1 : F) ∈ Finsupp.supported F F (Set.Iio (k + 1)) :=
    Finsupp.single_mem_supported F 1 (Set.mem_Iio.2 k.lt_succ_self)
  rw [← show (coordSubspace F (k + 1)).1 = Finsupp.supported F F (Set.Iio (k + 1)) from rfl,
    ← h] at hmem
  exact lt_irrefl k ((Finsupp.mem_supported F _).1 hmem
    (by simp : k ∈ (Finsupp.single k (1 : F)).support))

/-- Example 3.18.3(c): for a finite field `F` with `q` elements, `B(q)` is a binomial poset with
factorial function `B(n) = (n)!` evaluated at `q`. -/
@[enumerative_combinatorics "ex_3_18_3c"]
theorem isBinomialPoset [Fintype F] :
    IsBinomialPoset (FinDimSubspace F) fun n => (qFactorial ℕ n).eval (Fintype.card F) where
  exists_infinite_chain := ⟨Set.range (coordSubspace F),
    strictMono_coordSubspace.monotone.isChain_range,
    Set.infinite_range_of_injective strictMono_coordSubspace.injective⟩
  isGradedOfRank_Icc s t hst := by
    rw [intervalLength_eq hst]
    exact isGradedOfRank_Icc hst
  numMaxChains_Icc s t hst := by
    rw [numMaxChains_congr (iccOrderIso s t hst), numMaxChains_submodule_fin,
      intervalLength_eq hst]

end FinDimSubspace

end EnumerativeCombinatorics
