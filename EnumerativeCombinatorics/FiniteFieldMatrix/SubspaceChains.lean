/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Partition.QBinomial
public import EnumerativeCombinatorics.FiniteFieldMatrix.SubspaceCount
public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.Poset.Join
public import EnumerativeCombinatorics.Poset.RankExamples

/-!
# Chains of subspaces over a finite field

The number of maximal chains of the lattice of subspaces of an `n`-dimensional vector space over
a field with `q` elements is the q-factorial `(n)!` evaluated at `q`, and every interval `[s,t]`
of the poset `B(q)` of finite-dimensional subspaces of `ℕ →₀ F` is isomorphic to the lattice of
subspaces of `F ^ (dim t - dim s)` (Stanley, *Enumerative Combinatorics* Vol. 1, Example
3.18.3(c)).

## Flags with prescribed dimensions

Auxiliary results for Section 3.13 of Stanley, *Enumerative Combinatorics* Vol. 1, p. 337: the
number of chains of subspaces of `𝔽_q ^ m` with prescribed dimensions, computed by choosing the
largest subspace first, and the corresponding recursion for q-multinomial coefficients, which
peels off the last part.

## Main results

* `IsGradedOfRank.of_orderIso`, `posetLength_congr`: invariance under order isomorphisms.
* `numMaxChains_eq_sum_atoms`: in a finite poset with `0̂` that is not a point, the maximal
  chains are counted by their atom.
* `numMaxChains_submodule`: the subspace lattice of an `n`-dimensional space has `(n)!_q`
  maximal chains.
* `FinDimSubspace.iccOrderIso`: `[s,t] ≃o Submodule F (Fin (dim t - dim s) → F)`.

## Implementation notes

A maximal chain of a finite poset with `0̂` contains exactly one atom `a`, and removing `0̂`
leaves a maximal chain of `[a, ∞)`. For subspaces, `[L, V]` is the subspace lattice of `V ⧸ L`,
which gives the recursion `(n+1)! = (n+1 choose 1) (n)!`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 1][stanley2012]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial Module

section QMultinomial

/-- Reindexing a q-multinomial coefficient along `Fin.cast` does not change it. -/
theorem qMultinomial_comp_cast (R : Type*) [CommSemiring R] {m m' : ℕ} (h : m = m')
    (a : Fin m' → ℕ) : qMultinomial R (fun i => a (Fin.cast h i)) = qMultinomial R a := by
  subst h
  rfl

/-- The q-multinomial coefficient peels off its last part: with `N = b₁ + ⋯ + b_k`,
`(N + c; b₁, …, b_k, c) = (N + c  N) (N; b₁, …, b_k)`. -/
theorem qMultinomial_nat_snoc {k : ℕ} (b : Fin k → ℕ) (c : ℕ) :
    qMultinomial ℕ (Fin.snoc b c : Fin (k + 1) → ℕ) =
      qBinom ℕ (∑ i, b i + c) (∑ i, b i) * qMultinomial ℕ b := by
  have h1 := qFactorial_sum_eq_qMultinomial_mul ℕ (Fin.snoc b c : Fin (k + 1) → ℕ)
  have h2 := qFactorial_sum_eq_qMultinomial_mul ℕ b
  have h3 := qFactorial_eq_qBinom_mul ℕ (Nat.le_add_right (∑ i, b i) c)
  simp only [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last] at h1
  rw [Nat.add_sub_cancel_left, h2] at h3
  have hne : (∏ i, qFactorial ℕ (b i)) * qFactorial ℕ c ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.2 fun i _ => qFactorial_ne_zero ℕ _) (qFactorial_ne_zero ℕ _)
  refine mul_right_cancel₀ hne ?_
  calc _ = qFactorial ℕ (∑ i, b i + c) := h1.symm
    _ = _ := by rw [h3]; ring

/-- With `n = a₁ + ⋯ + a_{k+1}` and `N = a₁ + ⋯ + a_k`,
`(n; a₁, …, a_{k+1}) = (n  N) (N; a₁, …, a_k)`. -/
theorem qMultinomial_nat_eq_qBinom_mul_init {k : ℕ} (a : Fin (k + 1) → ℕ) :
    qMultinomial ℕ a =
      qBinom ℕ (∑ i, a i) (∑ i, Fin.init a i) * qMultinomial ℕ (Fin.init a) := by
  conv_lhs => rw [← Fin.snoc_init_self a]
  rw [qMultinomial_nat_snoc, Fin.sum_univ_castSucc a]
  rfl

end QMultinomial

section ChainTransfer

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- An order embedding `φ : α ↪o β` identifies the chains of `α` with the chains of `β` inside
the range of `φ`, compatibly with functions `f` on `α` and `g` on `β` with `g ∘ φ = f`. -/
theorem subspaceFlag_card_chains_eq_of_orderEmbedding (φ : α ↪o β) (f : α → ℕ) (g : β → ℕ)
    (hfg : ∀ a, g (φ a) = f a) (P : β → Prop) (hP : ∀ b, P b ↔ b ∈ Set.range φ)
    (S : Finset ℕ) :
    Nat.card {c : Finset α // IsChain (· ≤ ·) (c : Set α) ∧ c.image f = S} =
      Nat.card {d : Finset β // IsChain (· ≤ ·) (d : Set β) ∧ (∀ b ∈ d, P b) ∧
        d.image g = S} := by
  classical
  refine Nat.card_congr (Equiv.ofBijective
    (fun c => ⟨c.1.map φ.toEmbedding, ?_, ?_, ?_⟩) ⟨?_, ?_⟩)
  · rw [coe_map]
    exact c.2.1.image φ
  · intro b hb
    obtain ⟨a, -, rfl⟩ := mem_map.1 hb
    exact (hP _).2 ⟨a, rfl⟩
  · rw [map_eq_image, image_image]
    exact (image_congr fun a _ => hfg a).trans c.2.2
  · intro c c' h
    exact Subtype.ext (map_injective _ (congrArg Subtype.val h))
  · rintro ⟨d, hd1, hd2, hd3⟩
    have hd : d = (d.preimage φ φ.injective.injOn).map φ.toEmbedding := by
      ext b
      simp only [mem_map, mem_preimage]
      constructor
      · intro hb
        obtain ⟨a, rfl⟩ := (hP b).1 (hd2 b hb)
        exact ⟨a, hb, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    refine ⟨⟨d.preimage φ φ.injective.injOn, ?_, ?_⟩, Subtype.ext hd.symm⟩
    · intro x hx y hy hxy
      exact (hd1 (mem_preimage.1 hx) (mem_preimage.1 hy) (φ.injective.ne hxy)).imp
        φ.le_iff_le.1 φ.le_iff_le.1
    · rw [← hd3]
      conv_rhs => rw [hd]
      rw [map_eq_image, image_image]
      exact image_congr fun a _ => (hfg a).symm

end ChainTransfer

section Subspaces

variable (F : Type*) [Field F]

/-- A subspace `W` of dimension `s` of `Fᵐ` carries an order embedding of the subspaces of `Fˢ`
onto the subspaces of `Fᵐ` contained in `W`, preserving dimensions. -/
theorem subspaceFlag_exists_orderEmbedding {m s : ℕ} (W : Submodule F (Fin m → F))
    (hW : finrank F W = s) :
    ∃ φ : Submodule F (Fin s → F) ↪o Submodule F (Fin m → F),
      (∀ d, finrank F (φ d) = finrank F d) ∧ ∀ b, b ≤ W ↔ b ∈ Set.range φ := by
  let e : (Fin s → F) ≃ₗ[F] W := LinearEquiv.ofFinrankEq _ _ (by simp [hW])
  let ψ : Submodule F W ↪o Submodule F (Fin m → F) :=
    OrderEmbedding.ofMapLEIff (Submodule.map W.subtype) fun a b =>
      Submodule.map_le_map_iff_of_injective W.injective_subtype a b
  refine ⟨(Submodule.orderIsoMapComap e).toOrderEmbedding.trans ψ, fun d => ?_, fun b => ?_⟩
  · change finrank F (Submodule.map W.subtype (Submodule.map (e : (Fin s → F) →ₗ[F] W) d)) = _
    rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]
  · constructor
    · intro hb
      refine ⟨(Submodule.orderIsoMapComap e).symm (Submodule.comap W.subtype b), ?_⟩
      simp only [RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
        OrderIso.apply_symm_apply, ψ, OrderEmbedding.coe_ofMapLEIff]
      rw [Submodule.map_comap_subtype, inf_eq_right.2 hb]
    · rintro ⟨d, rfl⟩
      exact Submodule.map_subtype_le _ _

/-- There is exactly one chain of subspaces with no dimensions: the empty one. -/
theorem subspaceFlag_card_chains_empty (m : ℕ) :
    Nat.card {c : Finset (Submodule F (Fin m → F)) //
      IsChain (· ≤ ·) (c : Set (Submodule F (Fin m → F))) ∧
        c.image (fun W : Submodule F (Fin m → F) => finrank F W) = ∅} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨∅, by simp⟩, fun c => Subtype.ext ?_⟩
  simpa using c.2.2

/-- In a chain of subspaces, a member whose dimension is at most that of `W ∈ c` lies in `W`. -/
theorem le_of_mem_chain_of_finrank_le {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {c : Set (Submodule F V)} (hc : IsChain (· ≤ ·) c)
    {W b : Submodule F V} (hW : W ∈ c) (hb : b ∈ c) (hbW : finrank F b ≤ finrank F W) :
    b ≤ W := by
  rcases eq_or_ne b W with rfl | hne
  · exact le_rfl
  refine (hc hb hW hne).resolve_right fun h => ?_
  have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h hne.symm)
  omega

/-- Two members of a chain of subspaces with the same dimension are equal. -/
theorem eq_of_mem_chain_of_finrank_eq {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {c : Set (Submodule F V)} (hc : IsChain (· ≤ ·) c)
    {a b : Submodule F V} (ha : a ∈ c) (hb : b ∈ c) (hab : finrank F a = finrank F b) : a = b :=
  Submodule.eq_of_le_of_finrank_eq (le_of_mem_chain_of_finrank_le F hc hb ha hab.le) hab

/-- The chains of subspaces of `Fᵐ` with set of dimensions `insert s S'`, `S' < s`, through a
fixed `s`-dimensional subspace `W` are counted by the chains of subspaces of `Fˢ` with set of
dimensions `S'`. -/
theorem subspaceFlag_card_chains_insert_mem [Finite F] {m s : ℕ} {S' : Finset ℕ}
    (hS' : ∀ x ∈ S', x < s) (W : Submodule F (Fin m → F)) (hW' : finrank F W = s) :
    Nat.card {c : Finset (Submodule F (Fin m → F)) //
      (IsChain (· ≤ ·) (c : Set (Submodule F (Fin m → F))) ∧
        c.image (fun W : Submodule F (Fin m → F) => finrank F W) = insert s S') ∧ W ∈ c} =
      Nat.card {c : Finset (Submodule F (Fin s → F)) //
        IsChain (· ≤ ·) (c : Set (Submodule F (Fin s → F))) ∧
          c.image (fun W : Submodule F (Fin s → F) => finrank F W) = S'} := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨φ, hφ1, hφ2⟩ := subspaceFlag_exists_orderEmbedding F W hW'
  rw [subspaceFlag_card_chains_eq_of_orderEmbedding φ _
    (fun W : Submodule F (Fin m → F) => finrank F W) hφ1
    (· ≤ W) hφ2, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  refine card_nbij' (fun c => c.erase W) (fun d => insert W d) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hc ⊢
    obtain ⟨⟨hc1, hc2⟩, hWc⟩ := hc
    have hle : ∀ b ∈ c, b ≤ W := fun b hb => by
      refine le_of_mem_chain_of_finrank_le F hc1 hWc hb ?_
      rcases mem_insert.1 (hc2 ▸ mem_image_of_mem (fun W : Submodule F _ => finrank F W) hb)
        with h | h
      · exact (h.trans hW'.symm).le
      · have := hS' _ h
        omega
    refine ⟨hc1.mono (by simp), fun b hb => hle b (mem_of_mem_erase hb), ?_⟩
    ext x
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨b, ⟨hbW, hb⟩, rfl⟩
      rcases mem_insert.1 (hc2 ▸ mem_image_of_mem _ hb : finrank F b ∈ insert s S') with h' | h'
      · exact absurd (Submodule.eq_of_le_of_finrank_eq (hle b hb) (h'.trans hW'.symm)) hbW
      · exact h'
    · intro hx
      have hmem : x ∈ c.image (fun W : Submodule F _ => finrank F W) := hc2 ▸ mem_insert_of_mem hx
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hmem
      refine ⟨b, ⟨fun h => ?_, hb⟩, rfl⟩
      subst h
      have := hS' _ hx
      omega
  · intro d hd
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hd ⊢
    obtain ⟨hd1, hd2, hd3⟩ := hd
    refine ⟨⟨?_, ?_⟩, mem_insert_self _ _⟩
    · rw [coe_insert]
      exact hd1.insert fun b hb _ => Or.inr (hd2 b hb)
    · rw [image_insert, hd3, hW']
  · intro c hc
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hc
    exact insert_erase hc.2
  · intro d hd
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hd
    refine erase_insert fun hWd => ?_
    have := hS' _ (hd.2.2 ▸ mem_image_of_mem _ hWd : finrank F W ∈ S')
    omega

/-- Choosing the largest subspace first: the chains of subspaces of `Fᵐ` with set of dimensions
`insert s S'`, `S' < s`, are counted by the `s`-dimensional subspaces times the chains of
subspaces of `Fˢ` with set of dimensions `S'`. -/
theorem subspaceFlag_card_chains_insert [Finite F] {m s : ℕ} {S' : Finset ℕ}
    (hS' : ∀ x ∈ S', x < s) :
    Nat.card {c : Finset (Submodule F (Fin m → F)) //
      IsChain (· ≤ ·) (c : Set (Submodule F (Fin m → F))) ∧
        c.image (fun W : Submodule F (Fin m → F) => finrank F W) = insert s S'} =
      Nat.card {W : Submodule F (Fin m → F) // finrank F W = s} *
        Nat.card {c : Finset (Submodule F (Fin s → F)) //
          IsChain (· ≤ ·) (c : Set (Submodule F (Fin s → F))) ∧
            c.image (fun W : Submodule F (Fin s → F) => finrank F W) = S'} := by
  classical
  have : Fintype F := Fintype.ofFinite F
  set A := (univ : Finset (Finset (Submodule F (Fin m → F)))).filter
    fun c : Finset (Submodule F (Fin m → F)) =>
      IsChain (· ≤ ·) (c : Set (Submodule F (Fin m → F))) ∧
        c.image (fun W : Submodule F (Fin m → F) => finrank F W) = insert s S' with hA
  set Ws := (univ : Finset (Submodule F (Fin m → F))).filter
    fun W : Submodule F (Fin m → F) => finrank F W = s with hWs
  have hfib : ∀ W ∈ Ws, #(A.filter fun c => W ∈ c) =
      Nat.card {c : Finset (Submodule F (Fin s → F)) //
        IsChain (· ≤ ·) (c : Set (Submodule F (Fin s → F))) ∧
          c.image (fun W : Submodule F (Fin s → F) => finrank F W) = S'} := fun W hW => by
    rw [hA, filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact subspaceFlag_card_chains_insert_mem F hS' W (mem_filter.1 hW).2
  have hone : ∀ c ∈ A, #(Ws.filter fun W => W ∈ c) = 1 := by
    intro c hc
    simp only [hA, mem_filter, mem_univ, true_and] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hs : s ∈ c.image (fun W : Submodule F _ => finrank F W) := hc2 ▸ mem_insert_self _ _
    obtain ⟨W, hWc, hWs'⟩ := mem_image.1 hs
    refine card_eq_one.2 ⟨W, ?_⟩
    ext W'
    simp only [hWs, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨hW's, hW'c⟩ => eq_of_mem_chain_of_finrank_eq F hc1 hW'c hWc
      (hW's.trans hWs'.symm), by rintro rfl; exact ⟨hWs', hWc⟩⟩
  have hcount : #A = ∑ W ∈ Ws, #(A.filter fun c => W ∈ c) := by
    rw [card_eq_sum_ones, sum_congr rfl fun c hc => (hone c hc).symm]
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hA, hcount, sum_congr rfl hfib,
    sum_const, smul_eq_mul, hWs, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

end Subspaces

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open Finset Polynomial

section OrderIso

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- Being graded of rank `n` is invariant under order isomorphisms. -/
theorem IsGradedOfRank.of_orderIso {n : ℕ} (h : IsGradedOfRank β n) (e : α ≃o β) :
    IsGradedOfRank α n := fun C hC => by
  rw [← e.injective.encard_image]
  exact h _ (hC.image e)

/-- Order isomorphic posets have the same length. -/
theorem posetLength_congr (e : α ≃o β) : posetLength α = posetLength β := by
  rw [posetLength, posetLength, Order.krullDim_eq_of_orderIso e]

/-- A one-point poset has exactly one maximal chain. -/
theorem numMaxChains_of_subsingleton [Nonempty α] [Subsingleton α] : numMaxChains α = 1 := by
  have hmax : IsMaxChain (· ≤ ·) (Set.univ : Set α) :=
    ⟨Set.subsingleton_univ.isChain, fun _ _ h => (Set.univ_subset_iff.1 h).symm⟩
  rw [numMaxChains, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun C D => Subtype.ext ?_⟩, ⟨⟨_, hmax⟩⟩⟩
  rw [C.2.2 hmax.1 (Set.subset_univ _), D.2.2 hmax.1 (Set.subset_univ _)]

end OrderIso

section Atoms

variable {α : Type*} [PartialOrder α]

/-- A set is a maximal chain iff it is a chain containing every element comparable with all of
its elements. -/
theorem isMaxChain_iff_forall_comparable {C : Set α} :
    IsMaxChain (· ≤ ·) C ↔
      IsChain (· ≤ ·) C ∧ ∀ y, (∀ c ∈ C, c ≤ y ∨ y ≤ c) → y ∈ C := by
  refine ⟨fun hC => ⟨hC.1, fun y hy => IsMaxChain.mem_of_forall_comparable hC hy⟩,
    fun h => ⟨h.1, ?_⟩⟩
  intro D hD hCD
  refine hCD.antisymm fun y hy => h.2 y fun c hc => ?_
  rcases eq_or_ne c y with rfl | hne
  · exact Or.inl le_rfl
  · exact hD (hCD hc) hy hne

variable [OrderBot α]

/-- A maximal chain through an atom `a` lies in `{⊥} ∪ [a, ∞)`. -/
theorem subset_insert_bot_Ici {C : Set α} (hC : IsMaxChain (· ≤ ·) C) {a : α} (ha : ⊥ ⋖ a)
    (haC : a ∈ C) : C ⊆ insert ⊥ (Set.Ici a) := by
  intro x hx
  rcases eq_or_ne x a with rfl | hxa
  · exact Or.inr le_rfl
  rcases hC.1 haC hx (Ne.symm hxa) with h | h
  · exact Or.inr h
  · refine Or.inl (by_contra fun hx0 => ha.2 (bot_lt_iff_ne_bot.2 hx0) (lt_of_le_of_ne h hxa))

/-- Two atoms in a chain are equal. -/
theorem eq_of_bot_covBy_of_isChain {C : Set α} (hC : IsChain (· ≤ ·) C) {a b : α}
    (ha : ⊥ ⋖ a) (hb : ⊥ ⋖ b) (haC : a ∈ C) (hbC : b ∈ C) : a = b := by
  by_contra hne
  rcases hC haC hbC hne with h | h
  · exact hb.2 ha.1 (lt_of_le_of_ne h hne)
  · exact ha.2 hb.1 (lt_of_le_of_ne h (Ne.symm hne))

/-- In a finite poset with `0̂` that is not a point, every maximal chain contains an atom. -/
theorem exists_bot_covBy_mem_of_isMaxChain [Finite α] {C : Set α} (hC : IsMaxChain (· ≤ ·) C)
    (hα : ¬ IsMax (⊥ : α)) : ∃ a ∈ C, ⊥ ⋖ a := by
  obtain ⟨b, hb⟩ := not_isMax_iff.1 hα
  have hne : ∃ x ∈ C, x ≠ ⊥ := by
    by_contra! h
    have hbC : b ∈ C := IsMaxChain.mem_of_forall_comparable hC fun c hc =>
      Or.inl ((h c hc) ▸ bot_le)
    exact hb.ne' (h b hbC)
  obtain ⟨x, hxC, hx0⟩ := hne
  obtain ⟨a, ⟨haC, ha0⟩, hmin⟩ :=
    (Set.toFinite {x | x ∈ C ∧ x ≠ ⊥}).exists_minimal ⟨x, hxC, hx0⟩
  refine ⟨a, haC, bot_lt_iff_ne_bot.2 ha0, fun c hc hca => ?_⟩
  have hcC : c ∈ C := IsMaxChain.mem_of_forall_comparable hC fun x hx => by
    rcases eq_or_ne x ⊥ with rfl | hx0
    · exact Or.inl bot_le
    · rcases hC.1.total haC hx with h | h
      · exact Or.inr (hca.le.trans h)
      · exact Or.inr (hca.le.trans (hmin ⟨hx, hx0⟩ h))
  exact (hmin ⟨hcC, hc.ne'⟩ hca.le).not_gt hca

/-- The maximal chains through an atom `a` correspond to the maximal chains of `[a, ∞)`. -/
def maxChainsThroughEquiv {a : α} (ha : ⊥ ⋖ a) :
    {C : Set α // IsMaxChain (· ≤ ·) C ∧ a ∈ C} ≃ {D : Set (Set.Ici a) // IsMaxChain (· ≤ ·) D}
    where
  toFun C := ⟨Subtype.val ⁻¹' C.1, by
    refine isMaxChain_iff_forall_comparable.2 ⟨fun x hx y hy hxy => C.2.1.1 hx hy
      (Subtype.coe_injective.ne hxy), fun y hy =>
        IsMaxChain.mem_of_forall_comparable C.2.1 fun c hc => ?_⟩
    rcases subset_insert_bot_Ici C.2.1 ha C.2.2 hc with rfl | hca
    · exact Or.inl bot_le
    · exact hy ⟨c, hca⟩ hc⟩
  invFun D := ⟨insert ⊥ (Subtype.val '' D.1), by
    have haD : a ∈ Subtype.val '' D.1 := ⟨⊥, D.2.bot_mem, rfl⟩
    refine ⟨isMaxChain_iff_forall_comparable.2 ⟨?_, fun y hy => ?_⟩, Or.inr haD⟩
    · refine IsChain.insert ?_ fun _ _ _ => Or.inl bot_le
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact D.2.1 hx hy fun h => hne (h ▸ rfl)
    rcases hy a (Or.inr haD) with h | h
    · refine Or.inr ⟨⟨y, h⟩, IsMaxChain.mem_of_forall_comparable D.2 fun z hz => ?_, rfl⟩
      exact hy z (Or.inr ⟨z, hz, rfl⟩)
    · rcases eq_or_ne y a with rfl | hya
      · exact Or.inr haD
      · exact Or.inl (by_contra fun hy0 =>
          ha.2 (bot_lt_iff_ne_bot.2 hy0) (lt_of_le_of_ne h hya))⟩
  left_inv C := by
    refine Subtype.ext ?_
    change insert ⊥ (Subtype.val '' (Subtype.val ⁻¹' C.1)) = C.1
    rw [Subtype.image_preimage_coe]
    refine Set.Subset.antisymm (Set.insert_subset C.2.1.bot_mem Set.inter_subset_right)
      fun x hx => ?_
    rcases subset_insert_bot_Ici C.2.1 ha C.2.2 hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hx⟩
  right_inv D := by
    refine Subtype.ext (Set.ext fun z => ?_)
    change (z : α) ∈ insert ⊥ (Subtype.val '' D.1) ↔ z ∈ D.1
    rw [Set.mem_insert_iff, Subtype.val_injective.mem_set_image]
    refine ⟨fun h => h.resolve_left fun h0 => ?_, Or.inr⟩
    exact ha.1.ne' (le_bot_iff.1 (h0 ▸ z.2))

/-- In a finite poset with `0̂` that is not a point, the maximal chains are counted by the atom
they contain. -/
theorem numMaxChains_eq_sum_atoms [Finite α] (hα : ¬ IsMax (⊥ : α)) [Fintype {a : α // ⊥ ⋖ a}] :
    numMaxChains α = ∑ a : {a : α // ⊥ ⋖ a}, numMaxChains (Set.Ici a.1) := by
  classical
  have e : {C : Set α // IsMaxChain (· ≤ ·) C} ≃
      Σ a : {a : α // ⊥ ⋖ a}, {C : Set α // IsMaxChain (· ≤ ·) C ∧ a.1 ∈ C} :=
    { toFun := fun C =>
        ⟨⟨_, (exists_bot_covBy_mem_of_isMaxChain C.2 hα).choose_spec.2⟩,
          ⟨C.1, C.2, (exists_bot_covBy_mem_of_isMaxChain C.2 hα).choose_spec.1⟩⟩
      invFun := fun p => ⟨p.2.1, p.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun p => by
        refine Sigma.subtype_ext (Subtype.ext ?_) rfl
        have h := (exists_bot_covBy_mem_of_isMaxChain p.2.2.1 hα).choose_spec
        exact eq_of_bot_covBy_of_isChain p.2.2.1.1 h.2 p.1.2 h.1 p.2.2.2 }
  have : ∀ a : {a : α // ⊥ ⋖ a}, Finite {C : Set α // IsMaxChain (· ≤ ·) C ∧ a.1 ∈ C} :=
    fun _ => inferInstance
  rw [numMaxChains, Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun a _ => Nat.card_congr (maxChainsThroughEquiv a.2)

end Atoms

section Subspaces

variable (F : Type*) [Field F]

/-- The subspace lattice of a finite-dimensional `V` has as many maximal chains as that of
`Fin (finrank F V) → F`. -/
theorem numMaxChains_submodule_eq_fin (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] :
    numMaxChains (Submodule F V) = numMaxChains (Submodule F (Fin (Module.finrank F V) → F)) :=
  numMaxChains_congr (Submodule.orderIsoMapComap (LinearEquiv.ofFinrankEq _ _ (by simp)))

/-- A finite-dimensional space over a finite field has finitely many subspaces. -/
theorem finite_submodule [Finite F] (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] : Finite (Submodule F V) :=
  have : Finite V := Module.finite_of_finite F
  Finite.of_injective (fun W : Submodule F V => (W : Set V)) SetLike.coe_injective

/-- The lattice of subspaces of `Fⁿ` has `(n)!` maximal chains, evaluated at `q = #F`. -/
theorem numMaxChains_submodule_fin [Fintype F] (n : ℕ) :
    numMaxChains (Submodule F (Fin n → F)) = (qFactorial ℕ n).eval (Fintype.card F) := by
  classical
  induction n with
  | zero => simp [numMaxChains_of_subsingleton, qFactorial]
  | succ n ih =>
    have := finite_submodule F (Fin (n + 1) → F)
    have hα : ¬ IsMax (⊥ : Submodule F (Fin (n + 1) → F)) := not_isMax_of_lt bot_lt_top
    have hfib (a : {a : Submodule F (Fin (n + 1) → F) // ⊥ ⋖ a}) :
        numMaxChains (Set.Ici a.1) = (qFactorial ℕ n).eval (Fintype.card F) := by
      have hdim : Module.finrank F ((Fin (n + 1) → F) ⧸ a.1) = n := by
        have h1 := Submodule.finrank_quotient_add_finrank a.1
        have h2 := Submodule.isAtom_iff_finrank_eq_one.1 (bot_covBy_iff.1 a.2)
        simp only [Module.finrank_fin_fun] at h1
        omega
      rw [← numMaxChains_congr (Submodule.comapMkQRelIso a.1), numMaxChains_submodule_eq_fin,
        hdim, ih]
    have hatoms : Fintype.card {a : Submodule F (Fin (n + 1) → F) // ⊥ ⋖ a} =
        (qBinom ℕ (n + 1) 1).eval (Fintype.card F) := by
      rw [← card_finrank_eq_qBinom_eval, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun W => by
        rw [bot_covBy_iff, Submodule.isAtom_iff_finrank_eq_one])
    rw [numMaxChains_eq_sum_atoms hα, Finset.sum_congr rfl fun a _ => hfib a, Finset.sum_const,
      Finset.card_univ, hatoms, smul_eq_mul,
      qFactorial_eq_qBinom_mul ℕ (show 1 ≤ n + 1 by omega)]
    simp [qFactorial, qNat]

/-- The lattice of subspaces of an `n`-dimensional space over `F` has `(n)!` maximal chains,
evaluated at `q = #F`. -/
theorem numMaxChains_submodule [Fintype F] (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] :
    numMaxChains (Submodule F V) =
      (qFactorial ℕ (Module.finrank F V)).eval (Fintype.card F) := by
  rw [numMaxChains_submodule_eq_fin, numMaxChains_submodule_fin]

/-- The lattice of subspaces of `Fⁿ` has length `n`. -/
theorem posetLength_submodule_fin (n : ℕ) : posetLength (Submodule F (Fin n → F)) = n := by
  rw [posetLength, ← Module.coe_length, Module.length_eq_finrank]
  simp

end Subspaces

namespace FinDimSubspace

variable {F : Type*} [Field F]

/-- For `s ≤ t` in `B(q)`, the interval `[s,t]` is the set of subspaces of `t` containing `s`. -/
noncomputable def iccOrderIsoIci (s t : FinDimSubspace F) (hst : s ≤ t) :
    Set.Ici (Submodule.comap t.1.subtype s.1) ≃o Set.Icc s t where
  toFun p := ⟨⟨Submodule.map t.1.subtype p.1, by
      have : FiniteDimensional F t.1 := t.2
      infer_instance⟩, by
      change s.1 ≤ _
      have := Submodule.map_mono (f := t.1.subtype) p.2
      rwa [Submodule.map_comap_subtype, inf_eq_right.2 hst] at this,
    show Submodule.map t.1.subtype p.1 ≤ t.1 from Submodule.map_subtype_le _ _⟩
  invFun W := ⟨Submodule.comap t.1.subtype W.1.1, Submodule.comap_mono W.2.1⟩
  left_inv p := Subtype.ext (Submodule.comap_map_eq_of_injective t.1.injective_subtype _)
  right_inv W := by
    refine Subtype.ext (Subtype.ext ?_)
    change Submodule.map t.1.subtype (Submodule.comap t.1.subtype W.1.1) = W.1.1
    rw [Submodule.map_comap_subtype, inf_eq_right.2 W.2.2]
  map_rel_iff' {p p'} :=
    Submodule.map_le_map_iff_of_injective t.1.injective_subtype p.1 p'.1

/-- For `s ≤ t` in `B(q)`, the interval `[s,t]` is isomorphic to the lattice of subspaces of
`F ^ (dim t - dim s)`. -/
noncomputable def iccOrderIso (s t : FinDimSubspace F) (hst : s ≤ t) :
    Set.Icc s t ≃o Submodule F (Fin (Module.finrank F t.1 - Module.finrank F s.1) → F) :=
  have : FiniteDimensional F t.1 := t.2
  (iccOrderIsoIci s t hst).symm.trans <|
    (Submodule.comapMkQRelIso (Submodule.comap t.1.subtype s.1)).symm.trans <|
      Submodule.orderIsoMapComap <| LinearEquiv.ofFinrankEq _ _ <| by
        have h1 := Submodule.finrank_quotient_add_finrank (Submodule.comap t.1.subtype s.1)
        rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hst)] at h1
        simp only [Module.finrank_fin_fun]
        omega

end FinDimSubspace

end EnumerativeCombinatorics
