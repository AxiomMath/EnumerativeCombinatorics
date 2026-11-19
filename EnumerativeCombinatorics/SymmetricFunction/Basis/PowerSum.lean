/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSumHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSumCoeff

/-!
# Power sums in the monomial basis

Section 7.7 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 297-298.
The power sum `p_λ` expands in the monomial basis with coefficients `R_{λμ}` counting ordered
partitions of `[ℓ(λ)]` whose block sums are the parts of `μ` (Proposition 7.7.1). The matrix
`(R_{λμ})` is triangular for dominance with diagonal `∏ᵢ mᵢ(λ)!` (Corollary 7.7.2), so over `ℚ`
the `p_λ` form a basis of `Λⁿ` and of `Λ`, and `Λ = ℚ[p₁, p₂, …]`. The basis statements are false
over `ℤ`: `p₁² = m₂ + 2 m₁₁`, so `m₁₁` is not an integral combination of `p₂ = m₂` and `p₁²`.

The book's variable `x_i` is the variable `X (i - 1)`, and its part `λ_i` is
`partitionPart λ (i - 1)`.

## Main definitions

* `EnumerativeCombinatorics.orderedPartitionCount`: `R_{λμ}`, the number of ordered partitions
  `(B_1, …, B_k)` of `[ℓ(λ)]`, `k = ℓ(μ)`, with `μ_j = ∑_{i ∈ B_j} λ_i` ((7.15)).

## Main results

* `EnumerativeCombinatorics.psumPartFun_eq_sum_orderedPartitionCount`: Proposition 7.7.1,
  `p_λ = ∑_{μ ⊢ n} R_{λμ} m_μ`.
* `EnumerativeCombinatorics.dominanceLE_of_coeff_psumPartFun_ne_zero`: `R_{λμ} ≠ 0` implies
  `λ ≤ μ` in dominance order.
* `EnumerativeCombinatorics.coeff_partitionExp_psumPartFun_self`: (7.16), `R_{λλ} = ∏ᵢ mᵢ(λ)!`.
* `EnumerativeCombinatorics.exists_basis_psumPartFun`: `{p_λ : λ ⊢ n}` is a basis of `Λⁿ_ℚ`.
* `EnumerativeCombinatorics.exists_basis_psumPartFun_par`: `{p_λ : λ ∈ Par}` is a basis of `Λ_ℚ`.
* `EnumerativeCombinatorics.exists_algEquiv_psumFun`: `Λ_ℚ = ℚ[p₁, p₂, …]`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^d` in `p_λ` is the number of maps `f : [ℓ(λ)] → ℕ` with
`∑ᵢ λ_i e_{f i} = d`. -/
theorem coeff_psumPartFun {n : ℕ} (lam : n.Partition) (d : ℕ →₀ ℕ) :
    coeff d (psumPartFun R lam) =
      Nat.card {f : Fin lam.parts.card → ℕ //
        ∑ i, Finsupp.single (f i) (partitionPart lam i) = d} := by
  rw [psumPartFun_eq_prod]
  exact coeff_prod_psumFun R _ (fun i => (partitionPart_pos lam i).ne') d

/-- The count of `coeff_psumPartFun` is `R_{λμ}` as soon as a bijection `[ℓ(μ)] ≃ supp d` carries
the parts of `μ` to the exponents of `d`. -/
theorem card_sum_single_eq_orderedPartitionCount {n : ℕ} (lam μ : n.Partition) (d : ℕ →₀ ℕ)
    (e : Fin μ.parts.card ≃ d.support) (he : ∀ j, d (e j) = partitionPart μ j) :
    Nat.card {f : Fin lam.parts.card → ℕ //
        ∑ i, Finsupp.single (f i) (partitionPart lam i) = d} =
      orderedPartitionCount lam μ :=
  card_sum_single_eq_card _ (fun i => (partitionPart_pos lam i).ne') d _ e he

/-- The coefficient of `x^μ` in `p_λ` is `R_{λμ}`. -/
theorem coeff_partitionExp_psumPartFun {n : ℕ} (lam μ : n.Partition) :
    coeff (partitionExp μ) (psumPartFun R lam) = orderedPartitionCount lam μ := by
  let e : Fin μ.parts.card ≃ (partitionExp μ).support := Equiv.ofBijective
    (fun j => ⟨j, Finsupp.mem_support_iff.mpr (partitionPart_pos μ j).ne'⟩)
    ⟨fun j j' h => Fin.ext (congrArg Subtype.val h), fun x =>
      ⟨⟨x, not_le.mp fun hx => Finsupp.mem_support_iff.mp x.2 (partitionPart_eq_zero_of_le μ hx)⟩,
        rfl⟩⟩
  rw [coeff_psumPartFun, card_sum_single_eq_orderedPartitionCount lam μ _ e fun _ => rfl]

/-- The coefficient of `x^d` in `m_μ` is `1` when the multiset of nonzero exponents of `d` is
the multiset of parts of `μ`. -/
theorem coeff_monomialSymm_of_expMultiset_eq {n : ℕ} {μ : n.Partition} {d : ℕ →₀ ℕ}
    (h : expMultiset d = μ.parts) : coeff d (monomialSymm R μ) = 1 := by
  simp [coeff_apply, monomialSymm, h]

/-- The coefficient of `x^d` in `m_μ` is `0` when the multiset of nonzero exponents of `d` is
not the multiset of parts of `μ`. -/
theorem coeff_monomialSymm_of_expMultiset_ne {n : ℕ} {μ : n.Partition} {d : ℕ →₀ ℕ}
    (h : expMultiset d ≠ μ.parts) : coeff d (monomialSymm R μ) = 0 := by
  simp [coeff_apply, monomialSymm, h]

/-- Proposition 7.7.1 (p. 297): `p_λ = ∑_{μ ⊢ n} R_{λμ} m_μ`, where `R_{λμ}` is the number of
ordered partitions of `[ℓ(λ)]` with block sums the parts of `μ`. -/
@[enumerative_combinatorics "prop_7_7_1"]
theorem psumPartFun_eq_sum_orderedPartitionCount {n : ℕ} (lam : n.Partition) :
    psumPartFun R lam =
      ∑ μ : n.Partition, (orderedPartitionCount lam μ : R) • monomialSymm R μ := by
  ext d
  rw [coeff_psumPartFun, map_sum]
  simp only [map_smul, smul_eq_mul]
  by_cases h : ∃ μ : n.Partition, expMultiset d = μ.parts
  · obtain ⟨μ₀, hμ₀⟩ := h
    rw [Finset.sum_eq_single μ₀]
    · obtain ⟨e, he⟩ := exists_equiv_support μ₀ d hμ₀
      rw [card_sum_single_eq_orderedPartitionCount lam μ₀ d e he,
        coeff_monomialSymm_of_expMultiset_eq R hμ₀, mul_one]
    · intro μ _ hne
      rw [coeff_monomialSymm_of_expMultiset_ne R
        fun h' => hne (Nat.Partition.ext (h'.symm.trans hμ₀)), mul_zero]
    · simp
  · rw [Finset.sum_eq_zero fun μ _ => by
      rw [coeff_monomialSymm_of_expMultiset_ne R fun h' => h ⟨μ, h'⟩, mul_zero]]
    have : IsEmpty {f : Fin lam.parts.card → ℕ //
        ∑ i, Finsupp.single (f i) (partitionPart lam i) = d} :=
      ⟨fun f => h (exists_partition_expMultiset _ (sum_univ_partitionPart lam) d f.1 f.2)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- Corollary 7.7.2 (p. 298): if the coefficient `R_{λμ}` of `x^μ` in `p_λ` is nonzero, then
`λ ≤ μ` in dominance order. -/
@[enumerative_combinatorics "cor_7_7_2a"]
theorem dominanceLE_of_coeff_psumPartFun_ne_zero {n : ℕ} (lam μ : n.Partition)
    (h : coeff (partitionExp μ) (psumPartFun R lam) ≠ 0) : DominanceLE lam μ := by
  classical
  rw [coeff_partitionExp_psumPartFun] at h
  have h' : orderedPartitionCount lam μ ≠ 0 := fun h0 => h (by rw [h0, Nat.cast_zero])
  obtain ⟨⟨g, hg⟩⟩ := (Nat.card_ne_zero.mp h').1
  intro k
  set S := univ.filter fun i : Fin lam.parts.card => (i : ℕ) < k
  have hL : ∑ j ∈ range k, partitionPart lam j = ∑ i ∈ S, partitionPart lam i := by
    rw [show ∑ i ∈ S, partitionPart lam i =
        ∑ x ∈ S.map Fin.valEmbedding, partitionPart lam x from
          (Finset.sum_map S Fin.valEmbedding (partitionPart lam)).symm]
    refine (Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_).symm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact mem_range.mpr (mem_filter.mp hi).2
    · refine partitionPart_eq_zero_of_le lam (not_lt.mp fun hlt => hx' ?_)
      exact Finset.mem_map.mpr ⟨⟨x, hlt⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hx⟩, rfl⟩
  have hT : ∑ i ∈ S, partitionPart lam i ≤ ∑ j ∈ S.image g, partitionPart μ j :=
    calc ∑ i ∈ S, partitionPart lam i
        ≤ ∑ i ∈ univ.filter fun i => g i ∈ S.image g, partitionPart lam i :=
          Finset.sum_le_sum_of_subset fun i hi =>
            mem_filter.mpr ⟨mem_univ _, mem_image_of_mem g hi⟩
      _ = ∑ j ∈ S.image g, ∑ i ∈ (univ.filter fun i => g i ∈ S.image g) with g i = j,
            partitionPart lam i :=
          (Finset.sum_fiberwise_of_maps_to (fun i hi => (mem_filter.mp hi).2) _).symm
      _ = ∑ j ∈ S.image g, ∑ i with g i = j, partitionPart lam i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.filter_filter]
          congr 1
          ext i
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
      _ = ∑ j ∈ S.image g, partitionPart μ j := Finset.sum_congr rfl fun j _ => hg j
  have hc : ((S.image g).map Fin.valEmbedding).card ≤ k := by
    rw [card_map]
    refine card_image_le.trans ?_
    calc S.card = (S.map Fin.valEmbedding).card := (card_map _).symm
      _ ≤ (range k).card := card_le_card fun x hx => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
          exact mem_range.mpr (mem_filter.mp hi).2
      _ = k := card_range k
  rw [hL]
  refine hT.trans ?_
  rw [show ∑ j ∈ S.image g, partitionPart μ j =
      ∑ x ∈ (S.image g).map Fin.valEmbedding, partitionPart μ x from
        (Finset.sum_map (S.image g) Fin.valEmbedding (partitionPart μ)).symm]
  exact sum_le_sum_range_of_antitone (partitionPart_antitone μ) hc

/-- `R_{λλ}` is the number of permutations of `[ℓ(λ)]` preserving the parts of `λ`, which is
`∏ᵢ mᵢ(λ)!`. -/
theorem orderedPartitionCount_self {n : ℕ} (lam : n.Partition) :
    orderedPartitionCount lam lam =
      ∏ i ∈ lam.parts.toFinset, (lam.parts.count i).factorial := by
  classical
  set a : Fin lam.parts.card → ℕ := fun i => partitionPart lam i with ha
  have hsurj : ∀ g : Fin lam.parts.card → Fin lam.parts.card,
      (∀ j, ∑ i with g i = j, a i = a j) → Function.Surjective g := by
    intro g hg j
    by_contra hj
    have h0 : ∑ i with g i = j, a i = 0 :=
      Finset.sum_eq_zero fun i hi => absurd ⟨i, (mem_filter.mp hi).2⟩ hj
    exact (partitionPart_pos lam j).ne' ((hg j).symm.trans h0)
  have hsingle : ∀ g : Fin lam.parts.card → Fin lam.parts.card, Function.Injective g →
      ∀ j, ∑ i with g i = g j, a i = a j := by
    intro g hg j
    rw [Finset.sum_filter]
    simp only [hg.eq_iff]
    rw [Finset.sum_ite_eq', if_pos (mem_univ _)]
  have hequiv : {g : Fin lam.parts.card → Fin lam.parts.card //
      ∀ j, ∑ i with g i = j, a i = a j} ≃ {σ : Equiv.Perm (Fin lam.parts.card) // a ∘ σ = a} :=
    { toFun := fun g => ⟨Equiv.ofBijective g.1
          ⟨Finite.injective_iff_surjective.mpr (hsurj g.1 g.2), hsurj g.1 g.2⟩, by
        funext i
        have hinj := Finite.injective_iff_surjective.mpr (hsurj g.1 g.2)
        exact (g.2 (g.1 i)).symm.trans (hsingle g.1 hinj i)⟩
      invFun := fun σ => ⟨σ.1, fun j => by
        have := hsingle σ.1 σ.1.injective (σ.1.symm j)
        rw [Equiv.apply_symm_apply] at this
        rw [this, ← congrFun σ.2 (σ.1.symm j)]
        simp⟩
      left_inv := fun g => rfl
      right_inv := fun σ => Subtype.ext (Equiv.ext fun _ => rfl) }
  rw [orderedPartitionCount, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    DomMulAct.stabilizer_card']
  have himage : Finset.image a univ = lam.parts.toFinset := by
    ext v
    rw [mem_image, Multiset.mem_toFinset]
    refine ⟨fun ⟨i, _, hi⟩ => hi ▸ partitionPart_mem_parts lam i, fun hv => ?_⟩
    rw [← map_univ_partitionPart lam, Multiset.mem_map] at hv
    exact hv
  rw [himage]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Fintype.card_subtype, card_filter_eq_count, ha, map_univ_partitionPart]

/-- (7.16), p. 298: the coefficient `R_{λλ}` of `x^λ` in `p_λ` is `∏ᵢ mᵢ(λ)!`. -/
@[enumerative_combinatorics "cor_7_7_2b"]
theorem coeff_partitionExp_psumPartFun_self {n : ℕ} (lam : n.Partition) :
    coeff (partitionExp lam) (psumPartFun R lam) =
      ∏ i ∈ lam.parts.toFinset, ((lam.parts.count i).factorial : R) := by
  rw [coeff_partitionExp_psumPartFun, orderedPartitionCount_self, Nat.cast_prod]

/-- Corollary 7.7.2 (p. 298): `{p_λ : λ ⊢ n}` is a basis of `Λⁿ_ℚ`. -/
@[enumerative_combinatorics "cor_7_7_2c"]
theorem exists_basis_psumPartFun (n : ℕ) :
    ∃ b : Module.Basis n.Partition ℚ (symmetricFunctionsDeg ℚ n),
      ∀ lam, (b lam : MvPowerSeries ℕ ℚ) = psumPartFun ℚ lam := by
  obtain ⟨bm, hbm⟩ := exists_basis_symmetricFunctionsDeg_monomialSymm ℚ n
  have hlin := isLinearOrder_revLexLE n
  let : LinearOrder n.Partition :=
    { le := RevLexLE
      le_refl := refl_of RevLexLE
      le_trans := fun _ _ _ => trans_of RevLexLE
      le_antisymm := fun _ _ => antisymm_of RevLexLE
      le_total := total_of RevLexLE
      toDecidableLE := Classical.decRel _ }
  let v : n.Partition → symmetricFunctionsDeg ℚ n := fun lam =>
    ⟨psumPartFun ℚ lam, psumPartFun_mem_symmetricFunctionsDeg ℚ lam⟩
  obtain ⟨b, hb⟩ := exists_basis_of_repr_triangular bm (Equiv.refl _) v
    (fun i j hji => by
      rw [Equiv.refl_apply, repr_monomialSymm_basis ℚ bm hbm]
      by_contra h
      exact absurd hji
        (not_lt.2 (revLexLE_of_dominanceLE (dominanceLE_of_coeff_psumPartFun_ne_zero ℚ i j h))))
    (fun i => by
      rw [Equiv.refl_apply, repr_monomialSymm_basis ℚ bm hbm]
      change IsUnit (coeff (partitionExp i) (psumPartFun ℚ i))
      rw [coeff_partitionExp_psumPartFun_self]
      exact (Finset.prod_ne_zero_iff.2 fun _ _ =>
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit)
  exact ⟨b, fun lam => by rw [hb]⟩

/-- Corollary 7.7.2 (p. 298): `{p_λ : λ ∈ Par}` is a basis of `Λ_ℚ`. -/
@[enumerative_combinatorics "cor_7_7_2d"]
theorem exists_basis_psumPartFun_par :
    ∃ b : Module.Basis Par ℚ (symmetricFunctions ℚ),
      ∀ lam : Par, (b lam : MvPowerSeries ℕ ℚ) = psumPartFun ℚ lam.2 := by
  classical
  choose bc hbc using exists_basis_psumPartFun
  obtain ⟨bm, hbm⟩ := exists_basis_symmetricFunctions_monomialSymm ℚ
  let v : Par → symmetricFunctions ℚ := fun l =>
    ⟨psumPartFun ℚ l.2, mem_symmetricFunctions_of_mem_symmetricFunctionsDeg ℚ
      (psumPartFun_mem_symmetricFunctionsDeg ℚ l.2)⟩
  have hli : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    rintro s g hs ⟨n, lam⟩ hmem
    have hinj : Set.InjOn (Sigma.mk n : n.Partition → Par) (Sigma.mk n ⁻¹' ↑s) :=
      fun _ _ _ _ h => sigma_mk_injective h
    have hs' : ∑ i ∈ s, g i • psumPartFun ℚ i.2 = 0 := by
      simpa [v] using congrArg Subtype.val hs
    have hcomp := congrArg (homogeneousComponent n) hs'
    simp only [map_sum, map_zero, map_smul, homogeneousComponent_of_mem_symmetricFunctionsDeg ℚ
      (psumPartFun_mem_symmetricFunctionsDeg ℚ _)] at hcomp
    have hpre : ∑ μ ∈ s.preimage (Sigma.mk n) hinj, g ⟨n, μ⟩ • psumPartFun ℚ μ = 0 := by
      rw [← hcomp, ← Finset.sum_preimage (Sigma.mk n) s hinj]
      · simp
      · rintro ⟨m, μ⟩ _ hnot
        have hm : m ≠ n := by
          rintro rfl
          exact hnot ⟨μ, rfl⟩
        simp [hm]
    let c : n.Partition → ℚ := fun μ => if μ ∈ s.preimage (Sigma.mk n) hinj then g ⟨n, μ⟩ else 0
    have hx : ∑ μ, c μ • bc n μ = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, hbc, c, ite_smul, zero_smul,
        Finset.sum_ite_mem, Finset.univ_inter, Submodule.coe_zero]
      exact hpre
    have h := congrArg (fun x => (bc n).repr x lam) hx
    simp only [(bc n).repr_sum_self, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    simpa [c, hmem] using h
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    rw [← bm.span_eq, Submodule.span_le]
    rintro _ ⟨⟨n, μ⟩, rfl⟩
    have hm := monomialSymm_mem_symmetricFunctionsDeg ℚ μ
    have hsum := congrArg Subtype.val ((bc n).sum_repr ⟨monomialSymm ℚ μ, hm⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hbc] at hsum
    have heq : bm ⟨n, μ⟩ = ∑ lam, (bc n).repr ⟨monomialSymm ℚ μ, hm⟩ lam • v ⟨n, lam⟩ := by
      apply Subtype.ext
      simp only [hbm]
      refine hsum.symm.trans ?_
      simp [v]
    rw [SetLike.mem_coe, heq]
    exact Submodule.sum_mem _ fun lam _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, lam⟩, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun l => by simp [v]⟩

/-- Corollary 7.7.2 (p. 298): `p₁, p₂, …` are algebraically independent and generate `Λ_ℚ`,
`Λ_ℚ = ℚ[p₁, p₂, …]`. -/
@[enumerative_combinatorics "cor_7_7_2e"]
theorem exists_algEquiv_psumFun :
    ∃ e : MvPolynomial ℕ+ ℚ ≃ₐ[ℚ] symmetricFunctions ℚ,
      ∀ n : ℕ+, (e (MvPolynomial.X n) : MvPowerSeries ℕ ℚ) = psumFun ℚ n := by
  obtain ⟨bp, hbp⟩ := exists_basis_psumPartFun_par
  let P : ℕ+ → symmetricFunctions ℚ := fun k => ⟨psumFun ℚ k,
    mem_symmetricFunctions_of_mem_symmetricFunctionsDeg ℚ (psumFun_mem_symmetricFunctionsDeg ℚ k)⟩
  let φ := MvPolynomial.aeval (R := ℚ) P
  let E : (ℕ+ →₀ ℕ) ≃ Par := Multiset.toFinsupp.symm.toEquiv.trans parEquivMultisetPNat.symm
  have hmon : ∀ α, φ (MvPolynomial.monomial α 1) = bp (E α) := by
    intro α
    apply Subtype.ext
    rw [hbp]
    have h1 : φ (MvPolynomial.monomial α 1) = ((Finsupp.toMultiset α).map P).prod := by
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.toMultiset_map,
        Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
          (fun _ _ _ => pow_add _ _ _)]
    rw [h1, SubmonoidClass.coe_multiset_prod, Multiset.map_map]
    change _ = psumPartFun ℚ (parEquivMultisetPNat.symm (Finsupp.toMultiset α)).2
    simp only [parts_parEquivMultisetPNat_symm, psumPartFun, Multiset.map_map]
    rfl
  let eqv := (MvPolynomial.basisMonomials ℕ+ ℚ).equiv bp E
  have hφ : φ.toLinearMap = eqv.toLinearMap := (MvPolynomial.basisMonomials ℕ+ ℚ).ext fun α => by
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, AlgHom.toLinearMap_apply,
      MvPolynomial.coe_basisMonomials, hmon]
  have hbij : Function.Bijective φ :=
    (funext fun x => LinearMap.congr_fun hφ x : ⇑φ = ⇑eqv) ▸ eqv.bijective
  exact ⟨AlgEquiv.ofBijective φ hbij, fun n => by
    rw [AlgEquiv.ofBijective_apply, MvPolynomial.aeval_X]⟩

end EnumerativeCombinatorics
