/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricGroupCharacter.MurnaghanNakayama
public import EnumerativeCombinatorics.SymmetricGroupCharacter.BorderStripTableau
public import EnumerativeCombinatorics.SymmetricFunction.Schur.SkewAdjoint
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSum

/-!
# Schur functions times power sums, and the Murnaghan-Nakayama rule

Section 7.17 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 347-348:

* `schurFun_mul_prod_psumFun`: Theorem 7.17.3, `s_μ p_α = ∑_λ χ^{λ/μ}(α) s_λ` ((7.74)) for every
  finite sequence `α` of natural numbers (`p_0 = 1`), over any commutative ring;
* `prod_psumFun_eq_sum_borderStripChar`: Corollary 7.17.4, `p_α = ∑_λ χ^λ(α) s_λ` ((7.76));
* `hallInner_psumPartFun_skewSchurFun`: `⟨p_ν, s_{λ/μ}⟩ = χ^{λ/μ}(ν)`, the step of the proof of
  Corollary 7.17.5;
* `skewSchurFun_eq_sum_psumPartFun`: Corollary 7.17.5, the Murnaghan-Nakayama rule
  `s_{λ/μ} = ∑_{ν ⊢ N} z_ν⁻¹ χ^{λ/μ}(ν) p_ν` ((7.78)) over `ℚ`.

`p_α` for a list `α` is the product `(α.map (psumFun R)).prod`; `χ^{λ/μ}(ν)` for a partition `ν`
reads the parts of `ν` in decreasing order. The sums over `λ` run over the partitions of
`|μ| + |α|`, the only ones with `χ^{λ/μ}(α) ≠ 0`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable {R : Type*} [CommRing R]

/-! ### Auxiliary facts -/

/-- The Young diagram of the partition of `0` is the empty shape. -/
theorem youngDiagramOf_eq_bot (μ : (0 : ℕ).Partition) : youngDiagramOf μ = ⊥ :=
  YoungDiagram.ext (by rw [Finset.card_eq_zero.1 (card_cells_youngDiagramOf μ),
    YoungDiagram.cells_bot])

/-- `s_∅ = 1`. -/
theorem schurFun_bot : schurFun R ⊥ = 1 := by
  ext d
  rw [coeff_one]
  change (kostka ⊥ d : R) = _
  have hT : ∀ (T : SemistandardYoungTableau ⊥) k, tabContent T k = 0 := fun T k => by
    simp [tabContent]
  split_ifs with h
  · subst h
    have : Subsingleton (SemistandardYoungTableau (⊥ : YoungDiagram)) :=
      ⟨fun T T' => SemistandardYoungTableau.ext fun i j => by
        rw [T.zeros (YoungDiagram.notMem_bot _), T'.zeros (YoungDiagram.notMem_bot _)]⟩
    have : Nonempty {T : SemistandardYoungTableau ⊥ // ∀ k, tabContent T k = (0 : ℕ →₀ ℕ) k} :=
      ⟨⟨SemistandardYoungTableau.highestWeight ⊥, fun k => hT _ k⟩⟩
    rw [kostka, Nat.card_unique, Nat.cast_one]
  · have : IsEmpty {T : SemistandardYoungTableau ⊥ // ∀ k, tabContent T k = d k} :=
      ⟨fun T => h (Finsupp.ext fun k => ((T.2 k).symm.trans (hT T.1 k)))⟩
    rw [kostka, Nat.card_of_isEmpty, Nat.cast_zero]

/-- `s_λ ∈ Λ_ℚ`. -/
theorem schurFun_mem_symmetricFunctions (lam : YoungDiagram) :
    schurFun ℚ lam ∈ symmetricFunctions ℚ := by
  rw [← skewSchurFun_bot]
  exact mem_symmetricFunctions_of_mem_symmetricFunctionsDeg ℚ
    (skewSchurFun_mem_symmetricFunctionsDeg ℚ bot_le)

/-- `⟨∑ cᵢ fᵢ, g⟩ = ∑ cᵢ ⟨fᵢ, g⟩` for symmetric functions `fᵢ`, `g`. -/
theorem hallInner_sum_smul_left {ι : Type*} [Fintype ι] (c : ι → ℚ)
    {f : ι → MvPowerSeries ℕ ℚ} (hf : ∀ i, f i ∈ symmetricFunctions ℚ)
    {g : MvPowerSeries ℕ ℚ} (hg : g ∈ symmetricFunctions ℚ) :
    hallInner ℚ (∑ i, c i • f i) g = ∑ i, c i * hallInner ℚ (f i) g := by
  obtain ⟨B, hB⟩ := exists_bilinForm_hallInner ℚ
  have hs : (∑ i, c i • f i) ∈ symmetricFunctions ℚ :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hf i) _
  have h : B ⟨_, hs⟩ ⟨g, hg⟩ = hallInner ℚ (∑ i, c i • f i) g := hB _ _
  have e : (⟨_, hs⟩ : symmetricFunctions ℚ) = ∑ i, c i • ⟨f i, hf i⟩ :=
    Subtype.ext (by simp)
  rw [← h, e, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hB]

/-- `⟨f, ∑ cᵢ gᵢ⟩ = ∑ cᵢ ⟨f, gᵢ⟩` for symmetric functions `f`, `gᵢ`. -/
theorem hallInner_sum_smul_right {ι : Type*} [Fintype ι] (c : ι → ℚ)
    {f : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    {g : ι → MvPowerSeries ℕ ℚ} (hg : ∀ i, g i ∈ symmetricFunctions ℚ) :
    hallInner ℚ f (∑ i, c i • g i) = ∑ i, c i * hallInner ℚ f (g i) := by
  obtain ⟨B, hB⟩ := exists_bilinForm_hallInner ℚ
  have hs : (∑ i, c i • g i) ∈ symmetricFunctions ℚ :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hg i) _
  have h : B ⟨f, hf⟩ ⟨_, hs⟩ = hallInner ℚ f (∑ i, c i • g i) := hB _ _
  have e : (⟨_, hs⟩ : symmetricFunctions ℚ) = ∑ i, c i • ⟨g i, hg i⟩ :=
    Subtype.ext (by simp)
  rw [← h, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, hB]

/-- `⟨s_κ, s_λ⟩ = δ_{κλ}` for partitions `κ, λ` of possibly different sizes. -/
theorem hallInner_schurFun_youngDiagramOf {n L : ℕ} (κ : n.Partition) (lp : L.Partition) :
    hallInner ℚ (schurFun ℚ (youngDiagramOf κ)) (schurFun ℚ (youngDiagramOf lp)) =
      if (⟨n, κ⟩ : Par) = ⟨L, lp⟩ then 1 else 0 :=
  hallInner_schurFun ℚ ⟨n, κ⟩ ⟨L, lp⟩

/-- `⟨p_ρ, p_ν⟩ = z_ρ δ_{ρν}` for partitions `ρ, ν` of `N`. -/
theorem hallInner_psumPartFun_of_partition {N : ℕ} (ρ ν : N.Partition) :
    hallInner ℚ (psumPartFun ℚ ρ) (psumPartFun ℚ ν) = if ρ = ν then (zee ρ : ℚ) else 0 := by
  rw [show hallInner ℚ (psumPartFun ℚ ρ) (psumPartFun ℚ ν) = _ from
    hallInner_psumPartFun ⟨N, ρ⟩ ⟨N, ν⟩]
  by_cases h : ρ = ν
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg fun h' => h (eq_of_heq (Sigma.mk.inj h').2)]

/-- `p_ν = p_{ν_1} p_{ν_2} ⋯` with the parts of `ν` read in decreasing order. -/
theorem psumPartFun_eq_prod_sort {N : ℕ} (ν : N.Partition) :
    psumPartFun R ν = ((ν.parts.sort (· ≥ ·)).map (psumFun R)).prod := by
  rw [psumPartFun, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]

/-- Theorem 7.17.3 with the size `n = |μ| + |α|` of the shapes `λ` as a separate index. -/
theorem schurFun_mul_prod_psumFun_of_eq (α : List ℕ) {m n : ℕ} (μ : m.Partition)
    (hn : n = m + α.sum) :
    schurFun R (youngDiagramOf μ) * (α.map (psumFun R)).prod =
      ∑ lam : n.Partition,
        (borderStripChar (youngDiagramOf lam) (youngDiagramOf μ) α : R) •
          schurFun R (youngDiagramOf lam) := by
  induction α generalizing m n with
  | nil =>
    rw [List.sum_nil, add_zero] at hn
    subst hn
    rw [List.map_nil, List.prod_nil, mul_one, Finset.sum_eq_single μ]
    · rw [borderStripChar_nil, if_pos rfl, Int.cast_one, one_smul]
    · intro lam _ hne
      rw [borderStripChar_nil, if_neg fun h => hne ((bijOn_youngDiagramOf n).injOn
        (Set.mem_univ _) (Set.mem_univ _) h), Int.cast_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  | cons r α ih =>
    classical
    rw [List.sum_cons] at hn
    rw [List.map_cons, List.prod_cons, ← mul_assoc, schurFun_mul_psumFun, Finset.sum_mul]
    simp_rw [smul_mul_assoc, ih _ (show n = m + r + α.sum by omega), Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [← Finset.sum_smul, borderStripChar_cons_eq_sum_partition _ _ r α
      (by rw [card_cells_youngDiagramOf])]
    push_cast
    rfl

/-- Theorem 7.17.3, (7.74): `s_μ p_α = ∑_λ χ^{λ/μ}(α) s_λ` for every finite sequence `α` of
natural numbers (a weak composition; `p_0 = 1`), the sum over the partitions `λ` of
`|μ| + α_1 + α_2 + ⋯`, with `χ^{λ/μ}(α)` given by (7.75). -/
@[enumerative_combinatorics "thm_7_17_3"]
theorem schurFun_mul_prod_psumFun {m : ℕ} (μ : m.Partition) (α : List ℕ) :
    schurFun R (youngDiagramOf μ) * (α.map (psumFun R)).prod =
      ∑ lam : (m + α.sum).Partition,
        (borderStripChar (youngDiagramOf lam) (youngDiagramOf μ) α : R) •
          schurFun R (youngDiagramOf lam) :=
  schurFun_mul_prod_psumFun_of_eq α μ rfl

/-- Corollary 7.17.4, (7.76): `p_α = ∑_{λ ⊢ |α|} χ^λ(α) s_λ`, with `χ^λ(α) = χ^{λ/∅}(α)` given
by (7.75). -/
@[enumerative_combinatorics "cor_7_17_4"]
theorem prod_psumFun_eq_sum_borderStripChar (α : List ℕ) :
    (α.map (psumFun R)).prod =
      ∑ lam : α.sum.Partition,
        (borderStripChar (youngDiagramOf lam) ⊥ α : R) • schurFun R (youngDiagramOf lam) := by
  have h := schurFun_mul_prod_psumFun_of_eq (R := R) α (Nat.Partition.indiscrete 0)
    (n := α.sum) (zero_add _).symm
  rwa [youngDiagramOf_eq_bot, schurFun_bot, one_mul] at h

/-- `⟨p_ν, s_{λ/μ}⟩ = χ^{λ/μ}(ν)` (proof of Corollary 7.17.5, p. 348), for all shapes `λ`, `μ`
and every partition `ν`; both sides vanish unless `μ ⊆ λ` and `|λ/μ| = |ν|`. -/
@[enumerative_combinatorics "lem_7_17_p348_borderStripChar_eq_hallInner"]
theorem hallInner_psumPartFun_skewSchurFun (lam μ : YoungDiagram) {N : ℕ} (ν : N.Partition) :
    hallInner ℚ (psumPartFun ℚ ν) (skewSchurFun ℚ lam μ) =
      (borderStripChar lam μ (ν.parts.sort (· ≥ ·)) : ℚ) := by
  obtain ⟨m, μp, rfl⟩ : ∃ (m : ℕ) (μp : m.Partition), youngDiagramOf μp = μ :=
    ⟨_, exists_youngDiagramOf_eq μ rfl⟩
  obtain ⟨L, lp, rfl⟩ : ∃ (L : ℕ) (lp : L.Partition), youngDiagramOf lp = lam :=
    ⟨_, exists_youngDiagramOf_eq lam rfl⟩
  rw [← hallInner_mul_schurFun (mem_symmetricFunctions_of_mem_symmetricFunctionsDeg ℚ
      (psumPartFun_mem_symmetricFunctionsDeg ℚ ν)), mul_comm, psumPartFun_eq_prod_sort,
    schurFun_mul_prod_psumFun, hallInner_sum_smul_left _
      (fun _ => schurFun_mem_symmetricFunctions _) (schurFun_mem_symmetricFunctions _)]
  simp_rw [hallInner_schurFun_youngDiagramOf, mul_ite, mul_one, mul_zero]
  by_cases hL : L = m + (ν.parts.sort (· ≥ ·)).sum
  · subst hL
    rw [Finset.sum_eq_single lp]
    · rw [if_pos rfl]
    · intro κ _ hκ
      exact if_neg fun h => hκ (eq_of_heq (Sigma.mk.inj h).2)
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun κ _ => if_neg fun h => hL (congrArg Sigma.fst h).symm]
    by_contra h
    refine hL ?_
    have := card_eq_of_borderStripChar_ne_zero (Int.cast_ne_zero.1 (Ne.symm h))
    rwa [card_cells_youngDiagramOf, card_cells_youngDiagramOf] at this

/-- Corollary 7.17.5, (7.78), the Murnaghan-Nakayama rule: if `|λ| = |μ| + N`, then
`s_{λ/μ} = ∑_{ν ⊢ N} z_ν⁻¹ χ^{λ/μ}(ν) p_ν`. (The book takes `μ ⊆ λ`; for `μ ⊄ λ` both sides
are `0`.) -/
@[enumerative_combinatorics "cor_7_17_5"]
theorem skewSchurFun_eq_sum_psumPartFun (lam μ : YoungDiagram) {N : ℕ}
    (hN : lam.cells.card = μ.cells.card + N) :
    skewSchurFun ℚ lam μ =
      ∑ ν : N.Partition,
        ((zee ν : ℚ)⁻¹ * borderStripChar lam μ (ν.parts.sort (· ≥ ·))) • psumPartFun ℚ ν := by
  by_cases hle : μ ≤ lam
  swap
  · rw [skewSchurFun_of_not_le ℚ hle]
    refine (Finset.sum_eq_zero fun ν _ => ?_).symm
    rw [show borderStripChar lam μ (ν.parts.sort (· ≥ ·)) = 0 from
      by_contra fun h => hle (le_of_borderStripChar_ne_zero h), Int.cast_zero, mul_zero,
      zero_smul]
  have hcard : (lam.cells \ μ.cells).card = N := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hle)]
    omega
  have hs := skewSchurFun_mem_symmetricFunctionsDeg ℚ hle
  rw [hcard] at hs
  obtain ⟨b, hb⟩ := exists_basis_psumPartFun N
  have hrepr : ∑ ν, b.repr ⟨_, hs⟩ ν • psumPartFun ℚ ν = skewSchurFun ℚ lam μ := by
    have := congrArg Subtype.val (b.sum_repr ⟨_, hs⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul, hb] using this
  have hp : ∀ ν : N.Partition, psumPartFun ℚ ν ∈ symmetricFunctions ℚ := fun ν =>
    mem_symmetricFunctions_of_mem_symmetricFunctionsDeg ℚ
      (psumPartFun_mem_symmetricFunctionsDeg ℚ ν)
  have hc : ∀ ρ : N.Partition, b.repr ⟨_, hs⟩ ρ =
      (zee ρ : ℚ)⁻¹ * borderStripChar lam μ (ρ.parts.sort (· ≥ ·)) := by
    intro ρ
    have h := hallInner_psumPartFun_skewSchurFun lam μ ρ
    rw [← hrepr, hallInner_sum_smul_right _ (hp ρ) hp] at h
    simp_rw [hallInner_psumPartFun_of_partition, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    rw [← h, mul_comm, mul_assoc, mul_inv_cancel₀ (zee_ne_zero ρ), mul_one]
  rw [← hrepr]
  exact Finset.sum_congr rfl fun ν _ => by rw [hc]

end EnumerativeCombinatorics
