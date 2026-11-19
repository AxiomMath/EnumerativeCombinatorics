/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricGroupCharacter.ClassFunction
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.Permutation.CycleTypeCard
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSum
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct
public import EnumerativeCombinatorics.Permutation.CycleTypeFiber

/-!
# The characteristic map is an isometric ring isomorphism

Section 7.18 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 352-353:

* `cfInner_eq_hallInner_charMap`: Proposition 7.18.1,
  `ch : CFⁿ → Λⁿ` is an isometry;
* `bijOn_charMap`: Proposition 7.18.2, `ch : CFⁿ → Λⁿ_ℚ` is
  bijective;
* `charMap_inductionProduct`: Proposition 7.18.2, `ch (f ∘ g) = (ch f) (ch g)`;
* `charMap_eta`: Corollary 7.18.3, `ch η^α = h_α`;

together with two steps of their proofs: the cycle type of the image of `(u, v)` under the
embedding `𝔖_m × 𝔖_n → 𝔖_{m+n}` is the union of the cycle types of `u` and `v`, and the Young
subgroup `𝔖_α` is in bijection with `𝔖_{α_1} × ⋯ × 𝔖_{α_ℓ}`, cycle types adding up.

The book states Proposition 7.18.2 for the graded algebra `CF = ⊕ₙ CFⁿ`; since `ch` maps `CFⁿ`
into `Λⁿ` and both `CF` and `Λ` are the direct sums of their degree pieces, the statements are
made degree by degree.

## The characteristic map is an isometric bijection

Section 7.18 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 352-353:

* `cfInner_eq_hallInner_charMap`: Proposition 7.18.1, `ch : CFⁿ → Λⁿ` is an isometry;
* `bijOn_charMap`: Proposition 7.18.2, `ch : CFⁿ → Λⁿ_ℚ` is bijective.

The book states Proposition 7.18.2 for the graded algebra `CF = ⊕ₙ CFⁿ`; since `ch` maps `CFⁿ`
into `Λⁿ` and both `CF` and `Λ` are the direct sums of their degree pieces, the statements are
made degree by degree.

## Weighted sums of induced class functions

For `φ : H →* G` and a function `P` on `G` invariant under conjugation,
`∑_{w ∈ G} (ind f)(w) P(w) = (#G / #H) ∑_{h ∈ H} f(h) P(φ h)`; with `P(w) = p_{ρ(w)}` this is the
first step of the proofs of Proposition 7.18.2 and Corollary 7.18.3 in Stanley, *Enumerative
Combinatorics* Vol. 2, p. 353. Also: `p_λ` is multiplicative over unions of partitions.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The cycle type `ρ(w)` of `w ∈ 𝔖ₙ` as a partition of `n` (`Equiv.Perm.partition` is a
partition of `Fintype.card (Fin n)`). -/
def cycleTypePartition {n : ℕ} (w : Equiv.Perm (Fin n)) : n.Partition where
  parts := w.partition.parts
  parts_pos := w.partition.parts_pos
  parts_sum := by simpa using w.partition.parts_sum

/-- Two permutations of `Fin n` have the same `cycleTypePartition` iff they are conjugate. -/
theorem cycleTypePartition_eq_iff_isConj {n : ℕ} {w v : Equiv.Perm (Fin n)} :
    cycleTypePartition w = cycleTypePartition v ↔ IsConj w v := by
  rw [Equiv.Perm.partition_eq_of_isConj, Nat.Partition.ext_iff, Nat.Partition.ext_iff]
  rfl

/-- The number of permutations of cycle type `μ` is `n! / z_μ`. -/
theorem card_filter_cycleTypePartition_eq {n : ℕ} (μ : n.Partition) :
    ((univ.filter fun w : Equiv.Perm (Fin n) => cycleTypePartition w = μ).card : ℚ) =
      n.factorial / zee μ := by
  rw [← card_partition_eq_div_zee μ]
  congr 2
  exact filter_congr fun w _ => Nat.Partition.ext_iff

/-- A class function on `𝔖ₙ` takes the same value at two permutations of the same cycle type. -/
theorem classFunctions_apply_eq_of_cycleTypePartition_eq {n : ℕ} {f : Equiv.Perm (Fin n) → ℚ}
    (hf : f ∈ classFunctions (Equiv.Perm (Fin n))) {w v : Equiv.Perm (Fin n)}
    (h : cycleTypePartition w = cycleTypePartition v) : f w = f v := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 (cycleTypePartition_eq_iff_isConj.1 h)
  exact (hf w c).symm

/-- `ch f = ∑_{μ ⊢ n} ((1/n!) ∑_{ρ(w) = μ} f(w)) p_μ`, grouping the permutations by cycle type. -/
theorem charMap_eq_sum_partition (n : ℕ) (f : Equiv.Perm (Fin n) → ℚ) :
    charMap n f = ∑ μ : n.Partition,
      ((n.factorial : ℚ)⁻¹ * ∑ w with cycleTypePartition w = μ, f w) • psumPartFun ℚ μ := by
  change (n.factorial : ℚ)⁻¹ • ∑ w, f w • psumPartFun ℚ (cycleTypePartition w) = _
  rw [← sum_fiberwise univ cycleTypePartition, smul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [mul_smul, sum_smul]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  rw [(mem_filter.1 hw).2]

/-- `⟨∑ a_μ p_μ, ∑ b_ν p_ν⟩ = ∑_{μ ⊢ n} a_μ b_μ z_μ`. -/
theorem hallInner_sum_smul_psumPartFun {n : ℕ} (a b : n.Partition → ℚ) :
    hallInner ℚ (∑ μ, a μ • psumPartFun ℚ μ) (∑ ν, b ν • psumPartFun ℚ ν) =
      ∑ μ, a μ * b μ * zee μ := by
  obtain ⟨B, hB⟩ := exists_bilinForm_hallInner ℚ
  let P : n.Partition → symmetricFunctions ℚ := fun μ =>
    ⟨psumPartFun ℚ μ, (Submodule.mem_inf.1 (psumPartFun_mem_symmetricFunctionsDeg ℚ μ)).1⟩
  have h : ∀ c : n.Partition → ℚ, ∑ μ, c μ • psumPartFun ℚ μ =
      ((∑ μ, c μ • P μ : symmetricFunctions ℚ) : MvPowerSeries ℕ ℚ) := by
    intro c
    simp [P]
  rw [h a, h b, ← hB]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hB, P,
    hallInner_psumPartFun ⟨n, _⟩ ⟨n, _⟩, Sigma.mk.injEq, heq_eq_eq, true_and, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  refine sum_congr rfl fun μ _ => ?_
  ring

/-- **Proposition 7.18.1.** The characteristic map is an isometry: for class functions `f, g` on
`𝔖ₙ`, `⟨f, g⟩_{CFⁿ} = ⟨ch f, ch g⟩_{Λⁿ}`. -/
@[enumerative_combinatorics "prop_7_18_1"]
theorem cfInner_eq_hallInner_charMap {n : ℕ} {f g : Equiv.Perm (Fin n) → ℚ}
    (hf : f ∈ classFunctions (Equiv.Perm (Fin n)))
    (hg : g ∈ classFunctions (Equiv.Perm (Fin n))) :
    cfInner f g = hallInner ℚ (charMap n f) (charMap n g) := by
  rw [charMap_eq_sum_partition n f, charMap_eq_sum_partition n g, hallInner_sum_smul_psumPartFun]
  unfold cfInner
  rw [Fintype.card_perm, Fintype.card_fin, ← sum_fiberwise univ cycleTypePartition, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  set C := univ.filter fun w : Equiv.Perm (Fin n) => cycleTypePartition w = μ
  -- On the class `C` of cycle type `μ`, `f` and `g` take the constant values `f(μ)`, `g(μ)`.
  have hfg : (∑ w ∈ C, f w) * (∑ w ∈ C, g w) = C.card * ∑ w ∈ C, f w * g w := by
    rcases C.eq_empty_or_nonempty with hC | ⟨w₀, hw₀⟩
    · simp [hC]
    have hconst : ∀ {h : Equiv.Perm (Fin n) → ℚ}, h ∈ classFunctions (Equiv.Perm (Fin n)) →
        ∀ v ∈ C, h v = h w₀ := fun hh v hv =>
      classFunctions_apply_eq_of_cycleTypePartition_eq hh
        (((mem_filter.1 hv).2).trans ((mem_filter.1 hw₀).2).symm)
    have e₁ : ∑ w ∈ C, f w = ∑ _w ∈ C, f w₀ := sum_congr rfl (hconst hf)
    have e₂ : ∑ w ∈ C, g w = ∑ _w ∈ C, g w₀ := sum_congr rfl (hconst hg)
    have e₃ : ∑ w ∈ C, f w * g w = ∑ _w ∈ C, f w₀ * g w₀ :=
      sum_congr rfl fun v hv => by rw [hconst hf v hv, hconst hg v hv]
    simp only [e₁, e₂, e₃, sum_const, nsmul_eq_mul]
    ring
  have hz : (zee μ : ℚ) ≠ 0 := zee_ne_zero μ
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  symm
  calc ((n.factorial : ℚ)⁻¹ * ∑ w ∈ C, f w) * ((n.factorial : ℚ)⁻¹ * ∑ w ∈ C, g w) * zee μ
      = (n.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹ * zee μ *
          ((∑ w ∈ C, f w) * (∑ w ∈ C, g w)) := by ring
    _ = (n.factorial : ℚ)⁻¹ * ∑ w ∈ C, f w * g w := by
      rw [hfg, card_filter_cycleTypePartition_eq]
      field_simp

/-- **Proposition 7.18.2** (bijectivity). The characteristic map is a bijection from the class
functions `CFⁿ` on `𝔖ₙ` onto the degree-`n` symmetric functions `Λⁿ_ℚ`. -/
@[enumerative_combinatorics "prop_7_18_2a"]
theorem bijOn_charMap (n : ℕ) :
    Set.BijOn (charMap n) (classFunctions (Equiv.Perm (Fin n)))
      (symmetricFunctionsDeg ℚ n) := by
  refine ⟨fun f _ => ?_, fun f hf g hg hfg => ?_, fun s hs => ?_⟩
  · rw [charMap_eq_sum_partition]
    exact Submodule.sum_mem _ fun μ _ =>
      Submodule.smul_mem _ _ (psumPartFun_mem_symmetricFunctionsDeg ℚ μ)
  · have hsub : charMap n (f - g) = charMap n f - charMap n g := by
      simp only [charMap, Pi.sub_apply, sub_smul, sum_sub_distrib, smul_sub]
    have h0 : cfInner (f - g) (f - g) = 0 := by
      rw [cfInner_eq_hallInner_charMap (sub_mem hf hg) (sub_mem hf hg), hsub, hfg, sub_self]
      simp [hallInner]
    unfold cfInner at h0
    have hsum := (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2
      Fintype.card_ne_zero))
    funext w
    have := (sum_eq_zero_iff_of_nonneg fun v _ => mul_self_nonneg ((f - g) v)).1 hsum w
      (mem_univ w)
    exact sub_eq_zero.1 (mul_self_eq_zero.1 this)
  · obtain ⟨b, hb⟩ := exists_basis_psumPartFun n
    set c := b.repr ⟨s, hs⟩
    refine ⟨fun w => c (cycleTypePartition w) * zee (cycleTypePartition w), fun w h => ?_, ?_⟩
    · simp only [(cycleTypePartition_eq_iff_isConj.2 (isConj_iff.2 ⟨h, rfl⟩)).symm]
    have hs' : s = ∑ μ, c μ • psumPartFun ℚ μ := by
      have := congrArg Subtype.val (b.sum_repr ⟨s, hs⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, hb] at this
      exact this.symm
    rw [charMap_eq_sum_partition, hs']
    refine sum_congr rfl fun μ _ => ?_
    have hC : ∀ w ∈ univ.filter fun w : Equiv.Perm (Fin n) => cycleTypePartition w = μ,
        c (cycleTypePartition w) * zee (cycleTypePartition w) = c μ * zee μ := fun w hw => by
      rw [(mem_filter.1 hw).2]
    rw [sum_congr rfl hC, sum_const, nsmul_eq_mul, card_filter_cycleTypePartition_eq]
    have hz : (zee μ : ℚ) ≠ 0 := zee_ne_zero μ
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    congr 1
    field_simp

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- `∑_{w ∈ G} (ind f)(w) P(w) = (#G / #H) ∑_{h ∈ H} f(h) P(φ h)` for `P` invariant under
conjugation. -/
theorem sum_indClassFun_smul {H G M : Type*} [Group H] [Group G] [Fintype H] [Fintype G]
    [DecidableEq G] [AddCommGroup M] [Module ℚ M] (φ : H →* G) (f : H → ℚ) (P : G → M)
    (hP : ∀ x g, P (x * g * x⁻¹) = P g) :
    ∑ w, indClassFun φ f w • P w =
      ((Fintype.card G : ℚ) * (Fintype.card H : ℚ)⁻¹) • ∑ h, f h • P (φ h) := by
  have inner : ∀ (x : G) (h : H),
      ∑ w, (if φ h = x⁻¹ * w * x then f h else 0) • P w = f h • P (φ h) := by
    intro x h
    have hcond : ∀ w : G, (φ h = x⁻¹ * w * x) ↔ (x * φ h * x⁻¹ = w) := fun w => by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
    simp_rw [hcond, ite_smul, zero_smul, sum_ite_eq, mem_univ, if_true, hP]
  calc ∑ w, indClassFun φ f w • P w
      = (Fintype.card H : ℚ)⁻¹ • ∑ x, ∑ h, ∑ w,
          (if φ h = x⁻¹ * w * x then f h else 0) • P w := by
        simp only [indClassFun, mul_smul, sum_smul, ← smul_sum]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by
        simp_rw [inner, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm]

/-- `p_μ = ∏_{i ∈ s} p_{ν_i}` when the parts of `μ` are the union of the parts of the `ν_i`. -/
theorem psumPartFun_eq_prod_of_parts_eq_sum (R : Type*) [CommRing R] {ι : Type*}
    (s : Finset ι) {N : ℕ} (μ : N.Partition) {k : ι → ℕ} (ν : (i : ι) → (k i).Partition)
    (h : μ.parts = ∑ i ∈ s, (ν i).parts) :
    psumPartFun R μ = ∏ i ∈ s, psumPartFun R (ν i) := by
  classical
  simp only [psumPartFun, h]
  clear h
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]

/-- `p_μ = p_ν p_κ` when the parts of `μ` are the union of the parts of `ν` and `κ`. -/
theorem psumPartFun_eq_mul_of_parts_eq_add (R : Type*) [CommRing R] {N a b : ℕ}
    (μ : N.Partition) (ν : a.Partition) (κ : b.Partition) (h : μ.parts = ν.parts + κ.parts) :
    psumPartFun R μ = psumPartFun R ν * psumPartFun R κ := by
  simp only [psumPartFun, h, Multiset.map_add, Multiset.prod_add]

/-- `w ↦ p_{ρ(w)}` is invariant under conjugation. -/
theorem psumPartFun_partition_conj (R : Type*) [CommRing R] {n : ℕ}
    (x w : Equiv.Perm (Fin n)) :
    psumPartFun R (x * w * x⁻¹).partition = psumPartFun R w.partition := by
  simp only [psumPartFun, parts_partition_conj]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- The cycle type of `u × v ∈ 𝔖_{m+n}`, `u` permuting `1, …, m` and `v` permuting
`m + 1, …, m + n`, is the union of the cycle types of `u` and `v` (proof of Proposition 7.18.2,
the step `Ψ(uv) = Ψ(u) Ψ(v)`). -/
@[enumerative_combinatorics "lem_7_18_p353_partition_youngEmbed"]
theorem parts_partition_youngEmbed {m n : ℕ} (u : Equiv.Perm (Fin m))
    (v : Equiv.Perm (Fin n)) :
    (youngEmbed m n (u, v)).partition.parts = u.partition.parts + v.partition.parts := by
  rw [← parts_partition_sumCongr,
    parts_partition_of_semiconj finSumFinEquiv (τ := youngEmbed m n (u, v))]
  intro x
  simp [youngEmbed, Equiv.permCongr_apply]

/-- **Proposition 7.18.2** (multiplicativity). For `f ∈ CF^m` and `g ∈ CFⁿ`,
`ch (f ∘ g) = (ch f) (ch g)`, `f ∘ g` the induction product. -/
@[enumerative_combinatorics "prop_7_18_2b"]
theorem charMap_inductionProduct {m n : ℕ} {f : Equiv.Perm (Fin m) → ℚ}
    {g : Equiv.Perm (Fin n) → ℚ} (hf : f ∈ classFunctions (Equiv.Perm (Fin m)))
    (hg : g ∈ classFunctions (Equiv.Perm (Fin n))) :
    charMap (m + n) (inductionProduct f g) = charMap m f * charMap n g := by
  -- The identity holds for all functions `f`, `g`: the induction formula averages over `𝔖_{m+n}`.
  have _ := hf
  have _ := hg
  rw [charMap, inductionProduct, sum_indClassFun_smul _ _ _ (psumPartFun_partition_conj ℚ),
    Fintype.sum_prod_type]
  simp_rw [psumPartFun_eq_mul_of_parts_eq_add ℚ _ _ _ (parts_partition_youngEmbed _ _)]
  rw [charMap, charMap, smul_mul_smul_comm, sum_mul_sum, smul_smul]
  congr 1
  · simp only [Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have h1 := Nat.factorial_ne_zero m
    have h2 := Nat.factorial_ne_zero n
    have h3 := Nat.factorial_ne_zero (m + n)
    field_simp
  · exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => (smul_mul_smul_comm _ _ _ _).symm

/-- The Young subgroup `𝔖_α` is in bijection with `𝔖_{α_1} × ⋯ × 𝔖_{α_ℓ}` (restriction to the
blocks of `α`), and the cycle type of `v ∈ 𝔖_α` is the union of the cycle types of its
restrictions (proof of Corollary 7.18.3). -/
@[enumerative_combinatorics "lem_7_18_p353_youngSubgroup_equiv_pi"]
theorem exists_equiv_youngSubgroup_pi {n : ℕ} (α : Composition n) :
    ∃ e : ↥(youngSubgroup α) ≃ ((i : Fin α.length) → Equiv.Perm (Fin (α.blocksFun i))),
      ∀ v : ↥(youngSubgroup α),
        (v : Equiv.Perm (Fin n)).partition.parts = ∑ i, (e v i).partition.parts := by
  refine ⟨(Equiv.subtypeEquivRight fun _ => Iff.rfl).trans ((fiberPermEquiv α.index).trans
    (Equiv.piCongrRight fun i => (compositionBlockEquiv α i).symm.permCongr)), fun v => ?_⟩
  rw [parts_partition_eq_sum_fibers α.index _ v.2]
  refine sum_congr rfl fun i _ =>
    parts_partition_of_semiconj (compositionBlockEquiv α i).symm fun x => ?_
  set F := compositionBlockEquiv α i
  change _ = F.symm (((v : Equiv.Perm (Fin n)).subtypePerm (p := fun x => α.index x = i)
    fun x => by rw [v.2]) (F (F.symm x)))
  rw [Equiv.apply_symm_apply]

/-- **Corollary 7.18.3.** For a composition `α` of `n`, the characteristic map sends the
character `η^α` of `1_{𝔖_α}^{𝔖ₙ}` to `h_α = h_{α_1} ⋯ h_{α_ℓ}`. -/
@[enumerative_combinatorics "cor_7_18_3"]
theorem charMap_eta {n : ℕ} (α : Composition n) :
    charMap n (eta α) = (α.blocks.map (hsymmFun ℚ)).prod := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_youngSubgroup_pi α
  rw [← α.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  simp_rw [Function.comp_apply, ← charMap_one, charMap, one_smul]
  rw [prod_smul, Fintype.prod_sum, eta,
    sum_indClassFun_smul _ _ _ (psumPartFun_partition_conj ℚ), smul_smul]
  simp_rw [one_smul]
  rw [← e.symm.sum_comp]
  congr 1
  · rw [Fintype.card_congr e, Fintype.card_pi]
    simp only [Fintype.card_perm, Fintype.card_fin, Nat.cast_prod, prod_inv_distrib]
    have := Nat.factorial_ne_zero n
    field_simp
  · refine sum_congr rfl fun f _ => psumPartFun_eq_prod_of_parts_eq_sum ℚ univ _ _ ?_
    exact (he _).trans (by rw [Equiv.apply_symm_apply])

end EnumerativeCombinatorics
