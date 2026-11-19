/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.Basis.FundamentalTheorem
public import EnumerativeCombinatorics.SymmetricFunction.Schur.KostkaDominance
public import EnumerativeCombinatorics.SymmetricFunction.Schur.ReverseKostka

/-!
# Kostka numbers (Section 7.10)

By (7.35), `s_λ = ∑_{μ ⊢ n} K_{λμ} m_μ`. By Proposition 7.10.5 the Kostka matrix `(K_{λμ})` is
lower unitriangular for any linear order of `Par(n)` extending dominance, so the `s_λ`, `λ ⊢ n`,
form a basis of `Λⁿ_R`, since the `m_μ` do. Collecting these graded bases inside the direct sum
decomposition of `Λ_R` spanned by the blocks of the monomial basis gives the basis
`{s_λ : λ ∈ Par}` of `Λ_R`.

Section 7.10 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 314-316:

* Proposition 7.10.4: `K̂_{λ/μ, α} = K_{λ/μ, α}` (reverse and ordinary skew Kostka numbers agree);
* Proposition 7.10.5: `K_{λμ} ≠ 0` implies `μ ≤ λ` in dominance order, and `K_{λλ} = 1`;
* Corollary 7.10.6: the Schur functions `s_λ`, `λ ⊢ n`, form a basis of `Λⁿ_R` over any
  commutative ring `R`, the `s_λ`, `λ ∈ Par`, form a basis of `Λ_R`, and the Kostka matrix is
  lower unitriangular for every linear order of `Par(n)` extending dominance.

A linear order of the finite set `Par(n)` is given by an injective map `r : Par(n) → ℕ` (its
position function); it extends dominance when `r` is monotone for `DominanceLE`. Tableau entries
are `0`-indexed: an entry `k` is the book's `k + 1`.

## Main results

* `exists_basis_of_kostka_smul`: a Kostka-unitriangular change of a basis indexed by
  `Par(n)` is again a basis.
* `isInternal_span_sigma`: the spans of the fibers of a basis indexed by a sigma type
  form an internal direct sum.

Corollary 7.10.6 itself is proved from these in this file.

## Implementation notes

Proposition 7.10.5 and the existence of a linear extension of dominance order are taken as
hypotheses of the results of this file.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Corollary 7.10.6.
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {R : Type*} [CommRing R]

/-- If `v i = ∑ⱼ A i j • b j` for a basis `b` indexed by a finite type, where `A i j ≠ 0` forces
`r j ≤ r i` for an injective `r` and `A i i = 1`, then `v` is a basis. -/
theorem exists_basis_of_eq_sum_unitriangular {κ M : Type*} [Fintype κ] [AddCommGroup M]
    [Module R M] (b : Module.Basis κ R M) (A : κ → κ → R) (r : κ → ℕ)
    (hr : Function.Injective r) (hA : ∀ i j, A i j ≠ 0 → r j ≤ r i) (hdiag : ∀ i, A i i = 1)
    (v : κ → M) (hv : ∀ i, v i = ∑ j, A i j • b j) :
    ∃ b' : Module.Basis κ R M, ∀ i, b' i = v i := by
  classical
  let : LinearOrder κ :=
    LinearOrder.lift' (fun x => OrderDual.toDual (r x)) (OrderDual.toDual.injective.comp hr)
  have hrepr (i k : κ) : b.repr (v i) k = A i k := by
    simp [hv, map_sum, Finsupp.single_apply]
  refine exists_basis_of_repr_triangular b (Equiv.refl κ) v (fun i j hji => ?_) (fun i => ?_)
  · rw [Equiv.refl_apply, hrepr]
    exact of_not_not fun h => (hA i j h).not_gt hji
  · simp [hrepr, hdiag]

/-- Given Proposition 7.10.5 and a linear extension of dominance order, for any basis `b` of a
module indexed by `Par(n)` the family `λ ↦ ∑_μ K_{λμ} b_μ` is again a basis. -/
theorem exists_basis_of_kostka_smul {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis n.Partition R M)
    (hdom : ∀ {n : ℕ} {lam μ : n.Partition},
      kostka (youngDiagramOf lam) (partitionExp μ) ≠ 0 → DominanceLE μ lam)
    (hself : ∀ {n : ℕ} (lam : n.Partition), kostka (youngDiagramOf lam) (partitionExp lam) = 1)
    (hlin : ∀ n : ℕ, ∃ r : n.Partition → ℕ, Function.Injective r ∧
      ∀ μ lam : n.Partition, DominanceLE μ lam → r μ ≤ r lam) :
    ∃ b' : Module.Basis n.Partition R M, ∀ lam,
      b' lam = ∑ μ, (kostka (youngDiagramOf lam) (partitionExp μ) : R) • b μ := by
  obtain ⟨r, hr, hmono⟩ := hlin n
  refine exists_basis_of_eq_sum_unitriangular b
    (fun lam μ => (kostka (youngDiagramOf lam) (partitionExp μ) : R)) r hr
    (fun lam μ h => hmono μ lam (hdom fun h0 => h (by simp [h0])))
    (fun lam => by simp [hself]) _ fun _ => rfl

/-- For a basis `b` indexed by a sigma type, the spans of its fibers form an internal direct sum
decomposition of the module. -/
theorem isInternal_span_sigma {η : Type*} [DecidableEq η] {κ : η → Type*} {M : Type*}
    [AddCommGroup M] [Module R M] (b : Module.Basis (Σ i, κ i) R M) :
    DirectSum.IsInternal fun i => Submodule.span R (Set.range fun x : κ i => b ⟨i, x⟩) := by
  have hrange (i : η) : (Set.range fun x : κ i => b ⟨i, x⟩) = b '' (Sigma.fst ⁻¹' {i}) := by
    rw [← Set.range_sigmaMk, ← Set.range_comp]
    rfl
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine iSupIndep_def.mpr fun i => ?_
    refine (b.linearIndependent.disjoint_span_image
      (s := Sigma.fst ⁻¹' {i}) (t := Sigma.fst ⁻¹' {i}ᶜ) ?_).mono ?_ ?_
    · exact disjoint_compl_right.preimage _
    · rw [hrange]
    · refine iSup₂_le fun j hj => ?_
      rw [hrange]
      refine Submodule.span_mono (Set.image_mono fun p hp => ?_)
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp ⊢
      simpa [hp] using hj
  · rw [← Submodule.span_iUnion, ← Set.range_sigma_eq_iUnion_range]
    exact b.span_eq

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

variable (R : Type*) [CommRing R]

/-- **Proposition 7.10.4.** Let `λ/μ` be a skew shape and `α` a weak composition. The number of
reverse SSYT of shape `λ/μ` and type `α` equals the number of SSYT of shape `λ/μ` and type `α`:
`K̂_{λ/μ, α} = K_{λ/μ, α}`. (The book assumes `λ/μ` a skew partition of `n` and `α` a weak
composition of `n`; off these hypotheses both sides are `0`.) -/
@[enumerative_combinatorics "prop_7_10_4"]
theorem reverseKostka_eq_skewKostka (lam μ : YoungDiagram) (α : ℕ →₀ ℕ) :
    reverseKostka lam μ α = skewKostka lam μ α := by
  set N := α.support.sup id + 1
  have hN : ∀ k, N ≤ k → α k = 0 := fun k hk => by
    by_contra hne
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    simp only [id] at this
    omega
  rw [← skewKostka_revComp lam μ α N, reverseKostka, skewKostka]
  exact Nat.card_congr (reverseEquiv α N hN)

/-- **Proposition 7.10.5** (first part). Let `λ, μ ⊢ n`. If `K_{λμ} ≠ 0`, then `μ ≤ λ` in
dominance order. -/
@[enumerative_combinatorics "prop_7_10_5a"]
theorem dominanceLE_of_kostka_ne_zero {n : ℕ} {lam μ : n.Partition}
    (h : kostka (youngDiagramOf lam) (partitionExp μ) ≠ 0) : DominanceLE μ lam := by
  obtain ⟨⟨T, hT⟩⟩ := (Nat.card_ne_zero.mp h).1
  exact sum_partitionPart_le T hT

/-- **Proposition 7.10.5** ("Moreover"). For every partition `λ`, `K_{λλ} = 1`. -/
@[enumerative_combinatorics "prop_7_10_5b"]
theorem kostka_self {n : ℕ} (lam : n.Partition) :
    kostka (youngDiagramOf lam) (partitionExp lam) = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨_, tabContent_highestWeight lam⟩,
    fun T => Subtype.ext (eq_highestWeight T.1 T.2)⟩

/-- Linear orders of `Par(n)` extending dominance order exist: there is an injective
`r : Par(n) → ℕ` with `r μ ≤ r λ` whenever `μ ≤ λ` in dominance order. -/
@[enumerative_combinatorics "lem_7_10_p315_linear_extension_witness"]
theorem exists_injective_monotone_dominanceLE (n : ℕ) :
    ∃ r : n.Partition → ℕ, Function.Injective r ∧
      ∀ μ lam : n.Partition, DominanceLE μ lam → r μ ≤ r lam := by
  classical
  let := dominancePartialOrder n
  let e : n.Partition → LinearExtension n.Partition := toLinearExtension
  let r : n.Partition → ℕ := fun μ => (Finset.univ.filter fun ν => e ν < e μ).card
  have hsub : ∀ μ lam, e μ ≤ e lam →
      (Finset.univ.filter fun ν => e ν < e μ) ⊆ Finset.univ.filter fun ν => e ν < e lam :=
    fun μ lam h ν hν => by
      rw [Finset.mem_filter] at hν ⊢
      exact ⟨hν.1, lt_of_lt_of_le hν.2 h⟩
  have hlt : ∀ μ lam, e μ < e lam → r μ < r lam := fun μ lam h =>
    Finset.card_lt_card ⟨hsub μ lam h.le, fun hs => lt_irrefl (e μ)
      (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, h⟩))).2⟩
  refine ⟨r, fun μ lam hr => ?_, fun μ lam h => Finset.card_le_card (hsub μ lam
    (toLinearExtension.monotone h))⟩
  rcases lt_trichotomy (e μ) (e lam) with h | h | h
  · exact absurd hr (hlt μ lam h).ne
  · exact h
  · exact absurd hr (hlt lam μ h).ne'

/-- **Corollary 7.10.6** ("In fact"). For every linear order of `Par(n)` extending dominance order,
given by an injective `r : Par(n) → ℕ` monotone for dominance, the matrix `(K_{λμ})` expressing
the `s_λ` in terms of the `m_μ` is lower triangular with `1`'s on the main diagonal:
`K_{λμ} = 0` when `λ` precedes `μ`, and `K_{λλ} = 1`. -/
@[enumerative_combinatorics "cor_7_10_6c"]
theorem kostka_lowerUnitriangular {n : ℕ} (r : n.Partition → ℕ) (hr : Function.Injective r)
    (hmono : ∀ μ lam : n.Partition, DominanceLE μ lam → r μ ≤ r lam) :
    (∀ lam μ : n.Partition, r lam < r μ →
        kostka (youngDiagramOf lam) (partitionExp μ) = 0) ∧
      ∀ lam : n.Partition, kostka (youngDiagramOf lam) (partitionExp lam) = 1 :=
  kostka_lowerUnitriangular_aux r hr hmono

/-- **Corollary 7.10.6** (first part). Over any commutative ring `R`, the Schur functions `s_λ`
with `λ ∈ Par(n)` form a basis of `Λⁿ_R`. -/
@[enumerative_combinatorics "cor_7_10_6a"]
theorem exists_basis_schurFun (n : ℕ) :
    ∃ b : Module.Basis n.Partition R (symmetricFunctionsDeg R n),
      ∀ lam, (b lam : MvPowerSeries ℕ R) = schurFun R (youngDiagramOf lam) := by
  obtain ⟨bm, hbm⟩ := exists_basis_symmetricFunctionsDeg_monomialSymm R n
  obtain ⟨b, hb⟩ := exists_basis_of_kostka_smul bm dominanceLE_of_kostka_ne_zero
    kostka_self exists_injective_monotone_dominanceLE
  refine ⟨b, fun lam => ?_⟩
  rw [hb, Submodule.coe_sum, schurFun_eq_sum_kostka_smul_monomialSymm]
  simp [hbm]

/-- **Corollary 7.10.6** ("so"). Over any commutative ring `R`, `{s_λ : λ ∈ Par}` is a basis of
`Λ_R`. -/
@[enumerative_combinatorics "cor_7_10_6b"]
theorem exists_basis_schurFun_par :
    ∃ b : Module.Basis Par R (symmetricFunctions R),
      ∀ p : Par, (b p : MvPowerSeries ℕ R) = schurFun R (youngDiagramOf p.2) := by
  classical
  obtain ⟨bm, hbm⟩ := exists_basis_symmetricFunctions_monomialSymm R
  have hli : ∀ n : ℕ, LinearIndependent R fun μ : n.Partition => bm ⟨n, μ⟩ := fun n =>
    bm.linearIndependent.comp _ sigma_mk_injective
  let bA : ∀ n : ℕ, Module.Basis n.Partition R
      (Submodule.span R (Set.range fun μ : n.Partition => bm ⟨n, μ⟩)) := fun n =>
    Module.Basis.span (hli n)
  choose bS hbS using fun n => exists_basis_of_kostka_smul (bA n)
    dominanceLE_of_kostka_ne_zero kostka_self exists_injective_monotone_dominanceLE
  refine ⟨(isInternal_span_sigma bm).collectedBasis bS, fun p => ?_⟩
  rw [DirectSum.IsInternal.collectedBasis_coe]
  dsimp only
  rw [hbS, Submodule.coe_sum, schurFun_eq_sum_kostka_smul_monomialSymm]
  simp [bA, Module.Basis.span_apply, hbm]

end EnumerativeCombinatorics
