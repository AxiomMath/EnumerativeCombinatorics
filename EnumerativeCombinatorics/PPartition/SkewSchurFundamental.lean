/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PPartition.SchurLabeling
public import EnumerativeCombinatorics.PPartition.ReverseCompatible
public import EnumerativeCombinatorics.PPartition.LinearExtensionPerm

/-!
# Quasisymmetric functions and reverse `(P, ω)`-partitions (Section 7.19, pp. 358-361)

The expansion of skew Schur functions in fundamental quasisymmetric functions, by way of
reverse `(P, ω)`-partitions. The book's `ℙ`-valued functions are `ℕ`-valued here (value `k` is
the variable `X k`, the book's `x_{k+1}`); labelings, linear extensions and tableau entries take
the values `0, …, n - 1` (the book's `1, …, n`), while descent sets stay `1`-based.

## Main results

* `EnumerativeCombinatorics.existsUnique_isReverseCompatible`: every `f : [n] → C` is reverse
  `π`-compatible for a unique `π ∈ 𝔖_n` (p. 358).
* `EnumerativeCombinatorics.funSetGF_reverseCompatSet`: Lemma 7.19.3,
  `∑_{f ∈ S^r_π} x^f = L_{co(π)}`.
* `EnumerativeCombinatorics.isReversePOmegaPartition_iff_existsUnique_mem_reverseCompatSet`:
  Theorem 7.19.4, `𝒜^r(P, ω) = ⊔_{π ∈ 𝓛(P, ω)} S^r_π`.
* `EnumerativeCombinatorics.reversePOmegaGF_eq_sum_fundamentalQSym`: Corollary 7.19.5,
  `K_{P,ω} = ∑_{π ∈ 𝓛(P,ω)} L_{co(π)}`.
* `EnumerativeCombinatorics.reversePOmegaGF_schurLabeling`: `K_{P_{λ/μ}, ω_{λ/μ}} = s_{λ/μ}`.
* `EnumerativeCombinatorics.descentSet_schurLabeling_eq_skewSytDescentSet`: Lemma 7.19.6,
  `D(T_w) = D(π_w)`.
* `EnumerativeCombinatorics.skewSchurFun_eq_sum_fundamentalQSym`: Theorem 7.19.7,
  `s_{λ/μ} = ∑_T L_{co(T)}`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

noncomputable section

/-! ### Reverse compatible functions (p. 358) -/

section ReverseCompatible

variable (R : Type*) [CommRing R] {n : ℕ}

/-- Every `f : [n] → C`, `C` a chain, is reverse `π`-compatible for a unique `π ∈ 𝔖_n`
(p. 358: "Clearly Lemma 4.5.1 carries over with "compatible" replaced with "reverse
compatible""). -/
@[enumerative_combinatorics "lem_7_19_p358_existsUnique_isReverseCompatible"]
theorem existsUnique_isReverseCompatible {β : Type*} [LinearOrder β] (f : Fin n → β) :
    ∃! π : Equiv.Perm (Fin n), IsReverseCompatible π f := by
  simpa only [isReverseCompatible_iff_isCompatible_toDual] using
    existsUnique_isCompatible (OrderDual.toDual ∘ f)

/-- **Lemma 7.19.3.** Let `π ∈ 𝔖_n` and let `S^r_π` be the set of reverse `π`-compatible
functions `f : [n] → ℙ`. Then `∑_{f ∈ S^r_π} x^f = L_{co(π)}(x)` (p. 358; the book prints
`f : [n] → ℕ`, read `ℙ`, which is the `ℕ` of this file shifted by one). -/
@[enumerative_combinatorics "lem_7_19_3"]
theorem funSetGF_reverseCompatSet (π : Equiv.Perm (Fin n)) :
    funSetGF R (reverseCompatSet π) = fundamentalQSym R (descentComp π) := by
  funext d
  refine congrArg (Nat.cast : ℕ → R)
    (Nat.card_congr ((π.arrowCongr (Equiv.refl ℕ)).symm.subtypeEquiv fun f => ?_))
  change (IsReverseCompatible π f ∧ _) ↔ (_ ∧ funContent (f ∘ π) = d)
  rw [isReverseCompatible_iff_comp, funContent_comp_equiv]
  rfl

end ReverseCompatible

/-! ### Reverse `(P, ω)`-partitions (pp. 359-360) -/

section ReversePOmega

variable (R : Type*) [CommRing R] {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
  [DecidableLE α] {p : ℕ}

omit [DecidableEq α] in
/-- **Theorem 7.19.4** (the fundamental theorem of reverse `(P, ω)`-partitions). Let
`𝒜^r(P, ω)` be the set of reverse `(P, ω)`-partitions. Then
`𝒜^r(P, ω) = ⊔_{π ∈ 𝓛(P, ω)} S^r_π` (disjoint union), identifying `σ : P → ℙ` with
`σ ∘ ω⁻¹ : [n] → ℙ` (p. 360): `σ` is a reverse `(P, ω)`-partition if and only if
`σ ∘ ω⁻¹ ∈ S^r_π` for exactly one `π ∈ 𝓛(P, ω)`. -/
@[enumerative_combinatorics "thm_7_19_4"]
theorem isReversePOmegaPartition_iff_existsUnique_mem_reverseCompatSet (ω : α ≃ Fin p)
    (σ : α → ℕ) :
    IsReversePOmegaPartition ω σ ↔
      ∃! π, π ∈ jordanHolderSet ω ∧ σ ∘ ω.symm ∈ reverseCompatSet π := by
  have h := antitone_and_iff_existsUnique_isCompatible ω (OrderDual.toDual ∘ σ)
  simp only [antitone_toDual_comp_iff, Function.comp_apply, OrderDual.toDual_lt_toDual] at h
  exact h

omit [DecidableEq α] in
/-- **Corollary 7.19.5**, (7.95). `K_{P,ω} = ∑_{π ∈ 𝓛(P,ω)} L_{co(π)}`, the expansion of
`K_{P,ω}` in terms of the fundamental quasisymmetric functions (p. 360). -/
@[enumerative_combinatorics "cor_7_19_5"]
theorem reversePOmegaGF_eq_sum_fundamentalQSym (ω : α ≃ Fin p) :
    reversePOmegaGF R ω = ∑ π ∈ jordanHolderSet ω, fundamentalQSym R (descentComp π) := by
  classical
  refine MvPowerSeries.ext fun d => ?_
  rw [map_sum]
  simp_rw [← funSetGF_reverseCompatSet]
  change (Nat.card _ : R) = ∑ π ∈ jordanHolderSet ω, (Nat.card _ : R)
  let e : (α → ℕ) ≃ (Fin p → ℕ) := ω.arrowCongr (Equiv.refl ℕ)
  have h1 : Nat.card {σ : α → ℕ // σ ∈ {σ | IsReversePOmegaPartition ω σ} ∧ funContent σ = d} =
      Nat.card {f : Fin p → ℕ //
        f ∈ {f | ∃! π, π ∈ jordanHolderSet ω ∧ f ∈ reverseCompatSet π} ∧ funContent f = d} := by
    refine Nat.card_congr (e.subtypeEquiv fun σ => ?_)
    have he : e σ = σ ∘ ω.symm := rfl
    simp only [Set.mem_ofPred_eq, he, funContent_comp_equiv,
      isReversePOmegaPartition_iff_existsUnique_mem_reverseCompatSet]
  rw [h1, natCard_funContent_eq]
  simp_rw [natCard_funContent_eq]
  rw [← Nat.cast_sum, ← Finset.card_biUnion]
  · congr 2
    ext f
    simp only [Finset.mem_filter, Finset.mem_biUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hf, π, ⟨hπ, hfπ⟩, _⟩ => ⟨π, hπ, hf, hfπ⟩, fun ⟨π, hπ, hf, hfπ⟩ =>
      ⟨hf, π, ⟨hπ, hfπ⟩, fun _ hπ' => (existsUnique_isReverseCompatible f).unique hπ'.2 hfπ⟩⟩
  · intro π _ π' _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    exact fun f _ hf hf' => hne ((existsUnique_isReverseCompatible f).unique hf hf')

end ReversePOmega

/-! ### Skew Schur functions (pp. 360-361) -/

section SkewSchur

variable (R : Type*) [CommRing R] {lam mu : YoungDiagram}

/-- A reverse `(P_{λ/μ}, ω_{λ/μ})`-partition is just an SSYT of shape `λ/μ`, so
`K_{P_{λ/μ}, ω_{λ/μ}} = s_{λ/μ}` (p. 361: "It is immediate from the definition of
`K_{P,ω}`"). -/
@[enumerative_combinatorics "lem_7_19_p361_reversePOmegaGF_schurLabeling"]
theorem reversePOmegaGF_schurLabeling (h : mu ≤ lam) :
    reversePOmegaGF R (schurLabeling lam mu) = skewSchurFun R lam mu := by
  unfold reversePOmegaGF funSetGF skewSchurFun skewKostka
  funext d
  exact congrArg _ (Nat.card_congr (reversePOmegaPartitionEquiv h d))

/-- A linear extension `w : P_{λ/μ} → [n]` corresponds to an SYT `T_w` of shape `λ/μ`
(p. 361): the standard tableaux of shape `λ/μ` are in bijection with the linear extensions of
`P_{λ/μ}`, a tableau and its linear extension having the same entries. -/
@[enumerative_combinatorics "lem_7_19_p361_skew_syt_linear_extension"]
theorem SkewStandardYoungTableau.exists_equiv_linearExtensions (h : mu ≤ lam) :
    ∃ e : SkewStandardYoungTableau lam mu ≃ {w // w ∈ linearExtensions (SkewCells lam mu)},
      ∀ T c, ((e T).1 c : ℕ) = T.1 c.1.1 c.1.2 :=
  ⟨{ toFun := fun T => ⟨standardLinearExtension T, standardLinearExtension_mem T⟩
     invFun := SkewStandardYoungTableau.ofLinearExtension h
     left_inv := fun T => Subtype.ext (ofCellFun_cellFun T.1)
     right_inv := fun _ => Subtype.ext (Equiv.ext fun c => Fin.ext (dif_pos c.2)) },
    fun _ _ => rfl⟩

/-- The descent set of a standard tableau of shape `λ/∅` is the descent set of the
corresponding standard Young tableau of shape `λ` (p. 361: the definition of `D(T)` for an SYT
`T` of shape `λ/μ`, with `μ = ∅`). -/
@[enumerative_combinatorics "lem_7_19_p361_syt_descent_bot"]
theorem skewSytDescentSet_eq_sytDescentSet (T : SkewStandardYoungTableau lam ⊥) :
    skewSytDescentSet T = sytDescentSet (skewStandardEquivOfBot lam T) := by
  simp only [skewSytDescentSet, sytDescentSet, YoungDiagram.cells_bot, Finset.sdiff_empty]
  rfl

/-- **Lemma 7.19.6.** Let `w : P_{λ/μ} → [n]` be a linear extension. Then `D(T_w) = D(π_w)`
(p. 361). Here `T_w = T` is the standard tableau with the entries of `w`, and
`π_w = ω_{λ/μ} ∘ w⁻¹` in one-line notation. -/
@[enumerative_combinatorics "lem_7_19_6"]
theorem descentSet_schurLabeling_eq_skewSytDescentSet (T : SkewStandardYoungTableau lam mu)
    (w : SkewCells lam mu ≃ Fin (Fintype.card (SkewCells lam mu)))
    (hw : ∀ c, (w c : ℕ) = T.1 c.1.1 c.1.2) :
    descentSet ⇑(w.symm.trans (schurLabeling lam mu)) = skewSytDescentSet T := by
  ext k
  simp only [descentSet, skewSytDescentSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Equiv.trans_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hlt⟩ := (Finset.mem_filter.1 hi).2
    have hc := hw (w.symm i)
    have hd := hw (w.symm j)
    rw [Equiv.apply_symm_apply] at hc hd
    have hcard : (j : ℕ) < (lam.cells \ mu.cells).card := by
      rw [← Fintype.card_coe]
      exact j.2
    exact ⟨by omega, by omega, (w.symm i).1, (w.symm i).2, (w.symm j).1, (w.symm j).2,
      by omega, by omega,
      (schurLabeling_lt_iff_of_entry_eq_add_one T (w.symm i) (w.symm j) (by omega)).1 hlt⟩
  · rintro ⟨hk, hk1, c, hc, d, hd, hck, hdk, hcd⟩
    have hwc := hw ⟨c, hc⟩
    have hwd := hw ⟨d, hd⟩
    simp only at hwc hwd
    refine ⟨w ⟨c, hc⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, w ⟨d, hd⟩, by omega, ?_⟩,
      by omega⟩
    simpa only [Equiv.symm_apply_apply] using
      (schurLabeling_lt_iff_of_entry_eq_add_one T ⟨c, hc⟩ ⟨d, hd⟩ (by simp only; omega)).2
        hcd

/-- **Theorem 7.19.7.** `s_{λ/μ} = ∑_T L_{co(T)}`, where `T` ranges over all SYTs of shape
`λ/μ` (p. 361). -/
@[enumerative_combinatorics "thm_7_19_7"]
theorem skewSchurFun_eq_sum_fundamentalQSym (h : mu ≤ lam) :
    skewSchurFun R lam mu = ∑ T : SkewStandardYoungTableau lam mu,
      fundamentalQSym R (compOfSet (lam.cells \ mu.cells).card (skewSytDescentSet T)) := by
  classical
  obtain ⟨e, he⟩ := SkewStandardYoungTableau.exists_equiv_linearExtensions h
  rw [← reversePOmegaGF_schurLabeling R h,
    reversePOmegaGF_eq_sum_fundamentalQSym R (schurLabeling lam mu)]
  have hbij := bijOn_linearExtensions_jordanHolderSet (schurLabeling lam mu)
  rw [← Finset.sum_nbij (fun w => w.symm.trans (schurLabeling lam mu))
    (fun a ha => hbij.mapsTo ha) (fun a ha b hb hab => hbij.injOn ha hb hab)
    (fun b hb => hbij.surjOn hb) (fun _ _ => rfl)]
  rw [← Finset.sum_coe_sort (linearExtensions (SkewCells lam mu)),
    ← e.sum_comp]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [descentComp, descentSet_schurLabeling_eq_skewSytDescentSet T (e T).1 (he T)]
  have hcongr : ∀ {n m : ℕ}, n = m → ∀ S : Finset ℕ,
      fundamentalQSym R (compOfSet n S) = fundamentalQSym R (compOfSet m S) := by
    rintro n m rfl S
    rfl
  exact hcongr card_skewCells _

/-- There is a standard tableau of every skew shape `λ/μ`, `μ ⊆ λ`: a witness that the sums
over the standard tableaux of shape `λ/μ` in this section are not over an empty type. -/
@[enumerative_combinatorics "lem_7_19_p361_skew_syt_nonempty"]
theorem SkewStandardYoungTableau.nonempty_of_le (h : mu ≤ lam) :
    Nonempty (SkewStandardYoungTableau lam mu) := by
  obtain ⟨e, -⟩ := SkewStandardYoungTableau.exists_equiv_linearExtensions h
  obtain ⟨w, hw⟩ := exists_monotone_equiv_fin (SkewCells lam mu)
  exact ⟨e.symm ⟨w, by simpa [linearExtensions] using hw⟩⟩

end SkewSchur

end

end EnumerativeCombinatorics
