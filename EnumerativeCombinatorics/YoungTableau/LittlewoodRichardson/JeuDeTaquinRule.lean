/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricGroupCharacter.ClassFunction
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.DescentSet
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.Basic
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlidePath
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideTableau
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideReverse
public import EnumerativeCombinatorics.YoungTableau.Knuth.TwoRowExchange
public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.SlideKnuth
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.RSKDescent
public import EnumerativeCombinatorics.SymmetricFunction.Schur.LittlewoodRichardsonCoeff
public import EnumerativeCombinatorics.SymmetricFunction.DualCauchyIdentity
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.JdtGrowthCount

/-!
# The Littlewood-Richardson rule, jeu de taquin version

Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), Appendix 1, Section A1.3,
pp. 429-431. Write `C^λ_{μν} = #{T SYT of shape λ/μ : jdt(T) = P}` for a standard tableau `P` of
shape `ν`; by (A1.146) it depends only on `ν`.

Every standard tableau `T` of shape `λ/μ` rectifies to a standard tableau of straight shape with
the same descent set (jeu de taquin preserves descent sets). Grouping the terms of
`s_{λ/μ} = ∑_T L_{co(T)}` (Theorem 7.19.7) by the rectification of `T`, and using
`s_κ = ∑_{P} L_{co(P)}`, the sum over the standard tableaux `P` of shape `κ`, gives the expansion
`s_{λ/μ} = ∑_{κ ⊢ |λ/μ|} C^λ_{μκ} s_κ`. Pairing it with `s_ν` and using the orthonormality of the
Schur functions and `c^λ_{μν} = ⟨s_{λ/μ}, s_ν⟩` gives Theorem A1.3.1: `c^λ_{μν}` is the number of
standard tableaux of shape `λ/μ` that are jeu de taquin equivalent to `P`.

## Main results

* `EnumerativeCombinatorics.exists_rectify_eq_ofSkewSSYT`: the rectification of a
  standard tableau of shape `λ/μ` is a standard tableau of a straight shape `κ ⊢ |λ/μ|`.
* `EnumerativeCombinatorics.jdtEquiv_ofSSYT_iff`: a standard tableau `T` is jeu de taquin
  equivalent to a straight standard tableau `P` if and only if `jdt(T) = P`.
* `EnumerativeCombinatorics.skewSchurFun_eq_sum_card_rectify_smul`:
  `s_{λ/μ} = ∑_{κ ⊢ |λ/μ|} C^λ_{μκ} s_κ`.
* `EnumerativeCombinatorics.lrCoeff_eq_card_jdtEquiv`: Theorem A1.3.1.

## Implementation notes

The independence (A1.146) of `C^λ_{μν}` from `P` enters both main results through
`card_rectify_eq_card_rectify`.

## References

* [R. P. Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]

## The Littlewood-Richardson rule: jeu de taquin version

Section A1.3 of Appendix 1 to Chapter 7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), pp. 429-431: Theorem A1.3.1, `c^λ_{μν}` is the number of standard tableaux of
shape `λ/μ` jeu de taquin equivalent to a fixed standard tableau `P` of shape `ν`, and the steps of
its proof: the count (A1.145) of jeu de taquin growths, the independence (A1.146) of the count
from `P`, the invariance of descent sets under jeu de taquin slides, and the expansion
`s_{λ/μ} = ∑_{ν ⊢ n} C^λ_{μν} s_ν`.

Cells are `0`-indexed `(row, column)` pairs, row `0` on top, and a standard tableau with `N`
cells has the entries `0, …, N - 1` (the book's `1, …, N`). Straight standard tableaux are
Chapter 7's `StandardYoungTableau`, skew ones `SkewStandardYoungTableau`; both enter jeu de taquin
as `SkewFilling`s, and `jdt(T)` is `rectify`. A standard tableau of every shape `ν` exists
(`numSYT_pos`).

### Main results

* `EnumerativeCombinatorics.lrCoeff_eq_card_jdtEquiv`: Theorem A1.3.1.

The tagged statements of this group are stated in the files that prove them: this file,
`EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.JdtGrowthCount`,
`EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.DescentSet`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

/-! ### Jeu de taquin and standard tableaux -/

section Standard

variable {lam mu : YoungDiagram}

/-- A standard tableau of shape `λ/∅` and the standard Young tableau of shape `λ` it corresponds to
have the same filling. -/
theorem ofSkewSSYT_eq_ofSSYT_skewStandardEquivOfBot (P : SkewStandardYoungTableau lam ⊥) :
    SkewFilling.ofSkewSSYT P.1 = SkewFilling.ofSSYT (skewStandardEquivOfBot lam P).1 := by
  refine SkewFilling.ext (by simp [SkewFilling.ofSkewSSYT, SkewFilling.ofSSYT,
    SkewFilling.mk', YoungDiagram.cells_bot]) ?_
  funext c
  simp only [SkewFilling.ofSkewSSYT, SkewFilling.ofSSYT, SkewFilling.mk', YoungDiagram.cells_bot,
    sdiff_empty]
  rfl

/-- The filling of a standard Young tableau of shape `λ` is a tableau. -/
theorem isTableau_ofSSYT (P : StandardYoungTableau lam) : (SkewFilling.ofSSYT P.1).IsTableau := by
  simpa [ofSkewSSYT_eq_ofSSYT_skewStandardEquivOfBot] using
    isTableau_ofSkewSSYT ((skewStandardEquivOfBot lam).symm P)

/-- The filling of a tableau of straight shape `λ` has a straight shape. -/
theorem isStraight_ofSSYT (P : SemistandardYoungTableau lam) :
    (SkewFilling.ofSSYT P).IsStraight :=
  lam.isLowerSet

/-- The rectification of a standard tableau of shape `λ/μ` is (the filling of) a standard tableau
of a straight shape `κ ⊢ |λ/μ|`. -/
theorem exists_rectify_eq_ofSkewSSYT (T : SkewStandardYoungTableau lam mu) :
    ∃ x : Σ κ : (lam.cells \ mu.cells).card.Partition,
        SkewStandardYoungTableau (youngDiagramOf κ) ⊥,
      rectify (SkewFilling.ofSkewSSYT T.1) = SkewFilling.ofSkewSSYT x.2.1 := by
  set F := SkewFilling.ofSkewSSYT T.1
  have hF := isTableau_ofSkewSSYT T
  obtain ⟨hG, hGs, hFG, -⟩ := rectify_spec hF
  set G := rectify F
  obtain ⟨-, him⟩ := JdtEquiv.isTableau_and_image_eq hF hFG
  have hcard : G.cells.card = (lam.cells \ mu.cells).card := JdtEquiv.card_cells_eq hF hFG
  obtain ⟨κ, hκ⟩ := exists_youngDiagramOf_eq ⟨G.cells, hGs⟩ hcard
  obtain ⟨Q, hQ⟩ : ∃ Q : StandardYoungTableau (youngDiagramOf κ), SkewFilling.ofSSYT Q.1 = G :=
    ⟨_, ofSSYT_toSYT G ⟨hG, by rw [him, image_entry_ofSkewSSYT, hcard]⟩ (by rw [hκ])⟩
  refine ⟨⟨κ, (skewStandardEquivOfBot _).symm Q⟩, ?_⟩
  rw [ofSkewSSYT_eq_ofSSYT_skewStandardEquivOfBot, Equiv.apply_symm_apply, hQ]

/-- Theorem A1.3.1, first step (p. 431): a standard tableau `T` of shape `λ/μ` is jeu de taquin
equivalent to a standard Young tableau `P` of straight shape if and only if `jdt(T) = P`. -/
theorem jdtEquiv_ofSSYT_iff {nu : YoungDiagram} (T : SkewStandardYoungTableau lam mu)
    (P : StandardYoungTableau nu) :
    JdtEquiv (SkewFilling.ofSkewSSYT T.1) (SkewFilling.ofSSYT P.1) ↔
      rectify (SkewFilling.ofSkewSSYT T.1) = SkewFilling.ofSSYT P.1 := by
  have hs := rectify_spec (isTableau_ofSkewSSYT T)
  exact ⟨fun h => (hs.2.2.2 _ (isTableau_ofSSYT P) (isStraight_ofSSYT _) h).symm,
    fun h => h ▸ hs.2.2.1⟩

/-- A standard tableau of a straight shape `κ ⊢ n` is determined by its filling, together with
its shape. -/
theorem eq_of_ofSkewSSYT_eq {n : ℕ}
    {x y : Σ κ : n.Partition, SkewStandardYoungTableau (youngDiagramOf κ) ⊥}
    (h : SkewFilling.ofSkewSSYT x.2.1 = SkewFilling.ofSkewSSYT y.2.1) : x = y := by
  obtain ⟨κ₁, Q₁⟩ := x
  obtain ⟨κ₂, Q₂⟩ := y
  have hc := congrArg SkewFilling.cells h
  simp only [ofSkewSSYT_cells, YoungDiagram.cells_bot, sdiff_empty] at hc
  obtain rfl := youngDiagramOf_injective _ (YoungDiagram.ext hc)
  obtain rfl := Subtype.ext (ofSkewSSYT_injective h)
  rfl

end Standard

/-! ### The expansion of `s_{λ/μ}` and Theorem A1.3.1 -/

/-- The last display after (A1.147), p. 431: `s_{λ/μ} = ∑_{ν ⊢ n} C^λ_{μν} s_ν` with
`n = |λ/μ|` and `C^λ_{μν} = #{SYT T of shape λ/μ : jdt(T) = P_ν}` (A1.146), for any choice of a
standard tableau `P_ν` of each shape `ν ⊢ n`, over any commutative ring `R`. (Entries are
`0`-based, the book's entries shifted by one.) -/
@[enumerative_combinatorics "lem_7A1_3_p431_skew_expansion_C"]
theorem skewSchurFun_eq_sum_card_rectify_smul (R : Type*) [CommRing R] (lam mu : YoungDiagram)
    (P : ∀ nu : (lam.cells \ mu.cells).card.Partition, StandardYoungTableau (youngDiagramOf nu)) :
    skewSchurFun R lam mu =
      ∑ nu : (lam.cells \ mu.cells).card.Partition,
        (Nat.card {T : SkewStandardYoungTableau lam mu //
            rectify (SkewFilling.ofSkewSSYT T.1) = SkewFilling.ofSSYT (P nu).1} : R) •
          schurFun R (youngDiagramOf nu) := by
  classical
  by_cases hle : mu ≤ lam
  swap
  · -- no tableau of shape `λ/μ`: both sides vanish
    have hE : IsEmpty (SkewSemistandardYoungTableau lam mu) := ⟨fun T => hle T.inner_le⟩
    have h0 : skewSchurFun R lam mu = 0 := by
      ext d
      change ((skewKostka lam mu d : ℕ) : R) = 0
      simp [skewKostka]
    simp [h0]
  rw [skewSchurFun_eq_sum_fundamentalQSym R hle]
  -- `φ T` is the rectification of `T`, a standard tableau of a straight shape `κ ⊢ n`
  choose φ hφ using exists_rectify_eq_ofSkewSSYT (lam := lam) (mu := mu)
  have hfib : ∀ T x, φ T = x ↔
      rectify (SkewFilling.ofSkewSSYT T.1) = SkewFilling.ofSkewSSYT x.2.1 :=
    fun T x => ⟨by rintro rfl; exact hφ T, fun h => eq_of_ofSkewSSYT_eq ((hφ T).symm.trans h)⟩
  -- jeu de taquin preserves descent sets
  have hD : ∀ T, skewSytDescentSet T = sytDescentSet (skewStandardEquivOfBot _ (φ T).2) := by
    intro T
    rw [← skewSytDescentSet_eq_sytDescentSet]
    exact skewSytDescentSet_eq_of_jdtEquiv _ _
      (hφ T ▸ (rectify_spec (isTableau_ofSkewSSYT T)).2.2.1)
  rw [← sum_fiberwise univ φ, Fintype.sum_sigma]
  refine sum_congr rfl fun κ _ => ?_
  rw [schurFun_eq_sum_fundamentalQSym_sytDescentSet R (youngDiagramOf κ)
    ((bijOn_youngDiagramOf _).mapsTo (Set.mem_univ κ)), smul_sum]
  refine sum_congr rfl fun Q _ => ?_
  rw [sum_congr rfl fun T hT => by rw [hD T, (mem_filter.1 hT).2], sum_const,
    ← Nat.cast_smul_eq_nsmul R]
  congr 2
  rw [← card_rectify_eq_card_rectify (skewStandardEquivOfBot _ Q) (P κ),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext T
  rw [mem_filter, hfib, ← ofSkewSSYT_eq_ofSSYT_skewStandardEquivOfBot]
  simp

/-- **Theorem A1.3.1** (the Littlewood-Richardson rule: jeu de taquin version, p. 429). For a
standard Young tableau `P` of shape `ν`, the Littlewood-Richardson coefficient `c^λ_{μν}` is the
number of standard tableaux of shape `λ/μ` that are jeu de taquin equivalent to `P`. (Entries are
`0`-based, the book's entries shifted by one; both sides are `0` unless `μ ⊆ λ` and
`|μ| + |ν| = |λ|`.) -/
@[enumerative_combinatorics "thm_7A1_3_1"]
theorem lrCoeff_eq_card_jdtEquiv (lam mu nu : YoungDiagram) (P : StandardYoungTableau nu) :
    lrCoeff lam mu nu =
      (Nat.card {T : SkewStandardYoungTableau lam mu //
        JdtEquiv (SkewFilling.ofSkewSSYT T.1) (SkewFilling.ofSSYT P.1)} : ℚ) := by
  classical
  set n := (lam.cells \ mu.cells).card
  obtain ⟨M, p, rfl⟩ : ∃ (M : ℕ) (p : M.Partition), youngDiagramOf p = nu :=
    ⟨_, exists_youngDiagramOf_eq nu rfl⟩
  have hne : ∀ κ : n.Partition, Nonempty (StandardYoungTableau (youngDiagramOf κ)) :=
    fun κ => (Nat.card_pos_iff.1 (numSYT_pos _)).1
  -- `c^λ_{μν} = ⟨s_{λ/μ}, s_ν⟩`, expanded through any family of standard tableaux
  have key : ∀ Pf : ∀ κ : n.Partition, StandardYoungTableau (youngDiagramOf κ),
      lrCoeff lam mu (youngDiagramOf p) =
        ∑ κ : n.Partition, (Nat.card {T : SkewStandardYoungTableau lam mu //
            rectify (SkewFilling.ofSkewSSYT T.1) = SkewFilling.ofSSYT (Pf κ).1} : ℚ) *
          if (⟨n, κ⟩ : Par) = ⟨M, p⟩ then 1 else 0 := by
    intro Pf
    rw [(lrCoeff_eq_hallInner_skewSchurFun _ _ _).2,
      skewSchurFun_eq_sum_card_rectify_smul ℚ lam mu Pf,
      hallInner_sum_smul_left_of_mem ℚ _ _ (fun _ => schurFun_mem _)
        (schurFun_mem _)]
    exact sum_congr rfl fun κ _ => by rw [hallInner_schurFun ℚ ⟨n, κ⟩ ⟨M, p⟩]
  by_cases hnM : n = M
  · subst hnM
    rw [key fun κ => if h : κ = p then h ▸ P else Classical.choice (hne κ), sum_eq_single p]
    · simp only [dif_pos, if_true, mul_one]
      exact congrArg _ (Nat.card_congr
        (Equiv.subtypeEquivRight fun T => (jdtEquiv_ofSSYT_iff T P).symm))
    · intro κ _ hκ
      rw [if_neg fun h => hκ (eq_of_heq (Sigma.mk.inj h).2), mul_zero]
    · simp
  · rw [key fun κ => Classical.choice (hne κ),
      sum_eq_zero fun κ _ => by rw [if_neg fun h => hnM (Sigma.mk.inj h).1, mul_zero]]
    have hE : IsEmpty {T : SkewStandardYoungTableau lam mu //
        JdtEquiv (SkewFilling.ofSkewSSYT T.1) (SkewFilling.ofSSYT P.1)} := by
      refine ⟨fun ⟨T, hT⟩ => hnM ?_⟩
      have h := JdtEquiv.card_cells_eq (isTableau_ofSkewSSYT T) hT
      rw [ofSkewSSYT_cells] at h
      exact h.symm.trans ((bijOn_youngDiagramOf M).mapsTo (Set.mem_univ p))
    simp

end

end EnumerativeCombinatorics
