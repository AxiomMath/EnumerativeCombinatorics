/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Skew semistandard and standard tableaux

Skew semistandard Young tableaux (Stanley, *Enumerative Combinatorics* Vol. 2, Section 7.10,
p. 309) of a straight shape `λ/∅` are Mathlib's semistandard Young tableaux of shape `λ`.

## Main definitions

* `SkewSemistandardYoungTableau.equivOfBot`: tableaux of shape `λ/∅` are the semistandard
  Young tableaux of shape `λ`.

* `skewStandardEquivOfBot`: standard tableaux of shape `λ/∅` are the standard Young tableaux of
  shape `λ` (Stanley, *Enumerative Combinatorics* Vol. 2, pp. 361-364).

## Main results

* `SkewStandardYoungTableau.entry_lt`, `SkewStandardYoungTableau.injective_cellEntries`: the
  entries of a standard tableau of shape `λ/μ` and the entries that determine it.
-/

@[expose] public section

namespace EnumerativeCombinatorics

noncomputable section

namespace SkewSemistandardYoungTableau

variable {lam μ : YoungDiagram}

/-- Skew tableaux of shape `λ/∅` are Mathlib's semistandard Young tableaux of shape `λ`. -/
@[enumerative_combinatorics "def_7_10_p309_skew_ssyt_bot"]
def equivOfBot (lam : YoungDiagram) :
    SkewSemistandardYoungTableau lam ⊥ ≃ SemistandardYoungTableau lam where
  toFun T := ⟨T.entry, fun h hc => T.row_weak' h hc (YoungDiagram.notMem_bot _),
    fun h hc => T.col_strict' h hc (YoungDiagram.notMem_bot _),
    fun h => T.zeros' (Or.inl h)⟩
  invFun T := ⟨bot_le, T.entry, fun h hc _ => T.row_weak' h hc, fun h hc _ => T.col_strict' h hc,
    fun h => h.elim T.zeros' fun h' => absurd h' (YoungDiagram.notMem_bot _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SkewSemistandardYoungTableau

end

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp Finset

noncomputable section

/-! ### Standard Young tableaux of skew shape and their descents (pp. 361-364) -/

section SkewSYT

variable {lam mu : YoungDiagram}

/-- The entries of a standard tableau of shape `λ/μ` on the cells of `λ/μ` are `< |λ/μ|`. -/
theorem SkewStandardYoungTableau.entry_lt (T : SkewStandardYoungTableau lam mu) {c : ℕ × ℕ}
    (hc : c ∈ lam.cells \ mu.cells) : T.1 c.1 c.2 < (lam.cells \ mu.cells).card := by
  have hpos : 0 < T.1.content (T.1 c.1 c.2) :=
    Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, rfl⟩⟩
  have hones (N k : ℕ) : onesExp N k = if k < N then 1 else 0 := by
    simp [onesExp, Finsupp.finsetSum_apply, single_apply]
  rw [T.2, hones] at hpos
  by_contra h
  rw [if_neg h] at hpos
  exact lt_irrefl 0 hpos

/-- A standard tableau of shape `λ/μ` is determined by its entries on the cells of `λ`, truncated
at `|λ/μ|`. -/
theorem SkewStandardYoungTableau.injective_cellEntries :
    Function.Injective fun (T : SkewStandardYoungTableau lam mu) (c : lam.cells) =>
      (⟨min (T.1 c.1.1 c.1.2) (lam.cells \ mu.cells).card,
        Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin ((lam.cells \ mu.cells).card + 1)) := by
  intro T T' h
  apply Subtype.ext
  apply DFunLike.coe_injective
  funext i j
  by_cases hc : (i, j) ∈ lam.cells \ mu.cells
  · have h1 := T.entry_lt hc
    have h2 := T'.entry_lt hc
    have := congrArg Fin.val (congrFun h ⟨(i, j), (Finset.mem_sdiff.1 hc).1⟩)
    simp only at this
    rwa [min_eq_left h1.le, min_eq_left h2.le] at this
  · have hz : (i, j) ∉ lam ∨ (i, j) ∈ mu := by
      rw [Finset.mem_sdiff, not_and_or, not_not] at hc
      exact hc
    exact (T.1.zeros' hz).trans (T'.1.zeros' hz).symm

/-- Standard tableaux of shape `λ/∅` are the standard Young tableaux of shape `λ`. -/
def skewStandardEquivOfBot (lam : YoungDiagram) :
    SkewStandardYoungTableau lam ⊥ ≃ StandardYoungTableau lam :=
  (SkewSemistandardYoungTableau.equivOfBot lam).subtypeEquiv fun T => by
    simp [IsSkewStandardTableau, IsStandardTableau, SkewSemistandardYoungTableau.content,
      tabContent, YoungDiagram.cells_bot]
    rfl

end SkewSYT

end

end EnumerativeCombinatorics
