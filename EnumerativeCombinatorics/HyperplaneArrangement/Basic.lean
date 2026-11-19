/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.Definitions

/-!
# Definitions of Section 3.11: hyperplane arrangements

Affine hyperplanes, hyperplane arrangements, the intersection poset `L(A)`, the characteristic
polynomial `χ_A`, rank, deletion and restriction, regions and relatively bounded regions of real
arrangements, arrangements defined over `ℤ` with their reductions, and the braid-free examples of
Section 3.11 (the Shi arrangement), from Stanley, *Enumerative Combinatorics* Vol. 1.

An arrangement lives in an *ambient flat* of a fixed vector space `V`: the book's arrangement in
`V` is the case `ambient = ⊤`, and its restriction `A^t` to a flat `t` is the arrangement with
ambient `t`. Flats of every arrangement are then elements of the one lattice
`AffineSubspace K V`, and `L(A)` is a subtype of its order dual (reverse inclusion).

The definitions in which the results of Section 3.11 are stated are in
`EnumerativeCombinatorics.Definitions`; this file adds affine hyperplanes, essential
arrangements and localizations.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Module Polynomial Finset Pointwise

/-! ### Hyperplanes and arrangements (p. 321) -/

section Field

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An **affine hyperplane** of `V` (p. 321): a set `{v ∈ V : f v = a}` for a nonzero linear
functional `f` on `V` (the book's `α · v` for a nonzero normal `α`) and a scalar `a`. -/
@[enumerative_combinatorics "def_3_11_p321_affine_hyperplane"]
def IsAffineHyperplane (H : AffineSubspace K V) : Prop :=
  ∃ f : Module.Dual K V, f ≠ 0 ∧ ∃ a : K, (H : Set V) = {v | f v = a}

namespace Arrangement

variable {K} (A : Arrangement K V)

/-- An arrangement is **essential** (p. 321) if `rank(A) = dim(A)`. -/
@[enumerative_combinatorics "def_3_11_p321_essential"]
def IsEssential : Prop := A.rank = A.dim

/-- The **localization** `A_t = {H ∈ A : t ⊆ H}` of `A` at a flat `t` (p. 323, (3.43)). -/
@[enumerative_combinatorics "def_3_11_p323_localization"]
noncomputable def localization (t : AffineSubspace K V) : Finset (AffineSubspace K V) := by
  classical exact A.hyperplanes.filter (t ≤ ·)

end Arrangement

end Field

end EnumerativeCombinatorics
