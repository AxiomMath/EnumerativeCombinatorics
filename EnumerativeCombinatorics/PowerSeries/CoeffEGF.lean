/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.Basic

/-!
# The coefficients of an exponential generating function

`coeff_egf`: the `n`-th coefficient of `egf a` is `a n / n!`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The `n`-th coefficient of `egf a` is `a n / n!`. -/
theorem coeff_egf {R : Type*} [Ring R] [Algebra ℚ R] (a : ℕ → R) (n : ℕ) :
    coeff n (egf a) = algebraMap ℚ R (1 / n.factorial) * a n :=
  coeff_mk _ _

end EnumerativeCombinatorics
