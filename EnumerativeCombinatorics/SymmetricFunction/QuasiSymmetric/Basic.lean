/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Definitions of Section 7.19: quasisymmetric functions

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 356-365.
The quasisymmetric functions `M_α`, `L_α`, the map `co` and the predicate `IsQuasisymmetric` are in
`EnumerativeCombinatorics.Definitions`, and so are the objects below that the statements of
Section 7.19 use (all but `qsymFunctions`, `compExponent` and `funMonomial`, which are here).

The book's `ℙ`-valued functions (reverse compatible functions, reverse `(P, ω)`-partitions,
tableau entries) are `ℕ`-valued here, the value `k` naming the variable `X k`, the book's
`x_{k+1}`. Positions, descent sets and the sets `S_α` stay `1`-based.

## Main definitions

* `EnumerativeCombinatorics.qsymDeg`: `𝒬ⁿ`, the homogeneous quasisymmetric functions of degree `n`.
* `EnumerativeCombinatorics.qsymFunctions`: `𝒬 = 𝒬⁰ ⊕ 𝒬¹ ⊕ ⋯`, as a submodule.
* `EnumerativeCombinatorics.funSetGF`: `∑_{f ∈ A} x^f` for a set `A` of functions `X → ℕ`.
* `EnumerativeCombinatorics.IsReverseCompatible`: reverse `π`-compatible functions.
* `EnumerativeCombinatorics.IsReversePOmegaPartition`, `reversePOmegaGF`: reverse
  `(P, ω)`-partitions and their generating function `K_{P,ω}`.
* `EnumerativeCombinatorics.SkewCells`: the poset `P_{λ/μ}` of the cells of `λ/μ`.
* `EnumerativeCombinatorics.schurLabeling`: the Schur labeling `ω_{λ/μ}`.
* `EnumerativeCombinatorics.skewSytDescentSet`, `sytMaj`, `sytDes`: `D(T)`, `maj(T)`, `d(T)`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp Finset

noncomputable section

/-! ### Quasisymmetric functions (pp. 356-357) -/

section QSym

variable (R : Type*) [CommRing R]

/-- `𝒬 = 𝒬⁰ ⊕ 𝒬¹ ⊕ ⋯`, the quasisymmetric functions (p. 357), as the submodule spanned by the
`𝒬ⁿ`; it is closed under products by `mul_mem_qsymDeg`. -/
@[enumerative_combinatorics "def_7_19_p357_qsym"]
def qsymFunctions : Submodule R (MvPowerSeries ℕ R) :=
  ⨆ n, qsymDeg R n

/-- The exponent of `x_1^{α_1} ⋯ x_k^{α_k}` for a composition `α = (α_1, …, α_k)` ((7.88)). -/
def compExponent {n : ℕ} (α : Composition n) : ℕ →₀ ℕ :=
  ∑ i : Fin α.length, single (i : ℕ) (α.blocksFun i)

/-- The monomial `x^f = ∏_{t ∈ X} x_{f(t)}` of a function `f : X → ℕ` (p. 358). -/
def funMonomial {X : Type*} [Fintype X] (f : X → ℕ) : MvPowerSeries ℕ R :=
  monomial (funContent f) 1

/- `funMonomial` is also the weight `x^f = ∏_{i ≥ 1} x_i^{#f⁻¹(c_i)}` of a coloring `f : S → ℕ`
(p. 391), the colors `c_{k+1}` being the natural numbers `k`. -/
attribute [enumerative_combinatorics "def_7_24_p391_coloring_weight"] funMonomial

end QSym

end

end EnumerativeCombinatorics
