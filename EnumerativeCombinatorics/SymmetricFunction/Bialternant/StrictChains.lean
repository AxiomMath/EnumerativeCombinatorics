/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Bialternant.Alternant

/-!
# Multiplying an alternant by elementary symmetric polynomials

In the variables `x_1, …, x_n`, multiplying the alternant `a_α` by `e_k` adds a `0/1` vector
with `k` entries `1` to the exponent: `a_α e_k = ∑_S a_{α + 1_S}`, the sum over the `k`-subsets
`S` of the variables. When `α` is strictly decreasing, every `α + 1_S` is weakly decreasing, and
the ones with a repeated entry give vanishing alternants; so only the strictly decreasing
`α + 1_S` survive. Iterating over the factors of `e_{k_1} ⋯ e_{k_l}` expands
`a_α e_{k_1} ⋯ e_{k_l}` as a sum of alternants over chains of such steps
(Stanley, *Enumerative Combinatorics* Vol. 2, p. 337, the proof of (7.58)).

## Main definitions

* `EnumerativeCombinatorics.indicatorVec`: the `0/1` vector `1_S` of a set of variables.
* `EnumerativeCombinatorics.strictChains`: the chains `(S_1, …, S_l)`, `#S_i = k_i`, along
  which every partial sum `α + 1_{S_1} + ⋯ + 1_{S_i}` is strictly decreasing.
* `EnumerativeCombinatorics.chainEnd`: the last partial sum of a chain.

## Main results

* `EnumerativeCombinatorics.alternant_mul_esymm`: `a_α e_k = ∑_S a_{α + 1_S}`.
* `EnumerativeCombinatorics.alternant_mul_prod_esymm`: for strictly decreasing `α`,
  `a_α e_{k_1} ⋯ e_{k_l}` is the sum of `a_γ` over the ends `γ` of the strict chains.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Finset

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `0/1` vector `1_S` of a set `S` of variables: entry `1` at the members of `S`. -/
def indicatorVec (S : Finset (Fin n)) : Fin n → ℕ := fun j => if j ∈ S then 1 else 0

/-- The entry of `1_S` at `j` is `1` if `j ∈ S` and `0` otherwise. -/
@[simp]
theorem indicatorVec_apply (S : Finset (Fin n)) (j : Fin n) :
    indicatorVec S j = if j ∈ S then 1 else 0 :=
  rfl

/-- The sum of the entries of `1_S` is `#S`. -/
theorem sum_indicatorVec (S : Finset (Fin n)) : ∑ j, indicatorVec S j = S.card := by
  simp

variable (R) in
/-- `a_α e_k = ∑_S a_{α + 1_S}` in `x_1, …, x_n`, the sum over the `k`-subsets `S` of the
variables. -/
theorem alternant_mul_esymm (α : Fin n → ℕ) (k : ℕ) :
    alternant R α * esymm (Fin n) R k =
      ∑ S ∈ powersetCard k univ, alternant R (α + indicatorVec S) := by
  classical
  simp only [alternant, esymm_eq_sum_monomial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Finset.sum_nbij' (fun T => T.map w.toEmbedding) (fun S => S.map w.symm.toEmbedding)
    (fun T hT => ?_) (fun S hS => ?_) (fun T _ => ?_) (fun S _ => ?_) (fun T _ => ?_)
  · simpa using hT
  · simpa using hS
  · simp [Finset.map_map]
  · simp [Finset.map_map]
  · have key : Finsupp.equivFunOnFinite.symm (α ∘ w) + ∑ i ∈ T, Finsupp.single i 1 =
        Finsupp.equivFunOnFinite.symm ((α + indicatorVec (T.map w.toEmbedding)) ∘ w) := by
      ext x
      simp [Finsupp.single_apply]
    rw [smul_mul_assoc, monomial_mul, one_mul, key]

/-- If `α` is strictly decreasing, then `α + 1_S` is weakly decreasing. -/
theorem antitone_add_indicatorVec {α : Fin n → ℕ} (hα : StrictAnti α) (S : Finset (Fin n)) :
    Antitone (α + indicatorVec S) := by
  intro i j hij
  rcases hij.lt_or_eq with h | rfl
  · have := hα h
    simp only [Pi.add_apply, indicatorVec_apply]
    split_ifs <;> omega
  · exact le_rfl

open scoped Classical in
variable (R) in
/-- For strictly decreasing `α`, `a_α e_k = ∑_S a_{α + 1_S}`, the sum over the `k`-subsets `S`
for which `α + 1_S` is strictly decreasing (the other terms vanish). -/
theorem alternant_mul_esymm_of_strictAnti {α : Fin n → ℕ} (hα : StrictAnti α) (k : ℕ) :
    alternant R α * esymm (Fin n) R k =
      ∑ S ∈ (powersetCard k univ).filter (fun S => StrictAnti (α + indicatorVec S)),
        alternant R (α + indicatorVec S) := by
  rw [alternant_mul_esymm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rfl
  · exact alternant_eq_zero_of_not_injective R fun hinj =>
      h ((antitone_add_indicatorVec hα S).strictAnti_of_injective hinj)

open scoped Classical in
/-- The strict chains from `α` with step sizes `k_1, …, k_l`: the lists `(S_1, …, S_l)` of sets
of variables with `#S_i = k_i` such that every partial sum `α + 1_{S_1} + ⋯ + 1_{S_i}`
(`1 ≤ i ≤ l`) is strictly decreasing. -/
noncomputable def strictChains : (Fin n → ℕ) → List ℕ → Finset (List (Finset (Fin n)))
  | _, [] => {[]}
  | α, k :: L => ((powersetCard k univ).filter fun S => StrictAnti (α + indicatorVec S)).biUnion
      fun S => (strictChains (α + indicatorVec S) L).map ⟨List.cons S, List.cons_injective⟩

/-- The end `α + 1_{S_1} + ⋯ + 1_{S_l}` of a chain `(S_1, …, S_l)` from `α`. -/
def chainEnd (α : Fin n → ℕ) (c : List (Finset (Fin n))) : Fin n → ℕ :=
  α + (c.map indicatorVec).sum

/-- The end of the empty chain from `α` is `α`. -/
@[simp]
theorem chainEnd_nil (α : Fin n → ℕ) : chainEnd α [] = α := by
  simp [chainEnd]

/-- The end of the chain `(S, S_1, …, S_l)` from `α` is the end of `(S_1, …, S_l)` from
`α + 1_S`. -/
@[simp]
theorem chainEnd_cons (α : Fin n → ℕ) (S : Finset (Fin n)) (c : List (Finset (Fin n))) :
    chainEnd α (S :: c) = chainEnd (α + indicatorVec S) c := by
  simp [chainEnd, add_assoc]

/-- The sum of `f` over the ends of the strict chains from `α` with no steps is `f α`. -/
theorem sum_strictChains_nil {M : Type*} [AddCommMonoid M] (α : Fin n → ℕ)
    (f : (Fin n → ℕ) → M) : ∑ c ∈ strictChains α [], f (chainEnd α c) = f α := by
  simp [strictChains]

open scoped Classical in
/-- A sum over the ends of the strict chains from `α` with step sizes `k, k_1, …, k_l` splits as
a sum over the `k`-subsets `S` with `α + 1_S` strictly decreasing of the sum over the ends of the
strict chains from `α + 1_S` with step sizes `k_1, …, k_l`. -/
theorem sum_strictChains_cons {M : Type*} [AddCommMonoid M] (α : Fin n → ℕ) (k : ℕ)
    (L : List ℕ) (f : (Fin n → ℕ) → M) :
    ∑ c ∈ strictChains α (k :: L), f (chainEnd α c) =
      ∑ S ∈ (powersetCard k univ).filter (fun S => StrictAnti (α + indicatorVec S)),
        ∑ c ∈ strictChains (α + indicatorVec S) L, f (chainEnd (α + indicatorVec S) c) := by
  rw [strictChains, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun c _ => by simp
  · intro S _ S' _ hSS'
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨c1, -, rfl⟩ := h1
    obtain ⟨c2, -, h⟩ := h2
    exact hSS' (List.cons_eq_cons.1 h).1.symm

variable (R) in
/-- For strictly decreasing `α`, `a_α e_{k_1} ⋯ e_{k_l} = ∑_c a_{γ(c)}`, the sum over the strict
chains `c` from `α` with step sizes `k_1, …, k_l`, `γ(c)` being the end of `c`. -/
theorem alternant_mul_prod_esymm {α : Fin n → ℕ} (hα : StrictAnti α) (L : List ℕ) :
    alternant R α * (L.map (esymm (Fin n) R)).prod =
      ∑ c ∈ strictChains α L, alternant R (chainEnd α c) := by
  classical
  induction L generalizing α with
  | nil => rw [sum_strictChains_nil (f := alternant R)]; simp
  | cons k L ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, alternant_mul_esymm_of_strictAnti R hα,
      Finset.sum_mul, sum_strictChains_cons (f := alternant R)]
    exact Finset.sum_congr rfl fun S hS => ih (Finset.mem_filter.1 hS).2

end EnumerativeCombinatorics
