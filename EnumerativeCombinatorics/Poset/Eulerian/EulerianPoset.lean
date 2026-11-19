/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Eulerian.Basic
public import EnumerativeCombinatorics.Poset.RankExamples
public import EnumerativeCombinatorics.IncidenceAlgebra.ZetaPolynomial
public import EnumerativeCombinatorics.Poset.Graded
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusInversion
public import EnumerativeCombinatorics.Poset.Eulerian.ToricH
public import EnumerativeCombinatorics.IncidenceAlgebra.SubposetMoebius
public import EnumerativeCombinatorics.IncidenceAlgebra.RankSelection

/-!
# Eulerian posets

Stanley, *Enumerative Combinatorics* Vol. 1, Section 3.16, pp. 353-358: the reciprocity of the
zeta polynomial of an Eulerian poset (Proposition 3.16.1), the zeta polynomial of a simplicial
poset (Proposition 3.16.2), the Möbius function of a subposet (Lemmas 3.16.3, 3.16.4), the
duality of Möbius functions of complementary subposets of an Eulerian poset (Proposition 3.16.5)
and of its flag `h`-vector (Corollary 3.16.6), and the symmetry of the toric `h`-polynomial of an
Eulerian poset (Theorem 3.16.9) with the steps of its proof.

For Proposition 3.16.2: the multichains `t₁ ≤ ⋯ ≤ t_{k+1}` of a finite poset `P`, sorted by their
last element `t`, are the multichains of length `k` of the intervals `[0̂,t]`; the number of
multichains is invariant under order isomorphisms; and in a simplicial poset the rank `k` of the
boolean algebra `[0̂,t] ≅ B_k` is unique, at most `#P - 1`, and equal to the rank `ρ(t)`.

Intervals `[s,t]` are subtypes `Set.Icc s t`, bounded through Mathlib's
`Set.Icc.instBoundedOrderElemOfFactLe` (from `Fact (s ≤ t)`). Subposets `Q ⊆ P` are finsets
`Q : Finset α` coerced to the subtype `↥Q` with the induced order; their Möbius function uses
Mathlib's `Subtype.instLocallyFiniteOrder`.

## Main results

* `EnumerativeCombinatorics.numMultichains_succ_eq_sum_Iic`: the decomposition of multichains by
  their last element.
* `EnumerativeCombinatorics.numMultichains_congr`: invariance under order isomorphisms.
* `EnumerativeCombinatorics.IsSimplicial.zetaPolynomial_eq_sum`: `Z(P,X) = ∑_{t ∈ P} (X-1)^{ρ(t)}`
  for a simplicial poset `P`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {α : Type*} [PartialOrder α]

/-- The number of multichains of length `k` as the cardinality of the type of monotone tuples. -/
theorem numMultichains_eq_natCard [Fintype α] [DecidableLE α] (k : ℕ) :
    numMultichains α k = Nat.card {f : Fin k → α // Monotone f} := by
  rw [numMultichains, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of multichains is invariant under order isomorphisms. -/
theorem numMultichains_congr {β : Type*} [PartialOrder β] [Fintype α] [Fintype β]
    [DecidableLE α] [DecidableLE β] (e : α ≃o β) (k : ℕ) :
    numMultichains α k = numMultichains β k := by
  rw [numMultichains_eq_natCard, numMultichains_eq_natCard]
  exact Nat.card_congr
    { toFun := fun f => ⟨e ∘ f.1, e.monotone.comp f.2⟩
      invFun := fun g => ⟨e.symm ∘ g.1, e.symm.monotone.comp g.2⟩
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext; simp }

/-- Appending an upper bound to a monotone tuple of elements below it gives a monotone tuple. -/
private theorem monotone_snoc_coe {k : ℕ} {t : α} (g : Fin k → Set.Iic t) (hg : Monotone g) :
    Monotone (Fin.snoc (α := fun _ => α) (fun i => (g i : α)) t) := by
  intro a b hab
  induction b using Fin.lastCases with
  | last =>
    induction a using Fin.lastCases with
    | last => exact le_rfl
    | cast a =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact (g a).2
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
    | cast a =>
      simpa using hg (Fin.castSucc_le_castSucc_iff.1 hab)

/-- The multichains `t₁ ≤ ⋯ ≤ t_{k+1}` with last element `t` are the multichains of length `k`
of `[0̂,t]`. -/
theorem numMultichains_succ_eq_sum_Iic [Fintype α] [DecidableLE α] (k : ℕ) :
    numMultichains α (k + 1) = ∑ t : α, numMultichains (Set.Iic t) k := by
  classical
  simp_rw [numMultichains_eq_natCard]
  rw [← Nat.card_sigma]
  refine Nat.card_congr ((Equiv.sigmaFiberEquiv
    fun f : {f : Fin (k + 1) → α // Monotone f} => f.1 (Fin.last k)).symm.trans
    (Equiv.sigmaCongrRight fun t => ?_))
  exact
    { toFun := fun f => ⟨fun i => ⟨f.1.1 i.castSucc, (f.1.2 (Fin.le_last i.castSucc)).trans_eq f.2⟩,
          fun i j h => f.1.2 (Fin.castSucc_le_castSucc_iff.2 h)⟩
      invFun := fun g => ⟨⟨Fin.snoc (α := fun _ => α) (fun i => (g.1 i : α)) t,
        monotone_snoc_coe g.1 g.2⟩, by simp⟩
      left_inv := fun f => by
        obtain ⟨⟨f, hf⟩, rfl⟩ := f
        ext i
        induction i using Fin.lastCases <;> simp
      right_inv := fun g => by
        ext i
        simp }

/-- If `[0̂,t] ≅ B_k`, then `k` is the rank of `t`. -/
theorem posetRank_eq_of_orderIso_finset {t : α} {k : ℕ} (e : Set.Iic t ≃o Finset (Fin k)) :
    posetRank t = k := by
  have h1 : posetRank t = posetRank (⊤ : Set.Iic t) := by
    rw [posetRank, posetRank]
    congr 1
    exact_mod_cast (Order.height_eq_krullDim_Iic t).trans Order.height_top_eq_krullDim.symm
  rw [h1, ← posetRank_orderIso e, e.map_top, Finset.top_eq_univ, posetRank_finset, card_univ,
    Fintype.card_fin]

/-- In a simplicial poset, `[0̂,t] ≅ B_i` exactly when `i` is the rank of `t`. -/
theorem IsSimplicial.nonempty_orderIso_finset_iff [OrderBot α] (hP : IsSimplicial α) (t : α)
    (i : ℕ) : Nonempty (Set.Iic t ≃o Finset (Fin i)) ↔ posetRank t = i := by
  refine ⟨fun ⟨e⟩ => posetRank_eq_of_orderIso_finset e, fun h => ?_⟩
  obtain ⟨k, ⟨e⟩⟩ := hP t
  rw [← h, posetRank_eq_of_orderIso_finset e]
  exact ⟨e⟩

/-- In a simplicial poset, the rank of an element is less than the number of elements. -/
theorem IsSimplicial.posetRank_lt_card [Fintype α] [OrderBot α] (hP : IsSimplicial α) (t : α) :
    posetRank t < Fintype.card α := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := hP t
  rw [posetRank_eq_of_orderIso_finset e]
  calc k < 2 ^ k := Nat.lt_two_pow_self
    _ = Fintype.card (Set.Iic t) := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_finset, Fintype.card_fin]
    _ ≤ Fintype.card α := Fintype.card_subtype_le _

/-- In a simplicial poset, `W_i` is the number of elements of rank `i`. -/
theorem IsSimplicial.numBooleanBelow_eq [Fintype α] [OrderBot α] (hP : IsSimplicial α) (i : ℕ) :
    numBooleanBelow α i = #{t : α | posetRank t = i} := by
  classical
  rw [numBooleanBelow]
  congr 1
  exact filter_congr fun t _ => hP.nonempty_orderIso_finset_iff t i

/-- The zeta polynomial of a simplicial poset is `Z(P,X) = ∑_{t ∈ P} (X-1)^{ρ(t)}`. -/
theorem IsSimplicial.zetaPolynomial_eq_sum [Fintype α] [OrderBot α] (hP : IsSimplicial α) :
    zetaPolynomial α = ∑ t : α, (X - 1 : ℚ[X]) ^ posetRank t := by
  classical
  have key (m : ℕ) : (zetaPolynomial α).eval ((m + 3 : ℕ) : ℚ) =
      (∑ t : α, (X - 1 : ℚ[X]) ^ posetRank t).eval ((m + 3 : ℕ) : ℚ) := by
    rw [eval_zetaPolynomial α (m + 3) (by omega), show m + 3 - 1 = m + 1 + 1 by omega,
      numMultichains_succ_eq_sum_Iic, eval_finsetSum]
    push_cast
    refine sum_congr rfl fun t _ => ?_
    obtain ⟨e⟩ := (hP.nonempty_orderIso_finset_iff t (posetRank t)).2 rfl
    rw [numMultichains_congr e, show m + 1 = m + 2 - 1 by omega,
      ← eval_zetaPolynomial (Finset (Fin (posetRank t))) (m + 2) (by omega),
      zetaPolynomial_finset]
    simp only [eval_pow, eval_X, eval_sub, eval_one]
    push_cast
    ring
  exact eq_of_infinite_eval_eq _ _ <|
    Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + 3 : ℕ) : ℚ))
      (fun a b h => by simpa using h) key

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial IncidenceAlgebra

/-! ### The zeta polynomial (Propositions 3.16.1, 3.16.2) -/

section Zeta

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- On an Eulerian poset, `μ^m(a,b) = (-1)^{ρ(b) - ρ(a)} ζ^m(a,b)`. -/
theorem IsEulerian.mu_pow_apply [DecidableEq α] [DecidableLE α] [LocallyFiniteOrder α]
    [BoundedOrder α] (hP : IsEulerian α) (m : ℕ) (a b : α) :
    (mu ℤ ^ m : IncidenceAlgebra ℤ α) a b =
      (-1) ^ (posetRank b - posetRank a) * (zeta ℤ ^ m : IncidenceAlgebra ℤ α) a b := by
  obtain ⟨⟨n, hn⟩, hmu⟩ := hP
  have hg : IsGraded α := (isGradedOfRank_iff.1 hn).2.1
  have hmono := hg.posetRank_strictMono.monotone
  induction m generalizing a with
  | zero =>
    rw [pow_zero, pow_zero, one_apply]
    split_ifs with h
    · subst h
      simp
    · simp
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply, mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_Icc] at hc
    rw [ih c, hmu a c hc.1, intervalLength_eq_posetRank_sub hg hc.1, zeta_apply, if_pos hc.1]
    have h1 := hmono hc.1
    have h2 := hmono hc.2
    rw [show posetRank b - posetRank a = (posetRank c - posetRank a) + (posetRank b - posetRank c)
      by omega, pow_add]
    ring

/-- **Proposition 3.16.1.** If `P` is Eulerian of rank `n`, then `Z(P,-m) = (-1)^n Z(P,m)`;
as polynomials, `Z(P,-X) = (-1)^n Z(P,X)`. -/
@[enumerative_combinatorics "prop_3_16_1"]
theorem zetaPolynomial_comp_neg_X [DecidableEq α] [LocallyFiniteOrder α] [BoundedOrder α] {n : ℕ}
    (hP : IsEulerian α) (hn : IsGradedOfRank α n) :
    (zetaPolynomial α).comp (-X) = (-1) ^ n * zetaPolynomial α := by
  classical
  have htop : posetRank (⊤ : α) = n := (isGradedOfRank_iff.1 hn).2.2 ⊤ isMax_top
  have hbot : posetRank (⊥ : α) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ)))
  rintro _ ⟨m, rfl⟩
  have e1 := eval_zetaPolynomial_eq_zetaUnit_zpow α (-(m : ℤ))
  have e2 := eval_zetaPolynomial_eq_zetaUnit_zpow α (m : ℤ)
  push_cast at e1 e2
  have hinv : ((zetaUnit α)⁻¹ : (IncidenceAlgebra ℤ α)ˣ).val = mu ℤ := rfl
  have hval : (zetaUnit α).val = zeta ℤ := rfl
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hinv] at e1
  rw [zpow_natCast, Units.val_pow_eq_pow_val, hval] at e2
  simp only [Set.mem_ofPred_eq, eval_comp, eval_neg, eval_X, eval_mul, eval_pow, eval_one]
  rw [e1, e2, IsEulerian.mu_pow_apply hP m ⊥ ⊤, htop, hbot, Nat.sub_zero]
  push_cast
  ring

/-- **Proposition 3.16.2.** If the finite poset `P` with `0̂` is simplicial, then
`Z(P,m) = ∑_{i ≥ 0} W_i (m-1)^i` with `W_i = #{t ∈ P : [0̂,t] ≅ B_i}`, as polynomials. -/
@[enumerative_combinatorics "prop_3_16_2a"]
theorem zetaPolynomial_eq_sum_numBooleanBelow [OrderBot α] (hP : IsSimplicial α) :
    zetaPolynomial α =
      ∑ i ∈ range (Fintype.card α + 1), (numBooleanBelow α i : ℚ[X]) * (X - 1) ^ i := by
  classical
  rw [hP.zetaPolynomial_eq_sum, ← sum_fiberwise_of_maps_to (s := univ)
    (t := range (Fintype.card α + 1)) (g := posetRank)
    fun t _ => mem_range.2 (Nat.lt_succ_of_lt (hP.posetRank_lt_card t))]
  refine sum_congr rfl fun i _ => ?_
  rw [hP.numBooleanBelow_eq, sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2],
    sum_const, nsmul_eq_mul]

/-- **Proposition 3.16.2**, "in particular". If the finite poset `P` with `0̂` is simplicial,
then `Z(P,q+1)` is the rank-generating function `∑_{t ∈ P} q^{ρ(t)}` of `P`. The book also
assumes `P` graded; with `ρ(t)` the height of `t` (which is `i` when `[0̂,t] ≅ B_i`) this is not
needed. -/
@[enumerative_combinatorics "prop_3_16_2b"]
theorem zetaPolynomial_comp_X_add_one [OrderBot α] (hP : IsSimplicial α) :
    (zetaPolynomial α).comp (X + 1) = rankGenFun ℚ α := by
  simp [hP.zetaPolynomial_eq_sum, rankGenFun, Polynomial.sum_comp]

end Zeta

/-! ### Möbius functions of subposets (Lemmas 3.16.3, 3.16.4, Proposition 3.16.5) -/

section Subposet

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [LocallyFiniteOrder α]
  [BoundedOrder α]

omit [Fintype α] in
/-- **Lemma 3.16.3.** Let `P` be a finite poset with `0̂` and `1̂`, and `t ∈ P - {0̂, 1̂}`. Then
`μ_{P-t}(0̂,1̂) = μ_P(0̂,1̂) - μ_P(0̂,t) μ_P(t,1̂)`. -/
@[enumerative_combinatorics "lem_3_16_3"]
theorem mu_ne_eq_sub (t : α) (h0 : t ≠ ⊥) (h1 : t ≠ ⊤) :
    mu ℤ (⟨⊥, h0.symm⟩ : {x : α // x ≠ t}) ⟨⊤, h1.symm⟩ =
      mu ℤ (⊥ : α) ⊤ - mu ℤ (⊥ : α) t * mu ℤ t (⊤ : α) := by
  classical
  let G : α → ℤ := fun x =>
    if x = t then mu ℤ (⊥ : α) t else mu ℤ (⊥ : α) x - mu ℤ (⊥ : α) t * mu ℤ t x
  have hG : ∀ x, G x + ∑ r ∈ Ico ⊥ x with ¬ r ≠ t, G r * mu ℤ r x = mu ℤ ⊥ x := by
    intro x
    have hf : (Ico ⊥ x).filter (fun r => ¬ r ≠ t) = if t < x then {t} else ∅ := by
      ext r
      split_ifs with htx <;> simp only [mem_filter, mem_Ico, bot_le, true_and, not_not,
        mem_singleton, notMem_empty, iff_false, not_and] <;>
        [exact ⟨fun h => h.2, fun h => ⟨h ▸ htx, h⟩⟩; exact fun h hr => htx (hr ▸ h)]
    rw [hf]
    by_cases hxt : x = t
    · subst hxt
      simp [G]
    · split_ifs with htx
      · simp [G, hxt]
      · have : ¬ t ≤ x := fun h => htx (lt_of_le_of_ne h (Ne.symm hxt))
        simp [G, hxt, mu_eq_zero_of_not_le this]
  exact (mu_subtype_bot_eq_of_add_sum (· ≠ t) h0.symm G hG ⊤ h1.symm).trans (by simp [G, h1.symm])

open Classical in
/-- **Lemma 3.16.4.** Let `P` be a finite poset with `0̂ ≠ 1̂`, and `Q` a subposet containing
`0̂` and `1̂`. Then `μ_Q(0̂,1̂) = ∑ (-1)^k μ_P(0̂,t_1) μ_P(t_1,t_2) ⋯ μ_P(t_k,1̂)`, summed over the
chains `0̂ < t_1 < ⋯ < t_k < 1̂` of `P` with every `t_i ∉ Q` (the chain `0̂ < 1̂` contributes
`μ_P(0̂,1̂)`). A chain is `c : Fin (k + 2) → α`, strictly monotone, from `⊥` to `⊤`; `k` runs up
to `#P`, beyond which there are no chains. The hypothesis `0̂ ≠ 1̂` (implicit in the book) is
needed: for a one-point `P` the left side is `1` and there is no chain. -/
@[enumerative_combinatorics "lem_3_16_4"]
theorem mu_subposet_eq_sum_chains (hbt : (⊥ : α) ≠ ⊤) (Q : Finset α) (hb : ⊥ ∈ Q) (ht : ⊤ ∈ Q) :
    mu ℤ (⟨⊥, hb⟩ : Q) ⟨⊤, ht⟩ =
      ∑ k ∈ range (Fintype.card α),
        ∑ c ∈ {c : Fin (k + 2) → α | StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last (k + 1)) = ⊤ ∧
            ∀ i : Fin k, c i.succ.castSucc ∉ Q},
          (-1) ^ k * ∏ i : Fin (k + 1), mu ℤ (c i.castSucc) (c i.succ) :=
  mu_finset_bot_eq_sum_chains Q hb ht hbt.symm

/-- Along a chain `0̂ = c_0 < ⋯ < c_{k+1} = 1̂` of an Eulerian poset of rank `n`, the product
`∏ μ(c_i, c_{i+1})` is `(-1)^n`. -/
theorem IsEulerian.prod_mu_chain_eq_neg_one_pow {n : ℕ} (hP : IsEulerian α)
    (hn : IsGradedOfRank α n) {k : ℕ} {c : Fin (k + 2) → α} (hc : StrictMono c) (h0 : c 0 = ⊥)
    (hl : c (Fin.last (k + 1)) = ⊤) :
    ∏ i : Fin (k + 1), mu ℤ (c i.castSucc) (c i.succ) = (-1) ^ n := by
  obtain ⟨-, hg, hmax⟩ := isGradedOfRank_iff.1 hn
  have hle : ∀ i : Fin (k + 1), c i.castSucc ≤ c i.succ := fun i => (hc Fin.castSucc_lt_succ).le
  rw [prod_congr rfl fun i _ => by
    rw [hP.2 _ _ (hle i), intervalLength_eq_posetRank_sub hg (hle i)],
    prod_neg_one_pow_posetRank_sub hg c hc.monotone, hl, h0, hmax ⊤ isMax_top,
    posetRank_eq_zero_of_isMin (isMin_bot : IsMin (⊥ : α)), Nat.sub_zero]

/-- **Proposition 3.16.5.** Let `P` be Eulerian of rank `n`, `Q` a subposet of `P` containing
`0̂` and `1̂`, and `Q̄ = (P - Q) ∪ {0̂, 1̂}`. Then `μ_Q(0̂,1̂) = (-1)^{n-1} μ_{Q̄}(0̂,1̂)`. The
exponent is `n - 1` in `ℕ`, so for `n = 0` (`P = Q = Q̄` a point) both sides are `1`; the book's
`(-1)^{-1} = -1` would be false there. -/
@[enumerative_combinatorics "prop_3_16_5"]
theorem mu_subposet_eq_neg_one_pow_mul_mu_compl {n : ℕ} (hP : IsEulerian α)
    (hn : IsGradedOfRank α n) (Q : Finset α) (hb : ⊥ ∈ Q) (ht : ⊤ ∈ Q) :
    mu ℤ (⟨⊥, hb⟩ : Q) ⟨⊤, ht⟩ =
      (-1) ^ (n - 1) *
        mu ℤ (⟨⊥, mem_union_right _ (mem_insert_self _ _)⟩ : ↥((univ \ Q) ∪ {⊥, ⊤}))
          ⟨⊤, mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))⟩ := by
  classical
  obtain ⟨-, hg, hmax⟩ := isGradedOfRank_iff.1 hn
  have hρt : posetRank (⊤ : α) = n := hmax ⊤ isMax_top
  have hρb : posetRank (⊥ : α) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hbt : (⊥ : α) = ⊤ := by
      by_contra h
      have := hg.posetRank_strictMono (bot_lt_iff_ne_bot.2 (Ne.symm h))
      omega
    rw [mu_apply, if_pos (Subtype.ext hbt), mu_apply, if_pos (Subtype.ext hbt)]
    simp
  have hbt : (⊥ : α) ≠ ⊤ := fun h => by rw [← h, hρb] at hρt; omega
  have hle : (⟨⊥, by simp⟩ : ↥((univ \ Q) ∪ {⊥, ⊤})) ≤ ⟨⊤, by simp⟩ :=
    (bot_le : (⊥ : α) ≤ ⊤)
  have hne : (⟨⊥, by simp⟩ : ↥((univ \ Q) ∪ {⊥, ⊤})) ≠ ⟨⊤, by simp⟩ :=
    fun h => hbt (congrArg Subtype.val h)
  rw [mu_finset_bot_eq_sum_chains Q hb ht hbt.symm, mu_eq_sum_chainCount _ _ hle]
  rw [sum_congr rfl fun k _ => sum_congr rfl fun c hc => by
    rw [IsEulerian.prod_mu_chain_eq_neg_one_pow hP hn (mem_filter.1 hc).2.1
      (mem_filter.1 hc).2.2.1 (mem_filter.1 hc).2.2.2.1]]
  simp only [sum_const, nsmul_eq_mul, ← chainCount_compl_eq_card Q]
  have hcc0 : ((chainCount (⟨⊥, by simp⟩ : ↥((univ \ Q) ∪ {⊥, ⊤})) ⟨⊤, by simp⟩ 0 : ℕ) : ℤ)
      = 0 := by
    rw [← zeta_sub_one_pow_apply (𝕜 := ℤ), pow_zero, one_apply, if_neg hne]
  have hccN : ∀ i, #(Icc (⟨⊥, by simp⟩ : ↥((univ \ Q) ∪ {⊥, ⊤})) ⟨⊤, by simp⟩) ≤ i →
      ((chainCount (⟨⊥, by simp⟩ : ↥((univ \ Q) ∪ {⊥, ⊤})) ⟨⊤, by simp⟩ i : ℕ) : ℤ) = 0 :=
    fun i hi => by rw [← zeta_sub_one_pow_apply (𝕜 := ℤ), zeta_sub_one_pow_apply_eq_zero hi]
  set N := #(Icc (⟨⊥, by simp⟩ : ↥((univ \ Q) ∪ {⊥, ⊤})) ⟨⊤, by simp⟩)
  set K := Fintype.card α
  set cc : ℕ → ℤ := fun i =>
    ((chainCount (⟨⊥, by simp⟩ : ↥((univ \ Q) ∪ {⊥, ⊤})) ⟨⊤, by simp⟩ i : ℕ) : ℤ) with hcc
  have hNK : N ≤ K + 1 :=
    ((card_le_univ _).trans (Fintype.card_le_of_injective _ Subtype.val_injective)).trans
      K.le_succ
  have hext : ∑ i ∈ range N, (-1) ^ i * cc i = ∑ i ∈ range (K + 1), (-1) ^ i * cc i :=
    sum_subset (range_subset_range.2 hNK) fun i _ hi => by
      rw [show cc i = 0 from hccN i (by simpa using hi), mul_zero]
  rw [hext, sum_range_succ', show cc 0 = 0 from hcc0, mul_zero, add_zero, mul_sum]
  simp only [hcc]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine sum_congr rfl fun k _ => ?_
  simp only [Nat.add_sub_cancel]
  ring

omit [Fintype α] [DecidableEq α] [LocallyFiniteOrder α] in
/-- In a finite graded poset of rank `n`, an element other than `0̂, 1̂` has rank in `[n-1]`. -/
theorem posetRank_mem_Icc_of_ne_bot_of_ne_top [Finite α] {n : ℕ} (hn : IsGradedOfRank α n)
    {x : α} (h0 : x ≠ ⊥) (h1 : x ≠ ⊤) : posetRank x ∈ Icc 1 (n - 1) := by
  obtain ⟨-, hg, hmax⟩ := isGradedOfRank_iff.1 hn
  have := hg.posetRank_strictMono (bot_lt_iff_ne_bot.2 h0)
  have := hg.posetRank_strictMono (lt_top_iff_ne_top.2 h1)
  have := hmax ⊤ isMax_top
  rw [mem_Icc]
  omega

/-- **Corollary 3.16.6.** Let `P` be Eulerian of rank `n`, `S ⊆ [n-1]` and
`S̄ = [n-1] - S`. Then `β_P(S) = β_P(S̄)`. -/
@[enumerative_combinatorics "cor_3_16_6"]
theorem flagH_sdiff_eq {n : ℕ} (hP : IsEulerian α) (hn : IsGradedOfRank α n) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 (n - 1)) :
    flagH α (Icc 1 (n - 1) \ S) = flagH α S := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · obtain rfl : S = ∅ := subset_empty.1 (by simpa using hS)
    simp
  have hρt : posetRank (⊤ : α) = n := (isGradedOfRank_iff.1 hn).2.2 ⊤ isMax_top
  have hρb : posetRank (⊥ : α) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  have hbt : (⊥ : α) ≠ ⊤ := fun h => by rw [← h, hρb] at hρt; omega
  have hmemR : ∀ (T : Finset ℕ) (x : α), x ∈ rankSelected α T ↔ posetRank x ∈ T := fun T x => by
    simp [rankSelected]
  have hR : ∀ T ⊆ Icc 1 (n - 1), ⊥ ∉ rankSelected α T ∧ ⊤ ∉ rankSelected α T := by
    refine fun T hT => ⟨fun h => ?_, fun h => ?_⟩ <;>
      have := mem_Icc.1 (hT ((hmemR T _).1 h)) <;> omega
  have hsub : ∀ T ⊆ Icc 1 (n - 1), T ⊆ range (n + 1) := fun T hT x hx =>
    mem_range.2 (by have := mem_Icc.1 (hT hx); omega)
  have hS' : Icc 1 (n - 1) \ S ⊆ Icc 1 (n - 1) := sdiff_subset
  set Q : Finset α := rankSelected α S ∪ {⊥, ⊤} with hQdef
  have hQ : ∀ x, x ∈ Q ↔ x ∈ rankSelected α S ∨ x = ⊥ ∨ x = ⊤ := fun x => by
    simp only [hQdef, mem_union, mem_insert, mem_singleton]
  have hQc : ∀ x, x ∈ (univ \ Q) ∪ {⊥, ⊤} ↔
      x ∈ rankSelected α (Icc 1 (n - 1) \ S) ∨ x = ⊥ ∨ x = ⊤ := fun x => by
    by_cases h0 : x = ⊥
    · simp [h0]
    by_cases h1 : x = ⊤
    · simp [h1]
    have := posetRank_mem_Icc_of_ne_bot_of_ne_top hn h0 h1
    simp only [mem_union, mem_sdiff, mem_univ, true_and, hQ, hmemR, mem_insert, mem_singleton,
      h0, h1, or_false]
    tauto
  have hbQ : ⊥ ∈ Q := (hQ ⊥).2 (Or.inr (Or.inl rfl))
  have htQ : ⊤ ∈ Q := (hQ ⊤).2 (Or.inr (Or.inr rfl))
  rw [flagH_eq_neg_one_pow_mul_mu α hn (hsub _ hS'), flagH_eq_neg_one_pow_mul_mu α hn (hsub _ hS),
    mu_hat_bot_top_eq_mu_finset _ _ hbt (hR _ hS').1 (hR _ hS').2 hQc
      ((hQc ⊥).2 (Or.inr (Or.inl rfl))) ((hQc ⊤).2 (Or.inr (Or.inr rfl))),
    mu_hat_bot_top_eq_mu_finset _ _ hbt (hR _ hS).1 (hR _ hS).2 hQ hbQ htQ,
    mu_subposet_eq_neg_one_pow_mul_mu_compl hP hn Q hbQ htQ]
  have hSle : #S ≤ n - 1 := by simpa using card_le_card hS
  obtain ⟨d, hd⟩ : ∃ d, n - 1 = #S + d := ⟨n - 1 - #S, by omega⟩
  have key : (-1 : ℤ) ^ (n - 1 - #S) = (-1) ^ #S * (-1) ^ (n - 1) := by
    rw [hd, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]
    simp
  rw [card_sdiff_of_subset hS, Nat.card_Icc, Nat.add_sub_cancel, key]
  ring

/-- Every interval `[s,t]` (`s ≤ t`) of an Eulerian poset is Eulerian (used on p. 357,
"`P̃` is Eulerian", and on p. 360). -/
@[enumerative_combinatorics "lem_3_16_p357_interval_eulerian"]
theorem IsEulerian.Icc [DecidableLE α] (hP : IsEulerian α) {s t : α} (hst : s ≤ t) :
    haveI : Fact (s ≤ t) := ⟨hst⟩
    IsEulerian (Set.Icc s t) := by
  have : Fact (s ≤ t) := ⟨hst⟩
  obtain ⟨⟨n, hn⟩, hmu⟩ := hP
  have hg : IsGraded α := (isGradedOfRank_iff.1 hn).2.1
  have hmono := hg.posetRank_strictMono.monotone
  have hcov : ∀ x y : Set.Icc s t, x ⋖ y → (x : α) ⋖ y := fun x y h =>
    ⟨h.1, fun c h1 h2 => h.2 (c := ⟨c, x.2.1.trans h1.le, h2.le.trans y.2.2⟩) h1 h2⟩
  obtain ⟨hgr, hrk⟩ := isGradedOfRank_of_rankFn (α := Set.Icc s t)
    (n := posetRank t - posetRank s) (fun x => posetRank (x : α) - posetRank s)
    (fun x hx => by rw [hx.eq_bot]; simp)
    (fun x y h => by
      have h1 := hg.posetRank_covBy (hcov x y h)
      have h2 := hmono x.2.1
      omega)
    (fun x hx => by rw [hx.eq_top]; rfl)
  refine ⟨⟨_, hgr⟩, fun x y hxy => ?_⟩
  have hgI : IsGraded (Set.Icc s t) := (isGradedOfRank_iff.1 hgr).2.1
  have hxy' : (x : α) ≤ y := hxy
  rw [mu_Icc_subtype, hmu _ _ hxy', intervalLength_eq_posetRank_sub hgI hxy,
    intervalLength_eq_posetRank_sub hg hxy', hrk, hrk]
  have h1 := hmono x.2.1
  have h2 := hmono hxy'
  congr 1
  omega

end Subposet

/-! ### The toric `h`- and `g`-polynomials (Theorem 3.16.9) -/

section Toric

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [LocallyFiniteOrder α]

/-- The claim inside (3.75) (p. 355), for every interval `[0̂,t]`: if `ρ(t) = n + 1 > 0`, then
the toric `h`-polynomial `f([0̂,t],x)` has degree `n`; it is moreover monic (only `s = 0̂`
contributes `x^n`). Neither gradedness nor the Eulerian property is needed: `ρ(s) ≥ 1` for
`s ≠ 0̂` and `ρ(s) ≤ n` for `s < t` hold in every finite poset, and
`deg g(s) ≤ ⌊(ρ(s)-1)/2⌋ < ρ(s)` holds by (3.75). -/
@[enumerative_combinatorics "lem_3_16_p355_toric_h_degree"]
theorem toricF_monic_natDegree [OrderBot α] {t : α} {n : ℕ} (hn : posetRank t = n + 1) :
    (toricF α t).Monic ∧ (toricF α t).natDegree = n := by
  have ht : t ≠ ⊥ := by
    rintro rfl
    simp at hn
  rw [toricF_of_ne_bot ht, ← add_sum_erase _ _ (mem_Iio.2 (bot_lt_iff_ne_bot.2 ht))]
  simp only [toricG_bot, posetRank_bot, one_mul, hn, Nat.add_sub_cancel, Nat.sub_zero]
  have hlt : degree (∑ s ∈ (Iio t).erase ⊥, toricG α s * (X - 1) ^ (n - posetRank s)) <
      degree ((X - 1 : ℤ[X]) ^ n) := by
    rw [degree_eq_natDegree (monic_X_sub_one_pow n).ne_zero, natDegree_X_sub_one_pow]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 ?_)
    intro s hs
    obtain ⟨hs0, hst⟩ := mem_erase.1 hs
    have h1 := posetRank_pos_of_ne_bot hs0
    have h2 : posetRank s < n + 1 := hn ▸ posetRank_strictMono_of_finite (mem_Iio.1 hst)
    have h3 := natDegree_toricG_le s
    exact degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.2 (natDegree_mul_le.trans_lt (by rw [natDegree_X_sub_one_pow]; omega)))
  exact ⟨(monic_X_sub_one_pow n).add_of_left hlt,
    by rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_sub_one_pow]⟩

/-- Equation (3.78) (p. 357): if `P` is Eulerian, then for every `t ∈ P`,
`g([0̂,t]) = ∑_{s ≤ t} F(s) (-y)^{ℓ(s,t)}` with `y = x - 1`, `F(s) = g([0̂,s]) + y f([0̂,s])`
for `s ≠ 0̂` and `F(0̂) = 1` (the convention under which the book's Möbius inversion is valid;
`g(0̂) + y f(0̂) = x`). The factors `y^{-ρ}` of the book are cleared, so this is an identity in
`ℤ[x]`. -/
@[enumerative_combinatorics "lem_3_16_p357_toric_moebius"]
theorem toricG_eq_sum_Iic [BoundedOrder α] (hP : IsEulerian α) (t : α) :
    toricG α t =
      ∑ s ∈ Iic t, (if s = ⊥ then 1 else toricG α s + (X - 1) * toricF α s) *
        (-(X - 1)) ^ intervalLength s t := by
  obtain ⟨n, hn⟩ := hP.1
  have hg : IsGraded α := (isGradedOfRank_iff.1 hn).2.1
  have hmono := hg.posetRank_strictMono.monotone
  calc toricG α t = ∑ u ∈ Iic t, toricG α u * (X - 1) ^ (posetRank t - posetRank u) *
        ((∑ s ∈ Icc u t, mu ℤ s t : ℤ) : ℤ[X]) := by
        rw [sum_eq_single t]
        · simp
        · intro u _ hut
          rw [sum_Icc_mu_left, if_neg hut]
          simp
        · intro h
          exact absurd (mem_Iic.2 le_rfl) h
    _ = ∑ u ∈ Iic t, ∑ s ∈ Icc u t, toricG α u * (X - 1) ^ (posetRank s - posetRank u) *
        (-(X - 1)) ^ intervalLength s t := by
        refine sum_congr rfl fun u _ => ?_
        rw [Int.cast_sum, mul_sum]
        refine sum_congr rfl fun s hs => ?_
        obtain ⟨hus, hst⟩ := mem_Icc.1 hs
        have h1 := hmono hus
        have h2 := hmono hst
        rw [hP.2 s t hst, intervalLength_eq_posetRank_sub hg hst, neg_pow (X - 1 : ℤ[X]),
          show posetRank t - posetRank u = (posetRank s - posetRank u) +
            (posetRank t - posetRank s) by omega, pow_add]
        push_cast
        ring
    _ = ∑ s ∈ Iic t, ∑ u ∈ Iic s, toricG α u * (X - 1) ^ (posetRank s - posetRank u) *
        (-(X - 1)) ^ intervalLength s t := by
        refine sum_comm' fun u s => ?_
        simp only [mem_Iic, mem_Icc]
        exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h.1.trans h.2, h.1, h.2⟩⟩
    _ = _ := by
        refine sum_congr rfl fun s _ => ?_
        rw [ite_toricG_add_mul_toricF_eq_sum, sum_mul]

/-- Equation (3.79) (p. 358): if `ρ([0̂,t]) = r + 1` and the toric `h`-polynomial
`f([0̂,t]) = a_0 + a_1 x + ⋯ + a_r x^r` is symmetric (`a_i = a_{r-i}`), then
`g([0̂,t]) + (x - 1) f([0̂,t]) = x^{ρ(t)} g([0̂,t], 1/x)`. -/
@[enumerative_combinatorics "lem_3_16_p358_toric_reflect"]
theorem toricG_add_mul_toricF_eq_reflect [OrderBot α] {t : α} {r : ℕ}
    (ht : posetRank t = r + 1)
    (hsymm : ∀ i ≤ r, (toricF α t).coeff i = (toricF α t).coeff (r - i)) :
    toricG α t + (X - 1) * toricF α t = (toricG α t).reflect (r + 1) := by
  have ht0 : t ≠ ⊥ := by
    rintro rfl
    simp at ht
  have hdeg := (toricF_monic_natDegree ht).2
  set f := toricF α t
  have hz : ∀ i, r < i → f.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (hdeg ▸ hi)
  have hc0 : ((1 - X) * f).coeff 0 = f.coeff 0 := by simp [sub_mul]
  have hc : ∀ j, 0 < j → ((1 - X) * f).coeff j = f.coeff j - f.coeff (j - 1) := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hj
    simp [sub_mul, coeff_X_mul]
  have hL : ∀ j, ((X - 1) * f).coeff j = -((1 - X) * f).coeff j := by
    intro j
    rw [← coeff_neg]
    congr 1
    ring
  ext j
  rw [coeff_add, hL, coeff_reflect, coeff_toricG _ _ ht0, ht, Nat.add_sub_cancel]
  by_cases hj : j ≤ r + 1
  · rw [revAt_le hj, coeff_toricG _ _ ht0, ht, Nat.add_sub_cancel]
    by_cases hjs : j ≤ r / 2
    · rw [if_pos hjs, if_neg (by omega)]
      ring
    rw [if_neg hjs, hc j (by omega), zero_add]
    by_cases hjr : r + 1 - j ≤ r / 2
    · rw [if_pos hjr]
      by_cases hjr' : j = r + 1
      · subst hjr'
        rw [Nat.sub_self, hc0, hz (r + 1) (by omega), Nat.add_sub_cancel, hsymm 0 (by omega),
          Nat.sub_zero]
        ring
      rw [hc _ (by omega), hsymm j (by omega), hsymm (j - 1) (by omega),
        show r - (j - 1) = r + 1 - j by omega, show r + 1 - j - 1 = r - j by omega]
      ring
    · rw [if_neg hjr, hsymm (j - 1) (by omega), show r - (j - 1) = j by omega]
      ring
  · rw [revAt_eq_self_of_lt (by omega), coeff_toricG _ _ ht0, ht,
      Nat.add_sub_cancel, if_neg (by omega), hc j (by omega), hz j (by omega),
      hz (j - 1) (by omega)]
    simp

/-- The step from (3.79) to the induction in Theorem 3.16.9: if `s ≠ 0̂` and `f([0̂,s])` is
symmetric, then `g([0̂,s]) + (x - 1) f([0̂,s]) = x^{ρ(s)} g([0̂,s], 1/x)`. -/
theorem toricG_add_mul_toricF_eq_reflect_of_reflect [OrderBot α] {s : α} (hs : s ≠ ⊥)
    (h : (toricF α s).reflect (posetRank s - 1) = toricF α s) :
    toricG α s + (X - 1) * toricF α s = (toricG α s).reflect (posetRank s) := by
  have h1 := posetRank_pos_of_ne_bot hs
  have hsymm : ∀ i ≤ posetRank s - 1,
      (toricF α s).coeff i = (toricF α s).coeff (posetRank s - 1 - i) := by
    intro i hi
    conv_lhs => rw [← h]
    rw [coeff_reflect, revAt_le hi]
  have := toricG_add_mul_toricF_eq_reflect (t := s) (r := posetRank s - 1) (by omega) hsymm
  rwa [Nat.sub_add_cancel h1] at this

/-- The symmetry `(†)` of the proof of Theorem 3.16.9: if `P` is Eulerian, then for every
`t ≠ 0̂`, `f([0̂,t],x) = x^{ρ(t)-1} f([0̂,t],1/x)`. -/
theorem toricF_reflect_of_ne_bot [BoundedOrder α] (hP : IsEulerian α) {t : α} (ht : t ≠ ⊥) :
    (toricF α t).reflect (posetRank t - 1) = toricF α t := by
  obtain ⟨n, hn⟩ := hP.1
  have hg : IsGraded α := (isGradedOfRank_iff.1 hn).2.1
  have hmono := hg.posetRank_strictMono
  have hX : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  revert ht
  induction t using WellFoundedLT.induction with
  | _ t ih =>
  intro ht
  obtain ⟨N, hN⟩ : ∃ N, posetRank t = N + 1 :=
    ⟨posetRank t - 1, by have := posetRank_pos_of_ne_bot ht; omega⟩
  have hG : ∀ s ∈ Iio t, (if s = ⊥ then 1 else toricG α s + (X - 1) * toricF α s) =
      (toricG α s).reflect (posetRank s) := by
    intro s hs
    by_cases hs0 : s = ⊥
    · subst hs0
      simp
    rw [if_neg hs0, toricG_add_mul_toricF_eq_reflect_of_reflect hs0 (ih s (mem_Iio.1 hs) hs0)]
  have hR : (toricF α t).reflect N =
      ∑ s ∈ Iio t, (toricG α s).reflect (posetRank s) * (-(X - 1)) ^ (N - posetRank s) := by
    rw [toricF_of_ne_bot ht, reflect_finset_sum, hN, Nat.add_sub_cancel]
    refine sum_congr rfl fun s hs => ?_
    have hs' : posetRank s ≤ N := by have := hmono (mem_Iio.1 hs); omega
    have hgs : (toricG α s).natDegree ≤ posetRank s := (natDegree_toricG_le s).trans (by omega)
    rw [← reflect_X_sub_one_pow, ← reflect_mul _ _ hgs (natDegree_X_sub_one_pow _).le,
      Nat.add_sub_cancel' hs']
  have h78 := toricG_eq_sum_Iic hP t
  rw [← Iio_insert, sum_insert notMem_Iio_self, if_neg ht,
    intervalLength_eq_posetRank_sub hg le_rfl, Nat.sub_self, pow_zero, mul_one] at h78
  have hsum : ∑ s ∈ Iio t, (if s = ⊥ then 1 else toricG α s + (X - 1) * toricF α s) *
      (-(X - 1)) ^ intervalLength s t = -(X - 1) * (toricF α t).reflect N := by
    rw [hR, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have := hmono (mem_Iio.1 hs)
    rw [hG s hs, intervalLength_eq_posetRank_sub hg (mem_Iio.1 hs).le,
      show posetRank t - posetRank s = N - posetRank s + 1 by omega, pow_succ]
    ring
  rw [hsum] at h78
  have h0 : (X - 1) * (toricF α t - (toricF α t).reflect N) = 0 := by
    linear_combination -h78
  rw [hN, Nat.add_sub_cancel]
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hX)).symm

/-- **Theorem 3.16.9.** If `P` is Eulerian of rank `n + 1`, then its toric `h`-polynomial
satisfies `f(P,x) = x^n f(P,1/x)`; equivalently, writing `f(P,x) = ∑_{i=0}^n h_i x^{n-i}`,
`h_i = h_{n-i}`. -/
@[enumerative_combinatorics "thm_3_16_9"]
theorem toricF_top_reflect [BoundedOrder α] {n : ℕ} (hP : IsEulerian α)
    (hn : IsGradedOfRank α (n + 1)) :
    (toricF α ⊤).reflect n = toricF α ⊤ := by
  have hρ : posetRank (⊤ : α) = n + 1 := (isGradedOfRank_iff.1 hn).2.2 ⊤ isMax_top
  have hne : (⊤ : α) ≠ ⊥ := by
    intro h
    rw [h, posetRank_bot] at hρ
    omega
  simpa [hρ] using toricF_reflect_of_ne_bot hP hne

end Toric

end EnumerativeCombinatorics
