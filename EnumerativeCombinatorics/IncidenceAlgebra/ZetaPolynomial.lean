/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.Poset.LinearExtension
public import EnumerativeCombinatorics.Counting.FiniteDifference
public import EnumerativeCombinatorics.IncidenceAlgebra.Basic
public import EnumerativeCombinatorics.IncidenceAlgebra.OrderComplex

/-!
# Zeta polynomials and order polynomials

Results of Section 3.12 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 333-334: the
elementary properties of the zeta polynomial `Z(P, n)` (Proposition 3.12.1), the values of the
order polynomial `Ω_P(m)`, and the zeta polynomial `Z(B_d, n) = n ^ d` of the boolean algebra
(Example 3.12.2).

Throughout, `b_i = chainCount (⊥ : Hat α) ⊤ i` is the number of chains `t₁ < ⋯ < t_{i-1}` of `P`
(the chains `0̂ < t₁ < ⋯ < t_{i-1} < 1̂` of `P̂`).

The file first proves the counting results these rest on:

* order-preserving maps by the size of their image: the number of order-preserving maps `P → m`
  is `∑_s (m choose s) · #{surjective P → s}`, obtained from `ζ ^ m = (1 + (ζ - 1)) ^ m` in the
  incidence algebra of `J(P)`;
* evaluating the zeta polynomial: writing `ζ ^ k = ((ζ - 1) + 1) ^ k` in the incidence algebra of
  a finite poset `P` shows that the number of multichains `t₀ ≤ ⋯ ≤ t_k` of `P` is
  `∑_i (k choose i) c_i`, with `c_i` the number of chains `t₀ < ⋯ < t_i`; and `c_i = b_{i+2}`.
  The multichains `S₀ ⊆ ⋯ ⊆ S_k` of the boolean algebra `B_d` correspond to the maps
  `[d] → k + 2`;
* integer powers of the zeta function, for Proposition 3.12.1(c): for a finite poset,
  `ζ ^ n = ∑_k (n choose k) (ζ - 1) ^ k` for every `n ∈ ℤ` (the binomial expansion of
  `(1 + η) ^ n` for the nilpotent `η = ζ - 1`), and the number of multichains
  `t₁ ≤ ⋯ ≤ t_{m+1}` of a bounded poset is the number of multichains
  `0̂ = s₀ ≤ ⋯ ≤ s_{m+2} = 1̂`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset IncidenceAlgebra

variable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

/-- There is no surjection from `P` onto a chain with more than `#P` elements. -/
theorem orderPoly_numSurjOrderPreservingMaps_eq_zero {s : ℕ} (hs : Fintype.card α < s) :
    numSurjOrderPreservingMaps α s = 0 := by
  rw [numSurjOrderPreservingMaps, card_eq_zero, filter_eq_empty_iff]
  rintro f - ⟨-, hf⟩
  have := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_fin] at this
  omega

/-- `Ω_P(m) = ∑_{s ≤ #P} (m choose s) · #{surjective order-preserving maps P → s}`. -/
theorem orderPoly_numOrderPreservingMaps_eq_sum (m : ℕ) :
    (numOrderPreservingMaps α m : ℚ) = ∑ s ∈ range (Fintype.card α + 1),
      (m.choose s : ℚ) * numSurjOrderPreservingMaps α s := by
  classical
  have h1 : (zeta ℚ : IncidenceAlgebra ℚ (LowerSet α)) ^ m =
      ∑ s ∈ range (m + 1), m.choose s • (zeta ℚ - 1) ^ s := by
    have := (Commute.one_right (zeta ℚ - 1 : IncidenceAlgebra ℚ (LowerSet α))).add_pow m
    simpa [nsmul_eq_mul, Nat.cast_comm] using this
  let ev : IncidenceAlgebra ℚ (LowerSet α) →+ ℚ :=
    AddMonoidHom.mk' (fun f => f ⊥ ⊤) fun f g => add_apply f g ⊥ ⊤
  have h2 := congrArg ev h1
  rw [map_sum] at h2
  simp only [ev, AddMonoidHom.mk'_apply, zeta_pow_apply, map_nsmul] at h2
  rw [numOrderPreservingMaps_eq_multichainCount, h2]
  simp only [zeta_sub_one_pow_apply, ← numSurjOrderPreservingMaps_eq_chainCount, nsmul_eq_mul]
  rw [sum_subset (range_subset_range.2 (show m + 1 ≤ m + Fintype.card α + 1 by omega)),
    sum_subset (range_subset_range.2 (show Fintype.card α + 1 ≤ m + Fintype.card α + 1 by omega))]
  · intro s _ hs
    rw [mem_range, not_lt] at hs
    rw [orderPoly_numSurjOrderPreservingMaps_eq_zero α (by omega)]
    simp
  · intro s _ hs
    rw [mem_range, not_lt] at hs
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial IncidenceAlgebra

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- The value of `Z(P, ·)` at `m + 2` is `∑_i b_{i+2} (m choose i)`. -/
theorem eval_zetaPolynomial_nat_add_two (m : ℕ) :
    (zetaPolynomial α).eval ((m : ℚ) + 2) =
      ∑ i ∈ range (Fintype.card α + 1), (chainCount (⊥ : Hat α) ⊤ (i + 2) : ℚ) * m.choose i := by
  rw [zetaPolynomial, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_ofNat, add_sub_cancel_right,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

open Classical in
/-- `b_{k+2}` is the number of chains `t₀ < ⋯ < t_k` of `P`. -/
theorem chainCount_hat_eq_card_strictMono (k : ℕ) :
    chainCount (⊥ : Hat α) ⊤ (k + 2) = #{f : Fin (k + 1) → α | StrictMono f} := by
  rw [chainCount_hat_bot_top]
  symm
  refine card_bij (fun f _ => univ.image f) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    simp only [mem_filter, orderComplex, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      obtain ⟨b, -, rfl⟩ := mem_image.1 hy
      exact (le_total a b).imp (fun h => hf.monotone h) fun h => hf.monotone h
    · rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  · intro f hf g hg h
    simp only [mem_filter, mem_univ, true_and] at hf hg
    exact strictMono_eq_of_image_univ_eq hf hg h
  · intro F hF
    simp only [mem_filter, orderComplex, mem_univ, true_and] at hF
    obtain ⟨f, hf, hfF⟩ := exists_strictMono_image_univ_eq (k + 1) F hF.1 (by omega)
    exact ⟨f, by simpa using hf, hfF⟩

open Classical in
/-- A chain `t₀ < ⋯ < t_k` of `P` has at most `#P` elements. -/
theorem card_strictMono_eq_zero_of_card_le {k : ℕ} (hk : Fintype.card α ≤ k) :
    #{f : Fin (k + 1) → α | StrictMono f} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro f _ hf
  have := Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin] at this
  omega

omit [PartialOrder α] in
/-- Counting maps `Fin (k + 1) → P` according to their first and last values. -/
theorem card_filter_eq_sum_natCard {k : ℕ} (p : (Fin (k + 1) → α) → Prop) [DecidablePred p] :
    #{f : Fin (k + 1) → α | p f} =
      ∑ s : α, ∑ t : α, Nat.card {f : Fin (k + 1) → α // p f ∧ f 0 = s ∧ f (Fin.last k) = t} := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun s _ => ?_
  rw [card_eq_sum_card_fiberwise (f := fun f => f (Fin.last k)) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter, filter_filter]

omit [Fintype α] in
/-- `ζ ^ m = ∑_k (m choose k) (ζ - 1) ^ k`, evaluated at `(s, t)`. -/
theorem multichainCount_eq_sum_choose_mul_chainCount [Finite α] (s t : α) (m : ℕ) :
    (multichainCount s t m : ℤ) = ∑ k ∈ range (m + 1), (m.choose k : ℤ) * chainCount s t k := by
  classical
  have := Fintype.ofFinite α
  let : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  rw [← zeta_pow_apply (𝕜 := ℤ), ← sub_add_cancel (zeta ℤ : IncidenceAlgebra ℤ α) 1,
    (Commute.one_right _).add_pow, incidenceAlgebra_sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← zeta_sub_one_pow_apply (𝕜 := ℤ), ← nsmul_eq_mul',
    constSMul_apply, nsmul_eq_mul]

open Classical in
/-- The number of multichains `t₀ ≤ ⋯ ≤ t_m` of `P` is `∑_k (m choose k) c_k`, where `c_k` is
the number of chains `t₀ < ⋯ < t_k` of `P`. -/
theorem numMultichains_succ_eq_sum [DecidableLE α] (m : ℕ) :
    (numMultichains α (m + 1) : ℤ) =
      ∑ k ∈ range (m + 1), (m.choose k : ℤ) * #{f : Fin (k + 1) → α | StrictMono f} := by
  classical
  rw [numMultichains, card_filter_eq_sum_natCard]
  simp_rw [card_filter_eq_sum_natCard (fun f : Fin _ → α => StrictMono f)]
  push_cast
  simp_rw [← multichainCount.eq_1, ← chainCount.eq_1,
    multichainCount_eq_sum_choose_mul_chainCount, mul_sum]
  exact (sum_congr rfl fun s _ => sum_comm).trans sum_comm

open Classical in
/-- For `m ∈ ℕ`, `Z(P, m + 2)` is the number of multichains `t₀ ≤ ⋯ ≤ t_m` of `P`. -/
theorem eval_zetaPolynomial_nat_add_two_eq_numMultichains [DecidableLE α] (m : ℕ) :
    (zetaPolynomial α).eval ((m : ℚ) + 2) = numMultichains α (m + 1) := by
  rw [eval_zetaPolynomial_nat_add_two, show (numMultichains α (m + 1) : ℚ) =
    ((numMultichains α (m + 1) : ℤ) : ℚ) by norm_cast, numMultichains_succ_eq_sum]
  push_cast
  simp_rw [chainCount_hat_eq_card_strictMono]
  have h1 : range (Fintype.card α + 1) ⊆ range (Fintype.card α + m + 1) :=
    range_subset_range.2 (by omega)
  have h2 : range (m + 1) ⊆ range (Fintype.card α + m + 1) := range_subset_range.2 (by omega)
  rw [sum_subset h1 fun k hk hk' => ?_, sum_subset h2 fun k hk hk' => ?_]
  · exact sum_congr rfl fun i _ => mul_comm _ _
  · simp only [mem_range, not_lt] at hk'
    simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]
  · simp only [mem_range, not_lt] at hk'
    simp [card_strictMono_eq_zero_of_card_le (by omega : Fintype.card α ≤ k)]

/-- The monotone maps `Fin (m + 1) → B_d` correspond to the maps `Fin d → Fin (m + 2)`: an
element `x` is sent to the number of indices `j` with `x ∉ S_j`. -/
theorem numMultichains_finset (d m : ℕ) :
    numMultichains (Finset (Fin d)) (m + 1) = (m + 2) ^ d := by
  classical
  rw [numMultichains, show (m + 2) ^ d = #(univ : Finset (Fin d → Fin (m + 2))) by simp]
  refine card_bij' (fun f _ x => ⟨#{j : Fin (m + 1) | x ∉ f j}, by
      have := card_le_univ ({j : Fin (m + 1) | x ∉ f j} : Finset _)
      simp only [Fintype.card_fin] at this
      omega⟩)
    (fun g _ j => {x | (g x : ℕ) ≤ j}) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro g _
    simp only [mem_filter, mem_univ, true_and]
    intro i j hij x
    simp only [mem_filter, mem_univ, true_and]
    exact fun h => h.trans (Fin.le_iff_val_le_val.1 hij)
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    funext i
    ext x
    simp only [mem_filter, mem_univ, true_and]
    rw [← not_lt, ← iff_val_lt_card_filter (fun j => x ∉ f j)
      (fun j k hjk hk hj => hk (hf hjk hj)) i, not_not]
  · intro g _
    funext x
    apply Fin.ext
    simp only [mem_filter, mem_univ, true_and, not_le]
    rw [filter_congr (q := fun j : Fin (m + 1) => (j : ℕ) < g x) fun j _ => Iff.rfl,
      card_filter_fin_val_lt]
    omega


end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset IncidenceAlgebra

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]
  [LocallyFiniteOrder α]

/-- `(ζ - 1) ^ #P = 0` in the incidence algebra of a finite poset. -/
theorem zetaZpow_zeta_sub_one_pow_card :
    ((zeta ℤ - 1) ^ Fintype.card α : IncidenceAlgebra ℤ α) = 0 := by
  ext s u _
  rw [zeta_sub_one_pow_apply_eq_zero (card_le_univ _), IncidenceAlgebra.zero_apply]

variable (α) in
/-- The truncated binomial series `∑_{k ≤ #P} (n choose k) (ζ - 1) ^ k`. -/
noncomputable def zetaZpowSeries (n : ℤ) : IncidenceAlgebra ℤ α :=
  ∑ k ∈ range (Fintype.card α + 1), Ring.choose n k • (zeta ℤ - 1) ^ k

/-- The truncated binomial series satisfies `zetaZpowSeries α (n + 1) = zetaZpowSeries α n * ζ`. -/
theorem zetaZpowSeries_add_one (n : ℤ) :
    zetaZpowSeries α (n + 1) = zetaZpowSeries α n * zeta ℤ := by
  have key : ∀ η : IncidenceAlgebra ℤ α, η ^ (Fintype.card α + 1) = 0 →
      ∑ k ∈ range (Fintype.card α + 1), Ring.choose (n + 1) k • η ^ k =
        (∑ k ∈ range (Fintype.card α + 1), Ring.choose n k • η ^ k) * (1 + η) := by
    intro η hN
    simp only [mul_add, mul_one, sum_mul, smul_mul_assoc, ← pow_succ]
    rw [sum_range_succ (fun k => Ring.choose n k • η ^ (k + 1)), hN, smul_zero, add_zero,
      sum_range_succ', sum_range_succ' (fun k => Ring.choose n k • η ^ k)]
    simp only [Ring.choose_succ_succ, add_smul, sum_add_distrib, Ring.choose_zero_right]
    abel
  have := key (zeta ℤ - 1) (by rw [pow_succ, zetaZpow_zeta_sub_one_pow_card, zero_mul])
  rwa [add_sub_cancel] at this

/-- `ζ ^ n = ∑_{k ≤ #P} (n choose k) (ζ - 1) ^ k` for every `n ∈ ℤ`. -/
theorem zetaUnit_zpow_eq_zetaZpowSeries (n : ℤ) :
    ((zetaUnit α ^ n : (IncidenceAlgebra ℤ α)ˣ) : IncidenceAlgebra ℤ α) =
      zetaZpowSeries α n := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, zetaZpowSeries, sum_range_succ']
    simp [Ring.choose_zero_succ]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, zetaZpowSeries_add_one]
    rfl
  | pred i ih =>
    have h := zetaZpowSeries_add_one (α := α) (-i - 1)
    rw [sub_add_cancel] at h
    rw [zpow_sub_one, Units.val_mul, ih, h, mul_assoc]
    change _ * (zeta ℤ * mu ℤ) = _
    rw [zeta_mul_mu, mul_one]

/-- `ζ ^ n (s, u) = ∑_{k ≤ #P} (n choose k) · #(chains of length k from s to u)`. -/
theorem zetaUnit_zpow_apply (n : ℤ) (s u : α) :
    ((zetaUnit α ^ n : (IncidenceAlgebra ℤ α)ˣ) : IncidenceAlgebra ℤ α) s u =
      ∑ k ∈ range (Fintype.card α + 1), Ring.choose n k * (chainCount s u k : ℤ) := by
  rw [zetaUnit_zpow_eq_zetaZpowSeries, zetaZpowSeries, incidenceAlgebra_sum_apply]
  exact sum_congr rfl fun k _ => by
    simp only [coe_constSMul, Pi.smul_apply, Int.zsmul_eq_mul, zeta_sub_one_pow_apply]

omit [Fintype α] [DecidableEq α] [DecidableLE α] [LocallyFiniteOrder α] in
/-- The multichains `t₁ ≤ ⋯ ≤ t_{m+1}` of a bounded poset correspond to the multichains
`0̂ = s₀ ≤ s₁ ≤ ⋯ ≤ s_{m+2} = 1̂`. -/
theorem multichainCount_bot_top_eq_natCard [BoundedOrder α] (m : ℕ) :
    multichainCount (⊥ : α) ⊤ (m + 2) = Nat.card {g : Fin (m + 1) → α // Monotone g} := by
  unfold multichainCount
  refine Nat.card_congr
    { toFun := fun f => ⟨fun i => f.1 i.castSucc.succ,
        f.2.1.comp (Fin.strictMono_succ.monotone.comp Fin.strictMono_castSucc.monotone)⟩
      invFun := fun g => ⟨fun i => if (i : ℕ) = 0 then ⊥ else if h : (i : ℕ) = m + 2 then ⊤
          else g.1 ⟨i - 1, by omega⟩, fun i j hij => ?_, by simp, by simp⟩
      left_inv := fun f => ?_
      right_inv := fun g => ?_ }
  · rw [Fin.le_def] at hij
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 <;> try first | exact bot_le | exact le_top | omega
    exact g.2 (Fin.mk_le_mk.2 (by omega))
  · obtain ⟨f, hf, h0, hl⟩ := f
    ext i
    dsimp only
    split_ifs with h1 h2
    · rw [show i = 0 from Fin.ext h1, h0]
    · rw [show i = Fin.last _ from Fin.ext h2, hl]
    · congr 1
      ext
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
  · ext i
    simp [show (i : ℕ) ≠ m + 1 by omega]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial IncidenceAlgebra

section ZetaPolynomial

variable (α : Type*) [PartialOrder α] [Fintype α]

/-- Proposition 3.12.1(a), (3.51): for `2 ≤ n`, `Z(P, n)` is the number of multichains
`t₁ ≤ ⋯ ≤ t_{n-1}` of `P`. -/
@[enumerative_combinatorics "prop_3_12_1a1"]
theorem eval_zetaPolynomial [DecidableLE α] (n : ℕ) (hn : 2 ≤ n) :
    (zetaPolynomial α).eval (n : ℚ) = numMultichains α (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  push_cast
  exact eval_zetaPolynomial_nat_add_two_eq_numMultichains m

/-- The value of `Z(P, x)` as the sum `∑ᵢ b_{i+2} (x-2)ᵢ / i!` of falling factorials. -/
theorem eval_zetaPolynomial_eq_sum (x : ℚ) :
    (zetaPolynomial α).eval x = ∑ i ∈ range (Fintype.card α + 1),
      (chainCount (⊥ : Hat α) ⊤ (i + 2) : ℚ) *
        ((descPochhammer ℚ i).eval (x - 2) / i.factorial) := by
  simp only [zetaPolynomial, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_sub, eval_X,
    eval_ofNat]
  exact sum_congr rfl fun i _ => by ring

/-- A chain with more elements than the poset has is impossible. -/
theorem chainCount_eq_zero_of_card_lt (s u : α) {k : ℕ}
    (hk : Fintype.card α < k + 1) : chainCount s u k = 0 := by
  rw [chainCount, Nat.card_eq_zero]
  left
  exact ⟨fun f => absurd (Fintype.card_le_of_injective _ f.2.1.injective) (by simpa using hk)⟩

/-- `b_{i+2} = 0` for `i ≥ #P`, since `P̂` has only `#P + 2` elements. -/
theorem chainCount_hat_eq_zero_of_card_le {i : ℕ} (hi : Fintype.card α ≤ i) :
    chainCount (⊥ : Hat α) ⊤ (i + 2) = 0 :=
  chainCount_eq_zero_of_card_lt (Hat α) _ _ (by rw [Hat.card_eq]; omega)

/-- One forward difference lowers the falling factorial `(n-2)_{j+1}/(j+1)!` to `(n-2)_j/j!`. -/
theorem fwdDiff_descPochhammer_sub_two (j : ℕ) :
    fwdDiff 1 (fun n : ℤ => (descPochhammer ℚ (j + 1)).eval ((n : ℚ) - 2) / (j + 1).factorial) =
      fun n : ℤ => (descPochhammer ℚ j).eval ((n : ℚ) - 2) / j.factorial := by
  funext n
  simp only [fwdDiff]
  push_cast
  rw [show (n : ℚ) + 1 - 2 = ((n : ℚ) - 2) + 1 by ring]
  generalize (n : ℚ) - 2 = y
  have h1 : (descPochhammer ℚ (j + 1)).eval (y + 1) = (y + 1) * (descPochhammer ℚ j).eval y := by
    rw [descPochhammer_succ_left]
    simp
  rw [h1, descPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `Δ^i ((n-2)_{i+k}/(i+k)!) = (n-2)_k/k!`. -/
theorem fwdDiff_iter_descPochhammer_sub_two_add (i k : ℕ) :
    (fwdDiff 1)^[i]
        (fun n : ℤ => (descPochhammer ℚ (i + k)).eval ((n : ℚ) - 2) / (i + k).factorial) =
      fun n : ℤ => (descPochhammer ℚ k).eval ((n : ℚ) - 2) / k.factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, show i + 1 + k = i + k + 1 by ring,
      fwdDiff_descPochhammer_sub_two, ih]

/-- `Δ^i ((n-2)_j/j!)` at `n = 2` is `1` if `j = i` and `0` otherwise. -/
theorem fwdDiff_iter_descPochhammer_sub_two_apply_two (i j : ℕ) :
    (fwdDiff 1)^[i] (fun n : ℤ => (descPochhammer ℚ j).eval ((n : ℚ) - 2) / j.factorial) 2 =
      if j = i then 1 else 0 := by
  rcases le_or_gt i j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [fwdDiff_iter_descPochhammer_sub_two_add]
    rcases k with _ | k <;> simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hj := fwdDiff_iter_descPochhammer_sub_two_add j 0
    simp only [add_zero] at hj
    rw [show j + m + 1 = m + 1 + j by ring, Function.iterate_add_apply, hj,
      Function.iterate_succ_apply]
    have h0 : (fun n : ℤ => (descPochhammer ℚ 0).eval ((n : ℚ) - 2) / (0 : ℕ).factorial) =
        fun _ => (1 : ℚ) := by
      funext n
      simp
    rw [h0, fwdDiff_const, Function.iterate_fixed (fwdDiff_const 1 (0 : ℚ))]
    simp

/-- Proposition 3.12.1(a): `b_{i+2} = Δ ^ i Z(P, ·)(2)` for `i ≥ 0`, where `Δ` is the forward
difference operator on functions `ℤ → ℚ`. -/
@[enumerative_combinatorics "prop_3_12_1a2"]
theorem fwdDiff_iter_eval_zetaPolynomial (i : ℕ) :
    (fwdDiff 1)^[i] (fun n : ℤ => (zetaPolynomial α).eval (n : ℚ)) 2 =
      chainCount (⊥ : Hat α) ⊤ (i + 2) := by
  have hZ : (fun n : ℤ => (zetaPolynomial α).eval (n : ℚ)) =
      ∑ j ∈ range (Fintype.card α + 1), (chainCount (⊥ : Hat α) ⊤ (j + 2) : ℚ) •
        fun n : ℤ => (descPochhammer ℚ j).eval ((n : ℚ) - 2) / j.factorial := by
    funext n
    rw [eval_zetaPolynomial_eq_sum, Finset.sum_apply]
    rfl
  rw [hZ, fwdDiff_iter_finsetSum, Finset.sum_apply]
  simp_rw [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_descPochhammer_sub_two_apply_two,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [chainCount_hat_eq_zero_of_card_le α (by grind)]
    simp

omit [Fintype α] in
/-- For nonempty `P`, `j ≤ ℓ(P)` iff `P` has a chain of length `j`. -/
theorem le_posetLength_iff [Finite α] [Nonempty α] (j : ℕ) :
    j ≤ posetLength α ↔ ∃ l : LTSeries α, l.length = j := by
  have := Fintype.ofFinite α
  rw [← Order.le_krullDim_iff]
  have hlt : Order.krullDim α < ((Fintype.card α : ℕ∞) : WithBot ℕ∞) :=
    Order.krullDim_lt_coe_iff.2 LTSeries.length_lt_card
  have hge : (0 : WithBot ℕ∞) ≤ Order.krullDim α := Order.krullDim_nonneg
  unfold posetLength
  generalize Order.krullDim α = D at hlt hge ⊢
  induction D using WithBot.recBotCoe with
  | bot => simp at hge
  | coe D =>
    induction D using ENat.recTopCoe with
    | top => simp at hlt
    | coe n =>
      simp only [WithBot.unbotD_coe, ENat.toNat_natCast]
      exact_mod_cast Iff.rfl

omit [Fintype α] in
/-- `b_{j+2} ≠ 0` iff `P` has a chain of length `j` (with `j + 1` elements). -/
theorem chainCount_hat_ne_zero_iff [Finite α] (j : ℕ) :
    chainCount (⊥ : Hat α) ⊤ (j + 2) ≠ 0 ↔ ∃ l : LTSeries α, l.length = j := by
  classical
  have := Fintype.ofFinite α
  rw [chainCount_hat_bot_top, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨F, hF⟩
    simp only [mem_filter, orderComplex, mem_univ, true_and] at hF
    obtain ⟨f, hf, -⟩ := exists_strictMono_image_univ_eq (j + 1) F hF.1 (by omega)
    exact ⟨{ length := j, toFun := f, step := fun i => Fin.strictMono_iff_lt_succ.1 hf i }, rfl⟩
  · rintro ⟨l, rfl⟩
    refine ⟨univ.image l, ?_⟩
    simp only [mem_filter, orderComplex, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      obtain ⟨b, -, rfl⟩ := mem_image.1 hy
      exact (le_total a b).imp (l.strictMono.monotone ·) (l.strictMono.monotone ·)
    · rw [card_image_of_injective _ l.strictMono.injective]
      simp

/-- `(descPochhammer ℚ i).comp (X - 2)` is monic. -/
theorem monic_descPochhammer_comp_X_sub_two (i : ℕ) :
    ((descPochhammer ℚ i).comp (X - 2)).Monic := by
  rw [show (X - 2 : ℚ[X]) = X - C 2 by simp [map_ofNat]]
  exact (monic_descPochhammer ℚ i).comp (monic_X_sub_C 2) (by simp)

/-- `(descPochhammer ℚ i).comp (X - 2)` has degree `i`. -/
theorem natDegree_descPochhammer_comp_X_sub_two (i : ℕ) :
    ((descPochhammer ℚ i).comp (X - 2)).natDegree = i := by
  rw [show (X - 2 : ℚ[X]) = X - C 2 by simp [map_ofNat], natDegree_comp,
    descPochhammer_natDegree, natDegree_X_sub_C, mul_one]

/-- `C c * (descPochhammer ℚ i).comp (X - 2)` has degree `i` for `c ≠ 0`. -/
theorem degree_C_mul_descPochhammer_comp_X_sub_two {c : ℚ} (hc : c ≠ 0) (i : ℕ) :
    (C c * (descPochhammer ℚ i).comp (X - 2)).degree = i := by
  rw [degree_C_mul hc, degree_eq_natDegree (monic_descPochhammer_comp_X_sub_two i).ne_zero,
    natDegree_descPochhammer_comp_X_sub_two]

/-- For nonempty `P` of length `d`, `b_{d+2}/d! ≠ 0` and
`Z(P, n) = (b_{d+2}/d!) (n-2)_d + (lower terms)`. -/
theorem exists_zetaPolynomial_eq_C_mul_descPochhammer_add [Nonempty α] :
    (chainCount (⊥ : Hat α) ⊤ (posetLength α + 2) : ℚ) / (posetLength α).factorial ≠ 0 ∧
      ∃ B : ℚ[X], B.degree < posetLength α ∧ zetaPolynomial α =
        C ((chainCount (⊥ : Hat α) ⊤ (posetLength α + 2) : ℚ) / (posetLength α).factorial) *
          (descPochhammer ℚ (posetLength α)).comp (X - 2) + B := by
  set d := posetLength α
  have hd : chainCount (⊥ : Hat α) ⊤ (d + 2) ≠ 0 :=
    (chainCount_hat_ne_zero_iff α d).2 ((le_posetLength_iff α d).1 le_rfl)
  have hdN : d ∈ range (Fintype.card α + 1) := by
    rw [mem_range]
    by_contra h
    exact hd (chainCount_hat_eq_zero_of_card_le α (by omega))
  refine ⟨div_ne_zero (by exact_mod_cast hd) (by positivity), _, ?_,
    (add_sum_erase _ _ hdN).symm⟩
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 ?_)
  intro i hi
  have hid : i ≠ d := ne_of_mem_erase hi
  rcases lt_or_gt_of_ne hid with h | h
  · refine degree_le_natDegree.trans_lt ?_
    have := (natDegree_C_mul_le ((chainCount (⊥ : Hat α) ⊤ (i + 2) : ℚ) / i.factorial)
      ((descPochhammer ℚ i).comp (X - 2))).trans (natDegree_descPochhammer_comp_X_sub_two i).le
    exact WithBot.coe_lt_coe.2 (this.trans_lt h)
  · have h0 : chainCount (⊥ : Hat α) ⊤ (i + 2) = 0 := by
      by_contra h0
      have := (le_posetLength_iff α i).2 ((chainCount_hat_ne_zero_iff α i).1 h0)
      omega
    simp [h0]

omit [Fintype α] in
/-- For empty `P`, all `b_{i+2}` vanish. -/
theorem chainCount_hat_eq_zero_of_isEmpty [IsEmpty α] (i : ℕ) :
    chainCount (⊥ : Hat α) ⊤ (i + 2) = 0 := by
  by_contra h
  obtain ⟨l, -⟩ := (chainCount_hat_ne_zero_iff α i).1 h
  exact isEmptyElim (l 0)

omit [Fintype α] in
/-- The length of the empty poset is `0`. -/
theorem posetLength_eq_zero_of_isEmpty [IsEmpty α] : posetLength α = 0 := by
  simp [posetLength, Order.krullDim_eq_bot_iff.2 ‹_›]

/-- The zeta polynomial of the empty poset is `0`. -/
theorem zetaPolynomial_of_isEmpty [IsEmpty α] : zetaPolynomial α = 0 := by
  simp [zetaPolynomial, chainCount_hat_eq_zero_of_isEmpty]

/-- Proposition 3.12.1(a): the degree of `Z(P, n)` is the length of the longest chain of `P`
(for empty `P` both are `0`). -/
@[enumerative_combinatorics "prop_3_12_1a3"]
theorem natDegree_zetaPolynomial :
    (zetaPolynomial α).natDegree = posetLength α := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [zetaPolynomial_of_isEmpty, posetLength_eq_zero_of_isEmpty]
  obtain ⟨hc, B, hB, hZ⟩ := exists_zetaPolynomial_eq_C_mul_descPochhammer_add α
  rw [hZ, natDegree_add_eq_left_of_degree_lt (degree_C_mul_descPochhammer_comp_X_sub_two hc _ ▸ hB),
    natDegree_C_mul hc, natDegree_descPochhammer_comp_X_sub_two _]

/-- Proposition 3.12.1(a): for `P` of length `d`, the leading coefficient of `Z(P, n)` is
`b_{d+2} / d!` (for empty `P` both are `0`). -/
@[enumerative_combinatorics "prop_3_12_1a4"]
theorem leadingCoeff_zetaPolynomial :
    (zetaPolynomial α).leadingCoeff =
      (chainCount (⊥ : Hat α) ⊤ (posetLength α + 2) : ℚ) / (posetLength α).factorial := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [zetaPolynomial_of_isEmpty, chainCount_hat_eq_zero_of_isEmpty]
  obtain ⟨hc, B, hB, hZ⟩ := exists_zetaPolynomial_eq_C_mul_descPochhammer_add α
  rw [hZ, leadingCoeff_add_of_degree_lt' (degree_C_mul_descPochhammer_comp_X_sub_two hc _ ▸ hB),
    leadingCoeff_mul, leadingCoeff_C, (monic_descPochhammer_comp_X_sub_two _).leadingCoeff, mul_one]

/-- Proposition 3.12.1(a): `Z(P, 2) = #P`. -/
@[enumerative_combinatorics "prop_3_12_1a5"]
theorem eval_two_zetaPolynomial : (zetaPolynomial α).eval 2 = Fintype.card α := by
  classical
  have h := eval_zetaPolynomial α 2 le_rfl
  push_cast at h
  rw [h, numMultichains, filter_true_of_mem fun f _ => Subsingleton.monotone f, card_univ,
    Fintype.card_fun, Fintype.card_fin, pow_one]

/-- `(-1)_i = (-1)(-2)⋯(-i) = (-1)^i i!`. -/
theorem descPochhammer_eval_neg_one (i : ℕ) :
    (descPochhammer ℚ i).eval (-1) = (-1) ^ i * i.factorial := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

omit [Fintype α] in
/-- `b_0 = 0`: `0̂ ≠ 1̂`. -/
theorem chainCount_hat_bot_top_zero : chainCount (⊥ : Hat α) ⊤ 0 = 0 := by
  rw [chainCount, Nat.card_eq_zero]
  exact Or.inl ⟨fun f => Hat.bot_ne_top (f.2.2.1.symm.trans f.2.2.2)⟩

omit [Fintype α] in
/-- `b_1 = 1`: the only chain of length one is `0̂ < 1̂`. -/
theorem chainCount_hat_bot_top_one : chainCount (⊥ : Hat α) ⊤ 1 = 1 := by
  rw [chainCount, Nat.card_eq_one_iff_exists]
  refine ⟨⟨![⊥, ⊤], ?_, rfl, rfl⟩, fun f => Subtype.ext (funext fun i => ?_)⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    exact bot_lt_iff_ne_bot.2 Hat.bot_ne_top.symm
  · fin_cases i
    · exact f.2.2.1
    · exact f.2.2.2

/-- Proposition 3.12.1(b): `Z(P, 1) = 1 + μ_{P̂}(0̂, 1̂)`. -/
@[enumerative_combinatorics "prop_3_12_1b2"]
theorem eval_one_zetaPolynomial [DecidableEq α] :
    (zetaPolynomial α).eval 1 = 1 + (mu ℤ (⊥ : Hat α) ⊤ : ℚ) := by
  rw [eval_zetaPolynomial_eq_sum, mu_hat_bot_top_eq_sum_chainCount]
  norm_num only [show (1 : ℚ) - 2 = -1 by norm_num, descPochhammer_eval_neg_one]
  rw [sum_range_succ, chainCount_hat_eq_zero_of_card_le α le_rfl, sum_range_succ', sum_range_succ',
    chainCount_hat_bot_top_zero, chainCount_hat_bot_top_one]
  push_cast
  have : ∀ i ∈ range (Fintype.card α), (chainCount (⊥ : Hat α) ⊤ (i + 2) : ℚ) *
      ((-1) ^ i * i.factorial / i.factorial) =
      (-1) ^ (i + 1 + 1) * (chainCount (⊥ : Hat α) ⊤ (i + 2) : ℚ) := fun i _ => by
    rw [mul_div_assoc, div_self (by positivity)]
    ring
  rw [sum_congr rfl this]
  ring

/-- Proposition 3.12.1(b): `Z(P, 1) = χ(Δ(P))`, the (unreduced) Euler characteristic
`χ = χ̃ + 1` of the order complex of `P`. -/
@[enumerative_combinatorics "prop_3_12_1b1"]
theorem eval_one_zetaPolynomial_eq_reducedEulerChar_add_one [DecidableLE α] :
    (zetaPolynomial α).eval 1 = ((reducedEulerChar (orderComplex α) + 1 : ℤ) : ℚ) := by
  classical
  rw [eval_one_zetaPolynomial, mu_hat_bot_top_eq_reducedEulerChar]
  push_cast
  ring

/-- Proposition 3.12.1(c): if `P` has a `0̂` and a `1̂`, then `Z(P, n) = ζ ^ n (0̂, 1̂)` for every
`n ∈ ℤ` (for `n < 0`, `ζ ^ n = μ ^ (-n)`). -/
@[enumerative_combinatorics "prop_3_12_1c1"]
theorem eval_zetaPolynomial_eq_zetaUnit_zpow [DecidableEq α] [DecidableLE α] [BoundedOrder α]
    [LocallyFiniteOrder α] (n : ℤ) :
    (zetaPolynomial α).eval (n : ℚ) =
      ((((zetaUnit α ^ n : (IncidenceAlgebra ℤ α)ˣ) : IncidenceAlgebra ℤ α) ⊥ ⊤ : ℤ) : ℚ) := by
  obtain ⟨Q, -, hQ⟩ := exists_polynomial_sum_mul_ringChoose (K := ℚ)
    (fun k => (chainCount (⊥ : α) ⊤ k : ℚ)) (Fintype.card α)
  have hval : ∀ n : ℤ,
      ((((zetaUnit α ^ n : (IncidenceAlgebra ℤ α)ˣ) : IncidenceAlgebra ℤ α) ⊥ ⊤ : ℤ) : ℚ) =
        Q.eval (n : ℚ) := by
    intro n
    rw [zetaUnit_zpow_apply, ← hQ]
    push_cast
    exact sum_congr rfl fun k _ => by rw [mul_comm, intCast_ringChoose]
  have hZQ : zetaPolynomial α = Q := by
    refine eq_of_infinite_eval_eq _ _
      (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + 2 : ℕ) : ℚ))
      (fun a b h => by simpa using h) ?_)
    intro m
    simp only [Set.mem_ofPred_eq]
    rw [eval_zetaPolynomial α (m + 2) (by omega), show m + 2 - 1 = m + 1 by omega]
    have h := hval ((m + 2 : ℕ) : ℤ)
    rw [Int.cast_natCast, zpow_natCast, Units.val_pow_eq_pow_val] at h
    rw [← h]
    change _ = (((zeta ℤ ^ (m + 2) : IncidenceAlgebra ℤ α) ⊥ ⊤ : ℤ) : ℚ)
    rw [zeta_pow_apply, multichainCount_bot_top_eq_natCard, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Int.cast_natCast, numMultichains]
  rw [hZQ, ← hval]

/-- Proposition 3.12.1(c): if `P` has a `0̂` and a `1̂`, then `Z(P, -1) = μ(0̂, 1̂)`. -/
@[enumerative_combinatorics "prop_3_12_1c2"]
theorem eval_neg_one_zetaPolynomial [DecidableEq α] [BoundedOrder α] [LocallyFiniteOrder α] :
    (zetaPolynomial α).eval (-1) = (mu ℤ (⊥ : α) ⊤ : ℚ) := by
  classical
  have h := eval_zetaPolynomial_eq_zetaUnit_zpow α (-1)
  rw [zpow_neg_one] at h
  exact_mod_cast h

/-- Proposition 3.12.1(c): if `P` has a `0̂` and a `1̂` with `0̂ ≠ 1̂`, then `Z(P, 0) = 0`. -/
@[enumerative_combinatorics "prop_3_12_1c3"]
theorem eval_zero_zetaPolynomial [BoundedOrder α] (h : (⊥ : α) ≠ ⊤) :
    (zetaPolynomial α).eval 0 = 0 := by
  classical
  let : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  have h0 := eval_zetaPolynomial_eq_zetaUnit_zpow α 0
  rw [zpow_zero, Units.val_one, IncidenceAlgebra.one_apply, if_neg h] at h0
  exact_mod_cast h0

/-- Proposition 3.12.1(c): if `P` has a `0̂` and a `1̂`, then `Z(P, 1) = 1`. -/
@[enumerative_combinatorics "prop_3_12_1c4"]
theorem eval_one_zetaPolynomial_of_boundedOrder [BoundedOrder α] :
    (zetaPolynomial α).eval 1 = 1 := by
  classical
  let : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  have h1 := eval_zetaPolynomial_eq_zetaUnit_zpow α 1
  rw [zpow_one] at h1
  change _ = (((zeta ℤ : IncidenceAlgebra ℤ α) ⊥ ⊤ : ℤ) : ℚ) at h1
  rw [zeta_apply, if_pos bot_le] at h1
  exact_mod_cast h1

/-- The value of the order polynomial at `m ∈ ℕ` is `Ω_P(m)`, the number of order-preserving maps
`P → m`. -/
@[enumerative_combinatorics "lem_3_12_p334_order_poly_eval"]
theorem eval_orderPolynomial [DecidableEq α] [DecidableLE α] (m : ℕ) :
    (orderPolynomial α).eval (m : ℚ) = numOrderPreservingMaps α m := by
  rw [orderPoly_numOrderPreservingMaps_eq_sum, orderPolynomial, eval_finsetSum]
  refine sum_congr rfl fun s _ => ?_
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have : (s.factorial : ℚ) ≠ 0 := by positivity
  field_simp

end ZetaPolynomial

/-- Example 3.12.2: the zeta polynomial of the boolean algebra `B_d` is `Z(B_d, n) = n ^ d`. -/
@[enumerative_combinatorics "ex_3_12_2"]
theorem zetaPolynomial_finset (d : ℕ) : zetaPolynomial (Finset (Fin d)) = X ^ d := by
  refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (f := fun m : ℕ => (m : ℚ) + 2) fun a b h => by
      simpa using h))
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_pow, eval_X]
  rw [eval_zetaPolynomial_nat_add_two_eq_numMultichains, numMultichains_finset]
  push_cast
  rfl

end EnumerativeCombinatorics
