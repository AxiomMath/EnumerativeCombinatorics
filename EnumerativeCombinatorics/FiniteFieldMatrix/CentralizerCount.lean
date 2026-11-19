/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.FiniteFieldMatrix.InjectiveLinearMapCount
public import EnumerativeCombinatorics.Partition.RealQSeries
public import EnumerativeCombinatorics.FiniteFieldMatrix.CycleIndicator
public import EnumerativeCombinatorics.FiniteFieldMatrix.GeneralLinearGroup
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Centralizer counts and product formulas for `Mat(n, q)` (Theorem 1.10.7 - Corollary 1.10.11)

The explicit product formula of Theorem 1.10.7 for the centralizer counts `c_f(λ)`, the
product `∑_λ x^{|λ|}/c_f(λ)` of Lemma 1.10.9, the generating function of the cycle indicator
over `ℝ` (Corollary 1.10.10), and its consequences for `GL(n, q)` and the number of nilpotent
matrices (Corollary 1.10.11) (Stanley, *Enumerative Combinatorics* Vol. 1, Section 1.10,
pp. 96-100).

Identities whose product side converges only because `q > 1` (Lemma 1.10.9, Corollaries
1.10.10 and 1.10.11(a)) are stated in `ℝ⟦X⟧` with the coefficientwise topology of the usual
topology of `ℝ`: their factors `(1 - x/q^{rd})^{-1}` all have a linear term, so the products do
not converge `x`-adically.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable (F : Type*) [Field F] [Fintype F]

/-- The conjugate partial sum of the multiset of values of `p : ι → ℕ` at `r` is
`∑_{j=1}^r #{a | j ≤ p a}`. -/
lemma conjPartialSum_map {ι : Type*} [Fintype ι] (p : ι → ℕ) (r : ℕ) :
    conjPartialSum ((Finset.univ : Finset ι).val.map p) r = ∑ j ∈ Icc 1 r, #{a | j ≤ p a} := by
  unfold conjPartialSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

/-- Theorem 1.10.7, (1.108): `c_f(λ) = ∏_{i ≥ 1} ∏_{j=1}^{m_i} (q^{h_i d} - q^{(h_i - j) d})`,
where `d = deg f` and `m_i` is the number of parts of `λ` equal to `i`. -/
@[enumerative_combinatorics "thm_1_10_7"]
theorem centralizerCount_eq_prod (f : MonicIrreducible F) (l : Par) :
    centralizerCount F f l =
      ∏ i ∈ Icc 1 l.1, ∏ j ∈ Icc 1 (l.2.parts.count i),
        (Fintype.card F ^ (conjPartialSum l.2.parts i * (f : F[X]).natDegree) -
          Fintype.card F ^ ((conjPartialSum l.2.parts i - j) * (f : F[X]).natDegree)) := by
  classical
  obtain ⟨n, l⟩ := l
  set L := l.parts.toList with hL
  let p : Fin L.length → ℕ := L.get
  have hparts : (Finset.univ : Finset (Fin L.length)).val.map p = l.parts := by
    rw [Fin.univ_val_map, List.ofFn_get, hL, Multiset.coe_toList]
  have hmem : ∀ a, p a ∈ l.parts := fun a => Multiset.mem_toList.1 (List.get_mem _ _)
  have hp1 : ∀ a, 1 ≤ p a := fun a => l.parts_pos (hmem a)
  have hpn : ∀ a, p a ≤ n := fun a => Nat.Partition.le_of_mem_parts (hmem a)
  have : ∀ e, Finite (F[X] ⧸ Ideal.span {(f : F[X]) ^ e}) := fun e =>
    finite_quot_pow (f : F[X]) f.2.1 e
  set d := (f : F[X]).natDegree
  set Q := Fintype.card F ^ d with hQdef
  have hQ : ∀ e, Nat.card (F[X] ⧸ Ideal.span {(f : F[X]) ^ e}) = Q ^ e :=
    card_quot_pow (f : F[X]) f.2.1
  have hT : ∀ r, Nat.card (Submodule.torsionBy F[X]
      (Π a, F[X] ⧸ Ideal.span {(f : F[X]) ^ p a}) ((f : F[X]) ^ r)) =
        Q ^ conjPartialSum l.parts r := by
    intro r
    rw [card_torsionBy_pi, Finset.prod_congr rfl fun a _ =>
      card_torsionBy_quot f.2.2.ne_zero Q hQ (p a) r,
      Finset.prod_pow_eq_pow_sum, ← hparts, conjPartialSum_map,
      sum_min_eq_sum_card_filter]
  unfold centralizerCount
  rw [card_linearEquiv_eq]
  refine (card_injective_pi f.2.2 Q hQ _ _ hT n L.length (Fin L.length)
    (Fintype.card_fin _) p hp1 hpn).trans ?_
  unfold injectiveCountFormula
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
  have hc : l.parts.count i = #{a | p a = i} := by
    rw [← hparts, Multiset.count_map]
    simp [Finset.card_def, eq_comm]
  have hh : conjPartialSum l.parts i =
      conjPartialSum l.parts (i - 1) + #{a | i < p a} + #{a | p a = i} := by
    rw [← hparts, conjPartialSum_map, conjPartialSum_map]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel,
      card_filter_le_eq_card_filter_lt_add, add_assoc]
  change ∏ j ∈ range #{a | p a = i}, (Q ^ conjPartialSum l.parts i -
      Q ^ (#{a | i < p a} + j) * Q ^ conjPartialSum l.parts (i - 1)) =
    ∏ j ∈ Icc 1 (l.parts.count i), (Fintype.card F ^ (conjPartialSum l.parts i * d) -
      Fintype.card F ^ ((conjPartialSum l.parts i - j) * d))
  rw [hc]
  set H := conjPartialSum l.parts i
  set h' := conjPartialSum l.parts (i - 1)
  set g := #{a | i < p a}
  set c := #{a | p a = i}
  calc ∏ j ∈ range c, (Q ^ H - Q ^ (g + j) * Q ^ h')
      = ∏ j ∈ range c, (fun x => Q ^ H - Q ^ x) (g + h' + j) :=
        Finset.prod_congr rfl fun j _ => by
          simp only []
          rw [← pow_add]
          congr 2
          omega
    _ = ∏ j ∈ Icc 1 c, (fun x => Q ^ H - Q ^ x) (g + h' + c - j) :=
        prod_range_add_eq_prod_Icc_add_sub (fun x => Q ^ H - Q ^ x) (g + h') c
    _ = _ := Finset.prod_congr rfl fun j _ => by
        simp only []
        rw [show g + h' + c - j = H - j by omega, hQdef, ← pow_mul, ← pow_mul, mul_comm d H,
          mul_comm d (H - j)]

open PowerSeries.WithPiTopology in
/-- Proposition 1.8.6(a) specialized at a real `0 ≤ u < 1`:
`∏_{r ≥ 1} (1 - u^r x)^{-1} = ∑_k u^k x^k / ((1-u)(1-u^2)⋯(1-u^k))` in `ℝ⟦X⟧`. -/
@[enumerative_combinatorics "lem_1_10_p97_q_inverse_product"]
theorem hasProd_one_sub_pow_mul_X_inv (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasProd (fun r : ℕ => (1 - PowerSeries.C (u ^ (r + 1)) * PowerSeries.X)⁻¹)
      (PowerSeries.mk fun k => u ^ k / ∏ i ∈ Icc 1 k, (1 - u ^ i)) := by
  refine hasProd_of_tendsto_coeff_prod_range (fun r n => ?_) (fun r => ?_) fun n => ?_
  · rw [one_sub_C_mul_X_inv, PowerSeries.coeff_mk]; positivity
  · rw [one_sub_C_mul_X_inv]; simp
  · rw [PowerSeries.coeff_mk, prod_Icc_one_sub_pow_eq_bracketFactorial]
    exact tendsto_coeff_qInvProd hu0 hu1 n

/-- (1.111), via successive Durfee squares: for `0 < u < 1`,
`∑_{λ ⊢ n} u^{⟨λ', λ'⟩} / ∏_{i ≥ 1} (1-u)⋯(1-u^{m_i(λ)}) = u^n / ((1-u)⋯(1-u^n))`,
where `λ'_j` is the number of parts `≥ j` and `m_i(λ)` the number of parts equal to `i`. -/
@[enumerative_combinatorics "lem_1_10_p98_durfee_identity"]
theorem sum_partition_durfee (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) :
    ∑ l : n.Partition,
        u ^ (∑ j ∈ Icc 1 n, (l.parts.filter (j ≤ ·)).card ^ 2) /
          ∏ i ∈ Icc 1 n, ∏ j ∈ Icc 1 (l.parts.count i), (1 - u ^ j) =
      u ^ n / ∏ i ∈ Icc 1 n, (1 - u ^ i) := by
  rw [prod_Icc_one_sub_pow_eq_bracketFactorial, ← sum_durfeeWeight hu0.le hu1]
  refine sum_congr rfl fun l _ => ?_
  rw [durfeeWeight,
    sum_Icc_one_eq_sum_range (fun j => (l.parts.filter (j ≤ ·)).card ^ 2),
    prod_Icc_one_eq_prod_range
      (fun i => ∏ j ∈ Icc 1 (l.parts.count i), (1 - u ^ j))]
  simp only [prod_Icc_one_sub_pow_eq_bracketFactorial]

/-- `∑_i m_i(λ) h_i = ∑_j (λ'_j)^2`, with `h_i = λ'_1 + ⋯ + λ'_i`. -/
lemma sum_conjPartialSum_mul_count {k : ℕ} (l : k.Partition) :
    ∑ i ∈ Icc 1 k, conjPartialSum l.parts i * l.parts.count i =
      ∑ j ∈ Icc 1 k, (l.parts.filter (j ≤ ·)).card ^ 2 := by
  simp only [conjPartialSum, sum_mul]
  rw [sum_comm' (t' := Icc 1 k) (s' := fun j => Icc j k) (fun i j => by
    simp only [mem_Icc]; omega)]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, sq]
  congr 1
  rw [← Multiset.sum_count_eq_card (s := Icc j k) (m := l.parts.filter (j ≤ ·)) (fun x hx => by
    have h1 := (Multiset.mem_filter.1 hx).2
    have h2 := Multiset.le_sum_of_mem (Multiset.mem_filter.1 hx).1
    rw [l.parts_sum] at h2
    exact mem_Icc.2 ⟨h1, h2⟩)]
  exact sum_congr rfl fun i hi => (Multiset.count_filter_of_pos (mem_Icc.1 hi).1).symm

/-- For `i ≥ 1`, the multiplicity of `i` in `s` is at most `conjPartialSum s i`. -/
lemma count_le_conjPartialSum (s : Multiset ℕ) {i : ℕ} (hi : 1 ≤ i) :
    s.count i ≤ conjPartialSum s i := by
  have h1 : s.count i ≤ (s.filter (i ≤ ·)).card := by
    rw [← Multiset.count_filter_of_pos (p := (i ≤ ·)) le_rfl]
    exact Multiset.count_le_card _ _
  exact h1.trans (single_le_sum (f := fun j => (s.filter (j ≤ ·)).card) (fun _ _ => Nat.zero_le _)
    (mem_Icc.2 ⟨hi, le_rfl⟩))

/-- For `q ≥ 1` and `j ≤ h`, the real cast of `q^{hd} - q^{(h-j)d}` is
`(q^d)^h (1 - (q^d)^{-j})`. -/
lemma natCast_pow_sub_pow_eq {q : ℕ} (hq : 1 ≤ q) {h j : ℕ} (d : ℕ) (hjh : j ≤ h) :
    ((q ^ (h * d) - q ^ ((h - j) * d) : ℕ) : ℝ) =
      ((q : ℝ) ^ d) ^ h * (1 - (((q : ℝ) ^ d)⁻¹) ^ j) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjh
  rw [Nat.add_sub_cancel_left, Nat.cast_sub (Nat.pow_le_pow_right hq
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))), Nat.cast_pow, Nat.cast_pow,
    mul_comm (j + t) d, mul_comm t d, pow_mul, pow_mul, pow_add]
  have hQ : (q : ℝ) ^ d ≠ 0 := by positivity
  generalize (q : ℝ) ^ d = Q at hQ ⊢
  rw [inv_pow, mul_sub, mul_one, mul_comm (Q ^ j) (Q ^ t), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hQ), mul_one]

/-- With `u = q^{-deg f}`, `1/c_f(λ) = u^{∑_j (λ'_j)^2} / ∏_{i ≥ 1} ∏_{j=1}^{m_i} (1 - u^j)`,
where `λ'_j` is the number of parts `≥ j` and `m_i` the number of parts equal to `i`. -/
lemma inv_centralizerCount_eq (f : MonicIrreducible F) {k : ℕ} (l : k.Partition) :
    (centralizerCount F f ⟨k, l⟩ : ℝ)⁻¹ =
      (((Fintype.card F : ℝ) ^ (f : F[X]).natDegree)⁻¹) ^
          (∑ j ∈ Icc 1 k, (l.parts.filter (j ≤ ·)).card ^ 2) /
        ∏ i ∈ Icc 1 k, ∏ j ∈ Icc 1 (l.parts.count i),
          (1 - (((Fintype.card F : ℝ) ^ (f : F[X]).natDegree)⁻¹) ^ j) := by
  set Q : ℝ := (Fintype.card F : ℝ) ^ (f : F[X]).natDegree with hQ
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hQ0 : Q ≠ 0 := by positivity
  rw [centralizerCount_eq_prod, ← sum_conjPartialSum_mul_count, ← prod_pow_eq_pow_sum,
    ← prod_div_distrib]
  dsimp only
  push_cast
  rw [← prod_inv_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [← prod_inv_distrib, pow_mul Q⁻¹, show (Q⁻¹ ^ conjPartialSum l.parts i) ^ l.parts.count i =
      ∏ _j ∈ Icc 1 (l.parts.count i), Q⁻¹ ^ conjPartialSum l.parts i by
    rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel], ← prod_div_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hjh : j ≤ conjPartialSum l.parts i :=
    (mem_Icc.1 hj).2.trans (count_le_conjPartialSum _ (mem_Icc.1 hi).1)
  rw [natCast_pow_sub_pow_eq hq _ hjh, mul_inv, ← inv_pow, div_eq_mul_inv]

open PowerSeries.WithPiTopology in
/-- Lemma 1.10.9: `∑_{λ ∈ Par} x^{|λ|} / c_f(λ) = ∏_{r ≥ 1} (1 - x/q^{rd})^{-1}`, `d = deg f`. -/
@[enumerative_combinatorics "lem_1_10_9"]
theorem hasProd_inv_centralizerCount (f : MonicIrreducible F) :
    HasProd (fun r : ℕ => (1 - PowerSeries.C
        ((Fintype.card F : ℝ) ^ ((r + 1) * (f : F[X]).natDegree))⁻¹ * PowerSeries.X)⁻¹)
      (PowerSeries.mk fun k => ∑ l : k.Partition, (centralizerCount F f ⟨k, l⟩ : ℝ)⁻¹) := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hd : (f : F[X]).natDegree ≠ 0 := (Irreducible.natDegree_pos f.2.2).ne'
  set u : ℝ := ((Fintype.card F : ℝ) ^ (f : F[X]).natDegree)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq hd)
  convert hasProd_one_sub_pow_mul_X_inv u hu0.le hu1 using 1
  · funext r
    rw [hu, inv_pow, ← pow_mul, Nat.mul_comm (f : F[X]).natDegree]
  · ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← sum_partition_durfee u hu0 hu1 k]
    exact sum_congr rfl fun l _ => inv_centralizerCount_eq F f l

open PowerSeries.WithPiTopology in
/-- A self-map of `R⟦X⟧` is continuous for the coefficientwise topology once each of its
coefficients is. -/
private theorem continuous_powerSeries_of_coeff {R : Type*} [CommRing R] [TopologicalSpace R]
    (φ : PowerSeries R → PowerSeries R)
    (h : ∀ n, Continuous fun f => PowerSeries.coeff n (φ f)) : Continuous φ := by
  refine continuous_pi fun d => ?_
  have := h (d ())
  convert this using 2 with f
  rw [PowerSeries.coeff]
  change φ f d = MvPowerSeries.coeff _ (φ f)
  congr 1
  ext; simp

/-- The substitution `x ↦ a x^d` of real power series. -/
private noncomputable def substMulXPow (a : ℝ) (d : ℕ) (hd : d ≠ 0) :
    PowerSeries ℝ →+* PowerSeries ℝ :=
  (PowerSeries.expand d hd).toRingHom.comp (PowerSeries.rescale a)

private theorem coeff_substMulXPow (a : ℝ) {d : ℕ} (hd : d ≠ 0) (φ : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (substMulXPow a d hd φ) =
      if d ∣ n then a ^ (n / d) * PowerSeries.coeff (n / d) φ else 0 := by
  simp [substMulXPow, PowerSeries.coeff_expand, PowerSeries.coeff_rescale]

private theorem substMulXPow_one_sub (a c : ℝ) {d : ℕ} (hd : d ≠ 0) :
    substMulXPow a d hd (1 - PowerSeries.C c * PowerSeries.X) =
      1 - PowerSeries.C (c * a) * PowerSeries.X ^ d := by
  have hC : PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h <;> simp [h]
  simp [substMulXPow, hC, PowerSeries.rescale_X, PowerSeries.expand_C, PowerSeries.expand_X,
    mul_assoc]

omit [Fintype F] in
/-- Evaluating `t_{f,λ} ↦ s(f)^{|λ|}` on `t_{f,λ}`. -/
private theorem aeval_cycleVar_hat (s : MonicIrreducible F → ℝ) (f : MonicIrreducible F) (l : Par) :
    MvPolynomial.aeval (fun p : MonicIrreducible F × Par => s p.1 ^ p.2.1) (cycleVar F f l) =
      s f ^ l.1 := by
  unfold cycleVar
  split_ifs with h <;> simp [h]

/-- Evaluating `Ẑ_n` at `t` is evaluating `Z_n` at `t_{f,λ} = t_f^{|λ|}`. -/
private theorem aeval_matrixCycleIndicatorHat (t : MonicIrreducible F → ℝ) (n : ℕ) :
    MvPolynomial.aeval t (matrixCycleIndicatorHat F n) =
      MvPolynomial.aeval (fun p : MonicIrreducible F × Par => t p.1 ^ p.2.1)
        (matrixCycleIndicator F n) := by
  rw [matrixCycleIndicatorHat, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp

open PowerSeries.WithPiTopology in
/-- Corollary 1.10.10: `∑_n Ẑ_n x^n = ∏_{f ∈ I} ∏_{r ≥ 1} (1 - t_f x^{deg f}/q^{r deg f})^{-1}`,
for every real specialization of the `t_f`; each inner product over `r` converges. -/
@[enumerative_combinatorics "cor_1_10_10"]
theorem hasProd_matrixCycleIndicatorHat (t : MonicIrreducible F → ℝ) :
    (∀ f : MonicIrreducible F, Multipliable fun r : ℕ =>
        (1 - PowerSeries.C (t f / (Fintype.card F : ℝ) ^ ((r + 1) * (f : F[X]).natDegree)) *
          PowerSeries.X ^ (f : F[X]).natDegree)⁻¹) ∧
    HasProd (fun f : MonicIrreducible F => ∏' r : ℕ,
        (1 - PowerSeries.C (t f / (Fintype.card F : ℝ) ^ ((r + 1) * (f : F[X]).natDegree)) *
          PowerSeries.X ^ (f : F[X]).natDegree)⁻¹)
      (PowerSeries.mk fun n => MvPolynomial.aeval t (matrixCycleIndicatorHat F n)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have key : ∀ f : MonicIrreducible F, HasProd (fun r : ℕ =>
      (1 - PowerSeries.C (t f / q ^ ((r + 1) * (f : F[X]).natDegree)) *
        PowerSeries.X ^ (f : F[X]).natDegree)⁻¹)
      (PowerSeries.mk fun m => if (f : F[X]).natDegree ∣ m then
          ∑ l : (m / (f : F[X]).natDegree).Partition,
            (centralizerCount F f ⟨_, l⟩ : ℚ)⁻¹ •
              MvPolynomial.aeval (fun p : MonicIrreducible F × Par => t p.1 ^ p.2.1)
                (cycleVar F f ⟨_, l⟩)
        else 0) := by
    intro f
    have hd : (f : F[X]).natDegree ≠ 0 := (Irreducible.natDegree_pos f.2.2).ne'
    have hcont : Continuous (substMulXPow (t f) _ hd) := by
      refine continuous_powerSeries_of_coeff _ fun n => ?_
      simp only [coeff_substMulXPow]
      split_ifs
      · exact (PowerSeries.WithPiTopology.continuous_coeff ℝ _).const_mul _
      · exact continuous_const
    have h := (hasProd_inv_centralizerCount F f).map (substMulXPow (t f) _ hd) hcont
    have hinv : ∀ {a : PowerSeries ℝ}, PowerSeries.constantCoeff a ≠ 0 →
        PowerSeries.constantCoeff (substMulXPow (t f) _ hd a) ≠ 0 →
          substMulXPow (t f) _ hd a⁻¹ = (substMulXPow (t f) _ hd a)⁻¹ := fun ha hφa => by
      rw [PowerSeries.eq_inv_iff_mul_eq_one hφa, ← map_mul, PowerSeries.inv_mul_cancel _ ha,
        map_one]
    convert h using 1
    · funext r
      simp only [Function.comp_apply]
      rw [hinv, substMulXPow_one_sub]
      · congr 3
        rw [div_eq_inv_mul]
      · simp
      · rw [substMulXPow_one_sub]
        simp [hd]
    · ext m
      rw [coeff_substMulXPow, PowerSeries.coeff_mk]
      split_ifs with hdm
      · rw [PowerSeries.coeff_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [aeval_cycleVar_hat, Algebra.smul_def]
        simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
        ring
      · rfl
  refine ⟨fun f => (key f).multipliable, ?_⟩
  have h := hasProd_matrixCycleIndicator F ℝ (fun p : MonicIrreducible F × Par => t p.1 ^ p.2.1)
  convert h using 1
  · funext f
    exact (key f).tprod_eq
  · ext n
    simp [aeval_matrixCycleIndicatorHat]

/-- (1.112): `β*(1, q) = q - 1` and `β*(n, q) = (1/n) ∑_{d ∣ n} μ(d) q^{n/d}` for `n > 1`. -/
@[enumerative_combinatorics "lem_1_10_p99_irreducible_count_nonz"]
theorem numMonicIrreducibleNeX_eq {n : ℕ} (hn : 0 < n) :
    (numMonicIrreducibleNeX F n : ℚ) =
      if n = 1 then (Fintype.card F : ℚ) - 1
      else (1 / n : ℚ) * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) *
        (Fintype.card F : ℚ) ^ (n / d) := by
  have hβ := numMonicIrreducible_eq F hn
  have hset : {f : F[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧ f ≠ X} =
      {f : F[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = n} \ {X} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  rw [numMonicIrreducibleNeX, hset]
  split_ifs with h1
  · subst h1
    have hq : (numMonicIrreducible F 1 : ℚ) = Fintype.card F := by
      rw [hβ]; simp
    have hpos : 0 < numMonicIrreducible F 1 := by
      have : (0 : ℚ) < numMonicIrreducible F 1 := by
        rw [hq]; exact_mod_cast Fintype.card_pos
      exact_mod_cast this
    have hX : (X : F[X]) ∈ {f : F[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = 1} :=
      ⟨monic_X, irreducible_X, natDegree_X⟩
    rw [Set.ncard_sdiff_singleton_of_mem hX]
    rw [Nat.cast_sub (by exact_mod_cast hpos), ← hq]
    · rfl
  · rw [Set.sdiff_singleton_eq_self, ← hβ]
    · rfl
    · rintro ⟨-, -, h⟩
      exact h1 (h ▸ natDegree_X)

/-- The polynomial `X` as an element of `I(F)`. -/
noncomputable def monicIrreducibleX : MonicIrreducible F :=
  ⟨X, monic_X, irreducible_X⟩

omit [Fintype F] in
/-- The underlying polynomial of `monicIrreducibleX F` is `X`. -/
@[simp] theorem coe_monicIrreducibleX : ((monicIrreducibleX F : MonicIrreducible F) : F[X]) = X :=
  rfl

omit [Fintype F] in
/-- Only finitely many `f` have `Φ_M(f) ≠ ∅` (from the factorization of the characteristic
polynomial). -/
theorem finite_support_orbitType {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    (Function.support fun f : MonicIrreducible F => (orbitType M f).1).Finite := by
  by_contra h
  have hms : (Function.mulSupport fun f : MonicIrreducible F =>
      (f : F[X]) ^ (orbitType M f).1).Infinite := by
    refine fun hfin => h (hfin.subset fun f hf => ?_)
    rw [Function.mem_support] at hf
    rw [Function.mem_mulSupport]
    intro h1
    have := congrArg natDegree h1
    rw [f.2.1.natDegree_pow, natDegree_one] at this
    rcases Nat.mul_eq_zero.mp this with h2 | h2
    · exact hf h2
    · exact (Irreducible.natDegree_pos f.2.2).ne' h2
  have hc := charpoly_eq_finprod_orbitType M
  rw [finprod_of_infinite_mulSupport hms] at hc
  have hn : n = 0 := by
    have := M.charpoly_natDegree_eq_dim
    rw [hc, natDegree_one, Fintype.card_fin] at this
    exact this.symm
  subst hn
  apply h
  convert Set.finite_empty
  ext f
  simp [orbitType]

omit [Fintype F] in
private theorem hasFiniteMulSupport_pow_orbitType {M₀ : Type*} [CommMonoid M₀]
    (s : MonicIrreducible F → M₀) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    Function.HasFiniteMulSupport fun f => s f ^ (orbitType M f).1 := by
  refine (finite_support_orbitType F M).subset fun f hf => ?_
  rw [Function.mem_support]
  intro h
  exact hf (by simp [h])

omit [Fintype F] in
/-- Evaluating `t^{Φ_M}` at `t_{f,λ} = s(f)^{|λ|}`. -/
private theorem aeval_cycleMonomial (s : MonicIrreducible F → ℝ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    MvPolynomial.aeval (fun p : MonicIrreducible F × Par => s p.1 ^ p.2.1) (cycleMonomial F M) =
      ∏ᶠ f, s f ^ (orbitType M f).1 := by
  rw [cycleMonomial]
  have hfin : Function.HasFiniteMulSupport fun f => cycleVar F f (orbitType M f) := by
    refine (finite_support_orbitType F M).subset fun f hf => ?_
    rw [Function.mem_support]
    intro h
    exact hf (by simp [cycleVar, h])
  have := (MvPolynomial.aeval (fun p : MonicIrreducible F × Par =>
    s p.1 ^ p.2.1)).toMonoidHom.map_finprod hfin
  refine this.trans ?_
  congr 1
  funext f
  exact aeval_cycleVar_hat F s f _

/-- `Ẑ_n(t) = (1/γ(n)) ∑_M ∏_f t_f^{|Φ_M(f)|}`. -/
private theorem aeval_matrixCycleIndicatorHat_eq_inv_mul_sum (t : MonicIrreducible F → ℝ)
    (n : ℕ) :
    MvPolynomial.aeval t (matrixCycleIndicatorHat F n) =
      (Nat.card (GL (Fin n) F) : ℝ)⁻¹ *
        ∑ M : Matrix (Fin n) (Fin n) F, ∏ᶠ f, t f ^ (orbitType M f).1 := by
  rw [aeval_matrixCycleIndicatorHat, matrixCycleIndicator, map_smul, map_sum]
  simp [aeval_cycleMonomial, Algebra.smul_def]

omit [Fintype F] in
/-- An element of `I(F)` divides `det(zI - M)` iff `Φ_M(g) ≠ ∅`. -/
theorem dvd_charpoly_iff_orbitType_fst_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (g : MonicIrreducible F) :
    (g : F[X]) ∣ M.charpoly ↔ (orbitType M g).1 ≠ 0 := by
  classical
  rw [charpoly_eq_finprod_orbitType M]
  have hfin := hasFiniteMulSupport_pow_orbitType F (fun f : MonicIrreducible F => (f : F[X])) M
  refine ⟨fun hdvd h0 => ?_, fun h => (dvd_pow_self _ h).trans (finprod_mem_dvd g hfin)⟩
  rw [finprod_eq_prod _ hfin] at hdvd
  obtain ⟨f, -, hf⟩ := (Prime.dvd_finsetProd_iff g.2.2.prime _).1 hdvd
  by_cases hk : (orbitType M f).1 = 0
  · rw [hk, pow_zero] at hf
    exact g.2.2.not_isUnit (isUnit_of_dvd_one hf)
  · have hgf : g = f := Subtype.ext (eq_of_monic_of_associated g.2.1 f.2.1
      (g.2.2.associated_of_dvd f.2.2 (g.2.2.prime.dvd_of_dvd_pow hf)))
    exact hk (hgf ▸ h0)

omit [Fintype F] in
/-- `Φ_M(z) = ∅` iff `M` is invertible. -/
theorem orbitType_monicIrreducibleX_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    (orbitType M (monicIrreducibleX F)).1 = 0 ↔ M.det ≠ 0 := by
  have h := dvd_charpoly_iff_orbitType_fst_ne_zero F M (monicIrreducibleX F)
  rw [coe_monicIrreducibleX, X_dvd_iff] at h
  rw [M.det_eq_sign_charpoly_coeff]
  simp [h]

omit [Fintype F] in
/-- `M` is nilpotent iff `Φ_M(f) = ∅` for every `f ≠ z`. -/
theorem isNilpotent_iff_orbitType {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    IsNilpotent M ↔ ∀ f : MonicIrreducible F, f ≠ monicIrreducibleX F → (orbitType M f).1 = 0 := by
  classical
  constructor
  · intro hM f hf
    have hc : M.charpoly = X ^ n := by
      have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero
      rwa [Fintype.card_fin, sub_eq_zero] at this
    by_contra h0
    have hdvd := (dvd_charpoly_iff_orbitType_fst_ne_zero F M f).2 h0
    rw [hc] at hdvd
    exact hf <| Subtype.ext (eq_of_monic_of_associated f.2.1 monic_X
      (f.2.2.associated_of_dvd irreducible_X (f.2.2.prime.dvd_of_dvd_pow hdvd)))
  · intro h
    have hc : M.charpoly = X ^ (orbitType M (monicIrreducibleX F)).1 := by
      rw [charpoly_eq_finprod_orbitType M, finprod_eq_single _ (monicIrreducibleX F)]
      · rfl
      · intro f hf
        rw [h f hf, pow_zero]
    have hk : (orbitType M (monicIrreducibleX F)).1 = n := by
      have := M.charpoly_natDegree_eq_dim
      rwa [hc, natDegree_X_pow, Fintype.card_fin] at this
    refine ⟨n, ?_⟩
    have := M.aeval_self_charpoly
    rwa [hc, hk, map_pow, aeval_X] at this

/-- A convergent product regroups along a map with finite fibres. -/
theorem hasProd_fiberwise_of_fintype {α β γ : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] [RegularSpace α] {f : β → α} {a : α} (hf : HasProd f a) (g : β → γ)
    [∀ c, Fintype {b // g b = c}] :
    HasProd (fun c => ∏ b : {b // g b = c}, f b) a :=
  ((Equiv.sigmaFiberEquiv g).hasProd_iff.mpr hf).sigma fun _ => hasProd_fintype _

omit [Fintype F] in
/-- There are finitely many `f ∈ I(F)` of each degree. -/
private theorem finite_monicIrreducible_natDegree_sub_one_eq [Finite F] (m : ℕ) :
    Finite {f : MonicIrreducible F // (f : F[X]).natDegree - 1 = m} := by
  refine Finite.of_injective (fun f => fun i : Fin (m + 2) => (f.1 : F[X]).coeff i) ?_
  intro f g hfg
  apply Subtype.ext
  apply Subtype.ext
  ext i
  by_cases hi : i < m + 2
  · exact congrFun hfg ⟨i, hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by have := f.2; omega),
      coeff_eq_zero_of_natDegree_lt (by have := g.2; omega)]

/-- For `q ≠ 0`, `∏_{i<n} (q^n - q^i) = q^{n²} ∏_{i=1}^n (1 - q^{-i})`. -/
private theorem prod_pow_sub_pow_eq_pow_mul_prod (q : ℝ) (hq : q ≠ 0) (n : ℕ) :
    ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) = q ^ (n * n) * ∏ i ∈ Icc 1 n, (1 - q⁻¹ ^ i) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => q ^ n - q ^ i)]
  have h1 : ∀ i ∈ range n, q ^ n - q ^ i = q ^ n * (1 - q⁻¹ ^ (n - i)) := by
    intro i hi
    have hi' : i ≤ n := (mem_range.1 hi).le
    rw [mul_sub, mul_one, inv_pow, ← div_eq_mul_inv]
    congr 1
    rw [eq_div_iff (pow_ne_zero _ hq), ← pow_add, Nat.add_sub_cancel' hi']
  rw [prod_congr rfl h1, prod_mul_distrib, prod_const, card_range, ← pow_mul]
  congr 1
  have hI : ∀ m : ℕ, ∏ i ∈ Icc 1 m, (1 - q⁻¹ ^ i) = ∏ j ∈ range m, (1 - q⁻¹ ^ (j + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]
  rw [← prod_range_reflect, hI]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  congr 2
  omega

/-- Specializing `t(z) = 0` and `t(f) = 1` for `f ≠ z` in `Ẑ_n` counts invertible matrices,
giving `1`. -/
private theorem aeval_matrixCycleIndicatorHat_eq_one (t : MonicIrreducible F → ℝ)
    (ht₀ : t (monicIrreducibleX F) = 0) (ht₁ : ∀ f, f ≠ monicIrreducibleX F → t f = 1) (n : ℕ) :
    MvPolynomial.aeval t (matrixCycleIndicatorHat F n) = 1 := by
  classical
  rw [aeval_matrixCycleIndicatorHat_eq_inv_mul_sum]
  have hM : ∀ M : Matrix (Fin n) (Fin n) F, ∏ᶠ f, t f ^ (orbitType M f).1 =
      if M.det ≠ 0 then 1 else 0 := by
    intro M
    rw [finprod_eq_single _ (monicIrreducibleX F) fun f hf => by rw [ht₁ f hf, one_pow], ht₀]
    split_ifs with h
    · rw [(orbitType_monicIrreducibleX_eq_zero_iff F M).2 h, pow_zero]
    · exact zero_pow fun h' => h ((orbitType_monicIrreducibleX_eq_zero_iff F M).1 h')
  simp only [hM]
  rw [Finset.sum_boole, natCard_GL, glCount]
  have hpos : (#{A : Matrix (Fin n) (Fin n) F | A.det ≠ 0} : ℝ) ≠ 0 := by
    have := Nat.card_pos (α := GL (Fin n) F)
    rw [natCard_GL, glCount] at this
    exact_mod_cast this.ne'
  convert inv_mul_cancel₀ hpos

/-- `#GL(n, q) = q^{n²} ∏_{i=1}^n (1 - q^{-i})`. -/
private theorem natCard_GL_eq_pow_mul_prod (n : ℕ) :
    (Nat.card (GL (Fin n) F) : ℝ) =
      (Fintype.card F : ℝ) ^ (n * n) * ∏ i ∈ Icc 1 n, (1 - (Fintype.card F : ℝ)⁻¹ ^ i) := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by positivity
  rw [Matrix.card_GL_field, Nat.cast_prod, ← prod_pow_sub_pow_eq_pow_mul_prod _ hq0 n]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos i.2.le)]
  push_cast
  rfl

omit [Fintype F] in
/-- Specializing `t(z) = 1` and `t(f) = 0` for `f ≠ z`, the monomial of `M` detects whether `M`
is nilpotent. -/
private theorem finprod_pow_orbitType_eq_ite_isNilpotent (t : MonicIrreducible F → ℝ)
    (ht₀ : t (monicIrreducibleX F) = 1) (ht₁ : ∀ f, f ≠ monicIrreducibleX F → t f = 0) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) [Decidable (IsNilpotent M)] :
    ∏ᶠ f, t f ^ (orbitType M f).1 = if IsNilpotent M then 1 else 0 := by
  by_cases h : IsNilpotent M
  · rw [if_pos h, finprod_eq_single _ (monicIrreducibleX F), ht₀, one_pow]
    intro f hf
    rw [(isNilpotent_iff_orbitType F M).1 h f hf, pow_zero]
  · rw [if_neg h]
    obtain ⟨f, hf, hk⟩ := not_forall₂.1 (mt (isNilpotent_iff_orbitType F M).2 h)
    refine finprod_eq_zero _ f ?_ (hasFiniteMulSupport_pow_orbitType F t M)
    rw [ht₁ f hf, zero_pow hk]

open PowerSeries.WithPiTopology in
/-- Corollary 1.10.11(a), in the form its proof establishes before the substitution `q ↦ 1/q`:
`1/(1-x) = ∏_{n ≥ 1} ∏_{r ≥ 1} (1 - x^n/q^{rn})^{-β*(n, q)}`. (The printed form, with `q^{rn}`
in place of `q^{-rn}` and `β*(n, q)` unchanged, already fails at the coefficient of `x`.) Each
inner product over `r` converges. -/
@[enumerative_combinatorics "cor_1_10_11a"]
theorem hasProd_one_sub_X_inv :
    (∀ n : ℕ, Multipliable fun r : ℕ =>
        ((1 - PowerSeries.C ((Fintype.card F : ℝ) ^ ((r + 1) * (n + 1)))⁻¹ *
          PowerSeries.X ^ (n + 1))⁻¹) ^ numMonicIrreducibleNeX F (n + 1)) ∧
    HasProd (fun n : ℕ => ∏' r : ℕ,
        ((1 - PowerSeries.C ((Fintype.card F : ℝ) ^ ((r + 1) * (n + 1)))⁻¹ *
          PowerSeries.X ^ (n + 1))⁻¹) ^ numMonicIrreducibleNeX F (n + 1))
      (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ := by
  classical
  set t₀ : MonicIrreducible F → ℝ := fun f => if (f : F[X]) = X then 0 else 1 with ht₀
  obtain ⟨hmul, hprod⟩ := hasProd_matrixCycleIndicatorHat F t₀
  set q : ℝ := (Fintype.card F : ℝ)
  set G : ℕ → PowerSeries ℝ := fun n => ∏' r : ℕ,
    (1 - PowerSeries.C (q ^ ((r + 1) * n))⁻¹ * PowerSeries.X ^ n)⁻¹ with hGdef
  have hP : ∀ f : MonicIrreducible F, (∏' r : ℕ,
      (1 - PowerSeries.C (t₀ f / q ^ ((r + 1) * (f : F[X]).natDegree)) *
        PowerSeries.X ^ (f : F[X]).natDegree)⁻¹) =
      if (f : F[X]) = X then 1 else G (f : F[X]).natDegree := by
    intro f
    by_cases hf : (f : F[X]) = X
    · simp [t₀, hf]
    · simp [t₀, hf, G, one_div]
  have hG : ∀ n : ℕ, 0 < numMonicIrreducibleNeX F (n + 1) → HasProd (fun r : ℕ =>
      (1 - PowerSeries.C (q ^ ((r + 1) * (n + 1)))⁻¹ * PowerSeries.X ^ (n + 1))⁻¹) (G (n + 1)) := by
    intro n hn
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := Set.nonempty_of_ncard_ne_zero hn.ne'
    simpa only [t₀, hg4, if_false, one_div, hg3] using (hmul ⟨g, hg1, hg2⟩).hasProd
  have hpow : ∀ n : ℕ, HasProd (fun r : ℕ =>
      ((1 - PowerSeries.C (q ^ ((r + 1) * (n + 1)))⁻¹ * PowerSeries.X ^ (n + 1))⁻¹) ^
        numMonicIrreducibleNeX F (n + 1)) (G (n + 1) ^ numMonicIrreducibleNeX F (n + 1)) := by
    intro n
    rcases Nat.eq_zero_or_pos (numMonicIrreducibleNeX F (n + 1)) with h | h
    · simp only [h, pow_zero]
      exact hasProd_one
    · exact (hG n h).pow _
  refine ⟨fun n => (hpow n).multipliable, ?_⟩
  have hZ := aeval_matrixCycleIndicatorHat_eq_one F t₀ (if_pos rfl)
    fun f hf => if_neg fun h => hf (Subtype.ext h)
  have hlhs : (PowerSeries.mk fun n => MvPolynomial.aeval t₀ (matrixCycleIndicatorHat F n)) =
      (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    simp only [hZ]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℝ
  rw [hlhs] at hprod
  simp_rw [hP] at hprod
  have : ∀ m, Fintype {f : MonicIrreducible F // (f : F[X]).natDegree - 1 = m} :=
    fun m => @Fintype.ofFinite _ (finite_monicIrreducible_natDegree_sub_one_eq F m)
  have hreg := hasProd_fiberwise_of_fintype hprod
    (fun f : MonicIrreducible F => (f : F[X]).natDegree - 1)
  convert hreg using 1
  funext n
  rw [(hpow n).tprod_eq]
  have hdeg : ∀ b : {f : MonicIrreducible F // (f : F[X]).natDegree - 1 = n},
      ((b : MonicIrreducible F) : F[X]).natDegree = n + 1 := by
    intro b
    have := (Irreducible.natDegree_pos b.1.2.2)
    have := b.2
    omega
  simp only [hdeg]
  rw [Finset.prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [numMonicIrreducibleNeX, ← Nat.card_coe_set_eq, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { invFun := fun b => ⟨b.1.1.1, b.1.1.2.1, b.1.1.2.2, hdeg b.1, b.2⟩
      toFun := fun g => ⟨⟨⟨g.1, g.2.1, g.2.2.1⟩, by simp [g.2.2.2.1]⟩, g.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open PowerSeries.WithPiTopology in
private theorem card_nilpotent_real (n : ℕ) :
    (Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} : ℝ) =
      (Fintype.card F : ℝ) ^ (n * (n - 1)) := by
  classical
  set t₁ : MonicIrreducible F → ℝ := fun f => if (f : F[X]) = X then 1 else 0 with ht₁
  obtain ⟨-, hprod⟩ := hasProd_matrixCycleIndicatorHat F t₁
  have hq1 : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := by positivity
  set u : ℝ := q⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := inv_lt_one_of_one_lt₀ hq1
  have hX : ((monicIrreducibleX F : MonicIrreducible F) : F[X]) = X := rfl
  have hsingle := hasProd_single (monicIrreducibleX F) (f := fun f : MonicIrreducible F =>
    ∏' r : ℕ, (1 - PowerSeries.C (t₁ f / q ^ ((r + 1) * (f : F[X]).natDegree)) *
      PowerSeries.X ^ (f : F[X]).natDegree)⁻¹) (fun f hf => by
        have : (f : F[X]) ≠ X := fun h => hf (Subtype.ext h)
        simp [t₁, this])
  have heq := hprod.unique hsingle
  have h97 := hasProd_one_sub_pow_mul_X_inv u hu0 hu1
  have hval : (∏' r : ℕ, (1 - PowerSeries.C (t₁ (monicIrreducibleX F) /
      q ^ ((r + 1) * ((monicIrreducibleX F : MonicIrreducible F) : F[X]).natDegree)) *
      PowerSeries.X ^ ((monicIrreducibleX F : MonicIrreducible F) : F[X]).natDegree)⁻¹) =
      PowerSeries.mk fun k => u ^ k / ∏ i ∈ Icc 1 k, (1 - u ^ i) := by
    rw [← h97.tprod_eq]
    congr 1
    funext r
    simp [t₁, hu, inv_pow]
  rw [hval] at heq
  have hn := congrArg (PowerSeries.coeff n) heq
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    aeval_matrixCycleIndicatorHat_eq_inv_mul_sum] at hn
  simp only [finprod_pow_orbitType_eq_ite_isNilpotent F t₁ (if_pos hX)
    fun f hf => if_neg fun h => hf (Subtype.ext h), Finset.sum_boole] at hn
  have hγ : (Nat.card (GL (Fin n) F) : ℝ) = q ^ (n * n) * ∏ i ∈ Icc 1 n, (1 - u ^ i) :=
    natCard_GL_eq_pow_mul_prod F n
  have hP : ∏ i ∈ Icc 1 n, (1 - u ^ i) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun i hi => ?_
    have := pow_lt_one₀ hu0 hu1 (Nat.one_le_iff_ne_zero.mp (mem_Icc.1 hi).1)
    linarith
  rw [hγ] at hn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hqn : q ^ (n * n) ≠ 0 := pow_ne_zero _ hq0
  field_simp at hn
  rw [hn]
  rcases n with _ | n
  · simp
  · rw [show (n + 1) * (n + 1) = (n + 1) * (n + 1 - 1) + (n + 1) by
      rw [Nat.add_sub_cancel]; ring, pow_add, mul_assoc, hu, inv_pow, mul_inv_cancel₀
      (pow_ne_zero _ hq0), mul_one]

/-- Corollary 1.10.11(b): the number of nilpotent `M ∈ Mat(n, q)` is `q^{n(n-1)}`. -/
@[enumerative_combinatorics "cor_1_10_11b"]
theorem card_nilpotent (n : ℕ) :
    Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} = Fintype.card F ^ (n * (n - 1)) := by
  exact_mod_cast card_nilpotent_real F n

end EnumerativeCombinatorics
