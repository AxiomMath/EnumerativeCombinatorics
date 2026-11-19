/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PlanePartition.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Bialternant
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.PrincipalSpecialization
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka

/-!
# Hook lengths, contents and the hook-content formula (Section 7.21)

Section 7.21 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 373-376:

* Lemma 7.21.1: `∏_{u ∈ λ} [h(u)]` and `∏_{u ∈ λ} [n + c(u)]` in terms of `μ_i = λ_i + n - i`;
* Theorem 7.21.2 (the hook-content formula) for `s_λ(1, q, …, q^{n-1})`, and the note of p. 375
  expressing it as a generating function of reverse SSYT;
* Corollary 7.21.3: `s_λ(1, q, q², …) = q^{b(λ)} / ∏ [h(u)]`;
* Corollary 7.21.4: `s_λ(1ⁿ) = ∏ (n + c(u)) / h(u)`, whose zeros in `n` are integers;
* Corollary 7.21.5: `∑_T q^{maj(T)}` over the standard Young tableaux of shape `λ`;
* Corollary 7.21.6: the hook-length formula `f^λ = n! / ∏ h(u)`.

## Implementation notes

`[k] = 1 - q^k` and `[k]! = bracketFactorial X k`; these are not Chapter 1's `q`-integers. Theorem
7.21.2 is stated in `LaurentSeries ℚ`, since for `n < ℓ(λ)` its right side has factors
`1 - q^k` with `k ≤ 0` (and is `0`).

## Lemmas for Corollaries 7.21.3 and 7.21.4 of the hook-content formula

Section 7.21 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 375-376. The
lemmas used to deduce the following from the hook-content formula (Theorem 7.21.2), which enters
them as a hypothesis; the corollaries themselves are proved in this file:

* Corollary 7.21.3: `s_λ(1, q, q², …) = q^{b(λ)} / ∏_{u ∈ λ} [h(u)]`;
* Corollary 7.21.4: `s_λ(1ⁿ) = ∏_{u ∈ λ} (n + c(u)) / h(u)`, a polynomial in `n` with integer
  zeros.

For `ℓ(λ) ≤ n` the hook-content formula clears to the power series identity
`ps_n(s_λ) ∏ [h(u)] = q^{b(λ)} ∏ [n + c(u)]`. Its coefficient of `q^k` for `n > k + ℓ(λ)` is that
of `ps(s_λ) ∏ [h(u)]` on the left (the coefficients of `q^i`, `i < n`, of `ps_n(s_λ)` and `ps(s_λ)`
agree) and that of `q^{b(λ)}` on the right (each `n + c(u) > k`). Dividing each `[m]` by `1 - q`
and setting `q = 1` gives `s_λ(1ⁿ)`.

## Lemmas on the major index of standard Young tableaux (Section 7.21)

Lemmas for Corollaries 7.21.5 and 7.21.6 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 376, which are proved in this file from Corollary 7.21.3 and
Proposition 7.19.11:

* Corollary 7.21.5, `∑_T q^{maj(T)} = q^{b(λ)} [n]! / ∏_{u ∈ λ} [h(u)]`;
* Corollary 7.21.6, the hook-length formula `f^λ = n! / ∏_{u ∈ λ} h(u)`, obtained from 7.21.5 by
  dividing both sides by `(1 - q)ⁿ` and setting `q = 1`.

## Lemmas for the principal specialization of `s_λ` as a sum over reverse SSYT (p. 375)

Lemmas for the note of p. 375 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
proved in this file: the coefficient of `q^k` in `s_λ(1, q, …, q^{n-1})` is the number of reverse
SSYT of shape `λ` with entries in `{0, …, n - 1}` and entry sum `k`.

The coefficient of `x^α` in `s_λ` is `K_{λα}`, which equals the reverse Kostka number `K̂_{λα}`
(Proposition 7.10.4); specializing `x_i ↦ q^i` for `i < n` and `x_i ↦ 0` otherwise collects the
reverse SSYT of type `α` with entries below `n` into the coefficient of `q^{∑ i α_i}`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

noncomputable section

/-- The hook length of a cell of `λ` is positive. -/
theorem one_le_hookLength {μ : YoungDiagram} {u : ℕ × ℕ} (hu : u ∈ μ.cells) :
    1 ≤ hookLength μ u := by
  obtain ⟨i, j⟩ := u
  rw [YoungDiagram.mem_cells] at hu
  have h1 := μ.mem_iff_lt_rowLen.1 hu
  have h2 := μ.mem_iff_lt_colLen.1 hu
  simp only [hookLength]
  omega

/-- The row index of a cell of `λ` is less than `ℓ(λ)`. -/
theorem lt_colLen_zero_of_mem_cells {μ : YoungDiagram} {u : ℕ × ℕ} (hu : u ∈ μ.cells) :
    u.1 < μ.colLen 0 :=
  μ.mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le _) ((YoungDiagram.mem_cells _).1 hu))

/-- An index in the support of `d` is at most the weight `∑ i d_i`. -/
theorem le_sum_index_mul_of_mem_support {d : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ d.support) :
    i ≤ d.sum fun i e => i * e :=
  (Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))).trans
    (single_le_sum (f := fun j => j * d j) (fun _ _ => Nat.zero_le _) hi)

/-- The coefficients of `q^k` of `ps(s_λ)` and `ps_n(s_λ)` agree for `k < n`. -/
theorem coeff_principalSpecialization_schurFun_eq_coeff_principalSpecializationFin (R : Type*)
    [CommRing R] (μ : YoungDiagram) {n k : ℕ} (hkn : k < n) :
    PowerSeries.coeff k (principalSpecialization R (schurFun R μ)) =
      (principalSpecializationFin R n (schurFun R μ)).coeff k := by
  classical
  have hfin : (Function.support fun d : ℕ →₀ ℕ =>
      if ∀ i ∈ d.support, i < n then
        Polynomial.monomial (d.sum fun i e => i * e) (MvPowerSeries.coeff d (schurFun R μ))
      else 0).Finite := by
    refine (Iic (∑ i ∈ range n, Finsupp.single i #μ.cells)).finite_toSet.subset fun d hd => ?_
    rw [Function.mem_support] at hd
    split_ifs at hd with hs
    · obtain ⟨⟨T, hT⟩⟩ : Nonempty
          {T : SemistandardYoungTableau μ // ∀ k, tabContent T k = d k} := by
        by_contra h
        rw [not_nonempty_iff] at h
        apply hd
        change Polynomial.monomial _ ((kostka μ d : ℕ) : R) = 0
        rw [kostka, Nat.card_of_isEmpty, Nat.cast_zero, map_zero]
      rw [coe_Iic, Set.mem_Iic]
      intro i
      by_cases hi : i ∈ d.support
      · rw [Finsupp.finsetSum_apply, sum_eq_single i, Finsupp.single_eq_same, ← hT]
        · exact card_filter_le _ _
        · exact fun j _ hji => Finsupp.single_eq_of_ne hji.symm
        · exact fun h => absurd (mem_range.2 (hs i hi)) h
      · rw [Finsupp.notMem_support_iff.1 hi]
        exact Nat.zero_le _
    · exact absurd rfl hd
  rw [principalSpecialization, PowerSeries.coeff_mk, principalSpecializationFin,
    ← Polynomial.lcoeff_apply, map_finsum _ hfin]
  refine finsum_congr fun d => ?_
  by_cases hw : (d.sum fun i e => i * e) = k
  · rw [if_pos hw, if_pos fun i hi => (le_sum_index_mul_of_mem_support hi).trans_lt (hw ▸ hkn),
      Polynomial.lcoeff_apply, Polynomial.coeff_monomial, if_pos hw]
  · rw [if_neg hw]
    split_ifs
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, if_neg hw]
    · rw [map_zero]

/-- If every `a_i` exceeds `k`, the factor `∏ (1 - q^{a_i})` does not change the coefficient of
`q^k` of `q^b`. -/
theorem coeff_X_pow_mul_prod_one_sub_X_pow_of_lt {ι : Type*} (s : Finset ι) (a : ι → ℕ) (b k : ℕ)
    (ha : ∀ i ∈ s, k < a i) :
    PowerSeries.coeff k (PowerSeries.X ^ b * ∏ i ∈ s, (1 - PowerSeries.X ^ a i) : PowerSeries ℚ) =
      PowerSeries.coeff k (PowerSeries.X ^ b : PowerSeries ℚ) := by
  obtain ⟨c, hc⟩ : (PowerSeries.X : PowerSeries ℚ) ^ (k + 1) ∣
      ∏ i ∈ s, (1 - PowerSeries.X ^ a i) - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_one]
    refine prod_eq_one fun i hi => ?_
    rw [map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (ha i hi))), sub_zero]
  rw [eq_add_of_sub_eq hc, mul_add, map_add, mul_one, ← mul_assoc, ← pow_add,
    PowerSeries.coeff_X_pow_mul', if_neg (by omega), zero_add]

/-- `1 - q^m = (1 - q)(1 + q + ⋯ + q^{m-1})`, factored out of a product. -/
theorem prod_one_sub_X_pow_eq_pow_card_mul_prod_sum_range {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∏ i ∈ s, (1 - Polynomial.X ^ a i : Polynomial ℚ) =
      (1 - Polynomial.X) ^ #s * ∏ i ∈ s, ∑ j ∈ range (a i), Polynomial.X ^ j := by
  simp_rw [← mul_neg_geom_sum]
  rw [prod_mul_distrib, prod_const]

/-- The product of the hook lengths of `λ` is nonzero. -/
theorem prod_hookLength_ne_zero (μ : YoungDiagram) :
    ∏ u ∈ μ.cells, (hookLength μ u : ℚ) ≠ 0 :=
  prod_ne_zero_iff.2 fun u hu => by
    have := one_le_hookLength hu
    positivity

variable (h_thm_7_21_2 : ∀ (μ : YoungDiagram) (n : ℕ), 1 ≤ n →
    HahnSeries.ofPowerSeries ℤ ℚ
        ((principalSpecializationFin ℚ n (schurFun ℚ μ) : Polynomial ℚ) : PowerSeries ℚ) =
      (HahnSeries.single (rowIndexSum μ : ℤ) (1 : ℚ) : LaurentSeries ℚ) *
        ∏ u ∈ μ.cells, (1 - HahnSeries.single ((n : ℤ) + cellContent u) (1 : ℚ)) /
          (1 - HahnSeries.single (hookLength μ u : ℤ) (1 : ℚ)))

include h_thm_7_21_2

/-- The hook-content formula with cleared denominators, for `ℓ(λ) ≤ n`:
`ps_n(s_λ) ∏_{u ∈ λ} [h(u)] = q^{b(λ)} ∏_{u ∈ λ} [n + c(u)]` in `ℚ[[q]]`. -/
theorem coe_principalSpecializationFin_schurFun_mul_prod_hookLength (μ : YoungDiagram) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : μ.colLen 0 ≤ n) :
    ((principalSpecializationFin ℚ n (schurFun ℚ μ) : Polynomial ℚ) : PowerSeries ℚ) *
        ∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u) =
      PowerSeries.X ^ rowIndexSum μ * ∏ u ∈ μ.cells, (1 - PowerSeries.X ^ (n + u.2 - u.1)) := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)
  simp only [map_mul, map_prod, map_sub, map_one, HahnSeries.ofPowerSeries_X_pow]
  rw [h_thm_7_21_2 μ n hn1, mul_assoc, ← prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun u hu => ?_)
  have hh := one_le_hookLength hu
  have hu1 := lt_colLen_zero_of_mem_cells hu
  have hB : (1 - HahnSeries.single (hookLength μ u : ℤ) (1 : ℚ) : LaurentSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (fun x : LaurentSeries ℚ => x.coeff 0) h
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_single, if_true,
      HahnSeries.coeff_zero] at this
    rw [if_neg (by omega)] at this
    norm_num at this
  rw [div_mul_cancel₀ _ hB, cellContent]
  congr 3
  push_cast [show u.1 ≤ n + u.2 by omega]
  ring

/-- The polynomial form of `coe_principalSpecializationFin_schurFun_mul_prod_hookLength`. -/
theorem principalSpecializationFin_schurFun_mul_prod_hookLength (μ : YoungDiagram) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : μ.colLen 0 ≤ n) :
    principalSpecializationFin ℚ n (schurFun ℚ μ) *
        ∏ u ∈ μ.cells, (1 - Polynomial.X ^ hookLength μ u) =
      Polynomial.X ^ rowIndexSum μ * ∏ u ∈ μ.cells, (1 - Polynomial.X ^ (n + u.2 - u.1)) := by
  have e := map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) (ι := ℕ × ℕ)
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at e
  apply Polynomial.coe_injective ℚ
  simpa [e] using coe_principalSpecializationFin_schurFun_mul_prod_hookLength h_thm_7_21_2 μ hn1 hn

/-- `ps_n(s_λ) = 0` for `1 ≤ n < ℓ(λ)`: the factor `[n + c(u)]` of the cell `u = (n, 0)` is
`[0] = 0`. -/
theorem principalSpecializationFin_schurFun_eq_zero_of_lt_colLen (μ : YoungDiagram) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n < μ.colLen 0) :
    principalSpecializationFin ℚ n (schurFun ℚ μ) = 0 := by
  have h := h_thm_7_21_2 μ n hn1
  rw [prod_eq_zero ((YoungDiagram.mem_cells _).2 (μ.mem_iff_lt_colLen.2 hn))
    (by simp [cellContent]), mul_zero, ← map_zero (HahnSeries.ofPowerSeries ℤ ℚ)] at h
  exact Polynomial.coe_eq_zero_iff.1 (HahnSeries.ofPowerSeries_injective h)

end

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

noncomputable section

/-- The descent set of a standard tableau of shape `λ/∅` is that of the corresponding standard
Young tableau of shape `λ`. -/
theorem sytMaj_eq_sum_sytDescentSet_skewStandardEquivOfBot (μ : YoungDiagram)
    (T : SkewStandardYoungTableau μ ⊥) :
    sytMaj T = ∑ i ∈ sytDescentSet (skewStandardEquivOfBot μ T), i := by
  simp only [sytMaj, skewSytDescentSet, sytDescentSet, YoungDiagram.cells_bot, sdiff_empty]
  rfl

/-- The generating function of the major index over the standard Young tableaux of shape `λ`,
as a sum of monomials. -/
theorem mk_card_sum_sytDescentSet_eq_sum_X_pow_sytMaj (μ : YoungDiagram) :
    PowerSeries.mk (fun k => (Nat.card {T : StandardYoungTableau μ //
        ∑ i ∈ sytDescentSet T, i = k} : ℚ)) =
      ∑ T : SkewStandardYoungTableau μ ⊥, PowerSeries.X ^ sytMaj T := by
  classical
  ext k
  rw [PowerSeries.coeff_mk, map_sum]
  simp only [PowerSeries.coeff_X_pow, sytMaj_eq_sum_sytDescentSet_skewStandardEquivOfBot]
  rw [Finset.sum_boole, ← Nat.card_eq_finsetCard]
  congr 1
  exact Nat.card_congr <| (skewStandardEquivOfBot μ).symm.subtypeEquiv fun T => by
    simp [eq_comm]

/-- `[k]! = (1 - q)^k [1]_q [2]_q ⋯ [k]_q`, with `[i]_q = 1 + q + ⋯ + q^{i-1}`. -/
theorem bracketFactorial_eq_pow_mul_prod_sum_range {A : Type*} [CommRing A] (x : A) (k : ℕ) :
    bracketFactorial x k = (1 - x) ^ k * ∏ i ∈ range k, ∑ j ∈ range (i + 1), x ^ j := by
  simp only [bracketFactorial, ← mul_neg_geom_sum, prod_mul_distrib, prod_const, card_range]

/-- `∏_{u ∈ λ} (1 - q^{h(u)}) = (1 - q)^{|λ|} ∏_{u ∈ λ} [h(u)]_q`. -/
theorem prod_one_sub_pow_hookLength_eq_pow_mul_prod_sum_range {A : Type*} [CommRing A] (x : A)
    (μ : YoungDiagram) :
    ∏ u ∈ μ.cells, (1 - x ^ hookLength μ u) =
      (1 - x) ^ μ.cells.card * ∏ u ∈ μ.cells, ∑ j ∈ range (hookLength μ u), x ^ j := by
  simp only [← mul_neg_geom_sum, prod_mul_distrib, prod_const]

end

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

noncomputable section

namespace SkewReverseTableau

variable {lam μ : YoungDiagram}

/-- A reverse tableau is determined by its entries. -/
theorem ext {T T' : SkewReverseTableau lam μ} (h : T.entry = T'.entry) : T = T' := by
  cases T
  cases T'
  cases h
  rfl

/-- On a straight shape the type counts the cells of `λ` with a given entry. -/
theorem content_bot_eq_card_filter (T : SkewReverseTableau lam ⊥) (k : ℕ) :
    T.content k = #{u ∈ lam.cells | T.entry u.1 u.2 = k} := by
  simp [content, YoungDiagram.cells_bot]

/-- The type of a reverse tableau of straight shape, as a finitely supported function. -/
def contentFinsupp (T : SkewReverseTableau lam ⊥) : ℕ →₀ ℕ :=
  Finsupp.onFinset (lam.cells.image fun u => T.entry u.1 u.2) T.content fun k hk => by
    rw [content_bot_eq_card_filter, Ne, card_eq_zero, filter_eq_empty_iff] at hk
    push Not at hk
    obtain ⟨u, hu, rfl⟩ := hk
    exact mem_image_of_mem _ hu

/-- The value of `contentFinsupp` at `k` is the number of entries of `T` equal to `k`. -/
theorem contentFinsupp_apply (T : SkewReverseTableau lam ⊥) (k : ℕ) :
    T.contentFinsupp k = T.content k :=
  rfl

/-- The weight `∑ i α_i` of the type of `T` is the sum of the entries of `T`. -/
theorem sum_contentFinsupp_mul_eq_sum_entry (T : SkewReverseTableau lam ⊥) :
    (T.contentFinsupp.sum fun i e => i * e) = ∑ u ∈ lam.cells, T.entry u.1 u.2 := by
  rw [contentFinsupp, Finsupp.onFinset_sum _ (fun _ => mul_zero _),
    sum_comp (fun i => i) fun u : ℕ × ℕ => T.entry u.1 u.2]
  refine sum_congr rfl fun i _ => ?_
  rw [content_bot_eq_card_filter, smul_eq_mul, mul_comm]

end SkewReverseTableau

open SkewReverseTableau

/-- The Kostka number `K_{λα}` is the skew Kostka number `K_{λ/∅, α}`. -/
theorem kostka_eq_skewKostka_bot (lam : YoungDiagram) (α : ℕ →₀ ℕ) :
    kostka lam α = skewKostka lam ⊥ α :=
  (skewKostka_bot lam α).symm

/-- The coefficient of `x^α` in `s_λ` is `K_{λα}`. -/
theorem coeff_schurFun_eq_kostka (R : Type*) [CommRing R] (lam : YoungDiagram) (α : ℕ →₀ ℕ) :
    MvPowerSeries.coeff α (schurFun R lam) = kostka lam α :=
  rfl

/-- Reverse tableaux of shape `λ` with entries below `n`. -/
abbrev BoundedReverseTableau (lam : YoungDiagram) (n : ℕ) : Type :=
  {T : SkewReverseTableau lam ⊥ // ∀ u ∈ lam.cells, T.entry u.1 u.2 < n}

/-- There are finitely many reverse tableaux of shape `λ` with entries below `n`. -/
instance instFiniteBoundedReverseTableau (lam : YoungDiagram) (n : ℕ) :
    Finite (BoundedReverseTableau lam n) := by
  refine Finite.of_injective (fun T : BoundedReverseTableau lam n => fun u : lam.cells =>
    (⟨T.1.entry u.1.1 u.1.2, T.2 u.1 u.2⟩ : Fin n)) fun T T' h => ?_
  refine Subtype.ext (ext (funext₂ fun i j => ?_))
  by_cases hij : (i, j) ∈ lam.cells
  · exact congrArg Fin.val (congrFun h ⟨(i, j), hij⟩)
  · rw [T.1.zeros' (Or.inl hij), T'.1.zeros' (Or.inl hij)]

/-- An entry of a reverse tableau lies in the support of its type. -/
theorem entry_mem_support_contentFinsupp {lam : YoungDiagram} (T : SkewReverseTableau lam ⊥)
    {u : ℕ × ℕ} (hu : u ∈ lam.cells) : T.entry u.1 u.2 ∈ T.contentFinsupp.support := by
  rw [Finsupp.mem_support_iff, contentFinsupp_apply, content_bot_eq_card_filter, Ne, card_eq_zero,
    filter_eq_empty_iff]
  push Not
  exact ⟨u, hu, rfl⟩

/-- For `α` supported below `n`, `K_{λα}` counts the reverse tableaux with entries below `n` of
type `α`. -/
theorem kostka_eq_card_filter_contentFinsupp {μ : YoungDiagram} {n : ℕ}
    [Fintype (BoundedReverseTableau μ n)] (α : ℕ →₀ ℕ) (hα : ∀ i ∈ α.support, i < n) :
    kostka μ α = #{T : BoundedReverseTableau μ n | T.1.contentFinsupp = α} := by
  rw [kostka_eq_skewKostka_bot, ← reverseKostka_eq_skewKostka, reverseKostka,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun T => ⟨⟨T.1, fun u hu => hα _ ?_⟩, Finsupp.ext T.2⟩
      invFun := fun T => ⟨T.1.1, fun k => DFunLike.congr_fun T.2 k⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := entry_mem_support_contentFinsupp T.1 hu
  rwa [show T.1.contentFinsupp = α from Finsupp.ext T.2] at this

end

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

noncomputable section

/-- A product over the cells of a diagram with at most `n` rows, taken row by row. -/
theorem prod_cells_eq_prod_range_prod_range_rowLen {M : Type*} [CommMonoid M] (μ : YoungDiagram)
    (n : ℕ) (hn : μ.colLen 0 ≤ n) (f : ℕ × ℕ → M) :
    ∏ u ∈ μ.cells, f u = ∏ i ∈ range n, ∏ j ∈ range (μ.rowLen i), f (i, j) := by
  refine prod_finset_product _ _ _ fun p => ?_
  rw [YoungDiagram.mem_cells, mem_range, mem_range, ← YoungDiagram.mem_iff_lt_rowLen]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  have := YoungDiagram.mem_iff_lt_colLen.mp h
  have := μ.colLen_anti 0 p.2 (Nat.zero_le _)
  omega

/-- The hook lengths of row `i` together with the differences `μ_i - μ_k` (`i < k < n`) are
exactly `1, …, μ_i`, where `μ_i = λ_i + n - (i + 1)` (`0`-based). -/
private theorem image_hookLength_union_image_sub (μ : YoungDiagram) (n : ℕ)
    (hn : μ.colLen 0 ≤ n) {i : ℕ} (hi : i < n) :
    Disjoint ((range (μ.rowLen i)).image fun j => hookLength μ (i, j))
        ((Ioo i n).image fun k => μ.rowLen i + n - (i + 1) - (μ.rowLen k + n - (k + 1))) ∧
      ((range (μ.rowLen i)).image fun j => hookLength μ (i, j)) ∪
          ((Ioo i n).image fun k => μ.rowLen i + n - (i + 1) - (μ.rowLen k + n - (k + 1))) =
        Ico 1 (μ.rowLen i + n - (i + 1) + 1) ∧
      Set.InjOn (fun j => hookLength μ (i, j)) (range (μ.rowLen i)) ∧
      Set.InjOn (fun k => μ.rowLen i + n - (i + 1) - (μ.rowLen k + n - (k + 1))) (Ioo i n) := by
  -- facts about the cell `(i, j)` of row `i`
  have hcell : ∀ j, j < μ.rowLen i → i < μ.colLen j ∧ μ.colLen j ≤ n := fun j hj =>
    ⟨YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj),
      (μ.colLen_anti 0 j (Nat.zero_le _)).trans hn⟩
  have hinjA : Set.InjOn (fun j => hookLength μ (i, j)) (range (μ.rowLen i)) := by
    intro j₁ hj₁ j₂ hj₂ h
    simp only [coe_range, Set.mem_Iio, hookLength] at hj₁ hj₂ h
    obtain ⟨h₁, -⟩ := hcell j₁ hj₁
    obtain ⟨h₂, -⟩ := hcell j₂ hj₂
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · have := μ.colLen_anti j₁ j₂ hlt.le
      omega
    · exact heq
    · have := μ.colLen_anti j₂ j₁ hgt.le
      omega
  have hinjB : Set.InjOn (fun k => μ.rowLen i + n - (i + 1) - (μ.rowLen k + n - (k + 1)))
      (Ioo i n) := by
    intro k₁ hk₁ k₂ hk₂ h
    simp only [coe_Ioo, Set.mem_Ioo] at hk₁ hk₂ h
    have := μ.rowLen_anti i k₁ hk₁.1.le
    have := μ.rowLen_anti i k₂ hk₂.1.le
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · have := μ.rowLen_anti k₁ k₂ hlt.le
      omega
    · exact heq
    · have := μ.rowLen_anti k₂ k₁ hgt.le
      omega
  have hdisj : Disjoint ((range (μ.rowLen i)).image fun j => hookLength μ (i, j))
      ((Ioo i n).image fun k => μ.rowLen i + n - (i + 1) - (μ.rowLen k + n - (k + 1))) := by
    rw [disjoint_left]
    simp only [mem_image, mem_range, mem_Ioo, not_exists, not_and]
    rintro _ ⟨j, hj, rfl⟩ k hk h
    obtain ⟨h₁, h₂⟩ := hcell j hj
    have hik := μ.rowLen_anti i k hk.1.le
    have hiff : j < μ.rowLen k ↔ k < μ.colLen j := by
      rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
    simp only [hookLength] at h
    by_cases hkj : k < μ.colLen j
    · have := hiff.mpr hkj
      omega
    · have := mt hiff.mp hkj
      omega
  refine ⟨hdisj, eq_of_subset_of_card_le ?_ ?_, hinjA, hinjB⟩
  · intro x hx
    simp only [mem_union, mem_image, mem_range, mem_Ioo] at hx
    rw [mem_Ico]
    rcases hx with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
    · obtain ⟨h₁, h₂⟩ := hcell j hj
      simp only [hookLength]
      omega
    · have := μ.rowLen_anti i k hk.1.le
      omega
  · rw [card_union_of_disjoint hdisj, card_image_of_injOn hinjA, card_image_of_injOn hinjB,
      card_range, Nat.card_Ioo, Nat.card_Ico]
    omega

/-- `1 - q^k` has constant coefficient `1` for `k ≠ 0`. -/
theorem constantCoeff_one_sub_X_pow_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.constantCoeff (1 - PowerSeries.X ^ k : PowerSeries ℚ) = 1 := by
  simp [zero_pow hk]

/-- The products of Lemma 7.21.1 have invertible constant coefficient. -/
private lemma constantCoeff_prod_shiftedRows_ne_zero (μ : YoungDiagram) (n : ℕ) :
    PowerSeries.constantCoeff (∏ i ∈ range n, ∏ j ∈ Ioo i n, (1 - PowerSeries.X ^
      (μ.rowLen i + n - (i + 1) - (μ.rowLen j + n - (j + 1))) : PowerSeries ℚ)) ≠ 0 := by
  rw [map_prod]
  refine prod_ne_zero_iff.mpr fun i hi => ?_
  rw [map_prod]
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  simp only [Finset.mem_range, Finset.mem_Ioo] at hi hj
  have := μ.rowLen_anti i j hj.1.le
  rw [constantCoeff_one_sub_X_pow_of_ne_zero (by omega)]
  exact one_ne_zero

/-- **Lemma 7.21.1, (7.101)** (p. 373). Let `λ = (λ_1, …, λ_n) ∈ Par` (that is, `ℓ(λ) ≤ n`, the
hypothesis `μ.colLen 0 ≤ n`) and `μ_i = λ_i + n - i`. With `[k] = 1 - q^k` and
`[k]! = [1][2]⋯[k]` (`bracketFactorial`),
`∏_{u ∈ λ} [h(u)] = ∏_{i=1}^{n} [μ_i]! / ∏_{1 ≤ i < j ≤ n} [μ_i - μ_j]`.
The numerator is printed `∏_{i ≥ 1}`; `μ_i` is defined only for `i ≤ n` (misprint M3).
Indices are `0`-based: `μ.rowLen i + n - (i + 1)` is the book's `μ_{i+1} = λ_{i+1} + n - (i + 1)`,
and `j ∈ Ioo i n` runs over the book's `i + 1 < j + 1 ≤ n`; the subtraction `μ_i - μ_j` is exact
since `μ_i > μ_j` for `i < j`. The denominator has constant coefficient `1`, so `⁻¹` is the
inverse in `PowerSeries ℚ`. -/
@[enumerative_combinatorics "lem_7_21_1a"]
theorem prod_one_sub_X_pow_hookLength (μ : YoungDiagram) (n : ℕ) (hn : μ.colLen 0 ≤ n) :
    ∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u : PowerSeries ℚ) =
      (∏ i ∈ range n, bracketFactorial (PowerSeries.X : PowerSeries ℚ)
          (μ.rowLen i + n - (i + 1))) *
        (∏ i ∈ range n, ∏ j ∈ Ioo i n, (1 - PowerSeries.X ^
          (μ.rowLen i + n - (i + 1) - (μ.rowLen j + n - (j + 1))) : PowerSeries ℚ))⁻¹ := by
  set D : PowerSeries ℚ := ∏ i ∈ range n, ∏ j ∈ Ioo i n, (1 - PowerSeries.X ^
    (μ.rowLen i + n - (i + 1) - (μ.rowLen j + n - (j + 1))))
  have hD : PowerSeries.constantCoeff D ≠ 0 := constantCoeff_prod_shiftedRows_ne_zero μ n
  have key : (∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u : PowerSeries ℚ)) * D =
      ∏ i ∈ range n, bracketFactorial (PowerSeries.X : PowerSeries ℚ)
        (μ.rowLen i + n - (i + 1)) := by
    -- `[k]!` as the product of `[x]` over `x ∈ [1, k]`
    have hIco (k : ℕ) : bracketFactorial (PowerSeries.X : PowerSeries ℚ) k =
        ∏ x ∈ Ico 1 (k + 1), (1 - PowerSeries.X ^ x) := by
      rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel, bracketFactorial]
      exact prod_congr rfl fun x _ => by rw [add_comm 1 x]
    rw [prod_cells_eq_prod_range_prod_range_rowLen μ n hn, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hdisj, hunion, hinjA, hinjB⟩ :=
      image_hookLength_union_image_sub μ n hn (mem_range.mp hi)
    rw [hIco, ← hunion, prod_union hdisj, prod_image hinjA, prod_image hinjB]
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel D hD, mul_one]

/-- **Lemma 7.21.1, (7.102)** (p. 373). Let `λ = (λ_1, …, λ_n) ∈ Par` (that is, `ℓ(λ) ≤ n`, the
hypothesis `μ.colLen 0 ≤ n`) and `μ_i = λ_i + n - i`. With `[k] = 1 - q^k` and
`[k]! = [1][2]⋯[k]` (`bracketFactorial`),
`∏_{u ∈ λ} [n + c(u)] = ∏_{i=1}^{n} [μ_i]! / [n - i]!`.
Indices are `0`-based: a cell `u = (u.1, u.2)` is the book's `(u.1 + 1, u.2 + 1)`, so
`n + c(u) = n + u.2 - u.1`; this natural-number subtraction is exact because `u.1 < ℓ(λ) ≤ n`.
`μ.rowLen i + n - (i + 1)` is the book's `μ_{i+1}` and `n - (i + 1)` its `n - (i + 1)`. Each
`[n - i]!` has constant coefficient `1`, so `⁻¹` is the inverse in `PowerSeries ℚ`. -/
@[enumerative_combinatorics "lem_7_21_1b"]
theorem prod_one_sub_X_pow_add_cellContent (μ : YoungDiagram) (n : ℕ) (hn : μ.colLen 0 ≤ n) :
    ∏ u ∈ μ.cells, (1 - PowerSeries.X ^ (n + u.2 - u.1) : PowerSeries ℚ) =
      ∏ i ∈ range n, bracketFactorial (PowerSeries.X : PowerSeries ℚ)
          (μ.rowLen i + n - (i + 1)) *
        (bracketFactorial (PowerSeries.X : PowerSeries ℚ) (n - (i + 1)))⁻¹ := by
  rw [prod_cells_eq_prod_range_prod_range_rowLen μ n hn]
  refine prod_congr rfl fun i hi => ?_
  have hi : i < n := mem_range.mp hi
  have hF : PowerSeries.constantCoeff
      (bracketFactorial (PowerSeries.X : PowerSeries ℚ) (n - (i + 1))) ≠ 0 := by
    simp [bracketFactorial, map_prod, PowerSeries.constantCoeff_X]
  rw [show μ.rowLen i + n - (i + 1) = n - (i + 1) + μ.rowLen i by omega, bracketFactorial,
    prod_range_add, ← bracketFactorial, mul_comm (bracketFactorial _ _), mul_assoc,
    PowerSeries.mul_inv_cancel _ hF, mul_one]
  exact prod_congr rfl fun j _ => by congr 2; omega

/-- `ps_n(f)` is the substitution `x_{i+1} ↦ q^i` in a polynomial `p` whose power series is the
restriction `r_n(f)`. -/
theorem principalSpecializationFin_eq_aeval_of_coe_eq {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPowerSeries ℕ R} {p : MvPolynomial (Fin n) R}
    (hp : (p : MvPowerSeries (Fin n) R) = restrictVars R n f) :
    principalSpecializationFin R n f =
      MvPolynomial.aeval (fun i : Fin n => (Polynomial.X : Polynomial R) ^ (i : ℕ)) p := by
  classical
  have hc (e : Fin n →₀ ℕ) :
      p.coeff e = MvPowerSeries.coeff (e.embDomain Fin.valEmbedding) f := by
    rw [← MvPolynomial.coeff_coe, hp, restrictVars, MvPowerSeries.coeff_killCompl]
  let emb : (Fin n →₀ ℕ) ↪ (ℕ →₀ ℕ) :=
    ⟨fun e => e.embDomain Fin.valEmbedding, Finsupp.embDomain_injective _⟩
  unfold principalSpecializationFin
  rw [finsum_eq_sum_of_support_subset _ (s := p.support.map emb)]
  · rw [Finset.sum_map]
    conv_rhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hsupp : ∀ i ∈ (emb e).support, i < n := by
      intro i hi
      simp only [emb, Function.Embedding.coeFn_mk, Finsupp.support_embDomain, Finset.mem_map,
        Fin.valEmbedding_apply] at hi
      obtain ⟨j, -, rfl⟩ := hi
      exact j.2
    rw [if_pos hsupp, MvPolynomial.aeval_monomial, hc e, Polynomial.algebraMap_eq,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    simp only [emb, Function.Embedding.coeFn_mk]
    rw [Finsupp.sum_embDomain]
    simp only [Finsupp.prod, Finsupp.sum, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      Fin.valEmbedding_apply]
  · intro d hd
    rw [Function.mem_support] at hd
    split_ifs at hd with h
    · rw [Ne, Polynomial.monomial_eq_zero_iff] at hd
      have hrange : (d.support : Set ℕ) ⊆ Set.range Fin.valEmbedding := fun i hi =>
        ⟨⟨i, h i hi⟩, rfl⟩
      rw [Finset.coe_map, Set.mem_image]
      refine ⟨Finsupp.comapDomain Fin.valEmbedding d Fin.valEmbedding.injective.injOn, ?_,
        Finsupp.embDomain_comapDomain hrange⟩
      rwa [Finset.mem_coe, MvPolynomial.mem_support_iff, hc,
        Finsupp.embDomain_comapDomain hrange]
    · exact absurd rfl hd

/-- The alternant `a_α` at `(1, x, …, x^{n-1})` is the Vandermonde determinant of
`(x^{α_1}, …, x^{α_n})`. -/
theorem aeval_pow_alternant {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}
    (x : A) (α : Fin n → ℕ) :
    MvPolynomial.aeval (fun i : Fin n => x ^ (i : ℕ)) (alternant R α) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (x ^ α j - x ^ α i) := by
  rw [← Matrix.det_vandermonde, Matrix.det_apply, alternant, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, MvPolynomial.aeval_monomial, map_one, one_mul, Int.cast_smul_eq_zsmul,
    Units.smul_def, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finsupp.coe_equivFunOnFinite_symm, Function.comp_apply,
    Matrix.vandermonde_apply, ← pow_mul, mul_comm]

/-- For a strictly decreasing `α`, each factor `x^{α_j} - x^{α_i}` (`i < j`) of the Vandermonde
product is `x^{α_j} (1 - x^{α_i - α_j})`. -/
private lemma prod_pow_sub_pow_eq' {A : Type*} [CommRing A] {n : ℕ} (x : A) (α : Fin n → ℕ)
    (hα : ∀ i j, i < j → α j ≤ α i) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (x ^ α j - x ^ α i) =
      x ^ (∑ i : Fin n, ∑ j ∈ Ioi i, α j) * ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - x ^ (α i - α j)) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (hα i j (Finset.mem_Ioi.mp hj))]

/-- Reindex a product over the pairs `i < j` of `Fin n` by natural numbers. -/
@[to_additive /-- Reindex a sum over the pairs `i < j` of `Fin n` by natural numbers. -/]
theorem prod_fin_prod_Ioi_eq_prod_range_prod_Ioo {M : Type*} [CommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → M) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, f i j = ∏ i ∈ range n, ∏ j ∈ Ioo i n, f i j := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Ioo i n, f i j)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Fin.map_valEmbedding_Ioi, Finset.prod_map]
  rfl

/-- `b(λ) = ∑_{i < j} λ_j`, the pairs running over `0 ≤ i < j < n`, when `ℓ(λ) ≤ n`. -/
private lemma sum_fin_Ioi_rowLen {μ : YoungDiagram} {n : ℕ} (hn : μ.colLen 0 ≤ n) :
    ∑ i : Fin n, ∑ j ∈ Ioi i, μ.rowLen j = rowIndexSum μ := by
  classical
  rw [sum_fin_sum_Ioi_eq_sum_range_sum_Ioo n fun _ j => μ.rowLen j,
    Finset.sum_comm' (t' := range n) (s' := range) (by
      intro i j
      simp only [Finset.mem_range, Finset.mem_Ioo]
      omega)]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [rowIndexSum, ← Finset.sum_fiberwise_of_maps_to (t := range n) (g := Prod.fst)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2, Finset.sum_const,
      smul_eq_mul, mul_comm, μ.rowLen_eq_card]
    rfl
  · exact fun u hu => Finset.mem_range.2 ((lt_colLen_zero_of_mem_cells hu).trans_le hn)

/-- The embedding `ℚ[[q]] → ℚ((q))` commutes with the inverse of an invertible series. -/
theorem ofPowerSeries_inv_of_constantCoeff_ne_zero {φ : PowerSeries ℚ}
    (h : PowerSeries.constantCoeff φ ≠ 0) :
    HahnSeries.ofPowerSeries ℤ ℚ φ⁻¹ = (HahnSeries.ofPowerSeries ℤ ℚ φ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, PowerSeries.mul_inv_cancel _ h, map_one])

/-- The polynomial `ps_n(f) = p(1, q, …, q^{n-1})`, read in `ℚ((q))`. -/
private lemma ofPowerSeries_coe_aeval {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    HahnSeries.ofPowerSeries ℤ ℚ
        ((MvPolynomial.aeval (fun i : Fin n => (Polynomial.X : Polynomial ℚ) ^ (i : ℕ)) p :
          Polynomial ℚ) : PowerSeries ℚ) =
      MvPolynomial.aeval
        (fun i : Fin n => HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X ^ (i : ℕ)) p := by
  let ψ : Polynomial ℚ →+* LaurentSeries ℚ :=
    (HahnSeries.ofPowerSeries ℤ ℚ).comp Polynomial.coeToPowerSeries.ringHom
  change ψ (MvPolynomial.eval₂ (algebraMap ℚ (Polynomial ℚ))
    (fun i : Fin n => (Polynomial.X : Polynomial ℚ) ^ (i : ℕ)) p) = _
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · exact RingHom.ext_rat _ _
  · funext i
    simp [ψ]

/-- The bialternant formula at `(1, x, …, x^{n-1})`, with the common power of `x` cancelled. -/
theorem pow_rowIndexSum_mul_prod_shiftedRows_eq {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ A] {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n) {x : A} (hx0 : x ≠ 0) :
    x ^ rowIndexSum μ *
        ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - x ^ (shiftedRows n μ i - shiftedRows n μ j)) =
      (∏ i : Fin n, ∏ j ∈ Ioi i, (1 - x ^ (staircase n i - staircase n j))) *
        MvPolynomial.aeval (fun i : Fin n => x ^ (i : ℕ)) (schurPoly ℚ n μ) := by
  have hs (i j : Fin n) (hij : i < j) : shiftedRows n μ j ≤ shiftedRows n μ i := by
    have := μ.rowLen_anti i j hij.le
    simp only [shiftedRows, staircase]
    omega
  have ht (i j : Fin n) (hij : i < j) : staircase n j ≤ staircase n i := by
    simp only [staircase]
    omega
  have hbi := congrArg (MvPolynomial.aeval fun i : Fin n => x ^ (i : ℕ))
    (alternant_shiftedRows_eq_mul_schurPoly ℚ hμ)
  rw [map_mul, aeval_pow_alternant, aeval_pow_alternant, prod_pow_sub_pow_eq' x _ hs,
    prod_pow_sub_pow_eq' x _ ht] at hbi
  have hA : ∑ i : Fin n, ∑ j ∈ Ioi i, shiftedRows n μ j =
      rowIndexSum μ + ∑ i : Fin n, ∑ j ∈ Ioi i, staircase n j := by
    simp only [shiftedRows, Finset.sum_add_distrib, sum_fin_Ioi_rowLen hμ]
  rw [hA, pow_add, mul_comm (x ^ rowIndexSum μ), mul_assoc, mul_assoc] at hbi
  exact mul_left_cancel₀ (pow_ne_zero _ hx0) hbi

/-- The shifted-rows Vandermonde factor at `(1, q, …, q^{n-1})`, as a power series. -/
private lemma prod_shiftedRows_eq_ofPowerSeries (μ : YoungDiagram) (n : ℕ) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X ^
      (shiftedRows n μ i - shiftedRows n μ j)) =
      HahnSeries.ofPowerSeries ℤ ℚ (∏ i ∈ range n, ∏ j ∈ Ioo i n, (1 - PowerSeries.X ^
        (μ.rowLen i + n - (i + 1) - (μ.rowLen j + n - (j + 1))))) := by
  refine (prod_fin_prod_Ioi_eq_prod_range_prod_Ioo n fun a b =>
    (1 - HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X ^
    (μ.rowLen a + (n - 1 - a) - (μ.rowLen b + (n - 1 - b))))).trans ?_
  rw [map_prod]
  refine prod_congr rfl fun i hi => ?_
  rw [map_prod]
  refine prod_congr rfl fun j hj => ?_
  rw [map_sub, map_one, map_pow]
  simp only [Finset.mem_range, Finset.mem_Ioo] at hi hj
  congr 2
  omega

/-- The staircase Vandermonde factor at `(1, q, …, q^{n-1})` is `∏_i [n - 1 - i]!`. -/
private lemma prod_staircase_eq_ofPowerSeries (n : ℕ) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X ^
      (staircase n i - staircase n j)) =
      ∏ i ∈ range n, HahnSeries.ofPowerSeries ℤ ℚ
        (bracketFactorial PowerSeries.X (n - (i + 1))) := by
  refine (prod_fin_prod_Ioi_eq_prod_range_prod_Ioo n fun a b =>
    (1 - HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X ^ ((n - 1 - a) - (n - 1 - b)))).trans ?_
  refine prod_congr rfl fun i hi => ?_
  rw [← Finset.Ico_add_one_left_eq_Ioo, Finset.prod_Ico_eq_prod_range, bracketFactorial,
    map_prod]
  refine prod_congr rfl fun k hk => ?_
  rw [map_sub, map_one, map_pow]
  rw [Finset.mem_range] at hi hk
  congr 2
  omega

/-- The factor of a cell `u` in the hook-content product, read in `ℚ[[q]]`. -/
private lemma one_sub_single_div_eq_ofPowerSeries {μ : YoungDiagram} {n : ℕ} {u : ℕ × ℕ}
    (hμ : μ.colLen 0 ≤ n) (hu : u ∈ μ.cells) :
    ((1 - HahnSeries.single ((n : ℤ) + cellContent u) (1 : ℚ)) /
        (1 - HahnSeries.single (hookLength μ u : ℤ) (1 : ℚ)) : LaurentSeries ℚ) =
      HahnSeries.ofPowerSeries ℤ ℚ (1 - PowerSeries.X ^ (n + u.2 - u.1)) /
        HahnSeries.ofPowerSeries ℤ ℚ (1 - PowerSeries.X ^ hookLength μ u) := by
  have h1 : (n : ℤ) + cellContent u = ((n + u.2 - u.1 : ℕ) : ℤ) := by
    have := lt_colLen_zero_of_mem_cells hu
    unfold cellContent
    omega
  rw [h1, map_sub (HahnSeries.ofPowerSeries ℤ ℚ), map_sub (HahnSeries.ofPowerSeries ℤ ℚ),
    map_one (HahnSeries.ofPowerSeries ℤ ℚ), HahnSeries.ofPowerSeries_X_pow,
    HahnSeries.ofPowerSeries_X_pow]

/-- **Theorem 7.21.2** (the hook-content formula, p. 374). For `λ ∈ Par` and `n ∈ ℙ`,
`s_λ(1, q, …, q^{n-1}) = q^{b(λ)} ∏_{u ∈ λ} [n + c(u)] / [h(u)]`, with `[k] = 1 - q^k`.

The identity is read in the field `ℚ((q))` of Laurent series, where it holds as printed for every
`n ∈ ℙ`: for `n < ℓ(λ)` some factors `[n + c(u)]` have `n + c(u) < 0`, and the cell `(n + 1, 1)`
(`0`-based `(n, 0)`) gives `[0] = 0`, so both sides vanish. The polynomial `ps_n(s_λ)` enters
through `ℚ[q] → ℚ[[q]] → ℚ((q))`; the division is that of the field `ℚ((q))` (each `h(u) ≥ 1`).
Cells are `0`-based (`hookLength`, `cellContent`, `rowIndexSum`). -/
@[enumerative_combinatorics "thm_7_21_2"]
theorem principalSpecializationFin_schurFun_eq_prod_hook_content (μ : YoungDiagram) (n : ℕ)
    (hn : 1 ≤ n) :
    HahnSeries.ofPowerSeries ℤ ℚ
        ((principalSpecializationFin ℚ n (schurFun ℚ μ) : Polynomial ℚ) : PowerSeries ℚ) =
      (HahnSeries.single (rowIndexSum μ : ℤ) (1 : ℚ) : LaurentSeries ℚ) *
        ∏ u ∈ μ.cells, (1 - HahnSeries.single ((n : ℤ) + cellContent u) (1 : ℚ)) /
          (1 - HahnSeries.single (hookLength μ u : ℤ) (1 : ℚ)) := by
  -- The hypothesis `1 ≤ n` (the book's `n ∈ ℙ`) is not needed.
  have _ := hn
  rw [principalSpecializationFin_eq_aeval_of_coe_eq (coe_schurPoly ℚ n μ),
    ofPowerSeries_coe_aeval]
  set ι := HahnSeries.ofPowerSeries ℤ ℚ
  set x : LaurentSeries ℚ := ι PowerSeries.X with hx
  have hxpow (k : ℕ) : HahnSeries.single (k : ℤ) (1 : ℚ) = x ^ k := by
    rw [hx, ← map_pow, HahnSeries.ofPowerSeries_X_pow]
  rcases lt_or_ge n (μ.colLen 0) with hμ | hμ
  · have h0 : schurPoly ℚ n μ = 0 := MvPolynomial.coe_eq_zero_iff.mp
      ((coe_schurPoly ℚ n μ).trans (restrictVars_schurFun_eq_zero ℚ hμ))
    rw [h0, map_zero, eq_comm, mul_eq_zero]
    refine Or.inr (Finset.prod_eq_zero (i := (n, 0))
      (YoungDiagram.mem_iff_lt_colLen.mpr hμ) ?_)
    simp [cellContent]
  have hx0 : x ≠ 0 := by
    rw [hx, ← pow_one PowerSeries.X, HahnSeries.ofPowerSeries_X_pow]
    exact HahnSeries.single_ne_zero one_ne_zero
  set S := MvPolynomial.aeval (fun i : Fin n => x ^ (i : ℕ)) (schurPoly ℚ n μ)
  set N := ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - x ^ (shiftedRows n μ i - shiftedRows n μ j))
  set D := ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - x ^ (staircase n i - staircase n j))
  have hkey : x ^ rowIndexSum μ * N = D * S := pow_rowIndexSum_mul_prod_shiftedRows_eq hμ hx0
  set Nps : PowerSeries ℚ := ∏ i ∈ range n, ∏ j ∈ Ioo i n, (1 - PowerSeries.X ^
    (μ.rowLen i + n - (i + 1) - (μ.rowLen j + n - (j + 1))))
  have hcc (k : ℕ) :
      PowerSeries.constantCoeff (bracketFactorial (PowerSeries.X : PowerSeries ℚ) k) ≠ 0 := by
    simp only [bracketFactorial, map_prod]
    rw [Finset.prod_eq_one fun i _ => constantCoeff_one_sub_X_pow_of_ne_zero i.succ_ne_zero]
    exact one_ne_zero
  have hGinv (k : ℕ) : ι (bracketFactorial (PowerSeries.X : PowerSeries ℚ) k)⁻¹ =
      (ι (bracketFactorial PowerSeries.X k))⁻¹ :=
    ofPowerSeries_inv_of_constantCoeff_ne_zero (hcc k)
  have hG0 (k : ℕ) : ι (bracketFactorial (PowerSeries.X : PowerSeries ℚ) k) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
    rintro h
    exact hcc k (by rw [h, map_zero])
  set F := ∏ i ∈ range n, ι (bracketFactorial PowerSeries.X (μ.rowLen i + n - (i + 1)))
  have hN : N = ι Nps := prod_shiftedRows_eq_ofPowerSeries μ n
  have hD : D = ∏ i ∈ range n, ι (bracketFactorial PowerSeries.X (n - (i + 1))) :=
    prod_staircase_eq_ofPowerSeries n
  have hH : ι (∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u)) = F * N⁻¹ := by
    rw [prod_one_sub_X_pow_hookLength μ n hμ, map_mul,
      ofPowerSeries_inv_of_constantCoeff_ne_zero (constantCoeff_prod_shiftedRows_ne_zero μ n), ← hN,
      map_prod]
  have hC : ι (∏ u ∈ μ.cells, (1 - PowerSeries.X ^ (n + u.2 - u.1))) = F * D⁻¹ := by
    rw [prod_one_sub_X_pow_add_cellContent μ n hμ, map_prod]
    simp only [map_mul, hGinv]
    rw [prod_mul_distrib, prod_inv_distrib, ← hD]
  have hR : ∏ u ∈ μ.cells, (1 - HahnSeries.single ((n : ℤ) + cellContent u) (1 : ℚ)) /
      (1 - HahnSeries.single (hookLength μ u : ℤ) (1 : ℚ)) =
      ι (∏ u ∈ μ.cells, (1 - PowerSeries.X ^ (n + u.2 - u.1))) /
        ι (∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u)) := by
    rw [map_prod, map_prod, ← Finset.prod_div_distrib]
    exact prod_congr rfl fun u hu => one_sub_single_div_eq_ofPowerSeries hμ hu
  have hF0 : F ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => hG0 _
  have hD0 : D ≠ 0 := hD ▸ prod_ne_zero_iff.mpr fun _ _ => hG0 _
  rw [hR, hC, hH, hxpow, mul_div_mul_left _ _ hF0, inv_div_inv, ← mul_div_assoc,
    eq_div_iff hD0, hkey, mul_comm]

/-- The note after Theorem 7.21.2 (p. 375): `s_λ(1, q, …, q^{n-1}) = ∑_π q^{|π|}`, `π` over the
column-strict plane partitions (reverse SSYT) of shape `λ` with largest part at most `n - 1`,
allowing `0` as a part. Coefficientwise: the coefficient of `q^k` in `ps_n(s_λ)` is the number of
reverse SSYT of shape `λ` with entries in `{0, …, n - 1}` and entry sum `k`. Stated over any
commutative ring and for all `n ∈ ℕ` (the book has `n ∈ ℙ`). -/
@[enumerative_combinatorics "lem_7_21_p375_ps_reverse_ssyt"]
theorem coeff_principalSpecializationFin_schurFun (R : Type*) [CommRing R] (μ : YoungDiagram)
    (n k : ℕ) :
    (principalSpecializationFin R n (schurFun R μ)).coeff k =
      (Nat.card {T : SkewReverseTableau μ ⊥ //
        (∀ u ∈ μ.cells, T.entry u.1 u.2 < n) ∧ ∑ u ∈ μ.cells, T.entry u.1 u.2 = k} : R) := by
  classical
  let _ : Fintype (BoundedReverseTableau μ n) := Fintype.ofFinite _
  let c : BoundedReverseTableau μ n → ℕ →₀ ℕ := fun T => T.1.contentFinsupp
  have hsupp : ∀ T : BoundedReverseTableau μ n, ∀ i ∈ (c T).support, i < n := by
    intro T i hi
    obtain ⟨u, hu, rfl⟩ := mem_image.1 (Finsupp.support_onFinset_subset hi)
    exact T.2 u hu
  rw [principalSpecializationFin,
    finsum_eq_sum_of_support_subset (s := univ.image c), Polynomial.finsetSum_coeff]
  · rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun T : SkewReverseTableau μ ⊥ =>
      ∀ u ∈ μ.cells, T.entry u.1 u.2 < n) fun T => ∑ u ∈ μ.cells, T.entry u.1 u.2 = k),
      Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_eq_sum_card_fiberwise (f := c) (t := univ.image c)
        fun T _ => mem_image_of_mem c (mem_univ _),
      Nat.cast_sum]
    refine sum_congr rfl fun α hα => ?_
    obtain ⟨T₀, -, rfl⟩ := mem_image.1 hα
    rw [if_pos (hsupp T₀), Polynomial.coeff_monomial, coeff_schurFun_eq_kostka,
      kostka_eq_card_filter_contentFinsupp _ (hsupp T₀), filter_filter]
    split_ifs with h
    · refine congrArg _ (congrArg _ (filter_congr fun T _ => ⟨fun hT => ⟨?_, hT⟩, And.right⟩))
      rw [← SkewReverseTableau.sum_contentFinsupp_mul_eq_sum_entry, hT, h]
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 ?_), Nat.cast_zero]
      rintro T - ⟨hs, hT⟩
      exact h (hT ▸ (SkewReverseTableau.sum_contentFinsupp_mul_eq_sum_entry T.1).trans hs)
  · intro α hα
    rw [Function.mem_support] at hα
    split_ifs at hα with hs
    · rw [coeff_schurFun_eq_kostka, kostka_eq_card_filter_contentFinsupp _ hs] at hα
      obtain ⟨T, -, hT⟩ := filter_nonempty_iff.1
        (nonempty_iff_ne_empty.2 fun h => hα (by rw [h]; simp))
      exact mem_coe.2 (mem_image.2 ⟨T, mem_univ _, hT⟩)
    · exact absurd rfl hα

/-- **Corollary 7.21.3** (p. 375). For `λ ∈ Par`, `s_λ(1, q, q², …) = q^{b(λ)} / ∏_{u ∈ λ} [h(u)]`,
with `[k] = 1 - q^k`, in `ℚ[[q]]` (the product has constant coefficient `1`, so it is a unit).
Cells are `0`-based (`hookLength`, `rowIndexSum`). -/
@[enumerative_combinatorics "cor_7_21_3"]
theorem principalSpecialization_schurFun (μ : YoungDiagram) :
    principalSpecialization ℚ (schurFun ℚ μ) =
      PowerSeries.X ^ rowIndexSum μ * (∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq]
  · ext k
    have key := congrArg (PowerSeries.coeff k)
      (coe_principalSpecializationFin_schurFun_mul_prod_hookLength
        principalSpecializationFin_schurFun_eq_prod_hook_content μ (n := k + 1 + μ.colLen 0)
        (by omega) (by omega))
    rw [coeff_X_pow_mul_prod_one_sub_X_pow_of_lt _ _ _ _ fun u hu => by
      have := lt_colLen_zero_of_mem_cells hu; omega] at key
    rw [← key, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [Polynomial.coeff_coe,
      coeff_principalSpecialization_schurFun_eq_coeff_principalSpecializationFin ℚ μ
        (n := k + 1 + μ.colLen 0) (by have := mem_antidiagonal.1 hp; omega)]
  · rw [map_prod]
    refine prod_ne_zero_iff.2 fun u hu => ?_
    have := one_le_hookLength hu
    simp [zero_pow (show hookLength μ u ≠ 0 by omega)]

/-- Corollary 7.21.4, equation (7.106) (p. 376): for every partition `λ` and `n ∈ ℙ`,
`s_λ(1ⁿ) = ∏_{u ∈ λ} (n + c(u)) / h(u)`, with `c(u)` the content and `h(u)` the hook length
of the cell `u` (cells `0`-indexed; `c` and `h` are unchanged by the shift of both indices). -/
@[enumerative_combinatorics "cor_7_21_4a"]
theorem evalOnes_schurFun_eq_prod_content_div_hookLength (μ : YoungDiagram) (n : ℕ)
    (hn : 1 ≤ n) :
    evalOnes ℚ n (schurFun ℚ μ) =
      ∏ u ∈ μ.cells, ((n : ℚ) + (cellContent u : ℚ)) / (hookLength μ u : ℚ) := by
  rcases lt_or_ge n (μ.colLen 0) with hlt | hge
  · rw [evalOnes, principalSpecializationFin_schurFun_eq_zero_of_lt_colLen
      principalSpecializationFin_schurFun_eq_prod_hook_content μ hn hlt, Polynomial.eval_zero]
    refine (prod_eq_zero ((YoungDiagram.mem_cells _).2 (μ.mem_iff_lt_colLen.2 hlt)) ?_).symm
    simp [cellContent]
  have hP := principalSpecializationFin_schurFun_mul_prod_hookLength
    principalSpecializationFin_schurFun_eq_prod_hook_content μ hn hge
  rw [prod_one_sub_X_pow_eq_pow_card_mul_prod_sum_range,
    prod_one_sub_X_pow_eq_pow_card_mul_prod_sum_range] at hP
  have hX : (1 - Polynomial.X : Polynomial ℚ) ^ #μ.cells ≠ 0 := by
    refine pow_ne_zero _ fun h => ?_
    simpa using congrArg (Polynomial.eval 0) h
  have hP' : principalSpecializationFin ℚ n (schurFun ℚ μ) *
        ∏ u ∈ μ.cells, ∑ j ∈ range (hookLength μ u), Polynomial.X ^ j =
      Polynomial.X ^ rowIndexSum μ * ∏ u ∈ μ.cells, ∑ j ∈ range (n + u.2 - u.1), Polynomial.X ^ j :=
    mul_left_cancel₀ hX (by linear_combination hP)
  replace hP' := congrArg (Polynomial.eval 1) hP'
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one, one_mul] at hP'
  rw [evalOnes, prod_div_distrib, eq_div_iff (prod_hookLength_ne_zero μ), hP']
  refine prod_congr rfl fun u hu => ?_
  have := lt_colLen_zero_of_mem_cells hu
  rw [cellContent, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Corollary 7.21.4, "in particular" (p. 376): `s_λ(1ⁿ)`, regarded as a polynomial in `n`, has
only integer zeros. Stated as: there is a polynomial `P ∈ ℚ[n]` with `P(n) = s_λ(1ⁿ)` for
every `n ∈ ℙ` (such a `P` is unique, being fixed at infinitely many points), and every complex
zero of `P` is an integer. -/
@[enumerative_combinatorics "cor_7_21_4b"]
theorem exists_polynomial_evalOnes_schurFun_zeros_int (μ : YoungDiagram) :
    ∃ P : Polynomial ℚ,
      (∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = evalOnes ℚ n (schurFun ℚ μ)) ∧
      ∀ z : ℂ, Polynomial.aeval z P = 0 → ∃ k : ℤ, z = k := by
  refine ⟨Polynomial.C (∏ u ∈ μ.cells, (hookLength μ u : ℚ))⁻¹ *
    ∏ u ∈ μ.cells, (Polynomial.X + Polynomial.C (cellContent u : ℚ)), fun n hn => ?_,
    fun z hz => ?_⟩
  · rw [evalOnes_schurFun_eq_prod_content_div_hookLength μ n hn, prod_div_distrib,
      div_eq_inv_mul]
    simp [Polynomial.eval_prod]
  · simp only [map_mul, Polynomial.aeval_C, map_prod, map_add, Polynomial.aeval_X,
      mul_eq_zero, map_eq_zero, inv_eq_zero, prod_hookLength_ne_zero μ, false_or,
      prod_eq_zero_iff] at hz
    obtain ⟨u, -, hu⟩ := hz
    refine ⟨-cellContent u, ?_⟩
    rw [eq_ratCast, Rat.cast_intCast] at hu
    push_cast
    linear_combination hu

/-- Corollary 7.21.5 (p. 376): for every partition `λ`, with `n = |λ|`,
`∑_T q^{maj(T)} = q^{b(λ)} [n]! / ∏_{u ∈ λ} [h(u)]`, `T` ranging over the standard Young
tableaux of shape `λ`, `maj(T) = ∑_{i ∈ D(T)} i` (p. 363) and `[k] = 1 - q^k`. The left side is
the series whose `k`-th coefficient is the number of `T` with `maj(T) = k`; `D(T)` is `1`-based
as in the book (`sytDescentSet`), although the tableau entries are `0, …, n - 1`. -/
@[enumerative_combinatorics "cor_7_21_5"]
theorem mk_card_maj_standardYoungTableau_eq (μ : YoungDiagram) :
    PowerSeries.mk (fun k => (Nat.card {T : StandardYoungTableau μ //
        ∑ i ∈ sytDescentSet T, i = k} : ℚ)) =
      PowerSeries.X ^ rowIndexSum μ * bracketFactorial PowerSeries.X μ.cells.card *
        (∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u))⁻¹ := by
  have h := principalSpecialization_skewSchurFun_mul_bracketFactorial ℚ (bot_le (a := μ))
  rw [skewSchurFun_bot ℚ μ, principalSpecialization_schurFun, YoungDiagram.cells_bot,
    sdiff_empty] at h
  rw [mk_card_sum_sytDescentSet_eq_sum_X_pow_sytMaj, ← h]
  ring

/-- Corollary 7.21.6, the hook-length formula (p. 376): for `λ ⊢ n`,
`f^λ = n! / ∏_{u ∈ λ} h(u)`, `f^λ` the number of standard Young tableaux of shape `λ`. -/
@[enumerative_combinatorics "cor_7_21_6"]
theorem numSYT_eq_factorial_div_prod_hookLength (μ : YoungDiagram) :
    (numSYT μ : ℚ) =
      (μ.cells.card.factorial : ℚ) / ∏ u ∈ μ.cells, (hookLength μ u : ℚ) := by
  classical
  have hpos : ∀ u ∈ μ.cells, (hookLength μ u : ℚ) ≠ 0 := fun u hu =>
    Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (one_le_hookLength hu))
  -- The polynomial identity `(∑_T q^{maj T}) ∏ [h(u)] = q^{b(λ)} [n]!`.
  set P : Polynomial ℚ := ∑ T : SkewStandardYoungTableau μ ⊥, Polynomial.X ^ sytMaj T
  set φ := Polynomial.coeToPowerSeries.ringHom (R := ℚ)
  have hφX : φ Polynomial.X = PowerSeries.X := Polynomial.coe_X
  have hQ : PowerSeries.constantCoeff (∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u) :
      PowerSeries ℚ) ≠ 0 := by
    rw [map_prod, prod_eq_one fun u hu => by
      simp [zero_pow (Nat.one_le_iff_ne_zero.1 (one_le_hookLength hu))]]
    exact one_ne_zero
  have key : P * ∏ u ∈ μ.cells, (1 - Polynomial.X ^ hookLength μ u) =
      Polynomial.X ^ rowIndexSum μ * bracketFactorial Polynomial.X μ.cells.card := by
    have h5 := mk_card_maj_standardYoungTableau_eq μ
    rw [mk_card_sum_sytDescentSet_eq_sum_X_pow_sytMaj] at h5
    have hφ : φ (P * ∏ u ∈ μ.cells, (1 - Polynomial.X ^ hookLength μ u)) =
        φ (Polynomial.X ^ rowIndexSum μ * bracketFactorial Polynomial.X μ.cells.card) := by
      simp only [P, bracketFactorial, map_mul, map_sum, map_pow, map_prod, map_sub, map_one, hφX]
      rw [h5, mul_assoc, PowerSeries.inv_mul_cancel _ hQ, mul_one, bracketFactorial]
    exact Polynomial.coe_injective ℚ hφ
  rw [prod_one_sub_pow_hookLength_eq_pow_mul_prod_sum_range,
    bracketFactorial_eq_pow_mul_prod_sum_range, mul_left_comm,
    mul_left_comm (Polynomial.X ^ _)] at key
  have hne : ((1 : Polynomial ℚ) - Polynomial.X) ^ μ.cells.card ≠ 0 :=
    pow_ne_zero _ fun h => by simpa using congrArg (Polynomial.eval 0) h
  have key' := congrArg (Polynomial.eval 1) (mul_left_cancel₀ hne key)
  simp only [P, Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, sum_const, card_range, card_univ,
    nsmul_eq_mul, mul_one, one_mul] at key'
  rw [eq_div_iff (prod_ne_zero_iff.2 hpos)]
  have hcard : numSYT μ = Fintype.card (SkewStandardYoungTableau μ ⊥) := by
    rw [numSYT, ← Nat.card_eq_fintype_card, Nat.card_congr (skewStandardEquivOfBot μ)]
  rw [hcard, key', ← Nat.cast_prod, prod_range_add_one_eq_factorial]

end

end EnumerativeCombinatorics
