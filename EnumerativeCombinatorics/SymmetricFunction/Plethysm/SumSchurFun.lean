/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.Substitution
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.ExpandPow
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.Basic
public import EnumerativeCombinatorics.SymmetricFunction.SumSchurFun
public import EnumerativeCombinatorics.YoungTableau.RSK.Symmetry

/-!
# A plethystic form of Corollary 7.13.8 (Appendix 2 to Chapter 7)

We prove `(∑_{n ≥ 0} h_n)[e_1 + e_2] = ∑_λ s_λ` (Stanley, *Enumerative Combinatorics* Vol. 2,
(A2.164), p. 448), read degree by degree.

The series `e_1 + e_2` is the sum of the monomials `x_i` and `x_i x_j` (`i < j`), so by the
substitution form of Definition A2.6, `h_n[e_1 + e_2]` is `h_n` evaluated at these monomials. Its
coefficient of `x^α` counts the finitely supported `c` on the index set of these monomials with
`|c| = n` and `∑ c_ι a^ι = α`. Summing over `n`, the coefficient of `x^α` of the sum counts the
symmetric `ℕ`-matrices with row sums `α`, and Corollary 7.13.8 identifies this series with
`∑_λ s_λ`.

* `hasSum_plethysm_hsymmFun_esymm`: (A2.164), `(∑_{n ≥ 0} h_n)[e_1 + e_2] = ∑_λ s_λ`, read
  degree by degree, since `∑_n h_n` is not in `Λ` (p. 448).

## Main results

* `EnumerativeCombinatorics.hasSum_plethysm_hsymmFun_esymm`: (A2.164).

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], (A2.164), p. 448.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section SumSchurFun

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

section Monomials

variable {σ : Type*}

/-- `∏_s (x^{a s})^{c s} = x^{∑_s c_s a_s}`. -/
theorem finsuppProd_monomial_pow (a : σ → ℕ →₀ ℕ) (c : σ →₀ ℕ) :
    c.prod (fun s k => (monomial (a s) (1 : ℚ)) ^ k) = monomial (Finsupp.weight a c) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), hf, hg,
      monomial_mul_monomial, map_add, mul_one]
  | single s k =>
    rw [Finsupp.prod_single_index (by simp), monomial_pow, one_pow, Finsupp.weight_single]

/-- A family of distinct nonconstant monomials can be substituted. -/
theorem hasSubst_monomial (a : σ → ℕ →₀ ℕ) (ha : ∀ s, a s ≠ 0) (hinj : Function.Injective a) :
    HasSubst (fun s => monomial (a s) (1 : ℚ)) := by
  refine HasSubst.mk (fun s => ?_) (fun d => ?_)
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg (ha s).symm]
    exact IsNilpotent.zero
  · refine Set.Subsingleton.finite fun x hx y hy => hinj ?_
    have hx' : d = a x := by
      by_contra h
      exact hx (by rw [coeff_monomial, if_neg h])
    have hy' : d = a y := by
      by_contra h
      exact hy (by rw [coeff_monomial, if_neg h])
    rw [← hx', ← hy']

/-- The coefficient of `x^α` in `f(x^{a 1}, x^{a 2}, …)` is the sum of the coefficients of `f`
at the exponents `c` with `∑_s c_s a_s = α`. -/
theorem coeff_subst_monomial (a : σ → ℕ →₀ ℕ) (ha : ∀ s, a s ≠ 0) (hinj : Function.Injective a)
    (f : MvPowerSeries σ ℚ) (α : ℕ →₀ ℕ) :
    coeff α (subst (fun s => monomial (a s) (1 : ℚ)) f) =
      ∑ᶠ c : σ →₀ ℕ, if Finsupp.weight a c = α then coeff c f else 0 := by
  rw [coeff_subst (hasSubst_monomial a ha hinj)]
  refine finsum_congr fun c => ?_
  rw [finsuppProd_monomial_pow, coeff_monomial]
  by_cases h : Finsupp.weight a c = α
  · rw [if_pos h.symm, if_pos h, smul_eq_mul, mul_one]
  · rw [if_neg (Ne.symm h), if_neg h, smul_zero]

/-- For distinct nonconstant exponents `a s`, finitely many `c` have `∑_s c_s a_s = α`. -/
theorem finite_weight_eq (a : σ → ℕ →₀ ℕ) (ha : ∀ s, a s ≠ 0) (hinj : Function.Injective a)
    (α : ℕ →₀ ℕ) : {c : σ →₀ ℕ | Finsupp.weight a c = α}.Finite := by
  classical
  have hQ : {s | a s ∈ Set.Iic α}.Finite := (Set.finite_Iic α).preimage hinj.injOn
  refine (finite_support_subset_weight_eq a ha hQ.toFinset α).subset fun c hc =>
    ⟨fun s hs => ?_, hc⟩
  have hc' : Finsupp.weight a c = α := hc
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Iic, ← hc']
  exact le_weight_of_ne_zero a (Finsupp.mem_support_iff.1 hs)

end Monomials

section SymIndex

/-- `symExp` is injective: the monomials `x_i` and `x_i x_j` (`i < j`) are distinct. -/
theorem symExp_injective : Function.Injective symExp := by
  rintro (i | ⟨⟨i, j⟩, hij⟩) (i' | ⟨⟨i', j'⟩, hij'⟩) h
  · simp only [symExp, Sum.elim_inl] at h
    rw [Finsupp.single_left_injective one_ne_zero h]
  · have := congrArg Finsupp.degree h
    simp [symExp, Finsupp.degree_single] at this
  · have := congrArg Finsupp.degree h
    simp [symExp, Finsupp.degree_single] at this
  · simp only [symExp, Sum.elim_inr] at h hij hij'
    have h1 := DFunLike.congr_fun h i
    have h2 := DFunLike.congr_fun h j
    have h3 := DFunLike.congr_fun h i'
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1 h2 h3
    have : i = i' ∧ j = j' := by
      split_ifs at h1 h2 h3 <;> omega
    obtain ⟨rfl, rfl⟩ := this
    rfl

/-- A `0`-`1` exponent of degree `1` or `2` is the exponent of some `x_i` or `x_i x_j`. -/
theorem exists_symExp_eq {α : ℕ →₀ ℕ} (h1 : ∀ i, α i ≤ 1)
    (h : α.degree = 1 ∨ α.degree = 2) : ∃ q, symExp q = α := by
  classical
  have hone : ∀ i ∈ α.support, α i = 1 := fun i hi =>
    le_antisymm (h1 i) (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  have hdeg : α.degree = α.support.card := by
    rw [Finsupp.degree, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl hone
  have happ : ∀ j, α j = if j ∈ α.support then 1 else 0 := fun j => by
    split_ifs with hj
    · exact hone j hj
    · exact Finsupp.notMem_support_iff.1 hj
  rcases h with h | h
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (hdeg ▸ h)
    refine ⟨Sum.inl i, Finsupp.ext fun j => ?_⟩
    rw [happ j, hi]
    simp [symExp, Finsupp.single_apply, eq_comm]
  · obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 (hdeg ▸ h)
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · refine ⟨Sum.inr ⟨(x, y), hlt⟩, Finsupp.ext fun j => ?_⟩
      rw [happ j, hs]
      simp only [symExp, Sum.elim_inr, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> omega
    · refine ⟨Sum.inr ⟨(y, x), hlt⟩, Finsupp.ext fun j => ?_⟩
      rw [happ j, hs]
      simp only [symExp, Sum.elim_inr, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> omega

/-- The coefficient of `x^α` in `e_1 + e_2` is `1` if `x^α` is some `x_i` or `x_i x_j` (`i < j`),
and `0` otherwise. -/
theorem coeff_esymmFun_one_add_two (α : ℕ →₀ ℕ) [Decidable (∃ q, symExp q = α)] :
    coeff α (esymmFun ℚ 1 + esymmFun ℚ 2) = if ∃ q, symExp q = α then 1 else 0 := by
  rw [map_add, coeff_esymmFun_eq_ite, coeff_esymmFun_eq_ite]
  by_cases hq : ∃ q, symExp q = α
  · rw [if_pos hq]
    obtain ⟨q, rfl⟩ := hq
    rcases q with i | ⟨⟨i, j⟩, hij⟩
    · rw [if_pos ⟨by simp [symExp, Finsupp.degree_single], fun k => by
        simp only [symExp, Sum.elim_inl, Finsupp.single_apply]; split_ifs <;> omega⟩,
        if_neg (by simp [symExp, Finsupp.degree_single]), add_zero]
    · simp only at hij
      rw [if_neg (by simp [symExp, Finsupp.degree_single]), if_pos ⟨by
        simp [symExp, Finsupp.degree_single], fun k => by
        simp only [symExp, Sum.elim_inr, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega⟩, zero_add]
  · rw [if_neg hq, if_neg fun h => hq (exists_symExp_eq h.2 (Or.inl h.1)),
      if_neg fun h => hq (exists_symExp_eq h.2 (Or.inr h.1)), add_zero]

end SymIndex

/-- An enumeration of the monomials `x_i` and `x_i x_j` (`i < j`). -/
noncomputable def symIndexEquivNat : SymIndex ≃ ℕ :=
  @Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite SymIndex)

/-- The exponent of the `k`-th monomial `x_i` or `x_i x_j` (`i < j`). -/
noncomputable def symExpNat (k : ℕ) : ℕ →₀ ℕ :=
  symExp (symIndexEquivNat.symm k)

/-- The exponent of each monomial `x_i` or `x_i x_j` (`i < j`) is nonzero. -/
theorem symExpNat_ne_zero (k : ℕ) : symExpNat k ≠ 0 := symExp_ne_zero _

/-- Distinct indices `k` give distinct exponents `symExpNat k`. -/
theorem symExpNat_injective : Function.Injective symExpNat :=
  symExp_injective.comp symIndexEquivNat.symm.injective

/-- `e_1 + e_2` is the sum of the monomials `x_i` and `x_i x_j` (`i < j`). -/
theorem hasSum_monomial_symExpNat :
    HasSum (fun k => monomial (symExpNat k) (1 : ℚ)) (esymmFun ℚ 1 + esymmFun ℚ 2) := by
  classical
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro α
  rw [coeff_esymmFun_one_add_two]
  simp only [coeff_monomial]
  split_ifs with hq
  · obtain ⟨q, rfl⟩ := hq
    have : (fun k => if symExp q = symExpNat k then (1 : ℚ) else 0) =
        fun k => if k = symIndexEquivNat q then 1 else 0 := by
      funext k
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [← symIndexEquivNat.apply_symm_apply k, symExp_injective h.symm]
      · rw [h, symExpNat, Equiv.symm_apply_apply]
    rw [this]
    exact hasSum_ite_eq _ _
  · convert hasSum_zero with k
    rw [if_neg]
    rintro h
    exact hq ⟨_, h.symm⟩

/-- The exponents `c` of the monomials with `∑_k c_k a_k = α`, as a finite set. -/
noncomputable def weightFinset (α : ℕ →₀ ℕ) : Finset (ℕ →₀ ℕ) :=
  (finite_weight_eq symExpNat symExpNat_ne_zero symExpNat_injective α).toFinset

/-- `c ∈ weightFinset α` if and only if `∑_k c_k a_k = α`. -/
theorem mem_weightFinset {α c : ℕ →₀ ℕ} :
    c ∈ weightFinset α ↔ Finsupp.weight symExpNat c = α := by
  rw [weightFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- `e_1 + e_2` is a symmetric function over `ℚ`. -/
theorem esymmFun_one_add_esymmFun_two_mem_symmetricFunctions :
    esymmFun ℚ 1 + esymmFun ℚ 2 ∈ symmetricFunctions ℚ :=
  add_mem (Submodule.mem_inf.1 (esymmFun_mem_symmetricFunctionsDeg ℚ 1)).1
    (Submodule.mem_inf.1 (esymmFun_mem_symmetricFunctionsDeg ℚ 2)).1

/-- The coefficient of `x^α` in `h_n[e_1 + e_2]` counts the `c` of degree `n` with
`∑_k c_k a_k = α`. -/
theorem coeff_plethysm_hsymmFun (n : ℕ) (α : ℕ →₀ ℕ) [DecidablePred fun c : ℕ →₀ ℕ =>
    c.degree = n] :
    coeff α (plethysm (hsymmFun ℚ n) (esymmFun ℚ 1 + esymmFun ℚ 2)) =
      ((weightFinset α).filter fun c => c.degree = n).card := by
  classical
  rw [plethysm_eq_subst esymmFun_one_add_esymmFun_two_mem_symmetricFunctions
      (Submodule.mem_inf.1 (hsymmFun_mem_symmetricFunctionsDeg ℚ n)).1
      symExpNat _ (fun k => Or.inr ⟨symExpNat_ne_zero k, rfl⟩) hasSum_monomial_symExpNat,
    coeff_subst_monomial symExpNat symExpNat_ne_zero symExpNat_injective,
    finsum_eq_sum_of_support_subset (s := weightFinset α), Finset.card_filter, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [coeff_hsymmFun (R := ℚ)]
    split_ifs <;> simp_all [mem_weightFinset]
  · intro c hc
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hc
    exact mem_weightFinset.2 hc.1

/-- Reindexing `c` along an equivalence `e` reindexes the weights. -/
theorem weight_equivMapDomain {ι κ M : Type*} [AddCommMonoid M] (e : ι ≃ κ) (w : κ → M)
    (c : ι →₀ ℕ) : Finsupp.weight w (Finsupp.equivMapDomain e c) = Finsupp.weight (w ∘ e) c := by
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single s k =>
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, Function.comp_apply]

/-- The number of `c` with `∑_k c_k a_k = α` is the number of symmetric `ℕ`-matrices with row
sums `α`. -/
theorem card_weightFinset (α : ℕ →₀ ℕ) :
    (weightFinset α).card =
      Nat.card {A : ℕ × ℕ →₀ ℕ // transposeMat A = A ∧ rowSums A = α} := by
  rw [← Nat.card_congr (symMatrixEquiv α), weightFinset, ← Nat.card_eq_card_finite_toFinset]
  refine Nat.card_congr ((Finsupp.equivCongrLeft symIndexEquivNat.symm).subtypeEquiv
    fun c => ?_)
  rw [Finsupp.equivCongrLeft_apply, weight_equivMapDomain]
  rfl

/-- (A2.164) (p. 448): `(∑_{n ≥ 0} h_n)[e_1 + e_2] = ∑_λ s_λ`, the sum over all partitions `λ`.
Since `∑_n h_n` is not in `Λ`, the left side is read degree by degree as `∑_n h_n[e_1 + e_2]`:
both series converge coefficientwise, to the same sum. The book leaves to the reader that this
is equivalent to Corollary 7.13.8,
`1 / (∏_i (1 - x_i) · ∏_{i<j} (1 - x_i x_j)) = ∑_λ s_λ`. -/
@[enumerative_combinatorics "lem_7A2_p448_eqA2_164"]
theorem hasSum_plethysm_hsymmFun_esymm :
    ∃ S : MvPowerSeries ℕ ℚ,
      HasSum (fun n : ℕ => plethysm (hsymmFun ℚ n) (esymmFun ℚ 1 + esymmFun ℚ 2)) S ∧
        HasSum (fun l : Par => schurFun ℚ (youngDiagramOf l.2)) S := by
  classical
  obtain ⟨-, -, hsum, hprod⟩ := tprod_one_sub_X_mul_tprod_mul_tsum_schurFun_eq_one (R := ℚ)
  obtain ⟨-, -, hF⟩ := multipliable_one_sub_X_and_tprod_mul_symMatrixSeries (R := ℚ)
  let S' : MvPowerSeries ℕ ℚ := fun α => ((weightFinset α).card : ℚ)
  have hS' : HasSum (fun n : ℕ => plethysm (hsymmFun ℚ n) (esymmFun ℚ 1 + esymmFun ℚ 2)) S' := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro α
    simp only [coeff_plethysm_hsymmFun]
    change HasSum _ ((weightFinset α).card : ℚ)
    rw [Finset.card_eq_sum_card_image Finsupp.degree, Nat.cast_sum]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c hc hcn => hn (Finset.mem_image.2 ⟨c, hc, hcn⟩)
  have h1 := hF S' fun α => by
    change ((weightFinset α).card : ℚ) = _
    rw [card_weightFinset]
  refine ⟨S', hS', ?_⟩
  convert hsum.hasSum using 1
  set P := (∏' i : ℕ, (1 - X i : MvPowerSeries ℕ ℚ)) *
    ∏' p : {p : ℕ × ℕ // p.1 < p.2}, (1 - X p.1.1 * X p.1.2 : MvPowerSeries ℕ ℚ)
  calc S' = S' * (P * ∑' l : Par, schurFun ℚ (youngDiagramOf l.2)) := by rw [hprod, mul_one]
    _ = (P * S') * ∑' l : Par, schurFun ℚ (youngDiagramOf l.2) := by ring
    _ = _ := by rw [h1, one_mul]

end SumSchurFun

end EnumerativeCombinatorics
