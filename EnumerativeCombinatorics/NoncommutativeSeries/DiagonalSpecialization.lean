/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Jacobian
public import EnumerativeCombinatorics.AlgebraicSeries.RationalMvSeries
public import EnumerativeCombinatorics.NoncommutativeSeries.Inverse

/-!
# The diagonal of a rational series as a noncommutative coefficient

The second proof of Theorem 6.3.3 in Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge,
1999), p. 211: for a rational `F ∈ K[[s, t]]`, the diagonal `diag F` is the coefficient of the
identity in `F̃(s̃, s̃⁻¹)` for a rational series `F̃` in two noncommuting letters over `K(x)`.

The alphabet `{s̃, t̃}` is `Fin 1 ⊕ Fin 1` (`s̃ = x_0`, `t̃ = y_0`), Laurent monomials are elements
of `FreeGroup (Fin 1)`, and `K(x) ⊆ K((x))` is the scoped algebra `RatFunc K → LaurentSeries K`.

## Implementation notes

Writing `F · Q = P` with `Q(0, 0) ≠ 0`, the polynomials `P` and `Q` are lifted to noncommutative
polynomials `P̃`, `Q̃` (each monomial `s^i t^j` read as one word of that content), and
`R = P̃ Q̃⁻¹` abelianizes to `F`. The series `F̃` is the image of `R` under the ring homomorphism
`⟨T, w⟩ ↦ ⟨T, w⟩ x^{|w|_t̃}`, which is the book's `P(s̃, x t̃) Q(s̃, x t̃)⁻¹`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open NCPowerSeries

open scoped RatFunc

noncomputable section

namespace NCPowerSeries

variable {α : Type*}

/-- The word listing the multiset of `n : α →₀ ℕ` in some order has content `n`. -/
theorem content_ofList_toList_toMultiset (n : α →₀ ℕ) :
    content (FreeMonoid.ofList (Finsupp.toMultiset n).toList) = n := by
  classical
  simp [content, Finsupp.toMultiset_toFinsupp]

section Field

variable {K : Type*} [Field K]

/-- The abelianization of the monomial of a word `u` is the commutative monomial of its content. -/
theorem abelianize_ofWord (u : FreeMonoid α) :
    abelianize (ofWord u : NCPowerSeries α K) = MvPowerSeries.monomial (content u) 1 := by
  classical
  ext n
  rw [MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_apply]
  simp [abelianize, ofWord, coeff, mem_wordsWithContent, eq_comm]

/-- The monomial of a word is a noncommutative polynomial. -/
theorem ofWord_mem_polynomials (u : FreeMonoid α) :
    (ofWord u : NCPowerSeries α K) ∈ polynomials := by
  classical
  change (Function.support _).Finite
  refine (Set.finite_singleton u).subset fun w hw => ?_
  by_contra h
  exact hw (by simp [ofWord, show w ≠ u from h])

/-- Every commutative polynomial is the abelianization of a noncommutative polynomial. -/
theorem exists_mem_polynomials_abelianize_eq (p : MvPolynomial α K) :
    ∃ T ∈ (polynomials : Subalgebra K (NCPowerSeries α K)),
      abelianize T = (p : MvPowerSeries α K) := by
  classical
  refine ⟨∑ n ∈ p.support, MvPolynomial.coeff n p •
      ofWord (FreeMonoid.ofList (Finsupp.toMultiset n).toList),
    Subalgebra.sum_mem _ fun n _ => Subalgebra.smul_mem _ (ofWord_mem_polynomials _) _, ?_⟩
  change abelianizeAlgHom _ = _
  rw [map_sum]
  simp_rw [map_smul]
  change ∑ n ∈ p.support, MvPolynomial.coeff n p •
      abelianize (ofWord (FreeMonoid.ofList (Finsupp.toMultiset n).toList)) = _
  simp_rw [abelianize_ofWord, content_ofList_toList_toMultiset]
  ext m
  rw [MvPolynomial.coeff_coe, map_sum]
  simp only [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 h).symm

/-- The substitution `t̃ ↦ x t̃` for a letter `y`: the ring homomorphism
`K⟨⟨X⟩⟩ → K(x)⟨⟨X⟩⟩`, `⟨T, w⟩ ↦ ⟨T, w⟩ x^{|w|_y}`. -/
theorem exists_ringHom_coeff_eq_mul_X_pow (y : α) :
    ∃ θ : NCPowerSeries α K →+* NCPowerSeries α (RatFunc K), ∀ T w,
      coeff w (θ T) = algebraMap K (RatFunc K) (coeff w T) * RatFunc.X ^ content w y := by
  classical
  let f : NCPowerSeries α K → NCPowerSeries α (RatFunc K) :=
    fun T w => algebraMap K (RatFunc K) (coeff w T) * RatFunc.X ^ content w y
  have hf : ∀ T w, coeff w (f T) =
      algebraMap K (RatFunc K) (coeff w T) * RatFunc.X ^ content w y := fun _ _ => rfl
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · ext w
    rw [hf, coeff_one, coeff_one]
    split_ifs with h
    · subst h
      simp [content_one]
    · simp
  · intro S T
    ext w
    rw [hf, coeff_mul, coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hf, hf, ← mem_splits.1 hp, content_mul, Finsupp.add_apply, pow_add, map_mul]
    ring
  · ext w
    rw [hf, coeff_zero, coeff_zero, map_zero, zero_mul]
  · intro S T
    ext w
    rw [hf, coeff_add, coeff_add, hf, hf, map_add, add_mul]

/-- A map with coefficients `⟨θ T, w⟩ = ⟨T, w⟩ x^{|w|_y}` sends polynomials to polynomials. -/
theorem mem_polynomials_of_coeff_eq_mul_X_pow {y : α}
    {θ : NCPowerSeries α K → NCPowerSeries α (RatFunc K)}
    (hθ : ∀ T w, coeff w (θ T) = algebraMap K (RatFunc K) (coeff w T) * RatFunc.X ^ content w y)
    {T : NCPowerSeries α K} (hT : T ∈ (polynomials : Subalgebra K (NCPowerSeries α K))) :
    θ T ∈ (polynomials : Subalgebra (RatFunc K) (NCPowerSeries α (RatFunc K))) := by
  change (Function.support _).Finite
  refine (show (Function.support T).Finite from hT).subset fun w hw h => hw ?_
  change coeff w (θ T) = 0
  rw [hθ]
  simp [show coeff w T = 0 from h]

end Field

end NCPowerSeries

section Specialization

variable {K : Type*} [Field K]

/-- The rational function `c x^b` is the Laurent series `c x^b`. -/
theorem algebraMap_algebraMap_mul_X_pow (c : K) (b : ℕ) :
    algebraMap (RatFunc K) (LaurentSeries K) (algebraMap K (RatFunc K) c * RatFunc.X ^ b) =
      HahnSeries.single (b : ℤ) c := by
  rw [map_mul, map_pow, RatFunc.coe_X, HahnSeries.single_pow, ← RatFunc.C,
    ← RatFunc.algebraMap_C, ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe,
    Polynomial.coe_C, PowerSeries.coe_C, HahnSeries.C_apply, HahnSeries.single_mul_single]
  simp

/-- The value `w(s̃, s̃⁻¹)` of a word in `s̃, t̃` is `s̃^{|w|_s̃ - |w|_t̃}`. -/
theorem wordToFreeGroup_eq_zpow (w : FreeMonoid (Fin 1 ⊕ Fin 1)) :
    wordToFreeGroup w =
      FreeGroup.of 0 ^ ((content w (Sum.inl 0) : ℤ) - content w (Sum.inr 0)) := by
  classical
  refine FreeMonoid.inductionOn' w ?_ ?_
  · simp [content_one]
  · intro x w ih
    rw [map_mul, content_mul, ih, content_of]
    rcases x with i | i <;> obtain rfl := Subsingleton.elim i 0
    · simp only [wordToFreeGroup, letterToFreeGroup, FreeMonoid.lift_eval_of, Sum.elim_inl,
        Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true,
        Finsupp.single_eq_of_ne]
      push_cast
      group
    · simp only [wordToFreeGroup, letterToFreeGroup, FreeMonoid.lift_eval_of, Sum.elim_inr,
        Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true,
        Finsupp.single_eq_of_ne]
      push_cast
      group

/-- The exponent sum of a Laurent monomial in `s̃`. -/
theorem toAdd_lift_wordToFreeGroup (w : FreeMonoid (Fin 1 ⊕ Fin 1)) :
    Multiplicative.toAdd
        (FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)) (wordToFreeGroup w)) =
      (content w (Sum.inl 0) : ℤ) - content w (Sum.inr 0) := by
  rw [wordToFreeGroup_eq_zpow, map_zpow, FreeGroup.lift_apply_of, toAdd_zpow]
  simp

/-- A content over the alphabet `{s̃, t̃}` is determined by its values at `s̃` and `t̃`. -/
theorem content_eq_of_apply_eq {w : FreeMonoid (Fin 1 ⊕ Fin 1)} {c : Fin 1 ⊕ Fin 1 →₀ ℕ}
    (h₁ : content w (Sum.inl 0) = c (Sum.inl 0)) (h₂ : content w (Sum.inr 0) = c (Sum.inr 0)) :
    content w = c := by
  ext x
  rcases x with i | i <;> obtain rfl := Subsingleton.elim i 0 <;> assumption

/-- For a family of coefficients `c_w ∈ K`, the monomials `c_w x^{|w|_t̃}` over the words `w` with
`w(s̃, s̃⁻¹) = u` form a summable family of Laurent series. -/
theorem exists_summableFamily_single (c : FreeMonoid (Fin 1 ⊕ Fin 1) → K)
    (u : FreeGroup (Fin 1)) :
    ∃ G : HahnSeries.SummableFamily ℤ K (wordsOver u),
      ∀ w, G w = HahnSeries.single (content w.1 (Sum.inr 0) : ℤ) (c w.1) := by
  classical
  refine ⟨⟨fun w => HahnSeries.single (content w.1 (Sum.inr 0) : ℤ) (c w.1), ?_, ?_⟩,
    fun _ => rfl⟩
  · refine ((BddBelow.isWF (s := Set.Ici (0 : ℤ)) bddBelow_Ici).isPWO).mono ?_
    refine Set.iUnion_subset fun w => HahnSeries.support_single_subset.trans ?_
    simp
  · intro n
    set m := Multiplicative.toAdd (FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)) u)
    let c₀ : Fin 1 ⊕ Fin 1 →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => (n + m).toNat) (fun _ => n.toNat))
    refine ((wordsWithContent c₀).finite_toSet.preimage
      Subtype.val_injective.injOn).subset fun w hw => ?_
    have hn : n = (content w.1 (Sum.inr 0) : ℤ) := by
      by_contra h
      exact hw (by simp [h])
    have hm : m = (content w.1 (Sum.inl 0) : ℤ) - content w.1 (Sum.inr 0) := by
      rw [← toAdd_lift_wordToFreeGroup, w.2]
    simp only [Set.mem_preimage, Finset.mem_coe, mem_wordsWithContent]
    apply content_eq_of_apply_eq <;> simp [c₀] <;> omega

/-- If `R` abelianizes to `F` relabeled along `e : Fin 2 ≃ {s̃, t̃}`, then the monomials
`[w]R x^{|w|_t̃}` over the words `w` with `w(s̃, s̃⁻¹) = 1` sum to `diag F`. -/
theorem hsum_wordsOver_one_eq_ofPowerSeries_diag (e : Fin 2 ≃ Fin 1 ⊕ Fin 1)
    {F : MvPowerSeries (Fin 2) K} {R : NCPowerSeries (Fin 1 ⊕ Fin 1) K}
    (hR : abelianize R = MvPowerSeries.rename e.toEmbedding F)
    (G : HahnSeries.SummableFamily ℤ K (wordsOver (1 : FreeGroup (Fin 1))))
    (hG : ∀ w, G w = HahnSeries.single (content w.1 (Sum.inr 0) : ℤ) (coeff w.1 R)) :
    G.hsum = HahnSeries.ofPowerSeries ℤ K (diag F) := by
  set ι := e.toEmbedding
  ext n
  rw [HahnSeries.SummableFamily.coeff_hsum, PowerSeries.coeff_coe]
  simp_rw [hG]
  split_ifs with hn
  · refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [HahnSeries.coeff_single, if_neg]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.natAbs, by omega⟩
    set ck : Fin 1 ⊕ Fin 1 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => k
    have hck : Finsupp.embDomain ι (Finsupp.equivFunOnFinite.symm fun _ => k) = ck := by
      ext x
      obtain ⟨i, rfl⟩ := e.surjective x
      exact Finsupp.embDomain_apply_self ι _ i
    rw [Int.natAbs_natCast, coeff_diag, ← MvPowerSeries.coeff_embDomain_rename, hck,
      show MvPowerSeries.rename ι F = abelianize R from hR.symm, MvPowerSeries.coeff_apply]
    have hmem : ∀ w : FreeMonoid (Fin 1 ⊕ Fin 1), content w = ck → wordToFreeGroup w = 1 := by
      intro w hw
      rw [wordToFreeGroup_eq_zpow, hw]
      simp [ck]
    change (∑ᶠ i : {w : FreeMonoid (Fin 1 ⊕ Fin 1) // wordToFreeGroup w = 1},
      (HahnSeries.single (content i.1 (Sum.inr 0) : ℤ) (coeff i.1 R)).coeff (k : ℤ)) = _
    rw [finsum_eq_sum_of_support_subset
      (s := (wordsWithContent ck).subtype fun w => wordToFreeGroup w = 1) _ ?_,
      Finset.sum_subtype_eq_sum_filter
        (f := fun w => (HahnSeries.single (content w (Sum.inr 0) : ℤ) (coeff w R)).coeff
          (k : ℤ)),
      Finset.filter_true_of_mem fun w hw => hmem w (mem_wordsWithContent.1 hw)]
    · change _ = ∑ w ∈ wordsWithContent ck, coeff w R
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [HahnSeries.coeff_single, if_pos]
      rw [mem_wordsWithContent.1 hw]
      simp [ck]
    · intro w hw
      have hk : (k : ℤ) = (content w.1 (Sum.inr 0) : ℤ) := by
        by_contra h
        exact hw (by simp [h])
      have h1 := toAdd_lift_wordToFreeGroup w.1
      rw [w.2, map_one, toAdd_one] at h1
      rw [Finset.mem_coe, Finset.mem_subtype, mem_wordsWithContent]
      apply content_eq_of_apply_eq <;> simp [ck] <;> omega

end Specialization

variable {K : Type*} [Field K]

/-- The second proof of Theorem 6.3.3 (p. 211). Let `F ∈ K[[s, t]]` be rational. Then there is a
rational series `F̃` in two noncommuting letters `s̃ = x_0` and `t̃ = y_0` with coefficients in
`K(x)` (the book's `F̃(s̃, t̃) = P(s̃, x t̃) Q(s̃, x t̃)⁻¹` for `F = P/Q`, `Q(0, 0) ≠ 0`) such that
`F̃(s̃, s̃⁻¹)` is well defined (every coefficient `[s̃ⁱ]F̃(s̃, s̃⁻¹)` exists in `K((x))`) and its
coefficient of `s̃⁰` is `diag F`: the coefficients of the words with as many letters `s̃` as `t̃`
form a summable family in `K((x))` whose sum is `diag F`. -/
@[enumerative_combinatorics "lem_6_7_p211_diag_eq_spec"]
theorem exists_isRational_hsum_wordsOver_one_eq_diag (F : MvPowerSeries (Fin 2) K)
    (hF : IsRationalMvSeries F) :
    ∃ S : NCPowerSeries (Fin 1 ⊕ Fin 1) (RatFunc K), S.IsRational ∧ IsLaurentSpecializable S ∧
      ∃ G : HahnSeries.SummableFamily ℤ K (wordsOver (1 : FreeGroup (Fin 1))),
        (∀ w, G w = algebraMap (RatFunc K) (LaurentSeries K) (coeff w.1 S)) ∧
        G.hsum = HahnSeries.ofPowerSeries ℤ K (diag F) := by
  obtain ⟨P, Q, hQ0, hFQ⟩ := (isRationalMvSeries_iff_exists_constantCoeff_ne_zero F).1 hF
  obtain ⟨e⟩ : Nonempty (Fin 2 ≃ Fin 1 ⊕ Fin 1) := ⟨Fintype.equivOfCardEq (by simp)⟩
  set ι := e.toEmbedding
  set F' := MvPowerSeries.rename ι F
  set P' := MvPolynomial.rename ι P
  set Q' := MvPolynomial.rename ι Q
  have hFQ' : F' * (Q' : MvPowerSeries (Fin 1 ⊕ Fin 1) K) = P' := by
    rw [← MvPowerSeries.rename_coe, ← MvPowerSeries.rename_coe, ← map_mul, hFQ]
  have hQ'0 : MvPowerSeries.constantCoeff (Q' : MvPowerSeries (Fin 1 ⊕ Fin 1) K) ≠ 0 := by
    rwa [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      show MvPolynomial.coeff 0 Q' = MvPolynomial.constantCoeff Q' from rfl,
      MvPolynomial.constantCoeff_rename]
  obtain ⟨TP, hTPmem, hTP⟩ := exists_mem_polynomials_abelianize_eq P'
  obtain ⟨TQ, hTQmem, hTQ⟩ := exists_mem_polynomials_abelianize_eq Q'
  have hTQu : IsUnit TQ := by
    rwa [isUnit_iff_constantCoeff_ne_zero, ← constantCoeff_abelianize, hTQ]
  set R := TP * Ring.inverse TQ
  have hR : abelianize R = F' := by
    have hQu : IsUnit (Q' : MvPowerSeries (Fin 1 ⊕ Fin 1) K) :=
      MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hQ'0)
    rw [← hQu.mul_left_inj, hFQ', ← hTQ, ← hTP, ← abelianize_mul, mul_assoc,
      Ring.inverse_mul_cancel _ hTQu, mul_one]
  obtain ⟨θ, hθ⟩ := exists_ringHom_coeff_eq_mul_X_pow (K := K) (Sum.inr 0 : Fin 1 ⊕ Fin 1)
  have hθinv : θ (Ring.inverse TQ) = Ring.inverse (θ TQ) := by
    obtain ⟨v, rfl⟩ := hTQu
    have h := Ring.inverse_unit (Units.map θ.toMonoidHom v)
    rw [Units.coe_map, Units.coe_map_inv] at h
    rw [Ring.inverse_unit]
    exact h.symm
  have hcoe : ∀ w, algebraMap (RatFunc K) (LaurentSeries K) (coeff w (θ R)) =
      HahnSeries.single (content w (Sum.inr 0) : ℤ) (coeff w R) := fun w => by
    rw [hθ, algebraMap_algebraMap_mul_X_pow]
  refine ⟨θ R, ?_, fun u => ?_, ?_⟩
  · change θ (TP * Ring.inverse TQ) ∈ ratSubalgebra
    rw [map_mul, hθinv]
    exact Subalgebra.mul_mem _
      (polynomials_le_ratSubalgebra (mem_polynomials_of_coeff_eq_mul_X_pow hθ hTPmem))
      (IsRational.inverse
        (polynomials_le_ratSubalgebra (mem_polynomials_of_coeff_eq_mul_X_pow hθ hTQmem)))
  · obtain ⟨G, hG⟩ := exists_summableFamily_single (fun w => coeff w R) u
    exact ⟨G, fun w => (hG w).trans (hcoe w.1).symm⟩
  · obtain ⟨G, hG⟩ := exists_summableFamily_single (fun w => coeff w R) 1
    exact ⟨G, fun w => (hG w).trans (hcoe w.1).symm,
      hsum_wordsOver_one_eq_ofPowerSeries_diag e hR G hG⟩

end

end EnumerativeCombinatorics
