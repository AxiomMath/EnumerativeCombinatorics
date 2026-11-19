/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.RestrictVars
public import EnumerativeCombinatorics.SymmetricFunction.Basis.Monomial
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.DualKernelProduct

/-!
# Restricting monomial symmetric functions to finitely many variables

For a finite type `σ` and a partition `μ`, the monomial symmetric polynomial `m_μ(x_σ)` is Mathlib's
`MvPolynomial.msymm σ R μ`; it is `∑ x^d`, the sum over the exponent vectors `d : σ →₀ ℕ` whose
nonzero entries are the parts of `μ`. A symmetric polynomial has the same coefficient at two
exponent vectors with the same nonzero entries (they differ by a permutation of the variables), so
the `m_μ(x_1, …, x_n)` with `ℓ(μ) ≤ n` form a basis of the symmetric polynomials `Λ_n` in `n`
variables. Under `r_n(f) = f(x_1, …, x_n, 0, 0, …)` the monomial symmetric function `m_μ` restricts
to `m_μ(x_1, …, x_n)`, which gives the monomial half of Proposition 7.8.2(a) of Stanley,
*Enumerative Combinatorics* Vol. 2: the `r_n(m_λ)`, `ℓ(λ) ≤ n`, form a basis of `Λ_n`, while
`r_n(m_λ) = 0` and `r_n(e_{λ'}) = 0` when `ℓ(λ) > n`.

## Main definitions

* `EnumerativeCombinatorics.partitionOfExpDegree`: the partition formed by the nonzero entries of
  an exponent vector.

## Main results

* `EnumerativeCombinatorics.coeff_eq_of_isSymmetric`: the coefficients of a symmetric
  polynomial at exponent vectors with the same nonzero entries agree.
* `EnumerativeCombinatorics.coeff_msymm`: the coefficient of `x^d` in Mathlib's monomial
  symmetric polynomial `MvPolynomial.msymm σ R μ` is `1` if the nonzero entries of `d` are the
  parts of `μ`, and `0` otherwise.
* `EnumerativeCombinatorics.basisMonomialSymmPoly`: the `m_μ(x_1, …, x_n)` with `ℓ(μ) ≤ n` form a
  basis of `Λ_n`.
* `EnumerativeCombinatorics.restrictVars_monomialSymm`: `r_n(m_μ) = m_μ(x_1, …, x_n)`.
* `EnumerativeCombinatorics.restrictVars_esymmFun_eq_zero`: `r_n(e_k) = 0` for `k > n`.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][stanley1999], Proposition 7.8.2.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Finsupp Finset

/-! ### Nonzero entries of exponent vectors -/

section NonzeroEntries

variable {σ : Type*}

/-- The nonzero exponents of `x^d` are unchanged by an embedding of the variables into `ℕ`. -/
theorem expMultiset_embDomain (e : σ ↪ ℕ) (d : σ →₀ ℕ) :
    expMultiset (embDomain e d) = d.support.val.map d := by
  simp [expMultiset, support_embDomain, Finset.map_val, Multiset.map_map]

/-- The nonzero entries of `d`, listed over its support, are the entries of `d` over all variables
with the zeros removed. -/
theorem map_support_eq_filter [Fintype σ] (d : σ →₀ ℕ) :
    d.support.val.map d = (univ.val.map d).filter (· ≠ 0) := by
  classical
  rw [Multiset.filter_map]
  congr 1
  have : d.support = univ.filter (fun i => d i ≠ 0) := by ext; simp
  rw [this, Finset.filter_val]
  rfl

/-- The nonzero entries of an exponent vector are unchanged by a permutation of the
variables. -/
theorem map_support_equivMapDomain [Finite σ] (e : Equiv.Perm σ) (d : σ →₀ ℕ) :
    (equivMapDomain e d).support.val.map (equivMapDomain e d) = d.support.val.map d := by
  have := Fintype.ofFinite σ
  rw [map_support_eq_filter, map_support_eq_filter]
  congr 1
  have : ⇑(equivMapDomain e d) = d ∘ e.symm := by ext; simp
  rw [this, ← Multiset.map_map]
  congr 1
  simp

/-- The partition of `|d|` formed by the nonzero entries of an exponent vector `d`. -/
def partitionOfExpDegree (d : σ →₀ ℕ) : (d.degree).Partition where
  parts := d.support.val.map d
  parts_pos := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ha)
  parts_sum := rfl

/-- The parts of `partitionOfExpDegree d` are the nonzero entries of `d`. -/
@[simp]
theorem partitionOfExp_parts (d : σ →₀ ℕ) : (partitionOfExpDegree d).parts = d.support.val.map d :=
  rfl

/-- The partition `partitionOfExp a h` of `n = |a|` used for the Cauchy kernels is
`partitionOfExpDegree a` when `n` is `|a|` itself. -/
theorem partitionOfExp_eq_partitionOfExpDegree (a : ℕ →₀ ℕ) :
    partitionOfExp a rfl = partitionOfExpDegree a :=
  rfl

/-- For `c ≠ 0`, the number of variables at which `d` takes the value `c` is the multiplicity of
`c` among the nonzero entries of `d`. -/
theorem card_filter_eq_count_support [Fintype σ] (d : σ →₀ ℕ) {c : ℕ} (hc : c ≠ 0) :
    (univ.filter (fun i => d i = c)).card = (d.support.val.map d).count c := by
  classical
  rw [Multiset.count_map]
  have : univ.filter (fun i => d i = c) = d.support.filter (fun i => c = d i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff]
    constructor
    · rintro rfl; exact ⟨hc, rfl⟩
    · rintro ⟨-, rfl⟩; rfl
  rw [this]
  rfl

/-- Two exponent vectors with the same nonzero entries take each value `c` at the same number of
variables. -/
theorem card_filter_eq_of_map_support_eq [Fintype σ] {d d' : σ →₀ ℕ}
    (h : d.support.val.map d = d'.support.val.map d') (c : ℕ) :
    (univ.filter (fun i => d i = c)).card = (univ.filter (fun i => d' i = c)).card := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · have hcard : d.support.card = d'.support.card := by
      have := congrArg Multiset.card h
      simpa using this
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset σ)) (fun i => d i = 0)
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset σ)) (fun i => d' i = 0)
    have e1 : univ.filter (fun i => ¬ d i = 0) = d.support := by ext; simp
    have e2 : univ.filter (fun i => ¬ d' i = 0) = d'.support := by ext; simp
    rw [e1] at h1
    rw [e2] at h2
    omega
  · rw [card_filter_eq_count_support d hc, card_filter_eq_count_support d' hc, h]

/-- Two exponent vectors with the same nonzero entries differ by a permutation of the
variables. -/
theorem exists_equivMapDomain_eq_of_map_support_eq [Finite σ]
    {d d' : σ →₀ ℕ} (h : d.support.val.map d = d'.support.val.map d') :
    ∃ e : Equiv.Perm σ, equivMapDomain e d = d' := by
  classical
  have := Fintype.ofFinite σ
  let F : ∀ c : ℕ, {a // d a = c} ≃ {b // d' b = c} := fun c =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact card_filter_eq_of_map_support_eq h c)
  refine ⟨Equiv.ofFiberEquiv F, ?_⟩
  ext j
  rw [equivMapDomain_apply, ← Equiv.ofFiberEquiv_map F, Equiv.apply_symm_apply]

variable {R : Type*} [CommSemiring R]

/-- A symmetric polynomial has the same coefficient at two exponent vectors with the same nonzero
entries. -/
theorem coeff_eq_of_isSymmetric [Finite σ] {f : MvPolynomial σ R}
    (hf : f.IsSymmetric) {d d' : σ →₀ ℕ} (h : d.support.val.map d = d'.support.val.map d') :
    coeff d f = coeff d' f := by
  obtain ⟨e, rfl⟩ := exists_equivMapDomain_eq_of_map_support_eq h
  rw [equivMapDomain_eq_mapDomain, ← coeff_rename_mapDomain e e.injective f d, hf e]

end NonzeroEntries

/-! ### Monomial symmetric polynomials -/

section MonomialSymmPoly

variable {σ R : Type*} [CommSemiring R] [DecidableEq σ]

/-- The product of the variables indexed by a multiset is the monomial of its multiplicities. -/
theorem prod_map_X_eq_monomial_toFinsupp (s : Multiset σ) :
    (s.map (X : σ → MvPolynomial σ R)).prod = monomial (Multiset.toFinsupp s) 1 := by
  rw [Finset.prod_multiset_map_count, ← prod_X_pow_eq_monomial]
  simp [Multiset.toFinsupp_support, Multiset.toFinsupp_apply]

/-- The partition of a multiset of variables is read off its multiplicity function: it is `μ`
iff the nonzero entries of the multiplicities are the parts of `μ`. -/
theorem ofSym_toMultiset_eq_iff {k : ℕ} (μ : k.Partition) (d : σ →₀ ℕ)
    (h : Multiset.card (toMultiset d) = k) :
    Nat.Partition.ofSym (⟨toMultiset d, h⟩ : Sym σ k) = μ ↔ d.support.val.map d = μ.parts := by
  rw [Nat.Partition.ext_iff]
  simp only [Nat.Partition.ofSym, ← Multiset.toFinset_val, Finsupp.toFinset_toMultiset,
    Finsupp.count_toMultiset]

variable [Fintype σ]

open scoped Classical in
/-- Mathlib's monomial symmetric polynomial `m_μ(x_σ)` (`MvPolynomial.msymm`) is the sum of the
monomials `x^d`, `d : σ →₀ ℕ`, whose nonzero exponents are the parts of `μ`. -/
theorem msymm_eq_sum_monomial {k : ℕ} (μ : k.Partition) :
    msymm σ R μ = ∑ d ∈ (finsuppAntidiag univ k).filter
      (fun d : σ →₀ ℕ => d.support.val.map d = μ.parts), monomial d 1 := by
  rw [msymm]
  refine Finset.sum_bij' (fun s _ => Multiset.toFinsupp s.1.1)
    (fun d hd => ⟨⟨toMultiset d, ?_⟩, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter, mem_finsuppAntidiag] at hd
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hd.1.1
  · exact (ofSym_toMultiset_eq_iff μ d _).2 (mem_filter.1 hd).2
  · rintro ⟨⟨s, hs⟩, hμ⟩ -
    obtain ⟨d, rfl⟩ : ∃ d, toMultiset d = s := ⟨_, Multiset.toFinsupp_toMultiset s⟩
    have hd : Multiset.card (toMultiset d) = k := hs
    simp only [Finsupp.toMultiset_toFinsupp, mem_filter, mem_finsuppAntidiag]
    refine ⟨⟨?_, subset_univ _⟩, (ofSym_toMultiset_eq_iff μ d hd).1 hμ⟩
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
    exact hd
  · exact fun _ _ => mem_univ _
  · exact fun a _ => Subtype.ext (Subtype.ext (Multiset.toFinsupp_toMultiset _))
  · exact fun d _ => Finsupp.toMultiset_toFinsupp d
  · exact fun s _ => prod_map_X_eq_monomial_toFinsupp _

open scoped Classical in
/-- The coefficient of `x^d` in `m_μ(x_σ)` is `1` if the nonzero entries of `d` are the parts of
`μ`, and `0` otherwise. -/
theorem coeff_msymm {k : ℕ} (μ : k.Partition) (d : σ →₀ ℕ) :
    coeff d (msymm σ R μ) = if d.support.val.map d = μ.parts then 1 else 0 := by
  rw [msymm_eq_sum_monomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : d.support.val.map d = μ.parts
  · have hk : ∑ i, d i = k := by
      rw [← μ.parts_sum, ← h, ← Finset.sum_eq_multiset_sum]
      exact (Finset.sum_subset (subset_univ _) (by simp)).symm
    simp [h, mem_finsuppAntidiag, hk]
  · simp [h]

/-- The monomial symmetric polynomial `m_μ(x_σ)` lies in the subalgebra of symmetric
polynomials. -/
theorem msymm_mem_symmetricSubalgebra {k : ℕ} (μ : k.Partition) :
    msymm σ R μ ∈ symmetricSubalgebra σ R :=
  (mem_symmetricSubalgebra _).2 (msymm_isSymmetric σ R μ)

end MonomialSymmPoly

/-! ### The monomial basis of `Λ_n` -/

section Basis

/-- Every partition with at most `n` parts is the multiset of nonzero entries of an exponent
vector in `n` variables. -/
theorem exists_map_support_eq_parts {n k : ℕ} (μ : k.Partition) (h : μ.parts.card ≤ n) :
    ∃ d : Fin n →₀ ℕ, d.support.val.map d = μ.parts := by
  set L := μ.parts.toList with hL
  have hlen : L.length ≤ n := by rw [hL, Multiset.length_toList]; exact h
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin n => L.getD i 0), ?_⟩
  rw [map_support_eq_filter]
  have hfun : ⇑(Finsupp.equivFunOnFinite.symm (fun i : Fin n => L.getD i 0)) =
      fun i : Fin n => L.getD i 0 := rfl
  rw [hfun, Fin.univ_val_map]
  have hof : List.ofFn (fun i : Fin n => L.getD i 0) = L ++ List.replicate (n - L.length) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_append]
      split_ifs with hi
      · simp [List.getD_eq_getElem?_getD, hi]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  rw [hof, ← Multiset.coe_add, Multiset.filter_add, Multiset.coe_replicate]
  have h1 : Multiset.filter (· ≠ 0) (L : Multiset ℕ) = μ.parts := by
    rw [hL, Multiset.coe_toList, Multiset.filter_eq_self]
    intro a ha
    exact (μ.parts_pos ha).ne'
  have h2 : Multiset.filter (· ≠ 0) (Multiset.replicate (n - L.length) 0) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    simp [Multiset.eq_of_mem_replicate ha]
  rw [h1, h2, add_zero]

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The monomial symmetric polynomials `m_λ(x_1, …, x_n)`, `ℓ(λ) ≤ n`, as elements of `Λ_n`. -/
noncomputable def monomialSymmPolyFamily :
    {lam : Par // lam.2.parts.card ≤ n} → symmetricSubalgebra (Fin n) R :=
  fun lam => ⟨msymm (Fin n) R lam.1.2, msymm_mem_symmetricSubalgebra _⟩

/-- An exponent vector in `n` variables whose nonzero entries are the parts of `λ`. -/
noncomputable def expOfPartition {n : ℕ} (lam : {lam : Par // lam.2.parts.card ≤ n}) :
    Fin n →₀ ℕ :=
  (exists_map_support_eq_parts lam.1.2 lam.2).choose

/-- The nonzero entries of `expOfPartition lam` are the parts of `lam`. -/
theorem map_support_expOfPartition {n : ℕ} (lam : {lam : Par // lam.2.parts.card ≤ n}) :
    (expOfPartition lam).support.val.map (expOfPartition lam) = lam.1.2.parts :=
  (exists_map_support_eq_parts lam.1.2 lam.2).choose_spec

/-- The partition formed by the nonzero entries of an exponent vector in `n` variables, as a
partition with at most `n` parts. -/
noncomputable def partitionOfExpFin {n : ℕ} (d : Fin n →₀ ℕ) :
    {lam : Par // lam.2.parts.card ≤ n} :=
  ⟨⟨d.degree, partitionOfExpDegree d⟩, by
    simpa using (card_le_univ d.support).trans (Fintype.card_fin n).le⟩

/-- `partitionOfExpFin d = lam` if and only if the nonzero entries of `d` are the parts of
`lam`. -/
theorem partitionOfExpFin_eq_iff {n : ℕ} (d : Fin n →₀ ℕ)
    (lam : {lam : Par // lam.2.parts.card ≤ n}) :
    partitionOfExpFin d = lam ↔ d.support.val.map d = lam.1.2.parts := by
  constructor
  · rintro rfl; rfl
  · intro h
    exact Subtype.ext (par_ext h)

/-- The coefficient of `x^{expOfPartition μ}` in `m_λ(x_1, …, x_n)` is `1` if `λ = μ` and `0`
otherwise. -/
theorem coeff_expOfPartition_msymm {n : ℕ}
    (lam mu : {lam : Par // lam.2.parts.card ≤ n}) :
    coeff (expOfPartition mu) (msymm (Fin n) R lam.1.2) = if lam = mu then 1 else 0 := by
  rw [coeff_msymm, map_support_expOfPartition]
  by_cases h : lam = mu
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (Subtype.ext (par_ext h'.symm))

/-- The `m_λ(x_1, …, x_n)` with `ℓ(λ) ≤ n` are linearly independent in `Λ_n`. -/
theorem linearIndependent_monomialSymmPolyFamily :
    LinearIndependent R (monomialSymmPolyFamily R n) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrArg (fun x : symmetricSubalgebra (Fin n) R =>
    coeff (expOfPartition i) (x : MvPolynomial (Fin n) R)) hg
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coeff_sum, coeff_smul,
    monomialSymmPolyFamily, coeff_expOfPartition_msymm, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', ZeroMemClass.coe_zero, coeff_zero] at this
  simpa [hi] using this

/-- The `m_λ(x_1, …, x_n)` with `ℓ(λ) ≤ n` span `Λ_n`. -/
theorem span_monomialSymmPolyFamily :
    ⊤ ≤ Submodule.span R (Set.range (monomialSymmPolyFamily R n)) := by
  classical
  rintro f -
  have hf : (f : MvPolynomial (Fin n) R).IsSymmetric := (mem_symmetricSubalgebra _).1 f.2
  have key : f = ∑ lam ∈ (f : MvPolynomial (Fin n) R).support.image partitionOfExpFin,
      coeff (expOfPartition lam) (f : MvPolynomial (Fin n) R) • monomialSymmPolyFamily R n lam := by
    apply Subtype.ext
    ext d
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coeff_sum, coeff_smul,
      monomialSymmPolyFamily, coeff_msymm, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hcond : ∀ lam : {lam : Par // lam.2.parts.card ≤ n},
        (d.support.val.map d = lam.1.2.parts) ↔ partitionOfExpFin d = lam :=
      fun lam => (partitionOfExpFin_eq_iff d lam).symm
    simp only [hcond, Finset.sum_ite_eq]
    split_ifs with hmem
    · exact (coeff_eq_of_isSymmetric hf ((map_support_expOfPartition _).trans rfl)).symm
    · rw [← MvPolynomial.notMem_support_iff]
      intro hd
      exact hmem (Finset.mem_image_of_mem _ hd)
  rw [key]
  exact Submodule.sum_mem _ fun lam _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨lam, rfl⟩)

/-- The monomial basis of `Λ_n`: the `m_λ(x_1, …, x_n)` for `ℓ(λ) ≤ n`. -/
noncomputable def basisMonomialSymmPoly :
    Module.Basis {lam : Par // lam.2.parts.card ≤ n} R (symmetricSubalgebra (Fin n) R) :=
  Module.Basis.mk (linearIndependent_monomialSymmPolyFamily R n)
    (span_monomialSymmPolyFamily R n)

/-- The basis vector of `basisMonomialSymmPoly` indexed by `λ` is `m_λ(x_1, …, x_n)`. -/
theorem coe_basisMonomialSymmPoly_apply (lam : {lam : Par // lam.2.parts.card ≤ n}) :
    (basisMonomialSymmPoly R n lam : MvPolynomial (Fin n) R) = msymm (Fin n) R lam.1.2 :=
  by simp [basisMonomialSymmPoly, monomialSymmPolyFamily]

end Basis

/-! ### Restricting `m_λ` and `e_k` -/

section Restriction

variable (R : Type*) [CommRing R]

/-- `r_n(m_μ) = m_μ(x_1, …, x_n)`. -/
theorem restrictVars_monomialSymm (n : ℕ) {k : ℕ} (μ : k.Partition) :
    restrictVars R n (monomialSymm R μ) =
      ((msymm (Fin n) R μ : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) := by
  ext d
  rw [coeff_restrictVars, MvPolynomial.coeff_coe, coeff_msymm,
    MvPowerSeries.coeff_apply]
  simp only [monomialSymm, expMultiset_embDomain]

/-- `r_n(e_k) = 0` for `k > n`: there is no squarefree monomial of degree `k` in `n`
variables. -/
theorem restrictVars_esymmFun_eq_zero (n : ℕ) {k : ℕ} (h : n < k) :
    restrictVars R n (esymmFun R k) = 0 := by
  ext d
  rw [coeff_restrictVars, map_zero, MvPowerSeries.coeff_apply]
  simp only [esymmFun]
  rw [if_neg]
  rintro ⟨hdeg, hle⟩
  rw [degree_embDomain] at hdeg
  have hle' : ∀ i, d i ≤ 1 := fun i => by
    have := hle (Fin.valEmbedding i)
    rwa [embDomain_apply_self] at this
  have : d.degree ≤ d.support.card := by
    rw [Finsupp.degree]
    exact (Finset.sum_le_sum fun i _ => hle' i).trans (by simp)
  have := (card_le_univ d.support).trans (Fintype.card_fin n).le
  omega

/-- The first part of `λ'` is `ℓ(λ)`. -/
theorem card_parts_mem_partitionConjugate {k : ℕ} (lam : k.Partition) (h : 0 < lam.parts.card) :
    lam.parts.card ∈ (partitionConjugate lam).parts := by
  have hk : 0 < k := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 h
    rw [← lam.parts_sum]
    exact (lam.parts_pos ha).trans_le (Multiset.le_sum_of_mem ha)
  simp only [partitionConjugate, Nat.Partition.ofSums, Multiset.mem_filter, Multiset.mem_map,
    Multiset.mem_range]
  refine ⟨⟨0, hk, ?_⟩, h.ne'⟩
  rw [Multiset.filter_eq_self.2 fun a ha => lam.parts_pos ha]

end Restriction

end EnumerativeCombinatorics
