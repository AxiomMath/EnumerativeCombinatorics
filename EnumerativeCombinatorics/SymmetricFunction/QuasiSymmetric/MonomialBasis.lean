/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Basic
public import EnumerativeCombinatorics.YoungTableau.SkewTableau
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.PolyaEnumeration
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.StablePrincipalSpecialization
public import EnumerativeCombinatorics.PPartition.SchurLabeling

/-!
# The monomial basis of `𝒬ⁿ`

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 356-357.
If two exponent vectors `d` and `e` have the same sequence of nonzero exponents, read in
increasing order of the variables, then some permutation of the variables carries `d` to `e`
while preserving the order of the variables occurring in `d`. Hence symmetric functions are
quasisymmetric, and the fundamental quasisymmetric functions `L_α` are quasisymmetric. The
monomial quasisymmetric functions `M_α` form a basis of `𝒬ⁿ`, the coefficient of `M_α` in
`f ∈ 𝒬ⁿ` being `[x_1^{α_1} ⋯ x_k^{α_k}] f` (7.88), so that `dim 𝒬ⁿ = 2^{n-1}`.

## Main results

* `EnumerativeCombinatorics.exists_perm_of_expSeq_eq`: the permutation carrying `d` to `e`.
* `EnumerativeCombinatorics.expSeq_compExponent`: the exponent sequence of
  `x_1^{α_1} ⋯ x_k^{α_k}` is `α`.
* `EnumerativeCombinatorics.coeff_eq_of_mem_permInvariant`: a symmetric series has equal
  coefficients at exponents related by a permutation of the variables.
* `EnumerativeCombinatorics.coeff_monomialQSym`,
  `EnumerativeCombinatorics.coeff_compExponent_monomialQSym`: the coefficients of `M_α`.
* `EnumerativeCombinatorics.fundamentalQSym_mem_qsymDeg`: `L_α ∈ 𝒬ⁿ`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

/-! ### Exponent sequences -/

/-- The length of `expSeq d` is the number of variables occurring in `d`. -/
theorem length_expSeq (d : ℕ →₀ ℕ) : (expSeq d).length = d.support.card := by
  simp [expSeq]

/-- The entries of `expSeq d` sum to the total degree of `d`. -/
theorem sum_expSeq (d : ℕ →₀ ℕ) : (expSeq d).sum = d.degree := by
  have := congrArg (fun m : Multiset ℕ => (m.map d).sum) (Finset.sort_eq d.support (· ≤ ·))
  simp only [Multiset.map_coe, Multiset.sum_coe] at this
  rw [expSeq, this, Finsupp.degree_apply]
  rfl

/-- Every entry of `expSeq d` is positive. -/
theorem pos_of_mem_expSeq {d : ℕ →₀ ℕ} {a : ℕ} (ha : a ∈ expSeq d) : 0 < a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  rw [Finset.mem_sort] at hi
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)

/-- The `j`-th entry of `expSeq d` is the exponent of the `j`-th variable occurring in `d`. -/
theorem getElem_expSeq (d : ℕ →₀ ℕ) {k : ℕ} (hk : d.support.card = k) (j : Fin k) :
    (expSeq d)[(j : ℕ)]'(by rw [length_expSeq, hk]; exact j.2) =
      d (d.support.orderEmbOfFin hk j) := by
  simp [expSeq, Finset.orderEmbOfFin_apply]

/-- If `d` and `e` have the same exponent sequence, a permutation `σ` of the variables, strictly
increasing on the variables of `d`, carries `d` to `e`: `e (σ i) = d i` for all `i`. -/
theorem exists_perm_of_expSeq_eq {d e : ℕ →₀ ℕ} (h : expSeq d = expSeq e) :
    ∃ σ : Equiv.Perm ℕ, StrictMonoOn σ d.support ∧ ∀ i, e (σ i) = d i := by
  classical
  have hk : e.support.card = d.support.card := by
    rw [← length_expSeq, ← length_expSeq, h]
  let φ : {x // x ∈ d.support} ≃o {x // x ∈ e.support} :=
    (d.support.orderIsoOfFin rfl).symm.trans (e.support.orderIsoOfFin hk)
  have hφ : ∀ x : {x // x ∈ d.support}, e (φ x) = d x := by
    intro x
    obtain ⟨j, rfl⟩ := (d.support.orderIsoOfFin rfl).surjective x
    simp only [φ, OrderIso.trans_apply, OrderIso.symm_apply_apply,
      Finset.coe_orderIsoOfFin_apply]
    rw [← getElem_expSeq d rfl j, ← getElem_expSeq e hk j]
    exact (List.getElem_of_eq h _).symm
  have : Finite {x | x ∈ d.support} := d.support.finite_toSet.to_subtype
  refine ⟨φ.toEquiv.extendSubtype, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Equiv.extendSubtype_apply_of_mem _ _ ha, Equiv.extendSubtype_apply_of_mem _ _ hb]
    exact φ.strictMono (show (⟨a, ha⟩ : {x // x ∈ d.support}) < ⟨b, hb⟩ from hab)
  · intro i
    by_cases hi : i ∈ d.support
    · rw [Equiv.extendSubtype_apply_of_mem _ _ hi]
      exact hφ ⟨i, hi⟩
    · have := Equiv.extendSubtype_not_mem φ.toEquiv i hi
      rw [Finsupp.notMem_support_iff] at hi this
      rw [this, hi]

/-- The inverse of a permutation as in `exists_perm_of_expSeq_eq` carries `e` back to `d`. -/
theorem strictMonoOn_symm_of_perm {d e : ℕ →₀ ℕ} {σ : Equiv.Perm ℕ}
    (hσ : StrictMonoOn σ d.support) (he : ∀ i, e (σ i) = d i) :
    StrictMonoOn σ.symm e.support ∧ ∀ i, d (σ.symm i) = e i := by
  have hd : ∀ i, d (σ.symm i) = e i := fun i => by rw [← he, Equiv.apply_symm_apply]
  refine ⟨fun a ha b hb hab => ?_, hd⟩
  have hmem : ∀ x ∈ e.support, σ.symm x ∈ d.support := fun x hx => by
    rwa [Finsupp.mem_support_iff, hd, ← Finsupp.mem_support_iff]
  rw [← hσ.lt_iff_lt (hmem a ha) (hmem b hb)]
  simpa using hab

/-! ### The monomial `x_1^{α_1} ⋯ x_k^{α_k}` -/

/-- `compExponent α` gives the variable `j` the exponent `α.blocksFun j` for `j < α.length`, and
every other variable the exponent `0`. -/
theorem compExponent_apply {n : ℕ} (α : Composition n) (j : ℕ) :
    compExponent α j = if h : j < α.length then α.blocksFun ⟨j, h⟩ else 0 := by
  classical
  rw [compExponent, Finsupp.finsetSum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · exact fun b _ hb => by rw [Finsupp.single_apply, if_neg fun hbj => hb (Fin.ext hbj)]
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact h i.2

/-- The variables occurring in `compExponent α` are `0, …, α.length - 1`. -/
theorem support_compExponent {n : ℕ} (α : Composition n) :
    (compExponent α).support = range α.length := by
  ext j
  rw [Finsupp.mem_support_iff, compExponent_apply, Finset.mem_range]
  split_ifs with h
  · simpa [h] using Nat.one_le_iff_ne_zero.1 (α.one_le_blocksFun ⟨j, h⟩)
  · simpa using h

/-- The exponent sequence of `x_1^{α_1} ⋯ x_k^{α_k}` is `α`. -/
theorem expSeq_compExponent {n : ℕ} (α : Composition n) :
    expSeq (compExponent α) = α.blocks := by
  rw [expSeq, support_compExponent, Finset.sort_range]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, compExponent_apply]
    rw [dif_pos (by simpa using h1)]
    rfl

/-- The coefficient of `x^d` in `M_α`. -/
theorem coeff_monomialQSym {n : ℕ} (R : Type*) [CommRing R] (α : Composition n)
    (d : ℕ →₀ ℕ) : coeff d (monomialQSym R α) = if expSeq d = α.blocks then 1 else 0 :=
  rfl

/-- The coefficient of `x_1^{β_1} ⋯ x_l^{β_l}` in `M_α` is `1` if `α = β` and `0` otherwise. -/
theorem coeff_compExponent_monomialQSym {n : ℕ} (R : Type*) [CommRing R]
    (α β : Composition n) :
    coeff (compExponent β) (monomialQSym R α) = if α = β then 1 else 0 := by
  rw [coeff_monomialQSym, expSeq_compExponent]
  exact if_congr ⟨fun h => Composition.ext h.symm, fun h => by rw [h]⟩ rfl rfl

/-- The composition of `n = |d|` whose parts are the nonzero exponents of `x^d`, in order. -/
def compOfExpSeq (d : ℕ →₀ ℕ) {n : ℕ} (hd : d.degree = n) : Composition n where
  blocks := expSeq d
  blocks_pos := pos_of_mem_expSeq
  blocks_sum := by rw [sum_expSeq, hd]

/-- The parts of `compOfExpSeq d hd` are the entries of `expSeq d`. -/
theorem blocks_compOfExpSeq (d : ℕ →₀ ℕ) {n : ℕ} (hd : d.degree = n) :
    (compOfExpSeq d hd).blocks = expSeq d :=
  rfl

/-! ### Homogeneity -/

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^d` in `M_α` vanishes unless `|d| = n`. -/
theorem coeff_monomialQSym_of_degree_ne {n : ℕ} (α : Composition n) {d : ℕ →₀ ℕ}
    (hd : d.degree ≠ n) : coeff d (monomialQSym R α) = 0 := by
  rw [coeff_monomialQSym, if_neg]
  intro h
  exact hd (by rw [← sum_expSeq, h, α.blocks_sum])

/-- A series invariant under every permutation of the variables has the same coefficient at
`d` and at `e` whenever a permutation `σ` carries `d` to `e`. -/
theorem coeff_eq_of_mem_permInvariant {f : MvPowerSeries ℕ R} (hf : f ∈ permInvariant R)
    (σ : Equiv.Perm ℕ) {d e : ℕ →₀ ℕ} (he : ∀ i, e (σ i) = d i) : coeff d f = coeff e f := by
  have hfix : rename σ f = f := by
    simpa [renameEquiv_apply] using (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 hf σ)
  have hemb : e = Finsupp.embDomain σ.toEmbedding d := by
    ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [he]
    exact (Finsupp.embDomain_apply_self _ _ _).symm
  rw [hemb, ← coeff_embDomain_rename σ.toEmbedding f d]
  simp only [Equiv.coe_toEmbedding, hfix]

/-! ### The fundamental quasisymmetric functions -/

/-- Every value `i t` occurs in `funContent i` with nonzero multiplicity. -/
theorem funContent_apply_self_ne_zero {X : Type*} [Fintype X] (i : X → ℕ) (t : X) :
    funContent i (i t) ≠ 0 := by
  rw [funContent_apply]
  exact (Finset.card_pos.2 ⟨t, by simp⟩).ne'

/-- Composing `i` with a permutation `σ` of the variables carries the multiplicity of `k` in
`funContent i` to that of `σ k`. -/
theorem funContent_perm_comp {X : Type*} [Fintype X] (σ : Equiv.Perm ℕ) (i : X → ℕ)
    (k : ℕ) : funContent (σ ∘ i) (σ k) = funContent i k := by
  simp [funContent_apply]

private theorem transport_isFundamentalSeq {n : ℕ} (α : Composition n) {d e : ℕ →₀ ℕ}
    {σ : Equiv.Perm ℕ} (hσ : StrictMonoOn σ d.support) (he : ∀ k, e (σ k) = d k)
    {i : Fin n → ℕ} (hi : IsFundamentalSeq α i ∧ funContent i = d) :
    IsFundamentalSeq α (σ ∘ i) ∧ funContent (σ ∘ i) = e := by
  obtain ⟨⟨hmono, hstrict⟩, rfl⟩ := hi
  have hmem : ∀ t, i t ∈ ((funContent i).support : Set ℕ) := fun t =>
    Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (funContent_apply_self_ne_zero i t))
  refine ⟨⟨fun a b hab => hσ.monotoneOn (hmem a) (hmem b) (hmono hab),
    fun a b hab hS => hσ (hmem a) (hmem b) (hstrict a b hab hS)⟩, ?_⟩
  ext k
  obtain ⟨j, rfl⟩ := σ.surjective k
  rw [funContent_perm_comp, he]

/-- "It is clear that `L_α ∈ 𝒬ⁿ`" (p. 357), for the fundamental quasisymmetric function `L_α`
of (7.89). -/
@[enumerative_combinatorics "lem_7_19_p357_fundamentalQSym_mem"]
theorem fundamentalQSym_mem_qsymDeg {n : ℕ} (α : Composition n) :
    fundamentalQSym R α ∈ qsymDeg R n := by
  refine ⟨fun d e h => ?_, ?_⟩
  · obtain ⟨σ, hσ, he⟩ := exists_perm_of_expSeq_eq h
    obtain ⟨hσ', hd⟩ := strictMonoOn_symm_of_perm hσ he
    change ((Nat.card {i : Fin n → ℕ // IsFundamentalSeq α i ∧ funContent i = d} : ℕ) : R) =
      ((Nat.card {i : Fin n → ℕ // IsFundamentalSeq α i ∧ funContent i = e} : ℕ) : R)
    congr 1
    refine Nat.card_congr
      { toFun := fun i => ⟨σ ∘ i.1, transport_isFundamentalSeq α hσ he i.2⟩
        invFun := fun j => ⟨σ.symm ∘ j.1, transport_isFundamentalSeq α hσ' hd j.2⟩
        left_inv := fun i => Subtype.ext (funext fun t => by simp)
        right_inv := fun j => Subtype.ext (funext fun t => by simp) }
  · rw [mem_homogeneousSeries_iff]
    intro d hd
    change ((Nat.card {i : Fin n → ℕ // IsFundamentalSeq α i ∧ funContent i = d} : ℕ) : R) = 0
    have : IsEmpty {i : Fin n → ℕ // IsFundamentalSeq α i ∧ funContent i = d} :=
      ⟨fun i => hd (by rw [← i.2.2, degree_funContent, Fintype.card_fin])⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

end EnumerativeCombinatorics
