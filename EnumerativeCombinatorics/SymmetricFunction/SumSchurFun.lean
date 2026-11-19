/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.YoungTableau.RSK.Symmetry

/-!
# Symmetric matrices and the sum of all Schur functions (Section 7.13)

Let `R` be a commutative ring with a Hausdorff topology, and give `R[[x₁, x₂, …]]` the topology of
coefficientwise convergence. The products `∏ᵢ (1 - xᵢ)` and `∏_{i<j} (1 - xᵢxⱼ)` converge, and
their product with the series counting symmetric `ℕ`-matrices by row sums is `1`; combined with
the symmetry of RSK this gives the identity (7.52),
`∏ᵢ (1 - xᵢ) · ∏_{i<j} (1 - xᵢxⱼ) · ∑_λ s_λ = 1`.

The proof works with a general family of factors `1 - x^{m q}`, `q ∈ ι`, where `m q ≠ 0` and only
finitely many `m q` lie below any given exponent. Each coefficient of the finite partial products
is eventually constant, so the product converges for every topology on `R`. For a finite set `Q`
of indices, `∏_{q ∈ Q} (1 - x^{m q})` is inverse to the series whose coefficient of `x^e` counts
the `c : ι →₀ ℕ` supported in `Q` with `∑_q c_q m_q = e`. The symmetric `ℕ`-matrices with row sums
`e` are such `c`, for `ι = ℕ ⊕ {(i, j) | i < j}`, `m i = εᵢ` and `m (i, j) = εᵢ + εⱼ`.

Section 7.13 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 330:

* the coefficients of `1 / (∏ᵢ (1 - xᵢ) ∏_{i<j} (1 - xᵢxⱼ))` count symmetric `ℕ`-matrices
  (proof of Corollary 7.13.8), and Corollary 7.13.8, (7.52), stated without inverses.

## Main results

* `EnumerativeCombinatorics.multipliable_one_sub_monomial`,
  `EnumerativeCombinatorics.prod_one_sub_monomial_mul_eq_one`: the products of the
  factors `1 - x^{m q}` converge, and the finite ones are inverse to the counting series.
* `EnumerativeCombinatorics.card_symmetric_rowSums_eq_weightCount`: the symmetric
  `ℕ`-matrices with row sums `e` counted as weighted index vectors.
* `EnumerativeCombinatorics.sum_kostka_eq_card_symmetric_rowSums`: given the bijection
  of Corollary 7.13.7, `∑_{λ ⊢ |α|} K_{λα}` counts the symmetric `ℕ`-matrices with `row(A) = α`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Corollary 7.13.8, p. 330.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

section Generic

variable {σ ι R : Type*} [CommRing R]

/-- The coefficient of `x^d` in `φ * ψ` only depends on the coefficients of `φ` and `ψ` at
exponents `e ≤ d`. -/
theorem coeff_mul_congr_of_forall_le {d : σ →₀ ℕ} {φ φ' ψ ψ' : MvPowerSeries σ R}
    (hφ : ∀ e ≤ d, coeff e φ = coeff e φ') (hψ : ∀ e ≤ d, coeff e ψ = coeff e ψ') :
    coeff d (φ * ψ) = coeff d (φ' * ψ') := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hφ p.1 (hp ▸ le_self_add), hψ p.2 (hp ▸ le_add_self)]

open Classical in
/-- In a finite product of factors `1 - x^{m q}`, the factors with `m q ≰ d` do not affect the
coefficients of `x^e` for `e ≤ d`. -/
theorem coeff_prod_one_sub_monomial_eq_filter (m : ι → σ →₀ ℕ) (s : Finset ι) {d e : σ →₀ ℕ}
    (he : e ≤ d) :
    coeff e (∏ q ∈ s, (1 - monomial (m q) (1 : R))) =
      coeff e (∏ q ∈ s with m q ≤ d, (1 - monomial (m q) (1 : R))) := by
  induction s using Finset.induction_on generalizing e with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.prod_insert fun h' => ha (Finset.mem_filter.1 h').1]
      exact coeff_mul_congr_of_forall_le (fun _ _ => rfl) fun e' he' => ih (he'.trans he)
    · rw [sub_mul, one_mul, map_sub, coeff_monomial_mul, if_neg fun h' => h (h'.trans he),
        sub_zero, ih he]

section Topology

open scoped MvPowerSeries.WithPiTopology

variable [TopologicalSpace R]

/-- If only finitely many `m q` lie below each exponent, the product `∏_q (1 - x^{m q})`
converges, for every topology on `R`: each coefficient of the partial products is eventually
constant. -/
theorem exists_hasProd_one_sub_monomial (m : ι → σ →₀ ℕ) (hfin : ∀ d, {q | m q ≤ d}.Finite) :
    ∃ G : MvPowerSeries σ R, HasProd (fun q => 1 - monomial (m q) (1 : R)) G ∧
      ∀ d, coeff d G = coeff d (∏ q ∈ (hfin d).toFinset, (1 - monomial (m q) (1 : R))) := by
  classical
  let G : MvPowerSeries σ R :=
    fun d => coeff d (∏ q ∈ (hfin d).toFinset, (1 - monomial (m q) (1 : R)))
  have hG : ∀ d, coeff d G = coeff d (∏ q ∈ (hfin d).toFinset, (1 - monomial (m q) (1 : R))) :=
    fun d => rfl
  refine ⟨G, ?_, hG⟩
  clear_value G
  unfold HasProd
  rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (hfin d).toFinset] with s hs
  rw [hG, coeff_prod_one_sub_monomial_eq_filter m s le_rfl,
    coeff_prod_one_sub_monomial_eq_filter m (hfin d).toFinset le_rfl]
  congr 2
  ext q
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨hs ((Set.Finite.mem_toFinset _).2 h.2), h.2⟩, fun h => ⟨h.2, h.2⟩⟩

/-- If only finitely many `m q` lie below each exponent, `∏_q (1 - x^{m q})` is multipliable. -/
theorem multipliable_one_sub_monomial (m : ι → σ →₀ ℕ) (hfin : ∀ d, {q | m q ≤ d}.Finite) :
    Multipliable (fun q => 1 - monomial (m q) (1 : R)) :=
  let ⟨_, hG, _⟩ := exists_hasProd_one_sub_monomial (R := R) m hfin
  hG.multipliable

/-- The coefficient of `x^e` in `∏'_q (1 - x^{m q})` is that of the finite product over the `q`
with `m q ≤ d`, for any `d ≥ e`. -/
theorem coeff_tprod_one_sub_monomial [T2Space R] (m : ι → σ →₀ ℕ)
    (hfin : ∀ d, {q | m q ≤ d}.Finite) {d e : σ →₀ ℕ} (he : e ≤ d) :
    coeff e (∏' q, (1 - monomial (m q) (1 : R))) =
      coeff e (∏ q ∈ (hfin d).toFinset, (1 - monomial (m q) (1 : R))) := by
  classical
  obtain ⟨G, hG, hc⟩ := exists_hasProd_one_sub_monomial (R := R) m hfin
  rw [hG.tprod_eq, hc e, coeff_prod_one_sub_monomial_eq_filter m (hfin d).toFinset (d := e) le_rfl]
  congr 2
  ext q
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.trans he, h⟩, fun h => h.2⟩

end Topology

/-- If `c q ≠ 0` then `m q ≤ ∑_p c_p m_p`. -/
theorem le_weight_of_ne_zero (m : ι → σ →₀ ℕ) {c : ι →₀ ℕ} {q : ι} (hq : c q ≠ 0) :
    m q ≤ Finsupp.weight m c := by
  have h : Finsupp.single q 1 ≤ c := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hq)
  rw [← add_tsub_cancel_of_le h, map_add, Finsupp.weight_single, one_smul]
  exact le_self_add

/-- The number of `c : ι →₀ ℕ` supported in `Q` with `∑_q c_q m_q = e`. -/
noncomputable def weightCount (m : ι → σ →₀ ℕ) (Q : Finset ι) (e : σ →₀ ℕ) : ℕ :=
  Nat.card {c : ι →₀ ℕ // c.support ⊆ Q ∧ Finsupp.weight m c = e}

/-- If no `m q` vanishes, there are finitely many `c` supported in `Q` with `∑_q c_q m_q = e`. -/
theorem finite_support_subset_weight_eq (m : ι → σ →₀ ℕ) (hm : ∀ q, m q ≠ 0) (Q : Finset ι)
    (e : σ →₀ ℕ) : {c : ι →₀ ℕ | c.support ⊆ Q ∧ Finsupp.weight m c = e}.Finite := by
  classical
  have hdeg : ∀ c : ι →₀ ℕ,
      (Finsupp.weight m c).degree = Finsupp.weight (fun q => (m q).degree) c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single q k => rw [Finsupp.weight_single, Finsupp.weight_single, map_nsmul]
  refine (Q.finsupp fun _ => Finset.range (e.degree + 1)).finite_toSet.subset ?_
  rintro c ⟨hQ, he⟩
  rw [Finset.mem_coe, Finset.mem_finsupp_iff]
  refine ⟨hQ, fun q _ => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)⟩
  calc c q ≤ Finsupp.weight (fun q => (m q).degree) c :=
        Finsupp.le_weight _ (by rw [Ne, Finsupp.degree_eq_zero_iff]; exact hm q) c
    _ = e.degree := by rw [← hdeg, he]

/-- `weightCount m ∅ e` is `1` for `e = 0` and `0` otherwise. -/
theorem weightCount_empty [DecidableEq σ] (m : ι → σ →₀ ℕ) (e : σ →₀ ℕ) :
    weightCount m ∅ e = if e = 0 then 1 else 0 := by
  have key : ∀ c : ι →₀ ℕ, c.support ⊆ ∅ → c = 0 := fun c h => by
    rwa [Finset.subset_empty, Finsupp.support_eq_empty] at h
  unfold weightCount
  split_ifs with he
  · subst he
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨0, by simp, map_zero _⟩, fun x => Subtype.ext (key _ x.2.1)⟩
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun x => he (by rw [← x.2.2, key _ x.2.1, map_zero])⟩

/-- The recurrence for `weightCount` when a new index `a` is added: split by whether `c a = 0`;
the `c` with `c a ≠ 0` correspond to the `c - εₐ` of weight `e - m a`. -/
theorem weightCount_insert [DecidableEq ι] (m : ι → σ →₀ ℕ) (hm : ∀ q, m q ≠ 0) {a : ι}
    {Q : Finset ι} (ha : a ∉ Q) (e : σ →₀ ℕ) :
    weightCount m (insert a Q) e =
      weightCount m Q e + if m a ≤ e then weightCount m (insert a Q) (e - m a) else 0 := by
  classical
  let T := {c : ι →₀ ℕ // c.support ⊆ insert a Q ∧ Finsupp.weight m c = e}
  have : Finite T := (finite_support_subset_weight_eq m hm _ e).to_subtype
  have hsplit : ∀ c : ι →₀ ℕ, c a ≠ 0 →
      Finsupp.weight m c = Finsupp.weight m (c - Finsupp.single a 1) + m a := by
    intro c hc
    have h : Finsupp.single a 1 ≤ c := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hc)
    conv_lhs => rw [← tsub_add_cancel_of_le h]
    rw [map_add, Finsupp.weight_single, one_smul]
  have h1 : Nat.card {x : T // x.1 a = 0} = weightCount m Q e := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, fun q hq => ?_, x.1.2.2⟩
        invFun := fun c => ⟨⟨c.1, c.2.1.trans (Finset.subset_insert _ _), c.2.2⟩, ?_⟩
        left_inv := fun x => rfl
        right_inv := fun c => rfl }
    · obtain hq' | hq' := Finset.mem_insert.1 (x.1.2.1 hq)
      · subst hq'
        exact absurd x.2 (Finsupp.mem_support_iff.1 hq)
      · exact hq'
    · exact Finsupp.notMem_support_iff.1 fun h => ha (c.2.1 h)
  have h2 : Nat.card {x : T // x.1 a ≠ 0} =
      if m a ≤ e then weightCount m (insert a Q) (e - m a) else 0 := by
    split_ifs with hle
    · refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1 - Finsupp.single a 1,
            Finsupp.support_tsub.trans x.1.2.1, ?_⟩
          invFun := fun c => ⟨⟨c.1 + Finsupp.single a 1, ?_, ?_⟩, ?_⟩
          left_inv := fun x => ?_
          right_inv := fun c => ?_ }
      · exact eq_tsub_of_add_eq ((hsplit _ x.2).symm.trans x.1.2.2)
      · refine Finsupp.support_add.trans (Finset.union_subset c.2.1 ?_)
        exact Finsupp.support_single_subset.trans (by simp)
      · rw [map_add, Finsupp.weight_single, one_smul, c.2.2, tsub_add_cancel_of_le hle]
      · simp
      · refine Subtype.ext (Subtype.ext ?_)
        exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 x.2))
      · exact Subtype.ext (add_tsub_cancel_right _ _)
    · rw [Nat.card_eq_zero]
      left
      exact ⟨fun x => hle (x.1.2.2 ▸ le_weight_of_ne_zero m x.2)⟩
  change Nat.card T = _
  rw [Nat.card_congr (Equiv.sumCompl fun x : T => x.1 a = 0).symm, Nat.card_sum, h1, h2]

/-- For a finite set `Q` of indices, `∏_{q ∈ Q} (1 - x^{m q})` is inverse to the series whose
coefficient of `x^e` is `weightCount m Q e`. -/
theorem prod_one_sub_monomial_mul_eq_one (m : ι → σ →₀ ℕ) (hm : ∀ q, m q ≠ 0) (Q : Finset ι)
    (F : MvPowerSeries σ R) (hF : ∀ e, coeff e F = weightCount m Q e) :
    (∏ q ∈ Q, (1 - monomial (m q) (1 : R))) * F = 1 := by
  classical
  induction Q using Finset.induction_on generalizing F with
  | empty =>
    ext e
    rw [Finset.prod_empty, one_mul, hF, weightCount_empty, coeff_one]
    split_ifs <;> simp
  | insert a Q ha ih =>
    rw [Finset.prod_insert ha, mul_comm (1 - _), mul_assoc]
    refine ih _ fun e => ?_
    rw [sub_mul, one_mul, map_sub, coeff_monomial_mul, hF e, weightCount_insert m hm ha e]
    split_ifs
    · rw [hF, one_mul]
      push_cast
      ring
    · simp

/-- If every `q` with `m q ≤ e` lies in `Q`, every `c` of weight `e` is supported in `Q`. -/
theorem weightCount_eq_card (m : ι → σ →₀ ℕ) {Q : Finset ι} {e : σ →₀ ℕ}
    (hQ : ∀ q, m q ≤ e → q ∈ Q) :
    weightCount m Q e = Nat.card {c : ι →₀ ℕ // Finsupp.weight m c = e} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩)
  intro q hq
  exact hQ q (h ▸ le_weight_of_ne_zero m (Finsupp.mem_support_iff.1 hq))

end Generic

/-! ### Symmetric `ℕ`-matrices as solutions of `∑_q c_q m_q = α` -/

section SymmetricMatrices

/-- The indices of the factors of `∏ᵢ (1 - xᵢ) ∏_{i<j} (1 - xᵢxⱼ)`: `inl i` for `1 - xᵢ` and
`inr (i, j)`, `i < j`, for `1 - xᵢxⱼ`. -/
abbrev SymIndex : Type := ℕ ⊕ {p : ℕ × ℕ // p.1 < p.2}

/-- The exponent of the monomial of a factor: `εᵢ` for `inl i`, `εᵢ + εⱼ` for `inr (i, j)`. -/
noncomputable def symExp : SymIndex → ℕ →₀ ℕ :=
  Sum.elim (fun i => Finsupp.single i 1) fun p => Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1

/-- The matrix position of an index: `(i, i)` for `inl i`, `(i, j)` for `inr (i, j)`. -/
def symPos : SymIndex → ℕ × ℕ := Sum.elim (fun i => (i, i)) Subtype.val

/-- The index of a matrix position `(i, j)`: the diagonal index `inl i` when `i = j`, and the
pair `inr (min i j, max i j)` otherwise. -/
def symIndexOf (x : ℕ × ℕ) : SymIndex :=
  if h : x.1 < x.2 then Sum.inr ⟨x, h⟩ else
    if h' : x.2 < x.1 then Sum.inr ⟨x.swap, h'⟩ else Sum.inl x.1

/-- The symmetric `(0,1)`-matrix of an index: `E_{ii}` for `inl i`, `E_{ij} + E_{ji}` for
`inr (i, j)`. -/
noncomputable def symMatrixOf : SymIndex → ℕ × ℕ →₀ ℕ :=
  Sum.elim (fun i => Finsupp.single (i, i) 1) fun p =>
    Finsupp.single p.1 1 + Finsupp.single p.1.swap 1

/-- `symIndexOf` is a left inverse of `symPos`. -/
theorem symIndexOf_symPos (q : SymIndex) : symIndexOf (symPos q) = q := by
  rcases q with i | ⟨p, hp⟩
  · simp [symIndexOf, symPos]
  · simp [symIndexOf, symPos, hp]

/-- Distinct indices have distinct matrix positions. -/
theorem symPos_injective : Function.Injective symPos :=
  Function.LeftInverse.injective symIndexOf_symPos

/-- The position of the index of `(i, j)` is `(i, j)` or `(j, i)`. -/
theorem symPos_symIndexOf (x : ℕ × ℕ) :
    symPos (symIndexOf x) = x ∨ symPos (symIndexOf x) = x.swap := by
  obtain ⟨a, b⟩ := x
  unfold symIndexOf
  split_ifs with h h'
  · simp [symPos]
  · simp [symPos]
  · left
    simp only [symPos, Sum.elim_inl, Prod.mk.injEq, true_and]
    omega

/-- The positions `(i, j)` and `(j, i)` have the same index. -/
theorem symIndexOf_swap (x : ℕ × ℕ) : symIndexOf x.swap = symIndexOf x := by
  obtain ⟨a, b⟩ := x
  rcases lt_trichotomy a b with h | rfl | h
  · simp [symIndexOf, h, not_lt_of_gt h]
  · simp [symIndexOf]
  · simp [symIndexOf, h, not_lt_of_gt h]

/-- The entry `(i, j)` of `symMatrixOf q` is `1` if `(i, j)` has index `q`, and `0` otherwise. -/
theorem symMatrixOf_apply (q : SymIndex) (x : ℕ × ℕ) :
    symMatrixOf q x = if symIndexOf x = q then 1 else 0 := by
  obtain ⟨a, b⟩ := x
  rcases q with i | ⟨⟨i, j⟩, hij⟩
  · rcases lt_trichotomy a b with h | rfl | h
    · simp [symMatrixOf, symIndexOf, h, Finsupp.single_apply]
      omega
    · simp [symMatrixOf, symIndexOf, Finsupp.single_apply, eq_comm]
    · simp [symMatrixOf, symIndexOf, h, not_lt_of_gt h, Finsupp.single_apply]
      omega
  · simp only at hij
    rcases lt_trichotomy a b with h | rfl | h
    · simp [symMatrixOf, symIndexOf, h, Finsupp.single_apply]
      split_ifs <;> omega
    · simp [symMatrixOf, symIndexOf, Finsupp.single_apply]
      omega
    · simp [symMatrixOf, symIndexOf, h, not_lt_of_gt h, Finsupp.single_apply]
      split_ifs <;> omega

/-- The entry `(i, j)` of `∑_q c_q E_q` is `c` at the index of `(i, j)`. -/
theorem weight_symMatrixOf_apply (c : SymIndex →₀ ℕ) (x : ℕ × ℕ) :
    Finsupp.weight symMatrixOf c x = c (symIndexOf x) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, symMatrixOf_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Finsupp.sum_ite_self_eq c _

/-- The entry `(i, j)` of the transpose of `A` is the entry `(j, i)` of `A`. -/
theorem transposeMat_apply (A : ℕ × ℕ →₀ ℕ) (x : ℕ × ℕ) : transposeMat A x = A x.swap := by
  simp [transposeMat, Finsupp.equivMapDomain_apply]

/-- The row sums of `symMatrixOf q` are `symExp q`. -/
theorem rowSums_symMatrixOf (q : SymIndex) : rowSums (symMatrixOf q) = symExp q := by
  rcases q with i | p
  · simp [rowSums, symMatrixOf, symExp, Finsupp.mapDomain_single]
  · simp [rowSums, symMatrixOf, symExp, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

/-- The row sums of `∑_q c_q symMatrixOf q` are `∑_q c_q symExp q`. -/
theorem rowSums_weight_symMatrixOf (c : SymIndex →₀ ℕ) :
    rowSums (Finsupp.weight symMatrixOf c) = Finsupp.weight symExp c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [rowSums]
  | add f g hf hg =>
    rw [map_add, map_add, ← hf, ← hg]
    exact Finsupp.mapDomain_add
  | single q k =>
    rw [Finsupp.weight_single, Finsupp.weight_single, rowSums, Finsupp.mapDomain_smul]
    exact congrArg (k • ·) (rowSums_symMatrixOf q)

/-- The matrix `∑_q c_q symMatrixOf q` is symmetric. -/
theorem transposeMat_weight_symMatrixOf (c : SymIndex →₀ ℕ) :
    transposeMat (Finsupp.weight symMatrixOf c) = Finsupp.weight symMatrixOf c := by
  ext x
  rw [transposeMat_apply, weight_symMatrixOf_apply, weight_symMatrixOf_apply, symIndexOf_swap]

/-- A symmetric matrix `A` is `∑_q c_q symMatrixOf q`, where `c_q` is the entry of `A` at
`symPos q`. -/
theorem weight_symMatrixOf_comapDomain {A : ℕ × ℕ →₀ ℕ} (hA : transposeMat A = A) :
    Finsupp.weight symMatrixOf (A.comapDomain symPos symPos_injective.injOn) = A := by
  ext x
  rw [weight_symMatrixOf_apply, Finsupp.comapDomain_apply]
  rcases symPos_symIndexOf x with h | h
  · rw [h]
  · rw [h, ← transposeMat_apply, hA]

/-- The symmetric `ℕ`-matrices with `row(A) = α` correspond to the `c : SymIndex →₀ ℕ` with
`∑_q c_q symExp q = α`: `c` lists the diagonal and the entries above it. -/
noncomputable def symMatrixEquiv (α : ℕ →₀ ℕ) :
    {c : SymIndex →₀ ℕ // Finsupp.weight symExp c = α} ≃
      {A : ℕ × ℕ →₀ ℕ // transposeMat A = A ∧ rowSums A = α} where
  toFun c := ⟨Finsupp.weight symMatrixOf c.1, transposeMat_weight_symMatrixOf _, by
    rw [rowSums_weight_symMatrixOf, c.2]⟩
  invFun A := ⟨A.1.comapDomain symPos symPos_injective.injOn, by
    rw [← rowSums_weight_symMatrixOf, weight_symMatrixOf_comapDomain A.2.1, A.2.2]⟩
  left_inv c := Subtype.ext (Finsupp.ext fun q => by
    rw [Finsupp.comapDomain_apply, weight_symMatrixOf_apply, symIndexOf_symPos])
  right_inv A := Subtype.ext (weight_symMatrixOf_comapDomain A.2.1)

/-- The exponent `symExp q` is nonzero. -/
theorem symExp_ne_zero (q : SymIndex) : symExp q ≠ 0 := by
  rcases q with i | p <;> simp [symExp]

/-- Only finitely many `i` satisfy `εᵢ ≤ d`. -/
theorem finite_single_le (d : ℕ →₀ ℕ) : {i : ℕ | Finsupp.single i 1 ≤ d}.Finite :=
  d.support.finite_toSet.subset fun _ hi =>
    Finsupp.mem_support_iff.2 (Nat.one_le_iff_ne_zero.1 (Finsupp.single_le_iff.1 hi))

/-- Only finitely many pairs `i < j` satisfy `εᵢ + εⱼ ≤ d`. -/
theorem finite_single_add_single_le (d : ℕ →₀ ℕ) :
    {p : {p : ℕ × ℕ // p.1 < p.2} |
      Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 ≤ d}.Finite := by
  refine ((d.support ×ˢ d.support).finite_toSet.preimage
    Subtype.val_injective.injOn).subset fun p hp => ?_
  have h1 : Finsupp.single p.1.1 1 ≤ d := le_self_add.trans hp
  have h2 : Finsupp.single p.1.2 1 ≤ d := le_add_self.trans hp
  simp only [Set.mem_preimage, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
    Finsupp.mem_support_iff]
  exact ⟨Nat.one_le_iff_ne_zero.1 (Finsupp.single_le_iff.1 h1),
    Nat.one_le_iff_ne_zero.1 (Finsupp.single_le_iff.1 h2)⟩

/-- The finite set of indices `q` with `symExp q ≤ d`. -/
noncomputable def symIndexFinset (d : ℕ →₀ ℕ) : Finset SymIndex :=
  (finite_single_le d).toFinset.disjSum (finite_single_add_single_le d).toFinset

/-- An index `q` with `symExp q ≤ e ≤ d` lies in `symIndexFinset d`. -/
theorem mem_symIndexFinset {d e : ℕ →₀ ℕ} (he : e ≤ d) {q : SymIndex} (hq : symExp q ≤ e) :
    q ∈ symIndexFinset d := by
  rcases q with i | p
  · exact Finset.inl_mem_disjSum.2 ((Set.Finite.mem_toFinset _).2 (hq.trans he))
  · exact Finset.inr_mem_disjSum.2 ((Set.Finite.mem_toFinset _).2 (hq.trans he))

/-- The number of symmetric `ℕ`-matrices with `row(A) = α` is `weightCount`. -/
theorem card_symmetric_rowSums_eq_weightCount {d α : ℕ →₀ ℕ} (hα : α ≤ d) :
    Nat.card {A : ℕ × ℕ →₀ ℕ // transposeMat A = A ∧ rowSums A = α} =
      weightCount symExp (symIndexFinset d) α := by
  rw [weightCount_eq_card symExp fun q hq => mem_symIndexFinset hα hq,
    Nat.card_congr (symMatrixEquiv α)]

/-- There are finitely many symmetric `ℕ`-matrices with `row(A) = α`. -/
theorem finite_symmetric_rowSums (α : ℕ →₀ ℕ) :
    Finite {A : ℕ × ℕ →₀ ℕ // transposeMat A = A ∧ rowSums A = α} := by
  have : Finite {c : SymIndex →₀ ℕ //
      c.support ⊆ symIndexFinset α ∧ Finsupp.weight symExp c = α} :=
    (finite_support_subset_weight_eq symExp symExp_ne_zero (symIndexFinset α) α).to_subtype
  have e : {c : SymIndex →₀ ℕ // c.support ⊆ symIndexFinset α ∧ Finsupp.weight symExp c = α} ≃
      {c : SymIndex →₀ ℕ // Finsupp.weight symExp c = α} :=
    Equiv.subtypeEquivRight fun c => ⟨fun h => h.2, fun h => ⟨fun q hq =>
      mem_symIndexFinset le_rfl (h ▸ le_weight_of_ne_zero symExp (Finsupp.mem_support_iff.1 hq)),
      h⟩⟩
  exact Finite.of_equiv _ (e.trans (symMatrixEquiv α))

end SymmetricMatrices

section SchurSum

open scoped MvPowerSeries.WithPiTopology

/-- Given the bijection of Corollary 7.13.7, `∑_{λ ⊢ |α|} K_{λα}` is the number of symmetric
`ℕ`-matrices with `row(A) = α`. -/
theorem sum_kostka_eq_card_symmetric_rowSums (α : ℕ →₀ ℕ)
    (hRSK : (∀ A : ℕ × ℕ →₀ ℕ, transposeMat A = A → rowSums A = α →
      ∃ (μ : YoungDiagram) (P : SemistandardYoungTableau μ),
        (∀ k, tabContent P k = α k) ∧ rsk A = (ssytRows P, ssytRows P)) ∧
    ∀ (μ : YoungDiagram) (P : SemistandardYoungTableau μ), (∀ k, tabContent P k = α k) →
      ∃! A : ℕ × ℕ →₀ ℕ, transposeMat A = A ∧ rowSums A = α ∧ (rsk A).1 = ssytRows P) :
    ∑ p : α.degree.Partition, kostka (youngDiagramOf p) α =
      Nat.card {A : ℕ × ℕ →₀ ℕ // transposeMat A = A ∧ rowSums A = α} := by
  set N := α.degree
  let Φ : (Σ p : N.Partition,
      {T : SemistandardYoungTableau (youngDiagramOf p) // ∀ k, tabContent T k = α k}) →
      {A : ℕ × ℕ →₀ ℕ // transposeMat A = A ∧ rowSums A = α} := fun x =>
    ⟨(hRSK.2 _ x.2.1 x.2.2).exists.choose, (hRSK.2 _ x.2.1 x.2.2).exists.choose_spec.1,
      (hRSK.2 _ x.2.1 x.2.2).exists.choose_spec.2.1⟩
  have hΦ : ∀ x, (rsk (Φ x).1).1 = ssytRows x.2.1 := fun x =>
    (hRSK.2 _ x.2.1 x.2.2).exists.choose_spec.2.2
  have hbij : Function.Bijective Φ := by
    refine ⟨fun x y hxy => ?_, fun A => ?_⟩
    · obtain ⟨p, T, hT⟩ := x
      obtain ⟨p', T', hT'⟩ := y
      have hrows : ssytRows T = ssytRows T' := by
        rw [← hΦ ⟨p, T, hT⟩, ← hΦ ⟨p', T', hT'⟩, hxy]
      have h := ssytRows_injective T T' hrows
      obtain rfl : p = p' :=
        (bijOn_youngDiagramOf N).injOn (Set.mem_univ _) (Set.mem_univ _) (congrArg Sigma.fst h)
      obtain rfl : T = T' := eq_of_heq (Sigma.mk.inj h).2
      rfl
    · obtain ⟨A, hsym, hrow⟩ := A
      obtain ⟨μ, P, hP, hrsk⟩ := hRSK.1 A hsym hrow
      obtain ⟨p, -, rfl⟩ :=
        (bijOn_youngDiagramOf N).surjOn (degree_eq_card_of_tabContent_eq P α hP).symm
      refine ⟨⟨p, P, hP⟩, Subtype.ext ?_⟩
      exact (hRSK.2 _ P hP).unique (hRSK.2 _ P hP).exists.choose_spec
        ⟨hsym, hrow, by rw [hrsk]⟩
  have := finite_symmetric_rowSums α
  have : Finite (Σ p : N.Partition,
      {T : SemistandardYoungTableau (youngDiagramOf p) // ∀ k, tabContent T k = α k}) :=
    Finite.of_injective Φ hbij.1
  have :∀ p : N.Partition,
      Finite {T : SemistandardYoungTableau (youngDiagramOf p) // ∀ k, tabContent T k = α k} :=
    fun p => Finite.of_injective (fun T => (⟨p, T⟩ : Σ q : N.Partition,
      {T : SemistandardYoungTableau (youngDiagramOf q) // ∀ k, tabContent T k = α k}))
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  rw [← Nat.card_congr (Equiv.ofBijective Φ hbij), Nat.card_sigma]
  rfl

end SchurSum

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries

/-! ### Corollary 7.13.8 (p. 330) -/

section SchurSum

open scoped MvPowerSeries.WithPiTopology

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- The products `∏ᵢ (1 - xᵢ)` and `∏_{i<j} (1 - xᵢxⱼ)` converge, and if `F` is the series whose
coefficient of `x^α` is the number of symmetric `ℕ`-matrices `A` with `row(A) = α`, then
`∏ᵢ (1 - xᵢ) · ∏_{i<j} (1 - xᵢxⱼ) · F = 1`; that is, the coefficient of `x^α` in
`1 / (∏ᵢ (1 - xᵢ) ∏_{i<j} (1 - xᵢxⱼ))` is the number of symmetric `ℕ`-matrices with
`row(A) = α` (the "[why?]" in the proof of Corollary 7.13.8, p. 330). Coefficients in any
commutative ring `R` with a Hausdorff topology, with the topology of coefficientwise
convergence. -/
@[enumerative_combinatorics "lem_7_13_p330_symMatrix_series"]
theorem multipliable_one_sub_X_and_tprod_mul_symMatrixSeries [T2Space R] :
    Multipliable (fun i : ℕ => (1 - X i : MvPowerSeries ℕ R)) ∧
      Multipliable (fun p : {p : ℕ × ℕ // p.1 < p.2} =>
        (1 - X p.1.1 * X p.1.2 : MvPowerSeries ℕ R)) ∧
      ∀ F : MvPowerSeries ℕ R,
        (∀ α, coeff α F =
          (Nat.card {A : ℕ × ℕ →₀ ℕ // transposeMat A = A ∧ rowSums A = α} : R)) →
        (∏' i : ℕ, (1 - X i : MvPowerSeries ℕ R)) *
            (∏' p : {p : ℕ × ℕ // p.1 < p.2}, (1 - X p.1.1 * X p.1.2 : MvPowerSeries ℕ R)) *
            F = 1 := by
  have h1 : (fun i : ℕ => (1 - X i : MvPowerSeries ℕ R)) =
      fun i => 1 - monomial (Finsupp.single i 1) 1 := rfl
  have h2 : (fun p : {p : ℕ × ℕ // p.1 < p.2} => (1 - X p.1.1 * X p.1.2 : MvPowerSeries ℕ R)) =
      fun p => 1 - monomial (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) 1 := by
    funext p
    rw [X, X, monomial_mul_monomial, mul_one]
  refine ⟨multipliable_one_sub_monomial _ finite_single_le,
    h2 ▸ multipliable_one_sub_monomial _ finite_single_add_single_le,
    fun F hF => ?_⟩
  rw [h1, h2]
  ext d
  have hG : ∀ e ≤ d,
      coeff e ((∏' i : ℕ, (1 - monomial (Finsupp.single i 1) (1 : R))) *
        ∏' p : {p : ℕ × ℕ // p.1 < p.2},
          (1 - monomial (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) (1 : R))) =
      coeff e ((∏ i ∈ (finite_single_le d).toFinset,
          (1 - monomial (Finsupp.single i 1) (1 : R))) *
        ∏ p ∈ (finite_single_add_single_le d).toFinset,
          (1 - monomial (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) (1 : R))) :=
    fun e he => coeff_mul_congr_of_forall_le
      (fun e' he' => coeff_tprod_one_sub_monomial _ finite_single_le
        (he'.trans he))
      (fun e' he' => coeff_tprod_one_sub_monomial _
        finite_single_add_single_le (he'.trans he))
  let F' : MvPowerSeries ℕ R := fun e =>
    (weightCount symExp (symIndexFinset d) e : R)
  have hF' : ∀ e ≤ d, coeff e F = coeff e F' := fun e he => by
    rw [hF, card_symmetric_rowSums_eq_weightCount he]
    rfl
  have hP : (∏ i ∈ (finite_single_le d).toFinset,
        (1 - monomial (Finsupp.single i 1) (1 : R))) *
      ∏ p ∈ (finite_single_add_single_le d).toFinset,
        (1 - monomial (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) (1 : R)) =
      ∏ q ∈ symIndexFinset d, (1 - monomial (symExp q) (1 : R)) :=
    (Finset.prod_disjSum _ _ fun q => 1 - monomial (symExp q) (1 : R)).symm
  rw [coeff_mul_congr_of_forall_le hG hF', hP,
    prod_one_sub_monomial_mul_eq_one symExp symExp_ne_zero _ F'
      fun e => rfl]

/-- The identity (7.52), `1 / (∏ᵢ (1 - xᵢ) · ∏_{i<j} (1 - xᵢxⱼ)) = ∑_{λ ∈ Par} s_λ(x)`, stated
without inverses: the products `∏ᵢ (1 - xᵢ)` and `∏_{i<j} (1 - xᵢxⱼ)` and the sum
`∑_{λ ∈ Par} s_λ` converge, and the product of the three is `1` (Corollary 7.13.8, p. 330).
Coefficients in any commutative ring `R` with a Hausdorff topology, with the topology of
coefficientwise convergence. -/
@[enumerative_combinatorics "cor_7_13_8"]
theorem tprod_one_sub_X_mul_tprod_mul_tsum_schurFun_eq_one [T2Space R] :
    Multipliable (fun i : ℕ => (1 - X i : MvPowerSeries ℕ R)) ∧
      Multipliable (fun p : {p : ℕ × ℕ // p.1 < p.2} =>
        (1 - X p.1.1 * X p.1.2 : MvPowerSeries ℕ R)) ∧
      Summable (fun l : Par => schurFun R (youngDiagramOf l.2)) ∧
      (∏' i : ℕ, (1 - X i : MvPowerSeries ℕ R)) *
          (∏' p : {p : ℕ × ℕ // p.1 < p.2}, (1 - X p.1.1 * X p.1.2 : MvPowerSeries ℕ R)) *
          (∑' l : Par, schurFun R (youngDiagramOf l.2)) = 1 := by
  obtain ⟨hm1, hm2, hprod⟩ := multipliable_one_sub_X_and_tprod_mul_symMatrixSeries (R := R)
  let S : MvPowerSeries ℕ R := fun α =>
    (Nat.card {A : ℕ × ℕ →₀ ℕ // transposeMat A = A ∧ rowSums A = α} : R)
  have hS : HasSum (fun l : Par => schurFun R (youngDiagramOf l.2)) S := by
    rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro α
    let s : Finset Par := Finset.univ.map ⟨Sigma.mk α.degree, sigma_mk_injective⟩
    have h0 : ∀ l ∉ s, coeff α (schurFun R (youngDiagramOf l.2)) = 0 := by
      rintro ⟨n, p⟩ hl
      have hn : n ≠ α.degree := by
        rintro rfl
        exact hl (Finset.mem_map_of_mem _ (Finset.mem_univ p))
      change (kostka (youngDiagramOf p) α : R) = 0
      rw [kostka_youngDiagramOf_eq_zero p hn.symm, Nat.cast_zero]
    have hsum : ∑ l ∈ s, coeff α (schurFun R (youngDiagramOf l.2)) = coeff α S := by
      rw [Finset.sum_map]
      change ∑ p : α.degree.Partition, (kostka (youngDiagramOf p) α : R) = (Nat.card _ : R)
      rw [← sum_kostka_eq_card_symmetric_rowSums α (rsk_symmetric_rowSums_bijective α),
        Nat.cast_sum]
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero h0
  exact ⟨hm1, hm2, hS.summable, hS.tsum_eq ▸ hprod S fun _ => rfl⟩

end SchurSum

end EnumerativeCombinatorics
