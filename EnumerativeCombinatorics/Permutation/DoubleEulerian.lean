/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.YoungTableau.RowInsertion
public import EnumerativeCombinatorics.Permutation.PatternAvoidance
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.RSKDescent
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.PrincipalSpecialization
public import EnumerativeCombinatorics.PlanePartition.HookContent
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.PowerSum
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.PrincipalTable

/-!
# The joint distribution of `maj(w)` and `maj(w⁻¹)`

Corollary 7.23.9 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), Section 7.23,
pp. 385-386: the generating function `F_n(q, t) = ∑_{w ∈ 𝔖_n} q^{maj(w⁻¹)} t^{maj(w)}` as a sum
over the partitions of `n` ((7.117)), and the "double Eulerian" generating function
`∑_n F_n(q, t) zⁿ / ([n]!_q [n]!_t)` as a product and as an exponential; together with the
co-major index `comaj(w)` and the involution `w ↦ w*` of its proof (p. 386).

## Conventions

* `q`, `t`, `z` are the variables `X 0`, `X 1`, `X 2` of `MvPowerSeries (Fin 3) ℚ`;
  `[k]_q = 1 - q^k` and `[k]!_q` is the shared `bracketFactorial`.
* A permutation is `w : Equiv.Perm (Fin n)`, the word `w 0, …, w (n - 1)` with values
  `0, …, n - 1` (the book's `w_1 ⋯ w_n` with values `1, …, n`). Descent sets and `maj` are
  Chapter 1's, with `1`-based positions, and `maj(w⁻¹)` is `imaj w`.
* The map `w ↦ w* = (n + 1 - w_n) ⋯ (n + 1 - w_1)` is `Fin.revPerm * w * Fin.revPerm`.
* Infinite sums and products converge in `MvPowerSeries.WithPiTopology`, coefficientwise; every
  coefficient of the partial sums and products below is eventually constant, so the topology of
  `ℚ` plays no role.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

/-- The co-major index `comaj(w) = ∑_{i ∈ D(w)} (n - i)` of a word of length `n` (p. 386),
`D(w)` the `1`-based descent set. -/
@[enumerative_combinatorics "def_7_23_p386_comaj"]
def comaj {α : Type*} [LinearOrder α] {n : ℕ} (w : Fin n → α) : ℕ :=
  ∑ i ∈ descentSet w, (n - i)

/-- `m` is a descent of a word `w` of length `n` iff `1 ≤ m < n` and `w m < w (m - 1)`
(`0`-indexed letters, `1`-based descent positions). -/
theorem mem_descentSet_iff_lt {α : Type*} [LinearOrder α] {n : ℕ} (w : Fin n → α) (m : ℕ) :
    m ∈ descentSet w ↔ ∃ h : 1 ≤ m ∧ m < n, w ⟨m, h.2⟩ < w ⟨m - 1, by omega⟩ := by
  constructor
  · intro hm
    obtain ⟨h1, h2⟩ := bounds_of_mem_descentSet hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact ⟨⟨h1, h2⟩, (succ_mem_descentSet_iff w (i := ⟨k, by omega⟩) (j := ⟨k + 1, h2⟩) rfl).1 hm⟩
  · rintro ⟨⟨h1, h2⟩, hlt⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact (succ_mem_descentSet_iff w (i := ⟨k, by omega⟩) (j := ⟨k + 1, h2⟩) rfl).2 hlt

/-- The descent set of `w*` is `{n - i : i ∈ D(w)}`. -/
theorem descentSet_revPerm_mul_mul_revPerm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    descentSet ⇑(Fin.revPerm * w * Fin.revPerm : Equiv.Perm (Fin n)) =
      (descentSet ⇑w).image (n - ·) := by
  ext m
  simp only [mem_image, mem_descentSet_iff_lt, Equiv.Perm.coe_mul, Function.comp_apply,
    Fin.revPerm_apply, Fin.rev_lt_rev]
  constructor
  · rintro ⟨h, hlt⟩
    refine ⟨n - m, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have e1 : (⟨m - 1, by omega⟩ : Fin n).rev = ⟨n - m, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have e2 : (⟨m, h.2⟩ : Fin n).rev = ⟨n - m - 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rwa [e1, e2] at hlt
  · rintro ⟨j, ⟨h, hlt⟩, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have e1 : (⟨n - j - 1, by omega⟩ : Fin n).rev = ⟨j, h.2⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have e2 : (⟨n - j, by omega⟩ : Fin n).rev = ⟨j - 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rwa [e1, e2]

/-- The co-major index of `w` is the major index of `w* = (n + 1 - w_n) ⋯ (n + 1 - w_1)`
(proof of Corollary 7.23.9, p. 386). -/
@[enumerative_combinatorics "lem_7_23_p386_comaj_star"]
theorem comaj_eq_maj_revPerm_mul_mul_revPerm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    comaj ⇑w = maj ⇑(Fin.revPerm * w * Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [maj, descentSet_revPerm_mul_mul_revPerm, sum_image, comaj]
  intro a ha b hb hab
  have ha' := ((mem_descentSet_iff_lt _ _).1 (mem_coe.1 ha)).1
  have hb' := ((mem_descentSet_iff_lt _ _).1 (mem_coe.1 hb)).1
  simp only at hab
  omega

/-- The map `w ↦ w*` on `𝔖_n` is an involution (proof of Corollary 7.23.9, p. 386). -/
@[enumerative_combinatorics "lem_7_23_p386_star_involutive"]
theorem involutive_revPerm_mul_mul_revPerm (n : ℕ) :
    Function.Involutive fun w : Equiv.Perm (Fin n) => Fin.revPerm * w * Fin.revPerm := by
  intro w
  ext i
  simp

/-- `(w⁻¹)* = (w*)⁻¹` (proof of Corollary 7.23.9, p. 386). -/
@[enumerative_combinatorics "lem_7_23_p386_star_inv"]
theorem revPerm_mul_inv_mul_revPerm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Fin.revPerm * w⁻¹ * Fin.revPerm = (Fin.revPerm * w * Fin.revPerm)⁻¹ := by
  have h : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
    ext i
    simp [Equiv.Perm.inv_def, Fin.revPerm]
  simp only [mul_inv_rev, h, mul_assoc]

/-! ### The specialization `x_i ↦ q^i z`, `y_j ↦ t^j z` -/

/-- `X a ^ i * X b` is the monomial with exponent `i • a + b`. -/
theorem X_pow_mul_X_eq_monomial (a b : Fin 3) (i : ℕ) :
    (X a ^ i * X b : MvPowerSeries (Fin 3) ℚ) =
      monomial (Finsupp.single a i + Finsupp.single b 1) 1 := by
  rw [X_pow_eq, X_def, monomial_mul_monomial, one_mul]

/-- `X a ^ i * X b` has constant coefficient `0`. -/
theorem constantCoeff_X_pow_mul_X (a b : Fin 3) (i : ℕ) :
    constantCoeff (X a ^ i * X b : MvPowerSeries (Fin 3) ℚ) = 0 := by
  simp

/-- For `a ≠ b`, the family `i ↦ X a ^ i * X b` can be substituted into a power series. -/
theorem hasSubst_X_pow_mul_X {a b : Fin 3} (hab : a ≠ b) :
    HasSubst (fun i : ℕ => (X a ^ i * X b : MvPowerSeries (Fin 3) ℚ)) := by
  refine HasSubst.mk (fun i => ?_) (fun d => ?_)
  · rw [constantCoeff_X_pow_mul_X]
    exact IsNilpotent.zero
  · apply (Set.finite_singleton (d a)).subset
    intro i hi
    simp only [Set.mem_ofPred_eq, X_pow_mul_X_eq_monomial, coeff_monomial] at hi
    split_ifs at hi with h
    · simp [h, Ne.symm hab]
    · exact absurd rfl hi

/-- The substitution `x_i ↦ q^i z`, `y_j ↦ t^j z` from `ℚ[[x, y]]` to `ℚ[[q, t, z]]`. -/
noncomputable def dblSpecVars : ℕ ⊕ ℕ → MvPowerSeries (Fin 3) ℚ :=
  Sum.elim (fun i => X 0 ^ i * X 2) (fun j => X 1 ^ j * X 2)

/-- The substitution `x_i ↦ q^i z`, `y_j ↦ t^j z` is admissible. -/
theorem hasSubst_dblSpecVars : HasSubst dblSpecVars := by
  refine HasSubst.mk (fun s => ?_) (fun d => ?_)
  · rcases s with i | j
    · simp [dblSpecVars]
    · simp [dblSpecVars]
  · apply (((hasSubst_X_pow_mul_X (show (0 : Fin 3) ≠ 2 by decide)).coeff_zero d).image
      Sum.inl |>.union (((hasSubst_X_pow_mul_X (show (1 : Fin 3) ≠ 2 by decide)).coeff_zero
        d).image Sum.inr)).subset
    rintro (i | j) h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨j, h, rfl⟩

/-- Renaming the variables along an injective map is an admissible substitution. -/
theorem hasSubst_X_comp {σ τ : Type*} {g : σ → τ} (hg : Function.Injective g) :
    HasSubst (fun s => (X (g s) : MvPowerSeries τ ℚ)) := by
  refine HasSubst.mk (fun s => ?_) (fun d => ?_)
  · simp
  · apply (d.support.finite_toSet.preimage hg.injOn).subset
    intro s hs
    classical
    rw [Set.mem_ofPred_eq, coeff_X] at hs
    split_ifs at hs with h
    · simp [h]
    · exact absurd rfl hs

/-- On a series in the `x` variables, `dblSpecVars` is the substitution `x_i ↦ q^i z`. -/
theorem subst_dblSpecVars_xVars (f : MvPowerSeries ℕ ℚ) :
    subst dblSpecVars (xVars ℚ f) = subst (fun i : ℕ => (X 0 ^ i * X 2 : MvPowerSeries (Fin 3) ℚ))
      f := by
  change subst dblSpecVars (rename Sum.inl f) = _
  rw [rename_eq_subst, Function.comp_def,
    subst_comp_subst_apply (hasSubst_X_comp Sum.inl_injective) hasSubst_dblSpecVars]
  congr 1
  funext s
  rw [subst_X hasSubst_dblSpecVars]
  rfl

/-- On a series in the `y` variables, `dblSpecVars` is the substitution `y_j ↦ t^j z`. -/
theorem subst_dblSpecVars_yVars (f : MvPowerSeries ℕ ℚ) :
    subst dblSpecVars (yVars ℚ f) = subst (fun i : ℕ => (X 1 ^ i * X 2 : MvPowerSeries (Fin 3) ℚ))
      f := by
  change subst dblSpecVars (rename Sum.inr f) = _
  rw [rename_eq_subst, Function.comp_def,
    subst_comp_subst_apply (hasSubst_X_comp Sum.inr_injective) hasSubst_dblSpecVars]
  congr 1
  funext s
  rw [subst_X hasSubst_dblSpecVars]
  rfl

/-- The image of the monomial `x^d` under `x_i ↦ X a ^ i * X b` is the monomial
`X a ^ (∑ i dᵢ) * X b ^ |d|`. -/
theorem prod_X_pow_mul_X_pow (a b : Fin 3) (d : ℕ →₀ ℕ) :
    (d.prod fun s e => (X a ^ s * X b : MvPowerSeries (Fin 3) ℚ) ^ e) =
      monomial (Finsupp.single a (d.sum fun i e => i * e) + Finsupp.single b d.degree) 1 := by
  simp only [X_pow_mul_X_eq_monomial, monomial_pow, one_pow, Finsupp.prod]
  rw [prod_monomial, prod_const_one]
  congr 1
  simp only [smul_add, sum_add_distrib, Finsupp.smul_single, smul_eq_mul,
    Finsupp.sum, Finsupp.degree, ← Finsupp.single_finsetSum, mul_comm, one_mul]
  rfl

/-- The coefficients of a one-variable series `p` evaluated at `X a`: that of `X a ^ k` is the
`k`-th coefficient of `p`, and every other coefficient is `0`. -/
theorem coeff_subst_X (a : Fin 3) (p : PowerSeries ℚ) (e : Fin 3 →₀ ℕ) :
    coeff e (PowerSeries.subst (X a : MvPowerSeries (Fin 3) ℚ) p) =
      if e = Finsupp.single a (e a) then PowerSeries.coeff (e a) p else 0 := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X a)]
  simp_rw [X_pow_eq, coeff_monomial]
  split_ifs with h
  · rw [finsum_eq_single _ (e a)]
    · simp [← h]
    · intro k hk
      rw [if_neg, smul_zero]
      rintro rfl
      simp at hk
  · refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    rw [if_neg, smul_zero]
    rintro rfl
    simp at h

/-- On a series homogeneous of degree `n`, `x_i ↦ q^i z` is `zⁿ ps(f)(q)`. -/
theorem subst_X_pow_mul_X_of_homogeneous {a b : Fin 3} (hab : a ≠ b) {n : ℕ}
    (f : MvPowerSeries ℕ ℚ) (hf : ∀ d, coeff d f ≠ 0 → d.degree = n) :
    subst (fun i : ℕ => (X a ^ i * X b : MvPowerSeries (Fin 3) ℚ)) f =
      X b ^ n * PowerSeries.subst (X a : MvPowerSeries (Fin 3) ℚ)
        (principalSpecialization ℚ f) := by
  ext e
  rw [coeff_subst (hasSubst_X_pow_mul_X hab)]
  simp_rw [prod_X_pow_mul_X_pow, coeff_monomial]
  rw [X_pow_eq, coeff_monomial_mul]
  have hba : b ≠ a := Ne.symm hab
  by_cases hE : e = Finsupp.single a (e a) + Finsupp.single b n
  · have hle : Finsupp.single b n ≤ e := by rw [hE]; exact le_add_self
    have hsub : e - Finsupp.single b n = Finsupp.single a (e a) := by
      conv_lhs => rw [hE]
      simp
    rw [if_pos hle, one_mul, coeff_subst_X, hsub, if_pos (by simp), principalSpecialization,
      PowerSeries.coeff_mk]
    simp only [Finsupp.single_eq_same]
    refine finsum_congr fun d => ?_
    by_cases hd : coeff d f = 0
    · simp [hd]
    · rw [hf d hd]
      by_cases hw : (d.sum fun i e => i * e) = e a
      · rw [if_pos hw, if_pos, smul_eq_mul, mul_one]
        rw [hw]
        exact hE
      · rw [if_neg hw, if_neg, smul_zero]
        intro h
        apply hw
        have := congr_arg (fun g : Fin 3 →₀ ℕ => g a) h
        simpa [Finsupp.single_apply, hba] using this.symm
  · rw [finsum_eq_zero_of_forall_eq_zero]
    · rw [coeff_subst_X]
      split_ifs with hle h2
      · exfalso
        apply hE
        rw [← tsub_add_cancel_of_le hle, h2]
        congr 2
        simp [hba]
      all_goals simp
    · intro d
      by_cases hd : coeff d f = 0
      · simp [hd]
      · rw [hf d hd, if_neg, smul_zero]
        intro h
        apply hE
        have := congr_arg (fun g : Fin 3 →₀ ℕ => g a) h
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply, hba,
          if_false, add_zero] at this
        rw [this]
        exact h

/-- Evaluating a one-variable series at `X a` keeps its constant coefficient. -/
theorem constantCoeff_subst_X (a : Fin 3) (p : PowerSeries ℚ) :
    constantCoeff (PowerSeries.subst (X a : MvPowerSeries (Fin 3) ℚ) p) =
      PowerSeries.constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_X, if_pos (by simp)]
  simp

/-- Evaluating a one-variable series at `X a` commutes with taking inverses. -/
theorem subst_X_inv (a : Fin 3) (p : PowerSeries ℚ) :
    PowerSeries.subst (X a : MvPowerSeries (Fin 3) ℚ) p⁻¹ =
      (PowerSeries.subst (X a : MvPowerSeries (Fin 3) ℚ) p)⁻¹ := by
  by_cases hp : PowerSeries.constantCoeff p = 0
  · rw [PowerSeries.inv_eq_zero.2 hp, (inv_eq_zero (σ := Fin 3)).2
      (by rw [constantCoeff_subst_X, hp])]
    rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X a), map_zero]
  · have hc : constantCoeff (PowerSeries.subst (X a : MvPowerSeries (Fin 3) ℚ) p) ≠ 0 := by
      rwa [constantCoeff_subst_X]
    rw [MvPowerSeries.eq_inv_iff_mul_eq_one hc,
      ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X a), ← map_mul,
      PowerSeries.inv_mul_cancel _ hp, map_one]

/-- Evaluating `[n]!_x` at `x = X a` gives `[n]!` in `X a`. -/
theorem subst_X_bracketFactorial (a : Fin 3) (n : ℕ) :
    PowerSeries.subst (X a : MvPowerSeries (Fin 3) ℚ)
        (bracketFactorial (PowerSeries.X : PowerSeries ℚ) n) =
      bracketFactorial (X a) n := by
  rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X a), bracketFactorial,
    bracketFactorial, map_prod]
  simp only [map_sub, map_one, map_pow, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X (PowerSeries.HasSubst.X a)]

/-- The principal specialization of `s_μ`, evaluated at `X a`:
`X a ^ b(μ) / ∏_{u ∈ μ} (1 - X a ^ h(u))`. -/
theorem subst_X_principalSpecialization_schurFun (a : Fin 3) (μ : YoungDiagram) :
    PowerSeries.subst (X a : MvPowerSeries (Fin 3) ℚ) (principalSpecialization ℚ (schurFun ℚ μ)) =
      X a ^ rowIndexSum μ * (∏ u ∈ μ.cells, (1 - X a ^ hookLength μ u))⁻¹ := by
  rw [principalSpecialization_schurFun, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X a),
    map_mul, PowerSeries.coe_substAlgHom, subst_X_inv, ← PowerSeries.coe_substAlgHom
      (PowerSeries.HasSubst.X a), map_pow, map_prod]
  simp only [map_sub, map_one, map_pow, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X (PowerSeries.HasSubst.X a)]

/-- The principal specialization of `L_{co(v)}`, evaluated at `X a` and multiplied by
`[n]!`, is `X a ^ comaj(v)`. -/
theorem subst_X_principalSpecialization_fundamentalQSym_mul (a : Fin 3) {n : ℕ}
    (v : Equiv.Perm (Fin n)) :
    PowerSeries.subst (X a : MvPowerSeries (Fin 3) ℚ)
        (principalSpecialization ℚ (fundamentalQSym ℚ (descentComp v))) *
      bracketFactorial (X a) n = X a ^ comaj ⇑v := by
  rw [← subst_X_bracketFactorial, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X a),
    ← map_mul, principalSpecialization_fundamentalQSym_mul_bracketFactorial, descentComp,
    partialSumSet_compOfSet (descentSet_subset_Icc _), map_pow,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X (PowerSeries.HasSubst.X a), comaj]

/-- `s_μ` for `μ ⊢ n` is homogeneous of degree `n`. -/
theorem degree_of_coeff_schurFun_ne_zero {n : ℕ} (μ : n.Partition) (d : ℕ →₀ ℕ)
    (h : coeff d (schurFun ℚ (youngDiagramOf μ)) ≠ 0) : d.degree = n := by
  have hk : kostka (youngDiagramOf μ) d ≠ 0 := by
    intro h0
    apply h
    change ((kostka (youngDiagramOf μ) d : ℕ) : ℚ) = 0
    rw [h0, Nat.cast_zero]
  obtain ⟨⟨T, hT⟩⟩ := (Nat.card_ne_zero.1 hk).1
  rw [degree_eq_card_of_tabContent_eq T d hT]
  exact (bijOn_youngDiagramOf n).mapsTo (Set.mem_univ μ)

/-- `L_α` for `α ⊨ n` is homogeneous of degree `n`. -/
theorem degree_of_coeff_fundamentalQSym_ne_zero {n : ℕ} (α : Composition n) (d : ℕ →₀ ℕ)
    (h : coeff d (fundamentalQSym ℚ α) ≠ 0) : d.degree = n := by
  by_contra hd
  apply h
  change ((Nat.card _ : ℕ) : ℚ) = 0
  rw [Nat.cast_eq_zero, Nat.card_eq_zero]
  left
  constructor
  rintro ⟨i, -, rfl⟩
  apply hd
  simp [funContent, map_sum, Finsupp.degree_single]

/-- For `f`, `g` homogeneous of degree `n`, the specialization `x_i ↦ q^i z`, `y_j ↦ t^j z`
of `f(x) g(y)` is `z^{2n} ps(f)(q) ps(g)(t)`. -/
theorem subst_dblSpecVars_xVars_mul_yVars {n : ℕ} (f g : MvPowerSeries ℕ ℚ)
    (hf : ∀ d, coeff d f ≠ 0 → d.degree = n) (hg : ∀ d, coeff d g ≠ 0 → d.degree = n) :
    subst dblSpecVars (xVars ℚ f * yVars ℚ g) =
      X 2 ^ n * X 2 ^ n * (PowerSeries.subst (X 0 : MvPowerSeries (Fin 3) ℚ)
        (principalSpecialization ℚ f) * PowerSeries.subst (X 1 : MvPowerSeries (Fin 3) ℚ)
          (principalSpecialization ℚ g)) := by
  rw [← coe_substAlgHom hasSubst_dblSpecVars, map_mul, coe_substAlgHom, subst_dblSpecVars_xVars,
    subst_dblSpecVars_yVars, subst_X_pow_mul_X_of_homogeneous (by decide) f hf,
    subst_X_pow_mul_X_of_homogeneous (by decide) g hg]
  ring

/-- Multiplication by `z^k` is injective. -/
theorem eq_of_X_pow_mul_eq (k : ℕ) {F G : MvPowerSeries (Fin 3) ℚ}
    (h : X 2 ^ k * F = X 2 ^ k * G) : F = G := by
  ext e
  have := congr_arg (coeff (e + Finsupp.single 2 k)) h
  simpa only [X_pow_eq, coeff_monomial_mul, le_add_self, if_true, add_tsub_cancel_right,
    one_mul] using this

/-- Corollary 7.23.9, (7.117) (p. 385): `F_n(q, t) = ∑_{w ∈ 𝔖_n} q^{maj(w⁻¹)} t^{maj(w)}` equals
`∑_{λ ⊢ n} q^{b(λ)} t^{b(λ)} [n]!_q [n]!_t / ∏_{u ∈ λ} [h(u)]_q [h(u)]_t`, with `q = X 0`,
`t = X 1` and `[k]_q = 1 - q^k`. -/
@[enumerative_combinatorics "cor_7_23_9a"]
theorem sum_X_pow_imaj_mul_X_pow_maj (n : ℕ) :
    (∑ w : Equiv.Perm (Fin n), X 0 ^ imaj w * X 1 ^ maj ⇑w : MvPowerSeries (Fin 3) ℚ) =
      ∑ μ : n.Partition,
        X 0 ^ rowIndexSum (youngDiagramOf μ) * X 1 ^ rowIndexSum (youngDiagramOf μ) *
          bracketFactorial (X 0) n * bracketFactorial (X 1) n *
          (∏ c ∈ (youngDiagramOf μ).cells,
            (1 - X 0 ^ hookLength (youngDiagramOf μ) c) *
              (1 - X 1 ^ hookLength (youngDiagramOf μ) c))⁻¹ := by
  have key := congr_arg (fun F => substAlgHom hasSubst_dblSpecVars F *
    (bracketFactorial (X 0) n * bracketFactorial (X 1) n))
    (sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym ℚ n)
  simp only [map_sum, sum_mul] at key
  simp only [coe_substAlgHom] at key
  simp_rw [subst_dblSpecVars_xVars_mul_yVars _ _ (degree_of_coeff_schurFun_ne_zero _)
    (degree_of_coeff_schurFun_ne_zero _), subst_dblSpecVars_xVars_mul_yVars _ _
    (degree_of_coeff_fundamentalQSym_ne_zero _) (degree_of_coeff_fundamentalQSym_ne_zero _),
    subst_X_principalSpecialization_schurFun] at key
  have hL : ∀ w : Equiv.Perm (Fin n), X 2 ^ n * X 2 ^ n *
      (PowerSeries.subst (X 0 : MvPowerSeries (Fin 3) ℚ)
        (principalSpecialization ℚ (fundamentalQSym ℚ (descentComp w⁻¹))) *
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 3) ℚ)
          (principalSpecialization ℚ (fundamentalQSym ℚ (descentComp w)))) *
      (bracketFactorial (X 0) n * bracketFactorial (X 1) n) =
      X 2 ^ (n + n) * (X 0 ^ comaj ⇑w⁻¹ * X 1 ^ comaj ⇑w) := by
    intro w
    rw [← subst_X_principalSpecialization_fundamentalQSym_mul 0 w⁻¹,
      ← subst_X_principalSpecialization_fundamentalQSym_mul 1 w]
    ring
  simp_rw [hL] at key
  rw [← mul_sum] at key
  have hstar : (∑ w : Equiv.Perm (Fin n), X 0 ^ comaj ⇑w⁻¹ * X 1 ^ comaj ⇑w :
      MvPowerSeries (Fin 3) ℚ) = ∑ w : Equiv.Perm (Fin n), X 0 ^ imaj w * X 1 ^ maj ⇑w := by
    refine (Fintype.sum_equiv ((involutive_revPerm_mul_mul_revPerm n).toPerm _) _ _
      fun v => ?_).symm
    simp only [Function.Involutive.coe_toPerm]
    rw [← revPerm_mul_inv_mul_revPerm, comaj_eq_maj_revPerm_mul_mul_revPerm,
      comaj_eq_maj_revPerm_mul_mul_revPerm]
    have hinv : ∀ u : Equiv.Perm (Fin n),
        Fin.revPerm * (Fin.revPerm * u * Fin.revPerm) * Fin.revPerm = u :=
      involutive_revPerm_mul_mul_revPerm n
    rw [hinv, hinv, imaj]
  rw [← hstar]
  apply eq_of_X_pow_mul_eq (n + n)
  rw [← key, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, MvPowerSeries.mul_inv_rev]
  ring

/-! ### Topology: the substitutions are continuous, and `z ↦ z²` is an embedding -/

section Topology

open scoped MvPowerSeries.WithPiTopology

/-- An admissible substitution of rational power series is continuous for the coefficientwise
topology. -/
theorem continuous_subst_rat {σ τ : Type*} {a : σ → MvPowerSeries τ ℚ} (ha : HasSubst a) :
    Continuous (subst a : MvPowerSeries σ ℚ → MvPowerSeries τ ℚ) := by
  refine continuous_pi fun e => ?_
  have hfin : (Function.support fun d : σ →₀ ℕ =>
      coeff e (d.prod fun s k => a s ^ k)).Finite := by
    have := coeff_subst_finite (R := ℚ) ha (fun _ => (1 : ℚ)) e
    have h2 : (fun d : σ →₀ ℕ => coeff d (fun _ => (1 : ℚ)) •
        coeff e (d.prod fun s k => a s ^ k)) = fun d => coeff e (d.prod fun s k => a s ^ k) :=
      funext fun d => by
        change (1 : ℚ) • _ = _
        exact one_smul ℚ _
    rw [h2] at this
    exact this
  have heq : (fun f : MvPowerSeries σ ℚ => coeff e (subst a f)) = fun f =>
      ∑ d ∈ hfin.toFinset, coeff d f • coeff e (d.prod fun s k => a s ^ k) := by
    funext f
    rw [coeff_subst ha, finsum_eq_sum_of_support_subset]
    intro d hd
    simp only [Function.mem_support, Set.Finite.coe_toFinset] at hd ⊢
    rw [smul_eq_mul] at hd
    exact right_ne_zero_of_mul hd
  change Continuous fun f => coeff e (subst a f)
  rw [heq]
  exact continuous_finsetSum _ fun d _ =>
    (WithPiTopology.continuous_coeff ℚ d).smul continuous_const

/-- An algebra map of power series commutes with inverting a series with nonzero constant
coefficient. -/
theorem algHom_inv {σ τ : Type*} (φ : MvPowerSeries σ ℚ →ₐ[ℚ] MvPowerSeries τ ℚ)
    (u : MvPowerSeries σ ℚ) (hu : constantCoeff u ≠ 0) : φ u⁻¹ = (φ u)⁻¹ := by
  have h1 : φ u⁻¹ * φ u = 1 := by
    rw [← map_mul, MvPowerSeries.inv_mul_cancel _ hu, map_one]
  have hc : constantCoeff (φ u) ≠ 0 := by
    intro h0
    have := congr_arg constantCoeff h1
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  exact (MvPowerSeries.eq_inv_iff_mul_eq_one hc).2 h1

/-- The substitution `q ↦ q`, `t ↦ t`, `z ↦ z²`. -/
noncomputable def zSqVars : Fin 3 → MvPowerSeries (Fin 3) ℚ := ![X 0, X 1, X 2 ^ 2]

/-- The substitution `z ↦ z²` is admissible. -/
theorem hasSubst_zSqVars : HasSubst zSqVars :=
  hasSubst_of_constantCoeff_zero fun s => by fin_cases s <;> simp [zSqVars]

/-- The exponent `qᵃ tᵇ z^{2c}` of the image of `qᵃ tᵇ zᶜ` under `z ↦ z²`. -/
noncomputable def zSqExp (d : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (2 * d 2)

/-- The components of `zSqExp d`: the exponents of `q` and `t` are kept, that of `z` doubled. -/
theorem zSqExp_apply (d : Fin 3 →₀ ℕ) :
    zSqExp d 0 = d 0 ∧ zSqExp d 1 = d 1 ∧ zSqExp d 2 = 2 * d 2 := by
  simp [zSqExp]

/-- `zSqExp` is injective. -/
theorem zSqExp_injective : Function.Injective zSqExp := by
  intro d d' h
  obtain ⟨h0, h1, h2⟩ := zSqExp_apply d
  obtain ⟨h0', h1', h2'⟩ := zSqExp_apply d'
  ext x
  fin_cases x
  · simpa [h0, h0'] using congr_arg (· 0) h
  · simpa [h1, h1'] using congr_arg (· 1) h
  · have := congr_arg (· 2) h
    simp only [h2, h2'] at this
    simpa using this

/-- The image of the monomial with exponent `d` under `z ↦ z²` is the monomial with exponent
`zSqExp d`. -/
theorem prod_zSqVars (d : Fin 3 →₀ ℕ) :
    (d.prod fun s k => zSqVars s ^ k) = monomial (zSqExp d) 1 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [zSqVars, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← pow_mul, X_pow_eq, X_pow_eq, X_pow_eq, monomial_mul_monomial, monomial_mul_monomial,
    mul_one, mul_one, zSqExp, mul_comm 2]

/-- The coefficient of `qᵃ tᵇ z^{2c}` in `G(q, t, z²)` is that of `qᵃ tᵇ zᶜ` in `G`. -/
theorem coeff_zSqExp_subst_zSqVars (G : MvPowerSeries (Fin 3) ℚ) (d : Fin 3 →₀ ℕ) :
    coeff (zSqExp d) (subst zSqVars G) = coeff d G := by
  rw [coeff_subst hasSubst_zSqVars, finsum_eq_single _ d]
  · rw [prod_zSqVars, coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
  · intro d' hd'
    rw [prod_zSqVars, coeff_monomial, if_neg (fun h => hd' (zSqExp_injective h).symm),
      smul_zero]

/-- The left inverse of `z ↦ z²`: the coefficient of `qᵃ tᵇ zᶜ` is that of `qᵃ tᵇ z^{2c}`. -/
noncomputable def zHalf : MvPowerSeries (Fin 3) ℚ →ₗ[ℚ] MvPowerSeries (Fin 3) ℚ where
  toFun G := fun d => coeff (zSqExp d) G
  map_add' F G := by
    ext d
    exact map_add (coeff (zSqExp d)) F G
  map_smul' c F := by
    ext d
    exact map_smul (coeff (zSqExp d)) c F

/-- The coefficients of `zHalf G`. -/
theorem coeff_zHalf (G : MvPowerSeries (Fin 3) ℚ) (d : Fin 3 →₀ ℕ) :
    coeff d (zHalf G) = coeff (zSqExp d) G := rfl

/-- `zHalf` is a left inverse of `z ↦ z²`. -/
theorem zHalf_subst_zSqVars (G : MvPowerSeries (Fin 3) ℚ) : zHalf (subst zSqVars G) = G := by
  ext d
  rw [coeff_zHalf, coeff_zSqExp_subst_zSqVars]

/-- `zHalf` is continuous. -/
theorem continuous_zHalf : Continuous (zHalf : MvPowerSeries (Fin 3) ℚ → MvPowerSeries (Fin 3) ℚ) :=
  continuous_pi fun d => WithPiTopology.continuous_coeff ℚ (zSqExp d)

/-- The substitution `z ↦ z²` is inducing (indeed an embedding). -/
theorem isInducing_subst_zSqVars :
    Topology.IsInducing (subst zSqVars : MvPowerSeries (Fin 3) ℚ → MvPowerSeries (Fin 3) ℚ) :=
  (Function.LeftInverse.isEmbedding (f := zHalf) zHalf_subst_zSqVars continuous_zHalf
    (continuous_subst_rat hasSubst_zSqVars)).isInducing

/-- A series whose image under `z ↦ z²` is summable is summable, to the left inverse of the sum. -/
theorem hasSum_of_hasSum_subst_zSqVars {ι : Type*} {f : ι → MvPowerSeries (Fin 3) ℚ}
    {A : MvPowerSeries (Fin 3) ℚ} (h : HasSum (fun i => subst zSqVars (f i)) A) :
    HasSum f (zHalf A) ∧ subst zSqVars (zHalf A) = A := by
  have h1 : HasSum f (zHalf A) := by
    have := h.map zHalf continuous_zHalf
    simpa [Function.comp_def, zHalf_subst_zSqVars] using this
  refine ⟨h1, ?_⟩
  have h2 := h1.map (substAlgHom hasSubst_zSqVars)
    (by rw [coe_substAlgHom]; exact continuous_subst_rat hasSubst_zSqVars)
  simp only [coe_substAlgHom] at h2
  exact h2.unique h

/-- The substitution `z ↦ z²` on the variables `q`, `t`, `z`. -/
theorem subst_zSqVars_X (i : Fin 3) :
    subst zSqVars (X i : MvPowerSeries (Fin 3) ℚ) = ![X 0, X 1, X 2 ^ 2] i :=
  subst_X hasSubst_zSqVars i

/-- A ring map sends `[n]!_x` to `[n]!` at the image of `x`. -/
theorem map_bracketFactorial {A B : Type*} [CommRing A] [CommRing B] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] (φ : F) (x : A) (n : ℕ) :
    φ (bracketFactorial x n) = bracketFactorial (φ x) n := by
  simp [bracketFactorial, map_prod]

/-- `[n]!` in a variable has constant coefficient `1`. -/
theorem constantCoeff_bracketFactorial (a : Fin 3) (n : ℕ) :
    constantCoeff (bracketFactorial (X a : MvPowerSeries (Fin 3) ℚ) n) = 1 := by
  simp [bracketFactorial, map_prod]

/-- The double Eulerian term `F_n(q, t) zⁿ / ([n]!_q [n]!_t)`. -/
noncomputable def doubleEulerianTerm (n : ℕ) : MvPowerSeries (Fin 3) ℚ :=
  (∑ w : Equiv.Perm (Fin n), X 0 ^ imaj w * X 1 ^ maj ⇑w : MvPowerSeries (Fin 3) ℚ) *
    X 2 ^ n * (bracketFactorial (X 0) n * bracketFactorial (X 1) n)⁻¹

/-- The image of the double Eulerian term under `z ↦ z²`: `zⁿ` becomes `z^{2n}`. -/
theorem subst_zSqVars_doubleEulerianTerm (n : ℕ) :
    subst zSqVars (doubleEulerianTerm n) =
      (∑ w : Equiv.Perm (Fin n), X 0 ^ imaj w * X 1 ^ maj ⇑w : MvPowerSeries (Fin 3) ℚ) *
        X 2 ^ (n + n) * (bracketFactorial (X 0) n * bracketFactorial (X 1) n)⁻¹ := by
  have hc : constantCoeff (bracketFactorial (X 0 : MvPowerSeries (Fin 3) ℚ) n *
      bracketFactorial (X 1) n) ≠ 0 := by
    rw [map_mul, constantCoeff_bracketFactorial, constantCoeff_bracketFactorial]
    norm_num
  rw [doubleEulerianTerm, ← coe_substAlgHom hasSubst_zSqVars, map_mul, map_mul,
    algHom_inv _ _ hc, map_mul, map_bracketFactorial, map_bracketFactorial, map_pow, map_sum]
  simp only [map_mul, map_pow, coe_substAlgHom, subst_zSqVars_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← pow_mul,
    two_mul]

/-- `dblSpecVars` sends `x_i` to `q^i z`. -/
theorem subst_dblSpecVars_X_inl (i : ℕ) :
    subst dblSpecVars (X (Sum.inl i) : MvPowerSeries (ℕ ⊕ ℕ) ℚ) = X 0 ^ i * X 2 :=
  subst_X hasSubst_dblSpecVars _

/-- `dblSpecVars` sends `y_j` to `t^j z`. -/
theorem subst_dblSpecVars_X_inr (j : ℕ) :
    subst dblSpecVars (X (Sum.inr j) : MvPowerSeries (ℕ ⊕ ℕ) ℚ) = X 1 ^ j * X 2 :=
  subst_X hasSubst_dblSpecVars _

/-- The factor `(1 - x_i y_j)⁻¹` of the Cauchy kernel specializes to `(1 - qⁱ tʲ z²)⁻¹`, the
image of `(1 - qⁱ tʲ z)⁻¹` under `z ↦ z²`. -/
theorem subst_dblSpecVars_cauchy_factor (p : ℕ × ℕ) :
    subst dblSpecVars ((1 - X (Sum.inl p.1) * X (Sum.inr p.2) : MvPowerSeries (ℕ ⊕ ℕ) ℚ)⁻¹) =
      subst zSqVars ((1 - X 0 ^ p.1 * X 1 ^ p.2 * X 2 : MvPowerSeries (Fin 3) ℚ)⁻¹) := by
  rw [← coe_substAlgHom hasSubst_dblSpecVars, ← coe_substAlgHom hasSubst_zSqVars,
    algHom_inv _ _ (by simp), algHom_inv _ _ (by simp)]
  congr 1
  simp only [map_sub, map_one, map_mul, map_pow, coe_substAlgHom, subst_dblSpecVars_X_inl,
    subst_dblSpecVars_X_inr, subst_zSqVars_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The degree-`n` part `∑_{μ ⊢ n} s_μ(x) s_μ(y)` of the Cauchy kernel specializes to the image
of the double Eulerian term under `z ↦ z²`. -/
theorem sum_subst_dblSpecVars_schur (n : ℕ) :
    ∑ μ : n.Partition, subst dblSpecVars (xVars ℚ (schurFun ℚ (youngDiagramOf μ)) *
        yVars ℚ (schurFun ℚ (youngDiagramOf μ))) =
      subst zSqVars (doubleEulerianTerm n) := by
  have hc : constantCoeff (bracketFactorial (X 0 : MvPowerSeries (Fin 3) ℚ) n *
      bracketFactorial (X 1) n) ≠ 0 := by
    rw [map_mul, constantCoeff_bracketFactorial, constantCoeff_bracketFactorial]
    norm_num
  have hP := MvPowerSeries.mul_inv_cancel _ hc
  rw [subst_zSqVars_doubleEulerianTerm, sum_X_pow_imaj_mul_X_pow_maj, sum_mul, sum_mul]
  refine sum_congr rfl fun μ _ => ?_
  rw [subst_dblSpecVars_xVars_mul_yVars _ _ (degree_of_coeff_schurFun_ne_zero _)
    (degree_of_coeff_schurFun_ne_zero _), subst_X_principalSpecialization_schurFun,
    subst_X_principalSpecialization_schurFun, prod_mul_distrib, MvPowerSeries.mul_inv_rev]
  linear_combination (-(X 2 ^ n * X 2 ^ n * X 0 ^ rowIndexSum (youngDiagramOf μ) *
    X 1 ^ rowIndexSum (youngDiagramOf μ) *
    (∏ u ∈ (youngDiagramOf μ).cells, (1 - X 0 ^ hookLength (youngDiagramOf μ) u))⁻¹ *
    (∏ u ∈ (youngDiagramOf μ).cells, (1 - X 1 ^ hookLength (youngDiagramOf μ) u))⁻¹)) * hP

/-- The image `ψ(K)` of the Cauchy kernel, read back through `z ↦ z²`, is the sum of the
double Eulerian series and the product of the `(1 - qⁱ tʲ z)⁻¹`. -/
theorem hasSum_hasProd_doubleEulerian_zHalf :
    HasSum doubleEulerianTerm (zHalf (subst dblSpecVars (cauchyKernel ℚ))) ∧
      HasProd (fun ij : ℕ × ℕ =>
        (1 - X 0 ^ ij.1 * X 1 ^ ij.2 * X 2 : MvPowerSeries (Fin 3) ℚ)⁻¹)
        (zHalf (subst dblSpecVars (cauchyKernel ℚ))) ∧
      subst zSqVars (zHalf (subst dblSpecVars (cauchyKernel ℚ))) =
        subst dblSpecVars (cauchyKernel ℚ) := by
  have hσ : Continuous (substAlgHom (R := ℚ) hasSubst_dblSpecVars) := by
    rw [coe_substAlgHom]
    exact continuous_subst_rat hasSubst_dblSpecVars
  have hsum := (hasSum_schurFun_mul_schurFun ℚ).map (substAlgHom hasSubst_dblSpecVars) hσ
  simp only [coe_substAlgHom, Function.comp_def] at hsum
  have hsum' := hsum.sigma (fun n => hasSum_fintype _)
  simp only [sum_subst_dblSpecVars_schur] at hsum'
  obtain ⟨hS, hrange⟩ := hasSum_of_hasSum_subst_zSqVars hsum'
  refine ⟨hS, ?_, hrange⟩
  have hprod := ((hasProd_inv_one_sub_and_hasSum_natMatrixCount_cauchyKernel ℚ).1).map
    (substAlgHom hasSubst_dblSpecVars) hσ
  simp only [coe_substAlgHom, Function.comp_def, subst_dblSpecVars_cauchy_factor] at hprod
  rw [← hrange] at hprod
  have hind := isInducing_subst_zSqVars
  rw [← coe_substAlgHom hasSubst_zSqVars] at hind hprod
  exact (hind.hasProd_iff _ _).1 hprod

end Topology

open scoped MvPowerSeries.WithPiTopology in
/-- Corollary 7.23.9, the "double Eulerian" generating function (p. 385):
`∑_{n ≥ 0} F_n(q, t) zⁿ / ([n]!_q [n]!_t) = ∏_{i, j ≥ 0} 1 / (1 - q^i t^j z)`, with `q = X 0`,
`t = X 1`, `z = X 2`; the product converges and the series sums to it. -/
@[enumerative_combinatorics "cor_7_23_9b"]
theorem hasSum_doubleEulerian_tprod :
    Multipliable (fun ij : ℕ × ℕ =>
        (1 - X 0 ^ ij.1 * X 1 ^ ij.2 * X 2 : MvPowerSeries (Fin 3) ℚ)⁻¹) ∧
      HasSum (fun n : ℕ =>
          (∑ w : Equiv.Perm (Fin n), X 0 ^ imaj w * X 1 ^ maj ⇑w : MvPowerSeries (Fin 3) ℚ) *
            X 2 ^ n * (bracketFactorial (X 0) n * bracketFactorial (X 1) n)⁻¹)
        (∏' ij : ℕ × ℕ, (1 - X 0 ^ ij.1 * X 1 ^ ij.2 * X 2 : MvPowerSeries (Fin 3) ℚ)⁻¹) := by
  obtain ⟨hS, hP, -⟩ := hasSum_hasProd_doubleEulerian_zHalf
  exact ⟨hP.multipliable, hP.tprod_eq ▸ hS⟩

/-! ### The exponential form -/

section Exp

open scoped MvPowerSeries.WithPiTopology

/-- For `m ≠ 0`, `p_m` is homogeneous of degree `m`. -/
theorem degree_of_coeff_psumFun_ne_zero {m : ℕ} (hm : m ≠ 0) (d : ℕ →₀ ℕ)
    (h : coeff d (psumFun ℚ m) ≠ 0) : d.degree = m := by
  classical
  change (if m = 0 then (if d = 0 then (1 : ℚ) else 0) else
    if ∃ i, d = Finsupp.single i m then 1 else 0) ≠ 0 at h
  rw [if_neg hm] at h
  split_ifs at h with hd
  · obtain ⟨i, rfl⟩ := hd
    exact Finsupp.degree_single i m
  · exact absurd rfl h

/-- For `m ≠ 0`, the principal specialization of `p_m` is `1 / (1 - q^m)`. -/
theorem principalSpecialization_psumFun {m : ℕ} (hm : m ≠ 0) :
    principalSpecialization ℚ (psumFun ℚ m) = (1 - PowerSeries.X ^ m : PowerSeries ℚ)⁻¹ := by
  have h := principalSpecialization_psumPart (Nat.Partition.indiscrete m)
  rw [psumPartFun, Nat.Partition.indiscrete_parts hm] at h
  simpa using h

/-- For `m ≠ 0`, the principal specialization of `p_m`, evaluated at `X a`, is
`1 / (1 - X a ^ m)`. -/
theorem subst_X_principalSpecialization_psumFun (a : Fin 3) {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.subst (X a : MvPowerSeries (Fin 3) ℚ) (principalSpecialization ℚ (psumFun ℚ m)) =
      (1 - X a ^ m)⁻¹ := by
  rw [principalSpecialization_psumFun hm, subst_X_inv,
    ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X a)]
  simp only [map_sub, map_one, map_pow, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X (PowerSeries.HasSubst.X a)]

/-- The sum of a series of power series with constant coefficient `0` has constant
coefficient `0`. -/
theorem constantCoeff_eq_zero_of_hasSum {σ ι : Type*} {f : ι → MvPowerSeries σ ℚ}
    {A : MvPowerSeries σ ℚ} (h : HasSum f A) (hf : ∀ i, constantCoeff (f i) = 0) :
    constantCoeff A = 0 := by
  have := h.map (coeff (R := ℚ) (0 : σ →₀ ℕ)) (WithPiTopology.continuous_coeff ℚ 0)
  simp only [Function.comp_def, coeff_zero_eq_constantCoeff_apply, hf] at this
  exact this.unique hasSum_zero

/-- A series with constant coefficient `0` can be substituted into a one-variable series. -/
theorem hasSubst_const_of_constantCoeff_eq_zero {τ : Type*} {S : MvPowerSeries τ ℚ}
    (hS : constantCoeff S = 0) : HasSubst (fun _ : Unit => S) :=
  HasSubst.mk (fun _ => by rw [hS]; exact IsNilpotent.zero) (fun _ => Set.toFinite _)

/-- Substituting `b` into `f(S)` gives `f` evaluated at the substitution of `b` into `S`. -/
theorem subst_powerSeries_subst {τ υ : Type*} {S : MvPowerSeries τ ℚ}
    (hS : constantCoeff S = 0) {b : τ → MvPowerSeries υ ℚ} (hb : HasSubst b)
    (f : PowerSeries ℚ) :
    subst b (PowerSeries.subst S f) = PowerSeries.subst (subst b S) f :=
  subst_comp_subst_apply (hasSubst_const_of_constantCoeff_eq_zero hS) hb f

/-- The term `(1/(n+1)) p_{n+1}(x) p_{n+1}(y)` of `log` of the Cauchy kernel specializes to the
image under `z ↦ z²` of `(1/(n+1)) z^{n+1} / ((1 - q^{n+1})(1 - t^{n+1}))`. -/
theorem subst_dblSpecVars_psum_term (n : ℕ) :
    subst dblSpecVars (((n + 1 : ℚ)⁻¹) •
        (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) =
      subst zSqVars (((n + 1 : ℕ) : ℚ)⁻¹ •
        (X 2 ^ (n + 1) * ((1 - X 0 ^ (n + 1)) * (1 - X 1 ^ (n + 1)))⁻¹ :
          MvPowerSeries (Fin 3) ℚ)) := by
  have hc : constantCoeff ((1 - X 0 ^ (n + 1)) * (1 - X 1 ^ (n + 1)) :
      MvPowerSeries (Fin 3) ℚ) ≠ 0 := by simp
  have hn : n + 1 ≠ 0 := by omega
  rw [← coe_substAlgHom hasSubst_dblSpecVars, map_smul, coe_substAlgHom,
    subst_dblSpecVars_xVars_mul_yVars _ _ (degree_of_coeff_psumFun_ne_zero hn)
      (degree_of_coeff_psumFun_ne_zero hn),
    subst_X_principalSpecialization_psumFun _ hn,
    subst_X_principalSpecialization_psumFun _ hn,
    ← coe_substAlgHom hasSubst_zSqVars, map_smul, map_mul, algHom_inv _ _ hc, map_mul,
    map_sub, map_sub, map_one, map_pow, map_pow, map_pow, coe_substAlgHom, subst_zSqVars_X,
    subst_zSqVars_X, subst_zSqVars_X, MvPowerSeries.mul_inv_rev, Nat.cast_add, Nat.cast_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  congr 1
  ring

end Exp

open scoped MvPowerSeries.WithPiTopology in
/-- Corollary 7.23.9, the exponential form (p. 385):
`∑_{n ≥ 0} F_n(q, t) zⁿ / ([n]!_q [n]!_t) = exp ∑_{n ≥ 1} (1/n) zⁿ / ((1 - qⁿ)(1 - tⁿ))`, with
`q = X 0`, `t = X 1`, `z = X 2`: the inner series has a sum `S` (constant term `0`), and the
double Eulerian series sums to `exp S`. -/
@[enumerative_combinatorics "cor_7_23_9c"]
theorem hasSum_doubleEulerian_exp :
    ∃ S : MvPowerSeries (Fin 3) ℚ,
      HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℚ)⁻¹ •
          (X 2 ^ (n + 1) * ((1 - X 0 ^ (n + 1)) * (1 - X 1 ^ (n + 1)))⁻¹ :
            MvPowerSeries (Fin 3) ℚ)) S ∧
      HasSum (fun n : ℕ =>
          (∑ w : Equiv.Perm (Fin n), X 0 ^ imaj w * X 1 ^ maj ⇑w : MvPowerSeries (Fin 3) ℚ) *
            X 2 ^ n * (bracketFactorial (X 0) n * bracketFactorial (X 1) n)⁻¹)
        ((PowerSeries.exp ℚ).subst S) := by
  obtain ⟨S₀, hS₀, hK⟩ := cauchyKernel_eq_exp
  have hσ : Continuous (substAlgHom (R := ℚ) hasSubst_dblSpecVars) := by
    rw [coe_substAlgHom]
    exact continuous_subst_rat hasSubst_dblSpecVars
  have hmap := hS₀.map (substAlgHom hasSubst_dblSpecVars) hσ
  simp only [coe_substAlgHom, Function.comp_def, subst_dblSpecVars_psum_term] at hmap
  obtain ⟨hS, hSrange⟩ := hasSum_of_hasSum_subst_zSqVars hmap
  refine ⟨zHalf (subst dblSpecVars S₀), hS, ?_⟩
  have hc₀ : constantCoeff S₀ = 0 := by
    refine constantCoeff_eq_zero_of_hasSum hS₀ fun n => ?_
    have h0 : constantCoeff (psumFun ℚ (n + 1)) = 0 := by
      by_contra h
      rw [← coeff_zero_eq_constantCoeff_apply] at h
      have := degree_of_coeff_psumFun_ne_zero (by omega) 0 h
      simp at this
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
      map_mul, xVars, yVars, constantCoeff_rename, constantCoeff_rename, h0, zero_mul,
      mul_zero]
  have hc : constantCoeff (zHalf (subst dblSpecVars S₀)) = 0 := by
    refine constantCoeff_eq_zero_of_hasSum hS fun n => ?_
    simp
  obtain ⟨hT, -, hY⟩ := hasSum_hasProd_doubleEulerian_zHalf
  have hE : (PowerSeries.exp ℚ).subst (zHalf (subst dblSpecVars S₀)) =
      zHalf (subst dblSpecVars (cauchyKernel ℚ)) := by
    apply (Function.LeftInverse.injective (g := zHalf) zHalf_subst_zSqVars)
    rw [hY, subst_powerSeries_subst hc hasSubst_zSqVars, hSrange, hK,
      subst_powerSeries_subst hc₀ hasSubst_dblSpecVars]
  rw [hE]
  exact hT

end EnumerativeCombinatorics
