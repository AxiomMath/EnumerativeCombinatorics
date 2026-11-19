/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.ExpandPow
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.PowerSumCoordinate
public import EnumerativeCombinatorics.SymmetricFunction.SchurPositive
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Coproduct
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.Principal
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous

/-!
# Plethysm of a Schur function with a sum (Appendix 2 to Chapter 7)

Two steps of the proof of Theorem A2.7 of Stanley, *Enumerative Combinatorics* Vol. 2
(Cambridge, 1999), p. 448:

* `plethysm_schurFun_natCast`: `s_λ[c] = s_λ(1^c)` for `c ∈ ℕ`;
* `plethysm_schurFun_add`: `s_λ[f_1 + f_2] = ∑ c^λ_{μν} s_μ[f_1] s_ν[f_2]` for arbitrary series
  `f_1`, `f_2`.

* `plethysm_schurFun_natCast`: `s_λ[c] = s_λ(1^c)` for `c ∈ ℕ`;
* `plethysm_schurFun_add`: `s_λ[f_1 + f_2] = ∑ c^λ_{μν} s_μ[f_1] s_ν[f_2]` (p. 448).

## Implementation notes

The second identity is the image of one polynomial identity `L = R` in the polynomial ring
`ℚ[u_1, u_2, …, v_1, v_2, …]` under the evaluation `u_m ↦ f_1(x_1^m, x_2^m, …)`,
`v_m ↦ f_2(x_1^m, x_2^m, …)`. The identity `L = R` itself holds because the evaluation
`u_m ↦ p_m(x)`, `v_m ↦ p_m(y)` is injective (the products `p_α(x) p_β(y)` are linearly
independent) and sends `L` and `R` to the two sides of the coproduct formula (7.66),
`s_λ(x, y) = ∑ c^λ_{μν} s_μ(x) s_ν(y)`. The variable `u_m` is `X (Sum.inl (m - 1))`, so that
every variable of the polynomial ring is used.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section SchurFunAdd

open Finset

/-! ## The plethysm with a constant -/

/-- A series homogeneous of degree `n` has nonzero coefficients only in degree `n`. -/
theorem degree_eq_of_mem_homogeneousSeries {n : ℕ} {g : MvPowerSeries ℕ ℚ}
    (hg : g ∈ homogeneousSeries ℚ n) {d : ℕ →₀ ℕ} (hd : MvPowerSeries.coeff d g ≠ 0) :
    d.degree = n := by
  by_contra h
  apply hd
  have hg' : MvPowerSeries.homogeneousComponent n g = g := hg.symm
  rw [← hg', MvPowerSeries.coeff_homogeneousComponent, if_neg h]

/-- `f ↦ f(1^c)` on a combination of power sums of degree `N`. -/
theorem evalOnes_sum_smul_psumPartFun (c : ℕ) {N : ℕ} (a : N.Partition → ℚ) :
    evalOnes ℚ c (∑ ρ : N.Partition, a ρ • psumPartFun ℚ ρ) =
      ∑ ρ : N.Partition, a ρ * (c : ℚ) ^ ρ.parts.card := by
  have hp (ρ : N.Partition) : psumPartFun ℚ ρ ∈ homogeneousSeries ℚ N :=
    (psumPartFun_mem_symmetricFunctionsDeg ℚ ρ).2
  have hsum : (∑ ρ : N.Partition, a ρ • psumPartFun ℚ ρ) ∈ homogeneousSeries ℚ N :=
    Submodule.sum_mem _ fun ρ _ => Submodule.smul_mem _ _ (hp ρ)
  rw [evalOnes_eq_sum_finsuppAntidiag ℚ c N _ fun d hd =>
    degree_eq_of_mem_homogeneousSeries hsum hd]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← mul_sum, ← evalOnes_eq_sum_finsuppAntidiag ℚ c N _ fun d hd =>
    degree_eq_of_mem_homogeneousSeries (hp ρ) hd, evalOnes_psumPart]

/-- The plethysm of a Schur function with a natural number `c`, regarded as a constant series, is
the constant series `s_λ(1^c) = s_λ(1, …, 1, 0, 0, …)` (`c` ones). -/
@[enumerative_combinatorics "lem_7A2_p448_plethysm_const"]
theorem plethysm_schurFun_natCast (lam : YoungDiagram) (c : ℕ) :
    plethysm (schurFun ℚ lam) (c : MvPowerSeries ℕ ℚ) =
      MvPowerSeries.C (evalOnes ℚ c (schurFun ℚ lam)) := by
  have hs := schurFun_mem_symmetricFunctionsDeg_card_cells ℚ lam
  have hc : (c : MvPowerSeries ℕ ℚ) = MvPowerSeries.C (c : ℚ) := (map_natCast _ c).symm
  have hpp (ρ : lam.cells.card.Partition) :
      psumPartPlethysm ρ (c : MvPowerSeries ℕ ℚ) = MvPowerSeries.C ((c : ℚ) ^ ρ.parts.card) := by
    rw [psumPartPlethysm, hc, Multiset.map_congr rfl fun k _ => expandPow_C k _,
      Multiset.map_const', Multiset.prod_replicate, map_pow]
  rw [plethysm_eq_plethysmDeg_of_homogeneous hs.2, plethysmDeg]
  conv_rhs => rw [eq_sum_basisCoord_psumPartFun_smul hs]
  rw [evalOnes_sum_smul_psumPartFun, map_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [hpp, MvPowerSeries.smul_eq_C_mul, ← map_mul]

/-! ## Evaluations of a polynomial ring in two families of variables -/

/-- The polynomial ring `ℚ[u_1, u_2, …, v_1, v_2, …]`, with `u_m = X (Sum.inl (m - 1))` and
`v_m = X (Sum.inr (m - 1))`. -/
abbrev UVPolynomial : Type := MvPolynomial (ℕ ⊕ ℕ) ℚ

/-- The variable `u_m`. -/
noncomputable def uVar (m : ℕ) : UVPolynomial := MvPolynomial.X (Sum.inl (m - 1))

/-- The variable `v_m`. -/
noncomputable def vVar (m : ℕ) : UVPolynomial := MvPolynomial.X (Sum.inr (m - 1))

/-- The evaluation `u_m ↦ U m`, `v_m ↦ V m` (`m ≥ 1`). -/
noncomputable def uvEval {B : Type*} [CommRing B] [Algebra ℚ B] (U V : ℕ → B) :
    UVPolynomial →ₐ[ℚ] B :=
  MvPolynomial.aeval (Sum.elim (fun i => U (i + 1)) fun i => V (i + 1))

variable {B : Type*} [CommRing B] [Algebra ℚ B] (U V : ℕ → B)

/-- The evaluation `uvEval U V` sends `u_m` to `U m` for `m ≥ 1`. -/
theorem uvEval_uVar {m : ℕ} (hm : 0 < m) : uvEval U V (uVar m) = U m := by
  simp [uvEval, uVar, Nat.sub_add_cancel hm]

/-- The evaluation `uvEval U V` sends `v_m` to `V m` for `m ≥ 1`. -/
theorem uvEval_vVar {m : ℕ} (hm : 0 < m) : uvEval U V (vVar m) = V m := by
  simp [uvEval, vVar, Nat.sub_add_cancel hm]

/-- `u_α = ∏_i u_{α_i}`. -/
noncomputable def uPart {n : ℕ} (α : n.Partition) : UVPolynomial := (α.parts.map uVar).prod

/-- `v_α = ∏_i v_{α_i}`. -/
noncomputable def vPart {n : ℕ} (α : n.Partition) : UVPolynomial := (α.parts.map vVar).prod

/-- `∏_i (u_{ρ_i} + v_{ρ_i})`. -/
noncomputable def sumPart {n : ℕ} (ρ : n.Partition) : UVPolynomial :=
  (ρ.parts.map fun m => uVar m + vVar m).prod

/-- The evaluation `uvEval U V` sends `u_α` to `∏_i U α_i`. -/
theorem uvEval_uPart {n : ℕ} (α : n.Partition) : uvEval U V (uPart α) = (α.parts.map U).prod := by
  rw [uPart, map_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun m hm => uvEval_uVar U V (α.parts_pos hm))

/-- The evaluation `uvEval U V` sends `v_α` to `∏_i V α_i`. -/
theorem uvEval_vPart {n : ℕ} (α : n.Partition) : uvEval U V (vPart α) = (α.parts.map V).prod := by
  rw [vPart, map_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun m hm => uvEval_vVar U V (α.parts_pos hm))

/-- The evaluation `uvEval U V` sends `∏_i (u_{ρ_i} + v_{ρ_i})` to `∏_i (U ρ_i + V ρ_i)`. -/
theorem uvEval_sumPart {n : ℕ} (ρ : n.Partition) :
    uvEval U V (sumPart ρ) = (ρ.parts.map fun m => U m + V m).prod := by
  rw [sumPart, map_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun m hm => ?_)
  simp only [Function.comp_apply, map_add, uvEval_uVar U V (ρ.parts_pos hm),
    uvEval_vVar U V (ρ.parts_pos hm)]

/-! ## Injectivity of the evaluation at the power sums of two alphabets -/

/-- The product of `g i ^ (s i)` is the product of `g` over the multiset of `s`. -/
theorem multiset_prod_map_toMultiset {M : Type*} [CommMonoid M] (s : ℕ →₀ ℕ) (g : ℕ → M) :
    ((Finsupp.toMultiset s).map g).prod = s.prod fun i k => g i ^ k := by
  classical
  induction s using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih, Finsupp.toMultiset_single,
      Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton, Multiset.prod_singleton,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp

/-- The partition with parts `i + 1`, each with multiplicity `s i`. -/
noncomputable def parOf (s : ℕ →₀ ℕ) : Par :=
  ⟨((Finsupp.toMultiset s).map Nat.succ).sum,
    { parts := (Finsupp.toMultiset s).map Nat.succ
      parts_pos := fun {i} hi => by
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hi
        exact a.succ_pos
      parts_sum := rfl }⟩

/-- The map `parOf` is injective. -/
theorem parOf_injective : Function.Injective parOf := fun s t h => by
  have h' : Finsupp.toMultiset s = Finsupp.toMultiset t :=
    Multiset.map_injective Nat.succ_injective (congrArg (fun p : Par => p.2.parts) h)
  simpa using congrArg Multiset.toFinsupp h'

/-- The product of `g` over the parts of `parOf s` is the product of `g (i + 1) ^ (s i)`. -/
theorem prod_map_parOf {M : Type*} [CommMonoid M] (s : ℕ →₀ ℕ) (g : ℕ → M) :
    ((parOf s).2.parts.map g).prod = s.prod fun i k => g (i + 1) ^ k := by
  change (((Finsupp.toMultiset s).map Nat.succ).map g).prod = _
  rw [Multiset.map_map, multiset_prod_map_toMultiset]
  rfl

/-- The evaluation `uvEval U V` of the monomial with exponent `d` is `∏_i U α_i * ∏_j V β_j`,
where `α` and `β` are the partitions `parOf` of the `u`- and `v`-exponents of `d`. -/
theorem uvEval_monomial (d : ℕ ⊕ ℕ →₀ ℕ) :
    uvEval U V (MvPolynomial.monomial d 1) =
      ((parOf (Finsupp.sumFinsuppEquivProdFinsupp d).1).2.parts.map U).prod *
        ((parOf (Finsupp.sumFinsuppEquivProdFinsupp d).2).2.parts.map V).prod := by
  rw [prod_map_parOf, prod_map_parOf, uvEval, MvPolynomial.aeval_monomial, map_one, one_mul]
  conv_lhs => rw [← (Finsupp.sumFinsuppEquivProdFinsupp).symm_apply_apply d]
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  rfl

/-- The evaluation `u_m ↦ p_m(x)`, `v_m ↦ p_m(y)`. -/
noncomputable abbrev uvEvalPsumXY : UVPolynomial →ₐ[ℚ] MvPowerSeries (ℕ ⊕ ℕ) ℚ :=
  uvEval (fun m => xVars ℚ (psumFun ℚ m)) fun m => yVars ℚ (psumFun ℚ m)

/-- The evaluation `u_m ↦ p_m(x)`, `v_m ↦ p_m(y)` is injective. -/
theorem uvEvalPsumXY_injective : Function.Injective uvEvalPsumXY := by
  classical
  have hli := linearIndependent_xVars_psumPartFun_mul_yVars_psumPartFun
  set g : (ℕ ⊕ ℕ →₀ ℕ) → Par × Par := fun d =>
    (parOf (Finsupp.sumFinsuppEquivProdFinsupp d).1, parOf (Finsupp.sumFinsuppEquivProdFinsupp d).2)
  have hg : Function.Injective g := fun d d' h =>
    Finsupp.sumFinsuppEquivProdFinsupp.injective
      (Prod.ext (parOf_injective (congrArg Prod.fst h)) (parOf_injective (congrArg Prod.snd h)))
  refine LinearMap.injective_of_linearIndependent (f := uvEvalPsumXY.toLinearMap)
    (v := fun d => MvPolynomial.monomial d (1 : ℚ)) ?_ ?_
  · have := (MvPolynomial.basisMonomials (ℕ ⊕ ℕ) ℚ).span_eq
    rwa [MvPolynomial.coe_basisMonomials] at this
  · have hcomp : (uvEvalPsumXY.toLinearMap ∘ fun d => MvPolynomial.monomial d (1 : ℚ)) =
        (fun ab : Par × Par =>
          xVars ℚ (psumPartFun ℚ ab.1.2) * yVars ℚ (psumPartFun ℚ ab.2.2)) ∘ g := by
      funext d
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply, uvEval_monomial, g, psumPartFun,
        map_multiset_prod, Multiset.map_map]
    rw [hcomp]
    exact hli.comp g hg

/-! ## The polynomial identity -/

/-- The power-sum coordinates of `g` in degree `n`, attached to a family `P` of polynomials:
`∑_{α ⊢ n} c_α(g) P_α`. -/
noncomputable def coordPoly (n : ℕ) (g : MvPowerSeries ℕ ℚ) (P : n.Partition → UVPolynomial) :
    UVPolynomial :=
  ∑ α : n.Partition, basisCoord ℚ (psumPartFun ℚ) g α • P α

/-- `L = ∑_{ρ ⊢ N} c_ρ(s_λ) ∏_i (u_{ρ_i} + v_{ρ_i})`. -/
noncomputable def schurAddPoly {N : ℕ} (lam : N.Partition) : UVPolynomial :=
  coordPoly N (schurFun ℚ (youngDiagramOf lam)) sumPart

/-- `R = ∑ c^λ_{μν} (∑_α c_α(s_μ) u_α) (∑_β c_β(s_ν) v_β)`. -/
noncomputable def lrSumPoly {N : ℕ} (lam : N.Partition) : UVPolynomial :=
  ∑ a ∈ range (N + 1), ∑ mu : a.Partition, ∑ nu : (N - a).Partition,
    lrCoeff (youngDiagramOf lam) (youngDiagramOf mu) (youngDiagramOf nu) •
      (coordPoly a (schurFun ℚ (youngDiagramOf mu)) uPart *
        coordPoly (N - a) (schurFun ℚ (youngDiagramOf nu)) vPart)

/-- The Young diagram of a partition of `a` has `a` cells. -/
theorem card_youngDiagramOf {a : ℕ} (mu : a.Partition) : (youngDiagramOf mu).cells.card = a :=
  (bijOn_youngDiagramOf a).mapsTo (Set.mem_univ mu)

/-- The Schur function of a partition of `a` is a symmetric function of degree `a`. -/
theorem schurFun_youngDiagramOf_mem {a : ℕ} (mu : a.Partition) :
    schurFun ℚ (youngDiagramOf mu) ∈ symmetricFunctionsDeg ℚ a := by
  have h := schurFun_mem_symmetricFunctionsDeg_card_cells ℚ (youngDiagramOf mu)
  rwa [card_youngDiagramOf] at h

/-- The evaluation `uvEval U V` sends `∑_α c_α(g) u_α` to `∑_α c_α(g) ∏_i U α_i`. -/
theorem uvEval_coordPoly_uPart (n : ℕ) (g : MvPowerSeries ℕ ℚ) :
    uvEval U V (coordPoly n g uPart) =
      ∑ α : n.Partition, basisCoord ℚ (psumPartFun ℚ) g α • (α.parts.map U).prod := by
  simp [coordPoly, map_sum, uvEval_uPart]

/-- The evaluation `uvEval U V` sends `∑_α c_α(g) v_α` to `∑_α c_α(g) ∏_i V α_i`. -/
theorem uvEval_coordPoly_vPart (n : ℕ) (g : MvPowerSeries ℕ ℚ) :
    uvEval U V (coordPoly n g vPart) =
      ∑ α : n.Partition, basisCoord ℚ (psumPartFun ℚ) g α • (α.parts.map V).prod := by
  simp [coordPoly, map_sum, uvEval_vPart]

/-- The evaluation `uvEval U V` sends `L` to `∑_{ρ ⊢ N} c_ρ(s_λ) ∏_i (U ρ_i + V ρ_i)`, where `c_ρ`
are the power-sum coordinates. -/
theorem uvEval_schurAddPoly {N : ℕ} (lam : N.Partition) :
    uvEval U V (schurAddPoly lam) = ∑ ρ : N.Partition,
      basisCoord ℚ (psumPartFun ℚ) (schurFun ℚ (youngDiagramOf lam)) ρ •
        (ρ.parts.map fun m => U m + V m).prod := by
  simp [schurAddPoly, coordPoly, map_sum, uvEval_sumPart]

/-- A finsupp on `ℕ ⊕ ℕ`, relabelled along `e.symm`, is a single `k` iff exactly one half is a
single `k` and the other half vanishes. -/
theorem exists_equivMapDomain_sumFinsuppEquivProdFinsupp_symm_eq_single_iff
    (e : ℕ ≃ ℕ ⊕ ℕ) (d₁ d₂ : ℕ →₀ ℕ) (k : ℕ) :
    (∃ i, (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂)).equivMapDomain e.symm =
        Finsupp.single i k) ↔
      ((∃ i, d₁ = Finsupp.single i k) ∧ d₂ = 0) ∨ (d₁ = 0 ∧ ∃ i, d₂ = Finsupp.single i k) := by
  have hsingle : ∀ j : ℕ ⊕ ℕ, Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂) =
      Finsupp.single j k ↔
        Sum.elim (fun i => d₁ = Finsupp.single i k ∧ d₂ = 0)
          (fun i => d₁ = 0 ∧ d₂ = Finsupp.single i k) j := by
    rintro (i | i) <;> rw [Equiv.symm_apply_eq] <;> simp [Prod.ext_iff]
  constructor
  · rintro ⟨i, hi⟩
    have h : Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂) = Finsupp.single (e i) k := by
      rw [← Finsupp.equivMapDomain_single, ← hi]
      ext j
      simp
    rcases hj : e i with i' | i' <;> rw [hj, hsingle] at h
    · exact Or.inl ⟨⟨i', h.1⟩, h.2⟩
    · exact Or.inr ⟨h.1, i', h.2⟩
  · rintro (⟨⟨i, hi⟩, h₂⟩ | ⟨h₁, i, hi⟩)
    · refine ⟨e.symm (Sum.inl i), ?_⟩
      rw [(hsingle (Sum.inl i)).2 ⟨hi, h₂⟩, Finsupp.equivMapDomain_single]
    · refine ⟨e.symm (Sum.inr i), ?_⟩
      rw [(hsingle (Sum.inr i)).2 ⟨h₁, hi⟩, Finsupp.equivMapDomain_single]

/-- `p_k(x, y) = p_k(x) + p_k(y)` for `k ≥ 1`. -/
theorem jointVars_psumFun {k : ℕ} (hk : k ≠ 0) :
    jointVars ℚ (psumFun ℚ k) = xVars ℚ (psumFun ℚ k) + yVars ℚ (psumFun ℚ k) := by
  classical
  ext d
  set e : ℕ ≃ ℕ ⊕ ℕ := Equiv.natSumNatEquivNat.symm
  have hx : xVars ℚ (psumFun ℚ k) = xVars ℚ (psumFun ℚ k) * yVars ℚ 1 := by simp
  have hy : yVars ℚ (psumFun ℚ k) = xVars ℚ 1 * yVars ℚ (psumFun ℚ k) := by simp
  rw [map_add, hx, hy, coeff_xVars_mul_yVars, coeff_xVars_mul_yVars]
  change MvPowerSeries.coeff d (MvPowerSeries.renameEquiv ℚ e _) = _
  rw [coeff_renameEquiv, coeff_psumFun ℚ hk, coeff_psumFun ℚ hk, coeff_psumFun ℚ hk,
    MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
  obtain ⟨⟨d₁, d₂⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [Equiv.apply_symm_apply]
  have hne : ∀ i : ℕ, (0 : ℕ →₀ ℕ) ≠ Finsupp.single i k := fun i =>
    (Finsupp.single_ne_zero.2 hk).symm
  clear hx hy
  simp only [exists_equivMapDomain_sumFinsuppEquivProdFinsupp_symm_eq_single_iff]
  by_cases h₁ : ∃ i, d₁ = Finsupp.single i k <;> by_cases h₂ : ∃ i, d₂ = Finsupp.single i k <;>
    by_cases h₁' : d₁ = 0 <;> by_cases h₂' : d₂ = 0 <;> simp_all

/-- The evaluation `u_m ↦ p_m(x)`, `v_m ↦ p_m(y)` sends `L` to `s_λ(x, y)`. -/
theorem uvEvalPsumXY_schurAddPoly {N : ℕ} (lam : N.Partition) :
    uvEvalPsumXY (schurAddPoly lam) = jointVars ℚ (schurFun ℚ (youngDiagramOf lam)) := by
  rw [uvEval_schurAddPoly]
  conv_rhs => rw [eq_sum_basisCoord_psumPartFun_smul (schurFun_youngDiagramOf_mem lam)]
  rw [map_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [map_smul, psumPartFun, map_multiset_prod, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun m hm => (jointVars_psumFun (ρ.parts_pos hm).ne').symm

/-- The evaluation `u_m ↦ p_m(x)`, `v_m ↦ p_m(y)` sends `∑_α c_α(s_μ) u_α` to `s_μ(x)`. -/
theorem uvEvalPsumXY_coordPoly_uPart {a : ℕ} (mu : a.Partition) :
    uvEvalPsumXY (coordPoly a (schurFun ℚ (youngDiagramOf mu)) uPart) =
      xVars ℚ (schurFun ℚ (youngDiagramOf mu)) := by
  rw [uvEval_coordPoly_uPart]
  conv_rhs =>
    rw [eq_sum_basisCoord_psumPartFun_smul (schurFun_youngDiagramOf_mem mu)]
  simp [map_sum, psumPartFun, map_multiset_prod, Multiset.map_map]

/-- The evaluation `u_m ↦ p_m(x)`, `v_m ↦ p_m(y)` sends `∑_β c_β(s_ν) v_β` to `s_ν(y)`. -/
theorem uvEvalPsumXY_coordPoly_vPart {a : ℕ} (mu : a.Partition) :
    uvEvalPsumXY (coordPoly a (schurFun ℚ (youngDiagramOf mu)) vPart) =
      yVars ℚ (schurFun ℚ (youngDiagramOf mu)) := by
  rw [uvEval_coordPoly_vPart]
  conv_rhs =>
    rw [eq_sum_basisCoord_psumPartFun_smul (schurFun_youngDiagramOf_mem mu)]
  simp [map_sum, psumPartFun, map_multiset_prod, Multiset.map_map]

/-- `L = R` in the polynomial ring. -/
theorem schurAddPoly_eq_lrSumPoly {N : ℕ} (lam : N.Partition) :
    schurAddPoly lam = lrSumPoly lam := by
  apply uvEvalPsumXY_injective
  rw [uvEvalPsumXY_schurAddPoly, jointVars_schurFun_eq_sum_lrCoeff, lrSumPoly]
  simp only [map_sum, map_smul, map_mul, uvEvalPsumXY_coordPoly_uPart, uvEvalPsumXY_coordPoly_vPart]

/-! ## The plethysm with a sum -/

/-- The evaluation `u_m ↦ f_1(x_1^m, x_2^m, …)`, `v_m ↦ f_2(x_1^m, x_2^m, …)`. -/
noncomputable abbrev uvEvalExpandPow (f₁ f₂ : MvPowerSeries ℕ ℚ) :
    UVPolynomial →ₐ[ℚ] MvPowerSeries ℕ ℚ :=
  uvEval (fun m => expandPow m f₁) fun m => expandPow m f₂

/-- The evaluation `uvEvalExpandPow f₁ f₂` sends `∑_α c_α(s_μ) u_α` to `s_μ[f_1]`. -/
theorem uvEvalExpandPow_coordPoly_uPart (f₁ f₂ : MvPowerSeries ℕ ℚ) {a : ℕ} (mu : a.Partition) :
    uvEvalExpandPow f₁ f₂ (coordPoly a (schurFun ℚ (youngDiagramOf mu)) uPart) =
      plethysm (schurFun ℚ (youngDiagramOf mu)) f₁ := by
  rw [uvEval_coordPoly_uPart,
    plethysm_eq_plethysmDeg_of_homogeneous (schurFun_youngDiagramOf_mem mu).2]
  rfl

/-- The evaluation `uvEvalExpandPow f₁ f₂` sends `∑_β c_β(s_ν) v_β` to `s_ν[f_2]`. -/
theorem uvEvalExpandPow_coordPoly_vPart (f₁ f₂ : MvPowerSeries ℕ ℚ) {a : ℕ} (mu : a.Partition) :
    uvEvalExpandPow f₁ f₂ (coordPoly a (schurFun ℚ (youngDiagramOf mu)) vPart) =
      plethysm (schurFun ℚ (youngDiagramOf mu)) f₂ := by
  rw [uvEval_coordPoly_vPart,
    plethysm_eq_plethysmDeg_of_homogeneous (schurFun_youngDiagramOf_mem mu).2]
  rfl

/-- The evaluation `uvEvalExpandPow f₁ f₂` sends `L` to `s_λ[f_1 + f_2]`. -/
theorem uvEvalExpandPow_schurAddPoly (f₁ f₂ : MvPowerSeries ℕ ℚ) {N : ℕ} (lam : N.Partition) :
    uvEvalExpandPow f₁ f₂ (schurAddPoly lam) =
      plethysm (schurFun ℚ (youngDiagramOf lam)) (f₁ + f₂) := by
  rw [uvEval_schurAddPoly,
    plethysm_eq_plethysmDeg_of_homogeneous (schurFun_youngDiagramOf_mem lam).2,
    plethysmDeg]
  simp_rw [psumPartPlethysm, expandPow_add]

/-- The plethysm of a Schur function with a sum: for `λ ⊢ N` and any series `f_1, f_2`,
`s_λ[f_1 + f_2] = ∑_{a=0}^{N} ∑_{μ ⊢ a} ∑_{ν ⊢ N - a} c^λ_{μν} s_μ[f_1] s_ν[f_2]`. -/
@[enumerative_combinatorics "lem_7A2_p448_plethysm_add_right"]
theorem plethysm_schurFun_add {N : ℕ} (lam : N.Partition) (f₁ f₂ : MvPowerSeries ℕ ℚ) :
    plethysm (schurFun ℚ (youngDiagramOf lam)) (f₁ + f₂) =
      ∑ a ∈ range (N + 1), ∑ mu : a.Partition, ∑ nu : (N - a).Partition,
        lrCoeff (youngDiagramOf lam) (youngDiagramOf mu) (youngDiagramOf nu) •
          (plethysm (schurFun ℚ (youngDiagramOf mu)) f₁ *
            plethysm (schurFun ℚ (youngDiagramOf nu)) f₂) := by
  rw [← uvEvalExpandPow_schurAddPoly, schurAddPoly_eq_lrSumPoly, lrSumPoly]
  simp only [map_sum, map_smul, map_mul, uvEvalExpandPow_coordPoly_uPart,
    uvEvalExpandPow_coordPoly_vPart]

end SchurFunAdd

end EnumerativeCombinatorics
