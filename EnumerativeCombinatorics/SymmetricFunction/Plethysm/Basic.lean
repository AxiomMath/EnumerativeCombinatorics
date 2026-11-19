/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.ExpandPow
public import EnumerativeCombinatorics.SymmetricFunction.Plethysm.PowerSumCoordinate
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSumHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct

/-!
# Basic properties of plethysm (Appendix 2 to Chapter 7)

The properties of the plethysm `g[f]` of symmetric functions stated on p. 447 of Stanley,
*Enumerative Combinatorics* Vol. 2, Cambridge, 1999: `g[p_1] = g`, (A2.160)
`f[p_n] = f(x_1^n, x_2^n, …) = p_n[f]`, the linearity (A2.161) and multiplicativity (A2.162) of
`g ↦ g[h]`, and `g[f] ∈ Λ`.

The plethysm `g[f]` is the sum over the degrees `k` of `plethysmDeg k g f`, which is `ℚ`-linear
in `g` and vanishes when the degree-`k` part of `g` does. For `g ∈ Λ` the sum is therefore finite
and `g ↦ g[f]` is `ℚ`-linear on `Λ`. Since `Λ` is spanned by the `p_λ` and `p_λ[f]` is the product
`∏_{a ∈ λ} f(x_1^a, x_2^a, …)`, every property reduces to the case `g = p_λ`.

The properties of the plethysm `g[f]` stated on p. 447 of Stanley, *Enumerative Combinatorics*
Vol. 2, Cambridge, 1999:

* `plethysm_psumFun_one`: `g[s_1] = g`;
* `plethysm_psumFun_right`, `plethysm_psumFun_left`: (A2.160), `f[p_n] = f(x_1^n, x_2^n, …) =
  p_n[f]`;
* `plethysm_smul_add_smul`: (A2.161), `(af + bg)[h] = af[h] + bg[h]`;
* `plethysm_mul`: (A2.162), `(fg)[h] = f[h] · g[h]`;
* `plethysm_mem_symmetricFunctions`: `g[f] ∈ Λ` for `f, g ∈ Λ`.

## Main results

* `plethysm_smul_add_smul`: (A2.161), `(af + bg)[h] = af[h] + bg[h]`;
* `plethysm_mul`: (A2.162), `(fg)[h] = f[h] · g[h]`;
* `plethysm_psumFun_right`, `plethysm_psumFun_left`: (A2.160);
* `plethysm_psumFun_one`: `g[s_1] = g`;
* `plethysm_mem_symmetricFunctions`: `g[f] ∈ Λ` for `f, g ∈ Λ`;
* `plethysm_smul_add_smul'`, `plethysm_mul'`, `plethysm_psumFun_left'`: the same identities for
  an arbitrary inner series;
* `induction_on_psumPartFun`: induction on `Λ` along the power sums `p_λ`.

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

section Algebra

open MvPowerSeries Finset

/-! ## Finiteness and linearity of the plethysm in the outer series -/

/-- Every coordinate of `0` in the basis of the `p_λ` is `0`. -/
theorem basisCoord_zero {k : ℕ} (lam : k.Partition) :
    basisCoord ℚ (psumPartFun ℚ) 0 lam = 0 := by
  simp [basisCoord]

/-- The degree-`k` piece of `g[f]` vanishes when the degree-`k` part of `g` does. -/
theorem plethysmDeg_eq_zero {k : ℕ} {g : MvPowerSeries ℕ ℚ} (hg : homogeneousComponent k g = 0)
    (f : MvPowerSeries ℕ ℚ) : plethysmDeg k g f = 0 := by
  refine Finset.sum_eq_zero fun lam _ => ?_
  rw [← basisCoord_homogeneousComponent, hg, basisCoord_zero, zero_smul]

/-- The degree-`k` piece of `g[h]` is `ℚ`-linear in `g`. -/
theorem plethysmDeg_smul_add_smul (k : ℕ) (a b : ℚ) (f g h : MvPowerSeries ℕ ℚ) :
    plethysmDeg k (a • f + b • g) h = a • plethysmDeg k f h + b • plethysmDeg k g h := by
  simp only [plethysmDeg, basisCoord_smul_add_smul, add_smul, mul_smul, Finset.sum_add_distrib,
    Finset.smul_sum]

/-- If `g` has degree at most `N`, then `g[f]` is the sum of its pieces of degree `≤ N`. -/
theorem plethysm_eq_sum_range {N : ℕ} {g : MvPowerSeries ℕ ℚ} (hg : DegreeLE ℚ N g)
    (f : MvPowerSeries ℕ ℚ) :
    plethysm g f = ∑ k ∈ range (N + 1), plethysmDeg k g f := by
  ext d
  rw [map_sum]
  change ∑ᶠ k : ℕ, coeff d (plethysmDeg k g f) = _
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  rw [coe_range, Set.mem_Iio]
  by_contra hNk
  refine hk ?_
  change coeff d (plethysmDeg k g f) = 0
  rw [plethysmDeg_eq_zero, map_zero]
  ext e
  rw [coeff_homogeneousComponent, map_zero]
  split_ifs with he
  · exact hg e (by omega)
  · rfl

/-- (A2.161) for arbitrary inner series. -/
theorem plethysm_smul_add_smul' {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) (a b : ℚ) (h : MvPowerSeries ℕ ℚ) :
    plethysm (a • f + b • g) h = a • plethysm f h + b • plethysm g h := by
  obtain ⟨N, hN⟩ := hf.2
  obtain ⟨M, hM⟩ := hg.2
  have hN' := degreeLE_mono ℚ hN (le_max_left N M)
  have hM' := degreeLE_mono ℚ hM (le_max_right N M)
  have hfg : DegreeLE ℚ (max N M) (a • f + b • g) := fun d hd => by
    rw [map_add, map_smul, map_smul, hN' d hd, hM' d hd, smul_zero, smul_zero, add_zero]
  rw [plethysm_eq_sum_range hfg, plethysm_eq_sum_range hN', plethysm_eq_sum_range hM',
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => plethysmDeg_smul_add_smul k a b f g h

/-- `0[h] = 0` for every series `h`. -/
theorem plethysm_zero_left (h : MvPowerSeries ℕ ℚ) : plethysm 0 h = 0 := by
  rw [plethysm_eq_sum_range (N := 0) (fun d _ => map_zero _) h]
  refine Finset.sum_eq_zero fun k _ => plethysmDeg_eq_zero (map_zero _) h

/-- `(f + g)[h] = f[h] + g[h]` for `f, g ∈ Λ` and every series `h`. -/
theorem plethysm_add_left {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) (h : MvPowerSeries ℕ ℚ) :
    plethysm (f + g) h = plethysm f h + plethysm g h := by
  simpa using plethysm_smul_add_smul' hf hg 1 1 h

/-- `(af)[h] = a f[h]` for `f ∈ Λ`, `a ∈ ℚ` and every series `h`. -/
theorem plethysm_smul_left {f : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ) (a : ℚ)
    (h : MvPowerSeries ℕ ℚ) : plethysm (a • f) h = a • plethysm f h := by
  simpa using plethysm_smul_add_smul' hf hf a 0 h

/-! ## Induction along the power sums -/

/-- Every symmetric function is a `ℚ`-linear combination of the `p_λ`. -/
theorem mem_span_psumPartFun {f : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ) :
    f ∈ Submodule.span ℚ
      (Set.range fun x : (n : ℕ) × n.Partition => psumPartFun ℚ x.2) := by
  obtain ⟨N, hN⟩ := hf.2
  rw [← sum_homogeneousComponent_eq_of_degreeLE hN]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [eq_sum_basisCoord_psumPartFun_smul (homogeneousComponent_mem_symmetricFunctionsDeg hf k)]
  exact Submodule.sum_mem _ fun rho _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, rho⟩, rfl⟩)

/-- Induction on `Λ`: a property of symmetric functions holding for every `p_λ` and closed under
`0`, sums and scalar multiples holds on all of `Λ`. -/
theorem induction_on_psumPartFun {P : MvPowerSeries ℕ ℚ → Prop} {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctions ℚ) (zero : P 0)
    (psum : ∀ (n : ℕ) (lam : n.Partition), P (psumPartFun ℚ lam))
    (add : ∀ f g, f ∈ symmetricFunctions ℚ → g ∈ symmetricFunctions ℚ → P f → P g → P (f + g))
    (smul : ∀ (a : ℚ) f, f ∈ symmetricFunctions ℚ → P f → P (a • f)) : P f := by
  have hspan := mem_span_psumPartFun hf
  clear hf
  suffices f ∈ symmetricFunctions ℚ ∧ P f from this.2
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨n, lam⟩, rfl⟩ := hx
    exact ⟨psumPartFun_mem_symmetricFunctions lam, psum n lam⟩
  | zero => exact ⟨Subalgebra.zero_mem _, zero⟩
  | add x y _ _ hx hy => exact ⟨Subalgebra.add_mem _ hx.1 hy.1, add x y hx.1 hy.1 hx.2 hy.2⟩
  | smul a x _ hx => exact ⟨Subalgebra.smul_mem _ hx.1 a, smul a x hx.1 hx.2⟩

/-! ## Power sums -/

/-- The partition of `j + k` whose parts are those of `λ` together with those of `μ`. -/
def partitionAdd {j k : ℕ} (lam : j.Partition) (mu : k.Partition) : (j + k).Partition where
  parts := lam.parts + mu.parts
  parts_pos hi := by
    rcases Multiset.mem_add.1 hi with h | h
    exacts [lam.parts_pos h, mu.parts_pos h]
  parts_sum := by rw [Multiset.sum_add, lam.parts_sum, mu.parts_sum]

/-- `p_{λ ∪ μ} = p_λ p_μ`. -/
theorem psumPartFun_partitionAdd {j k : ℕ} (lam : j.Partition) (mu : k.Partition) :
    psumPartFun ℚ (partitionAdd lam mu) = psumPartFun ℚ lam * psumPartFun ℚ mu := by
  simp only [psumPartFun, partitionAdd, Multiset.map_add, Multiset.prod_add]

/-- `p_{λ ∪ μ}[f] = p_λ[f] · p_μ[f]`, as products of the series `f(x_1^a, x_2^a, …)`. -/
theorem psumPartPlethysm_partitionAdd {j k : ℕ} (lam : j.Partition) (mu : k.Partition)
    (f : MvPowerSeries ℕ ℚ) :
    psumPartPlethysm (partitionAdd lam mu) f = psumPartPlethysm lam f * psumPartPlethysm mu f := by
  simp only [psumPartPlethysm, partitionAdd, Multiset.map_add, Multiset.prod_add]

/-- `p_n[F] = F(x_1^n, x_2^n, …)` for every series `F` and `n ≥ 1`. -/
theorem plethysm_psumFun_left' (F : MvPowerSeries ℕ ℚ) {n : ℕ} (hn : 0 < n) :
    plethysm (psumFun ℚ n) F = expandPow n F := by
  have hparts := Nat.Partition.indiscrete_parts hn.ne'
  have h := plethysm_psumPartFun F (Nat.Partition.indiscrete n)
  rwa [psumPartFun, psumPartPlethysm, hparts, Multiset.map_singleton, Multiset.prod_singleton,
    Multiset.map_singleton, Multiset.prod_singleton] at h

/-- `(fg)[h] = f[h] · g[h]` for `f, g ∈ Λ` and every series `h`. -/
theorem plethysm_mul' {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) (h : MvPowerSeries ℕ ℚ) :
    plethysm (f * g) h = plethysm f h * plethysm g h := by
  suffices H : ∀ g, g ∈ symmetricFunctions ℚ →
      plethysm (f * g) h = plethysm f h * plethysm g h from H g hg
  clear hg g
  refine induction_on_psumPartFun (P := fun f => ∀ g, g ∈ symmetricFunctions ℚ →
      plethysm (f * g) h = plethysm f h * plethysm g h) hf ?_ (fun j lam => ?_)
    (fun f₁ f₂ hf₁ hf₂ ih₁ ih₂ => ?_) (fun a f hf ih => ?_)
  · intro g _
    rw [zero_mul, plethysm_zero_left, zero_mul]
  · have hl := psumPartFun_mem_symmetricFunctions lam
    intro g hg
    refine induction_on_psumPartFun (P := fun g =>
        plethysm (psumPartFun ℚ lam * g) h = plethysm (psumPartFun ℚ lam) h * plethysm g h)
      hg ?_ (fun k mu => ?_)
      (fun g₁ g₂ hg₁ hg₂ ih₁ ih₂ => ?_) (fun a g hg ih => ?_)
    · rw [mul_zero, plethysm_zero_left, mul_zero]
    · rw [← psumPartFun_partitionAdd, plethysm_psumPartFun,
        plethysm_psumPartFun, plethysm_psumPartFun,
        psumPartPlethysm_partitionAdd]
    · rw [mul_add, plethysm_add_left (Subalgebra.mul_mem _ hl hg₁) (Subalgebra.mul_mem _ hl hg₂),
        ih₁, ih₂, plethysm_add_left hg₁ hg₂, mul_add]
    · rw [mul_smul_comm, plethysm_smul_left (Subalgebra.mul_mem _ hl hg), ih,
        plethysm_smul_left hg, mul_smul_comm]
  · intro g hg
    rw [add_mul, plethysm_add_left (Subalgebra.mul_mem _ hf₁ hg) (Subalgebra.mul_mem _ hf₂ hg),
      ih₁ g hg, ih₂ g hg, plethysm_add_left hf₁ hf₂, add_mul]
  · intro g hg
    rw [smul_mul_assoc, plethysm_smul_left (Subalgebra.mul_mem _ hf hg), ih g hg,
      plethysm_smul_left hf, smul_mul_assoc]

/-! ## The properties of p. 447

These are stated, as in the book, for symmetric `f, g, h`. -/

set_option linter.unusedVariables false in
/-- (A2.161) (p. 447): `(af + bg)[h] = af[h] + bg[h]` for `f, g, h ∈ Λ` and `a, b ∈ ℚ`. -/
@[enumerative_combinatorics "lem_7A2_p447_eqA2_161"]
theorem plethysm_smul_add_smul {f g h : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) (hh : h ∈ symmetricFunctions ℚ) (a b : ℚ) :
    plethysm (a • f + b • g) h = a • plethysm f h + b • plethysm g h :=
  plethysm_smul_add_smul' hf hg a b h

/-- The first equality of (A2.160) (p. 447): `f[p_n] = f(x_1^n, x_2^n, …)` for `f ∈ Λ` and
`n ≥ 1`. -/
@[enumerative_combinatorics "lem_7A2_p447_eqA2_160a"]
theorem plethysm_psumFun_right {f : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    {n : ℕ} (hn : 0 < n) :
    plethysm f (psumFun ℚ n) = expandPow n f := by
  refine induction_on_psumPartFun (P := fun f => plethysm f (psumFun ℚ n) = expandPow n f) hf ?_
    (fun j lam => ?_) (fun f g hf hg ihf ihg => ?_) (fun a f hf ih => ?_)
  · rw [plethysm_zero_left]
    simpa using (expandPow_smul n 0 0).symm
  · rw [plethysm_psumPartFun, expandPow_psumPartFun hn,
      psumPartPlethysm]
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    rw [expandPow_psumFun (lam.parts_pos ha), mul_comm]
  · rw [plethysm_add_left hf hg, expandPow_add, ihf, ihg]
  · rw [plethysm_smul_left hf, expandPow_smul, ih]

/-- Since `s_1 = x_1 + x_2 + ⋯`, `g[s_1] = g(x_1, x_2, …) = g` for every `g ∈ Λ` (p. 447). -/
@[enumerative_combinatorics "lem_7A2_p447_plethysm_s1"]
theorem plethysm_psumFun_one {g : MvPowerSeries ℕ ℚ} (hg : g ∈ symmetricFunctions ℚ) :
    plethysm g (psumFun ℚ 1) = g := by
  rw [plethysm_psumFun_right hg one_pos, expandPow_one_left]

set_option linter.unusedVariables false in
/-- The last equality of (A2.160) (p. 447): `p_n[f] = f(x_1^n, x_2^n, …)` for `f ∈ Λ` and
`n ≥ 1`, the property through which the book extends plethysm to all `f ∈ Λ`. -/
@[enumerative_combinatorics "lem_7A2_p447_eqA2_160b"]
theorem plethysm_psumFun_left {f : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    {n : ℕ} (hn : 0 < n) :
    plethysm (psumFun ℚ n) f = expandPow n f :=
  plethysm_psumFun_left' f hn

set_option linter.unusedVariables false in
/-- (A2.162) (p. 447): `(fg)[h] = f[h] · g[h]` for `f, g, h ∈ Λ`. -/
@[enumerative_combinatorics "lem_7A2_p447_eqA2_162"]
theorem plethysm_mul {f g h : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) (hh : h ∈ symmetricFunctions ℚ) :
    plethysm (f * g) h = plethysm f h * plethysm g h :=
  plethysm_mul' hf hg h

/-- The plethysm of symmetric functions is a symmetric function (p. 447): `g[f] ∈ Λ` for
`f, g ∈ Λ`. -/
@[enumerative_combinatorics "lem_7A2_p447_plethysm_mem"]
theorem plethysm_mem_symmetricFunctions {f g : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctions ℚ) (hg : g ∈ symmetricFunctions ℚ) :
    plethysm g f ∈ symmetricFunctions ℚ := by
  refine induction_on_psumPartFun (P := fun g => plethysm g f ∈ symmetricFunctions ℚ) hg ?_
    (fun j lam => ?_)
    (fun g₁ g₂ hg₁ hg₂ ih₁ ih₂ => ?_) (fun a g hg ih => ?_)
  · rw [plethysm_zero_left]
    exact Subalgebra.zero_mem _
  · rw [plethysm_psumPartFun, psumPartPlethysm]
    refine Subalgebra.multiset_prod_mem _ fun x hx => ?_
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hx
    exact expandPow_mem_symmetricFunctions k hf
  · rw [plethysm_add_left hg₁ hg₂]
    exact Subalgebra.add_mem _ ih₁ ih₂
  · rw [plethysm_smul_left hg]
    exact Subalgebra.smul_mem _ ih a

end Algebra

end EnumerativeCombinatorics
