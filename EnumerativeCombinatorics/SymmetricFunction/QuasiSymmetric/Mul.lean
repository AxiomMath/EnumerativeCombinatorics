/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.Basic
public import EnumerativeCombinatorics.YoungTableau.SkewTableau

/-!
# Products of quasisymmetric functions

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 357 and
Exercise 7.93: the product of quasisymmetric functions is quasisymmetric, and
`𝒬^m 𝒬ⁿ ⊆ 𝒬^{m+n}`.

A series `f` is quasisymmetric exactly when `[x^{ψ_* c}] f = [x^c] f` for every exponent `c` and
every strictly increasing `ψ : ℕ → ℕ`, where `ψ_* c` moves the exponent of `x_i` to `x_{ψ(i)}`:
every exponent `d` is `ψ_* c` for the exponent `c` packing the nonzero entries of `d` into the
first variables, and `ψ_* c` has the same nonzero entries as `c`, in the same order. Since an
injective `ψ` gives a bijection between the factorizations `c = a + b` and the factorizations
`ψ_* c = a' + b'`, the product of two series invariant under every `ψ_*` is again invariant.

## Main results

* `EnumerativeCombinatorics.isQuasisymmetric_iff_coeff_mapDomain`: the characterization of
  quasisymmetry by strictly increasing changes of variables.
* `EnumerativeCombinatorics.IsQuasisymmetric.mul`: the product of quasisymmetric functions
  is quasisymmetric.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finsupp Finset

noncomputable section

variable (R : Type*) [CommRing R]

/-- A strictly increasing change of variables does not change the sequence of nonzero
exponents. -/
theorem expSeq_mapDomain {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (c : ℕ →₀ ℕ) :
    expSeq (mapDomain ψ c) = expSeq c := by
  unfold expSeq
  have himage : c.support.image ψ = c.support.map ⟨ψ, hψ.injective⟩ := by
    rw [Finset.map_eq_image]
    rfl
  rw [mapDomain_support_of_injective hψ.injective, himage,
    ← Finset.map_sort ⟨ψ, hψ.injective⟩ c.support (· ≤ ·) (· ≤ ·)
      (fun a _ b _ => hψ.le_iff_le.symm), List.map_map]
  congr 1
  funext i
  exact mapDomain_apply hψ.injective c i

/-- The exponent `x_0^{L_0} x_1^{L_1} ⋯` of a list `L` of exponents. -/
def packList (L : List ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (range L.length) (fun i => L.getD i 0) fun i hi => by
    rw [mem_range]
    by_contra h
    exact hi (List.getD_eq_default _ _ (not_lt.1 h))

/-- The exponent of `x_i` in `packList L` is the `i`-th entry of `L`, or `0` past its end. -/
theorem packList_apply (L : List ℕ) (i : ℕ) : packList L i = L.getD i 0 := rfl

/-- Every exponent is a strictly increasing change of variables of the packed list of its
nonzero entries. -/
theorem exists_strictMono_mapDomain_packList (d : ℕ →₀ ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ mapDomain ψ (packList (expSeq d)) = d := by
  set s := d.support.sort (· ≤ ·) with hs
  set N := d.support.sup id + 1 with hN
  have hsorted : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j → s[i] < s[j] :=
    List.pairwise_iff_getElem.1 (Finset.sortedLT_sort d.support).pairwise
  have hmem : ∀ i (hi : i < s.length), s[i] ∈ d.support := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi)
  have hle : ∀ i (hi : i < s.length), s[i] < N := fun i hi =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (hmem i hi))
  let ψ : ℕ → ℕ := fun i => if i < s.length then s.getD i 0 else N + i
  have hψ : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    simp only [ψ]
    by_cases h1 : i + 1 < s.length
    · rw [if_pos (by omega), if_pos h1, List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ h1]
      exact hsorted _ _ _ _ (Nat.lt_succ_self i)
    · rw [if_neg h1]
      split_ifs with h2
      · rw [List.getD_eq_getElem _ _ h2]
        have := hle i h2
        omega
      · omega
  refine ⟨ψ, hψ, ?_⟩
  have hexp : expSeq d = s.map d := rfl
  ext x
  by_cases hx : x ∈ Set.range ψ
  · obtain ⟨i, rfl⟩ := hx
    rw [mapDomain_apply hψ.injective, packList_apply, hexp]
    simp only [ψ]
    split_ifs with hi
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
    · rw [List.getD_eq_default _ _ (by simpa using hi)]
      symm
      by_contra hne
      have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
      simp only [id] at this
      omega
  · rw [mapDomain_of_notMem_range _ _ hx]
    symm
    by_contra hne
    have hxs : x ∈ s := (Finset.mem_sort (· ≤ ·)).2 (Finsupp.mem_support_iff.2 hne)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxs
    exact hx ⟨i, by simp only [ψ, if_pos hi, List.getD_eq_getElem _ _ hi]⟩

variable {R}

/-- `f` is quasisymmetric iff its coefficients are invariant under every strictly increasing
change of variables. -/
theorem isQuasisymmetric_iff_coeff_mapDomain {f : MvPowerSeries ℕ R} :
    IsQuasisymmetric R f ↔
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ c, coeff (mapDomain ψ c) f = coeff c f := by
  refine ⟨fun hf ψ hψ c => hf _ _ (expSeq_mapDomain hψ c), fun hf d e hde => ?_⟩
  obtain ⟨ψ, hψ, hd⟩ := exists_strictMono_mapDomain_packList d
  obtain ⟨φ, hφ, he⟩ := exists_strictMono_mapDomain_packList e
  rw [← hd, ← he, hf ψ hψ, ← hde, hf φ hφ]

private theorem support_subset_range_of_add_eq {ψ : ℕ → ℕ} {c a b : ℕ →₀ ℕ}
    (h : a + b = mapDomain ψ c) : (a.support : Set ℕ) ⊆ Set.range ψ := by
  intro x hx
  by_contra hr
  have h0 := mapDomain_of_notMem_range c x hr
  rw [← h, Finsupp.add_apply] at h0
  exact (Finsupp.mem_support_iff.1 hx) (by omega)

/-- The coefficient of `x^{ψ_* c}` in `f g`, for an injective `ψ`, as a sum over the
factorizations of `c`. -/
theorem coeff_mapDomain_mul {ψ : ℕ → ℕ} (hψ : Function.Injective ψ) (c : ℕ →₀ ℕ)
    (f g : MvPowerSeries ℕ R) :
    coeff (mapDomain ψ c) (f * g) =
      ∑ p ∈ antidiagonal c, coeff (mapDomain ψ p.1) f * coeff (mapDomain ψ p.2) g := by
  classical
  rw [coeff_mul]
  symm
  refine Finset.sum_nbij' (fun p => (mapDomain ψ p.1, mapDomain ψ p.2))
    (fun p => (comapDomain ψ p.1 hψ.injOn, comapDomain ψ p.2 hψ.injOn)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [← mapDomain_add, hp]
  · intro p hp
    simp only [HasAntidiagonal.mem_antidiagonal] at hp ⊢
    apply mapDomain_injective hψ
    rw [mapDomain_add, mapDomain_comapDomain ψ hψ _ (support_subset_range_of_add_eq hp),
      mapDomain_comapDomain ψ hψ _ (support_subset_range_of_add_eq ((add_comm _ _).trans hp)),
      hp]
  · intro p _
    simp only [comapDomain_mapDomain ψ hψ]
  · intro p hp
    simp only [HasAntidiagonal.mem_antidiagonal] at hp
    simp only [mapDomain_comapDomain ψ hψ _ (support_subset_range_of_add_eq hp),
      mapDomain_comapDomain ψ hψ _ (support_subset_range_of_add_eq ((add_comm _ _).trans hp))]
  · intro p _
    rfl

/-- The product of quasisymmetric functions is quasisymmetric. -/
theorem IsQuasisymmetric.mul {f g : MvPowerSeries ℕ R} (hf : IsQuasisymmetric R f)
    (hg : IsQuasisymmetric R g) : IsQuasisymmetric R (f * g) := by
  classical
  rw [isQuasisymmetric_iff_coeff_mapDomain] at hf hg ⊢
  intro ψ hψ c
  rw [coeff_mapDomain_mul hψ.injective, coeff_mul]
  exact Finset.sum_congr rfl fun p _ => by rw [hf ψ hψ, hg ψ hψ]

end

end EnumerativeCombinatorics
