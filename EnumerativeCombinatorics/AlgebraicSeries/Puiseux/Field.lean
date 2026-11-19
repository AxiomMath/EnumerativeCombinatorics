/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Puiseux.Substitution

/-!
# The field of fractional series

The tools for the structure of `K^fra((x))` (Stanley, *Enumerative Combinatorics* Vol. 2,
p. 161): the images of `K((x^{1/M}))` in `K((x^{1/(NM)}))`, and the splitting of a Laurent series
by residues of exponents. From them, `EnumerativeCombinatorics.mem_puiseuxSubfield_iff`,
`EnumerativeCombinatorics.puiseuxSubfield_eq_closure` and
`EnumerativeCombinatorics.puiseuxSeries_isAlgebraic` (Proposition 6.1.4) are proved.

## Main results

* `EnumerativeCombinatorics.fieldRange_laurentToRoot_le`: the image of `K((x^{1/M}))`
  lies in that of `K((x^{1/(NM)}))`.
* `EnumerativeCombinatorics.laurentToRoot_eq_sum`:
  `f(x^{1/N}) = ∑_{j < N} f_j(x) (x^{1/N})^j`.

## Implementation notes

The key identity is the splitting of a Laurent series by residues of exponents modulo `N`:
`f(x) = ∑_{j < N} f_j(x^N) x^j` (`sum_expand_laurentSlice_mul_single`), which under
`x ↦ x^{1/N}` becomes `f(x^{1/N}) = ∑_{j < N} f_j(x) (x^{1/N})^j`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

variable (K : Type*) [Field K]

/-- The preimage of a partially well-ordered set under an order-reflecting map is partially
well-ordered. -/
theorem isPWO_preimage_of_le_imp_le {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : ∀ a b, f a ≤ f b → a ≤ b) {s : Set β} (hs : s.IsPWO) : (f ⁻¹' s).IsPWO := by
  intro g
  obtain ⟨m, n, h, hle⟩ := hs (fun k => ⟨f (g k), (g k).2⟩)
  exact ⟨m, n, h, hf _ _ hle⟩

/-- The order embedding `ℤ → ℤ`, `n ↦ N n`. -/
noncomputable def intMulOrderEmbedding (N : ℕ+) : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono (fun n => (N : ℤ) * n) fun _ _ h =>
    mul_lt_mul_of_pos_left h (by exact_mod_cast N.pos)

/-- `intMulOrderEmbedding N` sends `n` to `N n`. -/
@[simp]
theorem intMulOrderEmbedding_apply (N : ℕ+) (n : ℤ) : intMulOrderEmbedding N n = N * n := rfl

variable {K}

/-- The `j`-th slice `∑ₘ a_{Nm+j} xᵐ` of a Laurent series `∑ₙ aₙ xⁿ`. -/
def laurentSlice (N : ℕ+) (j : ℤ) (f : LaurentSeries K) : LaurentSeries K where
  coeff m := f.coeff (N * m + j)
  isPWO_support' := isPWO_preimage_of_le_imp_le (f := fun m : ℤ => (N : ℤ) * m + j)
    (fun a b h => by
      have hN : (0 : ℤ) < N := by exact_mod_cast N.pos
      exact le_of_mul_le_mul_left (by linarith) hN) f.isPWO_support

/-- The `m`-th coefficient of the `j`-th slice of `f` is the `(Nm + j)`-th coefficient of `f`. -/
@[simp]
theorem laurentSlice_coeff (N : ℕ+) (j : ℤ) (f : LaurentSeries K) (m : ℤ) :
    (laurentSlice N j f).coeff m = f.coeff (N * m + j) := rfl

/-- `x ↦ x^{1/(NM)}` undoes `x ↦ x^N` on `K((x^{1/M}))`. -/
theorem laurentToRoot_embDomain_intMulOrderEmbedding (N M : ℕ+) (f : LaurentSeries K) :
    laurentToRoot K (N * M) (HahnSeries.embDomain (intMulOrderEmbedding N) f) =
      laurentToRoot K M f := by
  rw [laurentToRoot_apply, laurentToRoot_apply, embDomain_embDomain]
  refine embDomain_congr (fun n => ?_) f
  simp only [RelEmbedding.coe_trans, Function.comp_apply, RelEmbedding.coe_mk,
    Function.Embedding.coeFn_mk, intDivNat, AddMonoidHom.coe_comp, Int.coe_castAddHom,
    AddMonoidHom.coe_mulRight, intMulOrderEmbedding_apply, PNat.mul_coe, Nat.cast_mul]
  push_cast
  have hN : (N : ℚ) ≠ 0 := by exact_mod_cast N.ne_zero
  have hM : (M : ℚ) ≠ 0 := by exact_mod_cast M.ne_zero
  field_simp

/-- Under `x ↦ x^{1/N}`, the monomial `c xⁿ` maps to `c x^{n/N}`. -/
theorem laurentToRoot_single (N : ℕ+) (n : ℤ) (c : K) :
    laurentToRoot K N (HahnSeries.single n c) = HahnSeries.single ((n : ℚ) / N) c := by
  rw [laurentToRoot_apply, HahnSeries.embDomain_single]
  simp [intDivNat, div_eq_mul_inv]

/-- The image of `K((x^{1/M}))` lies in that of `K((x^{1/(NM)}))`. -/
theorem fieldRange_laurentToRoot_le (N M : ℕ+) :
    (laurentToRoot K M).fieldRange ≤ (laurentToRoot K (N * M)).fieldRange := by
  rintro _ ⟨f, rfl⟩
  exact ⟨_, laurentToRoot_embDomain_intMulOrderEmbedding N M f⟩

/-- Splitting a Laurent series by residues of exponents modulo `N`:
`f(x) = ∑_{j < N} f_j(x^N) x^j`. -/
theorem sum_expand_laurentSlice_mul_single (N : ℕ+) (f : LaurentSeries K) :
    ∑ j ∈ Finset.range N, HahnSeries.embDomain (intMulOrderEmbedding N)
      (laurentSlice N j f) * HahnSeries.single (j : ℤ) 1 = f := by
  ext k
  have hN : (0 : ℤ) < N := by exact_mod_cast N.pos
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_mul_single, mul_one]
  have hr0 : 0 ≤ k % N := Int.emod_nonneg _ hN.ne'
  have hrN : k % N < N := Int.emod_lt_of_pos _ hN
  rw [Finset.sum_eq_single (k % N).toNat]
  · rw [Int.toNat_of_nonneg hr0]
    have hk : k - k % N = intMulOrderEmbedding N (k / N) := by
      rw [intMulOrderEmbedding_apply]
      have := Int.mul_ediv_add_emod k N
      linarith
    rw [hk, HahnSeries.embDomain_coeff, laurentSlice_coeff, Int.mul_ediv_add_emod]
  · intro j hj hjr
    rw [HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    rw [intMulOrderEmbedding_apply] at hm
    have hj' : (j : ℤ) < N := by exact_mod_cast Finset.mem_range.1 hj
    have hkj : k % N = j := by
      rw [show k = j + N * m by linarith, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) hj'
    exact hjr (by omega)
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- Under `x ↦ x^{1/N}` the splitting becomes `f(x^{1/N}) = ∑_{j < N} f_j(x) (x^{1/N})^j`. -/
theorem laurentToRoot_eq_sum (N : ℕ+) (f : LaurentSeries K) :
    laurentToRoot K N f = ∑ j ∈ Finset.range N,
      laurentToRoot K 1 (laurentSlice N j f) * HahnSeries.single ((1 : ℚ) / N) 1 ^ j := by
  conv_lhs => rw [← sum_expand_laurentSlice_mul_single N f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, laurentToRoot_single, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one_div]
  congr 1
  simpa using laurentToRoot_embDomain_intMulOrderEmbedding N 1 (laurentSlice N j f)

end EnumerativeCombinatorics
