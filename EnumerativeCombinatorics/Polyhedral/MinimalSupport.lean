/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Elements of minimal support in the monoid of `ℕ`-solutions

Section 4.5 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 555-556: elementary facts about
the monoid `E` of `ℕ`-solutions of `Φα = 0` behind Proposition 4.5.10 (i) = (iv). `E` is closed
under truncated subtraction of a smaller element and under division by a positive integer; a
nonzero `β ∈ E` of minimal support satisfies `qβ = pα` (`p, q > 0`) for every nonzero `α ∈ E`
with `supp α ⊆ supp β`, and `α = qβ` when moreover `β` is not a proper multiple in `E`; and every
nonzero `ξ ∈ E` has, below its support, an element of minimal support that is not a proper
multiple.

## Main results

* `EnumerativeCombinatorics.eq_nsmul_of_vecSupp_subset`: for `β` of minimal support and
  not a proper multiple, every nonzero `α ∈ E` with `supp α ⊆ supp β` is `qβ` with `q > 0`.
* `EnumerativeCombinatorics.exists_minimal_vecSupp_subset`: every nonzero `ξ ∈ E` has
  below its support an element of minimal support that is not a proper multiple.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section MinSupp

variable {ι κ : Type*} [Fintype ι] {Φ : Matrix κ ι ℤ}

/-- `α` lies in `E` exactly when `Φα = 0` over `ℤ`. -/
theorem mem_solMonoid_iff {α : ι → ℕ} :
    α ∈ solMonoid Φ ↔ Φ.mulVec (fun i => (α i : ℤ)) = 0 := Iff.rfl

/-- `E` is closed under subtracting a smaller element. -/
theorem tsub_mem_solMonoid {α β : ι → ℕ} (hα : α ∈ solMonoid Φ) (hβ : β ∈ solMonoid Φ)
    (h : α ≤ β) : β - α ∈ solMonoid Φ := by
  rw [mem_solMonoid_iff] at *
  have : (fun i => ((β - α) i : ℤ)) = (fun i => (β i : ℤ)) - fun i => (α i : ℤ) := by
    ext i
    simp [Nat.cast_sub (h i)]
  rw [this, Matrix.mulVec_sub, hα, hβ, sub_zero]

/-- `E` is closed under division by a positive integer. -/
theorem mem_solMonoid_of_nsmul_mem {n : ℕ} (hn : 0 < n) {β : ι → ℕ}
    (h : n • β ∈ solMonoid Φ) : β ∈ solMonoid Φ := by
  rw [mem_solMonoid_iff] at *
  have : (fun i => ((n • β) i : ℤ)) = (n : ℤ) • fun i => (β i : ℤ) := by
    ext i
    simp
  rw [this, Matrix.mulVec_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')

omit [Fintype ι] in
/-- Multiplying by a nonzero natural number does not change the support. -/
theorem vecSupp_nsmul {n : ℕ} (hn : n ≠ 0) (β : ι → ℕ) : vecSupp (n • β) = vecSupp β := by
  ext i
  simp [vecSupp, hn]

/-- If `β ∈ E` has minimal support among the nonzero elements of `E`, and `α ∈ E` is nonzero with
`supp α ⊆ supp β`, then `qβ = pα` for some `p, q > 0`. -/
theorem exists_nsmul_eq_nsmul {α β : ι → ℕ} (hβ : β ∈ solMonoid Φ)
    (hmin : ∀ α ∈ solMonoid Φ, α ≠ 0 → ¬vecSupp α ⊂ vecSupp β) (hα : α ∈ solMonoid Φ)
    (hα0 : α ≠ 0) (hsub : vecSupp α ⊆ vecSupp β) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ q • β = p • α := by
  classical
  have hne : (Finset.univ.filter fun l => α l ≠ 0).Nonempty := by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hα0
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, hl₀, hmin₀⟩ := Finset.exists_min_image _ (fun l => (β l : ℚ) / α l) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ hmin₀
  have hβl₀ : β l₀ ≠ 0 := hsub hl₀
  have hle : β l₀ • α ≤ α l₀ • β := by
    intro l
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hl : α l = 0
    · simp [hl]
    · have h := hmin₀ l hl
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl₀))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl))] at h
      rw [mul_comm (α l₀)]
      exact_mod_cast h
  have hδ : α l₀ • β - β l₀ • α ∈ solMonoid Φ :=
    tsub_mem_solMonoid (AddSubmonoid.nsmul_mem _ hα _) (AddSubmonoid.nsmul_mem _ hβ _) hle
  have hδ0 : α l₀ • β - β l₀ • α = 0 := by
    by_contra hδ0
    refine hmin _ hδ hδ0 ((Set.ssubset_iff_of_subset ?_).mpr ⟨l₀, hβl₀, ?_⟩)
    · intro l hl
      simp only [vecSupp, Set.mem_ofPred_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hl ⊢
      intro hβl
      simp [hβl] at hl
    · simp [vecSupp, mul_comm]
  refine ⟨β l₀, α l₀, Nat.pos_of_ne_zero hβl₀, Nat.pos_of_ne_zero hl₀, ?_⟩
  exact le_antisymm (tsub_eq_zero_iff_le.mp hδ0) hle

/-- If `β ∈ E` has minimal support among the nonzero elements of `E` and is not a proper multiple
of an element of `E`, then every nonzero `α ∈ E` with `supp α ⊆ supp β` is `qβ` with `q > 0`. -/
theorem eq_nsmul_of_vecSupp_subset {α β : ι → ℕ} (hβ : β ∈ solMonoid Φ)
    (hmin : ∀ α ∈ solMonoid Φ, α ≠ 0 → ¬vecSupp α ⊂ vecSupp β)
    (hprim : ∀ n : ℕ, 1 < n → ∀ β' ∈ solMonoid Φ, β ≠ n • β') (hα : α ∈ solMonoid Φ)
    (hα0 : α ≠ 0) (hsub : vecSupp α ⊆ vecSupp β) :
    ∃ q : ℕ, 0 < q ∧ α = q • β := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_nsmul_eq_nsmul hβ hmin hα hα0 hsub
  obtain ⟨g, p', q', hg0, hcop, hp', hq'⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left q hp)
  have h' : ∀ l, q' * β l = p' * α l := by
    intro l
    have := congr_fun h l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [hp', hq', mul_comm p', mul_comm q', mul_assoc, mul_assoc] at this
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  have hp'0 : 0 < p' := Nat.pos_of_ne_zero (by rintro rfl; simp at hp'; omega)
  have hdvd : ∀ l, p' ∣ β l := fun l =>
    hcop.dvd_of_dvd_mul_left ⟨α l, h' l⟩
  have hβeq : β = p' • fun l => β l / p' := by
    ext l
    simp [Nat.mul_div_cancel' (hdvd l)]
  have hp'1 : p' = 1 := by
    by_contra hne
    refine hprim p' (by omega) _ ?_ hβeq
    exact mem_solMonoid_of_nsmul_mem hp'0 (hβeq ▸ hβ)
  subst hp'1
  refine ⟨q', Nat.pos_of_ne_zero ?_, ?_⟩
  · rintro rfl
    simp at hq'
    omega
  · ext l
    simpa [eq_comm] using h' l

/-- Every nonzero `ξ ∈ E` has, with support contained in that of `ξ`, a nonzero element `β ∈ E`
of minimal support that is not a proper multiple of an element of `E`. -/
theorem exists_minimal_vecSupp_subset {ξ : ι → ℕ} (hξ : ξ ∈ solMonoid Φ) (hξ0 : ξ ≠ 0) :
    ∃ β, (β ∈ solMonoid Φ ∧ β ≠ 0 ∧ (∀ α ∈ solMonoid Φ, α ≠ 0 → ¬vecSupp α ⊂ vecSupp β) ∧
      ∀ n : ℕ, 1 < n → ∀ β' ∈ solMonoid Φ, β ≠ n • β') ∧ vecSupp β ⊆ vecSupp ξ := by
  set P : Set (ι → ℕ) := {β | β ∈ solMonoid Φ ∧ β ≠ 0 ∧ vecSupp β ⊆ vecSupp ξ} with hP
  obtain ⟨ξ', hξ'P, hξ'min⟩ :=
    (measure fun β : ι → ℕ => (vecSupp β).ncard).wf.has_min P ⟨ξ, hξ, hξ0, subset_rfl⟩
  set Q : Set (ι → ℕ) := {β | β ∈ P ∧ (vecSupp β).ncard = (vecSupp ξ').ncard} with hQ
  obtain ⟨β, ⟨hβP, hβcard⟩, hβmin⟩ :=
    (measure fun β : ι → ℕ => ∑ i, β i).wf.has_min Q ⟨ξ', hξ'P, rfl⟩
  obtain ⟨hβE, hβ0, hβsub⟩ := hβP
  refine ⟨β, ⟨hβE, hβ0, ?_, ?_⟩, hβsub⟩
  · intro α hα hα0 hss
    refine hξ'min α ⟨hα, hα0, hss.subset.trans hβsub⟩ ?_
    change (vecSupp α).ncard < (vecSupp ξ').ncard
    rw [← hβcard]
    exact Set.ncard_lt_ncard hss (Set.toFinite _)
  · rintro n hn β' hβ' rfl
    have hn0 : n ≠ 0 := by omega
    have hβ'0 : β' ≠ 0 := by rintro rfl; simp at hβ0
    have hsupp := vecSupp_nsmul hn0 β'
    refine hβmin β' ⟨⟨hβ', hβ'0, hsupp ▸ hβsub⟩, hsupp ▸ hβcard⟩ ?_
    change ∑ i, β' i < ∑ i, (n • β') i
    have hpos : 0 < ∑ i, β' i := by
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hβ'0
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hl)
        (Finset.single_le_sum (fun i _ => Nat.zero_le (β' i)) (Finset.mem_univ l))
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    nlinarith

omit [Fintype ι] in
/-- A nonnegative rational vector has a positive integer multiple in `ℕ^ι`. -/
theorem exists_castQ_eq_nsmul [Finite ι] {v : ι → ℚ} (hv : ∀ i, 0 ≤ v i) :
    ∃ k : ℕ, 0 < k ∧ ∃ ξ : ι → ℕ, castQ ξ = (k : ℚ) • v := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (v i).den, Finset.prod_pos fun i _ => (v i).den_pos,
    fun i => (∏ j, (v j).den) / (v i).den * (v i).num.toNat, ?_⟩
  ext i
  have hd : (v i).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hnum : (((v i).num.toNat : ℤ) : ℚ) = (v i).num :=
    by rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hv i))]
  have hden : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_nz
  simp only [castQ, Pi.smul_apply, smul_eq_mul, Nat.cast_mul,
    Nat.cast_div hd hden]
  rw [show ((v i).num.toNat : ℚ) = (((v i).num.toNat : ℤ) : ℚ) by norm_cast, hnum]
  conv_rhs => rw [← Rat.num_div_den (v i)]
  field_simp

end MinSupp

end EnumerativeCombinatorics
