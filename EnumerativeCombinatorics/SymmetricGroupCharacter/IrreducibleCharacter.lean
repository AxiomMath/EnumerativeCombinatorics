/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricGroupCharacter.Chi
public import EnumerativeCombinatorics.SymmetricGroupCharacter.CharacteristicMap
public import EnumerativeCombinatorics.SymmetricGroupCharacter.Representation
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka
public import EnumerativeCombinatorics.SymmetricGroupCharacter.Orthogonality

/-!
# The irreducible characters of the symmetric group

Section 7.18 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 353-355:

* `exists_simple_character_eq_chi`, `exists_chi_eq_character`, `chi_injective`: Theorem 7.18.5,
  the functions `χ^λ` (`λ ⊢ n`) are the irreducible characters of `𝔖ₙ`, each once;
* `image_charMap_virtualCharacters`: Proposition 7.18.4, the image of the virtual characters
  `Rⁿ` under the characteristic map is `Λⁿ_ℤ`;
* `inductionProduct_mem_virtualCharacters`: the new content of "`ch : R → Λ_ℤ` is a ring
  isomorphism" (Proposition 7.18.4), `R` is closed under the induction product;

together with the facts these rest on, in `SymmetricGroupCharacter.ClassFunction` and
`SymmetricGroupCharacter.Chi`: induced functions and virtual characters are class functions, virtual
characters form a group under integer combinations (the character of a direct sum is the sum of
the characters), `ch` is linear, `χ^λ(w⁻¹) = χ^λ(w)`, the `χ^λ` are orthonormal and span the
class functions, `ch χ^λ = s_λ`, `f^λ > 0`, and `χ^λ` is a virtual character ((7.86)).

Class functions are `ℚ`-valued; representations are Mathlib's `FDRep ℂ (Equiv.Perm (Fin n))`.

## Auxiliary facts for the irreducible characters of the symmetric group

Small facts used in the proofs of Theorem 7.18.5 and Proposition 7.18.4 of Stanley,
*Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 353-355: the value `χ^λ(1) = f^λ`,
the scalar product `cfInner` read in `ℂ` and its linearity in the first argument, the norm of
`χ^λ` in the form used for complex characters, and the closure of the homogeneous symmetric
functions under multiplication.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

/-- The value of `χ^λ` at the identity is the number `f^λ` of standard Young tableaux. -/
theorem chi_one {n : ℕ} (lam : n.Partition) :
    chi lam 1 = (numSYT (youngDiagramOf lam) : ℤ) := by
  rw [← borderStripChar_replicate_one lam, chi]
  congr 1
  have h : (1 : Equiv.Perm (Fin n)).partition.parts = Multiset.replicate n 1 := by
    simp [Equiv.Perm.parts_partition]
  rw [h]
  refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
  rw [Multiset.mem_sort] at hb
  exact Multiset.eq_of_mem_replicate hb

/-- The scalar product `cfInner` of two `ℚ`-valued functions, read in `ℂ`. -/
theorem cast_cfInner {G : Type*} [Fintype G] (f g : G → ℚ) :
    (cfInner f g : ℂ) = (Nat.card G : ℂ)⁻¹ * ∑ w, (f w : ℂ) * (g w : ℂ) := by
  simp [cfInner, Nat.card_eq_fintype_card]

/-- `cfInner` is linear in its first argument. -/
theorem cfInner_sum_smul_left {G : Type*} [Fintype G] {ι : Type*} (s : Finset ι) (c : ι → ℚ)
    (f : ι → G → ℚ) (g : G → ℚ) :
    cfInner (∑ i ∈ s, c i • f i) g = ∑ i ∈ s, c i * cfInner (f i) g := by
  simp only [cfInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  ring

/-- The norm of `χ^λ` is `1`, in the form of the scalar product of complex characters:
`(1/n!) ∑_w χ^λ(w) χ^λ(w⁻¹) = 1`. -/
theorem chi_norm_complex {n : ℕ} (lam : n.Partition) :
    (Nat.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
      ∑ w, (chi lam w : ℂ) * (chi lam w⁻¹ : ℂ) = 1 := by
  have h0 := cfInner_chi lam lam
  rw [if_pos rfl] at h0
  have h := congrArg (fun q : ℚ => (q : ℂ)) h0
  simp only [cast_cfInner, Rat.cast_one, Rat.cast_intCast] at h
  simpa only [chi_inv] using h

/-- The product of homogeneous symmetric functions of degrees `m` and `n` is a homogeneous
symmetric function of degree `m + n`. -/
theorem mul_mem_symmetricFunctionsDeg {R : Type*} [CommRing R] {m n : ℕ}
    {F G : MvPowerSeries ℕ R} (hF : F ∈ symmetricFunctionsDeg R m)
    (hG : G ∈ symmetricFunctionsDeg R n) : F * G ∈ symmetricFunctionsDeg R (m + n) := by
  obtain ⟨hFs, hFh⟩ := Submodule.mem_inf.1 hF
  obtain ⟨hGs, hGh⟩ := Submodule.mem_inf.1 hG
  have hFh' : homogeneousComponent m F = F := (LinearMap.mem_eqLocus.1 hFh).symm
  have hGh' : homogeneousComponent n G = G := (LinearMap.mem_eqLocus.1 hGh).symm
  have hord : ∀ {k : ℕ} {H : MvPowerSeries ℕ R}, homogeneousComponent k H = H →
      (k : ℕ∞) ≤ H.order := fun {k H} hH => le_order fun d hd => by
    rw [← hH, coeff_homogeneousComponent, if_neg]
    exact_mod_cast hd.ne
  refine Submodule.mem_inf.2 ⟨Subalgebra.mul_mem _ hFs hGs, LinearMap.mem_eqLocus.2 ?_⟩
  rw [LinearMap.id_apply, homogeneousComponent_mul_of_le_order (hord hFh') (hord hGh'), hFh',
    hGh']

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open CategoryTheory

/-! ### Theorem 7.18.5 and Proposition 7.18.4 -/

/-- Theorem 7.18.5, first part (p. 354): for `λ ⊢ n`, `χ^λ` is an irreducible character of
`𝔖ₙ`, the character of a simple finite-dimensional complex representation. -/
@[enumerative_combinatorics "thm_7_18_5a"]
theorem exists_simple_character_eq_chi {n : ℕ} (lam : n.Partition) :
    ∃ V : FDRep ℂ (Equiv.Perm (Fin n)), Simple V ∧ ∀ w, V.character w = (chi lam w : ℂ) := by
  obtain ⟨V, W, hVW⟩ := chi_mem_virtualCharacters lam
  have hVW' : ∀ w, V.character w - W.character w = (chi lam w : ℂ) := fun w => by
    rw [← hVW w, Rat.cast_intCast]
  have hnorm : (Nat.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ * ∑ g, (V.character g - W.character g) *
      (V.character g⁻¹ - W.character g⁻¹) = 1 := by
    simpa only [hVW'] using chi_norm_complex lam
  obtain ⟨U, hU, h | h⟩ := exists_simple_character_eq_or_eq_neg V W hnorm
  · exact ⟨U, hU, fun w => by rw [← h w, hVW']⟩
  · have h1 := h 1
    rw [hVW', chi_one, FDRep.char_one] at h1
    have h2 : ((numSYT (youngDiagramOf lam) + Module.finrank ℂ U.V : ℕ) : ℂ) = 0 := by
      push_cast
      linear_combination h1
    have := numSYT_pos (youngDiagramOf lam)
    have := Nat.cast_eq_zero.1 h2
    omega

/-- Theorem 7.18.5, second part (p. 354): every irreducible character of `𝔖ₙ` is some `χ^λ`,
`λ ⊢ n`. -/
@[enumerative_combinatorics "thm_7_18_5b"]
theorem exists_chi_eq_character {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n))) [Simple V] :
    ∃ lam : n.Partition, ∀ w, V.character w = (chi lam w : ℂ) := by
  classical
  have : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  choose U hU hUchi using fun lam : n.Partition => exists_simple_character_eq_chi lam
  by_contra hcon
  simp only [not_exists, not_forall] at hcon
  -- `χ_V` is orthogonal to every `χ^λ`, since `V` is isomorphic to no `U_λ`.
  have horth : ∀ lam, ∑ g, V.character g * (chi lam g⁻¹ : ℂ) = 0 := by
    intro lam
    have := hU lam
    have hni : ¬ Nonempty (V ≅ U lam) := fun ⟨i⟩ => by
      obtain ⟨w, hw⟩ := hcon lam
      exact hw (by rw [FDRep.char_iso i, hUchi])
    have h := FDRep.char_orthonormal V (U lam)
    rw [if_neg hni] at h
    simp_rw [hUchi] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
  -- The indicator of the identity is a class function, hence a combination of the `χ^λ`.
  let δ : Equiv.Perm (Fin n) → ℚ := fun g => if g = 1 then 1 else 0
  have hδ : δ ∈ classFunctions (Equiv.Perm (Fin n)) := fun g h => by
    simp only [δ, conj_eq_one_iff]
  obtain ⟨a, ha⟩ := exists_eq_sum_chi hδ
  have key : ∀ g, (δ g : ℂ) = ∑ lam, (a lam : ℂ) * (chi lam g : ℂ) := fun g => by
    rw [ha]
    simp [Finset.sum_apply]
  have hone : V.character 1 = 0 :=
    calc V.character 1 = ∑ g, V.character g * (δ g⁻¹ : ℂ) := by
          rw [Finset.sum_eq_single 1 (fun g _ hg => by simp [δ, hg]) (by simp)]
          simp [δ]
      _ = ∑ lam, (a lam : ℂ) * ∑ g, V.character g * (chi lam g⁻¹ : ℂ) := by
        simp_rw [key, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun g _ => ?_
        ring
      _ = 0 := by simp [horth]
  -- Then `dim V = 0`, so `χ_V = 0`, contradicting `⟨χ_V, χ_V⟩ = 1`.
  rw [FDRep.char_one, Nat.cast_eq_zero, Module.finrank_zero_iff] at hone
  have hzero : ∀ g, V.character g = 0 := fun g => by
    rw [FDRep.character, Subsingleton.elim (V.ρ g) 0, map_zero]
  have h := FDRep.char_orthonormal V V
  simp [hzero] at h

/-- Theorem 7.18.5, third part (p. 354): distinct partitions `λ ⊢ n` give distinct characters
`χ^λ`. -/
@[enumerative_combinatorics "thm_7_18_5c"]
theorem chi_injective (n : ℕ) : Function.Injective (chi (n := n)) := by
  intro lam μ h
  by_contra hne
  have h1 := cfInner_chi lam μ
  rw [if_neg hne, ← h, cfInner_chi, if_pos rfl] at h1
  exact one_ne_zero h1

/-- The scalar product of a virtual character with `χ^μ` is an integer (a difference of
multiplicities of the simple representation with character `χ^μ`). -/
theorem exists_cfInner_chi_eq_intCast {n : ℕ} {f : Equiv.Perm (Fin n) → ℚ}
    (hf : f ∈ virtualCharacters n) (μ : n.Partition) :
    ∃ z : ℤ, cfInner f (fun w => (chi μ w : ℚ)) = z := by
  have : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  obtain ⟨V, W, hVW⟩ := hf
  obtain ⟨U, -, hU⟩ := exists_simple_character_eq_chi μ
  refine ⟨Module.finrank ℂ (U ⟶ V) - Module.finrank ℂ (U ⟶ W), ?_⟩
  have hV := FDRep.scalar_product_char_eq_finrank_equivariant U V
  have hW := FDRep.scalar_product_char_eq_finrank_equivariant U W
  have h : (cfInner f (fun w => (chi μ w : ℚ)) : ℂ) =
      (Module.finrank ℂ (U ⟶ V) : ℂ) - Module.finrank ℂ (U ⟶ W) := by
    rw [cast_cfInner, ← hV, ← hW, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hVW, Rat.cast_intCast, ← chi_inv, ← hU]
    ring
  exact_mod_cast h

/-- The Schur function over `ℤ`, mapped to `ℚ`, is the Schur function over `ℚ`. -/
theorem map_intCast_schurFun (lam : YoungDiagram) :
    MvPowerSeries.map (Int.castRingHom ℚ) (schurFun ℤ lam) = schurFun ℚ lam := by
  ext d
  rw [MvPowerSeries.coeff_map]
  change (Int.castRingHom ℚ) (kostka lam d : ℤ) = (kostka lam d : ℚ)
  simp

/-- Proposition 7.18.4 (p. 354): the image of the virtual characters `Rⁿ` of `𝔖ₙ` under the
characteristic map is `Λⁿ_ℤ`, the symmetric functions of degree `n` with integer coefficients. -/
@[enumerative_combinatorics "prop_7_18_4a"]
theorem image_charMap_virtualCharacters (n : ℕ) :
    charMap n '' virtualCharacters n =
      MvPowerSeries.map (Int.castRingHom ℚ) '' (symmetricFunctionsDeg ℤ n : Set _) := by
  obtain ⟨b, hb⟩ := exists_basis_schurFun ℤ n
  have hmem : ∀ lam, schurFun ℤ (youngDiagramOf lam) ∈ symmetricFunctionsDeg ℤ n :=
    fun lam => hb lam ▸ (b lam).2
  ext F
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨a, ha⟩ := exists_eq_sum_chi (mem_classFunctions_of_mem_virtualCharacters hf)
    have hz : ∀ μ, ∃ z : ℤ, a μ = z := fun μ => by
      obtain ⟨z, hz⟩ := exists_cfInner_chi_eq_intCast hf μ
      refine ⟨z, ?_⟩
      rw [← hz, ha, cfInner_sum_smul_left]
      simp [cfInner_chi]
    choose z hz using hz
    refine ⟨∑ lam, z lam • schurFun ℤ (youngDiagramOf lam),
      Submodule.sum_mem _ fun lam _ => Submodule.smul_mem _ _ (hmem lam), ?_⟩
    rw [ha, charMap_sum, map_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [charMap_chi, hz, map_zsmul, map_intCast_schurFun, Int.cast_smul_eq_zsmul]
  · rintro ⟨G, hG, rfl⟩
    have hGeq : G = ∑ lam, b.repr ⟨G, hG⟩ lam • schurFun ℤ (youngDiagramOf lam) := by
      conv_lhs => rw [← show ((⟨G, hG⟩ : symmetricFunctionsDeg ℤ n) : MvPowerSeries ℕ ℤ) = G
        from rfl, ← b.sum_repr ⟨G, hG⟩]
      simp only [Submodule.coe_sum, Submodule.coe_smul, hb]
      rfl
    refine ⟨∑ lam, b.repr ⟨G, hG⟩ lam • fun w => (chi lam w : ℚ),
      sum_zsmul_mem_virtualCharacters _ _ _ fun lam _ => chi_mem_virtualCharacters lam, ?_⟩
    simp_rw [← Int.cast_smul_eq_zsmul ℚ]
    rw [charMap_sum]
    conv_rhs => rw [hGeq, map_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [charMap_chi, map_zsmul, map_intCast_schurFun, Int.cast_smul_eq_zsmul]

/-- Proposition 7.18.4, "Hence" (p. 354): the virtual characters are closed under the induction
product, `f ∈ R^m`, `g ∈ Rⁿ ⇒ f ∘ g ∈ R^{m+n}`; with Propositions 7.18.2 and 7.18.4 this makes
`ch : R → Λ_ℤ` a ring isomorphism. -/
@[enumerative_combinatorics "prop_7_18_4b"]
theorem inductionProduct_mem_virtualCharacters {m n : ℕ} {f : Equiv.Perm (Fin m) → ℚ}
    {g : Equiv.Perm (Fin n) → ℚ} (hf : f ∈ virtualCharacters m) (hg : g ∈ virtualCharacters n) :
    inductionProduct f g ∈ virtualCharacters (m + n) := by
  have hfc := mem_classFunctions_of_mem_virtualCharacters hf
  have hgc := mem_classFunctions_of_mem_virtualCharacters hg
  obtain ⟨F, hF, hFf⟩ : charMap m f ∈
      MvPowerSeries.map (Int.castRingHom ℚ) '' (symmetricFunctionsDeg ℤ m : Set _) :=
    image_charMap_virtualCharacters m ▸ ⟨f, hf, rfl⟩
  obtain ⟨G, hG, hGg⟩ : charMap n g ∈
      MvPowerSeries.map (Int.castRingHom ℚ) '' (symmetricFunctionsDeg ℤ n : Set _) :=
    image_charMap_virtualCharacters n ▸ ⟨g, hg, rfl⟩
  obtain ⟨h, hh, hhFG⟩ : MvPowerSeries.map (Int.castRingHom ℚ) (F * G) ∈
      charMap (m + n) '' virtualCharacters (m + n) :=
    (image_charMap_virtualCharacters (m + n)).symm ▸
      ⟨F * G, mul_mem_symmetricFunctionsDeg hF hG, rfl⟩
  have heq : inductionProduct f g = h :=
    (bijOn_charMap (m + n)).injOn (indClassFun_mem_classFunctions _ _)
      (mem_classFunctions_of_mem_virtualCharacters hh)
      (by
        change charMap (m + n) (inductionProduct f g) = _
        rw [charMap_inductionProduct hfc hgc, hhFG, map_mul, hFf, hGg])
  exact heq ▸ hh

end EnumerativeCombinatorics
