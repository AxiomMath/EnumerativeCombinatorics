/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.Permutation.CycleTypeCard
public import EnumerativeCombinatorics.SymmetricFunction.Omega.PowerSum

/-!
# Class functions, virtual characters and the functions `χ^λ`: basic facts

Section 7.18 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 353-354:
induced functions and virtual characters are class functions, virtual characters form a group
under integer combinations (the character of a direct sum is the sum of the characters), `ch` is
linear, `χ^λ` is a class function with `χ^λ(w⁻¹) = χ^λ(w)`, and `f^λ > 0`.

Class functions are `ℚ`-valued; representations are Mathlib's `FDRep ℂ (Equiv.Perm (Fin n))`.

## Class functions, induction and the characteristic map

Three facts of Section 7.18 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
"The Characters of the Symmetric Group", pp. 352-353, about the objects of
`EnumerativeCombinatorics.Definitions`:

* `charMap_indicator`: the characteristic map sends the indicator `f_μ` of the permutations of
  cycle type `μ` to `z_μ⁻¹ p_μ` (p. 352);
* `cfInner_indClassFun`: Frobenius reciprocity `⟨ind f, g⟩_G = ⟨f, res g⟩_H` for class functions,
  along any homomorphism `φ : H →* G` of finite groups (p. 353);
* `charMap_one`: `ch 1_{𝔖ₙ} = h_n`, equation (7.85) (p. 353).

The cycle type `ρ(w)` of `w ∈ 𝔖ₙ` is Mathlib's `Equiv.Perm.partition`.

## The Murnaghan-Nakayama rule and the characters of `𝔖ₙ`: definitions

The objects of Sections 7.17-7.18 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge,
1999), "The Murnaghan-Nakayama Rule" and "The Characters of the Symmetric Group" — border-strip
tableaux `IsBorderStripTableau`, their height `bstHeight`, the numbers
`χ^{λ/μ}(α) = borderStripChar λ μ α` of (7.75), `charValue`, the staircase shape
`staircaseShape m`, class functions `classFunctions G` and their scalar product `cfInner`,
induction `indClassFun`, the Young subgroups `youngSubgroup α`, the induced characters
`eta α = η^α`, the characteristic map `charMap n`, the induction product `inductionProduct`, the
virtual characters `virtualCharacters n = Rⁿ` and the functions `chi λ = χ^λ` (pp. 346-354) —
are in `EnumerativeCombinatorics.Definitions`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open CategoryTheory Finset

universe u v

/-! ### Class functions and virtual characters -/

/-- An induced function `ind f` (along any homomorphism `φ : H →* G`) is a class function on
`G` (p. 353: the induction product of class functions is a class function). -/
@[enumerative_combinatorics "lem_7_18_p353_indClassFun_mem_classFunctions"]
theorem indClassFun_mem_classFunctions {H G : Type*} [Group H] [Group G] [Fintype H] [Fintype G]
    [DecidableEq G] (φ : H →* G) (f : H → ℚ) : indClassFun φ f ∈ classFunctions G := by
  intro g k
  simp only [indClassFun]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft k)]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The characteristic map is linear (p. 353): `ch (∑ᵢ cᵢ fᵢ) = ∑ᵢ cᵢ ch fᵢ`. -/
@[enumerative_combinatorics "lem_7_18_p353_charMap_sum"]
theorem charMap_sum {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℚ)
    (f : ι → Equiv.Perm (Fin n) → ℚ) :
    charMap n (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • charMap n (f i) := by
  simp only [charMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  ring_nf

/-- The character of the direct sum `V ⊕ W` of two finite-dimensional representations is
`χ_V + χ_W`. -/
@[enumerative_combinatorics "lem_7_18_p353_character_prod"]
theorem character_prod {k : Type u} [Field k] {G : Type v} [Monoid G] (V W : FDRep k G) :
    (FDRep.of (Representation.prod V.ρ W.ρ)).character = V.character + W.character := by
  ext g
  simp only [FDRep.character, Pi.add_apply]
  exact LinearMap.trace_prodMap' _ _

/-- A virtual character of `𝔖ₙ` is a class function (p. 353: `Rⁿ ⊆ CFⁿ`). -/
@[enumerative_combinatorics "lem_7_18_p353_virtualCharacters_subset_classFunctions"]
theorem mem_classFunctions_of_mem_virtualCharacters {n : ℕ} {f : Equiv.Perm (Fin n) → ℚ}
    (hf : f ∈ virtualCharacters n) : f ∈ classFunctions (Equiv.Perm (Fin n)) := by
  obtain ⟨V, W, hVW⟩ := hf
  intro g h
  have key : (f (h * g * h⁻¹) : ℂ) = f g := by
    rw [hVW, hVW, FDRep.char_conj, FDRep.char_conj]
  exact_mod_cast key

/-- The virtual characters of `𝔖ₙ`, as an additive subgroup of the functions `𝔖ₙ → ℚ`. -/
noncomputable def virtualCharactersAddSubgroup (n : ℕ) :
    AddSubgroup (Equiv.Perm (Fin n) → ℚ) where
  carrier := virtualCharacters n
  zero_mem' := by
    let V := FDRep.of (Representation.trivial ℂ (Equiv.Perm (Fin n)) ℂ)
    exact ⟨V, V, fun w => by simp⟩
  add_mem' := by
    rintro f g ⟨V, W, hf⟩ ⟨V', W', hg⟩
    refine ⟨FDRep.of (Representation.prod V.ρ V'.ρ), FDRep.of (Representation.prod W.ρ W'.ρ),
      fun w => ?_⟩
    rw [character_prod, character_prod]
    simp only [Pi.add_apply, Rat.cast_add, hf, hg]
    ring
  neg_mem' := by
    rintro f ⟨V, W, hf⟩
    exact ⟨W, V, fun w => by simp [hf]⟩

/-- An integer combination of virtual characters of `𝔖ₙ` is a virtual character (p. 353: `Rⁿ`
is a lattice in `CFⁿ`). -/
@[enumerative_combinatorics "lem_7_18_p353_virtualCharacters_zsum"]
theorem sum_zsmul_mem_virtualCharacters {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (f : ι → Equiv.Perm (Fin n) → ℚ) (hf : ∀ i ∈ s, f i ∈ virtualCharacters n) :
    ∑ i ∈ s, c i • f i ∈ virtualCharacters n :=
  AddSubgroup.sum_mem (virtualCharactersAddSubgroup n) fun i hi =>
    AddSubgroup.zsmul_mem _ (hf i hi) (c i)

/-! ### The functions `χ^λ` on `𝔖ₙ` -/

/-- `χ^λ` is a class function on `𝔖ₙ`: it depends only on the cycle type, which is constant on
conjugacy classes. -/
@[enumerative_combinatorics "lem_7_18_p354_chi_mem_classFunctions"]
theorem chi_mem_classFunctions {n : ℕ} (lam : n.Partition) :
    (fun w => (chi lam w : ℚ)) ∈ classFunctions (Equiv.Perm (Fin n)) := by
  intro g h
  have hconj : IsConj (h * g * h⁻¹) g := (isConj_iff.2 ⟨h, rfl⟩).symm
  simp only [chi, Equiv.Perm.partition_eq_of_isConj.1 hconj]

/-- `χ^λ(w⁻¹) = χ^λ(w)`: a permutation and its inverse have the same cycle type. -/
@[enumerative_combinatorics "lem_7_18_p354_chi_inv"]
theorem chi_inv {n : ℕ} (lam : n.Partition) (w : Equiv.Perm (Fin n)) :
    chi lam w⁻¹ = chi lam w := by
  have hconj : IsConj w⁻¹ w :=
    Equiv.Perm.isConj_iff_cycleType_eq.2 (Equiv.Perm.cycleType_inv w)
  simp only [chi, Equiv.Perm.partition_eq_of_isConj.1 hconj]

/-! ### `f^λ > 0` -/

/-- The rank of a cell of `s` is less than the number of cells of `s`. -/
theorem lexRank_lt_card {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ s) :
    lexRank s c < #s := by
  refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
  simpa using hsub hc

/-- `lexRank s` is injective on `s`. -/
theorem lexRank_injOn (s : Finset (ℕ × ℕ)) : Set.InjOn (lexRank s) s := by
  intro c hc d hd h
  by_contra hne
  rcases lt_trichotomy (toLex c) (toLex d) with hlt | heq | hgt
  · exact (lexRank_lt_lexRank hc hlt).ne h
  · exact hne (toLex.injective heq)
  · exact (lexRank_lt_lexRank hd hgt).ne h.symm

/-- `lexRank s` maps `s` onto `{0, …, #s - 1}`. -/
theorem image_lexRank (s : Finset (ℕ × ℕ)) : s.image (lexRank s) = range #s := by
  refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hk
    exact mem_range.2 (lexRank_lt_card hc)
  · rw [card_image_of_injOn (lexRank_injOn s), card_range]

/-- Each `k < #s` is the rank of exactly one cell of `s`, and no larger `k` is a rank. -/
theorem card_filter_lexRank_eq (s : Finset (ℕ × ℕ)) (k : ℕ) :
    #{c ∈ s | lexRank s c = k} = if k < #s then 1 else 0 := by
  split_ifs with hk
  · rw [← mem_range, ← image_lexRank, mem_image] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    refine card_eq_one.2 ⟨c, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hc, rfl⟩, ?_⟩⟩
    intro d hd
    rw [mem_filter] at hd
    exact lexRank_injOn s hd.1 hc hd.2
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc h
    exact hk (h ▸ lexRank_lt_card hc)

/-- The row-reading tableau is standard. -/
theorem isStandardTableau_rowReadingTableau (lam : YoungDiagram) :
    IsStandardTableau (rowReadingTableau lam) := by
  intro k
  rw [onesExp_apply, ← card_filter_lexRank_eq]
  unfold tabContent
  congr 1
  refine filter_congr fun c hc => ?_
  change (if (c.1, c.2) ∈ lam then lexRank lam.cells (c.1, c.2) else 0) = k ↔ _
  rw [if_pos (by simpa using hc)]

/-- An entry of a standard tableau of shape `λ` is less than `|λ|`. -/
theorem entry_lt_card_of_isStandardTableau {lam : YoungDiagram}
    {T : SemistandardYoungTableau lam} (hT : IsStandardTableau T) {c : ℕ × ℕ}
    (hc : c ∈ lam.cells) : T c.1 c.2 < #lam.cells := by
  by_contra h
  have h0 : tabContent T (T c.1 c.2) = 0 := by
    rw [hT, onesExp_apply, if_neg h]
  rw [tabContent, card_eq_zero, filter_eq_empty_iff] at h0
  exact h0 hc rfl

/-- There are finitely many standard tableaux of a given shape. -/
instance instFiniteStandardYoungTableau (lam : YoungDiagram) :
    Finite (StandardYoungTableau lam) := by
  refine Finite.of_injective
    (fun T : StandardYoungTableau lam => fun c : lam.cells =>
      (⟨T.1 c.1.1 c.1.2, entry_lt_card_of_isStandardTableau T.2 c.2⟩ : Fin #lam.cells)) ?_
  intro T T' h
  refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
  by_cases hij : (i, j) ∈ lam
  · simpa using congrFun h ⟨(i, j), hij⟩
  · rw [T.1.zeros hij, T'.1.zeros hij]

/-- `f^λ > 0`: every shape has a standard Young tableau (p. 354). -/
@[enumerative_combinatorics "lem_7_18_p354_numSYT_pos"]
theorem numSYT_pos (lam : YoungDiagram) : 0 < numSYT lam :=
  Nat.card_pos_iff.2
    ⟨⟨⟨rowReadingTableau lam, isStandardTableau_rowReadingTableau lam⟩⟩, inferInstance⟩

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-- If `f_μ(w) = 1` when `ρ(w) = μ` and `0` otherwise, then `ch f_μ = z_μ⁻¹ p_μ` (p. 352). -/
@[enumerative_combinatorics "lem_7_18_p352_charMap_indicator"]
theorem charMap_indicator {n : ℕ} (μ : n.Partition) :
    charMap n (fun w => if w.partition.parts = μ.parts then 1 else 0) =
      (zee μ : ℚ)⁻¹ • psumPartFun ℚ μ := by
  have hp : ∀ w : Equiv.Perm (Fin n),
      ((if w.partition.parts = μ.parts then 1 else 0 : ℚ) • psumPartFun ℚ w.partition) =
        (if w.partition.parts = μ.parts then 1 else 0 : ℚ) • psumPartFun ℚ μ := by
    intro w
    split_ifs with h
    · simp only [psumPartFun, h]
    · simp
  have hz : (zee μ : ℚ) ≠ 0 := by
    simp only [zee, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have : 0 < i := μ.parts_pos (Multiset.mem_toFinset.mp hi)
    positivity
  simp only [charMap, hp, ← Finset.sum_smul, Finset.sum_boole, card_partition_eq_div_zee,
    smul_smul]
  congr 1
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- Frobenius reciprocity for class functions (p. 353): for finite groups `H`, `G`, a
homomorphism `φ : H →* G`, any function `f` on `H` and a class function `g` on `G`,
`⟨ind f, g⟩_G = ⟨f, g ∘ φ⟩_H`. -/
@[enumerative_combinatorics "lem_7_18_p353_frobenius_reciprocity"]
theorem cfInner_indClassFun {H G : Type*} [Group H] [Group G] [Fintype H] [Fintype G]
    [DecidableEq G] (φ : H →* G) (f : H → ℚ) {g : G → ℚ} (hg : g ∈ classFunctions G) :
    cfInner (indClassFun φ f) g = cfInner f (g ∘ φ) := by
  have key : ∑ w : G, (∑ x : G, ∑ h : H, if φ h = x⁻¹ * w * x then f h else 0) * g w =
      ∑ x : G, ∑ h : H, f h * g (φ h) := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    have he : ∀ w : G, φ h = x⁻¹ * w * x ↔ w = x * φ h * x⁻¹ := fun w => by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hg (φ h) x]
  have hG : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc cfInner (indClassFun φ f) g
      = (Fintype.card G : ℚ)⁻¹ * ((Fintype.card H : ℚ)⁻¹ *
          ∑ w : G, (∑ x : G, ∑ h : H, if φ h = x⁻¹ * w * x then f h else 0) * g w) := by
        simp only [cfInner, indClassFun, mul_assoc, ← Finset.mul_sum]
    _ = cfInner f (g ∘ φ) := by
        rw [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cfInner]
        simp only [Function.comp_apply]
        field_simp

/-- Equation (7.85) (p. 353): `ch 1_{𝔖ₙ} = ∑_{λ ⊢ n} z_λ⁻¹ p_λ = h_n`. -/
@[enumerative_combinatorics "lem_7_18_p353_eq7_85"]
theorem charMap_one (n : ℕ) : charMap n (fun _ => 1) = hsymmFun ℚ n := by
  have h1 : (fun _ : Equiv.Perm (Fin n) => (1 : ℚ)) =
      ∑ μ : n.Partition, (1 : ℚ) • fun w : Equiv.Perm (Fin n) =>
        if w.partition.parts = μ.parts then (1 : ℚ) else 0 := by
    funext w
    let ν : n.Partition :=
      ⟨w.partition.parts, w.partition.parts_pos, by simpa using w.partition.parts_sum⟩
    simp only [one_smul, Finset.sum_apply]
    rw [Finset.sum_eq_single ν]
    · simp [ν]
    · exact fun μ _ hμ => if_neg fun h => hμ (Nat.Partition.ext h.symm)
    · simp
  rw [h1, charMap_sum, hsymmFun_eq_sum_psumPartFun]
  simp only [one_smul, charMap_indicator]

end EnumerativeCombinatorics
