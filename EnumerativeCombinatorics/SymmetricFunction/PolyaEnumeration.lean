/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.PPartition.ReverseCompatible
public import EnumerativeCombinatorics.SymmetricFunction.PermCyclePartition

/-!
# Enumeration under group action

The cycle indicator of a set of permutations, the pattern inventory of a permutation group,
Pólya's theorem, Burnside's lemma and the count of inequivalent colorings (Stanley,
*Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), Section 7.24, pp. 390-396).

## Conventions

* `S` is a finite set; a set of permutations of `S` is a `Finset (Equiv.Perm S)` and a
  permutation group is a `Subgroup (Equiv.Perm S)`. The cycle type `ρ(w)` is Mathlib's
  `Equiv.Perm.partition`, fixed points included.
* The colors `c_1, c_2, …` are the natural numbers, the book's color `c_{k+1}` being `k`, so
  that a coloring `f : S → ℕ` has weight `∏ᵢ X i ^ #f⁻¹(i)`, the book's `x^f` with `x_{i+1}`
  written `X i`.
* A permutation group acts on colorings by Mathlib's `arrowAction`, `(w • f)(s) = f(w⁻¹ s)`.
  The book writes `(w · f)(s) = f(w · s)` (p. 392), which is a right action; the two have the
  same orbits, and every statement here depends only on the orbits.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

noncomputable section

attribute [local instance] arrowAction

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### A criterion for membership in `Λⁿ` -/

/-- A series whose coefficients vanish off degree `n` and are invariant under every permutation
of the variables lies in `Λⁿ_R`. -/
theorem mem_symmetricFunctionsDeg_of_coeff {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPowerSeries ℕ R} (hdeg : ∀ d : ℕ →₀ ℕ, d.degree ≠ n → coeff d f = 0)
    (hsymm : ∀ (σ : Equiv.Perm ℕ) (d : ℕ →₀ ℕ), coeff (d.equivMapDomain σ) f = coeff d f) :
    f ∈ symmetricFunctionsDeg R n := by
  refine Submodule.mem_inf.2 ⟨(Subalgebra.mem_toSubmodule _).2 (Algebra.mem_inf.2 ⟨?_, ?_⟩), ?_⟩
  · refine Algebra.mem_iInf.2 fun σ => ?_
    rw [AlgHom.mem_equalizer]
    ext y
    obtain ⟨x, rfl⟩ : ∃ x, x.equivMapDomain σ = y :=
      ⟨y.equivMapDomain σ.symm, by ext; simp⟩
    have h := coeff_embDomain_rename (R := R) σ.toEmbedding f x
    rw [AlgHom.id_apply, hsymm]
    refine Eq.trans ?_ h
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
    rfl
  · exact ⟨n, fun d hd => hdeg d (by omega)⟩
  · rw [homogeneousSeries, LinearMap.mem_eqLocus, LinearMap.id_apply]
    ext d
    rw [coeff_homogeneousComponent]
    split_ifs with h
    · rfl
    · exact hdeg d h

/-! ### Coefficients of products of power sums -/

/-- For `k ≠ 0`, the coefficient of `x^e` in `p_k` is `1` if `e = k • eᵢ` for some `i` and `0`
otherwise. -/
theorem coeff_psumFun_of_ne_zero (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0)
    (e : ℕ →₀ ℕ) [Decidable (∃ j, e = Finsupp.single j k)] :
    coeff e (psumFun R k) = if ∃ j, e = Finsupp.single j k then 1 else 0 := by
  rw [coeff_apply]
  simp only [psumFun, hk, if_false]
  congr 1

/-- The coefficient of `x^d` in `∏ᵢ p_{c(i)}`, all `c(i) ≠ 0`, is the number of maps `g` with
`∑ᵢ c(i) e_{g(i)} = d`. -/
theorem coeff_prod_psumFun_fintype {ι : Type*} [Fintype ι] (R : Type*) [CommRing R]
    (c : ι → ℕ) (hc : ∀ i, c i ≠ 0) (d : ℕ →₀ ℕ) :
    coeff d (∏ i, psumFun R (c i)) =
      (Nat.card {g : ι → ℕ // ∑ i, Finsupp.single (g i) (c i) = d} : R) := by
  classical
  rw [coeff_prod]
  simp_rw [coeff_psumFun_of_ne_zero R (hc _)]
  refine (Finset.sum_congr rfl fun l _ => ?_).trans (Finset.sum_boole
    (fun l : ι →₀ (ℕ →₀ ℕ) => ∀ i, ∃ j, l i = Finsupp.single j (c i)) _) |>.trans ?_
  · rw [Finset.prod_boole]
    simp
  congr 1
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun g => ⟨Finsupp.equivFunOnFinite.symm
    (fun i => Finsupp.single (g.1 i) (c i)), ?_⟩) ⟨?_, ?_⟩)
  · rw [mem_filter, mem_finsuppAntidiag]
    refine ⟨⟨?_, by simp⟩, fun i => ⟨g.1 i, by simp⟩⟩
    simpa using g.2
  · rintro ⟨g, hg⟩ ⟨g', hg'⟩ h
    simp only [Subtype.mk.injEq] at h ⊢
    funext i
    have := DFunLike.congr_fun h i
    simp only [Finsupp.coe_equivFunOnFinite_symm] at this
    exact (Finsupp.single_left_inj (hc i)).1 this
  · rintro ⟨l, hl⟩
    rw [mem_filter, mem_finsuppAntidiag] at hl
    choose g hg using hl.2
    refine ⟨⟨g, ?_⟩, ?_⟩
    · rw [← hl.1.1]
      exact Finset.sum_congr rfl fun i _ => (hg i).symm
    · ext1
      ext1 i
      simp [hg i]

/-! ### Colorings fixed by a permutation -/

section Fixed

/-- The colorings of weight `x^d` fixed by a permutation `w` of `S` are counted by the
coefficient of `x^d` in `p_{ρ(w)}` (proof of Theorem 7.24.4, p. 395). The book states this for
the action of `w` on the `G`-stable set `𝒞_α` of colorings of weight `x^α`; a coloring `f` is
fixed by `w` exactly when `f ∘ w = f`. -/
@[enumerative_combinatorics "lem_7_24_p395_card_fixedBy_coloring"]
theorem natCard_fixed_coloring_eq_coeff_psumPartFun (R : Type*) [CommRing R]
    (w : Equiv.Perm S) (d : ℕ →₀ ℕ) :
    (Nat.card {f : S → ℕ // funContent f = d ∧ ∀ s, f (w s) = f s} : R) =
      coeff d (psumPartFun R w.partition) := by
  have hprod : psumPartFun R w.partition =
      ∏ B : (permCyclePartition w).parts, psumFun R (card B.1) := by
    rw [psumPartFun, parts_partition_eq_map_card_permCyclePartition, Multiset.map_map,
      Finset.prod_coe_sort (permCyclePartition w).parts (fun B => psumFun R (card B))]
    rfl
  rw [hprod, coeff_prod_psumFun_fintype R _
    (fun B => (card_pos.2 ((permCyclePartition w).nonempty_of_mem_parts B.2)).ne')]
  congr 1
  symm
  refine Nat.card_congr (((fixedFunEquivPartsFun w ℕ).subtypeEquiv
    (p := fun g => ∑ B, Finsupp.single (g B) (card B.1) = d)
    (q := fun f => funContent f.1 = d) fun g => ?_).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (fun f : S → ℕ => ∀ s, f (w s) = f s)
      (fun f => funContent f = d)).trans
      (Equiv.subtypeEquivRight fun f => and_comm)))
  simp only [fixedFunEquivPartsFun, Equiv.ofBijective_apply]
  rw [funContent_comp_part_permCyclePartition]

omit [DecidableEq S] in
/-- A coloring of an `n`-element set has content of degree `n`. -/
theorem degree_funContent (f : S → ℕ) : (funContent f).degree = Fintype.card S := by
  simp [funContent, map_sum, Finsupp.degree_single]

omit [DecidableEq S] in
/-- Relabeling the colors by `σ` relabels the content by `σ`. -/
theorem funContent_comp_perm (σ : Equiv.Perm ℕ) (f : S → ℕ) :
    funContent (σ ∘ f) = (funContent f).equivMapDomain σ := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, funContent, funContent,
    ← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
  simp

/-- `p_{ρ(w)} ∈ Λⁿ_R` for a permutation `w` of an `n`-element set. -/
theorem psumPartFun_partition_mem_symmetricFunctionsDeg (R : Type*) [CommRing R]
    (w : Equiv.Perm S) : psumPartFun R w.partition ∈ symmetricFunctionsDeg R (Fintype.card S) := by
  refine mem_symmetricFunctionsDeg_of_coeff (fun d hd => ?_) (fun σ d => ?_)
  · rw [← natCard_fixed_coloring_eq_coeff_psumPartFun]
    have : IsEmpty {f : S → ℕ // funContent f = d ∧ ∀ s, f (w s) = f s} :=
      ⟨fun f => hd (f.2.1 ▸ degree_funContent f.1)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
  · rw [← natCard_fixed_coloring_eq_coeff_psumPartFun,
      ← natCard_fixed_coloring_eq_coeff_psumPartFun]
    congr 1
    refine (Nat.card_congr ((Equiv.arrowCongr (Equiv.refl S) σ).subtypeEquiv fun f => ?_)).symm
    change _ ↔ funContent (σ ∘ f) = _ ∧ ∀ s, σ (f (w s)) = σ (f s)
    rw [funContent_comp_perm]
    refine and_congr ⟨fun h => h ▸ rfl, fun h => ?_⟩
      (forall_congr' fun s => σ.apply_eq_iff_eq.symm)
    exact (Finsupp.equivCongrLeft σ).injective h

end Fixed

/-! ### Cycle indicators (Definition 7.24.1) -/

section CycleIndicator

variable (R : Type*) [CommRing R]

/-- The augmented cycle indicator of a set of permutations of an `n`-element set lies in `Λⁿ`
(p. 391). -/
@[enumerative_combinatorics "lem_7_24_p391_augCycleIndicator_mem"]
theorem augCycleIndicator_mem_symmetricFunctionsDeg (K : Finset (Equiv.Perm S)) :
    augCycleIndicator R K ∈ symmetricFunctionsDeg R (Fintype.card S) :=
  Submodule.sum_mem _ fun w _ => psumPartFun_partition_mem_symmetricFunctionsDeg R w

/-- The cycle indicator of a set of permutations of an `n`-element set lies in `Λⁿ_ℚ`
(p. 391). -/
@[enumerative_combinatorics "lem_7_24_p391_cycleIndicator_mem"]
theorem cycleIndicatorOf_mem_symmetricFunctionsDeg (K : Finset (Equiv.Perm S)) :
    cycleIndicatorOf K ∈ symmetricFunctionsDeg ℚ (Fintype.card S) :=
  Submodule.smul_mem _ _ (augCycleIndicator_mem_symmetricFunctionsDeg ℚ K)

end CycleIndicator

/-! ### Pólya's theorem -/

section PolyaTheorem

omit [DecidableEq S] in
/-- Every color used by a coloring occurs in its content. -/
theorem funContent_apply_pos (f : S → ℕ) (s : S) : 0 < funContent f (f s) := by
  rw [funContent, Finsupp.finsetSum_apply]
  exact lt_of_lt_of_le (by simp) (Finset.single_le_sum
    (f := fun t => Finsupp.single (f t) 1 (f s)) (fun _ _ => Nat.zero_le _) (mem_univ s))

omit [DecidableEq S] in
/-- There are finitely many colorings of a given content. -/
theorem finite_coloring_funContent_eq (d : ℕ →₀ ℕ) : Finite {f : S → ℕ // funContent f = d} :=
  Finite.of_injective (fun f : {f : S → ℕ // funContent f = d} => fun s =>
      (⟨f.1 s, by
        have h := (funContent_apply_pos f.1 s).ne'
        rwa [f.2, ← Finsupp.mem_support_iff] at h⟩ : d.support))
    fun f g h => Subtype.ext (funext fun s => congrArg Subtype.val (congrFun h s))

omit [Fintype S] [DecidableEq S] in
/-- A coloring is fixed by `g` exactly when `f ∘ g = f`. -/
theorem smul_coloring_eq_self_iff {β : Type*} (G : Subgroup (Equiv.Perm S)) (g : G)
    (f : S → β) :
    g • f = f ↔ ∀ s, f ((g : Equiv.Perm S) s) = f s := by
  rw [funext_iff, ← (g : Equiv.Perm S).forall_congr_right]
  refine forall_congr' fun s => ?_
  change f (((g⁻¹ : G) : Equiv.Perm S) _) = _ ↔ _
  simp [eq_comm]

/-- The `G`-stable set of colorings of content `d`. -/
def coloringsOfContent (G : Subgroup (Equiv.Perm S)) (d : ℕ →₀ ℕ) : SubMulAction G (S → ℕ) where
  carrier := {f | funContent f = d}
  smul_mem' g f hf := by
    change funContent (f ∘ ((g⁻¹ : G) : Equiv.Perm S)) = d
    rw [funContent_comp_equiv]
    exact hf

omit [DecidableEq S] in
/-- The colorings of content `d` fixed by `g`. -/
theorem natCard_fixedBy_coloringsOfContent (G : Subgroup (Equiv.Perm S)) (d : ℕ →₀ ℕ) (g : G) :
    Nat.card (MulAction.fixedBy (coloringsOfContent G d) g) =
      Nat.card {f : S → ℕ // funContent f = d ∧ ∀ s, f ((g : Equiv.Perm S) s) = f s} :=
  Nat.card_congr
    { toFun := fun y => ⟨y.1.1, y.1.2,
        (smul_coloring_eq_self_iff G g y.1.1).1 (congrArg Subtype.val y.2)⟩
      invFun := fun f => ⟨⟨f.1, f.2.1⟩, Subtype.ext ((smul_coloring_eq_self_iff G g f.1).2 f.2.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [DecidableEq S] in
/-- The orbits of `G` on the colorings of content `d` are the orbits of `G` on all colorings
that contain a coloring of content `d`. -/
theorem natCard_orbitRel_quotient_coloringsOfContent (G : Subgroup (Equiv.Perm S))
    (d : ℕ →₀ ℕ) :
    Nat.card (MulAction.orbitRel.Quotient G (coloringsOfContent G d)) =
      Nat.card {o : MulAction.orbitRel.Quotient G (S → ℕ) //
        ∃ f : S → ℕ, Quotient.mk _ f = o ∧ funContent f = d} := by
  refine Nat.card_eq_of_bijective (Quotient.lift
    (fun y : coloringsOfContent G d => (⟨Quotient.mk _ y.1, y.1, rfl, y.2⟩ :
      {o : MulAction.orbitRel.Quotient G (S → ℕ) //
        ∃ f : S → ℕ, Quotient.mk _ f = o ∧ funContent f = d}))
    fun a b h => Subtype.ext (Quotient.sound ?_)) ⟨?_, ?_⟩
  · obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
    exact MulAction.orbitRel_apply.2 ⟨g, congrArg Subtype.val hg⟩
  · refine fun a b => Quotient.inductionOn₂ a b fun a b h => Quotient.sound ?_
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact (congrArg Subtype.val h))
    exact MulAction.orbitRel_apply.2 ⟨g, Subtype.ext hg⟩
  · rintro ⟨o, f, rfl, hf⟩
    exact ⟨Quotient.mk _ ⟨f, hf⟩, rfl⟩

open Classical in
/-- **Pólya's theorem** (Theorem 7.24.4, p. 394): for a subgroup `G` of `𝔖_S`, the cycle
indicator `Z_G` equals the pattern inventory `F_G`. -/
@[enumerative_combinatorics "thm_7_24_4"]
theorem cycleIndicatorOf_eq_patternInventory (G : Subgroup (Equiv.Perm S)) :
    cycleIndicatorOf (univ.filter (· ∈ G)) = patternInventory G := by
  ext d
  have : Finite (coloringsOfContent G d) := finite_coloring_funContent_eq d
  let _ : Fintype (coloringsOfContent G d) := Fintype.ofFinite _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (coloringsOfContent G d)
  have hB' : (∑ g : G, (Nat.card (MulAction.fixedBy (coloringsOfContent G d) g) : ℚ)) =
      Nat.card (MulAction.orbitRel.Quotient G (coloringsOfContent G d)) * Nat.card G := by
    simp only [Fintype.card_eq_nat_card] at hB
    exact_mod_cast hB
  have hG : (Nat.card G : ℚ) ≠ 0 := by
    have : Nonempty G := ⟨1⟩
    exact_mod_cast Nat.card_pos.ne'
  have hcard : (#{x | x ∈ G} : ℚ) = Nat.card G := by
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  rw [coeff_apply (patternInventory G) d]
  change _ = ((Nat.card {o : MulAction.orbitRel.Quotient G (S → ℕ) //
    ∃ f : S → ℕ, Quotient.mk _ f = o ∧ funContent f = d}) : ℚ)
  rw [← natCard_orbitRel_quotient_coloringsOfContent, cycleIndicatorOf, augCycleIndicator,
    coeff_smul, map_sum,
    Finset.sum_subtype _ (p := (· ∈ G)) (fun _ => by simp), hcard]
  calc (Nat.card G : ℚ)⁻¹ * ∑ w : {w // w ∈ G}, coeff d (psumPartFun ℚ w.1.partition)
      = (Nat.card G : ℚ)⁻¹ *
          ∑ g : G, (Nat.card (MulAction.fixedBy (coloringsOfContent G d) g) : ℚ) := by
        congr 1
        refine Fintype.sum_equiv (Equiv.refl _) _ _ fun g => ?_
        rw [← natCard_fixed_coloring_eq_coeff_psumPartFun,
          natCard_fixedBy_coloringsOfContent]
        rfl
    _ = _ := by
        rw [hB']
        field_simp

/-- The colorings of `S` with `m` colors fixed by `w` number `m^{c(w)}`. -/
theorem natCard_fixed_fin_eq_pow_numCycles (w : Equiv.Perm S) (m : ℕ) :
    Nat.card {f : S → Fin m // ∀ s, f (w s) = f s} = m ^ numCycles w := by
  rw [← Nat.card_congr (fixedFunEquivPartsFun w (Fin m)), Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.card_eq_finsetCard, numCycles,
    parts_partition_eq_map_card_permCyclePartition, Multiset.card_map, card_val]

end PolyaTheorem

omit [DecidableEq S] in
/-- The pattern inventory of a permutation group of an `n`-element set lies in `Λⁿ_ℚ`
(p. 392). -/
@[enumerative_combinatorics "lem_7_24_p392_patternInventory_mem"]
theorem patternInventory_mem_symmetricFunctionsDeg (G : Subgroup (Equiv.Perm S)) :
    patternInventory G ∈ symmetricFunctionsDeg ℚ (Fintype.card S) := by
  classical
  rw [← cycleIndicatorOf_eq_patternInventory]
  exact cycleIndicatorOf_mem_symmetricFunctionsDeg _

/-! ### Burnside's lemma and Corollary 7.24.6 (pp. 394-395) -/

/-- **Burnside's lemma** (Lemma 7.24.5, p. 394): for a group `G` of permutations of a finite
set `Y`, the number of orbits is the average number of fixed points,
`#(Y/G) = (1/#G) ∑_{w ∈ G} #Fix(w)`. -/
@[enumerative_combinatorics "lem_7_24_5"]
theorem card_orbitRel_quotient_eq_inv_card_mul_sum_card_fixedBy {Y : Type*}
    (G : Subgroup (Equiv.Perm Y)) [Fintype G]
    [Fintype (MulAction.orbitRel.Quotient G Y)] [∀ w : G, Fintype (MulAction.fixedBy Y w)] :
    (Fintype.card (MulAction.orbitRel.Quotient G Y) : ℚ) =
      (Fintype.card G : ℚ)⁻¹ * ∑ w : G, (Fintype.card (MulAction.fixedBy Y w) : ℚ) := by
  rw [eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast Fintype.card_ne_zero), mul_comm]
  exact_mod_cast (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G Y).symm

/-- Burnside's lemma for an arbitrary action of a finite group `G` on a finite set `Y`, not
necessarily faithful: `#(Y/G) = (1/#G) ∑_{w ∈ G} #Fix(w)` (used in the proofs of
Theorem 7.24.4 and Corollary 7.24.6, p. 395). -/
@[enumerative_combinatorics "lem_7_24_p395_burnside_action"]
theorem card_orbitRel_quotient_eq_inv_card_mul_sum_card_fixedBy_of_mulAction
    {G Y : Type*} [Group G] [MulAction G Y] [Fintype G]
    [Fintype (MulAction.orbitRel.Quotient G Y)] [∀ w : G, Fintype (MulAction.fixedBy Y w)] :
    (Fintype.card (MulAction.orbitRel.Quotient G Y) : ℚ) =
      (Fintype.card G : ℚ)⁻¹ * ∑ w : G, (Fintype.card (MulAction.fixedBy Y w) : ℚ) := by
  rw [eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast Fintype.card_ne_zero), mul_comm]
  exact_mod_cast (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G Y).symm

open Classical in
/-- The number `N_G(m)` of inequivalent colorings of `S` with `m` colors is
`(1/#G) ∑_{w ∈ G} m^{c(w)}`, `c(w)` the number of cycles of `w`, fixed points included
(Corollary 7.24.6, p. 395). -/
@[enumerative_combinatorics "cor_7_24_6"]
theorem card_orbitRel_quotient_fin_eq (G : Subgroup (Equiv.Perm S)) (m : ℕ) :
    (Nat.card (@MulAction.orbitRel.Quotient G (S → Fin m) _ arrowAction) : ℚ) =
      (Fintype.card G : ℚ)⁻¹ * ∑ w : G, (m : ℚ) ^ numCycles (w : Equiv.Perm S) := by
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (S → Fin m)
  simp only [Fintype.card_eq_nat_card] at hB ⊢
  have hG : (Nat.card G : ℚ) ≠ 0 := by
    have : Nonempty G := ⟨1⟩
    exact_mod_cast Nat.card_pos.ne'
  have hfix : ∀ g : G, Nat.card (MulAction.fixedBy (S → Fin m) g) =
      m ^ numCycles (g : Equiv.Perm S) := fun g => by
    rw [← natCard_fixed_fin_eq_pow_numCycles]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f => smul_coloring_eq_self_iff G g f)
  simp only [hfix] at hB
  rw [eq_inv_mul_iff_mul_eq₀ hG, mul_comm]
  exact_mod_cast hB.symm

end

end EnumerativeCombinatorics
