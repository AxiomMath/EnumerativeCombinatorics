/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.HyperplaneArrangement.CharPoly

/-!
# Equations, deletion and restriction of an arrangement (Section 3.11)

Equations of the hyperplanes of an arrangement over a field, the rank and lineality space of its
deletion and restriction to a hyperplane, coloops, and the characteristic polynomial of an
arrangement in general position (Proposition 3.11.8(a)), from Stanley, *Enumerative
Combinatorics* Vol. 1, pp. 321-328.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Module Polynomial Finset Pointwise

/-! ### Equations of hyperplanes (p. 321) -/

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Direction of a hyperplane given by an equation**: if a nonempty flat `H` is the set of
points of the flat `E` where the functional `φ` takes the value `a`, then the direction of `H` is
the kernel of `φ` on the direction of `E`. -/
@[enumerative_combinatorics "lem_3_11_p325_direction_eq"]
theorem direction_eq_inf_ker {E H : AffineSubspace K V} {φ : Module.Dual K V} {a : K}
    (hH : (H : Set V) = (E : Set V) ∩ {x | φ x = a}) (hne : (H : Set V).Nonempty) :
    H.direction = E.direction ⊓ LinearMap.ker φ := by
  obtain ⟨p, hp⟩ := hne
  have hp' : p ∈ E ∧ φ p = a := (Set.ext_iff.1 hH p).1 hp
  ext v
  rw [Submodule.mem_inf, LinearMap.mem_ker, ← AffineSubspace.vadd_mem_iff_mem_direction v hp,
    ← AffineSubspace.vadd_mem_iff_mem_direction v hp'.1]
  have h := Set.ext_iff.1 hH (v +ᵥ p)
  simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  rw [h, vadd_eq_add, map_add, hp'.2]
  simp

end Field

namespace Arrangement

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (A : Arrangement K V)

/-- **Equations of the hyperplanes** (p. 321): every hyperplane `H` of `A` is the set of points of
the ambient flat where a linear functional `φ` of `V`, not identically zero on the direction of
the ambient flat, takes a value `a`. -/
@[enumerative_combinatorics "lem_3_11_p325_hyperplane_equation"]
theorem exists_dual_eq_inter {H : AffineSubspace K V} (hH : H ∈ A.hyperplanes) :
    ∃ φ : Module.Dual K V, ∃ a : K, (∃ v ∈ A.ambient.direction, φ v ≠ 0) ∧
      (H : Set V) = (A.ambient : Set V) ∩ {x | φ x = a} := by
  obtain ⟨p, hp⟩ := A.nonempty_hyp H hH
  have hle := A.le_ambient H hH
  have hdle : H.direction ≤ A.ambient.direction := AffineSubspace.direction_le hle
  have hfin := A.finrank_hyp H hH
  have hlt : H.direction < A.ambient.direction :=
    lt_of_le_of_ne hdle fun h => by rw [h] at hfin; omega
  obtain ⟨v, hvE, hvH⟩ := SetLike.exists_of_lt hlt
  obtain ⟨φ, hφv, hφH⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvH inferInstance
  have hker : H.direction ≤ LinearMap.ker φ := fun w hw => by
    have hmem : φ w ∈ Submodule.map φ H.direction := Submodule.mem_map_of_mem hw
    rw [hφH] at hmem
    simpa using hmem
  have hdir : H.direction = A.ambient.direction ⊓ LinearMap.ker φ := by
    apply Submodule.eq_of_le_of_finrank_eq (le_inf hdle hker)
    have h1 := Submodule.finrank_mono (le_inf hdle hker)
    have h2 : A.ambient.direction ⊓ LinearMap.ker φ < A.ambient.direction :=
      lt_of_le_of_ne inf_le_left fun h => hφv <| by
        have hv : v ∈ A.ambient.direction ⊓ LinearMap.ker φ := by rw [h]; exact hvE
        exact hv.2
    have h3 := Submodule.finrank_lt_finrank_of_lt h2
    omega
  refine ⟨φ, φ p, ⟨v, hvE, hφv⟩, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp,
    ← AffineSubspace.vsub_right_mem_direction_iff_mem (hle hp), hdir, Submodule.mem_inf,
    LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]

/-- **Comparable hyperplanes are equal**: if a hyperplane of `A` is contained in another, they are
equal. -/
@[enumerative_combinatorics "lem_3_11_p326_hyperplane_le"]
theorem eq_of_le_of_mem {H H' : AffineSubspace K V} (hH : H ∈ A.hyperplanes)
    (hH' : H' ∈ A.hyperplanes) (hle : H ≤ H') : H = H' := by
  obtain ⟨p, hp⟩ := A.nonempty_hyp H hH
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨p, hp, hle hp⟩
  refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
  have h1 := A.finrank_hyp H hH
  have h2 := A.finrank_hyp H' hH'
  omega

omit [FiniteDimensional K V] in
/-- A point lies in the infimum of a finite set of affine subspaces iff it lies in each of them. -/
theorem rgRank_mem_finsetInf {B : Finset (AffineSubspace K V)} {x : V} :
    x ∈ B.inf id ↔ ∀ H ∈ B, x ∈ H := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B ha ih => simp [Finset.inf_insert, AffineSubspace.mem_inf_iff, ih]

omit [FiniteDimensional K V] in
/-- A point lies in the meet `A.meet B` iff it lies in the ambient space and in every hyperplane of
`B`. -/
theorem rgRank_mem_meet {B : Finset (AffineSubspace K V)} {x : V} :
    x ∈ A.meet B ↔ x ∈ A.ambient ∧ ∀ H ∈ B, x ∈ H := by
  rw [meet, AffineSubspace.mem_inf_iff, rgRank_mem_finsetInf]

omit [FiniteDimensional K V] in
/-- A vector lies in the lineality space of `A` iff it lies in the direction of the ambient space
and in the direction of every hyperplane of `A`. -/
theorem rgRank_mem_lineality {v : V} :
    v ∈ A.lineality ↔ v ∈ A.ambient.direction ∧ ∀ H ∈ A.hyperplanes, v ∈ H.direction := by
  rw [lineality, Submodule.mem_inf, Submodule.mem_finsetInf]

omit [FiniteDimensional K V] in
/-- The flats of `A` are exactly the meets of central subsets of its hyperplanes. -/
theorem rgRank_mem_flats {t : AffineSubspace K V} :
    t ∈ A.flats ↔ ∃ B ⊆ A.hyperplanes, A.IsCentralSubset B ∧ A.meet B = t := by
  classical
  simp [flats, and_assoc]

omit [FiniteDimensional K V] in
/-- Deleting a hyperplane does not change the ambient space. -/
theorem rgRank_deletion_ambient (H₀ : AffineSubspace K V) :
    (A.deletion H₀).ambient = A.ambient := rfl

omit [FiniteDimensional K V] in
/-- The hyperplanes of `A.deletion H₀` are the hyperplanes of `A` other than `H₀`. -/
theorem rgRank_mem_deletion_hyperplanes {H₀ H : AffineSubspace K V} :
    H ∈ (A.deletion H₀).hyperplanes ↔ H ≠ H₀ ∧ H ∈ A.hyperplanes := by
  classical
  simp [deletion, sub]

/-- The ambient space of the restriction of `A` to `t` is `t`. -/
theorem rgRank_restrict_ambient {t : AffineSubspace K V} (ht : (t : Set V).Nonempty)
    (htA : t ≤ A.ambient) : (A.restrict t ht htA).ambient = t := rfl

/-- The hyperplanes of the restriction of `A` to `t` are the nonempty intersections `t ⊓ H` with
`H` a hyperplane of `A` not containing `t`. -/
theorem rgRank_mem_restrict_hyperplanes {t : AffineSubspace K V} (ht : (t : Set V).Nonempty)
    (htA : t ≤ A.ambient) {G : AffineSubspace K V} :
    G ∈ (A.restrict t ht htA).hyperplanes ↔
      (∃ H ∈ A.hyperplanes, ¬ t ≤ H ∧ t ⊓ H = G) ∧ (G : Set V).Nonempty := by
  classical
  simp [restrict, and_assoc]

/-- A line of the ambient flat transversal to a hyperplane `H₀` meets `H₀`. -/
theorem rgRank_exists_smul_vadd_mem {H₀ : AffineSubspace K V} (h : H₀ ∈ A.hyperplanes) {v : V}
    (hvE : v ∈ A.ambient.direction) (hv : v ∉ H₀.direction) {x : V} (hx : x ∈ A.ambient) :
    ∃ c : K, c • v +ᵥ x ∈ H₀ := by
  have hsup : H₀.direction ⊔ K ∙ v = A.ambient.direction := by
    have hle : H₀.direction ⊔ K ∙ v ≤ A.ambient.direction :=
      sup_le (AffineSubspace.direction_le (A.le_ambient H₀ h))
        ((Submodule.span_singleton_le_iff_mem _ _).2 hvE)
    have hlt : H₀.direction < H₀.direction ⊔ K ∙ v := by
      refine lt_of_le_of_ne le_sup_left fun he => hv ?_
      rw [he]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := A.finrank_hyp H₀ h
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  obtain ⟨p, hp⟩ := A.nonempty_hyp H₀ h
  have hxp : x -ᵥ p ∈ H₀.direction ⊔ K ∙ v := by
    rw [hsup]
    exact AffineSubspace.vsub_mem_direction hx (A.le_ambient H₀ h hp)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hxp
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨-c, ?_⟩
  have : (-c) • v +ᵥ x = y +ᵥ p := by
    rw [vadd_eq_add, vadd_eq_add, neg_smul]
    rw [vsub_eq_sub] at hyz
    calc -(c • v) + x = (x - p - c • v) + p := by abel
      _ = y + p := by rw [← hyz]; abel
  rw [this]
  exact AffineSubspace.vadd_mem_of_mem_direction hy hp

/-- A hyperplane of `A` disjoint from the hyperplane `H₀` has the same direction. -/
theorem rgRank_direction_eq_of_not_nonempty {H₀ H : AffineSubspace K V}
    (h : H₀ ∈ A.hyperplanes) (hH : H ∈ A.hyperplanes)
    (hne : ¬ ((H₀ ⊓ H : AffineSubspace K V) : Set V).Nonempty) : H.direction = H₀.direction := by
  by_contra hd
  have hnle : ¬ H.direction ≤ H₀.direction := fun hle =>
    hd (Submodule.eq_of_le_of_finrank_le hle (by
      have h1 := A.finrank_hyp H hH
      have h2 := A.finrank_hyp H₀ h
      omega))
  obtain ⟨v, hvH, hv⟩ := Set.not_subset.1 hnle
  obtain ⟨x, hx⟩ := A.nonempty_hyp H hH
  obtain ⟨c, hc⟩ := A.rgRank_exists_smul_vadd_mem h
    (AffineSubspace.direction_le (A.le_ambient H hH) hvH) hv (A.le_ambient H hH hx)
  exact hne ⟨c • v +ᵥ x, (AffineSubspace.mem_inf_iff _ _ _).2
    ⟨hc, AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ c hvH) hx⟩⟩

/-- **Lineality space of the restriction** (proof of the Note after Lemma 3.11.6, p. 326): for a
triple `(A, A', A'')` with distinguished hyperplane `H₀`, the lineality spaces of `A''` and `A`
are equal. -/
@[enumerative_combinatorics "lem_3_11_p326_lineality_restrict"]
theorem lineality_restrict {H₀ : AffineSubspace K V} (h : H₀ ∈ A.hyperplanes) :
    (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).lineality = A.lineality := by
  ext v
  rw [rgRank_mem_lineality, rgRank_mem_lineality, rgRank_restrict_ambient]
  constructor
  · rintro ⟨hv0, hG⟩
    refine ⟨AffineSubspace.direction_le (A.le_ambient H₀ h) hv0, fun H hH => ?_⟩
    by_cases hle : H₀ ≤ H
    · exact A.eq_of_le_of_mem h hH hle ▸ hv0
    by_cases hne : ((H₀ ⊓ H : AffineSubspace K V) : Set V).Nonempty
    · have hmem := hG (H₀ ⊓ H) ((A.rgRank_mem_restrict_hyperplanes _ _).2 ⟨⟨H, hH, hle, rfl⟩, hne⟩)
      exact AffineSubspace.direction_le inf_le_right hmem
    · rw [A.rgRank_direction_eq_of_not_nonempty h hH hne]
      exact hv0
  · rintro ⟨-, hH⟩
    refine ⟨hH H₀ h, fun G hG => ?_⟩
    obtain ⟨⟨H, hHA, -, rfl⟩, ⟨p, hp⟩⟩ := (A.rgRank_mem_restrict_hyperplanes _ _).1 hG
    rw [AffineSubspace.direction_inf_of_mem_inf hp]
    exact Submodule.mem_inf.2 ⟨hH H₀ h, hH H hHA⟩

/-- **Note after Lemma 3.11.6** (p. 326): for a triple `(A, A', A'')` with distinguished
hyperplane `H₀`, `rank(A'') = rank(A) − 1`. (The book states it when `rank(A) = rank(A')`; it
holds for every triple.) -/
@[enumerative_combinatorics "lem_3_11_p326_rank_restriction"]
theorem rank_restrict_eq_rank_sub_one {H₀ : AffineSubspace K V} (h : H₀ ∈ A.hyperplanes) :
    (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).rank = A.rank - 1 := by
  have h1 : finrank K H₀.direction + 1 = A.dim := A.finrank_hyp H₀ h
  have h2 : finrank K A.lineality ≤ finrank K H₀.direction :=
    Submodule.finrank_mono fun v hv => ((A.rgRank_mem_lineality).1 hv).2 H₀ h
  change finrank K H₀.direction - finrank K (A.restrict H₀ _ _).lineality =
    A.dim - finrank K A.lineality - 1
  rw [A.lineality_restrict h]
  omega

omit [FiniteDimensional K V] in
/-- For `H₀ ∈ A`, the lineality space of `A` is that of the deletion `A'` cut by `H₀`. -/
theorem rgRank_lineality_eq_deletion_inf {H₀ : AffineSubspace K V} (h : H₀ ∈ A.hyperplanes) :
    A.lineality = (A.deletion H₀).lineality ⊓ H₀.direction := by
  ext v
  simp only [Submodule.mem_inf, rgRank_mem_lineality, rgRank_deletion_ambient,
    rgRank_mem_deletion_hyperplanes]
  constructor
  · rintro ⟨hE, hH⟩
    exact ⟨⟨hE, fun H hH' => hH H hH'.2⟩, hH H₀ h⟩
  · rintro ⟨⟨hE, hH⟩, h0⟩
    refine ⟨hE, fun H hH' => ?_⟩
    by_cases he : H = H₀
    · exact he ▸ h0
    · exact hH H ⟨he, hH'⟩

omit [FiniteDimensional K V] in
/-- For `H₀ ∉ A`, the deletion `A'` has the lineality space of `A`. -/
theorem rgRank_lineality_deletion_of_notMem {H₀ : AffineSubspace K V} (h : H₀ ∉ A.hyperplanes) :
    (A.deletion H₀).lineality = A.lineality := by
  ext v
  simp only [rgRank_mem_lineality, rgRank_deletion_ambient, rgRank_mem_deletion_hyperplanes]
  refine and_congr_right fun _ => forall_congr' fun H => ?_
  exact ⟨fun hH hHA => hH ⟨fun he => h (he ▸ hHA), hHA⟩, fun hH hHA => hH hHA.2⟩

/-- **Lemma 3.11.6** (p. 326, the two cases): for a triple `(A, A', A'')` with distinguished
hyperplane `H₀`, either `rank(A) = rank(A')` or `rank(A) = rank(A') + 1`. -/
@[enumerative_combinatorics "lem_3_11_p326_rank_deletion"]
theorem rank_eq_or_eq_rank_deletion_add_one (H₀ : AffineSubspace K V) :
    A.rank = (A.deletion H₀).rank ∨ A.rank = (A.deletion H₀).rank + 1 := by
  by_cases h : H₀ ∈ A.hyperplanes
  · have hL'E : (A.deletion H₀).lineality ≤ A.ambient.direction := fun v hv =>
      ((A.deletion H₀).rgRank_mem_lineality.1 hv).1
    have h1 : finrank K H₀.direction + 1 = A.dim := A.finrank_hyp H₀ h
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (A.deletion H₀).lineality H₀.direction
    have h3 : finrank K ((A.deletion H₀).lineality ⊔ H₀.direction : Submodule K V) ≤ A.dim :=
      Submodule.finrank_mono (sup_le hL'E (AffineSubspace.direction_le (A.le_ambient H₀ h)))
    have h4 : finrank K (A.deletion H₀).lineality ≤ A.dim := Submodule.finrank_mono hL'E
    have h5 := Submodule.finrank_mono
      (inf_le_left : (A.deletion H₀).lineality ⊓ H₀.direction ≤ (A.deletion H₀).lineality)
    change A.dim - finrank K A.lineality = A.dim - finrank K (A.deletion H₀).lineality ∨
      A.dim - finrank K A.lineality = A.dim - finrank K (A.deletion H₀).lineality + 1
    rw [A.rgRank_lineality_eq_deletion_inf h]
    omega
  · left
    change A.dim - finrank K A.lineality = A.dim - finrank K (A.deletion H₀).lineality
    rw [A.rgRank_lineality_deletion_of_notMem h]

omit [FiniteDimensional K V] in
/-- If `rank(A) = rank(A') + 1`, some direction of the ambient flat lies in the direction of every
hyperplane other than `H₀`, but not in that of `H₀`. -/
theorem rgRank_exists_coloop_vector {H₀ : AffineSubspace K V} (h : H₀ ∈ A.hyperplanes)
    (hrank : A.rank = (A.deletion H₀).rank + 1) :
    ∃ v, v ∈ A.ambient.direction ∧ (∀ H ∈ A.hyperplanes, H ≠ H₀ → v ∈ H.direction) ∧
      v ∉ H₀.direction := by
  by_contra hcon
  push Not at hcon
  have hle : (A.deletion H₀).lineality ≤ H₀.direction := by
    intro v hv
    rw [rgRank_mem_lineality, rgRank_deletion_ambient] at hv
    exact hcon v hv.1 fun H hH hne =>
      hv.2 H ((A.rgRank_mem_deletion_hyperplanes).2 ⟨hne, hH⟩)
  have hlin : A.lineality = (A.deletion H₀).lineality := by
    rw [A.rgRank_lineality_eq_deletion_inf h, inf_eq_left.2 hle]
  have : A.rank = (A.deletion H₀).rank := by
    change A.dim - finrank K A.lineality = A.dim - finrank K (A.deletion H₀).lineality
    rw [hlin]
  omega

omit [FiniteDimensional K V] in
/-- The intersection of a set of hyperplanes all containing the direction `v` is invariant under
translation by multiples of `v`. -/
theorem rgRank_smul_vadd_mem_meet {v : V} (hvE : v ∈ A.ambient.direction)
    {B : Finset (AffineSubspace K V)} (hB : ∀ H ∈ B, v ∈ H.direction) {x : V}
    (hx : x ∈ A.meet B) (c : K) : c • v +ᵥ x ∈ A.meet B := by
  rw [rgRank_mem_meet] at hx ⊢
  exact ⟨AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ c hvE) hx.1,
    fun H hH => AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ c (hB H hH))
      (hx.2 H hH)⟩

/-- The intersection in `A^{H₀}` of the sets `H₀ ∩ H`, `H ∈ B`, is `H₀ ∩ ⋂ B`. -/
theorem rgRank_restrict_meet_image {H₀ : AffineSubspace K V} (h : H₀ ∈ A.hyperplanes)
    (B : Finset (AffineSubspace K V)) [DecidableEq (AffineSubspace K V)] :
    (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).meet (B.image (H₀ ⊓ ·)) =
      H₀ ⊓ A.meet B := by
  ext x
  rw [rgRank_mem_meet, rgRank_restrict_ambient, AffineSubspace.mem_inf_iff, rgRank_mem_meet]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    AffineSubspace.mem_inf_iff]
  constructor
  · rintro ⟨hx0, hx⟩
    exact ⟨hx0, A.le_ambient H₀ h hx0, fun H hH => (hx H hH).2⟩
  · rintro ⟨hx0, -, hx⟩
    exact ⟨hx0, fun H hH => ⟨hx0, hx H hH⟩⟩

/-- **Proof of Theorem 3.11.7** (p. 327, the first "[why?]"): for a triple `(A, A', A'')` with
distinguished hyperplane `H₀` and `rank(A) = rank(A') + 1`, the posets `L(A')` and `L(A'')` are
isomorphic. -/
@[enumerative_combinatorics "lem_3_11_p327_coloop_iso"]
theorem nonempty_orderIso_L_deletion_restrict {H₀ : AffineSubspace K V} (h : H₀ ∈ A.hyperplanes)
    (hrank : A.rank = (A.deletion H₀).rank + 1) :
    Nonempty ((A.deletion H₀).L ≃o
      (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).L) := by
  classical
  obtain ⟨v, hvE, hvH, hv0⟩ := A.rgRank_exists_coloop_vector h hrank
  set A'' := A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)
  -- properties of the flats of `A'`
  have hflat : ∀ t ∈ (A.deletion H₀).flats, t ≤ A.ambient ∧ (t : Set V).Nonempty ∧
      ∃ B ⊆ A.hyperplanes.erase H₀, A.meet B = t ∧ ∀ x ∈ t, ∀ c : K, c • v +ᵥ x ∈ t := by
    intro t ht
    obtain ⟨B, hB, hBc, rfl⟩ := (A.deletion H₀).rgRank_mem_flats.1 ht
    have hB' : B ⊆ A.hyperplanes.erase H₀ := fun H hH => by
      obtain ⟨hne, hHA⟩ := (A.rgRank_mem_deletion_hyperplanes).1 (hB hH)
      exact Finset.mem_erase.2 ⟨hne, hHA⟩
    refine ⟨fun x hx => ((A.rgRank_mem_meet).1 hx).1, hBc, B, hB', rfl, fun x hx c => ?_⟩
    exact A.rgRank_smul_vadd_mem_meet hvE (fun H hH => hvH H (Finset.mem_erase.1 (hB' hH)).2
      (Finset.mem_erase.1 (hB' hH)).1) hx c
  -- every flat of `A'` meets `H₀`
  have hmeet : ∀ t ∈ (A.deletion H₀).flats, ∀ x ∈ t, ∃ c : K, c • v +ᵥ x ∈ H₀ ⊓ t := by
    intro t ht x hx
    obtain ⟨htE, -, -, -, -, hinv⟩ := hflat t ht
    obtain ⟨c, hc⟩ := A.rgRank_exists_smul_vadd_mem h hvE hv0 (htE hx)
    exact ⟨c, (AffineSubspace.mem_inf_iff _ _ _).2 ⟨hc, hinv x hx c⟩⟩
  have hmap : ∀ t : (A.deletion H₀).L, H₀ ⊓ OrderDual.ofDual t.1 ∈ A''.flats := by
    intro t
    obtain ⟨-, ⟨x, hx⟩, B, hB, hBt, -⟩ := hflat _ t.2
    refine A''.rgRank_mem_flats.2 ⟨B.image (H₀ ⊓ ·), ?_, ?_, ?_⟩
    · intro G hG
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.1 hG
      obtain ⟨hne, hHA⟩ := Finset.mem_erase.1 (hB hH)
      refine (A.rgRank_mem_restrict_hyperplanes _ _).2 ⟨⟨H, hHA, fun hle => hne ?_, rfl⟩, ?_⟩
      · exact (A.eq_of_le_of_mem h hHA hle).symm
      · obtain ⟨y, hy⟩ := A.nonempty_hyp H hHA
        obtain ⟨c, hc⟩ := A.rgRank_exists_smul_vadd_mem h hvE hv0 (A.le_ambient H hHA hy)
        exact ⟨c • v +ᵥ y, (AffineSubspace.mem_inf_iff _ _ _).2
          ⟨hc, AffineSubspace.vadd_mem_of_mem_direction
            (Submodule.smul_mem _ c (hvH H hHA hne)) hy⟩⟩
    · obtain ⟨c, hc⟩ := hmeet _ t.2 x hx
      refine ⟨c • v +ᵥ x, ?_⟩
      rw [A.rgRank_restrict_meet_image h, hBt]
      exact hc
    · rw [A.rgRank_restrict_meet_image h, hBt]
  let Φ : (A.deletion H₀).L → A''.L := fun t => ⟨OrderDual.toDual (H₀ ⊓ OrderDual.ofDual t.1),
    hmap t⟩
  have hΦ : ∀ a b, Φ a ≤ Φ b ↔ a ≤ b := by
    intro a b
    change H₀ ⊓ OrderDual.ofDual b.1 ≤ H₀ ⊓ OrderDual.ofDual a.1 ↔
      OrderDual.ofDual b.1 ≤ OrderDual.ofDual a.1
    refine ⟨fun hle x hx => ?_, fun hle => inf_le_inf_left _ hle⟩
    obtain ⟨c, hc⟩ := hmeet _ b.2 x hx
    have hy := (AffineSubspace.mem_inf_iff _ _ _).1 (hle hc) |>.2
    obtain ⟨-, -, -, -, -, hinv⟩ := hflat _ a.2
    have := hinv _ hy (-c)
    rwa [vadd_vadd, neg_smul, neg_add_cancel, zero_vadd] at this
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff Φ hΦ) fun s => ?_⟩
  obtain ⟨B'', hB'', hc, hs⟩ := A''.rgRank_mem_flats.1 s.2
  set B := (A.hyperplanes.erase H₀).filter fun H => H₀ ⊓ H ∈ B''
  have hkey : H₀ ⊓ A.meet B = A''.meet B'' := by
    ext x
    rw [AffineSubspace.mem_inf_iff, A.rgRank_mem_meet, A''.rgRank_mem_meet,
      A.rgRank_restrict_ambient]
    constructor
    · rintro ⟨hx0, -, hxB⟩
      refine ⟨hx0, fun G hG => ?_⟩
      obtain ⟨⟨H, hHA, hle, rfl⟩, -⟩ := (A.rgRank_mem_restrict_hyperplanes _ _).1 (hB'' hG)
      have hne : H ≠ H₀ := fun he => hle (he ▸ le_rfl)
      exact (AffineSubspace.mem_inf_iff _ _ _).2
        ⟨hx0, hxB H (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hHA⟩, hG⟩)⟩
    · rintro ⟨hx0, hxG⟩
      refine ⟨hx0, A.le_ambient H₀ h hx0, fun H hH => ?_⟩
      exact ((AffineSubspace.mem_inf_iff _ _ _).1 (hxG _ (Finset.mem_filter.1 hH).2)).2
  have hBflat : A.meet B ∈ (A.deletion H₀).flats := by
    refine (A.deletion H₀).rgRank_mem_flats.2 ⟨B, fun H hH => ?_, ?_, rfl⟩
    · obtain ⟨hH', -⟩ := Finset.mem_filter.1 hH
      exact (A.rgRank_mem_deletion_hyperplanes).2 (Finset.mem_erase.1 hH')
    · obtain ⟨x, hx⟩ := hc
      rw [← hkey] at hx
      exact ⟨x, ((AffineSubspace.mem_inf_iff _ _ _).1 hx).2⟩
  refine ⟨⟨OrderDual.toDual (A.meet B), hBflat⟩, Subtype.ext ?_⟩
  change OrderDual.toDual (H₀ ⊓ A.meet B) = s.1
  rw [hkey, hs]
  rfl

/-- **Proof of Theorem 3.11.7** (p. 327): for a triple `(A, A', A'')` with distinguished
hyperplane `H₀` and `rank(A) = rank(A') + 1`, `χ_A(1) = 0`. -/
@[enumerative_combinatorics "lem_3_11_p327_coloop_chi_one"]
theorem charPoly_eval_one_eq_zero {H₀ : AffineSubspace K V} (h : H₀ ∈ A.hyperplanes)
    (hrank : A.rank = (A.deletion H₀).rank + 1) :
    A.charPoly.eval 1 = 0 := by
  classical
  obtain ⟨v, hvE, hvH, hv0⟩ := A.rgRank_exists_coloop_vector h hrank
  have hmono : ∀ {B D : Finset (AffineSubspace K V)}, B ⊆ D → A.IsCentralSubset D →
      A.IsCentralSubset B := by
    rintro B D hBD ⟨x, hx⟩
    rw [SetLike.mem_coe, rgRank_mem_meet] at hx
    exact ⟨x, (A.rgRank_mem_meet).2 ⟨hx.1, fun H hH => hx.2 H (hBD hH)⟩⟩
  have hins : ∀ {B : Finset (AffineSubspace K V)}, B ⊆ A.hyperplanes → H₀ ∉ B →
      A.IsCentralSubset B → A.IsCentralSubset (insert H₀ B) := by
    rintro B hB hH₀B ⟨x, hx⟩
    have hBv : ∀ H ∈ B, v ∈ H.direction := fun H hH =>
      hvH H (hB hH) fun he => hH₀B (he ▸ hH)
    obtain ⟨c, hc⟩ := A.rgRank_exists_smul_vadd_mem h hvE hv0 ((A.rgRank_mem_meet).1 hx).1
    have hy := (A.rgRank_mem_meet).1 (A.rgRank_smul_vadd_mem_meet hvE hBv hx c)
    exact ⟨c • v +ᵥ x, (A.rgRank_mem_meet).2 ⟨hy.1, Finset.forall_mem_insert _ _ _ |>.2 ⟨hc, hy.2⟩⟩⟩
  rw [charPoly_eq_sum_central]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  refine Finset.sum_involution (fun B _ => if H₀ ∈ B then B.erase H₀ else insert H₀ B)
    ?_ ?_ ?_ ?_
  · intro B _
    split_ifs with hB
    · obtain ⟨k, hk⟩ : ∃ k, #B = k + 1 := ⟨#B - 1, by
        have := Finset.card_pos.2 ⟨H₀, hB⟩; omega⟩
      rw [Finset.card_erase_of_mem hB, hk, Nat.add_sub_cancel, pow_succ]
      ring
    · rw [Finset.card_insert_of_notMem hB, pow_succ]
      ring
  · intro B _ _
    split_ifs with hB
    · exact fun he => Finset.notMem_erase H₀ B (he.symm ▸ hB)
    · exact fun he => hB (he ▸ Finset.mem_insert_self H₀ B)
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
    split_ifs with hH₀
    · exact ⟨(Finset.erase_subset _ _).trans hB.1, hmono (Finset.erase_subset _ _) hB.2⟩
    · exact ⟨Finset.insert_subset h hB.1, hins hB.1 hH₀ hB.2⟩
  · intro B _
    split_ifs with hB hB' hB'
    · exact absurd hB' (Finset.notMem_erase H₀ B)
    · exact Finset.insert_erase hB
    · exact Finset.erase_insert hB
    · exact absurd (Finset.mem_insert_self H₀ B) hB'

/-- **Proposition 3.11.8** (p. 327): if `A` is an `n`-dimensional arrangement of `m` hyperplanes
in general position, then
`χ_A(x) = xⁿ − m xⁿ⁻¹ + (m choose 2) xⁿ⁻² − ⋯ + (−1)ⁿ (m choose n)`. (Stated over any field.) -/
@[enumerative_combinatorics "prop_3_11_8a"]
theorem charPoly_of_inGeneralPosition (hA : A.InGeneralPosition) :
    A.charPoly = ∑ k ∈ range (A.dim + 1),
      C ((-1 : ℤ) ^ k * ((#A.hyperplanes).choose k : ℤ)) * X ^ (A.dim - k) := by
  classical
  set n := A.dim
  set m := #A.hyperplanes
  let f : ℕ → ℤ[X] := fun k => if k ≤ n then C ((-1 : ℤ) ^ k) * X ^ (n - k) else 0
  have hc : ∀ B ∈ A.hyperplanes.powerset, A.IsCentralSubset B ↔ #B ≤ n := fun B hB => by
    rw [Finset.mem_powerset] at hB
    refine ⟨fun hBc => ?_, fun hle => ((hA B hB).1 hle).1⟩
    by_contra hlt
    exact (hA B hB).2 (not_le.1 hlt) hBc
  rw [charPoly_eq_sum_central, Finset.sum_filter]
  have h1 : ∑ B ∈ A.hyperplanes.powerset,
      (if A.IsCentralSubset B then C ((-1 : ℤ) ^ #B) * X ^ (n - A.rankOf B) else 0) =
      ∑ B ∈ A.hyperplanes.powerset, f #B := by
    refine Finset.sum_congr rfl fun B hB => ?_
    by_cases hle : #B ≤ n
    · have hBc := (hc B hB).2 hle
      have hr : A.rankOf B = #B := by
        rw [A.rankOf_eq_dim_sub_finrank_meet hBc,
          ((hA B (Finset.mem_powerset.1 hB)).1 hle).2]
        omega
      simp only [f, if_pos hBc, if_pos hle, hr]
    · simp only [f, if_neg hle, if_neg (mt (hc B hB).1 hle)]
  rw [h1, Finset.sum_powerset_apply_card]
  have hL : ∑ k ∈ range (m + 1), m.choose k • f k = ∑ k ∈ range (m + n + 1), m.choose k • f k :=
    Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk), zero_smul]
  have hR : ∑ k ∈ range (n + 1), C ((-1 : ℤ) ^ k * (m.choose k : ℤ)) * X ^ (n - k) =
      ∑ k ∈ range (m + n + 1), m.choose k • f k := by
    have hterm : ∀ k ∈ range (n + 1),
        C ((-1 : ℤ) ^ k * (m.choose k : ℤ)) * X ^ (n - k) = m.choose k • f k := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      simp only [f, if_pos hkn, nsmul_eq_mul, C_mul, map_natCast]
      ring
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    have hkn : ¬ k ≤ n := fun hkn => hk (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))
    simp only [f, if_neg hkn, smul_zero]
  rw [hL, hR]

end Field

end Arrangement

end EnumerativeCombinatorics
