/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.HyperplaneArrangement.Basic

/-!
# Topology of the cells of a real arrangement (Section 3.11.3)

Two facts behind the regions of a real hyperplane arrangement (Stanley, *Enumerative
Combinatorics* Vol. 1, pp. 325-327): the connected components of a space partitioned into
pairwise disjoint, relatively open, preconnected pieces are those pieces, and a cell cut out of a
flat by finitely many strict linear inequalities is relatively bounded exactly when its cone of
recession directions lies in the common kernel of the inequalities.

## Main results

* `connectedComponentIn_eq_of_iUnion`: components of a partition into open preconnected pieces.
* `exists_isBounded_subset_add_iff`: relative boundedness of a cell through its recession
  directions.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Module Polynomial Finset Pointwise

/-! ### Connected components of a partition into open preconnected pieces -/

/-- **Components of a partition** (proof of p. 326): if `X` is the union of pairwise disjoint
preconnected pieces `P i`, each open in `X`, then the connected component in `X` of a point of
`P i` is `P i`. -/
@[enumerative_combinatorics "lem_3_11_p325_components_partition"]
theorem connectedComponentIn_eq_of_iUnion {α ι : Type*} [TopologicalSpace α] {X : Set α}
    {P : ι → Set α} (hX : X = ⋃ i, P i) (hdisj : Pairwise (Function.onFun Disjoint P))
    (hconn : ∀ i, IsPreconnected (P i)) (hopen : ∀ i, ∃ U, IsOpen U ∧ P i = U ∩ X) {i : ι}
    {x : α} (hx : x ∈ P i) : connectedComponentIn X x = P i := by
  choose U hUo hU using hopen
  have hPX : ∀ j, P j ⊆ X := fun j => hX ▸ Set.subset_iUnion P j
  have hxX : x ∈ X := hPX i hx
  refine Set.Subset.antisymm ?_ ((hconn i).subset_connectedComponentIn hx (hPX i))
  have hCX : connectedComponentIn X x ⊆ X := connectedComponentIn_subset X x
  have key : ∀ j, j ≠ i → ∀ y ∈ X, y ∈ U i → y ∈ U j → False := by
    intro j hj y hyX hyi hyj
    have h1 : y ∈ P i := (Set.ext_iff.1 (hU i) y).2 ⟨hyi, hyX⟩
    have h2 : y ∈ P j := (Set.ext_iff.1 (hU j) y).2 ⟨hyj, hyX⟩
    exact Set.disjoint_left.1 (hdisj hj.symm) h1 h2
  have hcover : connectedComponentIn X x ⊆ U i ∪ ⋃ (j) (_ : j ≠ i), U j := by
    intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hX ▸ hCX hy : y ∈ ⋃ j, P j)
    have hj' := ((Set.ext_iff.1 (hU j) y).1 hj).1
    by_cases hji : j = i
    · subst hji
      exact Or.inl hj'
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hji, hj'⟩)
  have hdisj' : connectedComponentIn X x ∩ (U i ∩ ⋃ (j) (_ : j ≠ i), U j) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hy, hyi, j, hj, hyj⟩
    exact key j hj y (hCX hy) hyi hyj
  rcases (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn)
      (U i) (⋃ (j) (_ : j ≠ i), U j) (hUo i)
      (isOpen_iUnion fun j => isOpen_iUnion fun _ => hUo j) hcover hdisj' with h | h
  · intro y hy
    exact (Set.ext_iff.1 (hU i) y).2 ⟨h hy, hCX hy⟩
  · exfalso
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 (h (mem_connectedComponentIn hxX))
    exact key j hj x hxX ((Set.ext_iff.1 (hU i) x).1 hx).1 hxj

/-! ### Relatively bounded cells and their recession directions (p. 326) -/

section Cone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Every `φ i` vanishes on `D ⊓ ⨅ i, ker (φ i)`. -/
theorem apply_eq_zero_of_mem_inf_iInf_ker {ι : Type*} {D : Submodule ℝ V}
    {φ : ι → Module.Dual ℝ V} {l : V} (hl : l ∈ D ⊓ ⨅ i, LinearMap.ker (φ i)) (i : ι) :
    φ i l = 0 :=
  LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hl).2 i)

/-- A cell lying within bounded distance of its lineality space has no recession direction
on which some `φ j` is strictly positive. -/
theorem forall_eq_zero_of_isBounded_subset_add {ι : Type*} (E : AffineSubspace ℝ V)
    (φ : ι → Module.Dual ℝ V) (a : ι → ℝ) (hC : {x | x ∈ E ∧ ∀ i, a i < φ i x}.Nonempty)
    (hB : ∃ B : Set V, Bornology.IsBounded B ∧ {x | x ∈ E ∧ ∀ i, a i < φ i x} ⊆
        B + ((E.direction ⊓ ⨅ i, LinearMap.ker (φ i) : Submodule ℝ V) : Set V)) :
    ∀ d ∈ E.direction, (∀ i, 0 ≤ φ i d) → ∀ i, φ i d = 0 := by
  obtain ⟨x₀, hx₀E, hx₀⟩ := hC
  obtain ⟨B, hB, hsub⟩ := hB
  intro d hd hpos j
  by_contra hj
  have hj' : 0 < φ j d := lt_of_le_of_ne (hpos j) (Ne.symm hj)
  obtain ⟨r, hr⟩ := hB.subset_closedBall 0
  set f := LinearMap.toContinuousLinearMap (φ j)
  set M := ‖f‖ * r
  have hM : ∀ b ∈ B, φ j b ≤ M := by
    intro b hb
    have hb' := hr hb
    rw [Metric.mem_closedBall, dist_zero_right] at hb'
    calc φ j b ≤ ‖f b‖ := Real.le_norm_self (f b)
      _ ≤ ‖f‖ * ‖b‖ := f.le_opNorm b
      _ ≤ M := mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
  set t : ℝ := (|M - φ j x₀| + 1) / φ j d
  have ht : 0 ≤ t := div_nonneg (by positivity) hj'.le
  have htd : t * φ j d = |M - φ j x₀| + 1 := div_mul_cancel₀ _ hj'.ne'
  have hy : t • d + x₀ ∈ {x | x ∈ E ∧ ∀ i, a i < φ i x} := by
    refine ⟨AffineSubspace.vadd_mem_of_mem_direction (E.direction.smul_mem t hd) hx₀E, ?_⟩
    intro i
    rw [map_add, map_smul, smul_eq_mul]
    nlinarith [hx₀ i, hpos i]
  obtain ⟨b, hb, l, hl, hbl⟩ := Set.mem_add.1 (hsub hy)
  have := congrArg (φ j) hbl
  rw [map_add, apply_eq_zero_of_mem_inf_iInf_ker hl j, add_zero, map_add, map_smul, smul_eq_mul,
    htd] at this
  have := hM b hb
  have := le_abs_self (M - φ j x₀)
  linarith

/-- If no recession direction of `E` makes some `φ i` strictly positive, then on the unit sphere
of a complement `W` of the lineality space some `φ i` is uniformly negative. -/
theorem exists_pos_forall_exists_lt_neg {ι : Type*} [Finite ι] (E : AffineSubspace ℝ V)
    (φ : ι → Module.Dual ℝ V) {W : Submodule ℝ V}
    (hW : IsCompl (E.direction ⊓ ⨅ i, LinearMap.ker (φ i)) W)
    (hcond : ∀ d ∈ E.direction, (∀ i, 0 ≤ φ i d) → ∀ i, φ i d = 0) :
    ∃ δ > 0, ∀ u ∈ Metric.sphere (0 : V) 1 ∩ ((W ⊓ E.direction : Submodule ℝ V) : Set V),
      ∃ i, φ i u < -δ := by
  have hcont : ∀ i, Continuous (φ i) := fun i => LinearMap.continuous_of_finiteDimensional (φ i)
  set S : Set V := Metric.sphere (0 : V) 1 ∩ ((W ⊓ E.direction : Submodule ℝ V) : Set V)
  have hS : IsCompact S :=
    (isCompact_sphere 0 1).inter_right (Submodule.closed_of_finiteDimensional _)
  have hneg : ∀ u ∈ S, ∃ i, φ i u < 0 := by
    rintro u ⟨hu1, hu2⟩
    by_contra h
    push Not at h
    have h0 := hcond u (Submodule.mem_inf.1 hu2).2 h
    have huL : u ∈ (E.direction ⊓ ⨅ i, LinearMap.ker (φ i) : Submodule ℝ V) :=
      Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hu2).2,
        (Submodule.mem_iInf _).2 fun i => LinearMap.mem_ker.2 (h0 i)⟩
    have hu0 : u = 0 :=
      (Submodule.disjoint_def.1 hW.disjoint) u huL (Submodule.mem_inf.1 hu2).1
    rw [mem_sphere_zero_iff_norm, hu0, norm_zero] at hu1
    exact zero_ne_one hu1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, S ⊆ ⋃ i, {u | φ i u < -(1 / ((n : ℝ) + 1))} := by
    refine hS.elim_directed_cover _
      (fun n => isOpen_iUnion fun i => isOpen_lt (hcont i) continuous_const) ?_ ?_
    · intro u hu
      obtain ⟨i, hi⟩ := hneg u hu
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hi)
      refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨i, ?_⟩⟩
      simp only [Set.mem_ofPred_eq]
      linarith
    · refine Monotone.directed_le fun m k hmk => Set.iUnion_mono fun i => fun u hu => ?_
      simp only [Set.mem_ofPred_eq] at hu ⊢
      have : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        Nat.one_div_le_one_div hmk
      linarith
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hn hu)
  exact ⟨i, hi⟩

/-- Under the hypothesis of `exists_pos_forall_exists_lt_neg`, the vectors of `W ⊓ E.direction`
on which every `φ i` exceeds a fixed bound `c i` form a bounded set. -/
theorem exists_norm_le_of_forall_lt {ι : Type*} [Finite ι] (E : AffineSubspace ℝ V)
    (φ : ι → Module.Dual ℝ V) {W : Submodule ℝ V}
    (hW : IsCompl (E.direction ⊓ ⨅ i, LinearMap.ker (φ i)) W)
    (hcond : ∀ d ∈ E.direction, (∀ i, 0 ≤ φ i d) → ∀ i, φ i d = 0) (c : ι → ℝ) :
    ∃ R, ∀ w ∈ (W ⊓ E.direction : Submodule ℝ V), (∀ i, c i < φ i w) → ‖w‖ ≤ R := by
  obtain ⟨δ, hδ, hn⟩ := exists_pos_forall_exists_lt_neg E φ hW hcond
  obtain ⟨m, hm⟩ := (Set.finite_range c).bddBelow
  refine ⟨max (-m) 0 / δ, fun w hw hwi => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [norm_zero]
    exact div_nonneg (le_max_right _ _) hδ.le
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨i, hi⟩ := hn (‖w‖⁻¹ • w) ⟨by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw.ne'],
    (W ⊓ E.direction).smul_mem _ hw⟩
  rw [map_smul, smul_eq_mul] at hi
  have hi' : φ i w < -δ * ‖w‖ := by
    have := mul_lt_mul_of_pos_left hi hnw
    rwa [← mul_assoc, mul_inv_cancel₀ hnw.ne', one_mul, mul_neg, mul_comm, ← neg_mul] at this
  have hmi : m ≤ c i := hm ⟨i, rfl⟩
  have hwi' := hwi i
  rw [le_div_iff₀ hδ]
  have := le_max_left (-m) 0
  nlinarith

/-- A nonempty cell with no recession direction on which some `φ i` is strictly positive lies
within bounded distance of its lineality space. -/
theorem exists_isBounded_subset_add_of_forall {ι : Type*} [Finite ι] (E : AffineSubspace ℝ V)
    (φ : ι → Module.Dual ℝ V) (a : ι → ℝ) (hC : {x | x ∈ E ∧ ∀ i, a i < φ i x}.Nonempty)
    (hcond : ∀ d ∈ E.direction, (∀ i, 0 ≤ φ i d) → ∀ i, φ i d = 0) :
    ∃ B : Set V, Bornology.IsBounded B ∧ {x | x ∈ E ∧ ∀ i, a i < φ i x} ⊆
      B + ((E.direction ⊓ ⨅ i, LinearMap.ker (φ i) : Submodule ℝ V) : Set V) := by
  obtain ⟨x₀, hx₀E, hx₀⟩ := hC
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (E.direction ⊓ ⨅ i, LinearMap.ker (φ i))
  obtain ⟨R, hbound⟩ := exists_norm_le_of_forall_lt E φ hW hcond fun i => a i - φ i x₀
  refine ⟨Metric.closedBall x₀ R, Metric.isBounded_closedBall, ?_⟩
  rintro y ⟨hyE, hy⟩
  have hv : y - x₀ ∈ E.direction := AffineSubspace.vsub_mem_direction hyE hx₀E
  obtain ⟨l, hl, w, hw, hlw⟩ := Submodule.mem_sup.1
    (hW.sup_eq_top ▸ Submodule.mem_top : y - x₀ ∈ _ ⊔ W)
  have hwE : w ∈ E.direction := by
    have : w = (y - x₀) - l := by rw [← hlw]; abel
    rw [this]
    exact E.direction.sub_mem hv (Submodule.mem_inf.1 hl).1
  have hφw : ∀ i, φ i w = φ i y - φ i x₀ := by
    intro i
    have := congrArg (φ i) hlw
    rwa [map_add, apply_eq_zero_of_mem_inf_iInf_ker hl i, zero_add, map_sub] at this
  have hwR : ‖w‖ ≤ R := hbound w (Submodule.mem_inf.2 ⟨hw, hwE⟩) fun i => by
    rw [hφw i]
    linarith [hy i]
  refine Set.mem_add.2 ⟨x₀ + w, ?_, l, hl, ?_⟩
  · rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  · rw [add_assoc, add_comm w l, hlw]
    abel

/-- **Relatively bounded cells** (proof of Lemma 3.11.6, p. 327): a nonempty cell
`C = {x ∈ E : a i < φ i x for all i}` of a flat `E` cut out by finitely many strict linear
inequalities lies within bounded distance of `L = direction E ∩ ⋂ᵢ ker φ i` if and only if every
direction `d` of `E` with `0 ≤ φ i d` for all `i` lies in `L`. -/
@[enumerative_combinatorics "lem_3_11_p326_rel_bounded_cone"]
theorem exists_isBounded_subset_add_iff {ι : Type*} [Finite ι] (E : AffineSubspace ℝ V)
    (φ : ι → Module.Dual ℝ V) (a : ι → ℝ) (hC : {x | x ∈ E ∧ ∀ i, a i < φ i x}.Nonempty) :
    (∃ B : Set V, Bornology.IsBounded B ∧ {x | x ∈ E ∧ ∀ i, a i < φ i x} ⊆
        B + ((E.direction ⊓ ⨅ i, LinearMap.ker (φ i) : Submodule ℝ V) : Set V)) ↔
      ∀ d ∈ E.direction, (∀ i, 0 ≤ φ i d) → ∀ i, φ i d = 0 :=
  ⟨forall_eq_zero_of_isBounded_subset_add E φ a hC,
    exists_isBounded_subset_add_of_forall E φ a hC⟩

end Cone

end EnumerativeCombinatorics
